"""Build the project sources in a new directory, reusing only external packages.

Use Python 3.11+ under lake env with the mathlib cache installed.
All paths are relative to the repository. No existing build is deleted.
"""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from datetime import datetime, timezone
from graphlib import TopologicalSorter
from heapq import heappush, heappop
import os
import re
from pathlib import Path
import shutil
import subprocess
import tempfile
from time import monotonic

from review import ROOT, MAIN, checksum, inventory


def utc():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=2)
    parser.add_argument("--replay", action="store_true", help="also replay the rebuilt closure")
    opt = parser.parse_args()
    if opt.workers < 1:
        parser.error("--workers must be positive")
    os.chdir(ROOT)
    paths, graph, order = inventory()
    manifest = Path("checks/proofs.sha256")
    digest = checksum(manifest)
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
    lean = prefix / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    checker = lean.with_name("leanchecker" + lean.suffix)
    deps = []
    for part in os.environ.get("LEAN_PATH", "").split(os.pathsep):
        if not part:
            continue
        path = Path(part).resolve()
        if path == (ROOT / ".lake/build/lib/lean").resolve() or not path.is_dir():
            continue
        if any(path.glob("Torus*.olean")):
            raise SystemExit("Refusing a search path containing project objects")
        deps.append(str(path))
    if not any((Path(p) / "Mathlib").is_dir() for p in deps):
        raise SystemExit("Run under lake env with the mathlib cache installed")
    Path("tmp").mkdir(exist_ok=True)
    job = Path(tempfile.mkdtemp(dir="tmp", prefix="clean-")).resolve()
    src, out, logs = (job / s for s in ("src", "lib", "logs"))
    for d in (src, out, logs):
        d.mkdir()
    print("New build in", job.relative_to(ROOT), flush=True)
    for path in paths.values():
        dest = src / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(path, dest)
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(out)] + deps)
    flags = ["-j1", "-M21500", "-DwarningAsError=true"]
    started = monotonic()
    def compile_one(k):
        file = paths[k]
        obj = out / (k + ".olean")
        if obj.exists() or any(not (out / (p + ".olean")).exists() for p in graph[k]):
            raise RuntimeError("Unexpected dependency state for " + k)
        t = monotonic()
        command = [lean, *flags, "-R", file.parent, "-o", obj, file]
        with (logs / (k + ".txt")).open("wb") as stream:
            code = subprocess.run(command, cwd=src, env=env, stdout=stream, stderr=subprocess.STDOUT).returncode
        if not code and not obj.is_file():
            raise RuntimeError("No output for " + k)
        return code, monotonic()-t
    # Prefer long dependency chains, including computationally intensive leaves.
    priority = {k:0 for k in order}
    heavy = set()
    for k in reversed(order):
        text = (src / paths[k]).read_text("utf-8-sig")
        budgets = [int(x) for x in re.findall(r"maxHeartbeats\s+(\d+)", text)]
        # Several large kernel computations have high peak memory. Run just
        # one of these at a time, alongside routine theorem elaboration.
        if len(text) > 50000 or max(budgets, default=0) >= 10_000_000:
            heavy.add(k)
        cost = 1 + min(100, text.count("decide +kernel") * 3)
        for parent in graph[k]:
            priority[parent] = max(priority[parent], priority[k]+cost)
    sort = TopologicalSorter(graph)
    sort.prepare()
    completed, pending, ready = set(), {}, []
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    with (job / "status.txt").open("w", encoding="utf8", newline="\n", buffering=1) as report:
        def record(line):
            report.write(line + "\n")
        record(utc() + " started")
        record(version)
        record("proofs.sha256 " + digest)
        record("Workers " + str(opt.workers) + ", flags " + " ".join(flags))
        record("Fresh source and output directories. External Lean packages cached.")
        print(version, flush=True)
        with ThreadPoolExecutor(max_workers=opt.workers) as pool:
            while sort.is_active():
                for k in sort.get_ready():
                    heappush(ready, (k not in heavy, -priority[k], k))
                waiting = []
                busy = any(k in heavy for k in pending.values())
                while ready and len(pending) < opt.workers:
                    item = heappop(ready)
                    k = item[2]
                    if k in heavy and busy:
                        waiting.append(item)
                        continue
                    pending[pool.submit(compile_one, k)] = k
                    busy = busy or k in heavy
                for item in waiting:
                    heappush(ready, item)
                done, _ = wait(pending, return_when=FIRST_COMPLETED)
                for f in done:
                    k = pending.pop(f)
                    code, seconds = f.result()
                    record(f"{utc()} {k} {code} {seconds:.2f}s")
                    if code:
                        print((logs / (k + ".txt")).read_text("utf8", errors="replace")[-2000:], flush=True)
                        raise SystemExit(f"Build failed for {k} (exit {code})")
                    sort.done(k)
                    completed.add(k)
                if len(completed) % 100 == 0:
                    print(f"{len(completed)}/{len(paths)} built after {monotonic()-started:.1f}s", flush=True)
        if completed != set(paths) or set(p.stem for p in out.glob("*.olean")) != set(paths):
            raise SystemExit("Incomplete build")
        if checksum(manifest) != digest or any(checksum(src/p) != checksum(p) for p in paths.values()):
            raise SystemExit("Proof sources changed during build")
        inventory()
        record(utc() + f" compiled all {len(paths)} modules")
        print(f"Built {len(paths)} modules from source", flush=True)
        if opt.replay:
            record(utc() + " starting leanchecker --fresh -v " + MAIN)
            with (job / "kernel.txt").open("wb") as log:
                code = subprocess.run([checker, "--fresh", "-v", MAIN], cwd=src, env=env,
                                      stdout=log, stderr=subprocess.STDOUT).returncode
            record(utc() + f" kernel replay exit {code}")
            if code:
                raise SystemExit("Replay failed. See kernel.txt")
            print("Kernel replay passed", flush=True)


if __name__ == "__main__":
    main()
