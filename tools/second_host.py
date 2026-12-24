"""Reproduce the v1.6 review from a source extraction with cached external packages.

Run under lake env with Python >= 3.11. With no --existing directory this
always starts clean. --existing is a separate, post-build check only.
Never use compiled inputs received from someone else for a clean reproduction.
"""
from datetime import datetime, timezone
from hashlib import file_digest
from pathlib import Path
import argparse
import json
import os
import re
import shutil
import subprocess as sp
import sys
import tempfile

from review import ROOT, MAIN, checksum, inventory

AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
FLAGS = ["-j1", "-M21500", "-DwarningAsError=true"]
MANIFEST = Path("checks/proofs.sha256")


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def timestamp():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def digest(path):
    with path.open("rb") as f:
        return file_digest(f, "sha256").hexdigest()


def validate_build(graph, log):
    rows = log.read_text("utf8").splitlines()
    require(len(rows) == len(graph) + 6, "Unexpected line count or resumed build")
    require(rows[0].endswith(" started") and rows[1].startswith("Lean (version 4.37.0,")
            and rows[2] == "proofs.sha256 " + checksum(MANIFEST)
            and re.fullmatch(r"Workers [1-9]\d*, flags " + re.escape(" ".join(FLAGS)), rows[3])
            and rows[4] == "Fresh source and output directories. External Lean packages cached.",
            "Build header or source manifest mismatch")
    done = set()
    for line in rows[5:-1]:
        m = re.fullmatch(r"\S+ (Torus\w*) 0 [0-9]+\.[0-9]+s", line)
        require(m and m[1] in graph and m[1] not in done and set(graph[m[1]]) <= done,
                "Invalid, duplicate or out-of-order build record: " + line)
        done.add(m[1])
    require(done == set(graph) and rows[-1].endswith(f" compiled all {len(graph)} modules"),
            "Incomplete source build")


def validate_check(log, audit):
    text = log.read_text("utf8")
    totals = re.search(r"^Modules (\d+), constants (\d+), theorem declarations (\d+)$",
                       audit.read_text("utf8"), re.M)
    require(totals, "Missing declaration totals")
    n, count, thms = map(int, totals.groups())
    helpers = re.findall(r"^Compiler helper (Torus\w*) (.+)$", text, re.M)
    require(len(set(helpers)) == len(helpers) == 115 and
            all(name.endswith(("._unsafe_rec", ".ctorIdx._impl")) for _, name in helpers),
            "Inspect compiler helper list")
    safe = count - len(helpers)
    header = f"Modules {n}, safe constants {safe}, theorem declarations {thms}, helpers {len(helpers)}"
    require(header in text and "proofs.sha256 " + checksum(MANIFEST) in text,
            "Exporter coverage or manifest mismatch")
    match = re.search(rf"^All {safe} safe project declarations visited, (\d+) including dependencies$",
                      text, re.M)
    require(match and int(match[1]) >= safe
            and f"Checked {match[1]} declarations with no errors" in text
            and sorted(re.findall(r"^axiom ([\w.]+?)(?:\.\{| )", text, re.M)) == sorted(AXIOMS)
            and "NanoDa exit 0" in text and text.rstrip().endswith("Independent check passed"),
            "Independent report is incomplete or contains unexpected axioms")


def external_paths():
    found = []
    for part in os.environ.get("LEAN_PATH", "").split(os.pathsep):
        if not part:
            continue
        p = Path(part).resolve()
        if p == (ROOT / ".lake/build/lib/lean").resolve() or not p.is_dir():
            continue
        require(not any(p.glob("Torus*.olean")), "Remove old project objects from LEAN_PATH")
        found.append(str(p))
    require(any((Path(p) / "Mathlib").is_dir() for p in found), "Run via lake env after lake exe cache get")
    return found


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=2)
    parser.add_argument("--threads", type=int, default=2, help="NanoDa worker count")
    parser.add_argument("--existing", type=Path, help="post-build only, using your own isolated build")
    parser.add_argument("--replay", action="store_true", help="also run Lean's leanchecker on the rebuilt proof")
    opt = parser.parse_args()
    require(opt.threads > 0 and opt.workers > 0, "Worker counts must be positive")
    os.chdir(ROOT)
    paths, graph, _ = inventory()
    deps = external_paths()
    bindir = Path(sp.check_output(["lean", "--print-prefix"], text=True).strip()) / "bin"
    suffix = ".exe" if os.name == "nt" else ""
    lean = bindir / ("lean" + suffix)
    nano = bindir / ("nanoda_bin" + suffix)
    if not nano.exists():
        external = shutil.which("nanoda_bin")
        require(external, "Provide NanoDa (nanoda_bin 0.4.31) on PATH")
        nano = Path(external)
    version = sp.check_output([nano, "--help"], encoding="utf8").splitlines()[0]
    print(version, flush=True)
    require(version.strip() == "nanoda_bin 0.4.31", "Use NanoDa 0.4.31 for this comparison")
    if opt.existing:
        print("Post-build mode. No compilation by this invocation.", flush=True)
        job = opt.existing.resolve(strict=True)
    else:
        before = set(Path("tmp").glob("clean-*"))
        sp.run([sys.executable, "tools/clean_build.py", "--workers", str(opt.workers)], check=True)
        new = set(Path("tmp").glob("clean-*")) - before
        require(len(new) == 1, "Cannot identify a unique new build directory")
        job = new.pop().resolve()
    validate_build(graph, job / "status.txt")
    require({p.stem for p in (job / "lib").glob("*.olean")} == set(paths)
            and all(checksum(job / "src" / p) == checksum(p) for p in paths.values()),
            "Compiled tree does not match the project")
    require(checksum(job / "logs" / (MAIN + ".txt")) == checksum(Path("checks/statements.txt")),
            "Selected theorem statements changed")
    result = Path(tempfile.mkdtemp(dir=job, prefix="verification-")).resolve()
    print("Writing evidence to", result, flush=True)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(job / "lib")] + deps))
    def capture(args, name):
        print(timestamp(), name, flush=True)
        with (result / name).open("wb") as out:
            sp.run(args, stdout=out, stderr=sp.STDOUT, env=env, check=True)
    if opt.replay:
        capture([bindir / ("leanchecker" + suffix), "--fresh", "-v", MAIN], "kernel.txt")
    capture([lean, *FLAGS, "tools/audit.lean"], "audit.txt")
    require(checksum(result / "audit.txt") == checksum(Path("checks/audit.txt")),
            "Fresh audit disagrees with the module-by-module reference")
    capture([lean, *FLAGS, "tools/NamedResults.lean"], "names.txt")
    reference = Path("checks/names.txt")
    if reference.is_file():
        require(checksum(result / "names.txt") == checksum(reference), "Review names or statements changed")
    data = result / "proof.ndjson"
    config = dict(export_file_path=str(data), num_threads=opt.threads, stack_size_bytes=268435456,
                  permitted_axioms=AXIOMS, unpermitted_axiom_hard_error=True, nat_extension=True,
                  string_extension=True, pp_to_stdout=True, print_success_message=True)
    cfg = result / "nanoda.json"
    cfg.write_text(json.dumps(config), "utf8")
    log = result / "nanoda.txt"
    def note(s):
        print(s, flush=True)
        with log.open("a", encoding="utf8", newline="\n") as out:
            print(s.rstrip(), file=out)
    note(timestamp() + " Start")
    note("proofs.sha256 " + checksum(MANIFEST))
    note("status.txt " + checksum(job / "status.txt"))
    note("audit.txt " + checksum(result / "audit.txt"))
    note("export_project.lean " + checksum(Path("tools/export_project.lean")))
    note("second_host.py " + checksum(Path("tools/second_host.py")))
    note(version)
    note("Checker binary SHA256 " + digest(nano))
    note(json.dumps(dict(config, export_file_path="proof.ndjson"), sort_keys=True))
    with data.open("wb") as out, log.open("ab") as err:
        code = sp.run([lean, "-j1", "-DwarningAsError=true", "--run", "tools/export_project.lean", MAIN],
                      stdout=out, stderr=err, env=env).returncode
    note(timestamp() + f" Export exit {code}")
    require(code == 0, "Export failed. Inspect the log and output.")
    note(f"proof.ndjson {data.stat().st_size} bytes, SHA256 {digest(data)}")
    note(timestamp() + " NanoDa started")
    with log.open("ab") as out:
        code = sp.run([nano, cfg], stdout=out, stderr=sp.STDOUT, env=env).returncode
    note(timestamp() + f" NanoDa exit {code}")
    require(code == 0, "NanoDa rejected the export or could not finish. Inspect nanoda.txt.")
    record = log.read_text("utf8")
    reported = re.search(r"(\d+) including dependencies", record)
    require(reported and f"Checked {reported[1]} declarations with no errors" in record,
            "Checker and exporter totals disagree")
    note(timestamp() + " Independent check passed")
    validate_check(log, result / "audit.txt")


if __name__ == "__main__":
    run()
