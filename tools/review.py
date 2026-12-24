"""Review the Lean source inventory and local links. Requires Python 3.11+.

By default this performs no build. With --build MODULE, use lake env and the
pinned mathlib cache. Rebuild the module and its project dependencies from
source, then ask Lean to replay that entry point in a fresh environment.
"""
from __future__ import annotations

import argparse
import csv
from graphlib import TopologicalSorter
from hashlib import sha256
from pathlib import Path
import os
import re
import subprocess
import tempfile
import tomllib
from urllib.parse import unquote

ROOT = Path(__file__).resolve().parents[1]
MAIN = "TorusReview"


def fail(message):
    raise SystemExit(message)


def checksum(path):
    return sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def uncomment(text):
    """Strip nested Lean comments and strings for a supplementary token scan."""
    out, depth = [], 0
    tokens = re.compile(r'/-|-/|--|"(?:\\.|[^"\\])*"')
    pos = 0
    while (m := tokens.search(text, pos)) is not None:
        if not depth:
            out.append(text[pos:m.start()])
        token = m[0]
        if token == "/-":
            depth += 1
        elif depth and token == "-/":
            depth -= 1
        elif not depth and token == "--":
            pos = text.find("\n", m.end())
            if pos == -1:
                return "".join(out)
            continue
        if not depth:
            out.append(" ")
        pos = m.end()
    out.append(text[pos:] if not depth else "")
    return "".join(out)


def inventory():
    cfg = tomllib.loads(Path("lakefile.toml").read_text("utf8"))
    by_name = {}
    for lib in cfg["lean_lib"]:
        folder = Path(lib.get("srcDir", "."))
        for name in lib.get("roots", [lib["name"]]):
            if name in by_name:
                fail(f"Duplicate module {name}")
            by_name[name] = folder / (name + ".lean")
    actual = set(Path(".").glob("*.lean")) | set(Path("proofs").rglob("*.lean"))
    mismatch = actual ^ set(by_name.values())
    if mismatch:
        fail(f"Lake/source mismatch {sorted(mismatch)[:5]}")
    if len(set(n.lower() for n in by_name)) != len(by_name):
        fail("Module names collide on case-insensitive file systems")
    graph = {}
    # Block.partial and WindowA.partial are theorem names. A declaration
    # modifier, as in "partial def", is a separate keyword.
    forbidden = re.compile(r"\b(?:sorry|admit|sorryAx|axiom|axioms|native_decide|unsafe|(?<!\.)partial|implemented_by)\b")
    for name, path in by_name.items():
        raw = path.read_text("utf-8-sig")
        text = uncomment(raw)
        match = forbidden.search(re.sub(r"#print\s+axioms\b", "", text))
        if match:
            fail(f"Inspect token {match[0]!r} in {path}")
        imports = re.findall(r"^import\s+(\S+)", text, re.M)
        graph[name] = [k for k in imports if k.startswith("Torus")]
        unknown = set(graph[name]) - by_name.keys()
        if unknown:
            fail(f"Unknown imports in {path} {unknown}")
    order = list(TopologicalSorter(graph).static_order())
    if set(order) != dependencies(graph, MAIN):
        fail("The combined entry point does not reach every project module")
    paths = actual | {Path(x) for x in ("lakefile.toml", "lake-manifest.json", "lean-toolchain")}
    expected = Path("checks/proofs.sha256").read_text("utf8").splitlines()
    got = [checksum(p) + "  " + p.as_posix() for p in sorted(paths, key=Path.as_posix)]
    if got != expected:
        fail("Inventory changed. Compare the source with checks/proofs.sha256")
    print(f"{len(graph)} modules match Lake, the inventory and the import closure")
    return by_name, graph, order


def dependencies(graph, start):
    todo, found = [start], set()
    while todo:
        node = todo.pop()
        if node not in found:
            found.add(node)
            todo.extend(graph[node])
    return found


def clean_reports(graph):
    """Match the recorded build and audit to each project module."""
    transcript = Path("checks/build.txt").read_text("utf8")
    inventory_bytes = Path("checks/proofs.sha256").read_bytes().replace(b"\r\n", b"\n")
    digest = sha256(inventory_bytes).hexdigest()
    if "proofs.sha256 " + digest not in transcript:
        fail("Clean build was recorded for a different source inventory")
    # Check the interrupted run against both manifests. No completed proof
    # can depend on a new file, a changed source or an uncompleted module.
    previous = Path("checks/first.sha256").read_bytes().replace(b"\r\n", b"\n")
    original = Path("checks/interrupted.txt").read_text("utf8").splitlines()
    before = sha256(previous).hexdigest()
    if (original[2] != "proofs.sha256 " + before
            or not re.fullmatch(r"\S+ TorusFiveArborTangentAssign 1 [0-9.]+s", original[-1])
            or transcript.splitlines()[:len(original)-1] != original[:-1]):
        fail("The first stage does not match the recorded compilation history")
    def manifest_map(contents):
        return {file: sha for sha, file in
                (s.split("  ", 1) for s in contents.decode("utf8").splitlines())}
    old = manifest_map(previous)
    final = manifest_map(inventory_bytes)
    edits = {f for f in old.keys() | final.keys() if old.get(f) != final.get(f)}
    if edits != {"lakefile.toml", "proofs/Depth/TorusFiveArborTangentTagPair.lean",
                 "proofs/Depth/TorusFiveArborTangentHeightBound.lean",
                 "proofs/Depth/TorusFiveArborTangentAssign.lean",
                 "proofs/Depth/TorusFiveArborTangentKraft.lean"}:
        fail("Unexpected change between build stages")
    same = {Path(f).stem for f in final if f.endswith(".lean") and f not in edits}
    carried = set()
    for row in original[5:-1]:
        match = re.fullmatch(r"\S+ (Torus\w*) 0 [0-9.]+s", row)
        if not match or match[1] not in same or not set(graph[match[1]]) <= carried:
            fail(f"Inspect first-stage compilation {row}")
        carried.add(match[1])
    if len(carried) != 5169 or len(graph) - len(carried) != 297:
        fail("Incorrect number of modules in the two build stages")
    replay = Path("checks/replay.txt").read_text("utf8")
    if (digest not in replay or "Process exit status 0" not in replay
            or "leanchecker --fresh -v TorusReview" not in replay
            or "replaying TorusReview with --fresh" not in replay
            or not re.search(r"^\S+ starting leanchecker --fresh -v TorusReview$", transcript, re.M)
            or not re.search(r"^\S+ kernel replay exit 0$", transcript, re.M)):
        fail("Missing or inconsistent record of the fresh kernel replay")
    completed = set()
    for name, code in re.findall(r"^\S+ (Torus\w*) (\d+) [0-9.]+s$", transcript, re.M):
        if code != "0" or name in completed or name not in graph:
            fail(f"Inspect build status of {name}")
        if not set(graph[name]).issubset(completed):
            fail(f"Unexpected build order at {name}")
        completed.add(name)
    if completed != set(graph) or f"compiled all {len(graph)} modules" not in transcript:
        fail("Incomplete clean build record")

    audit = Path("checks/audit.txt").read_text("utf8")
    records = re.findall(r"^(Torus\w*) (\d+) (\d+)$", audit, re.M)
    if len(records) != len(graph) or {n for n, _, _ in records} != set(graph):
        fail("Incomplete module audit")
    constants = sum(int(c) for _, c, _ in records)
    theorems = sum(int(t) for _, _, t in records)
    summary = f"Modules {len(graph)}, constants {constants}, theorem declarations {theorems}"
    if summary not in audit or "Axioms #[propext, Classical.choice, Quot.sound]" not in audit:
        fail("Inspect the recorded axiom audit")
    print(f"Build, replay and audit records cover {len(graph)} modules and {constants} declarations")


def reports(graph):
    """Check that the saved text agrees with the review index and selected names."""
    source = Path("TorusReview.lean").read_text("utf8")
    selected = re.findall(r"^#check (\S+)$", source, re.M)
    requested = re.findall(r"^#print axioms (\S+)$", source, re.M)
    output = Path("checks/statements.txt").read_text("utf8")
    lines = re.findall(r"^(Torus\.[\w.]+)(?=\s)", output, re.M)
    if not selected or selected != requested or selected != lines:
        fail("Combined checks and saved statements differ")
    pattern = r"'([^']+)' depends on axioms: \[([^\]]*)\]"
    standard = {"propext", "Classical.choice", "Quot.sound"}
    combined = re.findall(pattern, output)
    if [name for name, _ in combined] != selected:
        fail("Combined axiom report does not match the selected names")
    # The archived transcripts predate the sixteen additions to the index.
    targeted = []
    checked = []
    for stem in ("selected-modules", "definitions", "formatting"):
        log = Path("checks", stem + ".txt").read_text("utf8")
        if not log.rstrip().endswith("All selected sources checked."):
            fail(f"Incomplete transcript {stem}")
        targeted.extend(re.findall(pattern, log))
        checked.extend(re.findall(r"^Checking ([^\n]+\.lean)$", log, re.M))
    if len(checked) != 48 or len(set(checked)) != 48 or not all(Path(p).is_file() for p in checked):
        fail("Targeted module list changed")
    for name, axioms in combined + targeted:
        if not {a.strip() for a in axioms.split(",")} <= standard:
            fail(f"Inspect recorded axioms for {name}")
    names = {name for name, _ in targeted}
    if not set(selected[:13]).issubset(names) or (len(targeted), len(names)) != (76, 65):
        fail("Check counts or missing statements in the targeted transcripts")
    index = Path("docs/theorems.md")
    text = index.read_text("utf8")
    refs = re.findall(r"\[`(\w+)`\]\(([^)]+\.lean)#L(\d+)\)", text)
    if not refs:
        fail("Missing declaration links in the theorem index")
    for decl, path, number in refs:
        file = (index.parent / path).resolve()
        if not file.is_relative_to(ROOT):
            fail(f"Invalid theorem link {path}")
        content = file.read_text("utf8").splitlines()
        n = int(number)
        if not (1 <= n <= len(content) and re.match(
                r"^(?:theorem|lemma|def|structure|abbrev) " + re.escape(decl) + r"(?![\w.])", content[n-1])):
            fail(f"Inspect link to {decl} at {path} line {number}")
    rows = re.findall(r"^\| \[`(\w+)`\]", text, re.M)
    if sorted(rows) != sorted(name.rsplit(".", 1)[-1] for name in selected):
        fail("Theorem index is out of sync with TorusReview.lean")
    routes = re.findall(r"^\| [^|\n]+ \| \[`\w+`\]\(\.\./([^)]*\.lean)#L\d+\) \| `(\w+)` \| (\d+) \|$", text, re.M)
    if len(routes) != 15:
        fail("Missing topic in the reading guide")
    for path, module, count in routes:
        if module != Path(path).stem or module not in graph or int(count) != len(dependencies(graph, module)):
            fail(f"Build scope mismatch in the reading guide for {module}")
    roadmap = Path("docs/divisibility.md").read_text("utf8")
    topics = set(re.findall(r"\]\(\.\./(Torus\w*)\.lean\)", roadmap))
    if topics != dependencies(graph, "TorusFloor") or len(topics) != 17:
        fail("The divisibility guide no longer covers the TorusFloor imports")
    if text.count("**Conditional on the smaller graph.**") != 7:
        fail("Inspect the scope of the width-729 implications")
    aliases = Path("tools/NamedResults.lean").read_text("utf8")
    keys = re.findall(r"^alias (\w+) := Torus\.[\w.]+$", aliases, re.M)
    named = Path("checks/names.txt").read_text("utf8")
    targets = ["Torus.Readers." + k for k in keys]
    if (len(set(keys)) != 22 or len(keys) != 22
            or targets != re.findall(r"^#check (\S+)$", aliases, re.M)
            or targets != re.findall(r"^#print axioms (\S+)$", aliases, re.M)
            or targets != re.findall(r"^(Torus\.Readers\.\w+)\s", named, re.M)
            or targets != [k for k, _ in re.findall(pattern, named)]):
        fail("Inspect names and axiom lists in the reviewer aliases")
    for name, axioms in re.findall(pattern, named):
        if not {a.strip() for a in axioms.split(",")} <= standard:
            fail(f"Inspect recorded axioms for {name}")
    print("22 reader-facing aliases and 15 module counts matched the review materials")
    if len(selected) != 29:
        fail("Expected 29 selected statements")
    print(f"{len(selected)} statements and axiom lists matched the index")
    numerical = Path("checks/numerical.txt").read_text("utf8")
    commands = Path("tools/examples.lean").read_text("utf8")
    names = re.findall(r"^#check (\S+)$", commands, re.M)
    lists = re.findall(pattern, numerical)
    if (len(names) != 20 or len(set(names)) != len(names)
            or names != re.findall(r"^#print axioms (\S+)$", commands, re.M)
            or names != re.findall(r"^(Torus\.[\w.]+)(?=\s)", numerical, re.M)
            or names != [n for n, _ in lists]):
        fail("Additional examples and saved output differ")
    for name, axioms in lists:
        if not {a.strip() for a in axioms.split(",")} <= standard:
            fail(f"Inspect recorded axioms for {name}")
    with Path("checks/period-cases.csv").open(newline="", encoding="utf8") as f:
        cases = {int(w): (int(a), int(b)) for w, a, b in list(csv.reader(f))[1:]}
    table = Path("docs/examples.md").read_text("utf8")
    blocks = dict(re.findall(r"^(Torus\.[\w.]+\.width\d+) :\s*(.+?)(?=^Torus\.|^')",
                             numerical, re.M | re.S))
    if list(blocks) != names[:16]:
        fail("Expected the sixteen numerical cases")
    for name, statement in blocks.items():
        w = int(name.rsplit("width", 1)[1])
        a, b = cases[w]
        if a == b:
            ok = re.match(r"IsLeast \{(\w+) \| Torus.SetPeriod " + str(w)
                          + r" \1\} " + str(a) + r"\b", statement)
        else:
            ok = statement.strip() == f"Torus.exactFormula {w} = {a} ∨ Torus.exactFormula {w} = {b}"
        display = f"{a:,}" if a == b else f"{a:,} or {b:,}"
        row = f"| {w:,} | {display} | [\u0060{name}\u0060]("
        if not ok or table.count(row) != 1:
            fail(f"Check numerical statement for {w}")
        ref = table.split(row, 1)[1].split(")", 1)[0]
        path, line = ref.split("#L")
        src = (Path("docs") / path).resolve()
        if not src.is_relative_to(ROOT) or not re.match(
                r"^theorem width" + str(w) + r"\b", src.read_text("utf8").splitlines()[int(line)-1]):
            fail(f"Inspect declaration link for {w}")
    print("Sixteen calculator cases matched the Lean statements and the numerical table")


def links():
    files = list(Path(".").glob("*.md"))
    for folder in ("docs", "experiments", "graph-work", "paper", "checks"):
        files.extend(Path(folder).rglob("*.md"))
    errors, count = [], 0
    for p in files:
        for link in re.findall(r"\]\(([^)]+)\)", p.read_text("utf8")):
            if link.startswith(("https://", "http://", "#", "mailto:")):
                continue
            target = unquote(link.partition("#")[0])
            dest = (p.parent / target).resolve()
            if not dest.is_relative_to(ROOT) or not (dest.is_file() or (target.endswith("/") and dest.is_dir())):
                errors.append(f"{p} -> {link}")
            count += 1
    if errors:
        fail("\n".join(errors))
    print(f"{count} local links checked in {len(files)} Markdown documents")


def build(name, by_name, graph, order):
    if name not in by_name:
        fail(f"Use a project module name, for example {MAIN}")
    needed = dependencies(graph, name)
    Path("tmp").mkdir(exist_ok=True)
    env = os.environ.copy()
    # Use only the requested project sources and the external packages.
    deps = [x for x in env.get("LEAN_PATH", "").split(os.pathsep)
            if x and Path(x).resolve() != (ROOT / ".lake/build/lib/lean").resolve()]
    with tempfile.TemporaryDirectory(dir="tmp", prefix="review-") as build_dir:
        out = Path(build_dir).resolve()
        env["LEAN_PATH"] = os.pathsep.join([str(out)] + deps)
        for k in order:
            if k not in needed:
                continue
            path = by_name[k]
            print(f"Checking {k}", flush=True)
            subprocess.run(["lean", "-j1", "-M21500", "-DwarningAsError=true",
                            "-R", str(path.parent), "-o", str(out / (k + ".olean")),
                            str(path)], env=env, check=True)
        subprocess.run(["leanchecker", "--fresh", "-v", name], env=env, check=True)
    print(f"Rebuilt {len(needed)} project modules and replayed {name}")


def main():
    os.chdir(ROOT)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", metavar="MODULE", help="rebuild and replay with lake env")
    args = parser.parse_args()
    by_name, graph, order = inventory()
    links()
    reports(graph)
    clean_reports(graph)
    from second_host import validate_build, validate_check
    fresh = Path("checks/uninterrupted.txt")
    validate_build(graph, fresh)
    check_log = Path("checks/nanoda.txt")
    audit = Path("checks/audit.txt")
    validate_check(check_log, audit)
    recorded = check_log.read_text("utf8").splitlines()
    for path in (fresh, audit, Path("tools/export_project.lean"), Path("tools/second_host.py")):
        name = "status.txt" if path == fresh else path.name
        if name + " " + checksum(path) not in recorded:
            fail("Independent record does not match " + str(path))
    print("Uninterrupted build and NanoDa transcripts matched the source manifest and audit")
    if args.build:
        build(args.build, by_name, graph, order)
    else:
        print("Static checks only. Run lake env python tools/review.py --build TorusReview for proofs.")


if __name__ == "__main__":
    main()
