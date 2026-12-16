"""Index local Lean imports and show where the same files recur. No elaboration."""
from pathlib import Path
from collections import deque
from hashlib import sha256
import re
import sys

ROOT = Path(__file__).resolve().parents[2] / ".reference" / "alpoge" / "Arithmetic"
IMPORT = re.compile(rb"^(?:(?:public|meta) )*import +([A-Za-z0-9_.]+)", re.M)
KEYS = "M32970 M64375 M00506 M82827 M91195 M64137 M32461 M33392 M50779".split()


def index(project):
    base = project / "src"
    graph, hashes = {}, {}
    for path in base.rglob("*.lean"):
        key = ".".join(path.relative_to(base).with_suffix("").parts)
        src = path.read_bytes()
        graph[key] = [s.decode() for s in IMPORT.findall(src)]
        hashes[key] = sha256(src).digest()
    return graph, hashes


def trace(graph, start):
    prev = {start: None}
    todo = deque([start])
    while todo:
        name = todo.popleft()
        for dep in graph[name]:
            if dep in graph and dep not in prev:
                prev[dep] = name
                todo.append(dep)
    return prev


def summary():
    projects = sorted(ROOT.glob("project-*"))
    if not projects:
        sys.exit("Run ./fetch first.")
    print("project                files   proof entry files   with all selected imports")
    union = set()
    common = None
    for project in projects:
        graph, hashes = index(project)
        union.update(hashes.values())
        if common is None:
            common = set(graph)
        common.intersection_update(graph)
        starts = [k for k in graph if k.startswith("Statements.") and "Proved" in k]
        hits = sum(all("P." + k in deps for k in KEYS)
                   for deps in (trace(graph, start) for start in starts))
        print(f"{project.name:22} {len(graph):5} {len(starts):15} {hits:22}")
    print(len(union), "distinct Lean file contents by SHA-256")
    print(len(common), "common module names across projects")
    print("Selected imports:", *KEYS)


if __name__ == "__main__":
    if len(sys.argv) == 1:
        summary()
    else:
        project, start, *targets = sys.argv[1:]
        graph, _ = index(ROOT / project)
        if start not in graph:
            sys.exit(f"Unknown start module {start} in {project}")
        prev = trace(graph, start)
        print(len(prev), "local files reachable, including the starting file")
        for target in targets or ["P." + k for k in KEYS]:
            if target not in prev:
                print(target, "unreachable")
                continue
            path = []
            while target:
                path.append(target)
                target = prev[target]
            print(" → ".join(reversed(path)))
