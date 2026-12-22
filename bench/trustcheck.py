"""Does paper.py notice every way a formal proof can be incomplete?   python bench/trustcheck.py

Needs Lean but not Mathlib. The project bench/trust has one theorem per case.
"""
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
import agentfile  # noqa: E402
import leanpaper as lp  # noqa: E402
import paper  # noqa: E402

WANT = {"clean": ("proved", []), "viaClassical": ("proved", []), "viaHelper": ("incomplete", ["helper"]),
        "viaTwo": ("incomplete", ["helper"]), "viaPrivate": ("incomplete", ["hidden"]),
        "viaImport": ("incomplete", ["Lib.gap"]), "viaDef": ("incomplete", ["small"]),
        "viaAxiom": ("assumptions", []), "viaCompiled": ("compiled", [])}
proj = ROOT / "bench" / "trust"
subprocess.run(["lake", "build"], cwd=proj, check=True, capture_output=True)
f, bad = proj / "Cases.lean", 0
data = lp.extract(proj, f, list(WANT), use_cache=False)
for name, (status, gaps) in WANT.items():
    d = data[name]
    t = agentfile.trust(d)
    text, warning = paper.trust_text([lp.Skeleton(d, f.read_bytes())])
    ok = t["status"] == status and t["unproved"] == gaps and bool(warning) == (status in ("incomplete", "assumptions"))
    bad += not ok
    print(f"{'ok ' if ok else 'BAD'} {name}: {t['status']}, axioms {t['axioms']}, unproved {t['unproved']}\n      {text}")
# across files of the module system, where a file does not see the proofs it imports: paper.py's own route
g = proj / "Lib" / "ModCases.lean"
for name, status, gaps, lemmas in (("Lib.viaModule", "proved", [], ["Lib.innerFine", "Lib.modFine"]),
                                   ("Lib.viaModuleGap", "incomplete", ["Lib.innerGap"], ["Lib.innerGap", "Lib.modGap"])):
    sks = paper.collect(proj, name, g)
    t, found = agentfile.trust(sks[-1].data), [sk.data["decl"] for sk in sks[:-1]]
    ok = (t["status"], t["unproved"], found) == (status, gaps, lemmas)
    bad += not ok
    print(f"{'ok ' if ok else 'BAD'} {name}: {t['status']}, unproved {t['unproved']}, lemmas found {found}")
# through another package: what the project takes from it is named, what lies below is not
g = proj / "Lib" / "ExtCases.lean"
for name, status, gaps, lemmas, ext in (("Lib.viaPackage", "proved", [], ["Lib.ownExt"], ["Other.fine"]),
                                        ("Lib.viaPackageGap", "incomplete", ["Other.gap"], [], ["Other.gap"])):
    sks = paper.collect(proj, name, g)
    t, found = agentfile.trust(sks[-1].data), [sk.data["decl"] for sk in sks[:-1]]
    took = agentfile.external(sks[-1].data)
    ok = ((t["status"], t["unproved"], found, [x["name"] for x in took]) == (status, gaps, lemmas, ext)
          and all(x["doc"] for x in took) and ext[0] in paper.source_text(sks, None))
    bad += not ok
    print(f"{'ok ' if ok else 'BAD'} {name}: {t['status']}, unproved {t['unproved']}, from other packages {[x['name'] for x in took]}")
sys.exit(bad > 0)
