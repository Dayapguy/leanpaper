import json, sys, collections, glob
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent.parent))
import leanpaper as lp
cls = collections.Counter(); generic = collections.Counter(); flags = collections.Counter()
nthm = nitems = 0
for f in sorted(glob.glob("out/A*.json")):
    for d in json.load(open(f, encoding="utf-8")):
        sk = lp.Skeleton(d, d["_source"].encode("utf-8"))
        nthm += 1
        for it in sk.all_items:
            nitems += 1
            if not it.step: continue
            c = lp.kind_class(it.step["kind"]); cls[c] += 1
            if c == "other": generic[lp.short_kind(it.step["kind"])] += 1
            for fl in it.flags: flags[fl] += 1
print(nthm, "theorems", nitems, "sentences")
print("classes:", cls.most_common())
print("generic kinds:", generic.most_common(25))
print("flags:", flags)
