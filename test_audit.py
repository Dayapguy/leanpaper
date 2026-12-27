"""Run with python -m unittest test_audit."""
import unittest
from types import SimpleNamespace
from unittest.mock import patch

import leanpaper as lp


class AuditMatching(unittest.TestCase):
    def check_page(self, audit, names):
        expected = [lp.audit_for(audit, d) for d in names]
        theorems = [(SimpleNamespace(data={"decl": d}), None) for d in names]
        seen = []

        def capture(sk, stmt, i, steps, label, verdict):
            seen.append(verdict)
            return ""

        with patch.object(lp, "render_theorem", capture):
            lp.render_page(theorems, "", "", audit)
        self.assertEqual(len(seen), len(expected))
        for d, actual, wanted in zip(names, seen, expected):
            self.assertIs(actual, wanted, d)

    def test_small_pages(self):
        shared = {}
        audit = {"A.x": shared, "B.x": shared, "x.y": {}, "C.x.y": {},
                 "y": {}, "D.z": {}, "E.F.z": {}, "F.q": {}, "r": {}}
        for names in ([], ["x"], ["y", "A.x"], ["q", "q", "y"],
                      ["x", "x.y", "C.x.y", "T.x.y", "F.z", "q", "T.r", "ar", "z"]):
            self.check_page(audit, names)
        self.check_page({"v": {}, "A.B.v": {}}, ["B.v", "missing"])
        self.check_page({}, ["x", "y"])

    def test_large_page(self):
        audit = {f"Ns.t{i}": {"id": i} for i in range(2048)}
        self.check_page(audit, [f"t{i}" for i in range(2048)])


if __name__ == "__main__":
    unittest.main()
