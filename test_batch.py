"""Run with python -m unittest test_batch."""
import tempfile
import unittest
from pathlib import Path
from unittest.mock import call, patch

import leanpaper as lp
import paper


class BatchTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.a = self.root / "A.lean"
        self.b = self.root / "B.lean"
        self.a.write_text("theorem foo := x\nprivate lemma bar := y")
        self.b.write_text("def NS.other := z")
        for directory in [".lake", "lake-packages"]:
            (self.root / directory).mkdir()
            (self.root / directory / "Hidden.lean").write_text("lemma hidden := h")

    def test_discovery(self):
        with patch.object(Path, "read_text", autospec=True, side_effect=Path.read_text) as read:
            self.assertEqual(lp.group_files(self.root, ["foo", "NS.other", "bar"], None),
                             {self.a: ["foo", "bar"], self.b: ["NS.other"]})
            self.assertEqual(read.call_count, 2)
        with self.assertRaises(SystemExit):
            lp.find_file(self.root, "hidden")

    def test_order_and_aliases(self):
        def extract(base, path, names):
            return {name: {"decl": name} for name in names}

        with patch.object(lp, "extract", side_effect=extract) as run, patch.object(
                lp, "Skeleton", side_effect=lambda d, src: d["decl"]):
            names = ["foo", "bar", "NS.other", "foo"]
            self.assertEqual(paper.collect_named(self.root, names, None), names)
            self.assertEqual(run.call_args_list, [call(self.root, self.a, ["foo", "bar"]),
                                                  call(self.root, self.b, ["NS.other"])])
            run.reset_mock()
            names = ["foo", "NS.foo"]
            self.assertEqual(paper.collect_named(self.root, names, Path("A.lean")), names)
            self.assertEqual(run.call_count, 2)

    def test_batch_limits(self):
        names = [f"n{i}" for i in range(35)]
        paths = dict.fromkeys(names, self.a)
        batches = list(paper.declaration_batches(paths, names))
        self.assertEqual([len(batch) for _, batch in batches], [16, 16, 3])
        self.assertEqual([n for _, batch in batches for n in batch], names)
        long = ["x" * 5000, "y" * 4000]
        self.assertEqual(len(list(paper.declaration_batches(dict.fromkeys(long, self.a), long))), 2)

    def test_partial_and_failed_batches(self):
        for result, reason in [({"foo": {}}, "not extracted"),
                               ({"foo": {}, "bar": {"error": "bad proof"}}, "bad proof")]:
            with patch.object(lp, "extract", return_value=result) as run, patch.object(lp, "Skeleton"):
                with self.assertRaisesRegex(SystemExit, "bar: " + reason):
                    paper.collect_named(self.root, ["foo", "bar", "NS.other"], None)
                run.assert_called_once_with(self.root, self.a, ["foo", "bar"])

    def test_interleaved_files_stop_in_request_order(self):
        with patch.object(lp, "extract", side_effect=[{"foo": {}}, SystemExit("failed")]) as run, \
                patch.object(lp, "Skeleton"):
            with self.assertRaisesRegex(SystemExit, "failed"):
                paper.collect_named(self.root, ["foo", "NS.other", "bar"], None)
            self.assertEqual(run.call_args_list, [call(self.root, self.a, ["foo"]),
                                                  call(self.root, self.b, ["NS.other"])])
