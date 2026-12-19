"""Cross-check every displayed tape and label against physical tape steps."""
from pathlib import Path
import itertools
import json
import random
import tempfile
import unittest

from compile_s import compile_s, direct, save
from run_forks import Tree


def reference(tables, cfg, w):
    q, d, focus, back = cfg
    for bit in w:
        table = tables[int(bit)]
        next_q, c, move, tok = table[q][focus[0] if focus else 0]
        before = (q, d, focus, back)
        if move == d:
            focus, back = focus[1:], [c]+back
        else:
            focus, back = back, [c]+focus[1:]
        q, d = next_q, move
    return ("TG01SB"[tok], before)


class Forks(unittest.TestCase):
    def setUp(self):
        spec = json.loads(Path(__file__).with_name("branches.json").read_text())
        table, self.cfg = direct(spec)
        self.tables = (table, direct(dict(spec, table=spec["second"]))[0])

    def build(self):
        with tempfile.TemporaryDirectory() as tmp:
            file = Path(tmp)/"seed"
            n, data = compile_s(self.tables[0], self.cfg, second=self.tables[1])
            save(file, data)
            return Tree(file, n)

    def verify(self, t, words, line, restart=False):
        expected = {}
        for w in words:
            t.perform(w, line=line, restart=restart)
            expected[w] = reference(self.tables, self.cfg, w)
            self.assertEqual(t.scan(), expected)

    def test_interleavings(self):
        # Reveal all 62 edges through level five in two different orders.
        rng = random.Random(199)
        words = ["".join(w) for k in range(1,6) for w in itertools.product("01",repeat=k)]
        t = self.build()
        self.verify(t, words, False)
        todo, mixed = ["0","1"], []
        while todo:
            w = todo.pop(rng.randrange(len(todo)))
            mixed.append(w)
            if len(w) < 5:
                todo.extend([w+"0", w+"1"])
        v = self.build()
        self.verify(v, mixed, False)
        self.assertEqual(t.scan(),v.scan())
        self.assertEqual(t.steps,v.steps)

    def test_all_lines(self):
        for line in itertools.product("01",repeat=4):
            self.verify(self.build(), ["".join(line[:i+1]) for i in range(len(line))], True)

    def test_single_history(self):
        t = self.build()
        self.verify(t, ["1","11","110"],True)
        with self.assertRaisesRegex(ValueError,"committed"):
            t.perform("0")
        with self.assertRaisesRegex(ValueError,"committed"):
            t.perform("10")

    def test_root_restart(self):
        t = self.build()
        v = self.build()
        self.verify(t, ["0","1","11"],False)
        self.verify(v, ["0","1","11"],False,restart=True)
        self.assertEqual(t.scan(),v.scan())
        self.assertEqual(t.steps,v.steps)
        self.assertEqual(v.steps,1536)

    def test_distinct_labels(self):
        rng = random.Random(1971)
        for k in range(8):
            q, g = 1+rng.randrange(3), 1+rng.randrange(3)
            row = lambda: [(rng.randrange(q),rng.randrange(g),rng.randrange(2),
                            rng.randrange(6)) for _ in range(g)]
            self.tables = tuple([row() for _ in range(q)] for _ in range(2))
            stack = lambda: [rng.randrange(g) for _ in range(rng.randrange(5))]
            self.cfg = (rng.randrange(q),k%2,stack(),stack())
            self.verify(self.build(), ["0","1","11","00","111","10","000","01","011","0110"],False)


if __name__ == "__main__":
    unittest.main(verbosity=2)
