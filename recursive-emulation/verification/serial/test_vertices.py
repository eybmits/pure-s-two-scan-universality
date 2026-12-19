"""Configuration quotient checks with an absolute-position tape reference."""
from itertools import product
from pathlib import Path
import tempfile
import random
import unittest
import json

from compile_s import compile_s, direct, save
from run_forks import Tree


def vertex_reference(tables, cfg, w):
    q, d, front, back = cfg
    data = {i if d else -i: c for i, c in enumerate(front)}
    data.update({-i-1 if d else i+1: c for i, c in enumerate(back)})
    h = 0
    tokens = ""
    for bit in w:
        q, c, move, tok = tables[int(bit)][q][data.get(h, 0)]
        tokens += "TG01SB"[tok]
        data[h] = c
        h += 1 if move else -1

    places = [i for i in data if data[i]]
    lo, hi = min([h] + places), max([h] + places)
    return (q, [data.get(i, 0) for i in range(h-1, lo-1, -1)], data.get(h, 0),
            [data.get(i, 0) for i in range(h+1, hi+1)]), tokens


def tables_of(spec):
    a, cfg = direct(spec)
    return (a, direct(dict(spec, table=spec["second"]))[0]), cfg


def load_spec(name):
    return tables_of(json.loads(Path(__file__).with_name(name).read_text()))


def build(tables, cfg):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)/"seed"
        n, data = compile_s(tables[0], cfg, second=tables[1], vertices=True)
        save(path, data)
        return Tree(path, n)


class Vertices(unittest.TestCase):
    def follow(self, example, w):
        tables, cfg = example
        t = build(tables, cfg)
        self.assertEqual(t.current(), (None, cfg))
        result = []
        for i, bit in enumerate(w):
            history = w[:i+1]
            t.perform(history)
            choice, state = t.current()
            expected, transcript = vertex_reference(tables, cfg, history)
            self.assertEqual(choice, int(bit))
            self.assertEqual(t.vertex(state), expected)
            self.assertEqual("".join(v[0] for v in t.scan().values()), transcript)
            result.append((state, expected))
        return result

    def test_merge_and_split(self):
        z = load_spec("merge.json")
        a = self.follow(z, "000")
        b = self.follow(z, "110")
        self.assertNotEqual(a[0][1], b[0][1])
        self.assertNotEqual(a[1][0], b[1][0])
        self.assertEqual(a[1][1], b[1][1])
        self.assertEqual(a[2][1], b[2][1])

    def test_self_loop(self):
        z = tables_of({"focus": [], "table": [[[0,0,"L","0"]]], "second": [[[0,0,"R","1"]]]})
        for _, v in self.follow(z, "0011001"):
            self.assertEqual(v, (0, [], 0, []))

    def test_every_line(self):
        z = load_spec("branches.json")
        for w in product("01", repeat=4):
            self.follow(z, "".join(w))

    def test_random_vertices(self):
        rng = random.Random(202612)
        for k in range(12):
            q, g = rng.randrange(1,4), rng.randrange(1,4)
            def row():
                return [(rng.randrange(q), rng.randrange(g), rng.randrange(2),
                         rng.randrange(6)) for _ in range(g)]
            tables = tuple([row() for _ in range(q)] for _ in range(2))
            def stack():
                return [rng.randrange(g) for _ in range(rng.randrange(6))]
            z = tables, (rng.randrange(q), k%2, stack(), stack())
            self.follow(z, "".join(rng.choices("01", k=8)))

    def test_malformed(self):
        with self.assertRaisesRegex(ValueError, "two tables"):
            compile_s([[(0,0,0,0)]],(0,1,[],[]),vertices=True)
