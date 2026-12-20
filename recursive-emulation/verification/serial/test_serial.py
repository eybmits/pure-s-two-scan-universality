"""Cross-check a literal S replay against two external tape simulations."""
from array import array
from itertools import product
from pathlib import Path
import json
import os
import random
import subprocess
import tempfile
import unittest

from compile_s import binary, binary_config, compile_s, direct, interpreter, pack, save, STOP

HERE = Path(__file__).parent.resolve()
FLIP = json.loads((HERE / "flip.json").read_text())
GLYPHS = "TG01SB"


def predicted(table, config, n, steps, exact=False):
    """The cost formula uses two stacks of credits. Compare tape symbols
    and outputs with a second implementation using integer coordinates.
    """
    state, direction, focus, back = config
    tape = {i if direction else -i: c for i, c in enumerate(focus)}
    tape.update({-i-1 if direction else i+1: c for i, c in enumerate(back)})
    q = state
    head = 0
    f, g = [(x,0) for x in focus], [(x,0) for x in back]
    p = n+128
    j, times, tokens = 2*n+266, [], ""
    while j <= steps:
        read, debt = f[0] if f else (0,0)
        if state != q or read != tape.get(head,0):
            raise AssertionError("independent tape and oriented stacks disagree")
        q, a, r, _ = table[q][tape.get(head,0)]
        tape[head] = a
        head += 1 if r else -1
        state, write, move, tok = table[state][read]
        i = len(times)
        times.append(j)
        tokens += GLYPHS[tok]
        if tok == STOP and not exact:
            break
        if move != direction:
            f, g = g, [(write, debt+1)] + f[1:]
            cost = 5*n+647+p*(i+1)
        else:
            empty = len(f) < 2
            f, g = f[1:], [(write,1)] + g
            cost = 5*n+656+p*(i+(0 if empty else debt+1))
        direction = move
        j += p+cost
    return times, tokens


class Serial(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.prog = Path(cls.tmp.name) / "run_s"
        cls.file = Path(cls.tmp.name) / "seed"
        cls.compact = Path(cls.tmp.name) / "run_compact"
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-Wall", "-Wextra",
                        "-Werror", "-pedantic", "-O2", str(HERE / "run_compact.cpp"),
                        "-o", str(cls.compact)], check=True)
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-Wall", "-Wextra",
                        "-Werror", "-pedantic", "-O2", str(HERE / "run_s.cpp"),
                        "-o", str(cls.prog)], check=True)

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def inspect(self, source, limit, exact=False, each=False, slots=None, forward=False):
        table, config = source
        n, edges = compile_s(table, config, slots=slots)
        save(self.file, edges)
        args = [self.prog, self.file, "--slots", str(n), "--limit", str(limit),
                "--trace", "--literal"]
        if exact:
            args.append("--exact")
        if each:
            args.append("--check-each")
        if forward:
            args.append("--forward")
        actual = json.loads(subprocess.check_output(args))
        # Only after running the S file do we calculate the external references.
        times, tokens = predicted(table, config, n, limit, exact)
        self.assertEqual(actual["tokens"], tokens)
        self.assertEqual(actual["receipts"], times)
        self.assertEqual(actual["steps"], times[-1] if "T" in tokens and not exact else limit)
        self.assertEqual(actual["beacon"], "T" in tokens)
        self.assertLessEqual(actual["visits"], 4*actual["steps"]+3)
        return actual

    def test_wolfram_paths(self):
        """Check the two end-to-end Paths.wls cases independently."""
        table = [[(1, 0, 1, 4), (0, 1, 1, 0)], [(0, 0, 1, 2), (1, 1, 1, 3)]]
        for k, count, steps, answer in ((1, 15334, 3646, "0"), (2, 15347, 5042, "01")):
            source = (table, (0, 1, [0] + [1]*k + [0, 1], []))
            n, edges = compile_s(*source)
            self.assertEqual((n, len(edges)//2), (10, count))
            before = self.inspect(source, steps-1)
            self.assertFalse(before["beacon"])
            seen = self.inspect(source, 7000)
            self.assertEqual((seen["steps"], seen["answer"]), (steps, answer))
            self.assertEqual(seen["tokens"], "S" + "1"*k + "0T")

    def test_local_readout(self):
        tiny = direct(json.loads((HERE / "tiny.json").read_text()))
        carry = direct(json.loads((HERE / "carry.json").read_text()))
        p = (HERE / "complement.bits").read_text().strip()
        cases = [(tiny, 0), (tiny, 5446), (tiny, 5447), (carry, 20000),
                 (interpreter(FLIP, "0"), 1200000), (interpreter(FLIP, "1"), 5000000),
                 (interpreter(FLIP, "0", report=False), 700000)]
        cases += [(binary(p, bit), 1000000) for bit in "01"]
        for source, limit in cases:
            original = self.inspect(source, limit, forward=True)
            slots = compile_s(*source)[0]
            args = [self.compact, self.file, str(slots), str(limit), "--trace"]
            actual = json.loads(subprocess.check_output(args))
            self.assertEqual(actual, {k: original[k] for k in actual})
        # Other token types, including bad and stop outside a frame.
        for tok in range(6):
            source = ([[(0, 0, 0, tok)]], (0, 1, [], []))
            original = self.inspect(source, 1600, forward=True)
            args = [self.compact, self.file, "6", "1600", "--trace"]
            actual = json.loads(subprocess.check_output(args))
            self.assertEqual(actual, {k: original[k] for k in actual})

    def test_tiny(self):
        tiny = direct(json.loads((HERE / "tiny.json").read_text()))
        a = self.inspect(tiny, 10000, each=True)
        self.assertEqual(a["tokens"], "S110T")
        self.assertEqual(a["answer"], "01")
        b = self.inspect(tiny, a["steps"]-1)
        self.assertFalse(b["beacon"])
        self.assertIsNone(b["answer"])
        self.assertEqual(self.inspect(tiny, 12000, exact=True)["answer"], "01")

    def test_first_step(self):
        table = [[(0,0,0,STOP)]]
        for k in (0,1,277,278,279):
            hit = self.inspect((table,(0,1,[],[])),k,exact=True,each=True)
            self.assertEqual(hit["pending"], int(k==277))

    def test_binary_tables(self):
        # Exhaust all one-state binary write-and-move tables.
        for r0,r1 in product(product(range(2),repeat=2),repeat=2):
            table = [[(0,*r0,2),(0,*r1,3)]]
            for w in ([],[0],[1],[1,0,0,1]):
                self.inspect((table,(0,1,w,[])),16000,exact=True)

    def test_mixed(self):
        rng = random.Random(217)
        for k in range(24):
            q,g = 1+rng.randrange(3), 1+rng.randrange(3)
            row = lambda: [(rng.randrange(q),rng.randrange(g),rng.randrange(2),
                            rng.randrange(6)) for _ in range(g)]
            stack = lambda: [rng.randrange(g) for _ in range(rng.randrange(7))]
            table = [row() for _ in range(q)]
            self.inspect((table,(rng.randrange(q),k%2,stack(),stack())),22000,True,slots=24+k)

    def test_separate_interpreter(self):
        for word, answer, first in (("0","1",949413),("1","0",4657635)):
            source = interpreter(FLIP,word)
            hit = self.inspect(source,first+1)
            self.assertEqual(hit["answer"],answer)
            self.assertEqual(hit["steps"],first)
            if word == "0":
                self.assertIsNone(self.inspect(source,first-1)["answer"])
                self.assertEqual(self.inspect(source,first+30000,exact=True)["answer"],answer)
        halt = self.inspect(interpreter(FLIP,"0",False),640000)
        self.assertTrue(halt["beacon"])
        self.assertEqual(halt["steps"],630058)
        self.assertIsNone(halt["answer"])  # the 38-state test emits no word frame

    def test_increment(self):
        spec = json.loads((HERE / "carry.json").read_text())
        for size in range(6):
            for x in range(1 << size):
                spec["focus"] = [1+((x >> i) & 1) for i in range(size)]
                job = self.inspect(direct(spec), 70000)
                self.assertEqual(job["answer"], format(x+1, f"0{size+1}b")[::-1])

    def test_loop_prefix(self):
        # One self-looping guest. The bounded observation alone says
        # nothing about the infinite future.
        loop = [[[0,0,"R"], [0,1,"R"]]]
        job = self.inspect(interpreter(loop, "0"), 1250000)
        self.assertFalse(job["beacon"])
        self.assertIsNone(job["answer"])

    def test_fixed_binary_loader(self):
        p = pack(("pushL0", "^", "!", ".", "pushL1", "!", "!", "#"))
        self.assertEqual(p, "11111111111111110111111111011111111011111011111111111111111011111111011111111011110")
        source = binary(p, "101")
        report = self.inspect(source, 360000, forward=True)
        self.assertEqual(report["answer"], "01")
        self.assertEqual(report["steps"], 329173)
        self.assertEqual(self.inspect(source, 360000)["answer"], "10")
        self.assertEqual(binary_config("1"*20+p+"111", "101"), source[1])

    def test_binary_loader_symbols(self):
        from tape_view import SYMBOLS
        cfg = binary_config(pack(SYMBOLS), "01")
        self.assertEqual(cfg[2][:20], tuple(range(20)))
        self.assertEqual(cfg[2][20:], tuple(1+int(b) for b in "0101101101111"))
        self.assertEqual(len(binary_config("", "")[2]), 8)
        with self.assertRaises(ValueError):
            binary_config("10X", "0")

    def test_errors(self):
        self.file.write_bytes(b"bad")
        cmd = [self.prog, self.file, "--slots", "6"]
        self.assertIn(b"invalid file length",subprocess.run(cmd,capture_output=True).stderr)
        save(self.file,array("I",[1,0]))
        self.assertIn(b"non-backward",subprocess.run(cmd,capture_output=True).stderr)
        with self.assertRaises(ValueError):
            compile_s([[(0,0,0,0)]],(0,1,[],[]),slots=5)


if __name__ == "__main__":
    unittest.main(verbosity=2)
