"""Finite checks for both physical interpreters and the guest assembler."""
import csv
import itertools
import json
import tempfile
import unittest
from pathlib import Path

from compile_s import TOKENS, physical_table
from universal import FETCH, G, HALT, STATES, SYMBOLS, TABLE, TRAP, encode, layout, program, stacks, step


def export_table(path):
    with open(path, "w", encoding="ascii", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("state", "read", "next", "write", "move"))
        for q, row in enumerate(TABLE):
            for x, (n, c, r) in enumerate(row):
                writer.writerow((STATES[q], SYMBOLS[x], STATES[n], SYMBOLS[c], "LR"[r]))


def export_word_table(path):
    names = STATES + ("start", "emit")
    with open(path, "w", encoding="ascii", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("state", "read", "next", "write", "move", "output"))
        for q, row in enumerate(physical_table()):
            for x, (n, c, r, token) in enumerate(row):
                writer.writerow((names[q], SYMBOLS[x], names[n], SYMBOLS[c], "LR"[r], TOKENS[token]))


HERE = Path(__file__).parent
FLIP = json.loads((HERE / "flip.json").read_text())
REVERSE = json.loads((HERE / "reverse.json").read_text())


def text_region(config):
    cells = layout(config)
    return cells[cells.index("$"):cells.index("#")+1]


class UniversalInterpreter(unittest.TestCase):
    def compare_guest(self, machine, bits, budget):
        # Sparse binary reference tape. One bits have absolute integer coordinates.
        ones = {i for i, b in enumerate(bits) if b == "1"}
        head, state = 0, 0
        compiled = program(machine)
        entries = [i for i, rec in enumerate(compiled) if rec[0] == "popR"]
        self.assertEqual(len(entries), len(machine))
        config = encode(compiled, bits)
        text = text_region(config)
        for k in range(budget+1):
            # Compare at every guest instruction boundary.
            self.assertEqual(text_region(config), text)
            l, r = stacks(config)
            actual = {head-1-i for i, b in enumerate(l) if b == "1"}
            actual.update(head+i for i, b in enumerate(r) if b == "1")
            self.assertEqual(actual, ones)
            if state is None:
                self.assertEqual(config[0], HALT)
                break
            self.assertEqual(config[:2], (FETCH, 1))
            self.assertEqual(config[2][0], G["popR"])
            self.assertEqual(config[3].count(G["."]) - 1, entries[state])
            if k == budget:
                break
            # One guest transition, with no stack or record representation.
            action = machine[state][int(head in ones)]
            if action is None:
                state = None
            else:
                state, write, move = action
                (ones.add if write else ones.discard)(head)
                head += 1 if move == "R" else -1
            for _ in range(100000):
                config = step(config)
                q, _, f, _ = config
                if q in (HALT, TRAP) or (q == FETCH and f[0] == G["popR"]):
                    break
            else:
                self.fail("reference interpreter exceeded the per-step test bound")

    def test_one_state(self):
        actions = [None] + [list(row) for row in itertools.product((None, 0), (0, 1), "LR")]
        for pair in itertools.product(actions, repeat=2):
            for bits in ("", "1", "01", "10"):
                self.compare_guest([list(pair)], bits, 3)

    def test_many_states(self):
        cycle = [[[1, 1, "R"], [2, 0, "L"]],
                 [[2, 0, "L"], [0, 1, "L"]],
                 [[0, 1, "R"], [1, 0, "R"]]]
        for guest in (REVERSE, cycle):
            for bits in ("", "11", "101", "01", "1001"):
                self.compare_guest(guest, bits, 8)

    def test_malformed(self):
        for bad in ([], [[]], [[None, [1, 0, "L"]]], [[None, [None, 2, "R"]]],
                    [[None, [None, 0, "Q"]]], [[None, [False, 0, "L"]]]):
            with self.assertRaises(ValueError):
                program(bad)
        with self.assertRaises(ValueError):
            encode(program(FLIP), "120")

    def test_word_table(self):
        table = physical_table()
        self.assertEqual((len(table), {len(r) for r in table}), (40, {20}))
        with tempfile.TemporaryDirectory() as td:
            out = Path(td)/"table.csv"
            export_word_table(out)
            self.assertEqual(out.read_bytes(), (HERE/"universal-word.csv").read_bytes())

    def test_fixed_table(self):
        self.assertEqual((len(TABLE), {len(r) for r in TABLE}), (38, {20}))
        with tempfile.TemporaryDirectory() as td:
            out = Path(td)/"table.csv"
            export_table(out)
            self.assertEqual(out.read_bytes(), (HERE/"universal.csv").read_bytes())


if __name__ == "__main__":
    unittest.main(verbosity=2)
