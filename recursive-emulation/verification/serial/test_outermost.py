"""Direct root, left, right reduction on exactly the serial example files."""
from pathlib import Path
import tempfile
import unittest

from check_seeds import samples
from run_forks import Tree


def leftmost(t):
    current = t.root
    parents = []
    while True:
        if not t.live[current]:
            raise RuntimeError("normal form")
        l, r = t.nodes[current]
        if t.left(l) and not t.left(t.left(l)):
            a, b = t.first(l), t.rest(l)
            current = t.app(t.app(a, r), t.app(b, r))
            break
        if t.live[l]:
            parents.append((False, r))
            current = l
        else:
            parents.append((True, l))
            current = r
    depth = len(parents)
    for right, sibling in reversed(parents):
        current = t.app(sibling, current) if right else t.app(current, sibling)
    t.root = current
    return depth


class Outermost(unittest.TestCase):
    def test_silence(self):
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            samples(directory)
            depths = None
            for name, slots in (("wl", 6), ("tiny", 22), ("carry", 18), ("branches", 10)):
                t = Tree(directory / (name + ".sdag"), slots)
                # Does any descendant match a receipt, including the node itself?
                present = [False]
                pattern = []
                for i in range(513):
                    for j in range(len(present), len(t.nodes)):
                        l, r = t.nodes[j]
                        present.append(present[l] or present[r] or t.badge(l) is not None)
                    self.assertFalse(present[t.root], (name, i))
                    if i < 512:
                        pattern.append(leftmost(t))
                if depths is None:
                    depths = pattern
                self.assertEqual(depths, pattern)
            self.assertEqual(depths[:25], list(range(25)))


if __name__ == "__main__":
    unittest.main()
