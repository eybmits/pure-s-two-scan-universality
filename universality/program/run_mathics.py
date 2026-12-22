"""Runs a Wolfram Language script in the free interpreter Mathics3.

    python3 run_mathics.py SExamples.wls

A definition without patterns, such as f[3] = 5, is stored in a hash table here, as in a Wolfram
kernel. Mathics tries such definitions one after the other, which takes too long for the large
terms of this program. Nothing else is changed, and the installed program is not modified."""
import os, sys, threading
os.environ.setdefault("MATHICS_MAX_RECURSION_DEPTH", "100000")
from mathics.core.atoms import Integer, String
from mathics.core.definitions import Definition
from mathics.core.expression import Expression
from mathics.core.rules import Rule
from mathics.core.symbols import Symbol

PATTERNS = {"System`" + x for x in (
    "Blank BlankSequence BlankNullSequence Pattern Alternatives Repeated RepeatedNull Except "
    "PatternTest Condition Optional HoldPattern Verbatim OptionsPattern Longest Shortest "
    "PatternSequence OrderlessPatternSequence KeyValuePattern").split()}

def key(e):
    """A Python value that is equal for equal expressions, or None if there may be a pattern."""
    if isinstance(e, (Integer, String)): return type(e).__name__, e.value
    if isinstance(e, Symbol): return e.name
    if not isinstance(e, Expression): return None
    parts = [key(x) for x in (e.head, *e.elements)]
    return None if None in parts or parts[0] in PATTERNS else tuple(parts)

class Table:
    """Stands at the beginning of a list of rules and answers for all rules without patterns."""
    def __init__(self): self.values = {}
    def apply(self, expression, evaluation, fully=True, **options):
        return self.values.get(key(expression))

original = Definition.add_rule_at
def add_rule_at(self, rule, position):
    if position not in ("downvalues", "subvalues"): return original(self, rule, position)
    rules = self.get_values_list(position)
    table = rules.pop(0) if rules and isinstance(rules[0], Table) else None
    k = key(rule.pattern.expr) if type(rule) is Rule else None
    if k is None or rule.replace.has_form("System`Condition", 2):
        original(self, rule, position)
    else:
        table = table or Table()
        table.values[k] = rule.replace
    if table: rules.insert(0, table)
    return True
Definition.add_rule_at = add_rule_at

def main():
    from mathics.__main__ import main as mathics
    sys.argv = ["mathics", "-q", "-f", sys.argv[1]]
    try: mathics()
    except SystemExit: pass

if __name__ == "__main__":
    sys.setrecursionlimit(10**6)
    threading.stack_size(1 << 29)
    thread = threading.Thread(target=main)
    thread.start(); thread.join()
