"""Check the supplied matrix against the finite Lean cases, and test the S equation."""
from itertools import product
from pathlib import Path
import re

here = Path(__file__).resolve().parent
src = (here.parent / 'formal' / 'StarlingAlgebra.lean').read_text()
matrix = [[int(x) for x in line.split()] for line in (here / 'head-algebra.txt').read_text().splitlines()]
states = range(35)
if len(matrix) != 35 or any(len(row) != 35 or not set(row).issubset(states) for row in matrix):
    raise ValueError('Expected a 35 by 35 matrix on states 0 through 34')


def cases(name, kind):
    block = src.split('def ' + name + ' ', 1)[1].split('\n\n', 1)[0]
    values = {}
    for line in block.splitlines():
        if '=>' not in line:
            continue
        lhs, rhs = line.split('=>')
        keys = states if '_' in lhs else map(int, re.findall(r'\.q(\d+)', lhs))
        out = int(re.fullmatch(kind, rhs.strip()).group(1))
        for key in keys:
            values.setdefault(key, out)
    return [values[i] for i in states]


columns = [cases('act'+str(i), r'\.q(\d+)') for i in range(15)]
selector = cases('mul', r'act(\d+) x')
for x, y in product(states, repeat=2):
    if matrix[x][y] != columns[selector[y]][x]:
        raise ValueError(f'Entry mismatch at row {x}, column {y}')
print('All 1,225 entries agree with the compressed Lean table.')
for x, y, z in product(states, repeat=3):
    left = matrix[matrix[matrix[0][x]][y]][z]
    right = matrix[matrix[x][z]][matrix[y][z]]
    if left != right:
        raise ValueError(f'Failed S identity on {(x, y, z)}')
print('All 42,875 instances of the S identity hold.')
lock = 0
for _ in range(4):
    lock = matrix[matrix[0][lock]][0]
if lock != 23 or set(matrix[23] + matrix[34]) != {34}:
    raise ValueError('Guard test failed')
if 34 in matrix[0] or any(34 in matrix[matrix[0][x]] for x in states):
    raise ValueError('A partial S application has value 34')
print('The guard has value 23. The two absorbing rows and all partial applications pass.')

