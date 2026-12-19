"""Typeset the 15 distinct columns of the 35-state certificate in Lean order."""
from pathlib import Path
import re
root = Path(__file__).resolve().parent
matrix = [[int(v) for v in row.split()] for row in
          (root.parent/'verification/head-algebra.txt').read_text().splitlines()]
source = (root.parent/'formal/StarlingAlgebra.lean').read_text()
index = {}
for line in source.split("def mul ",1)[1].split("\n\n")[0].splitlines():
    if "=>" not in line:
        continue
    lhs, rhs = line.split('=>')
    for j in (range(35) if '_' in lhs else map(int,re.findall(r'\.q(\d+)',lhs))):
        index.setdefault(j, int(re.fullmatch(r'act(\d+) x',rhs.strip()).group(1)))
cols = [next(j for j in range(35) if index[j] == k) for k in range(15)]
assert all(matrix[i][j]==matrix[i][cols[index[j]]] for i in range(35) for j in range(35))
def row(xs):
    return ' & '.join(str(x) for x in xs) + r' \\'
numbers = []
for i in range(35):
    lead = r'\rowcolor{dots}' if i in (0,23,34) else (r'\rowcolor{ice}' if i%2 else '')
    numbers.append(lead + row([r'\bfseries '+str(i)] + [matrix[i][j] for j in cols]))
(root/'sections/algebra-rows.tex').write_text('\n'.join(numbers)+'\n')
legend = []
for start, stop in [(0,18),(18,35)]:
    legend.extend([row(['$j$']+list(range(start,stop))),
                   row(['$b(j)$']+[index[j] for j in range(start,stop)])])
    if not start: legend.append(r'\midrule')
(root/'sections/algebra-index.tex').write_text('\n'.join(legend)+'\n')
