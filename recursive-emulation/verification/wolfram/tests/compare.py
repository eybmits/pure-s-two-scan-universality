"""Cross-check every reported fixture field against the Python reducer."""
from pathlib import Path
import ast, re, sys

directory = Path(__file__).resolve().parents[1]
src = Path(sys.argv[1]).resolve()
sys.path.insert(0,str(src))
import port_demo as p

assert (src/"head-algebra.txt").read_bytes() == (directory/"head-algebra.txt").read_bytes()
raw = (directory/"mathics.log").read_text()
assert "PASS  6 whole-tree router cases." in raw
records = re.findall(r"^(PI|PO)  key=(\d+)  seedLeaves=(\d+)  firstRound=(\d+)  openRows=(\{.*?\})  callLeaves=(\d+)  firstTreeLeaves=(\d+)  checkedThrough=(\d+)  offInterfaceScan=(\{.*\})$", raw, re.MULTILINE)
assert len(records) == 6
def read(s):
 return ast.literal_eval(s.replace("{","[").replace("}","]"))
for index, (order,key,seed,first,rows,call,tree,last,scan) in enumerate(records):
 key = int(key)
 assert (key,order)==(index//2,"PO" if index%2 else "PI")
 t,exp=p.build(3,key)
 assert t.size == int(seed)
 assert int(last)==int(first)+3
 seen=set()
 for i in range(int(last)+1):
  vis = p.common(t,3)
  hit = [j for j,v in enumerate(vis) if v is not None]
  assert hit == ([] if i < int(first) else read(rows))
  if i==int(first):
   assert vis[key] is exp[key]
   assert (vis[key].size,t.size)==(int(call),int(tree))
  for j in range(3):
   for d in range(1,8):
    if p.route(t,"R"*j+"L"+"R"*d+"LRRL") is exp[j]:
      seen.add((j,d))
  t=p.sweep(t,order=="PO")
 assert [list(pair) for pair in sorted(seen)] == read(scan)
 print(f"{order} key {key} agrees, rounds 0 through {last}")
print("All six results match port_demo.py.")
