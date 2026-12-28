#!/usr/bin/env python3
"""Extract the weight table w_y (y mod 3^8) from the Lean file Coverage/ShadeTable.lean.

Written for the technical report, independently of the research code. Decoding, as in the
Lean definitions creditRaw/credit:  w_y = (triPanel(r // 256) >> (20*(r % 256))) mod 2^20,
r = y mod 6561, where triPanel(j) is a complete binary if-tree on j whose leaves (hexadecimal
literals) appear in the source in the order j = 0, 1, ..., 31.
Usage: python3 -I extract_weight_table.py ShadeTable.lean > weight_table_mod6561.txt
"""
import re, sys
src = open(sys.argv[1]).read()
body = src[src.index("def triPanel"):src.index("def creditRaw")]
leaves = [int(h, 16) for h in re.findall(r"0x([0-9a-fA-F]+)", body)]
assert len(leaves) == 32, len(leaves)
for y in range(6561):
    print(y, (leaves[y // 256] >> (20 * (y % 256))) % (1 << 20))
