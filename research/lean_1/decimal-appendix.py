from pathlib import Path
w=Path(__file__).parent
txt=(w/'cunningham-primes.txt').read_text()
import re
def insert(rows):
 for m in re.finditer(r'^\s*(\d+)\s+10,(\d+)([+LM])\s+P\s+([0-9 ][0-9 ]*(?:\n\s{12,}[0-9 ][0-9 ]*)*)',txt,re.M):
  n=int(m[2]);digits=''.join(m[4].split())
  if n in rows and len(digits)==int(m[1]):rows[n].append(int(digits))

