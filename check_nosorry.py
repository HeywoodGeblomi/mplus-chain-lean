#!/usr/bin/env python3
"""Fail if any listed Lean file uses sorry/admit/native_decide or declares axiom/opaque.
Line comments, nested block comments and string literals are ignored."""
import re, sys

def strip(src):
    out, i, depth = [], 0, 0
    n = len(src)
    while i < n:
        if src.startswith("/-", i):
            depth += 1; i += 2; out.append(" ")
        elif src.startswith("-/", i) and depth > 0:
            depth -= 1; i += 2; out.append(" ")
        elif depth > 0:
            i += 1
        elif src.startswith("--", i):
            j = src.find("\n", i)
            i = n if j < 0 else j
        elif src[i] == '"':
            i += 1
            while i < n and src[i] != '"':
                i += 2 if src[i] == "\\" else 1
            i += 1
            out.append(" ")
        else:
            out.append(src[i]); i += 1
    return "".join(out)

bad = False
for f in sys.argv[1:]:
    code = strip(open(f, encoding="utf-8").read())
    for m in re.finditer(r"\b(sorry|admit|native_decide)\b|(^|\n)\s*(axiom|opaque)\s", code):
        print(f"{f}: forbidden token {m.group(0).strip()!r}")
        bad = True
print("no-sorry check:", "FAIL" if bad else "OK")
sys.exit(1 if bad else 0)
