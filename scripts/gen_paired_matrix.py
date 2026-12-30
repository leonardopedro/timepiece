#!/usr/bin/env python3
"""Generate the rational sqrt table for the paired-response action data."""
import math
import re
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SUPPORT = ROOT / "BookProof/Phi4/ChapterScalarPairedSupport.lean"
OUT = ROOT / "BookProof/Phi4/ChapterScalarPairedSqrt.lean"

text = SUPPORT.read_text()
block = text.split("def pairedSupportFun : Fin 210 → Occ :=", 1)[1]
block = block.split("set_option", 1)[0]
occs = [tuple(map(int, m.groups())) for m in re.finditer(
    r"occF\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)", block)]
assert len(occs) == 210, len(occs)

def lop2(t, i, a):
    out = []
    b = list(a)
    b[i] += 2
    out.append((tuple(b), Fraction(1)))
    out.append((a, t * (a[i] + 1) + t * a[i]))
    b = list(a)
    b[i] = max(0, b[i] - 2)
    out.append((tuple(b), t * t * a[i] * max(0, a[i] - 1)))
    return out

def x2m1(i, a):
    return lop2(1, i, a) + [(a, Fraction(-1))]

def scale(c, terms):
    return [(b, c * v) for b, v in terms]

def apply(op, terms):
    out = []
    for a, v in terms:
        out.extend(scale(v, op(a)))
    return out

def wall(a):
    return apply(lambda b: x2m1(0, b), x2m1(0, a))

def cross(i, a):
    return apply(lambda b: lop2(1, i, b), lop2(1, 0, a))

def ham(a):
    return (scale(Fraction(-1, 8), lop2(-1, 0, a))
            + scale(Fraction(1, 4), wall(a))
            + scale(Fraction(1, 2), cross(1, a) + cross(2, a) + cross(3, a)))

def fprod(a):
    z = 1
    for x in a:
        z *= math.factorial(x)
    return z

pairs = set()
for a in occs:
    fa = fprod(a)
    for b, _ in ham(a):
        pairs.add((fprod(b), fa))
pairs = sorted(pairs)
print("unique pairs", len(pairs))

DEN_BITS = 96
DEN = 1 << DEN_BITS

def rat_str(x: Fraction) -> str:
    if x.denominator == 1:
        return f"(({x.numerator} : ℚ) / 1)"
    return f"(({x.numerator} : ℚ) / {x.denominator})"

rows = []
for num, den in pairs:
    r = Fraction(num, den)
    n = r.numerator * DEN * DEN
    q = (n // r.denominator)
    lo = math.isqrt(q)
    hi = lo if lo * lo * r.denominator >= n else lo + 1
    assert lo * lo * r.denominator <= n <= hi * hi * r.denominator
    l = Fraction(lo, DEN)
    u = Fraction(hi, DEN)
    rows.append((num, den, l, u))
    assert l * l * den <= num <= u * u * den

lines = [
    "import BookProof.Phi4.ChapterScalarPairedAction",
    "",
    "set_option maxHeartbeats 0",
    "",
    "/-! Rational `sqrt` table for the paired-response action coefficients. -/",
    "",
    "namespace BookProof.Phi4.PairedAction",
    "",
    "open BookProof.Phi4.LiveMatrix",
    "",
    "def pairedSqrtPairEntryOK (e : (ℕ × ℕ) × ℚ × ℚ) : Bool :=",
    "  let num := e.1.1",
    "  let den := e.1.2",
    "  decide (0 < den) && decide (0 ≤ e.2.1) && decide (0 ≤ e.2.2) &&",
    "    decide (e.2.1 ^ 2 * (den : ℚ) ≤ (num : ℚ)) &&",
    "    decide ((num : ℚ) ≤ e.2.2 ^ 2 * (den : ℚ))",
    "",
    "def pairedSqrtPairTable : List ((ℕ × ℕ) × ℚ × ℚ) := [",
]
for k, (num, den, l, u) in enumerate(rows):
    comma = "," if k + 1 < len(rows) else ""
    lines.append(f"  (({num}, {den}), {rat_str(l)}, {rat_str(u)}){comma}")
lines += [
    "]",
    "",
    "lemma pairedSqrtPairTableOK :",
    "    pairedSqrtPairTable.all pairedSqrtPairEntryOK = true := by",
    "  decide +kernel",
    "",
    "lemma pairedSqrtPairTableWidthOK :",
    "    pairedSqrtPairTable.all (fun e => decide (e.2.2 - e.2.1 ≤ (1 : ℚ) / 2 ^ 96)) = true := by",
    "  decide +kernel",
    "",
    "end BookProof.Phi4.PairedAction",
    "",
]
OUT.write_text("\n".join(lines))
print("wrote", OUT, "lines", len(lines))
