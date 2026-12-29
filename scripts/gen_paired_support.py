#!/usr/bin/env python3
"""Generate the paired-response support-label Lean data from the exported cells."""

import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT.parent / "unfer" / "target" / "phi4_paired_response_cells.json"
OUT = ROOT / "BookProof" / "Phi4" / "ChapterScalarPairedSupport.lean"


def nonzero(v):
    return v["re"]["mantissa"] != 0 or v["im"]["mantissa"] != 0


def main():
    cells = json.loads(DATA.read_text())
    labels = cells["base"]["label_occupations"]
    rows = [
        i
        for i in range(450)
        if any(nonzero(cells["base"]["basis_V"][i][j]) for j in range(5))
    ]
    occs = [labels[i] for i in rows]
    assert len(rows) == 210
    # The other two cells have exactly the same support rows.
    for name in ("coupled", "spread"):
        other = [
            i
            for i in range(450)
            if any(nonzero(cells[name]["basis_V"][i][j]) for j in range(5))
        ]
        assert other == rows

    row_list = ", ".join(str(i) for i in rows)
    occ_list = ",\n  ".join(
        f"occF {a} {b} {c} {d}" for a, b, c, d in occs
    )
    support = f"""import BookProof.Phi4.ChapterScalarPairedResponseWindow
import BookProof.Phi4.ChapterScalarLiveMatrixImageA

/-!
# Support labels of the paired-response cells (`X3c`)

The three exported `C = 12, m = 6` response cells share the same `210`
nonzero rows in their Krylov basis columns.  This module records that support
as explicit `Fin 210 → Fin 450` / occupation data and identifies it with the
`pairedWindowOcc` window.
-/

namespace BookProof.Phi4.PairedResponseSupport

open BookProof.Phi4
open BookProof.Phi4.PairedResponseWindow
open BookProof.Phi4.LiveMatrix

/-- The `210` rows supporting the paired-response Krylov basis columns. -/
def pairedSupportRows : Fin 210 → Fin 450 :=
  ![{row_list}]

/-- The occupations of those `210` rows. -/
def pairedSupportFun : Fin 210 → Occ :=
  ![
  {occ_list}
  ]

theorem pairedSupportRows_injective : Function.Injective pairedSupportRows := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem pairedSupportOcc_eq :
    ∀ r : Fin 210,
      pairedWindowOcc (pairedSupportRows r) = toF (pairedSupportFun r) := by
  intro r
  fin_cases r <;> rfl

end BookProof.Phi4.PairedResponseSupport
"""
    OUT.write_text(support)
    print(f"wrote {OUT} ({len(rows)} support rows)")


if __name__ == "__main__":
    main()
