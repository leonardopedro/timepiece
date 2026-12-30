import BookProof.Phi4.ChapterScalarPairedBmidMat
import BookProof.Phi4.ChapterScalarPairedResidual

/-!
# Literal residual matrices for the paired-response cells

These definitions replace the noncomputable action matrix `pairedBmidQI` by
its literal component-row form in the finite residual matrix.
-/

namespace BookProof.Phi4.PairedAction

open BookProof.Phi4
open BookProof.Phi4.LiveMatrix
open BookProof.Phi4.PairedResponseWindow
open BookProof.Phi4.PairedResponseSupport
open BookProof.Phi4.PairedResponsePath
open BookProof.Phi4.PairedResponse

noncomputable def pairedBaseRLit : Mat 450 5 :=
  pairedVG pairedBaseBasis pairedBaseG +
    (qi 0 1) • (pairedBmidLitBase * pairedVs pairedBaseBasis)

noncomputable def pairedCoupledRLit : Mat 450 5 :=
  pairedVG pairedCoupledBasis pairedCoupledG +
    (qi 0 1) • (pairedBmidLitCoupled * pairedVs pairedCoupledBasis)

noncomputable def pairedSpreadRLit : Mat 450 5 :=
  pairedVG pairedSpreadBasis pairedSpreadG +
    (qi 0 1) • (pairedBmidLitSpread * pairedVs pairedSpreadBasis)

lemma pairedBaseRmat_eq_lit :
    pairedRmat 1 1 pairedBaseBasis pairedBaseG = pairedBaseRLit := by
  unfold pairedRmat pairedMmid pairedBaseRLit
  rw [pairedBmidQI_base_eq_lit]

lemma pairedCoupledRmat_eq_lit :
    pairedRmat (11 / 10) 1 pairedCoupledBasis pairedCoupledG =
      pairedCoupledRLit := by
  unfold pairedRmat pairedMmid pairedCoupledRLit
  rw [pairedBmidQI_coupled_eq_lit]

lemma pairedSpreadRmat_eq_lit :
    pairedRmat 1 (3 / 2) pairedSpreadBasis pairedSpreadG =
      pairedSpreadRLit := by
  unfold pairedRmat pairedMmid pairedSpreadRLit
  rw [pairedBmidQI_spread_eq_lit]

end BookProof.Phi4.PairedAction
