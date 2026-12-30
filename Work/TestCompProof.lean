import BookProof.Phi4.ChapterScalarPairedCompRows0
namespace BookProof.Phi4.PairedAction
open BookProof.Phi4
open BookProof.Phi4.LiveMatrix
open BookProof.Phi4.PairedResponseWindow
open BookProof.Phi4.PairedResponseSupport
example :
    (groupPairsFin (rowFastTerms pairedLTerms ⟨0, by norm_num⟩),
      groupPairsFin (rowFastTerms pairedWTerms ⟨0, by norm_num⟩),
      groupPairsFin (rowFastTerms pairedCTerms ⟨0, by norm_num⟩)) =
      ([(0, (1 / 8 : ℚ)), (1, (-224091083899144559674927752909 : ℚ) / 1267650600228229401496703205376)],
       [(0, (1 / 2 : ℚ)), (1, (224091083899144559674927752909 : ℚ) / 158456325028528675187087900672),
          (121, (776274285672996741013591073169 : ℚ) / 633825300114114700748351602688)],
       [(0, (3 / 2 : ℚ)), (1, (672273251697433679024783258727 : ℚ) / 316912650057057350374175801344),
          (2, (1 : ℚ)), (86, (1 : ℚ)), (114, (1 : ℚ)),
          (331, (224091083899144559674927752909 : ℚ) / 316912650057057350374175801344),
          (415, (224091083899144559674927752909 : ℚ) / 316912650057057350374175801344),
          (443, (224091083899144559674927752909 : ℚ) / 316912650057057350374175801344)]) := by
  simpa only [Prod.mk.injEq] using pairedCompRowGroup_0
end BookProof.Phi4.PairedAction
