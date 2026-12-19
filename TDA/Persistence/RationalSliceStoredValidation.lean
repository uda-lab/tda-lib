import TDA.Persistence.RationalSliceStoredBridge

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

open RationalPresentationInput

theorem observe_computeStored (I : RawInput) :
    (computeStored I).toOption.map (fun r => observe r.winner) = Stored.compute (encode I) := by
  have hs (X : RawPresentation) : Stored.support (encodePresentation X) = supportCheck X := rfl
  simp only [computeStored, validateInput, validate, Stored.compute, encode, hs]
  by_cases hl : supportCheck I.left = true
  · by_cases hr : supportCheck I.right = true
    · rw [dif_pos hl, dif_pos hr, hl, hr]
      exact congrArg some (observe_runStored
        ⟨⟨I.left, (supportCheck_eq_true_iff _).mp hl⟩,
          ⟨I.right, (supportCheck_eq_true_iff _).mp hr⟩⟩)
    · rw [dif_pos hl, dif_neg hr, hl, Bool.eq_false_iff.mpr hr]
      rfl
  · rw [dif_neg hl, Bool.eq_false_iff.mpr hl]
    rfl

end TDA.Persistence.RationalSliceMatching
