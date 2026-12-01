import TDA.Sheaf.OrthantClipping

/-! Clipping and the sign of the properness test for coordinate orthants in the plane. -/

open Set TDA.Sheaf.OrthantClipping

namespace TDA.Sheaf.OrthantClippingExamples

example (a b : Fin 2 → ℝ) :
    (fun z : Ici a ×ˢ Ici (0 : Fin 2 → ℝ) => z.val.1) '' (addOn (Ici a) (Ici 0) ⁻¹' {b}) =
      Icc a b :=
  fst_image_addOn_fibre _ _

example {a b : Fin 2 → ℝ} (h : b 1 < a 1) :
    (fun z : Ici a ×ˢ Ici (0 : Fin 2 → ℝ) => z.val.1) '' (addOn (Ici a) (Ici 0) ⁻¹' {b}) =
      ∅ := by
  rw [fst_image_addOn_fibre, Ici_inter_Iic, Icc_eq_empty_iff]
  exact fun hab => h.not_ge (hab 1)

example (a : Fin 2 → ℝ) :
    IsProperMap (addOn (Ici a) (Ici 0)) ∧ ¬ IsProperMap (addOn (Ici a) (Iic 0)) :=
  ⟨isProperMap_addOn_Ici a, not_isProperMap_addOn_Iic (by decide) a⟩

end TDA.Sheaf.OrthantClippingExamples
