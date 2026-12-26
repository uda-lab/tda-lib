import TDA.Sheaf.RationalPLCoordinates

/-! A fresh client check of nested rational PL window restrictions. -/

set_option autoImplicit false

open CategoryTheory DerivedCategory

namespace TDA.Sheaf.RationalPLNerve.ClientExamples

open RationalPLStars
open RationalPointProjection (Pt)

attribute [local instance] HasDerivedCategory.standard

private def clientPL : PL 4 :=
  (fun i => if i = 2 then (2, 0) else if i = 3 then (4, 0) else (0, 0),
    [{0, 2}, {1, 2}, {2, 3}])

private def direction : Pt := (1, 0)
private def small : Win := (some (-1), some 1)
private def middle : Win := (some (-1), some 3)
private def large : Win := (some (-1), some 5)

example : heights clientPL direction 0 = heights clientPL direction 1 := rfl

private theorem small_le_middle : Ω (1 : ℝ) small ≤ Ω 1 middle := by
  intro x hx
  have hx' : (-1 : ℝ) < x ∧ x < 1 := by
    have hx' := (mem_Ω (a := 1) (W := small) (x := x)).1 hx
    simpa [small] using hx'
  have hxm : (-1 : ℝ) < x ∧ x < 3 := ⟨hx'.1, by linarith⟩
  exact (mem_Ω (a := 1) (W := middle) (x := x)).2 (by simpa [middle] using hxm)

private theorem middle_le_large : Ω (1 : ℝ) middle ≤ Ω 1 large := by
  intro x hx
  have hx' : (-1 : ℝ) < x ∧ x < 3 := by
    have hx' := (mem_Ω (a := 1) (W := middle) (x := x)).1 hx
    simpa [middle] using hx'
  have hxl : (-1 : ℝ) < x ∧ x < 5 := ⟨hx'.1, by linarith⟩
  exact (mem_Ω (a := 1) (W := large) (x := x)).2 (by simpa [large] using hxl)

#eval res (encode clientPL direction small) (encode clientPL direction middle) 0
#eval res (encode clientPL direction middle) (encode clientPL direction large) 0
#eval res (encode clientPL direction middle) (encode clientPL direction small) 0

#eval (res (encode clientPL direction small) (encode clientPL direction middle) 0).bind
  fun M =>
    (res (encode clientPL direction middle) (encode clientPL direction large) 0).map
      fun Q => M * Q

set_option quotPrecheck false in
local notation "H" d => Plus.homologyFunctor (ModuleCat.{0} F) (d : ℤ)

example :
    ∃ M : Matrix (B (encode clientPL direction small) 0)
        (B (encode clientPL direction middle) 0) F,
      ∃ Q : Matrix (B (encode clientPL direction middle) 0)
          (B (encode clientPL direction large) 0) F,
        res (encode clientPL direction small) (encode clientPL direction middle) 0 = some M ∧
        res (encode clientPL direction middle) (encode clientPL direction large) 0 = some Q ∧
        (H 0).map
            ((derivedSectionsRestr F middle_le_large).app
              (imagePlus F clientPL direction 1)) ≫
          (H 0).map
            ((derivedSectionsRestr F small_le_middle).app
              (imagePlus F clientPL direction 1)) ≫
          (coord clientPL direction 1 (by norm_num) small 0).hom =
            (coord clientPL direction 1 (by norm_num) large 0).hom ≫
              ModuleCat.ofHom (M * Q).mulVecLin := by
  have ha : 0 < (1 : ℝ) := by norm_num
  have hm := nested_res clientPL direction 1 ha small_le_middle 0
  have hq := nested_res clientPL direction 1 ha middle_le_large 0
  exact ⟨_, _, hm, hq,
    coords_res_comp clientPL direction 1 ha small_le_middle middle_le_large 0 hm hq⟩

end TDA.Sheaf.RationalPLNerve.ClientExamples
