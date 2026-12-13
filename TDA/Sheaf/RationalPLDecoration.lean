import TDA.Sheaf.RationalGradedCorrectness
import TDA.Sheaf.RealIntervalSets

/-! # Rational endpoints of unions of consecutive strata -/

set_option autoImplicit false

namespace TDA.Sheaf.RationalPLBarcode

open TDA.Persistence RationalGraded RealStratification

variable {m : ℕ}

/-- Decorate a nonempty interval of the alternating strata on a strictly increasing grid.
Odd birth includes the left cut and odd exclusive death excludes the right cut. -/
def decorate (p : Fin m → ℚ) (hp : StrictMono p) (J : FiniteInterval (2 * m + 1)) : QE :=
  have h := J.birth_lt_death
  have ht := J.death_le_size
  if hb : J.birth = 0 then
    if hd : J.death = 2 * m + 1 then .univ
    else
      let j : Fin m := ⟨(J.death - 1) / 2, by omega⟩
      if J.death % 2 = 1 then .iio (p j) else .iic (p j)
  else
    let i : Fin m := ⟨(J.birth - 1) / 2, by omega⟩
    if hd : J.death = 2 * m + 1 then
      if J.birth % 2 = 1 then .ici (p i) else .ioi (p i)
    else
      let j : Fin m := ⟨(J.death - 1) / 2, by omega⟩
      if hl : J.birth % 2 = 1 then
        if hr : J.death % 2 = 1 then
          .ico (p i) (p j) (hp (by simp only [Fin.lt_def, i, j]; omega))
        else .icc (p i) (p j) (hp.monotone (by simp only [Fin.le_def, i, j]; omega))
      else
        if hr : J.death % 2 = 1 then
          .ioo (p i) (p j) (hp (by simp only [Fin.lt_def, i, j]; omega))
        else .ioc (p i) (p j) (hp (by simp only [Fin.lt_def, i, j]; omega))

/-- At any positive scale the decorated support is the union of the live strata. -/
theorem decorate_ok (p : Fin m → ℚ) (hp : StrictMono p) (J : FiniteInterval (2 * m + 1))
    {a : ℝ} (ha : 0 < a) :
    (realizeE a ha (decorate p hp J)).support = intervalSet (fun i => a * (p i : ℝ)) J := by
  have hs : StrictMono (fun i => a * (p i : ℝ)) :=
    fun _ _ hij => mul_lt_mul_of_pos_left (Rat.cast_lt.mpr (hp hij)) ha
  have h := J.birth_lt_death
  have ht := J.death_le_size
  symm
  simp only [decorate]
  split_ifs
  · exact intervalSet_eq_univ hs (by omega) (by omega)
  · apply intervalSet_eq_Iio hs <;> (try dsimp only) <;> omega
  · apply intervalSet_eq_Iic hs <;> (try dsimp only) <;> omega
  · apply intervalSet_eq_Ici hs <;> (try dsimp only) <;> omega
  · apply intervalSet_eq_Ioi hs <;> (try dsimp only) <;> omega
  · apply intervalSet_eq_Ico hs <;> (try dsimp only) <;> omega
  · apply intervalSet_eq_Icc hs <;> (try dsimp only) <;> omega
  · apply intervalSet_eq_Ioo hs <;> (try dsimp only) <;> omega
  · apply intervalSet_eq_Ioc hs <;> (try dsimp only) <;> omega

end TDA.Sheaf.RationalPLBarcode
