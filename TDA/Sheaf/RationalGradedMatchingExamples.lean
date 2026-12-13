import TDA.Sheaf.RationalGradedMatching

/-! # Rational presentations of tied point occurrences -/

set_option autoImplicit false

open CategoryTheory TDA.Persistence

namespace TDA.Sheaf.RationalGraded

open BandConvolution RealStratification
open scoped ENNReal

attribute [local instance] HasDerivedCategory.standard

private def cut (x : ℝ) : Fin 1 → ℝ := fun _ => x

private theorem cut_strict (x : ℝ) : StrictMono (cut x) := by
  intro i j hij
  exact (hij.ne (Subsingleton.elim i j)).elim

private def points (n : ℕ) : Fin n → GradedInterval 1 :=
  fun _ => ⟨⟨1, 2, by decide, by decide⟩, 0⟩

private def pointBars (n : ℕ) (x : ℚ) : List Bar :=
  List.replicate n (.icc x x le_rfl, 0)

private theorem points_present (n : ℕ) (x : ℚ) {a : ℝ} (ha : 0 < a) :
    Presents a ha (pointBars n x) (cut_strict (a * x)) (points n) := by
  let e : Idx (pointBars n x) ≃ Fin n := finCongr List.length_replicate
  refine ⟨e, fun i => ?_⟩
  have hget : (pointBars n x).get i = (.icc x x le_rfl, 0) :=
    List.getElem_replicate i.isLt
  rw [hget]
  refine ⟨rfl, ?_⟩
  have hs := intervalSet_eq_singleton (cut_strict (a * x))
    (J := (points n (e i)).interval) (i := 0) rfl rfl
  rw [hs]
  exact (Set.Icc_self _).symm

example :
    matchingDistance (fun i : Fin 2 => (points 2 i).obj (ZMod 2) (cut_strict 0))
      (fun j : Fin 2 => (points 2 j).obj (ZMod 2) (cut_strict 2)) = 2 := by
  have ha : (0 : ℝ) < 2 := by norm_num
  have hx := points_present 2 0 ha
  have hy := points_present 2 1 ha
  have h := best_ok ha hx hy
  have hbest : best (pointBars 2 0) (pointBars 2 1) = 1 := by decide +kernel
  have hscale : scale 2 1 = 2 := by
    change ENNReal.ofReal (2 * ((1 : ℚ) : ℝ)) = 2
    norm_num
  rw [hbest, hscale] at h
  simpa only [Rat.cast_zero, Rat.cast_one, mul_zero, mul_one] using h.symm

example :
    matchingDistance (fun i : Fin 2 => (points 2 i).obj (ZMod 2) (cut_strict 0))
      (fun j : Fin 1 => (points 1 j).obj (ZMod 2) (cut_strict 0)) = ⊤ := by
  have ha : (0 : ℝ) < 2 := by norm_num
  have h := best_ok ha (points_present 2 0 ha) (points_present 1 0 ha)
  have hbest : best (pointBars 2 0) (pointBars 1 0) = ⊤ := by decide +kernel
  rw [(scale_eq_top_iff _ _).2 hbest] at h
  simpa only [Rat.cast_zero, mul_zero] using h.symm

example : squareDiv 2 1 = ((1 / 2 : ℚ) : Cost) := by decide +kernel

example : squareDiv 2 ⊤ = ⊤ := by decide +kernel

end TDA.Sheaf.RationalGraded
