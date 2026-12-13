import TDA.Sheaf.RationalPLBarcode
import Mathlib.Data.Fin.VecNotation

/-! # Endpoint flags, coincident projected vertices and the empty presentation -/

set_option autoImplicit false

namespace TDA.Sheaf.RationalPLBarcode.Examples

open TDA.Persistence RationalGraded RealStratification RationalPLStars AlternatingDiagram

private def grid : Fin 2 → ℚ := ![0, 2]

private theorem increasing : StrictMono grid := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide

private def onGrid (J : FiniteInterval 5) := decorate grid increasing J

example : decorate (Fin.elim0 : Fin 0 → ℚ) (by intro i; exact i.elim0)
    ⟨0, 1, by decide, by decide⟩ = .univ := by decide +kernel

example : onGrid ⟨1, 2, by decide, by decide⟩ = .icc 0 0 le_rfl := by decide +kernel
example : onGrid ⟨1, 4, by decide, by decide⟩ = .icc 0 2 (by decide) := by decide +kernel
example : onGrid ⟨2, 3, by decide, by decide⟩ = .ioo 0 2 (by decide) := by decide +kernel
example : onGrid ⟨1, 3, by decide, by decide⟩ = .ico 0 2 (by decide) := by decide +kernel
example : onGrid ⟨2, 4, by decide, by decide⟩ = .ioc 0 2 (by decide) := by decide +kernel
example : onGrid ⟨0, 3, by decide, by decide⟩ = .iio 2 := by decide +kernel
example : onGrid ⟨0, 4, by decide, by decide⟩ = .iic 2 := by decide +kernel
example : onGrid ⟨1, 5, by decide, by decide⟩ = .ici 0 := by decide +kernel
example : onGrid ⟨2, 5, by decide, by decide⟩ = .ioi 0 := by decide +kernel
example : onGrid ⟨0, 5, by decide, by decide⟩ = .univ := by decide +kernel

example {a : ℝ} (ha : 0 < a) :
    (realizeE a ha (onGrid ⟨3, 4, by decide, by decide⟩)).support = {a * 2} := by
  rw [onGrid, decorate_ok]
  have hs : StrictMono (fun i => a * (grid i : ℝ)) :=
    fun _ _ hij => mul_lt_mul_of_pos_left (Rat.cast_lt.mpr (increasing hij)) ha
  rw [intervalSet_eq_singleton hs (i := 1) (by decide) (by decide)]
  norm_num [grid]

private def tied : PL 2 := (![(1, 0), (1, 2)], [])

example : cuts tied (1, 0) = [1] := by decide +kernel

private def middle : FiniteInterval 3 := ⟨1, 2, by decide, by decide⟩

private theorem two_copies (A : PathData (orient 1))
    (h₀ : A.dim 0 = 0) (h₁ : A.dim 1 = 2) (h₂ : A.dim 2 = 0) :
    (Recovery.recover A : Multiset _) = Multiset.replicate 2 middle := by
  rw [Recovery.recover_ok]
  have count (i : Fin 3) : (barcode A.model).countP (fun J => J.alive i) = A.dim i := by
    rw [← finrank_obj_eq_countP_barcode]
    change Module.finrank (ZMod 2) (Fin (A.dim i) → ZMod 2) = _
    rw [Module.finrank_pi, Fintype.card_fin]
  have only (J : FiniteInterval 3) (hJ : J ∈ barcode A.model) : J = middle := by
    have hl := Multiset.countP_eq_zero.mp ((count 0).trans h₀) J hJ
    have hr := Multiset.countP_eq_zero.mp ((count 2).trans h₂) J hJ
    obtain ⟨b, t, h, ht⟩ := J
    change ¬(b ≤ 0 ∧ 0 < t) at hl
    change ¬(b ≤ 2 ∧ 2 < t) at hr
    have : b = 1 := by omega
    have : t = 2 := by omega
    subst b t
    rfl
  refine Multiset.eq_replicate.mpr ⟨?_, only⟩
  rw [← h₁, ← count]
  exact (Multiset.countP_eq_card.mpr (fun J hJ => by rw [only J hJ]; decide)).symm

attribute [local instance] HasDerivedCategory.standard

private theorem tied_recovery :
    (Recovery.recover (stars tied (1, 0) 0) : Multiset _) = Multiset.replicate 2 middle := by
  apply two_copies
  all_goals decide +kernel

example {a : ℝ} (ha : 0 < a) :
    supports a ha (bars tied (1, 0)) 0 = Multiset.replicate 2 {a} := by
  rw [bars_ok, RealConstructible.gradedBarcodeSets, ← Int.natCast_zero,
    ← stars_ok tied (1, 0) ha 0, tied_recovery, Multiset.map_replicate]
  have he : (cuts tied (1, 0)).get 0 = 1 := by decide +kernel
  rw [intervalSet_eq_singleton (cuts_ok tied (1, 0) ha).1 (i := 0) (by decide) (by decide)]
  simp only [pReal, he, Rat.cast_one, mul_one]

private def emptyPL : PL 0 := (Fin.elim0, [])

example (z : ℤ) :
    RealConstructible.gradedBarcodeSets (ZMod 2) (cuts_ok emptyPL (1, 0) one_pos).1
      (BandConvolution.boundedDirectImageRealizationHeight (ZMod 2) (K emptyPL)
        (hReal emptyPL (1, 0) 1)).obj (gridConstructible emptyPL (1, 0) one_pos) z = 0 := by
  rw [← bars_ok]
  have h : bars emptyPL (1, 0) = [] := by decide +kernel
  rw [h]
  simp only [supports, Multiset.coe_nil, Multiset.filter_zero, Multiset.map_zero]

end TDA.Sheaf.RationalPLBarcode.Examples
