import TDA.Sheaf.BandWindowWitness

/-!
# Normalized derived witness fixture

The bounded open bar with support (0, 2) becomes a closed bar in the next degree
under convolution at radius two. Its ordinary window equations at radius one
give a band witness on the normalized sum at radius one.
-/

noncomputable section

open CategoryTheory DerivedCategory Limits
open TDA.Persistence TDA.Reeb TDA.Sheaf TDA.Sheaf.BandConvolution
open TDA.Sheaf.RealStratification
open scoped NNReal

attribute [local instance] HasDerivedCategory.standard

private def breaks : Fin 2 → ℝ := ![0, 2]

private theorem mono_breaks : StrictMono breaks := by
  refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
  fin_cases i
  norm_num [breaks]

private def bar : GradedInterval 2 := ⟨⟨2, 3, by decide, by decide⟩, -2⟩

private theorem support_bar : intervalSet breaks bar.interval = Set.Ioo 0 2 := by
  rw [intervalSet_eq_Ioo mono_breaks (i := 0) (j := 1) rfl rfl]
  simp [breaks]

example :
    let F := ⨁ fun _ : Unit => bar.obj ℚ mono_breaks
    Nonempty (Witness ℚ (show (0 : ℝ) ≤ 1 by norm_num)
      ((T ℚ 2).obj F) ((T ℚ 2).obj F)) := by
  let F := ⨁ fun _ : Unit => bar.obj ℚ mono_breaks
  have w : HasWindowCohomologyInterleaving (1 : ℝ≥0) F F := fun n =>
    ⟨Interleaving.refl 1 ((windowCohomology ℚ n).obj F).rightOp⟩
  let E : Unit → IntervalEndpoints := fun _ => .ioo 0 2 (by norm_num)
  have hE (i : Unit) : (E i).normalizationThreshold < 2 * 2 := by
    norm_num [E, IntervalEndpoints.normalizationThreshold]
  obtain ⟨P, Q, hP, hQ, ⟨a⟩⟩ := w.exists_normalized_biproduct
    (fun _ => mono_breaks) (fun _ => mono_breaks) E E
    (fun _ => support_bar) (fun _ => support_bar) (by norm_num) hE hE
  exact ⟨a.congr
    ((T ℚ 2).mapBiproduct _ ≪≫ biproduct.mapIso (fun i => (hP i).2.2.some)).symm
    ((T ℚ 2).mapBiproduct _ ≪≫ biproduct.mapIso (fun j => (hQ j).2.2.some)).symm⟩
