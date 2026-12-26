import TDA.Sheaf.BandIntervalDegreeOne
import TDA.Sheaf.RealIntervalSectionsExamples

/-!
# Degree-one band convolution fixtures

The open unit interval is tested below, at and above the threshold. The coefficient module
at the threshold is nonzero. A closed-point input exercises the empty degree-one output.
At radius one the convolution of the open unit interval has the interval sheaf of the
closed unit interval in degree one.
-/

open CategoryTheory CategoryTheory.Limits DerivedCategory TDA.Sheaf
  TDA.Sheaf.AlternatingDiagram TDA.Sheaf.BandConvolution TDA.Sheaf.RealConstructible
  TDA.Sheaf.RealIntervalSectionsExamples TDA.Sheaf.RealIntervalSetsExamples
  TDA.Sheaf.RealStratification TDA.Sheaf.RealConstructibleExamples
  TDA.Sheaf.RealStratificationExamples
open TDA.Sheaf.ClientExamples (q2 q2_strictMono Jc)

attribute [local instance] HasDerivedCategory.standard

local notation "OpenUnit" =>
  Functor.obj (extension ℚ q2_strictMono) (interval (orient 2) Joo)


example : IsZero ((Plus.singleFunctor _ 0 ⋙ T ℚ (1 / 4) ⋙
    Plus.homologyFunctor _ 1).obj OpenUnit) := by
  apply isZero_H1T_interval q2_strictMono Joo (by norm_num)
  rw [intervalSet_q2_Joo, outSet1_Ioo zero_lt_one]
  exact Set.Icc_eq_empty (by norm_num)

example : outSet1 (1 / 2) (intervalSet q2 Joo) = ({1 / 2} : Set ℝ) := by
  rw [intervalSet_q2_Joo, outSet1_Ioo_threshold zero_lt_one (by norm_num)]
  norm_num

example : outSet1 1 (intervalSet q2 Joo) = Set.Icc 0 1 := by
  rw [intervalSet_q2_Joo, outSet1_Ioo zero_lt_one]
  norm_num

example : IsZero ((Plus.singleFunctor _ 0 ⋙ T ℚ 1 ⋙ Plus.homologyFunctor _ 1).obj
    (pointSheaf ℚ)) := by
  apply isZero_H1T_interval p₁_strictMono pointSegment zero_le_one
  rw [intervalSet_pointSegment, outSet1_singleton]

example : ¬ IsZero (fibreCohomology ℚ (1 / 2) (1 / 2) OpenUnit 1) := by
  intro hz
  obtain ⟨e⟩ := nonempty_iso_fibreCohomology_one_interval (k := ℚ) q2_strictMono Joo
    (ε := 1 / 2) (y := 1 / 2) (by norm_num) (by
      rw [intervalSet_q2_Joo, outSet1_Ioo_threshold zero_lt_one (by norm_num)]
      norm_num)
  let st := TopologicalSheaf.forget (ModuleCat ℚ) pt ⋙
    TopCat.Presheaf.stalkFunctor (X := pt) (ModuleCat ℚ) PUnit.unit
  have : PreservesFiniteLimits st := stalk_preservesFiniteLimits (X := pt) ℚ PUnit.unit
  have : st.Additive := Functor.additive_of_preserves_binary_products st
  have hst := st.map_isZero hz
  exact zero_ne_one ((ModuleCat.isZero_iff_subsingleton.1 (hst.of_iso e.symm)).elim
    (0 : ℚ) (1 : ℚ))

example : Nonempty (((Plus.singleFunctor _ 0 ⋙ T ℚ 1 ⋙ Plus.homologyFunctor _ 1).obj
    OpenUnit).presheaf.stalk (1 : realLine) ≅ ModuleCat.of ℚ ℚ) := by
  apply nonempty_iso_stalk_H1T_interval q2_strictMono Joo zero_le_one
  rw [intervalSet_q2_Joo, outSet1_Ioo zero_lt_one]
  exact ⟨by norm_num, by norm_num⟩

example : Nonempty (((Plus.singleFunctor _ 0 ⋙ T ℚ 1 ⋙
    Plus.homologyFunctor _ 1).obj OpenUnit) ≅
      (extension ℚ q2_strictMono).obj (interval (orient 2) Jc)) := by
  apply nonempty_iso_H1T_interval q2_strictMono Joo zero_le_one q2_strictMono Jc
  rw [intervalSet_eq_Icc q2_strictMono (i := 0) (j := 1) rfl rfl, intervalSet_q2_Joo,
    outSet1_Ioo zero_lt_one]
  change Set.Icc (0 : ℝ) 1 = Set.Icc (1 - 1) (0 + 1)
  norm_num

example : HasConstructibleCohomology ℚ (sortedBreakpoints (bandBreakpoints q2 1))
    (Plus.ι.obj ((T ℚ 1).obj ((Plus.singleFunctor _ 0).obj OpenUnit))) :=
  hasConstructibleCohomology_T q2_strictMono zero_le_one
    (isConstructible_extension ℚ q2_strictMono fun _ => inferInstance)

example : outSet1 (-1) (intervalSet q2 Joo) = Set.Icc 2 (-1) := by
  norm_num [intervalSet_q2_Joo, outSet1_Ioo zero_lt_one]

example (F : TopologicalSheaf (ModuleCat ℚ) realLine) (y : ℝ) (i : ℤ) :
    Nonempty ((TopologicalSheaf.pullback (ModuleCat ℚ) (ptOf (X := realLine) y)).obj
      ((Plus.singleFunctor _ 0 ⋙ T ℚ (-1) ⋙ Plus.homologyFunctor _ i).obj F) ≅
        fibreCohomology ℚ (-1) y F i) :=
  nonempty_iso_pullback_homology_T_fibre (ε := -1) (y := y) F i

example (F : TopologicalSheaf (ModuleCat ℚ) realLine) (y : ℝ) (i : ℤ) :
    Nonempty (((Plus.singleFunctor _ 0 ⋙ T ℚ (-1) ⋙ Plus.homologyFunctor _ i).obj
        F).presheaf.stalk y ≅
      (fibreCohomology ℚ (-1) y F i).presheaf.stalk (PUnit.unit : pt)) :=
  nonempty_iso_stalk_T_fibre (ε := -1) (y := y) F i

example : IsZero (fibreCohomology ℚ (-1) (1 / 2) OpenUnit 1) := by
  apply isZero_fibreCohomology_one_interval q2_strictMono Joo
  rw [intervalSet_q2_Joo, outSet1_Ioo zero_lt_one]
  norm_num [Set.mem_Icc]

example : IsZero (((Plus.singleFunctor _ 0 ⋙ T ℚ (-1) ⋙
    Plus.homologyFunctor _ 1).obj OpenUnit).presheaf.stalk (1 / 2 : ℝ)) := by
  apply isZero_stalk_H1T_interval q2_strictMono Joo
  rw [intervalSet_q2_Joo, outSet1_Ioo zero_lt_one]
  norm_num [Set.mem_Icc]

example : IsZero ((Plus.singleFunctor _ 0 ⋙ T ℚ (-1) ⋙
    Plus.homologyFunctor _ 2).obj OpenUnit) :=
  isZero_homology_T_single (-1) OpenUnit 2 (by omega)
