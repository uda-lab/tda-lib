import TDA.Persistence.LeftBoundedQTameIsometry
import TDA.Persistence.CenteredImageSmoothingInfiniteExamples
import TDA.Persistence.CenteredImageSmoothingIntervalExamples
import TDA.Persistence.AlgebraicFamily
import TDA.Persistence.PersistenceMeasureExtendedDiagram
import TDA.Persistence.DiagramBottleneck

set_option autoImplicit false

namespace TDA.Persistence.QTameExamples

open CategoryTheory
open CategoryTheory.Limits
open RectangleMeasure
open scoped Classical

private noncomputable abbrev essentialRightRay (birth : ℝ) : PModule ℚ ℝ :=
  TDA.Persistence.CenteredImageSmoothing.Examples.rightRayModule (k := ℚ) birth

private noncomputable abbrev essentialSummands (birth : ℝ) : Option Unit → PModule ℚ ℝ
  | none => TDA.Persistence.CenteredImageSmoothing.Examples.E (k := ℚ)
  | some _ => essentialRightRay birth

/-- The infinite singleton summand contributes no tokens; the interval summand contributes
its actual decorated birth atom, extracted from the module's persistence measures. -/
noncomputable def nonPfdEssentialModule (birth : ℝ) : PModule ℚ ℝ :=
  AlgebraicFamily.familyModule (essentialSummands birth)

private noncomputable def nonPfdRayProjection (birth t : ℝ) :
    (nonPfdEssentialModule birth).obj t →ₗ[ℚ] (essentialRightRay birth).obj t :=
  DirectSum.component ℚ (Option Unit)
    (fun i => (essentialSummands birth i).obj t) (some ())

private noncomputable def nonPfdRayInclusion (birth t : ℝ) :
    (essentialRightRay birth).obj t →ₗ[ℚ] (nonPfdEssentialModule birth).obj t :=
  DirectSum.lof ℚ (Option Unit)
    (fun i => (essentialSummands birth i).obj t) (some ())

private noncomputable def nonPfdRayFactor (birth a b : ℝ) (hab : a ≤ b) :
    (essentialRightRay birth).obj a →ₗ[ℚ] (nonPfdEssentialModule birth).obj b :=
  (nonPfdRayInclusion birth b).comp
    (structureMapLinear (essentialRightRay birth) hab)

private theorem nonPfdEssentialModule_structureMap_factor (birth : ℝ)
    {a b : ℝ} (hab : a < b) :
    structureMapLinear (nonPfdEssentialModule birth) hab.le =
      (nonPfdRayFactor birth a b hab.le).comp (nonPfdRayProjection birth a) := by
  classical
  apply DirectSum.linearMap_ext
  intro i
  apply LinearMap.ext
  intro x
  change DirectSum.lmap
      (fun j : Option Unit =>
        structureMapLinear (essentialSummands birth j) hab.le)
      (DirectSum.lof ℚ (Option Unit)
        (fun j => (essentialSummands birth j).obj a) i x) =
    DirectSum.lof ℚ (Option Unit)
      (fun j => (essentialSummands birth j).obj b) (some ())
        (structureMapLinear (essentialRightRay birth) hab.le
          (DirectSum.component ℚ (Option Unit)
            (fun j => (essentialSummands birth j).obj a) (some ())
            (DirectSum.lof ℚ (Option Unit)
              (fun j => (essentialSummands birth j).obj a) i x)))
  cases i with
  | none =>
      simp only [DirectSum.lmap_lof]
      have hE : structureMapLinear (essentialSummands birth none) hab.le = 0 := by
        change structureMapLinear
          (TDA.Persistence.CenteredImageSmoothing.Examples.E (k := ℚ)) hab.le = 0
        exact TDA.Persistence.CenteredImageSmoothing.Examples.E_strict_structureMap_zero
          (k := ℚ) hab
      have hprojection : DirectSum.component ℚ (Option Unit)
          (fun j => (essentialSummands birth j).obj a) (some ())
          (DirectSum.lof ℚ (Option Unit)
            (fun j => (essentialSummands birth j).obj a) none x) = 0 := by
        rw [DirectSum.component.of]
        simp
      rw [hE, hprojection]
      rw [map_zero]
      simp
  | some u =>
      cases u
      simp only [DirectSum.lmap_lof]
      change DirectSum.lof ℚ (Option Unit)
          (fun j => (essentialSummands birth j).obj b) (some ())
          (structureMapLinear (essentialRightRay birth) hab.le x) =
        DirectSum.lof ℚ (Option Unit)
          (fun j => (essentialSummands birth j).obj b) (some ())
          (structureMapLinear (essentialRightRay birth) hab.le
            (DirectSum.component ℚ (Option Unit)
              (fun j => (essentialSummands birth j).obj a) (some ())
              (DirectSum.lof ℚ (Option Unit)
                (fun j => (essentialSummands birth j).obj a) (some ()) x)))
      rw [DirectSum.component.lof_self]

private theorem nonPfdRayProjection_inclusion (birth t : ℝ)
    (x : (essentialRightRay birth).obj t) :
    nonPfdRayProjection birth t (nonPfdRayInclusion birth t x) = x := by
  classical
  change DirectSum.component ℚ (Option Unit)
      (fun i => (essentialSummands birth i).obj t) (some ())
      (DirectSum.lof ℚ (Option Unit)
        (fun i => (essentialSummands birth i).obj t) (some ()) x) = x
  exact DirectSum.component.lof_self (R := ℚ) (ι := Option Unit)
    (M := fun i => (essentialSummands birth i).obj t) (some ()) x

private theorem nonPfdRayProjection_surjective (birth t : ℝ) :
    Function.Surjective (nonPfdRayProjection birth t) := by
  intro x
  exact ⟨nonPfdRayInclusion birth t x, nonPfdRayProjection_inclusion birth t x⟩

private theorem nonPfdRayInclusion_injective (birth t : ℝ) :
    Function.Injective (nonPfdRayInclusion birth t) := by
  intro x y hxy
  have h := congrArg (nonPfdRayProjection birth t) hxy
  calc
    x = nonPfdRayProjection birth t (nonPfdRayInclusion birth t x) :=
      (nonPfdRayProjection_inclusion birth t x).symm
    _ = nonPfdRayProjection birth t (nonPfdRayInclusion birth t y) := h
    _ = y := nonPfdRayProjection_inclusion birth t y

private theorem nonPfdRay_structureMap_injective (birth : ℝ) {a b : ℝ}
    (hab : a ≤ b) (hBirth : birth ≤ a) :
    Function.Injective (structureMapLinear (essentialRightRay birth) hab) := by
  intro x y hxy
  apply Subtype.ext
  have hTarget : b ∈ Set.Ici birth := Set.mem_Ici.mpr (hBirth.trans hab)
  have hx := SupportInterval.structureMap_val (k := ℚ) (Set.Ici birth)
    Set.ordConnected_Ici hab x
  have hy := SupportInterval.structureMap_val (k := ℚ) (Set.Ici birth)
    Set.ordConnected_Ici hab y
  have hval := congrArg
    (fun z : (essentialRightRay birth).obj b => (z : ℚ)) hxy
  change (structureMapLinear (essentialRightRay birth) hab x : ℚ) =
      (structureMapLinear (essentialRightRay birth) hab y : ℚ) at hval
  rw [if_pos hTarget] at hx hy
  rw [hx, hy] at hval
  exact hval

private theorem nonPfdRayFactor_injective (birth : ℝ) {a b : ℝ}
    (hab : a ≤ b) (hBirth : birth ≤ a) :
    Function.Injective (nonPfdRayFactor birth a b hab) := by
  intro x y hxy
  apply nonPfdRay_structureMap_injective birth hab hBirth
  apply nonPfdRayInclusion_injective birth b
  exact hxy

private theorem nonPfdEssentialModule_structureMap_finrank_range (birth : ℝ)
    {a b : ℝ} (hab : a < b) :
    Module.finrank ℚ (LinearMap.range
      (structureMapLinear (nonPfdEssentialModule birth) hab.le)) =
        if birth ≤ a then 1 else 0 := by
  classical
  by_cases hBirth : birth ≤ a
  · have hfactor :
        structureMapLinear (nonPfdEssentialModule birth) hab.le =
          (nonPfdRayFactor birth a b hab.le).comp (nonPfdRayProjection birth a) :=
      nonPfdEssentialModule_structureMap_factor birth hab
    have hrange :
        LinearMap.range (structureMapLinear (nonPfdEssentialModule birth) hab.le) =
          LinearMap.range (nonPfdRayFactor birth a b hab.le) := by
      apply Submodule.ext
      intro y
      rw [LinearMap.mem_range, LinearMap.mem_range]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨nonPfdRayProjection birth a x, by rw [hfactor]; rfl⟩
      · rintro ⟨z, rfl⟩
        obtain ⟨x, hx⟩ := nonPfdRayProjection_surjective birth a z
        refine ⟨x, ?_⟩
        rw [hfactor]
        change nonPfdRayFactor birth a b hab.le
            (nonPfdRayProjection birth a x) = nonPfdRayFactor birth a b hab.le z
        rw [hx]
    calc
      Module.finrank ℚ (LinearMap.range
          (structureMapLinear (nonPfdEssentialModule birth) hab.le)) =
          Module.finrank ℚ (LinearMap.range (nonPfdRayFactor birth a b hab.le)) := by
            rw [hrange]
      _ = Module.finrank ℚ ((essentialRightRay birth).obj a) :=
        LinearMap.finrank_range_of_inj (nonPfdRayFactor_injective birth hab.le hBirth)
      _ = 1 := by
        change Module.finrank ℚ
          (SupportInterval.fiber (k := ℚ) (Set.Ici birth) a) = 1
        rw [SupportInterval.fiber, if_pos (Set.mem_Ici.mpr hBirth)]
        simp
      _ = if birth ≤ a then 1 else 0 := by simp [hBirth]
  · have hRayZero :
        structureMapLinear (essentialRightRay birth) hab.le = 0 := by
      apply (SupportInterval.structureMap_eq_zero_iff (k := ℚ) (Set.Ici birth)
        Set.ordConnected_Ici hab.le).2
      rintro ⟨ha, _⟩
      exact hBirth (Set.mem_Ici.mp ha)
    have hzero : structureMapLinear (nonPfdEssentialModule birth) hab.le = 0 := by
      rw [nonPfdEssentialModule_structureMap_factor birth hab]
      simp [nonPfdRayFactor, hRayZero]
    rw [hzero, LinearMap.range_zero]
    simp [hBirth]

private theorem nonPfdRightRay_finiteDimensional (birth t : ℝ) :
    FiniteDimensional ℚ ((essentialRightRay birth).obj t) := by
  change FiniteDimensional ℚ (SupportInterval.fiber (k := ℚ) (Set.Ici birth) t)
  infer_instance

theorem nonPfdEssentialModule_qTame (birth : ℝ) :
    (nonPfdEssentialModule birth).QTame := by
  intro a b hab
  letI : FiniteDimensional ℚ ((essentialRightRay birth).obj a) :=
    nonPfdRightRay_finiteDimensional birth a
  exact finiteDimensional_range_of_factorization
    (structureMapLinear (nonPfdEssentialModule birth) hab.le)
    (nonPfdRayProjection birth a)
    (nonPfdRayFactor birth a b hab.le)
    (nonPfdEssentialModule_structureMap_factor birth hab)

private theorem infiniteSingleton_isZero_of_neg {t : ℝ} (ht : t < 0) :
    IsZero ((TDA.Persistence.CenteredImageSmoothing.Examples.E (k := ℚ)).obj t) := by
  refine ModuleCat.isZero_iff_subsingleton.mpr ⟨fun x y => ?_⟩
  change x = y
  have hnot : t ∉ ({(0 : ℝ)} : Set ℝ) := by simp; linarith
  apply DFinsupp.ext
  intro n
  apply Subtype.ext
  exact (SupportInterval.val_eq_zero (k := ℚ) ({(0 : ℝ)} : Set ℝ) hnot _).trans
    (SupportInterval.val_eq_zero (k := ℚ) ({(0 : ℝ)} : Set ℝ) hnot _).symm

private theorem essentialRightRay_isZero_below (birth t : ℝ) (ht : t < birth) :
    IsZero ((essentialRightRay birth).obj t) := by
  refine ModuleCat.isZero_iff_subsingleton.mpr ⟨fun x y => ?_⟩
  apply Subtype.ext
  have hnot : t ∉ Set.Ici birth := fun h => (not_le_of_gt ht) (Set.mem_Ici.mp h)
  exact (SupportInterval.val_eq_zero (k := ℚ) (Set.Ici birth) hnot x).trans
    (SupportInterval.val_eq_zero (k := ℚ) (Set.Ici birth) hnot y).symm

theorem nonPfdEssentialModule_isLeftBounded (birth : ℝ)
    (hBirth : 0 ≤ birth) : (nonPfdEssentialModule birth).IsLeftBounded := by
  refine ⟨0, fun t ht => ?_⟩
  refine ModuleCat.isZero_iff_subsingleton.mpr ⟨fun x y => ?_⟩
  change x = y
  apply DFinsupp.ext
  intro i
  cases i with
  | none =>
      letI : Subsingleton ((essentialSummands birth none).obj t) := by
        change Subsingleton
          ((TDA.Persistence.CenteredImageSmoothing.Examples.E (k := ℚ)).obj t)
        exact ModuleCat.isZero_iff_subsingleton.mp (infiniteSingleton_isZero_of_neg ht)
      exact Subsingleton.elim _ _
  | some u =>
      cases u
      letI : Subsingleton ((essentialSummands birth (some ())).obj t) := by
        change Subsingleton ((essentialRightRay birth).obj t)
        exact ModuleCat.isZero_iff_subsingleton.mp
          (essentialRightRay_isZero_below birth t (lt_of_lt_of_le ht hBirth))
      exact Subsingleton.elim _ _

theorem nonPfdEssentialModule_not_finiteDimensional_at_zero (birth : ℝ)
    (hBirth : 0 < birth) :
    ¬ FiniteDimensional ℚ ((nonPfdEssentialModule birth).obj 0) := by
  intro hfd
  let i : (TDA.Persistence.CenteredImageSmoothing.Examples.E (k := ℚ)).obj 0 →ₗ[ℚ]
      (nonPfdEssentialModule birth).obj 0 :=
    DirectSum.lof ℚ (Option Unit)
      (fun j => (essentialSummands birth j).obj 0) none
  letI : FiniteDimensional ℚ ((nonPfdEssentialModule birth).obj 0) := hfd
  have hi : Function.Injective i := by
    intro x y hxy
    classical
    have hleftX :
        DirectSum.component ℚ (Option Unit)
          (fun j => (essentialSummands birth j).obj 0) none (i x) = x := by
      change DirectSum.component ℚ (Option Unit)
          (fun j => (essentialSummands birth j).obj 0) none
          (DirectSum.lof ℚ (Option Unit)
            (fun j => (essentialSummands birth j).obj 0) none x) = x
      exact DirectSum.component.lof_self (R := ℚ) (ι := Option Unit)
        (M := fun j => (essentialSummands birth j).obj 0) none x
    have hleftY :
        DirectSum.component ℚ (Option Unit)
          (fun j => (essentialSummands birth j).obj 0) none (i y) = y := by
      change DirectSum.component ℚ (Option Unit)
          (fun j => (essentialSummands birth j).obj 0) none
          (DirectSum.lof ℚ (Option Unit)
            (fun j => (essentialSummands birth j).obj 0) none y) = y
      exact DirectSum.component.lof_self (R := ℚ) (ι := Option Unit)
        (M := fun j => (essentialSummands birth j).obj 0) none y
    have h := congrArg
      (DirectSum.component ℚ (Option Unit)
        (fun j => (essentialSummands birth j).obj 0) none) hxy
    exact hleftX.symm.trans (h.trans hleftY)
  have hEfd : FiniteDimensional ℚ
      ((TDA.Persistence.CenteredImageSmoothing.Examples.E (k := ℚ)).obj 0) :=
    FiniteDimensional.of_injective i hi
  exact TDA.Persistence.CenteredImageSmoothing.Examples.E_not_finiteDimensional_at_zero
    (k := ℚ) hEfd

private theorem nonPfdEssentialModule_essentialMeasureValue (birth : ℝ)
    (hQ : (nonPfdEssentialModule birth).QTame) {a b : ℝ} (hab : a ≤ b) :
    essentialMeasureValue (nonPfdEssentialModule birth) hab =
      if a < birth ∧ birth ≤ b then 1 else 0 := by
  obtain ⟨c, hbc, hstable⟩ :=
    PModule.QTame.essentialMeasureValue_eventually
      (nonPfdEssentialModule birth) hQ hab
  letI : FiniteDimensional ℚ
      (persistenceImage (nonPfdEssentialModule birth) hbc.le) := hQ b c hbc
  have htail := persistenceTailMeasureValue_add_image
    (nonPfdEssentialModule birth) hab hbc.le
  unfold persistenceImage at htail
  rw [hstable c le_rfl,
    nonPfdEssentialModule_structureMap_finrank_range birth hbc,
    nonPfdEssentialModule_structureMap_finrank_range birth
      (lt_of_le_of_lt hab hbc)] at htail
  by_cases hA : birth ≤ a
  · have hB : birth ≤ b := hA.trans hab
    rw [if_pos hA, if_pos hB] at htail
    have hfalse : ¬ (a < birth ∧ birth ≤ b) := by
      rintro ⟨ha, _⟩
      exact (not_lt_of_ge hA) ha
    rw [if_neg hfalse]
    omega
  · have hAl : a < birth := lt_of_not_ge hA
    by_cases hB : birth ≤ b
    · rw [if_neg hA, if_pos hB] at htail
      rw [if_pos ⟨hAl, hB⟩]
      omega
    · rw [if_neg hA, if_neg hB] at htail
      rw [if_neg (by intro h; exact hB h.2)]
      omega

private theorem nonPfdEssentialModule_rectangleValue_zero (birth : ℝ)
    (hQ : (nonPfdEssentialModule birth).QTame) {a b c d : ℝ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    persistenceMeasureValue (nonPfdEssentialModule birth) hab.le hbc.le hcd.le = 0 := by
  letI : FiniteDimensional ℚ
      (persistenceImage (nonPfdEssentialModule birth) hbc.le) := hQ b c hbc
  have hfour := persistenceMeasureValue_four_rank
    (nonPfdEssentialModule birth) hab.le hbc.le hcd.le
  unfold persistenceImage at hfour
  rw [nonPfdEssentialModule_structureMap_finrank_range birth hbc,
    nonPfdEssentialModule_structureMap_finrank_range birth
      (lt_of_le_of_lt hab.le hbc),
    nonPfdEssentialModule_structureMap_finrank_range birth
      (lt_of_le_of_lt hbc.le hcd),
    nonPfdEssentialModule_structureMap_finrank_range birth
      (lt_of_le_of_lt hab.le (hbc.trans hcd))] at hfour
  split_ifs at hfour <;>
    exact_mod_cast (show
      (persistenceMeasureValue (nonPfdEssentialModule birth) hab.le hbc.le hcd.le : ℤ) = 0
        by omega)

private theorem nonPfdEssentialModule_finiteMultiplicity_zero (birth : ℝ)
    (hQ : (nonPfdEssentialModule birth).QTame) (p : Cut ℝ × Cut ℝ) :
    moduleDiagramMultiplicity (nonPfdEssentialModule birth) hQ p = 0 := by
  apply moduleDiagramMultiplicity_eq_zero_of_rectangle_zero
  intro a b c d hab hbc hcd
  exact nonPfdEssentialModule_rectangleValue_zero birth hQ hab hbc hcd

private theorem nonPfdEssentialModule_essentialMultiplicity_zero_of_ne (birth : ℝ)
    (hQ : (nonPfdEssentialModule birth).QTame) {ell : Cut ℝ}
    (hell : ell ≠ minusCut birth) :
    moduleEssentialMultiplicity (nonPfdEssentialModule birth) hQ ell = 0 := by
  by_contra hne
  have hpos := Nat.pos_of_ne_zero hne
  obtain ⟨U, hU, hcell⟩ := moduleEssentialMultiplicity_visible_of_pos
    (nonPfdEssentialModule birth) hQ hpos
  obtain ⟨a, b, hab, rfl⟩ := hU
  obtain ⟨a', b', _, _, hcell', hbirth⟩ :=
    exists_subcell_separating_cuts hell hcell
  have hab' : a' ≤ b' := (lt_of_mem_cutCell hcell').le
  obtain ⟨S, hS, hcount⟩ :=
    moduleExtendedDiagramMultiplicity_essential_counts
      (nonPfdEssentialModule birth) hQ hab'
  have hcount' : essentialMeasureValue (nonPfdEssentialModule birth) hab' =
      ∑ q ∈ S, moduleEssentialMultiplicity (nonPfdEssentialModule birth) hQ q := by
    simpa only [moduleExtendedDiagramMultiplicity_infinity] using hcount
  have hS' : ∀ q, q ∈ S ↔ q ∈ cutCell a' b' ∧
      0 < moduleEssentialMultiplicity (nonPfdEssentialModule birth) hQ q := by
    simpa only [moduleExtendedDiagramMultiplicity_infinity] using hS
  have hvalue : essentialMeasureValue (nonPfdEssentialModule birth) hab' = 0 := by
    rw [nonPfdEssentialModule_essentialMeasureValue birth hQ hab']
    have hnot : ¬ (a' < birth ∧ birth ≤ b') := by
      intro h
      exact hbirth ⟨h.1, h.2⟩
    simp [hnot]
  have hsum : moduleEssentialMultiplicity (nonPfdEssentialModule birth) hQ ell ≤
      ∑ q ∈ S, moduleEssentialMultiplicity (nonPfdEssentialModule birth) hQ q :=
    Finset.single_le_sum
      (f := fun q => moduleEssentialMultiplicity (nonPfdEssentialModule birth) hQ q)
      (fun q hq => Nat.zero_le _)
      ((hS' ell).2 ⟨hcell', hpos⟩)
  rw [← hcount', hvalue] at hsum
  omega

private theorem nonPfdEssentialModule_essentialMultiplicity (birth : ℝ)
    (hQ : (nonPfdEssentialModule birth).QTame) (ell : Cut ℝ) :
    moduleEssentialMultiplicity (nonPfdEssentialModule birth) hQ ell =
      if ell = minusCut birth then 1 else 0 := by
  by_cases hell : ell = minusCut birth
  · subst ell
    let a := birth - 1
    have hab : a ≤ birth := by dsimp [a]; linarith
    have haBirth : a < birth := by dsimp [a]; linarith
    have hcell : minusCut birth ∈ cutCell a birth := by
      simp [cutCell, minusCut, a]
    have hvalue : essentialMeasureValue (nonPfdEssentialModule birth) hab = 1 := by
      rw [nonPfdEssentialModule_essentialMeasureValue birth hQ hab]
      simp [haBirth]
    have hle := moduleEssentialMultiplicity_le_content
      (nonPfdEssentialModule birth) hQ
      (cutCell_mem_cutCells a birth) hcell
    rw [essentialCutContent_apply (nonPfdEssentialModule birth) hQ hab, hvalue] at hle
    obtain ⟨S, hS, hcount⟩ :=
      moduleExtendedDiagramMultiplicity_essential_counts
        (nonPfdEssentialModule birth) hQ hab
    have hcount' : essentialMeasureValue (nonPfdEssentialModule birth) hab =
        ∑ q ∈ S, moduleEssentialMultiplicity (nonPfdEssentialModule birth) hQ q := by
      simpa only [moduleExtendedDiagramMultiplicity_infinity] using hcount
    have hS' : ∀ q, q ∈ S ↔ q ∈ cutCell a birth ∧
        0 < moduleEssentialMultiplicity (nonPfdEssentialModule birth) hQ q := by
      simpa only [moduleExtendedDiagramMultiplicity_infinity] using hS
    have hAtomPos :
        0 < moduleEssentialMultiplicity (nonPfdEssentialModule birth) hQ (minusCut birth) := by
      by_contra hnot
      have hzero :
          moduleEssentialMultiplicity (nonPfdEssentialModule birth) hQ (minusCut birth) = 0 :=
        Nat.eq_zero_of_not_pos hnot
      have hsum : ∑ q ∈ S,
          moduleEssentialMultiplicity (nonPfdEssentialModule birth) hQ q = 0 := by
        apply Finset.sum_eq_zero
        intro q hq
        obtain ⟨_, hqpos⟩ := (hS' q).mp hq
        by_cases hqAtom : q = minusCut birth
        · subst q
          rw [hzero] at hqpos
          omega
        · rw [nonPfdEssentialModule_essentialMultiplicity_zero_of_ne
            birth hQ hqAtom]
      rw [hvalue] at hcount'
      rw [hsum] at hcount'
      norm_num at hcount'
    have hleOne :
        moduleEssentialMultiplicity (nonPfdEssentialModule birth) hQ (minusCut birth) ≤ 1 := hle
    have hresult :
        moduleEssentialMultiplicity (nonPfdEssentialModule birth) hQ (minusCut birth) = 1 := by
      omega
    simpa using hresult
  · rw [nonPfdEssentialModule_essentialMultiplicity_zero_of_ne birth hQ hell]
    simp [hell]

theorem nonPfdEssentialModule_multiplicity (birth : ℝ)
    (hBirth : 0 < birth) (hQ : (nonPfdEssentialModule birth).QTame)
    (p : Cut ℝ × Cut ℝ) :
    moduleExtendedDiagramMultiplicity (nonPfdEssentialModule birth) hQ p =
      if p = (minusCut birth, infinityCut) then 1 else 0 := by
  classical
  rcases p with ⟨ell, death⟩
  by_cases hdeath : death = infinityCut
  · subst death
    simp [nonPfdEssentialModule_essentialMultiplicity birth hQ ell]
  · have hfinite := nonPfdEssentialModule_finiteMultiplicity_zero
      birth hQ (ell, death)
    simp [moduleExtendedDiagramMultiplicity, hdeath, hfinite]

private def essentialSingletonDiagram (birth : ℝ) : Diagram ℝ where
  points := {(birth, (⊤ : WithTop ℝ))}
  offDiagonal := by
    intro p hp
    simp only [Multiset.mem_singleton] at hp
    subst p
    simp

private theorem essentialSingletonDiagram_isPositive (birth : ℝ) :
    (essentialSingletonDiagram birth).IsPositive := by
  intro p hp
  simp only [essentialSingletonDiagram, Multiset.mem_singleton] at hp
  subst p
  simp

private theorem nonPfdEssentialModule_diagram_eq (birth : ℝ)
    (hBirth : 0 < birth) (hQ : (nonPfdEssentialModule birth).QTame) :
    LocallyFiniteDecoratedDiagram.ofQModule hQ =
      (essentialSingletonDiagram birth).toLocallyFinite
        (essentialSingletonDiagram_isPositive birth) := by
  classical
  apply LocallyFiniteDecoratedDiagram.ext
  funext p
  simp only [LocallyFiniteDecoratedDiagram.ofQModule, Diagram.toLocallyFinite]
  rw [nonPfdEssentialModule_multiplicity birth hBirth hQ p]
  simp [essentialSingletonDiagram, diagramDecoratedPoint, Multiset.count_singleton]

private theorem essentialSingletonDiagram_bottleneck (b c : ℝ) :
    bottleneck (essentialSingletonDiagram b) (essentialSingletonDiagram c) =
      essentialPairCost b c := by
  have hfiniteB :
      (Finset.univ : Finset (Fin 0)).val.map
          (Fin.elim0 : Fin 0 → ℝ × ℝ) =
        finitePart (essentialSingletonDiagram b).points := by
    change (Finset.univ : Finset (Fin 0)).val.map
      (Fin.elim0 : Fin 0 → ℝ × ℝ) =
        finitePart ({(b, (⊤ : WithTop ℝ))} : Multiset (ℝ × WithTop ℝ))
    rw [TDA.Persistence.Internal.finitePart_top_singleton]
    simp
  have hfiniteC :
      (Finset.univ : Finset (Fin 0)).val.map
          (Fin.elim0 : Fin 0 → ℝ × ℝ) =
        finitePart (essentialSingletonDiagram c).points := by
    change (Finset.univ : Finset (Fin 0)).val.map
      (Fin.elim0 : Fin 0 → ℝ × ℝ) =
        finitePart ({(c, (⊤ : WithTop ℝ))} : Multiset (ℝ × WithTop ℝ))
    rw [TDA.Persistence.Internal.finitePart_top_singleton]
    simp
  have hessentialB :
      (Finset.univ : Finset (Fin 1)).val.map (fun _ => b) =
        essentialPart (essentialSingletonDiagram b).points := by
    change (Finset.univ : Finset (Fin 1)).val.map (fun _ => b) =
      essentialPart ({(b, (⊤ : WithTop ℝ))} : Multiset (ℝ × WithTop ℝ))
    rw [essentialPart, ← Multiset.cons_zero]
    change (Finset.univ : Finset (Fin 1)).val.map (fun _ => b) =
      Multiset.filterMap (fun p : ℝ × WithTop ℝ =>
        match p.2 with
        | none => some p.1
        | some _ => none) ((b, (⊤ : WithTop ℝ)) ::ₘ 0)
    rw [Multiset.filterMap_cons_some _ _ _ (by rfl)]
    simp
  have hessentialC :
      (Finset.univ : Finset (Fin 1)).val.map (fun _ => c) =
        essentialPart (essentialSingletonDiagram c).points := by
    change (Finset.univ : Finset (Fin 1)).val.map (fun _ => c) =
      essentialPart ({(c, (⊤ : WithTop ℝ))} : Multiset (ℝ × WithTop ℝ))
    rw [essentialPart, ← Multiset.cons_zero]
    change (Finset.univ : Finset (Fin 1)).val.map (fun _ => c) =
      Multiset.filterMap (fun p : ℝ × WithTop ℝ =>
        match p.2 with
        | none => some p.1
        | some _ => none) ((c, (⊤ : WithTop ℝ)) ::ₘ 0)
    rw [Multiset.filterMap_cons_some _ _ _ (by rfl)]
    simp
  rw [bottleneck_eq_presentation _ _ Fin.elim0 Fin.elim0
    (fun _ : Fin 1 => b) (fun _ : Fin 1 => c)
    hfiniteB hfiniteC hessentialB hessentialC]
  rw [presentationBottleneck_essential_singletons]

theorem shiftedEssentialBirth_distance :
    realInterleavingDistance (nonPfdEssentialModule 2)
        (nonPfdEssentialModule 3) = 1 ∧
    LocallyFiniteDecoratedDiagram.bottleneck
        (LocallyFiniteDecoratedDiagram.ofQModule
          (nonPfdEssentialModule_qTame 2))
        (LocallyFiniteDecoratedDiagram.ofQModule
          (nonPfdEssentialModule_qTame 3)) = 1 := by
  let M := nonPfdEssentialModule 2
  let N := nonPfdEssentialModule 3
  let hM : M.QTame := nonPfdEssentialModule_qTame 2
  let hN : N.QTame := nonPfdEssentialModule_qTame 3
  have hLM : M.IsLeftBounded := nonPfdEssentialModule_isLeftBounded 2 (by norm_num)
  have hLN : N.IsLeftBounded := nonPfdEssentialModule_isLeftBounded 3 (by norm_num)
  have hIso := realInterleavingDistance_eq_bottleneck_of_leftBounded_qTame
    hM hN hLM hLN
  have hDiagramM := nonPfdEssentialModule_diagram_eq 2 (by norm_num) hM
  have hDiagramN := nonPfdEssentialModule_diagram_eq 3 (by norm_num) hN
  have hBottle :
      LocallyFiniteDecoratedDiagram.bottleneck
          (LocallyFiniteDecoratedDiagram.ofQModule hM)
          (LocallyFiniteDecoratedDiagram.ofQModule hN) = 1 := by
    rw [hDiagramM, hDiagramN, bottleneck_toLocallyFinite]
    rw [essentialSingletonDiagram_bottleneck]
    norm_num [essentialPairCost]
  constructor
  · simpa [M, N] using hIso.trans hBottle
  · simpa [M, N, hM, hN] using hBottle

end TDA.Persistence.QTameExamples
