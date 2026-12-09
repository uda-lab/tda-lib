import TDA.Persistence.PositiveScalarOccurrences
import TDA.Persistence.PersistenceMeasureDiagram

/-!
# Finite decorated rectangle counts from selected scalar occurrences

For each strict rectangle, the occurrences crossing its middle grades form a finite set.
Mapping the indices in the rectangle to decorated cut pairs gives a multiset whose counts
recover the canonical multiplicities.
-/

set_option autoImplicit false

universe u

namespace TDA.Persistence

open RealIntervalDecomposition RectangleMeasure

variable {k : Type u} [Field k]
  (M : PModule.{u,0,u} k ℝ)

private def scalarCrossing (s t : ℝ) : Set (ScalarIndex M) :=
  {j | s ∈ scalarSupport M j ∧ t ∈ scalarSupport M j}

private theorem scalarSupport_bounds_of_mem_rectangleCell {a b c d : ℝ}
    {j : ScalarIndex M} (hbc : b < c)
    (hj : j.1.val ∈ rectangleCell a b c d) :
    b ∈ scalarSupport M j ∧ c ∈ scalarSupport M j := by
  change (a ∈ j.1.val.1.lower ∧ b ∈ j.1.val.1.upper) ∧
      (c ∈ j.1.val.2.lower ∧ d ∈ j.1.val.2.upper) at hj
  change b ∈ j.1.val.1.upper ∩ j.1.val.2.lower ∧
      c ∈ j.1.val.1.upper ∩ j.1.val.2.lower
  exact ⟨⟨hj.1.2, Cut.lower_of_le hbc.le hj.2.1⟩,
    ⟨Cut.upper_of_le hbc.le hj.1.2, hj.2.1⟩⟩

private theorem positiveScalarWidth_of_mem_rectangleCell {a b c d : ℝ}
    {j : ScalarIndex M} (hbc : b < c)
    (hj : j.1.val ∈ rectangleCell a b c d) :
    PositiveScalarWidth M j := by
  obtain ⟨hb, hc⟩ := scalarSupport_bounds_of_mem_rectangleCell M hbc hj
  exact ⟨b, c, hbc, hb, hc⟩

private theorem scalarCrossing_ac_subset_bc {a b c : ℝ} (hab : a < b)
    (hbc : b < c) : scalarCrossing M a c ⊆ scalarCrossing M b c := by
  intro j hj
  refine ⟨?_, hj.2⟩
  exact (scalarSupport_ordConnected M j).out hj.1 hj.2 ⟨hab.le, hbc.le⟩

private theorem scalarCrossing_bd_subset_bc {b c d : ℝ} (hbc : b < c)
    (hcd : c < d) : scalarCrossing M b d ⊆ scalarCrossing M b c := by
  intro j hj
  refine ⟨hj.1, ?_⟩
  exact (scalarSupport_ordConnected M j).out hj.1 hj.2 ⟨hbc.le, hcd.le⟩

private theorem scalarCrossing_ac_inter_bd_eq_ad {a b c d : ℝ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    scalarCrossing M a c ∩ scalarCrossing M b d = scalarCrossing M a d := by
  ext j
  constructor
  · rintro ⟨hac, hbd⟩
    exact ⟨hac.1, hbd.2⟩
  · intro had
    refine ⟨⟨had.1, ?_⟩, ⟨?_, had.2⟩⟩
    · exact (scalarSupport_ordConnected M j).out had.1 had.2
        ⟨(hab.le.trans hbc.le), hcd.le⟩
    · exact (scalarSupport_ordConnected M j).out had.1 had.2
        ⟨hab.le, hbc.le.trans hcd.le⟩

private theorem scalarCrossing_difference_eq_rectangleCell {a b c d : ℝ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    scalarCrossing M b c \ (scalarCrossing M a c ∪ scalarCrossing M b d) =
      {j | j.1.val ∈ rectangleCell a b c d} := by
  ext j
  constructor
  · rintro ⟨⟨hb, hc⟩, h⟩
    have hal : a ∈ j.1.val.1.lower :=
      (j.1.val.1.mem_lower_or_upper a).resolve_right fun ha =>
        h (.inl ⟨⟨ha, Cut.lower_of_le hab.le hb.2⟩, hc⟩)
    have hdu : d ∈ j.1.val.2.upper :=
      (j.1.val.2.mem_lower_or_upper d).resolve_left fun hd =>
        h (.inr ⟨hb, ⟨Cut.upper_of_le hcd.le hc.1, hd⟩⟩)
    exact ⟨⟨hal, hb.1⟩, ⟨hc.2, hdu⟩⟩
  · rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    refine ⟨⟨⟨hb, Cut.lower_of_le hbc.le hc⟩, ⟨Cut.upper_of_le hbc.le hb, hc⟩⟩, ?_⟩
    rintro (hac | hbd)
    · exact Cut.not_mem_upper ha hac.1.1
    · exact Cut.not_mem_upper hbd.2.2 hd

variable [∀ t, FiniteDimensional k (M.obj t)]

private theorem rectangleOccurrences_finite {a b c d : ℝ} (hbc : b < c) :
    Set.Finite {j : ScalarIndex M | j.1.val ∈ rectangleCell a b c d} :=
  (scalar_crossing_finite M b c).subset fun _ hj =>
    scalarSupport_bounds_of_mem_rectangleCell M hbc hj

private theorem scalarRectangle_card_alternating {a b c d : ℝ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    Nat.card {j : ScalarIndex M | j.1.val ∈ rectangleCell a b c d} +
        Nat.card (scalarCrossing M a c) + Nat.card (scalarCrossing M b d) =
      Nat.card (scalarCrossing M b c) + Nat.card (scalarCrossing M a d) := by
  classical
  let A := scalarCrossing M b c
  let X := scalarCrossing M a c
  let Y := scalarCrossing M b d
  let Z := scalarCrossing M a d
  have hX : X ⊆ A := scalarCrossing_ac_subset_bc M hab hbc
  have hY : Y ⊆ A := scalarCrossing_bd_subset_bc M hbc hcd
  have hXY : X ∩ Y = Z := scalarCrossing_ac_inter_bd_eq_ad M hab hbc hcd
  have hR : A \ (X ∪ Y) = {j | j.1.val ∈ rectangleCell a b c d} :=
    scalarCrossing_difference_eq_rectangleCell M hab hbc hcd
  have hA : A.Finite := scalar_crossing_finite M b c
  have hdiff := Set.ncard_sdiff_add_ncard_of_subset (Set.union_subset hX hY) hA
  have hunion := Set.ncard_union_add_ncard_inter X Y (hA.subset hX) (hA.subset hY)
  rw [hXY] at hunion
  rw [hR] at hdiff
  have hcounts :
      ({j | j.1.val ∈ rectangleCell a b c d} : Set (ScalarIndex M)).ncard +
          X.ncard + Y.ncard = A.ncard + Z.ncard := by
    omega
  simpa only [Nat.card_coe_set_eq] using hcounts

/-- The finite persistence measure on a strict rectangle equals the number of actual
positive-width occurrences of the selected scalar decomposition in its exact decorated
rectangle cell. -/
theorem persistenceMeasureValue_eq_card_scalarRectangle {a b c d : ℝ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    persistenceMeasureValue M hab.le hbc.le hcd.le =
      Nat.card {j : ScalarIndex M // j.1.val ∈ rectangleCell a b c d} := by
  have hfour := persistenceMeasureValue_four_rank M hab.le hbc.le hcd.le
  rw [persistenceImage_finrank_eq_scalar_crossing M b c hbc,
    persistenceImage_finrank_eq_scalar_crossing M a c (hab.trans hbc),
    persistenceImage_finrank_eq_scalar_crossing M b d (hbc.trans hcd),
    persistenceImage_finrank_eq_scalar_crossing M a d
      ((hab.trans hbc).trans hcd)] at hfour
  have hcounts := scalarRectangle_card_alternating M hab hbc hcd
  change Nat.card {j : ScalarIndex M // j.1.val ∈ rectangleCell a b c d} +
      Nat.card (scalarCrossing M a c) + Nat.card (scalarCrossing M b d) =
    Nat.card (scalarCrossing M b c) + Nat.card (scalarCrossing M a d) at hcounts
  change (_ : ℤ) = (Nat.card (scalarCrossing M b c) : ℤ) - Nat.card (scalarCrossing M a c) -
    Nat.card (scalarCrossing M b d) + Nat.card (scalarCrossing M a d) at hfour
  omega

open scoped Classical

private noncomputable def rectangleCutPairs {a b c d : ℝ} (hbc : b < c) :
    Multiset (Cut ℝ × Cut ℝ) :=
  (rectangleOccurrences_finite M (a := a) (d := d) hbc).toFinset.val.map (fun j => j.1.val)

private theorem rectangleCutPairs_filter_card {a b c d : ℝ} (hbc : b < c)
    {U : Set (Cut ℝ × Cut ℝ)} (hUK : U ⊆ rectangleCell a b c d) :
    ((rectangleCutPairs M (a := a) (d := d) hbc).filter (· ∈ U)).card =
      Nat.card {j : ScalarIndex M // j.1.val ∈ U} := by
  let hK := rectangleOccurrences_finite M (a := a) (d := d) hbc
  have hU : Set.Finite {j : ScalarIndex M | j.1.val ∈ U} := hK.subset fun _ hj => hUK hj
  have hrestrict : hK.toFinset.filter (fun j => j.1.val ∈ U) = hU.toFinset := by
    ext j
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, and_iff_right_iff_imp]
    exact fun hj => hUK hj
  rw [rectangleCutPairs, Multiset.filter_map, Multiset.card_map]
  change (hK.toFinset.filter (fun j => j.1.val ∈ U)).card = _
  rw [hrestrict]
  exact (Set.ncard_eq_toFinset_card _ hU).symm

private theorem moduleRectangleContent_eq_rectangleCutPairs_filter_card {a b c d : ℝ}
    (hbc : b < c) (hQ : M.QTame) {U : Set (Cut ℝ × Cut ℝ)}
    (hU : U ∈ separatedRectangleCells) (hUK : U ⊆ rectangleCell a b c d) :
    moduleRectangleContent M hQ U =
      ((rectangleCutPairs M (a := a) (d := d) hbc).filter (· ∈ U)).card := by
  rcases hU with rfl | ⟨a', b', c', d', hab', hbc', hcd', rfl⟩
  · simp
  · rw [rectangleCutPairs_filter_card M hbc hUK,
      moduleRectangleContent_apply M hQ a' b' c' d' hab' hbc' hcd']
    exact persistenceMeasureValue_eq_card_scalarRectangle M hab' hbc' hcd'

/-- The canonical multiplicity of a decorated cut pair in a strict rectangle is the
number of positive-width occurrences at that pair in the selected scalar decomposition. -/
theorem moduleDiagramMultiplicity_eq_card_positiveScalarOccurrence
    {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    {p : Cut ℝ × Cut ℝ} (hp : p ∈ rectangleCell a b c d) :
    moduleDiagramMultiplicity M (PModule.qTame_of_finiteDimensional M (fun _ => inferInstance)) p =
      Nat.card (PositiveScalarOccurrence M p) := by
  let _ : DecidableEq (Cut ℝ × Cut ℝ) := fun x y => Classical.propDecidable (x = y)
  let hQ := PModule.qTame_of_finiteDimensional M (fun _ => inferInstance)
  let points := rectangleCutPairs M (a := a) (d := d) hbc
  let _ : Finite (PositiveScalarOccurrence M p) := (positiveScalarOccurrence_finite M p).to_subtype
  have hcount := contentMultiplicity_eq_count isSetSemiring_separatedRectangleCells
    (fun _ hpq => exists_rectangleCell_separating hpq hbc hp) (moduleRectangleContent M hQ)
    (show rectangleCell a b c d ∈ separatedRectangleCells from
      Or.inr ⟨a, b, c, d, hab, hbc, hcd, rfl⟩) points
    (fun _ hU hUK => moduleRectangleContent_eq_rectangleCutPairs_filter_card M hbc hQ hU hUK) hp
  let e : {j : ScalarIndex M // p = j.1.val} ≃ PositiveScalarOccurrence M p :=
    { toFun := fun j => ⟨j.val, j.property.symm, positiveScalarWidth_of_mem_rectangleCell M hbc
        (j.property ▸ hp)⟩
      invFun := fun j => ⟨j.val, j.property.1.symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    _ = points.count p := hcount
    _ = Nat.card {j : ScalarIndex M // p = j.1.val} := by
      rw [Multiset.count_eq_card_filter_eq]
      exact rectangleCutPairs_filter_card M hbc
        (U := {q | p = q}) (fun _ hq => hq ▸ hp)
    _ = _ := Nat.card_congr e

end TDA.Persistence
