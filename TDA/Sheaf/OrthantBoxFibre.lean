import TDA.Sheaf.OrthantBoxBand

/-! # The closed part omitted by a strict birth orthant in a box fibre -/

noncomputable section

open CategoryTheory Set TopCat Topology
open scoped NNReal

namespace TDA.Sheaf.OrthantBirthFixture

/-- The closed complement of the birth open inside the sup-norm box over the output point. -/
def omitted (r : ℝ≥0) (a y : Plane) : Set Plane := Metric.closedBall y r \ strictOpen a

private theorem mem_box (r : ℝ≥0) (x y : Plane) :
    x ∈ Metric.closedBall y r ↔ lower r y ≤ x ∧ x ≤ fun i => y i + r := by
  rw [Metric.mem_closedBall, dist_pi_le_iff r.coe_nonneg]
  simp only [Real.dist_eq, abs_le]
  constructor
  · intro h
    exact ⟨fun i => by dsimp [lower]; linarith [(h i).1], fun i => by linarith [(h i).2]⟩
  · rintro ⟨l, u⟩ i
    exact ⟨by linarith [show y i - r ≤ x i from l i],
      by linarith [show x i ≤ y i + r from u i]⟩

private theorem mem_omitted_of_le {r : ℝ≥0} {a y x z : Plane} (hx : x ∈ omitted r a y)
    (hl : lower r y ≤ z) (hz : z ≤ x) : z ∈ omitted r a y :=
  ⟨(mem_box r z y).mpr ⟨hl, hz.trans ((mem_box r x y).mp hx.1).2⟩,
    fun h => hx.2 fun i => (h i).trans_le (hz i)⟩

/-- The omitted part is nonempty exactly when the lower corner lies outside the strict orthant. -/
theorem omitted_nonempty_iff (r : ℝ≥0) (a y : Plane) :
    (omitted r a y).Nonempty ↔ lower r y ∉ strictOpen a := by
  constructor
  · rintro ⟨x, hx⟩
    exact (mem_omitted_of_le hx le_rfl ((mem_box r x y).mp hx.1).1).2
  · intro h
    exact ⟨lower r y, (mem_box r _ y).mpr ⟨le_rfl, fun i =>
      (sub_le_self _ r.coe_nonneg).trans (le_add_of_nonneg_right r.coe_nonneg)⟩, h⟩

private theorem compact_omitted (r : ℝ≥0) (a y : Plane) : IsCompact (omitted r a y) :=
  (isCompact_closedBall y r).diff (strictOpen a).isOpen

private def firstCoord (x : Plane) : ℝ := x 0

private theorem convex_projection (r : ℝ≥0) (a y : Plane) :
    Convex ℝ (firstCoord '' omitted r a y) := by
  rw [convex_iff_ordConnected]
  refine ⟨?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨z, hz, rfl⟩ t ⟨ht₁, ht₂⟩
  let w : Plane := Function.update z 0 t
  refine ⟨w, mem_omitted_of_le hz (fun i => ?_) (fun i => ?_), by simp [firstCoord, w]⟩
  · by_cases hi : i = 0
    · subst i
      exact (show lower r y 0 ≤ firstCoord x from ((mem_box r x y).mp hx.1).1 0).trans
        (by simpa [w] using ht₁)
    · simpa [w, hi] using ((mem_box r z y).mp hz.1).1 i
  · by_cases hi : i = 0
    · subst i
      simpa [w, firstCoord] using ht₂
    · simp [w, hi]

private theorem convex_slice (r : ℝ≥0) (a y : Plane) (t : ℝ) :
    Convex ℝ (omitted r a y ∩ firstCoord ⁻¹' {t}) := by
  intro x hx z hz u v hu hv huv
  have hx₀ : x 0 = t := hx.2
  have hz₀ : z 0 = t := hz.2
  have hcoord (i : Fin 2) : (u • x + v • z) i = u * x i + v * z i := rfl
  have hbound (i : Fin 2) :
      (u • x + v • z) i ∈ Icc (lower r y i) (max (x i) (z i)) :=
    (convex_Icc _ _) ⟨((mem_box r x y).mp hx.1.1).1 i, le_max_left _ _⟩
      ⟨((mem_box r z y).mp hz.1.1).1 i, le_max_right _ _⟩ hu hv huv
  have h₀ : (u • x + v • z) 0 = t := by rw [hcoord, hx₀, hz₀, ← add_mul, huv, one_mul]
  refine ⟨?_, h₀⟩
  rcases le_total (x 1) (z 1) with h | h
  · apply mem_omitted_of_le hz.1 (fun i => (hbound i).1)
    intro i
    fin_cases i
    · exact h₀.le.trans hz₀.ge
    · exact (hbound 1).2.trans_eq (max_eq_right h)
  · apply mem_omitted_of_le hx.1 (fun i => (hbound i).1)
    intro i
    fin_cases i
    · exact h₀.le.trans hx₀.ge
    · exact (hbound 1).2.trans_eq (max_eq_left h)

attribute [local instance] HasDerivedCategory.standard

/-- A nonempty omitted part has the derived cohomology of a point for constant complexes.
Projection to the first coordinate has a compact interval as its image and compact convex
vertical slices, including singleton slices along the boundary. -/
theorem isIso_derivedUnit_omitted (k : Type) [Field k] (r : ℝ≥0) (a y : Plane)
    (hne : (omitted r a y).Nonempty) :
    IsIso (derivedUnit k (toPt (TopCat.of (omitted r a y)))) := by
  let C := omitted r a y
  let S := firstCoord '' C
  have hc := compact_omitted r a y
  let : CompactSpace C := isCompact_iff_compactSpace.mp hc
  have hcont : Continuous firstCoord := continuous_apply 0
  let p : TopCat.of C ⟶ TopCat.of S := TopCat.ofHom
    ⟨fun x => ⟨firstCoord x.val, mem_image_of_mem _ x.property⟩,
      (hcont.comp continuous_subtype_val).subtype_mk _⟩
  have hp : IsIso (derivedUnit k p) := by
    refine isIso_derivedUnit_of_compactFibres k p.hom.continuous.isClosedMap
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of C ⟶ TopCat.of Plane) ?_
    intro t
    let F := C ∩ firstCoord ⁻¹' {t.val}
    have hF : IsCompact F := hc.inter_right (isClosed_singleton.preimage hcont)
    obtain ⟨x, hx, he⟩ := t.property
    let i : TopCat.of F ⟶ TopCat.of C := TopCat.ofHom
      ⟨fun z => ⟨z.val, z.property.1⟩, continuous_subtype_val.subtype_mk _⟩
    refine ⟨TopCat.of F, isCompact_iff_compactSpace.mp hF, inferInstance, i,
      IsInducing.subtypeVal, ?_, ?_⟩
    · ext z
      constructor
      · rintro ⟨w, rfl⟩
        exact Subtype.ext w.property.2
      · intro hz
        exact ⟨⟨z.val, z.property, congrArg Subtype.val (show p z = t from hz)⟩, rfl⟩
    · intro _
      exact isIso_derivedUnit_toPt_of_isCompact_convex k hF (convex_slice r a y t.val)
        ⟨x, hx, he⟩
  have hs := isIso_derivedUnit_toPt_of_isCompact_convex k (hc.image hcont)
    (convex_projection r a y) (hne.image firstCoord)
  change IsIso (derivedUnit k (p ≫ toPt (TopCat.of S)))
  rw [NatTrans.isIso_iff_isIso_app]
  intro M
  rw [derivedUnit_comp_app']
  infer_instance

end TDA.Sheaf.OrthantBirthFixture
