import TDA.Sheaf.RationalPLPipeline
import TDA.Sheaf.RationalPLMatching
import TDA.Sheaf.RationalPointProjectionSheaf
import TDA.Sheaf.PLProjectedDirectionMax

/-!
# Projected graded barcodes of rational PL maps over F₂

The reference computation stores rational endpoints before normalization. Rescaling each
occurrence gives the support of a bar of the iterated derived direct image. The maximum
squared cost over the supplied directions bounds the squared planar convolution distance
from below.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory DerivedCategory
open scoped ENNReal InnerProductSpace

namespace TDA.Sheaf.RationalPLPipeline

open RationalPLStars RationalPointProjection RationalGraded RationalPLBarcode BandConvolution
open RealConstructible RealStratification
open TDA.Filtration.RationalAlpha (Plane castPoint)
open RationalPLNerve (facets)

attribute [local instance] HasDerivedCategory.standard
attribute [local irreducible] bars cuts facets gradedBarcode best

variable {n m : ℕ}

/-- Interpret a nonnegative rational cost in the extended nonnegative reals, preserving ⊤. -/
def val (c : Cost) : ℝ≥0∞ := scale 1 c

/-- Scale from raw heights to unit heights for a nonzero covector. -/
def s (v : Pt) : ℝ := (Real.sqrt (directionSq v : ℝ))⁻¹

/-- Normalization of a nonzero covector preserves the order of heights. -/
theorem s_pos {v : Pt} (hv : v ≠ 0) : 0 < s v :=
  inv_pos.mpr (directionNorm_pos hv)

/-- The Euclidean unit direction of a nonzero rational covector. -/
def unit (v : Pt) (hv : v ≠ 0) : UnitDir :=
  ⟨unitDirection v, unitDirection_norm hv⟩

/-- Bounded derived image of constant F₂ coefficients along the scaled PL height. -/
def proj (X : PL n) (v : Pt) : Bounded (TopologicalSheaf (ModuleCat.{0} (ZMod 2)) realLine) :=
  boundedDirectImageRealizationHeight (ZMod 2) (K X) (hReal X v (s v))

/-- Extended convolution distance of the two planar PL derived direct images over F₂. -/
def planeDistance (X : PL n) (Y : PL m) : ℝ≥0∞ :=
  NormedBand.convolutionDistance (ZMod 2) Plane
    (planeImage (ZMod 2) (K X) (castPoint ∘ X.1))
    (planeImage (ZMod 2) (K Y) (castPoint ∘ Y.1))

/-- Unit projection agrees at each labelled vertex with scaling the rational dot product. -/
theorem unit_bridge (X : PL n) (v : Pt) (hv : v ≠ 0) :
    BandConvolution.heights (castPoint ∘ X.1) (unit v hv) = hReal X v (s v) := by
  funext i
  change ⟪s v • castPoint v, castPoint (X.1 i)⟫_ℝ = s v * (dot v (X.1 i) : ℝ)
  rw [real_inner_smul_left, cast_dot_eq_inner]

/-- Squaring and dividing by the squared norm realizes the square of the scaled cost. -/
theorem normalizedSq_ok (v : Pt) (hv : v ≠ 0) (t : Cost) (ht : 0 ≤ t) :
    val (normalizedSq v t) = scale (s v) t ^ 2 := by
  have he : normalizedSq v t = squareDiv (directionSq v) t := by
    cases t using WithTop.recTopCoe <;> rfl
  rw [he]
  exact scale_squareDiv (directionSq_pos hv) ht

/-- Each nonzero direction gives the squared band distance of the two bounded height
images, including infinite distance. Each side uses its own complex and breakpoint grid. -/
theorem row_ok (X : PL n) (Y : PL m) {v : Pt} (hv : v ≠ 0) :
    val (row X Y v).2.2.2 = distanceB (proj X v) (proj Y v) ^ 2 := by
  have ha := s_pos hv
  have x := facetAmplitude X v (s v)
  have y := facetAmplitude Y v (s v)
  have : (proj X v).obj.IsGE 0 := x.1
  have : (proj X v).obj.IsLE ((facets X).length - 1 : ℤ) := x.2
  have : (proj Y v).obj.IsGE 0 := y.1
  have : (proj Y v).obj.IsLE ((facets Y).length - 1 : ℤ) := y.2
  refine (normalizedSq_ok v hv _ (best_nonneg (bars X v) (bars Y v))).trans ?_
  apply congrArg (fun d : ℝ≥0∞ => d ^ 2)
  exact (bars_best_ok X v Y (s v) ha).trans
    (distanceB_eq_gradedBarcodeMatchingDistance (cuts_ok X v ha).1 (cuts_ok Y v ha).1
      (proj X v) (proj Y v) 0 ((facets X).length - 1 : ℤ) 0 ((facets Y).length - 1 : ℤ)
      (gridConstructible X v ha) (gridConstructible Y v ha)).symm

private def projectionIso (X : PL n) (v : Pt) (hv : v ≠ 0) :
    projectedB (ZMod 2) (K X) (castPoint ∘ X.1) (unit v hv) ≅ proj X v :=
  projectedIsoB (ZMod 2) (K X) (castPoint ∘ X.1) (unit v hv) ≪≫
    congrIsoOfEq (boundedDirectImageRealizationHeight (ZMod 2) (K X))
      (unit_bridge X v hv)

/-- The height distance is the graded matching distance of the two planar derived images
projected onto the Euclidean unit direction. -/
theorem projected_bridge (X : PL n) (Y : PL m) {v : Pt} (hv : v ≠ 0) :
    distanceB (proj X v) (proj Y v) =
      projectedMatching (ZMod 2) (K X) (castPoint ∘ X.1)
        (K Y) (castPoint ∘ Y.1) (unit v hv) :=
  (distanceB_congr (projectionIso X v hv).symm (projectionIso Y v hv).symm).trans
    (projectedIsometryB (ZMod 2) (K X) (castPoint ∘ X.1) (K Y) (castPoint ∘ Y.1) (unit v hv))

/-- Support multiset in degree `z` of the graded barcode of the projected planar image. -/
def projectedSets (X : PL n) (v : Pt) (hv : v ≠ 0) (z : ℤ) : Multiset (Set ℝ) :=
  let p := castPoint ∘ X.1
  let u := unit v hv
  gradedBarcodeSets (ZMod 2) (strictMono_sortedBreakpoints
    (vertexHeights (BandConvolution.heights p u)))
    (projectedB (ZMod 2) (K X) p u).obj
    (projectedConstructible (ZMod 2) (K X) p u) z

/-- Scaling the returned bars gives exactly the supports of the projected derived image
in every integer degree, with their multiplicities. -/
theorem projected_bars_ok (X : PL n) {v : Pt} (hv : v ≠ 0) (z : ℤ) :
    supports (s v) (s_pos hv) (bars X v) z = projectedSets X v hv z := by
  let e := (Bounded.ι (C := TopologicalSheaf (ModuleCat.{0} (ZMod 2)) realLine)).mapIso
    (projectionIso X v hv).symm
  have h := gridConstructible X v (s_pos hv)
  have h' := HasConstructibleCohomology.of_iso e h
  refine (bars_ok X v (s_pos hv) z).trans ?_
  refine (gradedBarcodeSets_eq_of_iso (ZMod 2) (cuts_ok X v (s_pos hv)).1 e h h' z).trans ?_
  exact gradedBarcodeSets_eq (ZMod 2) (cuts_ok X v (s_pos hv)).1
    (strictMono_sortedBreakpoints (vertexHeights
      (BandConvolution.heights (castPoint ∘ X.1) (unit v hv)))) _ h'
    (projectedConstructible (ZMod 2) (K X) (castPoint ∘ X.1) (unit v hv)) z

private theorem max_cost (X : PL n) (Y : PL m) (vs : List Pt) (h : 0 ∉ vs) :
    val (((vs.map (row X Y)).map (fun r => r.2.2.2)).foldr max 0) =
      (⨆ v ∈ vs, distanceB (proj X v) (proj Y v)) ^ 2 := by
  induction vs with
  | nil => simp [val]
  | cons v vs ih =>
    have hv : v ≠ 0 := fun e => h (List.mem_cons.mpr (.inl e.symm))
    have ht : 0 ∉ vs := fun ht => h (List.mem_cons.mpr (.inr ht))
    have hm : Monotone val := scale_mono one_pos
    have hs : Monotone (fun a : ℝ≥0∞ => a ^ 2) :=
      (WithTop.pow_right_strictMono (α := NNReal) (n := 2) (by decide)).monotone
    have hc (f : Pt → ℝ≥0∞) :
        (⨆ w ∈ v :: vs, f w) = max (f v) (⨆ w ∈ vs, f w) := by
      change _ = f v ⊔ ⨆ w ∈ vs, f w
      simp [iSup_or, iSup_sup_eq]
    rw [List.map_cons, List.map_cons, List.foldr_cons, hm.map_max, row_ok X Y hv, ih ht,
      hc]
    exact hs.map_max.symm

/-- Every successful run retains the rows in order, including duplicates. Its maximum
is the square of the supremum of the projected distances and bounds the square of the
planar convolution distance from below. -/
theorem run_ok (X : PL n) (Y : PL m) {vs : List Pt} {rs : List Row} {c : Cost}
    (h : run X Y vs = some (rs, c)) :
    rs = vs.map (row X Y) ∧
    val c = (⨆ v ∈ vs, distanceB (proj X v) (proj Y v)) ^ 2 ∧
    val c ≤ planeDistance X Y ^ 2 := by
  unfold run at h
  split at h
  · contradiction
  next valid =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    have hn : 0 ∉ vs := fun h0 => valid (.inr h0)
    have he := max_cost X Y vs hn
    refine ⟨rfl, he, he.le.trans (ENNReal.pow_le_pow_left ?_)⟩
    refine iSup_le fun v => iSup_le fun hmem => ?_
    have hv : v ≠ 0 := fun e => hn (e ▸ hmem)
    rw [projected_bridge X Y hv]
    exact directionMax_le_convolutionDistance (ZMod 2) (K X) (castPoint ∘ X.1)
      (K Y) (castPoint ∘ Y.1) {unit v hv} (Finset.singleton_nonempty _)

end TDA.Sheaf.RationalPLPipeline
