import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Topology.Homotopy.Affine
import TDA.Filtration.FilterFunction
import TDA.Topology.Realization

set_option autoImplicit false
universe u

/-!
# Directional lower-star subcomplexes of geometric simplicial complexes

The height of a face is the maximum of the directional heights of its vertices. Its closed
sublevels are the geometric lower-star subcomplexes, with tied vertices included.
-/

namespace TDA.Topology.DirectionalLowerStar

open CategoryTheory Convexity Geometry
open scoped Classical

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The linear height in direction `u`. -/
def height (u : E) (x : E) : ℝ := inner ℝ u x

/-- The vertices of a geometric simplicial complex, with their ambient points retained. -/
abbrev Vertex (K : Geometry.SimplicialComplex ℝ E) :=
  {v : E // v ∈ K.vertices}

/-- The embedding of a geometric face's vertices into the complex's vertex type. -/
private noncomputable def faceLabelEmbedding (K : Geometry.SimplicialComplex ℝ E) (s : Finset E)
    (hs : s ∈ K.faces) : s ↪ Vertex K := by
  classical
  refine ⟨fun x => ⟨x.1, K.down_closed hs
    (Finset.singleton_subset_iff.mpr x.2) (Finset.singleton_nonempty _)⟩, ?_⟩
  intro x y h
  apply Subtype.val_injective
  exact congrArg (fun z : Vertex K => z.val) h

/-- The labels in a geometric face, regarded as vertices of the complex. -/
private noncomputable def faceLabels (K : Geometry.SimplicialComplex ℝ E) (s : Finset E)
    (hs : s ∈ K.faces) : Finset (Vertex K) := by
  classical
  exact s.attach.map (faceLabelEmbedding K s hs)

private theorem image_faceLabels (K : Geometry.SimplicialComplex ℝ E) (s : Finset E)
    (hs : s ∈ K.faces) : (faceLabels K s hs).image Subtype.val = s := by
  classical
  unfold faceLabels
  rw [Finset.map_eq_image, Finset.image_image]
  change s.attach.image (fun x : s => (faceLabelEmbedding K s hs x).val) = s
  rw [show (fun x : s => (faceLabelEmbedding K s hs x).val) = Subtype.val from rfl]
  ext x
  simp

/-- The abstract face complex carried by the vertices of a geometric complex. -/
noncomputable def labelComplex (K : Geometry.SimplicialComplex ℝ E) :
    PreAbstractSimplicialComplex (Vertex K) := by
  classical
  let faces : Set (Finset (Vertex K)) :=
    {s | s.Nonempty ∧ s.image Subtype.val ∈ K.faces}
  refine ⟨faces, ?_⟩
  intro s hs
  change s.Nonempty ∧ s.image Subtype.val ∈ K.faces at hs
  refine ⟨hs.1, ?_⟩
  intro t hts ht
  refine ⟨ht, K.down_closed hs.2 (Finset.image_mono Subtype.val hts) ?_⟩
  rcases ht with ⟨v, hv⟩
  exact ⟨v.val, Finset.mem_image.mpr ⟨v, hv, rfl⟩⟩

private theorem faceLabels_mem_labelComplex (K : Geometry.SimplicialComplex ℝ E)
    (s : Finset E) (hs : s ∈ K.faces) : faceLabels K s hs ∈ labelComplex K := by
  classical
  change (faceLabels K s hs).Nonempty ∧
    (faceLabels K s hs).image Subtype.val ∈ K.faces
  constructor
  · by_contra h
    have h0 : faceLabels K s hs = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have hs0 : s = ∅ := by
      rw [← image_faceLabels K s hs, h0]
      simp
    exact (K.nonempty_of_mem_faces hs).ne_empty hs0
  · rw [image_faceLabels (K := K) (s := s) (hs := hs)]
    exact hs

/-- The closed lower-star subcomplex of the label complex at threshold `t`. -/
noncomputable def labelSubcomplex (K : Geometry.SimplicialComplex ℝ E) (u : E) (t : ℝ) :
    PreAbstractSimplicialComplex (Vertex K) := by
  classical
  let faces : Set (Finset (Vertex K)) :=
    {s | s ∈ (labelComplex K).faces ∧ ∀ v ∈ s, height u v.val ≤ t}
  refine ⟨faces, ?_⟩
  intro s hs
  change s ∈ (labelComplex K).faces ∧ ∀ v ∈ s, height u v.val ≤ t at hs
  refine ⟨(labelComplex K).isRelLowerSet_faces hs.1 |>.1, ?_⟩
  intro q hqs hq
  refine ⟨(labelComplex K).isRelLowerSet_faces hs.1 |>.2 hqs hq, ?_⟩
  intro v hv
  exact hs.2 v (hqs hv)

/-- Membership in a label lower star means that every supported vertex has height at most `t`. -/
theorem mem_labelSubcomplex_iff (K : Geometry.SimplicialComplex ℝ E) (u : E) (t : ℝ)
    (s : Finset (Vertex K)) :
    s ∈ (labelSubcomplex K u t).faces ↔
      s ∈ (labelComplex K).faces ∧ ∀ v ∈ s, height u v.val ≤ t := Iff.rfl

/-- The barycentric realization of the abstract complex on the geometric vertices. -/
abbrev GeometricRealization (K : Geometry.SimplicialComplex ℝ E) :=
  TDA.Topology.Realization (labelComplex K)

private theorem mem_range_map_val {V : Type*} (S : Set V) (a : StdSimplex ℝ V) :
    a ∈ Set.range (StdSimplex.map (R := ℝ) (Subtype.val : S → V)) ↔
      (a.weights.support : Set V) ⊆ S := by
  rw [StdSimplex.mem_range_map_iff, Subtype.range_val, Finsupp.support_subset_iff]

private theorem compactSpace_realization {V : Type*}
    (L : PreAbstractSimplicialComplex V) [Finite V] :
    CompactSpace (TDA.Topology.Realization L) := by
  classical
  let : Fintype V := Fintype.ofFinite V
  have hdecomp : {p : StdSimplex ℝ V | p.weights.support ∈ L.faces} =
      ⋃ s : {s : Finset V // s ∈ L.faces},
        {p : StdSimplex ℝ V | p.weights.support ⊆ s.val} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hp
      exact ⟨⟨p.weights.support, hp⟩, by intro x hx; exact hx⟩
    · rintro ⟨⟨s, hs⟩, hsub⟩
      exact (L.isRelLowerSet_faces hs).2 hsub p.support_weights_nonempty
  have hcompact : IsCompact {p : StdSimplex ℝ V | p.weights.support ∈ L.faces} := by
    rw [hdecomp]
    apply isCompact_iUnion
    intro s
    have hset : {p : StdSimplex ℝ V | p.weights.support ⊆ s.val} =
        Set.range (StdSimplex.map (R := ℝ) (Subtype.val : s.val → V)) := by
      ext p
      exact (mem_range_map_val s.val p).symm
    rw [hset]
    exact isCompact_range (StdSimplex.continuous_map ℝ (Subtype.val : s.val → V))
  exact isCompact_iff_compactSpace.mp hcompact

variable {K : Geometry.SimplicialComplex ℝ E}

private def barycentricPoint (p : StdSimplex ℝ (Vertex K)) : E :=
  p.weights.sum fun v w => w • v.val

private def moment (p : StdSimplex ℝ E) : E :=
  p.weights.sum fun x w => w • x

private theorem height_moment_eq_sum (u : E) (p : StdSimplex ℝ E) :
    height u (moment p) = ∑ x ∈ p.weights.support, p.weights x * height u x := by
  classical
  unfold height moment
  rw [Finsupp.inner_sum]
  simp [Finsupp.sum, real_inner_smul_right]

private theorem height_moment_le (u : E) (t : ℝ) (p : StdSimplex ℝ E)
    (h : ∀ x ∈ p.weights.support, height u x ≤ t) : height u (moment p) ≤ t := by
  have htotal : (∑ x ∈ p.weights.support, p.weights x) = 1 := by
    simpa only [Finsupp.sum] using p.total
  calc
    height u (moment p) = ∑ x ∈ p.weights.support, p.weights x * height u x :=
      height_moment_eq_sum u p
    _ ≤ ∑ x ∈ p.weights.support, p.weights x * t := by
      apply Finset.sum_le_sum
      intro x hx
      exact mul_le_mul_of_nonneg_left (h x hx) (p.weights_nonneg x)
    _ = 1 * t := by rw [← Finset.sum_mul, htotal]
    _ = t := one_mul t

private theorem height_moment_gt (u : E) (t : ℝ) (p : StdSimplex ℝ E)
    (h : ∀ x ∈ p.weights.support, t < height u x) : t < height u (moment p) := by
  have htotal : (∑ x ∈ p.weights.support, p.weights x) = 1 := by
    simpa only [Finsupp.sum] using p.total
  have hsum : (∑ x ∈ p.weights.support, p.weights x * t) = t := by
    rw [← Finset.sum_mul, htotal]
    exact one_mul t
  calc
    t = ∑ x ∈ p.weights.support, p.weights x * t := hsum.symm
    _ < ∑ x ∈ p.weights.support, p.weights x * height u x := by
      apply Finset.sum_lt_sum
      · intro x hx
        have hw : 0 < p.weights x :=
          lt_of_le_of_ne (p.weights_nonneg x) (Ne.symm (Finsupp.mem_support_iff.mp hx))
        exact le_of_lt (mul_lt_mul_of_pos_left (h x hx) hw)
      · obtain ⟨x, hx⟩ := p.support_weights_nonempty
        have hw : 0 < p.weights x :=
          lt_of_le_of_ne (p.weights_nonneg x) (Ne.symm (Finsupp.mem_support_iff.mp hx))
        exact ⟨x, hx, mul_lt_mul_of_pos_left (h x hx) hw⟩
    _ = height u (moment p) := (height_moment_eq_sum u p).symm

private noncomputable def ambientSimplex (p : StdSimplex ℝ (Vertex K)) : StdSimplex ℝ E :=
  p.map Subtype.val

private theorem ambientSimplex_support (p : StdSimplex ℝ (Vertex K)) :
    (ambientSimplex p).weights.support = p.weights.support.image Subtype.val := by
  rw [ambientSimplex, StdSimplex.weights_map,
    Finsupp.mapDomain_support_of_injective Subtype.val_injective]

private theorem moment_ambientSimplex (p : StdSimplex ℝ (Vertex K)) :
    moment (ambientSimplex p) = barycentricPoint p := by
  unfold moment barycentricPoint ambientSimplex
  rw [StdSimplex.weights_map, Finsupp.sum_mapDomain_index_inj Subtype.val_injective]

private theorem moment_map_val_eq_affineMapMk [ConvexSpace ℝ E]
    [IsModuleConvexSpace ℝ E] (S : Set E) (q : StdSimplex ℝ S) :
    moment (q.map (Subtype.val : S → E)) =
      StdSimplex.affineMapMk (R := ℝ) (Subtype.val : S → E) q := by
  unfold moment
  rw [StdSimplex.weights_map, Finsupp.sum_mapDomain_index_inj Subtype.val_injective,
    StdSimplex.affineMapMk_apply, Convexity.iConvexComb_eq_sum]

private theorem mem_convexHull_iff (S : Set E) (x : E) :
    x ∈ convexHull ℝ S ↔
      ∃ a : StdSimplex ℝ E, (a.weights.support : Set E) ⊆ S ∧ moment a = x := by
  classical
  let _ : ConvexSpace ℝ E := Convexity.ConvexSpace.ofModule
  let _ : IsModuleConvexSpace ℝ E := inferInstance
  rw [Set.convexHull_eq_range_iConvexComb (R := ℝ)]
  change (∃ q : StdSimplex ℝ S,
    StdSimplex.affineMapMk (R := ℝ) (Subtype.val : S → E) q = x) ↔ _
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨q.map (Subtype.val : S → E), (mem_range_map_val S _).1 ⟨q, rfl⟩,
      (moment_map_val_eq_affineMapMk S q).trans hq⟩
  · rintro ⟨a, ha, hax⟩
    obtain ⟨q, rfl⟩ := (mem_range_map_val S a).2 ha
    exact ⟨q, (moment_map_val_eq_affineMapMk S q).symm.trans hax⟩

private theorem barycentricPoint_eq_iConvexComb [ConvexSpace ℝ E]
    [IsModuleConvexSpace ℝ E] (p : StdSimplex ℝ (Vertex K)) :
    barycentricPoint p = p.iConvexComb (fun v => v.val) := by
  change p.weights.sum (fun v w => w • v.val) = _
  rw [Convexity.iConvexComb_eq_sum]

private theorem continuous_barycentricPoint [Finite (Vertex K)] :
    Continuous (fun p : GeometricRealization K => barycentricPoint p.val) := by
  classical
  let : Fintype (Vertex K) := Fintype.ofFinite _
  have hsum : Continuous (fun w : Vertex K → ℝ => ∑ v : Vertex K, w v • v.val) := by
    fun_prop
  have hweights : Continuous fun p : GeometricRealization K =>
      (p.val.weights : Vertex K → ℝ) :=
    TDA.Topology.Realization.isEmbedding_weights.continuous
  have hpoint (p : GeometricRealization K) :
      barycentricPoint p.val = ∑ v : Vertex K, p.val.weights v • v.val := by
    unfold barycentricPoint
    rw [Finsupp.sum_fintype _ _ (by simp)]
  convert hsum.comp hweights using 1
  funext p
  exact hpoint p

/-- The barycentric map from the labelled realization to the ambient geometric space. -/
noncomputable def barycentricMap [Finite (Vertex K)] : C(GeometricRealization K, E) := by
  classical
  letI : Fintype (Vertex K) := Fintype.ofFinite _
  exact ⟨fun p => barycentricPoint p.val, continuous_barycentricPoint⟩

private theorem barycentricMap_mem_space [Finite (Vertex K)]
    (p : GeometricRealization K) : barycentricMap p ∈ K.space := by
  classical
  let : Fintype (Vertex K) := Fintype.ofFinite _
  let : ConvexSpace ℝ E := Convexity.ConvexSpace.ofModule
  let : IsModuleConvexSpace ℝ E := inferInstance
  let S : Finset E := p.val.weights.support.image Subtype.val
  have hp := p.property
  have hS : S ∈ K.faces := by
    change p.val.weights.support.Nonempty ∧
      p.val.weights.support.image Subtype.val ∈ K.faces at hp
    exact hp.2
  have hsub : (p.val.map Subtype.val).weights.support ⊆ S := by
    rw [StdSimplex.weights_map]
    exact Finsupp.mapDomain_support
  have hrepr : p.val.map Subtype.val ∈
      Set.range (StdSimplex.map (R := ℝ) (Subtype.val : S → E)) := by
    rw [StdSimplex.mem_range_map_iff]
    intro x hx
    by_contra hne
    have hx' : x ∈ (p.val.map Subtype.val).weights.support :=
      Finsupp.mem_support_iff.mpr hne
    exact hx ⟨⟨x, hsub hx'⟩, rfl⟩
  obtain ⟨q, hq⟩ := Set.mem_range.mp hrepr
  have hpoint : barycentricPoint p.val =
      StdSimplex.affineMapMk (R := ℝ) (Subtype.val : S → E) q := by
    rw [barycentricPoint_eq_iConvexComb]
    calc
      p.val.iConvexComb Subtype.val =
          (p.val.map Subtype.val).iConvexComb id := by
        exact (Convexity.iConvexComb_map p.val Subtype.val id).symm
      _ = (q.map Subtype.val).iConvexComb id := by rw [hq]
      _ = q.iConvexComb Subtype.val := by
        exact Convexity.iConvexComb_map q Subtype.val id
      _ = StdSimplex.affineMapMk (R := ℝ) (Subtype.val : S → E) q := by
        rfl
  change barycentricPoint p.val ∈ K.space
  rw [Geometry.SimplicialComplex.mem_space_iff]
  refine ⟨S, hS, ?_⟩
  rw [Set.convexHull_eq_range_iConvexComb (R := ℝ) (s := (S : Set E))]
  exact ⟨q, hpoint.symm⟩

private theorem ambientSimplex_mem_faces (p : GeometricRealization K) :
    (ambientSimplex p.val).weights.support ∈ K.faces := by
  have hp := p.property
  change p.val.weights.support.Nonempty ∧
    p.val.weights.support.image Subtype.val ∈ K.faces at hp
  rw [ambientSimplex_support]
  exact hp.2

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private theorem sum_weights_eq_one_of_support_subset (s : Finset E)
    (a : StdSimplex ℝ E) (ha : a.weights.support ⊆ s) :
    (∑ y ∈ s, a.weights y) = 1 := by
  calc
    (∑ y ∈ s, a.weights y) = a.weights.sum (fun _ r => r) :=
      (Finsupp.sum_of_support_subset a.weights ha (fun _ r => r) (by simp)).symm
    _ = 1 := a.total

private theorem weighted_sum_eq_moment_of_support_subset (s : Finset E)
    (a : StdSimplex ℝ E) (ha : a.weights.support ⊆ s) :
    (∑ y ∈ s, a.weights y • y) = moment a := by
  exact (Finsupp.sum_of_support_subset a.weights ha (fun y r => r • y) (by simp)).symm

private theorem simplex_eq_of_moment_eq_on_face {s : Finset E} (hs : s ∈ K.faces)
    {a b : StdSimplex ℝ E} (ha : a.weights.support ⊆ s) (hb : b.weights.support ⊆ s)
    (hm : moment a = moment b) : a = b := by
  have hw : (∑ y ∈ s, a.weights y) = ∑ y ∈ s, b.weights y :=
    (sum_weights_eq_one_of_support_subset s a ha).trans
      (sum_weights_eq_one_of_support_subset s b hb).symm
  have hwp : (∑ y ∈ s, a.weights y • y) = ∑ y ∈ s, b.weights y • y :=
    (weighted_sum_eq_moment_of_support_subset s a ha).trans
      (hm.trans (weighted_sum_eq_moment_of_support_subset s b hb).symm)
  have hcoeff := (K.indep hs).eq_of_sum_eq_sum_subtype hw hwp
  have hweights : a.weights = b.weights := by
    ext y
    by_cases hy : y ∈ s
    · exact hcoeff y hy
    · have hya : a.weights y = 0 := by
        by_contra hne
        exact hy (ha (Finsupp.mem_support_iff.mpr hne))
      have hyb : b.weights y = 0 := by
        by_contra hne
        exact hy (hb (Finsupp.mem_support_iff.mpr hne))
      rw [hya, hyb]
  cases a with
  | mk wa hna ta =>
    cases b with
    | mk wb hnb tb =>
      change wa = wb at hweights
      cases hweights
      rfl

private theorem barycentricMap_injective [Finite (Vertex K)] :
    Function.Injective (barycentricMap (K := K)) := by
  classical
  let : Fintype (Vertex K) := Fintype.ofFinite _
  intro p q hpq
  change barycentricPoint p.val = barycentricPoint q.val at hpq
  let a := ambientSimplex p.val
  let b := ambientSimplex q.val
  have hm : moment a = moment b := by
    change moment (ambientSimplex p.val) = moment (ambientSimplex q.val)
    exact (moment_ambientSimplex p.val).trans (hpq.trans (moment_ambientSimplex q.val).symm)
  let s := a.weights.support
  let t := b.weights.support
  have hs : s ∈ K.faces := by
    change (ambientSimplex p.val).weights.support ∈ K.faces
    exact ambientSimplex_mem_faces p
  have ht : t ∈ K.faces := by
    change (ambientSimplex q.val).weights.support ∈ K.faces
    exact ambientSimplex_mem_faces q
  have hxa : moment a ∈ convexHull ℝ (s : Set E) :=
    (mem_convexHull_iff (s : Set E) (moment a)).2 ⟨a, (by intro y hy; exact hy), rfl⟩
  have hxb : moment b ∈ convexHull ℝ (t : Set E) :=
    (mem_convexHull_iff (t : Set E) (moment b)).2 ⟨b, (by intro y hy; exact hy), rfl⟩
  have hxintersection : moment a ∈
      convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) :=
    ⟨hxa, hm.symm ▸ hxb⟩
  have hxint : moment a ∈ convexHull ℝ ((s ∩ t : Finset E) : Set E) := by
    simpa only [Finset.coe_inter] using
      (K.convexHull_inter_convexHull hs ht) ▸ hxintersection
  obtain ⟨c, hc, hcm⟩ :=
    (mem_convexHull_iff ((s ∩ t : Finset E) : Set E) (moment a)).mp hxint
  have hcs : c.weights.support ⊆ s := by
    intro y hy
    have hy' : y ∈ s ∩ t := hc (by simpa using hy)
    exact (Finset.mem_inter.mp hy').1
  have hct : c.weights.support ⊆ t := by
    intro y hy
    have hy' : y ∈ s ∩ t := hc (by simpa using hy)
    exact (Finset.mem_inter.mp hy').2
  have hac : a = c :=
    simplex_eq_of_moment_eq_on_face hs (Finset.Subset.refl _) hcs hcm.symm
  have hbc : b = c :=
    simplex_eq_of_moment_eq_on_face ht (Finset.Subset.refl _) hct (hm.symm.trans hcm.symm)
  have hab : a = b := hac.trans hbc.symm
  have hpw : p.val.weights = q.val.weights := by
    apply Finsupp.mapDomain_injective Subtype.val_injective
    have hweights := congrArg StdSimplex.weights hab
    simpa [a, b, ambientSimplex, StdSimplex.weights_map] using hweights
  apply Subtype.ext
  apply StdSimplex.ext
  exact hpw

private theorem exists_preimage_barycentricMap [Finite (Vertex K)] {x : E}
    (hx : x ∈ K.space) : ∃ p : GeometricRealization K, barycentricMap p = x := by
  classical
  let : Fintype (Vertex K) := Fintype.ofFinite _
  obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
  obtain ⟨a, has, hax⟩ := (mem_convexHull_iff (s : Set E) x).mp hxs
  have ha_vertices : (a.weights.support : Set E) ⊆ K.vertices := by
    intro y hy
    exact (faceLabelEmbedding K s hs ⟨y, has hy⟩).property
  obtain ⟨q, hqa⟩ := (mem_range_map_val K.vertices a).2 ha_vertices
  have hweights := congrArg StdSimplex.weights hqa
  have hsupport : q.weights.support.image Subtype.val = a.weights.support := by
    simpa only [StdSimplex.weights_map,
      Finsupp.mapDomain_support_of_injective Subtype.val_injective] using
      congrArg Finsupp.support hweights
  have hsupport_subset : q.weights.support.image Subtype.val ⊆ s := by
    rw [hsupport]
    exact has
  have himage_nonempty : (q.weights.support.image Subtype.val).Nonempty := by
    rcases q.support_weights_nonempty with ⟨v, hv⟩
    exact ⟨v.val, Finset.mem_image.mpr ⟨v, hv, rfl⟩⟩
  have hqface : q.weights.support ∈ labelComplex K := by
    change q.weights.support.Nonempty ∧ q.weights.support.image Subtype.val ∈ K.faces
    exact ⟨q.support_weights_nonempty, K.down_closed hs hsupport_subset himage_nonempty⟩
  refine ⟨⟨q, hqface⟩, ?_⟩
  change barycentricPoint q = x
  calc
    barycentricPoint q = moment (ambientSimplex q) := (moment_ambientSimplex q).symm
    _ = moment a := by rw [ambientSimplex, hqa]
    _ = x := hax

theorem range_barycentricMap [Finite (Vertex K)] :
    Set.range (barycentricMap (K := K)) = K.space := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact barycentricMap_mem_space p
  · exact exists_preimage_barycentricMap

/-- The labelled barycentric realization is homeomorphic to the geometric realization. -/
noncomputable def barycentricHomeomorph [Finite (Vertex K)] :
    GeometricRealization K ≃ₜ K.space := by
  let : CompactSpace (GeometricRealization K) := compactSpace_realization (labelComplex K)
  exact ((barycentricMap (K := K)).continuous.isClosedEmbedding
    (barycentricMap_injective (K := K))).toIsEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (range_barycentricMap (K := K)))

/-- The barycentric realization of the labelled lower-star subcomplex. -/
noncomputable abbrev LowerStarRealization (u : E) (t : ℝ) :=
  TDA.Topology.Realization (labelSubcomplex K u t)

private theorem labelSubcomplex_le (u : E) (t : ℝ) :
    labelSubcomplex K u t ≤ labelComplex K := by
  intro s hs
  change s ∈ (labelComplex K).faces ∧ _ at hs
  exact hs.1

private noncomputable def lowerStarRealizationInclusion (u : E) (t : ℝ) :
    C(LowerStarRealization (K := K) u t, GeometricRealization K) :=
  TDA.Topology.Realization.incl (labelSubcomplex_le (K := K) u t)

/-- The barycentric map from a lower-star realization to ambient space. -/
noncomputable def lowerStarBarycentricMap (u : E) (t : ℝ) [Finite (Vertex K)] :
    C(LowerStarRealization (K := K) u t, E) :=
  (barycentricMap (K := K)).comp (lowerStarRealizationInclusion (K := K) u t)

/-- The maximum vertex height on each nonempty face of a geometric simplicial complex. -/
noncomputable def heightFilter (K : Geometry.SimplicialComplex ℝ E) (u : E) :
    TDA.Filtration.FilterFunction K.toPreAbstractSimplicialComplex ℝ where
  value s := s.val.sup' (K.nonempty_of_mem_faces s.property) (height u)
  mono := by
    intro τ σ h
    exact Finset.sup'_mono (height u) h (K.nonempty_of_mem_faces τ.property)

/-- The maximum height of a face is at most `t` exactly when all its vertices have height at
most `t`. -/
theorem faceHeight_le_iff (K : Geometry.SimplicialComplex ℝ E) (u : E) (t : ℝ)
    (s : TDA.Simplicial.TotalFace K.toPreAbstractSimplicialComplex) :
    (heightFilter K u).value s ≤ t ↔ ∀ v ∈ s.val, height u v ≤ t := by
  simp only [heightFilter]
  rw [Finset.sup'_le_iff]

/-- The geometric lower-star subcomplex at threshold `t`. -/
noncomputable def complex (K : Geometry.SimplicialComplex ℝ E) (u : E) (t : ℝ) :
    Geometry.SimplicialComplex ℝ E where
  faces := ((heightFilter K u).sublevel t).faces
  indep hs := K.indep ((heightFilter K u).sublevel_le t hs)
  isRelLowerSet_faces := (heightFilter K u).sublevel t |>.isRelLowerSet_faces
  inter_subset_convexHull hs ht :=
    K.inter_subset_convexHull ((heightFilter K u).sublevel_le t hs)
      ((heightFilter K u).sublevel_le t ht)

/-- A face belongs to the lower-star subcomplex precisely when all its vertex heights are at
most `t`; equality is included. -/
theorem mem_complex_iff (K : Geometry.SimplicialComplex ℝ E) (u : E) (t : ℝ)
    (s : Finset E) :
    s ∈ (complex K u t).faces ↔
      s ∈ K.faces ∧ ∀ v ∈ s, height u v ≤ t := by
  change s ∈ (heightFilter K u).sublevel t ↔ _
  rw [TDA.Filtration.FilterFunction.mem_sublevel_iff]
  constructor
  · rintro ⟨hs, hst⟩
    exact ⟨hs, (faceHeight_le_iff K u t ⟨s, hs⟩).mp hst⟩
  · rintro ⟨hs, hvertices⟩
    exact ⟨hs, (faceHeight_le_iff K u t ⟨s, hs⟩).mpr hvertices⟩

/-- The geometric height sublevel inside the realization of `K`. -/
abbrev GeometricSublevel (u : E) (t : ℝ) :=
  {x : E // x ∈ K.space ∧ height u x ≤ t}

private theorem complex_space_subset (u : E) (t : ℝ) :
    (complex K u t).space ⊆ K.space := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
  exact K.convexHull_subset_space ((mem_complex_iff K u t s).mp hs).1 hxs

private theorem complex_space_height_le (u : E) (t : ℝ) {x : E}
    (hx : x ∈ (complex K u t).space) : height u x ≤ t := by
  obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
  obtain ⟨_, hvertices⟩ := (mem_complex_iff K u t s).mp hs
  obtain ⟨a, ha, hax⟩ := (mem_convexHull_iff (s : Set E) x).mp hxs
  have hsupport : ∀ y ∈ a.weights.support, height u y ≤ t := fun y hy => hvertices y (ha hy)
  calc
    height u x = height u (moment a) := by rw [hax]
    _ ≤ t := height_moment_le u t a hsupport

private theorem lowerStarBarycentricMap_mem_space [Finite (Vertex K)]
    (u : E) (t : ℝ) (p : LowerStarRealization (K := K) u t) :
    lowerStarBarycentricMap (K := K) u t p ∈ (complex K u t).space := by
  classical
  let : Fintype (Vertex K) := Fintype.ofFinite _
  have hp := p.property
  change p.val.weights.support ∈ (labelComplex K).faces ∧
    (∀ v ∈ p.val.weights.support, height u v.val ≤ t) at hp
  let a := ambientSimplex p.val
  let s := a.weights.support
  have hs : s ∈ K.faces := by
    change (ambientSimplex p.val).weights.support ∈ K.faces
    have hlabel := hp.1
    change p.val.weights.support.Nonempty ∧
      p.val.weights.support.image Subtype.val ∈ K.faces at hlabel
    rw [ambientSimplex_support]
    exact hlabel.2
  have hvertices : ∀ y ∈ s, height u y ≤ t := by
    intro y hy
    change y ∈ (ambientSimplex p.val).weights.support at hy
    rw [ambientSimplex_support] at hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    exact hp.2 v hv
  have hpoint : barycentricPoint p.val = moment a := (moment_ambientSimplex p.val).symm
  change barycentricPoint p.val ∈ (complex K u t).space
  rw [Geometry.SimplicialComplex.mem_space_iff]
  refine ⟨s, (mem_complex_iff K u t s).2 ⟨hs, hvertices⟩, ?_⟩
  exact hpoint.symm ▸
    (mem_convexHull_iff (s : Set E) (moment a)).2 ⟨a, (by intro y hy; exact hy), rfl⟩

private theorem lowerStarBarycentricMap_height_le [Finite (Vertex K)]
    (u : E) (t : ℝ) (p : LowerStarRealization (K := K) u t) :
    height u (lowerStarBarycentricMap (K := K) u t p) ≤ t := by
  classical
  let : Fintype (Vertex K) := Fintype.ofFinite _
  have hp := p.property
  change p.val.weights.support ∈ (labelComplex K).faces ∧
    (∀ v ∈ p.val.weights.support, height u v.val ≤ t) at hp
  let a := ambientSimplex p.val
  have hvertices : ∀ y ∈ a.weights.support, height u y ≤ t := by
    intro y hy
    change y ∈ (ambientSimplex p.val).weights.support at hy
    rw [ambientSimplex_support] at hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    exact hp.2 v hv
  have hpoint : barycentricPoint p.val = moment a := (moment_ambientSimplex p.val).symm
  calc
    height u (lowerStarBarycentricMap (K := K) u t p) = height u (barycentricPoint p.val) := rfl
    _ = height u (moment a) := congrArg (height u) hpoint
    _ ≤ t := height_moment_le u t a hvertices

private def lowVertices (u : E) (t : ℝ) : Set (Vertex K) :=
  {v | height u v.val ≤ t}

private theorem exists_low_weight [Finite (Vertex K)] (u : E) (t : ℝ)
    (p : GeometricRealization K) (hp : height u (barycentricMap p) ≤ t) :
    ∃ v, height u v.val ≤ t ∧ p.val.weights v ≠ 0 := by
  classical
  by_contra hnone
  let a := ambientSimplex p.val
  have hstrict : ∀ y ∈ a.weights.support, t < height u y := by
    intro y hy
    change y ∈ (ambientSimplex p.val).weights.support at hy
    rw [ambientSimplex_support] at hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    by_contra hnot
    exact hnone ⟨v, le_of_not_gt hnot, Finsupp.mem_support_iff.mp hv⟩
  have hheight : height u (moment a) ≤ t := by
    change height u (barycentricPoint p.val) ≤ t at hp
    rw [← moment_ambientSimplex p.val] at hp
    exact hp
  exact not_lt_of_ge hheight (height_moment_gt u t a hstrict)

private noncomputable def sublevelRealization [Finite (Vertex K)] (u : E) (t : ℝ) :
    C(GeometricSublevel (K := K) u t, GeometricRealization K) := by
  let e := barycentricHomeomorph (K := K)
  refine ⟨fun x => e.symm ⟨x.val, x.property.1⟩, ?_⟩
  exact e.symm.continuous.comp (continuous_subtype_val.subtype_mk _)

private theorem barycentricMap_sublevelRealization [Finite (Vertex K)]
    (u : E) (t : ℝ) (x : GeometricSublevel (K := K) u t) :
    barycentricMap (sublevelRealization (K := K) u t x) = x.val := by
  have h := (barycentricHomeomorph (K := K)).apply_symm_apply
    (⟨x.val, x.property.1⟩ : K.space)
  change barycentricMap (sublevelRealization (K := K) u t x) = x.val
  exact congrArg Subtype.val h

private noncomputable def sublevelSimplex [Finite (Vertex K)] (u : E) (t : ℝ) :
    C(GeometricSublevel (K := K) u t, StdSimplex ℝ (Vertex K)) := by
  let p := sublevelRealization (K := K) u t
  exact ⟨fun x => (p x).val, continuous_subtype_val.comp p.continuous⟩

private noncomputable def restrictedSimplex [Finite (Vertex K)] (u : E) (t : ℝ)
    (x : GeometricSublevel (K := K) u t) : StdSimplex ℝ (Vertex K) := by
  classical
  let p := sublevelRealization (K := K) u t x
  have hheight : height u (barycentricMap p) ≤ t := by
    rw [barycentricMap_sublevelRealization (K := K) u t x]
    exact x.property.2
  have hpos : ∃ v, v ∈ lowVertices (K := K) u t ∧ p.val.weights v ≠ 0 := by
    simpa [lowVertices] using exists_low_weight (K := K) u t p hheight
  exact p.val.restrict (lowVertices (K := K) u t) hpos

private theorem restrictedSimplex_support_subset [Finite (Vertex K)] (u : E) (t : ℝ)
    (x : GeometricSublevel (K := K) u t) :
    (restrictedSimplex (K := K) u t x).weights.support ⊆
      (sublevelSimplex (K := K) u t x).weights.support := by
  rw [show (restrictedSimplex (K := K) u t x).weights.support =
      (sublevelSimplex (K := K) u t x).weights.support.filter
        (· ∈ lowVertices (K := K) u t) by
      simp [restrictedSimplex, sublevelSimplex, StdSimplex.support_weights_restrict]]
  exact Finset.filter_subset _ _

private noncomputable def retainedWeight (u : E) (t : ℝ) (p : StdSimplex ℝ (Vertex K)) : ℝ :=
  (p.weights.filter (· ∈ lowVertices (K := K) u t)).sum fun _ w => w

private theorem retainedWeight_eq_sum [Fintype (Vertex K)] (u : E) (t : ℝ)
    (p : StdSimplex ℝ (Vertex K)) :
    retainedWeight (K := K) u t p =
      ∑ v ∈ Finset.univ.filter (fun v : Vertex K => v ∈ lowVertices (K := K) u t),
        p.weights v := by
  classical
  unfold retainedWeight
  rw [Finsupp.sum_fintype _ _ (by simp)]
  change (∑ v ∈ (Finset.univ : Finset (Vertex K)),
    if v ∈ lowVertices (K := K) u t then p.weights v else 0) = _
  rw [← Finset.sum_filter]

private theorem retainedWeight_pos [Finite (Vertex K)] (u : E) (t : ℝ)
    (x : GeometricSublevel (K := K) u t) :
    0 < retainedWeight (K := K) u t (sublevelSimplex (K := K) u t x) := by
  classical
  let : Fintype (Vertex K) := Fintype.ofFinite _
  rw [retainedWeight_eq_sum]
  let p := sublevelRealization (K := K) u t x
  have hheight : height u (barycentricMap p) ≤ t := by
    rw [barycentricMap_sublevelRealization (K := K) u t x]
    exact x.property.2
  obtain ⟨v, hv, hw⟩ := exists_low_weight (K := K) u t p hheight
  have hwpos : 0 < p.val.weights v :=
    lt_of_le_of_ne (p.val.weights_nonneg v) (Ne.symm hw)
  apply Finset.sum_pos'
  · intro w hw'
    exact p.val.weights_nonneg w
  · exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩, hwpos⟩

private theorem restrictedSimplex_weight [Finite (Vertex K)] (u : E) (t : ℝ)
    (x : GeometricSublevel (K := K) u t) (v : Vertex K) :
    (restrictedSimplex (K := K) u t x).weights v =
      if v ∈ lowVertices (K := K) u t then
        (retainedWeight (K := K) u t (sublevelSimplex (K := K) u t x))⁻¹ *
          (sublevelSimplex (K := K) u t x).weights v
      else 0 := by
  classical
  unfold restrictedSimplex
  rw [StdSimplex.weights_restrict]
  simp [sublevelSimplex, retainedWeight, Finsupp.filter_apply, smul_eq_mul]

private theorem continuous_restrictedSimplex_weights [Finite (Vertex K)] (u : E) (t : ℝ) :
    Continuous (fun x : GeometricSublevel (K := K) u t =>
      ((restrictedSimplex (K := K) u t x).weights : Vertex K → ℝ)) := by
  classical
  let : Fintype (Vertex K) := Fintype.ofFinite _
  have hmass : Continuous (fun x : GeometricSublevel (K := K) u t =>
      retainedWeight (K := K) u t (sublevelSimplex (K := K) u t x)) := by
    simp_rw [retainedWeight_eq_sum]
    fun_prop
  have hmass_inv : Continuous (fun x : GeometricSublevel (K := K) u t =>
      (retainedWeight (K := K) u t (sublevelSimplex (K := K) u t x))⁻¹) :=
    hmass.inv₀ fun x => (retainedWeight_pos (K := K) u t x).ne'
  apply continuous_pi
  intro v
  have hformula : (fun x : GeometricSublevel (K := K) u t =>
      (restrictedSimplex (K := K) u t x).weights v) =
      fun x => if v ∈ lowVertices (K := K) u t then
        (retainedWeight (K := K) u t (sublevelSimplex (K := K) u t x))⁻¹ *
          (sublevelSimplex (K := K) u t x).weights v
      else 0 := by
    funext x
    exact restrictedSimplex_weight (K := K) u t x v
  rw [hformula]
  have hweight : Continuous (fun x : GeometricSublevel (K := K) u t =>
      (sublevelSimplex (K := K) u t x).weights v) :=
    (StdSimplex.continuous_weights_apply ℝ v).comp
      (sublevelSimplex (K := K) u t).continuous
  by_cases hv : v ∈ lowVertices (K := K) u t
  · refine (hmass_inv.mul hweight).congr ?_
    intro x
    simp [hv, Pi.mul_apply]
  · simpa [hv] using (continuous_const :
      Continuous fun _ : GeometricSublevel (K := K) u t => (0 : ℝ))

private theorem restrictedSimplex_mem_labelSubcomplex [Finite (Vertex K)] (u : E) (t : ℝ)
    (x : GeometricSublevel (K := K) u t) :
    (restrictedSimplex (K := K) u t x).weights.support ∈ labelSubcomplex K u t := by
  classical
  let : Fintype (Vertex K) := Fintype.ofFinite _
  let p := sublevelRealization (K := K) u t x
  let q := restrictedSimplex (K := K) u t x
  have hp := p.property
  change p.val.weights.support.Nonempty ∧
    p.val.weights.support.image Subtype.val ∈ K.faces at hp
  have hqsupport : q.weights.support =
      p.val.weights.support.filter (· ∈ lowVertices (K := K) u t) := by
    simp [p, q, restrictedSimplex, StdSimplex.support_weights_restrict]
  have hqimage_subset : q.weights.support.image Subtype.val ⊆
      p.val.weights.support.image Subtype.val := by
    rw [hqsupport]
    exact Finset.image_mono Subtype.val (Finset.filter_subset _ _)
  have hqimage_nonempty : (q.weights.support.image Subtype.val).Nonempty := by
    rcases q.support_weights_nonempty with ⟨v, hv⟩
    exact ⟨v.val, Finset.mem_image.mpr ⟨v, hv, rfl⟩⟩
  have hqcomplex : q.weights.support ∈ labelComplex K := by
    change q.weights.support.Nonempty ∧ q.weights.support.image Subtype.val ∈ K.faces
    exact ⟨q.support_weights_nonempty,
      K.down_closed hp.2 hqimage_subset hqimage_nonempty⟩
  have hqheight : ∀ v ∈ q.weights.support, height u v.val ≤ t := by
    intro v hv
    rw [hqsupport] at hv
    exact (Finset.mem_filter.mp hv).2
  change q.weights.support ∈ (labelComplex K).faces ∧ _
  exact ⟨hqcomplex, hqheight⟩

private noncomputable def restrictedRealization [Finite (Vertex K)] (u : E) (t : ℝ) :
    GeometricSublevel (K := K) u t → LowerStarRealization (K := K) u t :=
  fun x => ⟨restrictedSimplex (K := K) u t x,
    restrictedSimplex_mem_labelSubcomplex (K := K) u t x⟩

private noncomputable def lowerStarProjection [Finite (Vertex K)] (u : E) (t : ℝ) :
    C(GeometricSublevel (K := K) u t, LowerStarRealization (K := K) u t) := by
  refine ⟨restrictedRealization (K := K) u t, ?_⟩
  apply (TDA.Topology.Realization.isEmbedding_weights
    (K := labelSubcomplex K u t)).continuous_iff.mpr
  exact continuous_restrictedSimplex_weights (K := K) u t

private theorem stdSimplex_restrict_eq_self {V : Type*} (w : StdSimplex ℝ V)
    (S : Set V) (hsub : (w.weights.support : Set V) ⊆ S) :
    w.restrict S (by
      rcases w.support_weights_nonempty with ⟨v, hv⟩
      exact ⟨v, hsub hv, Finsupp.mem_support_iff.mp hv⟩) = w := by
  classical
  have hpos : ∃ v ∈ S, w.weights v ≠ 0 := by
    rcases w.support_weights_nonempty with ⟨v, hv⟩
    exact ⟨v, hsub hv, Finsupp.mem_support_iff.mp hv⟩
  have hfilter : w.weights.filter (· ∈ S) = w.weights :=
    (Finsupp.filter_eq_self_iff _ _).2 fun v hv => hsub (Finsupp.mem_support_iff.mpr hv)
  have htotal : (w.weights.filter (· ∈ S)).sum (fun _ r => r) = 1 := by
    rw [hfilter]
    exact w.total
  apply StdSimplex.ext
  rw [StdSimplex.weights_restrict, htotal, hfilter]
  simp

private noncomputable def lowerStarIntoSublevel [Finite (Vertex K)] (u : E) (t : ℝ) :
    C(LowerStarRealization (K := K) u t, GeometricSublevel (K := K) u t) :=
  ⟨fun p => ⟨lowerStarBarycentricMap (K := K) u t p,
      complex_space_subset (K := K) u t (lowerStarBarycentricMap_mem_space (K := K) u t p),
      lowerStarBarycentricMap_height_le (K := K) u t p⟩,
    (lowerStarBarycentricMap (K := K) u t).continuous.subtype_mk _⟩

private theorem sublevelRealization_lowerStarIntoSublevel [Finite (Vertex K)]
    (u : E) (t : ℝ) (p : LowerStarRealization (K := K) u t) :
    sublevelRealization (K := K) u t (lowerStarIntoSublevel (K := K) u t p) =
      lowerStarRealizationInclusion (K := K) u t p := by
  apply barycentricMap_injective (K := K)
  rw [barycentricMap_sublevelRealization (K := K) u t
    (lowerStarIntoSublevel (K := K) u t p)]
  rfl

private theorem lowerStarProjection_left_inv [Finite (Vertex K)] (u : E) (t : ℝ)
    (p : LowerStarRealization (K := K) u t) :
    lowerStarProjection (K := K) u t (lowerStarIntoSublevel (K := K) u t p) = p := by
  apply Subtype.ext
  have hlow : (p.val.weights.support : Set (Vertex K)) ⊆ lowVertices (K := K) u t := by
    have hp := p.property
    change p.val.weights.support ∈ (labelComplex K).faces ∧
      (∀ v ∈ p.val.weights.support, height u v.val ≤ t) at hp
    intro v hv
    exact hp.2 v hv
  have hsimplex : restrictedSimplex (K := K) u t
      (lowerStarIntoSublevel (K := K) u t p) = p.val := by
    unfold restrictedSimplex
    simp only [sublevelRealization_lowerStarIntoSublevel]
    exact stdSimplex_restrict_eq_self p.val (lowVertices (K := K) u t) hlow
  exact hsimplex

private theorem barycentricMap_mem_convexHull_support [Finite (Vertex K)]
    (p : GeometricRealization K) :
    barycentricMap (K := K) p ∈
      convexHull ℝ ((ambientSimplex p.val).weights.support : Set E) := by
  apply (mem_convexHull_iff _ _).2
  exact ⟨ambientSimplex p.val, Set.Subset.rfl, moment_ambientSimplex p.val⟩

noncomputable def lowerStarRealizationHomotopyEquiv [Finite (Vertex K)] (u : E) (t : ℝ) :
    ContinuousMap.HomotopyEquiv (LowerStarRealization (K := K) u t)
      (GeometricSublevel (K := K) u t) where
  toFun := lowerStarIntoSublevel (K := K) u t
  invFun := lowerStarProjection (K := K) u t
  left_inv := by
    have hcomp :
        (lowerStarProjection (K := K) u t).comp
            (lowerStarIntoSublevel (K := K) u t) = ContinuousMap.id _ := by
      apply ContinuousMap.ext
      intro p
      exact lowerStarProjection_left_inv (K := K) u t p
    rw [hcomp]
  right_inv := by
    let ambient : C(GeometricSublevel (K := K) u t, E) :=
      ⟨Subtype.val, continuous_subtype_val⟩
    let f : C(GeometricSublevel (K := K) u t, E) :=
      ambient.comp ((lowerStarIntoSublevel (K := K) u t).comp
        (lowerStarProjection (K := K) u t))
    let g : C(GeometricSublevel (K := K) u t, E) := ambient
    let H := ContinuousMap.Homotopy.affine f g
    have hpath (z : (Set.Icc (0 : ℝ) 1) × GeometricSublevel (K := K) u t) :
        H z ∈ K.space ∧
        height u (H z) ≤ t := by
      let p := sublevelRealization (K := K) u t z.2
      let s := (ambientSimplex p.val).weights.support
      have hs : s ∈ K.faces := ambientSimplex_mem_faces p
      have hstart : f z.2 ∈ convexHull ℝ (s : Set E) := by
        let q := lowerStarRealizationInclusion (K := K) u t
          (lowerStarProjection (K := K) u t z.2)
        have hsupport : (ambientSimplex q.val).weights.support ⊆ s := by
          change (ambientSimplex q.val).weights.support ⊆
            (ambientSimplex p.val).weights.support
          rw [ambientSimplex_support, ambientSimplex_support]
          change ((lowerStarProjection (K := K) u t z.2).val.weights.support.image
              Subtype.val) ⊆ p.val.weights.support.image Subtype.val
          exact Finset.image_mono Subtype.val
            (restrictedSimplex_support_subset (K := K) u t z.2)
        have hq := barycentricMap_mem_convexHull_support (K := K) q
        change barycentricMap (K := K) q ∈ convexHull ℝ (s : Set E)
        exact (convexHull_mono hsupport) hq
      have hend : g z.2 ∈ convexHull ℝ (s : Set E) := by
        change z.2.val ∈ convexHull ℝ (s : Set E)
        rw [← barycentricMap_sublevelRealization (K := K) u t z.2]
        exact barycentricMap_mem_convexHull_support (K := K) p
      have hsegment : AffineMap.lineMap (f z.2) (g z.2) (z.1 : ℝ) ∈
          convexHull ℝ (s : Set E) :=
        (convex_convexHull ℝ (s : Set E)).lineMap_mem hstart hend
          (t := (z.1 : ℝ)) (by simp)
      have hheight : height u (AffineMap.lineMap (f z.2) (g z.2) (z.1 : ℝ)) ≤ t := by
        apply (convex_halfSpace_le (innerₛₗ ℝ u).isLinear t).lineMap_mem
        · change height u (lowerStarBarycentricMap (K := K) u t
            (lowerStarProjection (K := K) u t z.2)) ≤ t
          exact lowerStarBarycentricMap_height_le (K := K) u t _
        · exact z.2.property.2
        · exact (by simp)
      change AffineMap.lineMap (f z.2) (g z.2) (z.1 : ℝ) ∈ K.space ∧ _
      exact ⟨K.convexHull_subset_space hs hsegment, hheight⟩
    refine ⟨{
      toFun := fun z => ⟨H z, hpath z⟩
      continuous_toFun := H.continuous.subtype_mk _
      map_zero_left := ?_
      map_one_left := ?_ }⟩
    · intro x
      apply Subtype.ext
      exact H.map_zero_left x
    · intro x
      apply Subtype.ext
      exact H.map_one_left x

private theorem labelSubcomplex_mono [Finite (Vertex K)] (u : E) {s t : ℝ}
    (hst : s ≤ t) : labelSubcomplex K u s ≤ labelSubcomplex K u t := by
  intro a ha
  change a ∈ (labelComplex K).faces ∧
    (∀ v ∈ a, height u v.val ≤ s) at ha
  change a ∈ (labelComplex K).faces ∧
    (∀ v ∈ a, height u v.val ≤ t)
  exact ⟨ha.1, fun v hv => (ha.2 v hv).trans hst⟩

private noncomputable def geometricSublevelInclusion (u : E) {s t : ℝ} (hst : s ≤ t) :
    C(GeometricSublevel (K := K) u s, GeometricSublevel (K := K) u t) :=
  ⟨fun x => ⟨x.val, x.property.1, x.property.2.trans hst⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- The closed lower-star realizations and their inclusion maps over the real threshold order. -/
noncomputable def lowerStarRealizationFiltration [Finite (Vertex K)] (u : E) :
    ℝ ⥤ TopCat.{u} where
  obj t := TopCat.of (LowerStarRealization (K := K) u t)
  map f := TopCat.ofHom
    (TDA.Topology.Realization.incl
      (labelSubcomplex_mono (K := K) u (leOfHom f)))
  map_id := by
    intro t
    simp
  map_comp := by
    intro a b c f g
    ext p v
    rfl

/-- The ambient geometric height sublevels and their inclusion maps. -/
noncomputable def geometricSublevelFiltration (u : E) : ℝ ⥤ TopCat.{u} where
  obj t := TopCat.of (GeometricSublevel (K := K) u t)
  map f := TopCat.ofHom (geometricSublevelInclusion (K := K) u (leOfHom f))
  map_id := by
    intro t
    ext x
    rfl
  map_comp := by
    intro a b c f g
    ext x
    rfl

/-- The natural inclusion from each lower-star realization into its geometric height sublevel. -/
noncomputable def lowerStarRealizationInclusionNatTrans [Finite (Vertex K)] (u : E) :
    lowerStarRealizationFiltration (K := K) u ⟶
      geometricSublevelFiltration (K := K) u where
  app t := TopCat.ofHom (lowerStarIntoSublevel (K := K) u t)
  naturality := by
    intro s t f
    ext p
    apply Subtype.ext
    rfl

private theorem singularHomologyMap_isIso_of_homotopyEquiv
    (k : Type u) [Field k] (n : ℕ) {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) :
    IsIso (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) n).obj
      (ModuleCat.of k k)).map (TopCat.ofHom e.toFun)) := by
  let H := ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) n).obj
    (ModuleCat.of k k))
  let i : TopCat.of.{u} X ⟶ TopCat.of.{u} Y := TopCat.ofHom e.toFun
  let r : TopCat.of.{u} Y ⟶ TopCat.of.{u} X := TopCat.ofHom e.invFun
  have hleft : H.map (i ≫ r) = H.map (𝟙 _) := by
    obtain ⟨h⟩ := e.left_inv
    exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      h (ModuleCat.of k k) n
  have hright : H.map (r ≫ i) = H.map (𝟙 _) := by
    obtain ⟨h⟩ := e.right_inv
    exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      h (ModuleCat.of k k) n
  refine ⟨⟨H.map r, ?_, ?_⟩⟩
  · calc
      H.map i ≫ H.map r = H.map (i ≫ r) := (H.map_comp i r).symm
      _ = H.map (𝟙 _) := hleft
      _ = 𝟙 _ := H.map_id _
  · calc
      H.map r ≫ H.map i = H.map (r ≫ i) := (H.map_comp r i).symm
      _ = H.map (𝟙 _) := hright
      _ = 𝟙 _ := H.map_id _

/-- The inclusion induces a natural isomorphism on singular homology in every degree. -/
noncomputable def lowerStarHomologyComparison [Finite (Vertex K)] (u : E) (k : Type u)
    [Field k] (n : ℕ) :
    (lowerStarRealizationFiltration (K := K) u ⋙
      (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) n).obj
        (ModuleCat.of k k)) ≅
      (geometricSublevelFiltration (K := K) u ⋙
        (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) n).obj
          (ModuleCat.of k k)) := by
  let H := ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) n).obj
    (ModuleCat.of k k))
  let α := Functor.whiskerRight
    (lowerStarRealizationInclusionNatTrans (K := K) u) H
  have hα (t : ℝ) : IsIso (α.app t) := by
    dsimp [α]
    exact singularHomologyMap_isIso_of_homotopyEquiv k n
      (lowerStarRealizationHomotopyEquiv (K := K) u t)
  letI : ∀ t, IsIso (α.app t) := hα
  letI := NatIso.isIso_of_isIso_app α
  exact asIso α

/-- The homology isomorphism is induced by the natural inclusion of realizations. -/
@[simp]
theorem lowerStarHomologyComparison_hom [Finite (Vertex K)] (u : E) (k : Type u)
    [Field k] (n : ℕ) :
    (lowerStarHomologyComparison (K := K) u k n).hom =
      Functor.whiskerRight (lowerStarRealizationInclusionNatTrans (K := K) u)
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) n).obj
          (ModuleCat.of k k)) := rfl


private theorem exists_preimage_lowerStarBarycentricMap [Finite (Vertex K)]
    (u : E) (t : ℝ) {x : E} (hx : x ∈ (complex K u t).space) :
    ∃ p : LowerStarRealization (K := K) u t, lowerStarBarycentricMap u t p = x := by
  classical
  let : Fintype (Vertex K) := Fintype.ofFinite _
  obtain ⟨s, hsComplex, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
  obtain ⟨hs, hvertices⟩ := (mem_complex_iff K u t s).mp hsComplex
  obtain ⟨a, has, hax⟩ := (mem_convexHull_iff (s : Set E) x).mp hxs
  have ha_vertices : (a.weights.support : Set E) ⊆ K.vertices := by
    intro y hy
    exact (faceLabelEmbedding K s hs ⟨y, has hy⟩).property
  obtain ⟨q, hqa⟩ := (mem_range_map_val K.vertices a).2 ha_vertices
  have hweights := congrArg StdSimplex.weights hqa
  have hsupport : q.weights.support.image Subtype.val = a.weights.support := by
    simpa only [StdSimplex.weights_map,
      Finsupp.mapDomain_support_of_injective Subtype.val_injective] using
      congrArg Finsupp.support hweights
  have hsupport_subset : q.weights.support.image Subtype.val ⊆ s := by
    rw [hsupport]
    exact has
  have himage_nonempty : (q.weights.support.image Subtype.val).Nonempty := by
    rcases q.support_weights_nonempty with ⟨v, hv⟩
    exact ⟨v.val, Finset.mem_image.mpr ⟨v, hv, rfl⟩⟩
  have hqcomplex : q.weights.support ∈ labelComplex K := by
    change q.weights.support.Nonempty ∧ q.weights.support.image Subtype.val ∈ K.faces
    exact ⟨q.support_weights_nonempty, K.down_closed hs hsupport_subset himage_nonempty⟩
  have hqheight : ∀ v ∈ q.weights.support, height u v.val ≤ t := by
    intro v hv
    exact hvertices v.val (hsupport_subset (Finset.mem_image.mpr ⟨v, hv, rfl⟩))
  have hqface : q.weights.support ∈ labelSubcomplex K u t := by
    change q.weights.support ∈ (labelComplex K).faces ∧ _
    exact ⟨hqcomplex, hqheight⟩
  refine ⟨⟨q, hqface⟩, ?_⟩
  change barycentricPoint q = x
  calc
    barycentricPoint q = moment (ambientSimplex q) := (moment_ambientSimplex q).symm
    _ = moment a := by rw [ambientSimplex, hqa]
    _ = x := hax

private theorem range_lowerStarBarycentricMap [Finite (Vertex K)] (u : E) (t : ℝ) :
    Set.range (lowerStarBarycentricMap (K := K) u t) = (complex K u t).space := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact lowerStarBarycentricMap_mem_space u t p
  · exact exists_preimage_lowerStarBarycentricMap u t

private theorem lowerStarBarycentricMap_injective [Finite (Vertex K)] (u : E) (t : ℝ) :
    Function.Injective (lowerStarBarycentricMap (K := K) u t) := by
  intro p q hpq
  have hglobal : lowerStarRealizationInclusion (K := K) u t p =
      lowerStarRealizationInclusion (K := K) u t q :=
    (barycentricMap_injective (K := K)) hpq
  apply Subtype.ext
  exact congrArg (fun z : GeometricRealization K => z.val) hglobal

/-- The lower-star realization is homeomorphic to the corresponding geometric subcomplex. -/
noncomputable def lowerStarBarycentricHomeomorph [Finite (Vertex K)] (u : E) (t : ℝ) :
    LowerStarRealization (K := K) u t ≃ₜ (complex K u t).space := by
  let : CompactSpace (LowerStarRealization (K := K) u t) :=
    compactSpace_realization (labelSubcomplex K u t)
  exact ((lowerStarBarycentricMap (K := K) u t).continuous.isClosedEmbedding
    (lowerStarBarycentricMap_injective (K := K) u t)).toIsEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (range_lowerStarBarycentricMap (K := K) u t))

end TDA.Topology.DirectionalLowerStar
