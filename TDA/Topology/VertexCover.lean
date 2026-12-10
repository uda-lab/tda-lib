import TDA.Topology.Realization
import TDA.Simplicial.Link

/-!
# The open cover of a realization attached to a vertex

For a labelled complex `K` and a label `v`, the realization `Realization K` is the union of
two open sets: `vertexComplement K v`, the points whose weight at `v` is less than one, and
the coordinate star `coordinateStar K v`, the points whose weight at `v` is positive
(`vertexComplement_union_coordinateStar`). For a finite label type,

* `vertexComplement K v` is homotopy equivalent to the realization of the deletion
  `deletion K {v}` (`deletionHomotopyEquiv`): the forward map drops the weight of `v` and
  rescales the other weights to total one, and the inverse is the inclusion;
* the intersection of the two sets is homotopy equivalent to the realization of the link
  `link K v` (`linkHomotopyEquiv`): the forward map drops the weight of `v` and rescales, and
  the inverse sends a point `q` to the midpoint of `q` and the vertex point of `v`;
* when `{v} ∈ K`, the coordinate star is contractible (`contractibleSpace_coordinateStar`).

No hypothesis excludes degenerate cases: when every face of `K` contains `v`, the first set and
the realization of the deletion are empty, and when no face of `K` contains `v` together with
another label, the intersection and the realization of the link are empty.
-/

namespace TDA.Topology

open Convexity TDA.Simplicial

noncomputable section

variable {V : Type*}

namespace Realization

variable {K : PreAbstractSimplicialComplex V}

/-- The points of the realization whose weight at `v` is less than one: all points other than
the vertex point of `v`. -/
def vertexComplement (K : PreAbstractSimplicialComplex V) (v : V) : Set (Realization K) :=
  {p | p.val.weights v < 1}

theorem mem_vertexComplement_iff (x : Realization K) (v : V) :
    x ∈ vertexComplement K v ↔ x.val.weights v < 1 :=
  Iff.rfl

theorem isOpen_vertexComplement (v : V) : IsOpen (vertexComplement K v) :=
  isOpen_lt ((StdSimplex.continuous_weights_apply ℝ v).comp continuous_subtype_val)
    continuous_const

/-- The complement of the vertex point and the open star of `v` cover the realization. -/
theorem vertexComplement_union_coordinateStar (v : V) :
    vertexComplement K v ∪ coordinateStar K v = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  rcases lt_or_ge (x.val.weights v) 1 with h | h
  · exact Or.inl h
  · exact Or.inr (lt_of_lt_of_le one_pos h)

/-- The cover by the complement of the vertex point and the open star of `v`, in the form of
a cover by interiors. -/
theorem interior_vertexComplement_union_interior_coordinateStar
    (v : V) :
    interior (vertexComplement K v) ∪ interior (coordinateStar K v) = Set.univ := by
  rw [(isOpen_vertexComplement v).interior_eq, (isOpen_coordinateStar v).interior_eq,
    vertexComplement_union_coordinateStar]

/-- For finite labels, the open star of a vertex `v` with `{v} ∈ K` is contractible. -/
theorem contractibleSpace_coordinateStar [Finite V] {v : V} (hv : ({v} : Finset V) ∈ K) :
    ContractibleSpace (coordinateStar K v) := by
  have h := contractibleSpace_starIntersection hv
  change ContractibleSpace ↥(interMember (coordinateStar K) {v}) at h
  rwa [interMember_singleton] at h

/-! ### Dropping the weight of a label -/

private theorem exists_weight_ne_zero_of_lt_one {p : StdSimplex ℝ V} {v : V}
    (h : p.weights v < 1) : ∃ u ∈ ({v}ᶜ : Set V), p.weights u ≠ 0 := by
  by_contra hne
  push Not at hne
  have hsum : p.weights.sum (fun _ r => r) = p.weights v := by
    rw [Finsupp.sum, Finset.sum_eq_single v]
    · exact fun b _ hb => hne b (Set.mem_compl_singleton_iff.mpr hb)
    · exact fun hv => Finsupp.notMem_support_iff.mp hv
  rw [p.total] at hsum
  exact absurd hsum.symm h.ne

/-- Drop the weight of `v` and rescale the others to total one. -/
private def dropVertex (v : V) (p : StdSimplex ℝ V) (h : p.weights v < 1) : StdSimplex ℝ V :=
  p.restrict {v}ᶜ (exists_weight_ne_zero_of_lt_one h)

private theorem sum_filter_ne [Finite V] (v : V) (p : StdSimplex ℝ V)
    [DecidablePred (· ∈ ({v}ᶜ : Set V))] :
    (p.weights.filter (· ∈ ({v}ᶜ : Set V))).sum (fun _ r => r) = 1 - p.weights v := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  have htotal := p.total_of_fintype
  rw [Fintype.sum_eq_add_sum_compl v] at htotal ⊢
  have hrest : ∑ i ∈ ({v}ᶜ : Finset V), (p.weights.filter (· ∈ ({v}ᶜ : Set V))) i =
      ∑ i ∈ ({v}ᶜ : Finset V), p.weights i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finsupp.filter_apply_pos]
    simpa using hi
  rw [hrest, Finsupp.filter_apply_neg _ _ (by simp)]
  linarith

private theorem dropVertex_weights_self [Finite V] (v : V) (p : StdSimplex ℝ V)
    (h : p.weights v < 1) : (dropVertex v p h).weights v = 0 := by
  classical
  rw [dropVertex, StdSimplex.weights_restrict, Finsupp.smul_apply,
    Finsupp.filter_apply_neg _ _ (by simp), smul_zero]

private theorem dropVertex_weights_of_ne [Finite V] (v : V) (p : StdSimplex ℝ V)
    (h : p.weights v < 1) {u : V} (hu : u ≠ v) :
    (dropVertex v p h).weights u = (1 - p.weights v)⁻¹ * p.weights u := by
  classical
  rw [dropVertex, StdSimplex.weights_restrict, sum_filter_ne, Finsupp.smul_apply,
    Finsupp.filter_apply_pos _ _ (by simpa using hu), smul_eq_mul]

private theorem dropVertex_support_subset (v : V) (p : StdSimplex ℝ V) (h : p.weights v < 1) :
    (dropVertex v p h).weights.support ⊆ p.weights.support := by
  classical
  rw [dropVertex, StdSimplex.support_weights_restrict]
  exact Finset.filter_subset _ _

private theorem notMem_dropVertex_support (v : V) (p : StdSimplex ℝ V) (h : p.weights v < 1) :
    v ∉ (dropVertex v p h).weights.support := by
  classical
  rw [dropVertex, StdSimplex.support_weights_restrict, Finset.mem_filter]
  exact fun hv => hv.2 rfl

private theorem continuous_dropVertex [Finite V] (v : V) {X : Type*} [TopologicalSpace X]
    {f : X → StdSimplex ℝ V} (hf : Continuous f) (h : ∀ x, (f x).weights v < 1) :
    Continuous fun x => dropVertex v (f x) (h x) := by
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ V).continuous_iff.mpr
  apply continuous_pi
  intro u
  change Continuous fun x => (dropVertex v (f x) (h x)).weights u
  by_cases hu : u = v
  · subst hu
    simp_rw [dropVertex_weights_self]
    exact continuous_const
  · simp_rw [dropVertex_weights_of_ne v _ _ hu]
    have hw : ∀ w : V, Continuous fun x => (f x).weights w :=
      fun w => (StdSimplex.continuous_weights_apply ℝ w).comp hf
    exact ((continuous_const.sub (hw v)).inv₀
      fun x => (sub_pos.mpr (h x)).ne').mul (hw u)

/-- A weight distribution supported in a face of `K` with weight less than one at `v` drops to
a face of `K` not containing `v`. -/
private theorem dropVertex_support_mem_deletion (v : V) (p : Realization K)
    (h : p.val.weights v < 1) :
    (dropVertex v p.val h).weights.support ∈ deletion K {v} :=
  ⟨(K.isRelLowerSet_faces p.property).2 (dropVertex_support_subset v p.val h)
      (dropVertex v p.val h).support_weights_nonempty,
    fun hv => notMem_dropVertex_support v p.val h (Finset.singleton_subset_iff.mp hv)⟩

private theorem dropVertex_eq_self [Finite V] (v : V) (p : StdSimplex ℝ V)
    (h : p.weights v < 1) (h0 : p.weights v = 0) : dropVertex v p h = p := by
  apply StdSimplex.ext
  ext u
  by_cases hu : u = v
  · subst hu
    rw [dropVertex_weights_self, h0]
  · rw [dropVertex_weights_of_ne v p h hu, h0, sub_zero, inv_one, one_mul]

/-! ### Straight-line homotopies in a realization -/

private def segment (t : unitInterval) (a b : StdSimplex ℝ V) : StdSimplex ℝ V :=
  convexCombPair (R := ℝ) (unitInterval.symm t) t
    (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) a b

private theorem segment_weights (t : unitInterval) (a b : StdSimplex ℝ V) (u : V) :
    (segment t a b).weights u = (1 - (t : ℝ)) * a.weights u + (t : ℝ) * b.weights u := by
  simp [segment, unitInterval.coe_symm_eq, StdSimplex.weights_convexCombPair, smul_eq_mul]

private theorem segment_support_subset (t : unitInterval) {a b : StdSimplex ℝ V}
    (hab : a.weights.support ⊆ b.weights.support) :
    (segment t a b).weights.support ⊆ b.weights.support := by
  intro u hu
  by_contra hb
  have hbu : b.weights u = 0 := Finsupp.notMem_support_iff.mp hb
  have hau : a.weights u = 0 := Finsupp.notMem_support_iff.mp fun ha => hb (hab ha)
  exact Finsupp.mem_support_iff.mp hu (by simp [segment_weights, hau, hbu])

private theorem segment_support_mem {t : unitInterval} {a b : StdSimplex ℝ V}
    (hab : a.weights.support ⊆ b.weights.support) (hb : b.weights.support ∈ K) :
    (segment t a b).weights.support ∈ K :=
  (K.isRelLowerSet_faces hb).2 (segment_support_subset t hab)
    (segment t a b).support_weights_nonempty

/-- The straight-line homotopy between two maps into a subset of the realization, when the
support of the first map is contained in the support of the second and every segment stays in
the subset. -/
private def segmentHomotopy [Finite V] {X : Type*}
    [TopologicalSpace X] {S : Set (Realization K)} (f g : C(X, S))
    (hfg : ∀ x, (f x).val.val.weights.support ⊆ (g x).val.val.weights.support)
    (hS : ∀ (t : unitInterval) (x : X)
      (h : (segment t (f x).val.val (g x).val.val).weights.support ∈ K),
      (⟨segment t (f x).val.val (g x).val.val, h⟩ : Realization K) ∈ S) :
    f.Homotopy g where
  toFun z := ⟨⟨segment z.1 (f z.2).val.val (g z.2).val.val,
      segment_support_mem (hfg z.2) (g z.2).val.property⟩, hS z.1 z.2 _⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ V).continuous_iff.mpr
    apply continuous_pi
    intro u
    change Continuous fun z : unitInterval × X =>
      (segment z.1 (f z.2).val.val (g z.2).val.val).weights u
    simp only [segment_weights]
    fun_prop
  map_zero_left x := by
    apply Subtype.ext
    apply Subtype.ext
    apply StdSimplex.ext
    ext u
    change (segment 0 _ _).weights u = _
    simp [segment_weights]
  map_one_left x := by
    apply Subtype.ext
    apply Subtype.ext
    apply StdSimplex.ext
    ext u
    change (segment 1 _ _).weights u = _
    simp [segment_weights]

/-! ### The complement of the vertex point and the deletion -/

private theorem weights_eq_zero_of_deletion (v : V) (q : Realization (deletion K {v})) :
    q.val.weights v = 0 :=
  Finsupp.notMem_support_iff.mp fun hv => q.property.2 (Finset.singleton_subset_iff.mpr hv)

private theorem weights_lt_one_of_mem {v : V}
    (p : vertexComplement K v) : p.val.val.weights v < 1 :=
  p.property

/-- Drop the weight of `v` from a point of `vertexComplement K v`. -/
private def deletionRetraction [Finite V] (K : PreAbstractSimplicialComplex V) (v : V) :
    C(vertexComplement K v, Realization (deletion K {v})) where
  toFun p := ⟨dropVertex v p.val.val (weights_lt_one_of_mem p),
    dropVertex_support_mem_deletion v p.val p.property⟩
  continuous_toFun :=
    (continuous_dropVertex v (continuous_subtype_val.comp continuous_subtype_val)
      fun p : vertexComplement K v => p.property).subtype_mk _

private theorem incl_mem_vertexComplement (v : V)
    (q : Realization (deletion K {v})) : incl (deletion_le K {v}) q ∈ vertexComplement K v := by
  change q.val.weights v < 1
  rw [weights_eq_zero_of_deletion v q]
  exact one_pos

/-- The inclusion of the realization of the deletion into `vertexComplement K v`. -/
private def deletionInclusion (K : PreAbstractSimplicialComplex V) (v : V) :
    C(Realization (deletion K {v}), vertexComplement K v) where
  toFun q := ⟨incl (deletion_le K {v}) q, incl_mem_vertexComplement v q⟩
  continuous_toFun := (incl (deletion_le K {v})).continuous.subtype_mk _

/-- For finite labels, the points of the realization with weight less than one at `v` form a
space homotopy equivalent to the realization of the deletion `deletion K {v}`. The forward
map drops the weight of `v` and rescales (`deletionHomotopyEquiv_apply_weights_self`,
`deletionHomotopyEquiv_apply_weights_of_ne`), and the inverse is the inclusion
(`deletionHomotopyEquiv_symm_apply`); the straight-line homotopy stays in the set. -/
def deletionHomotopyEquiv [Finite V] (K : PreAbstractSimplicialComplex V) (v : V) :
    ContinuousMap.HomotopyEquiv (vertexComplement K v) (Realization (deletion K {v})) where
  toFun := deletionRetraction K v
  invFun := deletionInclusion K v
  left_inv := by
    refine ⟨segmentHomotopy _ _
      (fun p => dropVertex_support_subset v p.val.val (weights_lt_one_of_mem p))
      fun t p _ => ?_⟩
    change (segment t (dropVertex v p.val.val (weights_lt_one_of_mem p)) p.val.val).weights v < 1
    rw [segment_weights, dropVertex_weights_self, mul_zero, zero_add]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (p.val.val.weights_nonneg v) t.property.2)
      p.property
  right_inv := by
    have hcomp : (deletionRetraction K v).comp (deletionInclusion K v) = ContinuousMap.id _ := by
      ext q : 1
      apply Subtype.ext
      exact dropVertex_eq_self v q.val (weights_lt_one_of_mem (deletionInclusion K v q))
        (weights_eq_zero_of_deletion v q)
    rw [hcomp]

@[simp] theorem deletionHomotopyEquiv_apply_weights_self [Finite V]
    (v : V) (p : vertexComplement K v) :
    (deletionHomotopyEquiv K v p).val.weights v = 0 :=
  dropVertex_weights_self v p.val.val (weights_lt_one_of_mem p)

theorem deletionHomotopyEquiv_apply_weights_of_ne [Finite V]
    {v u : V} (hu : u ≠ v) (p : vertexComplement K v) :
    (deletionHomotopyEquiv K v p).val.weights u =
      (1 - p.val.val.weights v)⁻¹ * p.val.val.weights u :=
  dropVertex_weights_of_ne v p.val.val (weights_lt_one_of_mem p) hu

@[simp] theorem deletionHomotopyEquiv_symm_apply [Finite V]
    (v : V) (q : Realization (deletion K {v})) :
    ((deletionHomotopyEquiv K v).symm q).val = incl (deletion_le K {v}) q :=
  rfl

/-! ### The intersection and the link -/

/-- The midpoint of a weight distribution and the vertex point of `v`. -/
private def coneMidpoint (v : V) (q : StdSimplex ℝ V) : StdSimplex ℝ V :=
  convexCombPair (R := ℝ) (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) q
    (StdSimplex.single v)

private theorem coneMidpoint_weights (v : V) (q : StdSimplex ℝ V) (u : V) :
    (coneMidpoint v q).weights u =
      1 / 2 * q.weights u + 1 / 2 * (Finsupp.single v (1 : ℝ)) u := by
  rw [coneMidpoint, StdSimplex.weights_convexCombPair, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
  rfl

private theorem coneMidpoint_weights_self (v : V) (q : StdSimplex ℝ V) (hq : q.weights v = 0) :
    (coneMidpoint v q).weights v = 1 / 2 := by
  rw [coneMidpoint_weights, hq, Finsupp.single_eq_same]
  norm_num

private theorem coneMidpoint_weights_of_ne (v : V) (q : StdSimplex ℝ V) {u : V} (hu : u ≠ v) :
    (coneMidpoint v q).weights u = 1 / 2 * q.weights u := by
  rw [coneMidpoint_weights, Finsupp.single_eq_of_ne hu, mul_zero, add_zero]

private theorem weights_eq_zero_of_link [DecidableEq V] (v : V) (q : Realization (link K v)) :
    q.val.weights v = 0 :=
  Finsupp.notMem_support_iff.mp q.property.2.1

private theorem coneMidpoint_support_subset [DecidableEq V] (v : V) (q : StdSimplex ℝ V) :
    (coneMidpoint v q).weights.support ⊆ insert v q.weights.support := by
  intro u hu
  rw [Finset.mem_insert]
  by_contra h
  push Not at h
  have hq : q.weights u = 0 := Finsupp.notMem_support_iff.mp h.2
  exact Finsupp.mem_support_iff.mp hu (by rw [coneMidpoint_weights_of_ne v q h.1, hq, mul_zero])

private theorem dropVertex_coneMidpoint [Finite V] (v : V) (q : StdSimplex ℝ V)
    (hq : q.weights v = 0) (h : (coneMidpoint v q).weights v < 1) :
    dropVertex v (coneMidpoint v q) h = q := by
  apply StdSimplex.ext
  ext u
  by_cases hu : u = v
  · subst hu
    rw [dropVertex_weights_self, hq]
  · rw [dropVertex_weights_of_ne v _ _ hu, coneMidpoint_weights_of_ne v _ hu,
      coneMidpoint_weights_self v _ hq]
    ring

/-- The midpoint of a point of the realization of the link and the vertex point of `v`. -/
private def linkInclusion [Finite V] [DecidableEq V] (K : PreAbstractSimplicialComplex V)
    (v : V) : C(Realization (link K v), ↥(vertexComplement K v ∩ coordinateStar K v)) where
  toFun q := ⟨⟨coneMidpoint v q.val,
      (K.isRelLowerSet_faces q.property.2.2).2 (coneMidpoint_support_subset v q.val)
        (coneMidpoint v q.val).support_weights_nonempty⟩, by
    constructor
    · change (coneMidpoint v q.val).weights v < 1
      rw [coneMidpoint_weights_self v q.val (weights_eq_zero_of_link v q)]
      norm_num
    · change 0 < (coneMidpoint v q.val).weights v
      rw [coneMidpoint_weights_self v q.val (weights_eq_zero_of_link v q)]
      norm_num⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ V).continuous_iff.mpr
    apply continuous_pi
    intro u
    change Continuous fun q : Realization (link K v) => (coneMidpoint v q.val).weights u
    simp only [coneMidpoint_weights]
    fun_prop

private theorem weights_lt_one_of_mem_inter {v : V}
    (p : ↥(vertexComplement K v ∩ coordinateStar K v)) : p.val.val.weights v < 1 :=
  p.property.1

private theorem mem_support_of_mem_inter {v : V}
    (p : ↥(vertexComplement K v ∩ coordinateStar K v)) : v ∈ p.val.val.weights.support :=
  (mem_coordinateStar_iff _ _).1 p.property.2

private theorem dropVertex_support_mem_link [DecidableEq V] {v : V}
    (p : ↥(vertexComplement K v ∩ coordinateStar K v)) :
    (dropVertex v p.val.val (weights_lt_one_of_mem_inter p)).weights.support ∈ link K v :=
  ⟨(dropVertex v p.val.val (weights_lt_one_of_mem_inter p)).support_weights_nonempty,
    notMem_dropVertex_support v p.val.val (weights_lt_one_of_mem_inter p),
    (K.isRelLowerSet_faces p.val.property).2
      (Finset.insert_subset (mem_support_of_mem_inter p)
        (dropVertex_support_subset v p.val.val (weights_lt_one_of_mem_inter p)))
      (Finset.insert_nonempty _ _)⟩

/-- Drop the weight of `v` from a point of the intersection. -/
private def linkRetraction [Finite V] [DecidableEq V] (K : PreAbstractSimplicialComplex V)
    (v : V) : C(↥(vertexComplement K v ∩ coordinateStar K v), Realization (link K v)) where
  toFun p := ⟨dropVertex v p.val.val (weights_lt_one_of_mem_inter p),
    dropVertex_support_mem_link p⟩
  continuous_toFun :=
    (continuous_dropVertex v (continuous_subtype_val.comp continuous_subtype_val)
      (weights_lt_one_of_mem_inter (K := K) (v := v))).subtype_mk _

/-- For finite labels, the points of the realization whose weight at `v` lies strictly between
zero and one form a space homotopy equivalent to the realization of the link `link K v`. The
forward map drops the weight of `v` and rescales (`linkHomotopyEquiv_apply_weights_self`,
`linkHomotopyEquiv_apply_weights_of_ne`), and the inverse sends `q` to the midpoint of `q` and
the vertex point of `v` (`linkHomotopyEquiv_symm_apply_weights_self`,
`linkHomotopyEquiv_symm_apply_weights_of_ne`); the straight-line homotopy stays in the
intersection. -/
def linkHomotopyEquiv [Finite V] [DecidableEq V] (K : PreAbstractSimplicialComplex V) (v : V) :
    ContinuousMap.HomotopyEquiv ↥(vertexComplement K v ∩ coordinateStar K v)
      (Realization (link K v)) where
  toFun := linkRetraction K v
  invFun := linkInclusion K v
  left_inv := by
    refine ⟨segmentHomotopy _ _ (fun p => ?_) fun t p _ => ?_⟩
    · exact (coneMidpoint_support_subset v _).trans
        (Finset.insert_subset (mem_support_of_mem_inter p)
          (dropVertex_support_subset v p.val.val (weights_lt_one_of_mem_inter p)))
    · have h1 : p.val.val.weights v < 1 := weights_lt_one_of_mem_inter p
      have h0 : 0 < p.val.val.weights v := p.property.2
      have hm : (coneMidpoint v (dropVertex v p.val.val h1)).weights v = 1 / 2 :=
        coneMidpoint_weights_self v _ (dropVertex_weights_self v _ h1)
      have ht0 : (0 : ℝ) ≤ t := t.property.1
      have ht1 : (t : ℝ) ≤ 1 := t.property.2
      constructor
      · change (segment t (coneMidpoint v (dropVertex v p.val.val h1)) p.val.val).weights v < 1
        rw [segment_weights, hm]
        nlinarith
      · change 0 < (segment t (coneMidpoint v (dropVertex v p.val.val h1)) p.val.val).weights v
        rw [segment_weights, hm]
        nlinarith
  right_inv := by
    have hcomp : (linkRetraction K v).comp (linkInclusion K v) = ContinuousMap.id _ := by
      ext q : 1
      apply Subtype.ext
      exact dropVertex_coneMidpoint v q.val (weights_eq_zero_of_link v q)
        (weights_lt_one_of_mem_inter (linkInclusion K v q))
    rw [hcomp]

@[simp] theorem linkHomotopyEquiv_apply_weights_self [Finite V] [DecidableEq V]
    (v : V)
    (p : ↥(vertexComplement K v ∩ coordinateStar K v)) :
    (linkHomotopyEquiv K v p).val.weights v = 0 :=
  dropVertex_weights_self v p.val.val (weights_lt_one_of_mem_inter p)

theorem linkHomotopyEquiv_apply_weights_of_ne [Finite V] [DecidableEq V]
    {v u : V} (hu : u ≠ v)
    (p : ↥(vertexComplement K v ∩ coordinateStar K v)) :
    (linkHomotopyEquiv K v p).val.weights u =
      (1 - p.val.val.weights v)⁻¹ * p.val.val.weights u :=
  dropVertex_weights_of_ne v p.val.val (weights_lt_one_of_mem_inter p) hu

@[simp] theorem linkHomotopyEquiv_symm_apply_weights_self [Finite V] [DecidableEq V]
    (v : V) (q : Realization (link K v)) :
    ((linkHomotopyEquiv K v).symm q).val.val.weights v = 1 / 2 :=
  coneMidpoint_weights_self v _ (weights_eq_zero_of_link v q)

theorem linkHomotopyEquiv_symm_apply_weights_of_ne [Finite V] [DecidableEq V]
    {v u : V} (hu : u ≠ v) (q : Realization (link K v)) :
    ((linkHomotopyEquiv K v).symm q).val.val.weights u = 1 / 2 * q.val.weights u :=
  coneMidpoint_weights_of_ne v _ hu

end Realization

end

end TDA.Topology
