import TDA.Persistence.Reduction.PivotInvariance
import TDA.Persistence.Reduction.SimplicialAdapterTemplate
import TDA.Persistence.FiniteMatchingCostBottleneck
import TDA.Persistence.FiniteFilterStability

/-!
# Persistence pairs of simplices

At a fixed compatible face order, a degree-`p` birth face and a degree-`p + 1` death face
form a pair when the birth index is the pivot of the reduced death column. The pair relation
is independent of the reduction, and each simplex belongs to at most one pair.

Evaluating the pairs with strictly increasing grades gives the finite part of the sublevel
diagram with its multiplicities. This makes the finite diagram independent of the ordering of
ties and transfers the real-valued bottleneck bound to it.
-/

universe u w

namespace TDA.Persistence.Reduction

open TDA.Persistence TDA.Simplicial TDA.Filtration

variable {V : Type u} [LinearOrder V]
variable {K : PreAbstractSimplicialComplex V} [Fintype (TotalFace K)]
variable {α : Type w} [LinearOrder α] {f : FilterFunction K α}
variable (k : Type u) [Field k] [DecidableEq k]

omit [LinearOrder V] in
/-- Two degreewise faces have the same zero-based index exactly when their vertex sets agree. -/
theorem degreewiseFaceIndex_eq_iff (e : CompatibleOrder f) {p q : ℕ}
    (s : Face K p) (t : Face K q) :
    degreewiseFaceIndex e p s = degreewiseFaceIndex e q t ↔ s.1 = t.1 := by
  constructor
  · intro h
    exact congrArg Subtype.val (e.enum.symm.injective h)
  · intro h
    exact congrArg e.enum.symm (Subtype.ext h)

/-- A birth face and a death face form a persistence pair if some column reduction has
the birth index as the pivot of the death column. This includes pairs at equal grades. -/
def IsPersistencePair (e : CompatibleOrder f) {p : ℕ}
    (b : Face K p) (d : Face K (p + 1)) : Prop :=
  ∃ R U : Matrix (Fin (faceCount K)) (Fin (faceCount K)) k,
    IsColumnReduction (faceBoundaryMatrix k e) R U ∧
      columnPivot (R.col (degreewiseFaceIndex e (p + 1) d)) =
        some (degreewiseFaceIndex e p b)

/-- Every column reduction of the boundary at the given order detects the same face pairs. -/
theorem isPersistencePair_iff_columnPivot_of_isColumnReduction
    (e : CompatibleOrder f)
    {R U : Matrix (Fin (faceCount K)) (Fin (faceCount K)) k}
    (h : IsColumnReduction (faceBoundaryMatrix k e) R U)
    {p : ℕ} (b : Face K p) (d : Face K (p + 1)) :
    IsPersistencePair k e b d ↔
      columnPivot (R.col (degreewiseFaceIndex e (p + 1) d)) =
        some (degreewiseFaceIndex e p b) := by
  constructor
  · rintro ⟨R', U', h', hp⟩
    let indices := (degreewiseFaceIndex e p b, degreewiseFaceIndex e (p + 1) d)
    have hmem : indices ∈ {q : Fin (faceCount K) × Fin (faceCount K) |
        columnPivot (R'.col q.2) = some q.1} := hp
    rw [h'.pivotPairs_eq h] at hmem
    exact hmem
  · intro hp
    exact ⟨R, U, h, hp⟩

/-- Read a persistence pair from the pivot of the library's reduced boundary. -/
theorem isPersistencePair_iff_columnPivot (e : CompatibleOrder f) {p : ℕ}
    (b : Face K p) (d : Face K (p + 1)) :
    IsPersistencePair k e b d ↔
      columnPivot ((reducedFaceBoundary k e).col (degreewiseFaceIndex e (p + 1) d)) =
        some (degreewiseFaceIndex e p b) :=
  isPersistencePair_iff_columnPivot_of_isColumnReduction k e
    (matrixReductionTrace_isColumnReduction (faceBoundaryMatrix k e)) b d

variable {k} in
/-- A death face has at most one birth partner. -/
theorem IsPersistencePair.birth_unique {e : CompatibleOrder f} {p : ℕ}
    {b b' : Face K p} {d : Face K (p + 1)}
    (h : IsPersistencePair k e b d) (h' : IsPersistencePair k e b' d) :
    b = b' := by
  have hb := (isPersistencePair_iff_columnPivot k e b d).mp h
  have hb' := (isPersistencePair_iff_columnPivot k e b' d).mp h'
  have hi := Option.some.inj (hb.symm.trans hb')
  exact Subtype.ext ((degreewiseFaceIndex_eq_iff e b b').mp hi)

variable {k} in
/-- A birth face has at most one death partner. -/
theorem IsPersistencePair.death_unique {e : CompatibleOrder f} {p : ℕ}
    {b : Face K p} {d d' : Face K (p + 1)}
    (h : IsPersistencePair k e b d) (h' : IsPersistencePair k e b d') :
    d = d' := by
  have hd := (isPersistencePair_iff_columnPivot k e b d).mp h
  have hd' := (isPersistencePair_iff_columnPivot k e b d').mp h'
  have hi := (faceReduction_normalForm k e).2.2.2.2.1 _ _ _ hd hd'
  exact Subtype.ext ((degreewiseFaceIndex_eq_iff e d d').mp hi)

variable {k} in
/-- A birth face and a death face of two pairs have different vertex sets. -/
theorem IsPersistencePair.birth_ne_death {e : CompatibleOrder f} {p q : ℕ}
    {b : Face K p} {d : Face K (p + 1)} {b' : Face K q} {d' : Face K (q + 1)}
    (h : IsPersistencePair k e b d) (h' : IsPersistencePair k e b' d') :
    b.1 ≠ d'.1 := by
  intro he
  have hi := (degreewiseFaceIndex_eq_iff e b d').mpr he
  have hb := (isPersistencePair_iff_columnPivot k e b d).mp h
  have hz := (faceReduction_normalForm k e).2.2.2.2.2 _ _ hb
  rw [hi, (isPersistencePair_iff_columnPivot k e b' d').mp h'] at hz
  cases hz

variable {k} in
/-- The birth face of a pair comes strictly before its death face. -/
theorem IsPersistencePair.index_lt {e : CompatibleOrder f} {p : ℕ}
    {b : Face K p} {d : Face K (p + 1)} (h : IsPersistencePair k e b d) :
    degreewiseFaceIndex e p b < degreewiseFaceIndex e (p + 1) d := by
  have hn := faceReduction_normalForm k e
  have hp := (isPersistencePair_iff_columnPivot k e b d).mp h
  exact (pivot_order_degree _ _ hn.2.2.2.1 hn.2.2.1 _ _ hp).1

variable {k} in
/-- The birth grade of a pair is at most its death grade. -/
theorem IsPersistencePair.value_le {e : CompatibleOrder f} {p : ℕ}
    {b : Face K p} {d : Face K (p + 1)} (h : IsPersistencePair k e b d) :
    f.value ⟨b.1, b.2.1⟩ ≤ f.value ⟨d.1, d.2.1⟩ := by
  have hle := e.monotone h.index_lt.le
  simpa only [degreewiseFaceIndex, Function.comp_apply, Equiv.apply_symm_apply] using hle

private noncomputable def facePairs (e : CompatibleOrder f) (p : ℕ) :
    Finset (Face K p × Face K (p + 1)) := by
  classical
  letI := faceFintypeOfTotalFinite K p
  letI := faceFintypeOfTotalFinite K (p + 1)
  exact Finset.univ.filter fun bd => IsPersistencePair k e bd.1 bd.2

private theorem mem_facePairs {e : CompatibleOrder f} {p : ℕ}
    {bd : Face K p × Face K (p + 1)} :
    bd ∈ facePairs k e p ↔ IsPersistencePair k e bd.1 bd.2 := by
  simp only [facePairs, Finset.mem_filter, Finset.mem_univ, true_and]

private def facePairValues {p : ℕ} (f : FilterFunction K α)
    (bd : Face K p × Face K (p + 1)) : α × α :=
  (f.value ⟨bd.1.1, bd.1.2.1⟩, f.value ⟨bd.2.1, bd.2.2.1⟩)

private noncomputable def increasingPairValues (e : CompatibleOrder f) (p : ℕ) :
    Multiset (α × α) :=
  ((facePairs k e p).val.map (facePairValues f)).filter (fun q => q.1 < q.2)

/-- The finite diagram of simplex pairs in degree `p`, with one occurrence for each pair
whose birth grade is strictly less than its death grade. -/
noncomputable def persistencePairDiagram (e : CompatibleOrder f) (p : ℕ) : Diagram α where
  points := (increasingPairValues k e p).map fun q => (q.1, (q.2 : WithTop α))
  offDiagonal := by
    intro q hq
    obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp hq
    have hlt := (Multiset.mem_filter.mp hv).2
    exact fun he => hlt.ne (WithTop.coe_injective he)

private def facePairIndices (e : CompatibleOrder f) {p : ℕ}
    (bd : Face K p × Face K (p + 1)) : Fin (faceCount K) × Fin (faceCount K) :=
  (degreewiseFaceIndex e p bd.1, degreewiseFaceIndex e (p + 1) bd.2)

omit [LinearOrder V] in
private theorem facePairIndices_injective (e : CompatibleOrder f) (p : ℕ) :
    Function.Injective (facePairIndices e (p := p)) := by
  intro bd bd' h
  exact Prod.ext
    (Subtype.ext ((degreewiseFaceIndex_eq_iff e _ _).mp (congrArg Prod.fst h)))
    (Subtype.ext ((degreewiseFaceIndex_eq_iff e _ _).mp (congrArg Prod.snd h)))

private theorem facePairs_map_indices (e : CompatibleOrder f) (p : ℕ) :
    (facePairs k e p).val.map (facePairIndices e) =
      pivotIndexPairs (faceDegree e) (reducedFaceBoundary k e) p := by
  have hn := faceReduction_normalForm k e
  refine (Multiset.Nodup.ext (Multiset.Nodup.map (facePairIndices_injective e p)
    (Finset.nodup _)) (pivotIndexPairs_nodup _ _ _)).mpr ?_
  rintro ⟨i, j⟩
  rw [mem_pivotIndexPairs_iff _ _ hn.2.2.2.2.1]
  constructor
  · intro h
    obtain ⟨⟨b, d⟩, hbd, he⟩ := Multiset.mem_map.mp h
    have hp := (mem_facePairs k).mp (Finset.mem_val.mp hbd)
    cases he
    exact ⟨degreewiseFaceIndex_degree e p b, (isPersistencePair_iff_columnPivot k e b d).mp hp⟩
  · rintro ⟨hi, hp⟩
    have hj := (pivot_order_degree _ _ hn.2.2.2.1 hn.2.2.1 j i hp).2.trans
      (congrArg (· + 1) hi)
    let b := indexedFace e i p hi
    let d := indexedFace e j (p + 1) hj
    refine Multiset.mem_map.mpr ⟨(b, d), ?_, ?_⟩
    · apply Finset.mem_val.mpr
      apply (mem_facePairs k).mpr
      change IsPersistencePair k e b d
      simpa only [isPersistencePair_iff_columnPivot, b, d, degreewiseFaceIndex_indexedFace]
        using hp
    · exact Prod.ext (degreewiseFaceIndex_indexedFace e i p hi)
        (degreewiseFaceIndex_indexedFace e j (p + 1) hj)

private theorem facePairs_map_values (e : CompatibleOrder f) (p : ℕ) :
    (facePairs k e p).val.map (facePairValues f) =
      (pivotIndexPairs (faceDegree e) (reducedFaceBoundary k e) p).map (pairValues f e) := by
  rw [← facePairs_map_indices k e p, Multiset.map_map]
  congr 1
  funext bd
  simp only [Function.comp_apply, facePairValues, pairValues, facePairIndices,
    degreewiseFaceIndex, Equiv.apply_symm_apply]

private theorem finitePart_map_coe (s : Multiset (α × α)) :
    finitePart (s.map fun q => (q.1, (q.2 : WithTop α))) = s := by
  rw [finitePart, Multiset.filterMap_map]
  exact Multiset.filterMap_some s

private theorem essentialPart_map_coe (s : Multiset (α × α)) :
    essentialPart (s.map fun q => (q.1, (q.2 : WithTop α))) = 0 := by
  rw [essentialPart, Multiset.filterMap_map]
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons q s ih => rwa [Multiset.filterMap_cons_none q s rfl]

private theorem finitePart_map_top (s : Multiset α) :
    finitePart (s.map fun b => (b, (⊤ : WithTop α))) = 0 := by
  rw [finitePart, Multiset.filterMap_map]
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons b s ih => rwa [Multiset.filterMap_cons_none b s rfl]

private theorem increasingPairValues_eq_finitePart (e : CompatibleOrder f) (p : ℕ) :
    increasingPairValues k e p = finitePart (dgm k f p).points := by
  rw [← evaluatePivotTemplate_eq_dgm k e f e.monotone p]
  unfold evaluatePivotTemplate increasingPairValues
  rw [Internal.finitePart_add, finitePart_map_coe, finitePart_map_top, add_zero,
    ← facePairs_map_values k e p]
  apply Multiset.filter_congr
  intro q hq
  obtain ⟨bd, hbd, rfl⟩ := Multiset.mem_map.mp hq
  have hp := (mem_facePairs k).mp (Finset.mem_val.mp hbd)
  exact ⟨ne_of_lt, lt_of_le_of_ne hp.value_le⟩

/-- The diagram of simplex pairs has the finite points of the sublevel diagram with their
multiplicities, so its points are independent of the compatible order. -/
theorem persistencePairDiagram_points_eq_finitePart_dgm
    (e : CompatibleOrder f) (p : ℕ) :
    (persistencePairDiagram k e p).points =
      (finitePart (dgm k f p).points).map (fun q => (q.1, (q.2 : WithTop α))) :=
  congrArg (Multiset.map fun q : α × α => (q.1, (q.2 : WithTop α)))
    (increasingPairValues_eq_finitePart k e p)

/-- A pair `(a, z)` is a finite point of the sublevel diagram exactly when `a < z` and some
simplex pair has birth grade `a` and death grade `z`. -/
theorem mem_finitePart_dgm_iff_exists_isPersistencePair
    (e : CompatibleOrder f) (p : ℕ) (a z : α) :
    (a, z) ∈ finitePart (dgm k f p).points ↔
      ∃ (b : Face K p) (d : Face K (p + 1)), IsPersistencePair k e b d ∧ a < z ∧
        f.value ⟨b.1, b.2.1⟩ = a ∧ f.value ⟨d.1, d.2.1⟩ = z := by
  rw [← increasingPairValues_eq_finitePart k e p, increasingPairValues]
  constructor
  · intro h
    obtain ⟨hm, hlt⟩ := Multiset.mem_filter.mp h
    obtain ⟨⟨b, d⟩, hbd, he⟩ := Multiset.mem_map.mp hm
    have hp := (mem_facePairs k (e := e) (bd := (b, d))).mp (Finset.mem_val.mp hbd)
    exact ⟨b, d, hp, hlt, congrArg Prod.fst he, congrArg Prod.snd he⟩
  · rintro ⟨b, d, hp, hlt, hb, hd⟩
    have hbd : (b, d) ∈ (facePairs k e p).val :=
      Finset.mem_val.mpr ((mem_facePairs k (e := e) (bd := (b, d))).mpr hp)
    have hm : (a, z) ∈ (facePairs k e p).val.map (facePairValues f) :=
      Multiset.mem_map.mpr ⟨(b, d), hbd, Prod.ext hb hd⟩
    exact Multiset.mem_filter.mpr ⟨hm, hlt⟩

private theorem finiteRestriction_cost_le {I J E F : Type*}
    [Fintype I] [Fintype J] [Fintype E] [Fintype F]
    (M : OccurrenceMatching I J E F) (x : I → ℝ × ℝ) (y : J → ℝ × ℝ)
    (b : E → ℝ) (c : F → ℝ) :
    M.finiteRestriction.cost x y PEmpty.elim PEmpty.elim ≤ M.cost x y b c := by
  unfold OccurrenceMatching.cost
  simp only [OccurrenceMatching.finiteRestriction, Finset.univ_eq_empty, Finset.sup_empty,
    sup_bot_eq]
  exact max_le_max le_rfl (le_max_left _ _)

private theorem bottleneck_finite_le (D E D' E' : Diagram ℝ)
    (hD : D'.points = (finitePart D.points).map (fun q => (q.1, (q.2 : WithTop ℝ))))
    (hE : E'.points = (finitePart E.points).map (fun q => (q.1, (q.2 : WithTop ℝ)))) :
    bottleneck D' E' ≤ bottleneck D E := by
  rw [bottleneck_eq_presentation D' E'
    (fun x : D.finiteOccurrences => x.1) (fun y : E.finiteOccurrences => y.1)
    (PEmpty.elim : PEmpty.{1} → ℝ) (PEmpty.elim : PEmpty.{1} → ℝ)]
  · unfold bottleneck presentationBottleneck
    refine le_iInf fun M => ?_
    exact (presentationBottleneck_le_cost _ _ _ _ M.finiteRestriction).trans
      (finiteRestriction_cost_le M _ _ _ _)
  · rw [hD, finitePart_map_coe]
    exact Multiset.map_univ_coe _
  · rw [hE, finitePart_map_coe]
    exact Multiset.map_univ_coe _
  · simp only [hD, essentialPart_map_coe, Finset.univ_eq_empty, Finset.empty_val,
      Multiset.map_zero]
  · simp only [hE, essentialPart_map_coe, Finset.univ_eq_empty, Finset.empty_val,
      Multiset.map_zero]

/-- A pointwise change of at most `ε` in real face grades moves the finite pair diagram
by at most `ε` in bottleneck distance. Each filter uses its own compatible order. -/
theorem bottleneck_persistencePairDiagram_le_of_abs_sub_le
    {f g : FilterFunction K ℝ} (e : CompatibleOrder f) (e' : CompatibleOrder g)
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ s, |f.value s - g.value s| ≤ ε) (p : ℕ) :
    bottleneck (persistencePairDiagram k e p) (persistencePairDiagram k e' p) ≤
      ENNReal.ofReal ε :=
  (bottleneck_finite_le (dgm k f p) (dgm k g p) _ _
    (persistencePairDiagram_points_eq_finitePart_dgm k e p)
    (persistencePairDiagram_points_eq_finitePart_dgm k e' p)).trans
    (bottleneck_dgm_le_of_abs_sub_le k f g hε h p)

end TDA.Persistence.Reduction
