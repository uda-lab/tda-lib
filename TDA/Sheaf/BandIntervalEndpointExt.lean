import TDA.Sheaf.BandIntervalRawExt

/-!
# Endpoint test for first extensions of interval sheaves

On the endpoint grid, a first extension is present when the common path has
eligible arrows across both boundaries, or when disjoint supports meet across
an eligible arrow from a point of the source to a cell of the target.
-/

noncomputable section

open CategoryTheory CategoryTheory.Abelian DerivedCategory
open TDA.Persistence TDA.Sheaf.AlternatingDiagram TDA.Sheaf.RealConstructible
open TDA.Sheaf.RealStratification

namespace TDA.Sheaf.BandConvolution

section Path

variable {m : ℕ}

private def left (J K : FiniteInterval (2 * m + 1)) : ℕ := max J.birth K.birth
private def right (J K : FiniteInterval (2 * m + 1)) : ℕ := min J.death K.death

private def pointVertex (i : ℕ) : ℕ := if i % 2 = 0 then i + 1 else i
private def cellVertex (i : ℕ) : ℕ := if i % 2 = 0 then i else i + 1

private def eligible (J K : FiniteInterval (2 * m + 1)) (i : ℕ) : Prop :=
  i < 2 * m ∧ J.birth ≤ pointVertex i ∧ pointVertex i < J.death ∧
    K.birth ≤ cellVertex i ∧ cellVertex i < K.death

private instance (J K : FiniteInterval (2 * m + 1)) (i : ℕ) : Decidable (eligible J K i) := by
  unfold eligible
  infer_instance

private def eligibleEdges (J K : FiniteInterval (2 * m + 1)) : Finset ℕ :=
  (Finset.range (2 * m)).filter (eligible J K)

private theorem mem_eligibleEdges (J K : FiniteInterval (2 * m + 1)) (i : ℕ) :
    i ∈ eligibleEdges J K ↔ eligible J K i := by
  simp only [eligibleEdges, Finset.mem_filter, Finset.mem_range, eligible]
  tauto

private theorem edge_vertices (a : Fin (2 * m)) :
    (src (orient m) a).val = pointVertex a.val ∧ (tgt (orient m) a).val = cellVertex a.val := by
  simp only [src, tgt, orient, pointVertex, cellVertex, beq_iff_eq]
  split_ifs <;> simp_all [Fin.val_succ, Fin.val_castSucc]

private theorem min_edge_vertices (i : ℕ) : min (pointVertex i) (cellVertex i) = i := by
  unfold pointVertex cellVertex
  split_ifs <;> omega

private theorem edge_has_index {J K : FiniteInterval (2 * m + 1)} (e : intervalExtArrows J K) :
    ∃ i, eligible J K i ∧ e.1.1.1.val = pointVertex i ∧ e.1.1.2.val = cellVertex i := by
  rcases e with ⟨⟨⟨v, w⟩, h⟩, he⟩
  obtain ⟨a, ha, hb⟩ := h
  change src (orient m) a = v at ha
  change tgt (orient m) a = w at hb
  change J.alive v ∧ K.alive w at he
  subst v
  subst w
  obtain ⟨hv, hw⟩ := he
  obtain ⟨hs, ht⟩ := edge_vertices a
  exact ⟨a.val, ⟨a.isLt, hs ▸ hv.1, hs ▸ hv.2, ht ▸ hw.1, ht ▸ hw.2⟩, hs, ht⟩

private def eligibleArrow {J K : FiniteInterval (2 * m + 1)} {i : ℕ} (h : eligible J K i) :
    intervalExtArrows J K := by
  let a : Fin (2 * m) := ⟨i, h.1⟩
  obtain ⟨hs, ht⟩ := edge_vertices a
  exact ⟨⟨(src (orient m) a, tgt (orient m) a), ⟨a, rfl, rfl⟩⟩,
    ⟨hs.symm ▸ h.2.1, hs.symm ▸ h.2.2.1⟩,
    ⟨ht.symm ▸ h.2.2.2.1, ht.symm ▸ h.2.2.2.2⟩⟩

private theorem eligibleArrow_vertices {J K : FiniteInterval (2 * m + 1)} {i : ℕ}
    (h : eligible J K i) :
    (eligibleArrow h).1.1.1.val = pointVertex i ∧
      (eligibleArrow h).1.1.2.val = cellVertex i :=
  edge_vertices ⟨i, h.1⟩

private theorem card_extArrows (J K : FiniteInterval (2 * m + 1)) :
    Fintype.card (intervalExtArrows J K) = (eligibleEdges J K).card := by
  let f : (eligibleEdges J K) → intervalExtArrows J K :=
    fun i => eligibleArrow ((mem_eligibleEdges J K i.val).mp i.property)
  have hf : Function.Bijective f := by
    constructor
    · intro i j h
      apply Subtype.ext
      have hi := eligibleArrow_vertices ((mem_eligibleEdges J K i.val).mp i.property)
      have hj := eligibleArrow_vertices ((mem_eligibleEdges J K j.val).mp j.property)
      change (f i).1.1.1.val = pointVertex i.val ∧ (f i).1.1.2.val = cellVertex i.val at hi
      change (f j).1.1.1.val = pointVertex j.val ∧ (f j).1.1.2.val = cellVertex j.val at hj
      rw [← min_edge_vertices i.val, ← min_edge_vertices j.val, ← hi.1, ← hi.2,
        ← hj.1, ← hj.2, h]
    · intro e
      obtain ⟨i, hi, hv, hw⟩ := edge_has_index e
      let i' : eligibleEdges J K := ⟨i, (mem_eligibleEdges J K i).mpr hi⟩
      refine ⟨i', Subtype.ext (Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)))⟩
      · exact (eligibleArrow_vertices hi).1.trans hv.symm
      · exact (eligibleArrow_vertices hi).2.trans hw.symm
  exact ((Fintype.card_congr (Equiv.ofBijective f hf)).symm).trans (Fintype.card_coe _)

private theorem card_commonVertices (J K : FiniteInterval (2 * m + 1)) :
    Fintype.card (intervalCommonVertices J K) = right J K - left J K := by
  let f : intervalCommonVertices J K → Finset.Ico (left J K) (right J K) :=
    fun v => ⟨v.val.val, Finset.mem_Ico.mpr
      ⟨max_le v.property.1.1 v.property.2.1, lt_min v.property.1.2 v.property.2.2⟩⟩
  have hf : Function.Bijective f := by
    refine ⟨fun i j h => Subtype.ext (Fin.ext (congrArg Subtype.val h)), ?_⟩
    intro i
    obtain ⟨hl, hr⟩ := Finset.mem_Ico.mp i.property
    have hJ := J.death_le_size
    change max J.birth K.birth ≤ i.val at hl
    change i.val < min J.death K.death at hr
    let v : Fin (2 * m + 1) := ⟨i.val, by omega⟩
    have hv : J.alive v ∧ K.alive v := by
      change (J.birth ≤ i.val ∧ i.val < J.death) ∧ (K.birth ≤ i.val ∧ i.val < K.death)
      omega
    exact ⟨⟨v, hv⟩, rfl⟩
  rw [Fintype.card_congr (Equiv.ofBijective f hf), Fintype.card_coe, Nat.card_Ico]

private theorem eligible_bounds {J K : FiniteInterval (2 * m + 1)} {i : ℕ}
    (h : eligible J K i) : left J K ≤ i + 1 ∧ i < right J K := by
  unfold eligible pointVertex cellVertex at h
  unfold left right
  split_ifs at h <;> omega

private theorem overlap_edge {J K : FiniteInterval (2 * m + 1)} {i : ℕ}
    (hl : left J K ≤ i) (hr : i + 1 < right J K) : eligible J K i := by
  unfold left right at *
  have hJ := J.death_le_size
  unfold eligible pointVertex cellVertex
  split_ifs <;> omega

private def leftBoundary (J K : FiniteInterval (2 * m + 1)) : Prop :=
  0 < left J K ∧ eligible J K (left J K - 1)

private instance (J K : FiniteInterval (2 * m + 1)) : Decidable (leftBoundary J K) := by
  unfold leftBoundary
  infer_instance

private theorem card_eligibleEdges_overlap (J K : FiniteInterval (2 * m + 1))
    (h : left J K < right J K) :
    (eligibleEdges J K).card = right J K - left J K - 1 +
      (if leftBoundary J K then 1 else 0) +
      (if eligible J K (right J K - 1) then 1 else 0) := by
  let inner := Finset.Ico (left J K) (right J K - 1)
  let lo : Finset ℕ := if leftBoundary J K then {left J K - 1} else ∅
  let hi : Finset ℕ := if eligible J K (right J K - 1) then {right J K - 1} else ∅
  have hlo (i : ℕ) : i ∈ lo ↔ leftBoundary J K ∧ i = left J K - 1 := by
    by_cases hb : leftBoundary J K <;> simp [lo, hb]
  have hhi (i : ℕ) : i ∈ hi ↔ eligible J K (right J K - 1) ∧ i = right J K - 1 := by
    by_cases hb : eligible J K (right J K - 1) <;> simp [hi, hb]
  have heq : eligibleEdges J K = (inner ∪ lo) ∪ hi := by
    ext i
    simp only [mem_eligibleEdges, Finset.mem_union, hlo, hhi, inner, Finset.mem_Ico]
    constructor
    · intro he
      obtain ⟨hl, hr⟩ := eligible_bounds he
      by_cases hl' : left J K ≤ i
      · by_cases hr' : i < right J K - 1
        · exact Or.inl (Or.inl ⟨hl', hr'⟩)
        · have hi' : i = right J K - 1 := by omega
          exact Or.inr ⟨hi' ▸ he, hi'⟩
      · have hi' : i = left J K - 1 := by omega
        exact Or.inl (Or.inr ⟨⟨by omega, hi' ▸ he⟩, hi'⟩)
    · rintro ((⟨hl, hr⟩ | ⟨hb, rfl⟩) | ⟨hb, rfl⟩)
      · exact overlap_edge hl (by omega)
      · exact hb.2
      · exact hb
  have hdisj₁ : Disjoint inner lo := by
    refine Finset.disjoint_left.mpr fun i hi' hl' => ?_
    obtain ⟨⟨hl, _⟩, he⟩ := (hlo i).mp hl'
    have hb := (Finset.mem_Ico.mp hi').1
    omega
  have hdisj₂ : Disjoint (inner ∪ lo) hi := by
    refine Finset.disjoint_left.mpr fun i hi' hh => ?_
    have he := ((hhi i).mp hh).2
    rcases Finset.mem_union.mp hi' with hi' | hl'
    · have hb := (Finset.mem_Ico.mp hi').2
      omega
    · obtain ⟨⟨hl, _⟩, hb⟩ := (hlo i).mp hl'
      omega
  rw [heq, Finset.card_union_of_disjoint hdisj₂, Finset.card_union_of_disjoint hdisj₁]
  have hinner : inner.card = right J K - left J K - 1 := by
    dsimp [inner]
    rw [Nat.card_Ico]
    omega
  have hlo' : lo.card = if leftBoundary J K then 1 else 0 := by
    by_cases hb : leftBoundary J K <;> simp [lo, hb]
  have hhi' : hi.card = if eligible J K (right J K - 1) then 1 else 0 := by
    by_cases hb : eligible J K (right J K - 1) <;> simp [hi, hb]
  rw [hinner, hlo', hhi']


private theorem card_eligibleEdges_disjoint (J K : FiniteInterval (2 * m + 1))
    (h : ¬ left J K < right J K) :
    (eligibleEdges J K).card = if eligible J K (right J K - 1) then 1 else 0 := by
  have heq : eligibleEdges J K =
      if eligible J K (right J K - 1) then {right J K - 1} else ∅ := by
    ext i
    by_cases hr : eligible J K (right J K - 1)
    · simp only [ite_eq_left hr, Finset.mem_singleton, mem_eligibleEdges]
      refine ⟨fun hi => ?_, fun hi => hi.symm ▸ hr⟩
      obtain ⟨hl, hh⟩ := eligible_bounds hi
      omega
    · simp only [ite_eq_right hr, Finset.notMem_empty, iff_false, mem_eligibleEdges]
      intro hi
      obtain ⟨hl, hh⟩ := eligible_bounds hi
      have he : i = right J K - 1 := by omega
      exact hr (he ▸ hi)
  rw [heq]
  split_ifs <;> simp

private def extOneOnPath (J K : FiniteInterval (2 * m + 1)) : Prop :=
  if left J K < right J K then leftBoundary J K ∧ eligible J K (right J K - 1)
  else eligible J K (right J K - 1)

private instance (J K : FiniteInterval (2 * m + 1)) : Decidable (extOneOnPath J K) := by
  unfold extOneOnPath
  infer_instance

variable {k : Type} [Field k]

private theorem common_vertex_bounds {J K : FiniteInterval (2 * m + 1)}
    (v : Fin (2 * m + 1)) :
    J.alive v ∧ K.alive v ↔ left J K ≤ v.val ∧ v.val < right J K := by
  simp only [FiniteInterval.alive, left, right, max_le_iff, lt_min_iff]
  tauto

private def padded {J K : FiniteInterval (2 * m + 1)}
    (f : intervalCommonVertices J K → k) (i : ℕ) : k :=
  if h : left J K ≤ i ∧ i < right J K then
    let v : Fin (2 * m + 1) := ⟨i, h.2.trans_le ((min_le_left _ _).trans J.death_le_size)⟩
    f ⟨v, (common_vertex_bounds v).mpr h⟩
  else 0

private theorem padded_at {J K : FiniteInterval (2 * m + 1)}
    (f : intervalCommonVertices J K → k) (v : Fin (2 * m + 1)) :
    padded f v.val = if h : J.alive v ∧ K.alive v then f ⟨v, h⟩ else 0 := by
  by_cases hv : J.alive v ∧ K.alive v
  · simp [padded, hv, (common_vertex_bounds v).mp hv]
  · have h' : ¬ (left J K ≤ v.val ∧ v.val < right J K) :=
      fun h => hv ((common_vertex_bounds v).mpr h)
    rw [padded, dite_eq_right h', dite_eq_right hv]

private theorem padded_step {J K : FiniteInterval (2 * m + 1)}
    {f : intervalCommonVertices J K → k} (hz : intervalExtDifferential k J K f = 0)
    {i : ℕ} (hi : eligible J K i) : padded f i = padded f (i + 1) := by
  let a := eligibleArrow hi
  have h := congrFun hz a
  change intervalExtDifferential k J K f a = 0 at h
  rw [intervalExtDifferential_apply, ← padded_at f a.1.1.1, ← padded_at f a.1.1.2,
    (eligibleArrow_vertices hi).1, (eligibleArrow_vertices hi).2, sub_eq_zero] at h
  unfold pointVertex cellVertex at h
  split_ifs at h <;> first | exact h | exact h.symm

private theorem differential_injective_of_boundary {J K : FiniteInterval (2 * m + 1)}
    (h : left J K < right J K)
    (hb : leftBoundary J K ∨ eligible J K (right J K - 1)) :
    Function.Injective (intervalExtDifferential k J K) := by
  apply (injective_iff_map_eq_zero (intervalExtDifferential k J K)).mpr
  intro f hf
  have hconst (i : ℕ) (hl : left J K ≤ i) (hr : i < right J K) :
      padded f (left J K) = padded f i := by
    induction i, hl using Nat.le_induction with
    | base => rfl
    | succ i hi ih =>
      exact (ih (by omega)).trans (padded_step hf (overlap_edge hi hr))
  have hl : padded f (left J K) = 0 := by
    rcases hb with ⟨hl', hel⟩ | her
    · have hs := padded_step hf hel
      rw [show left J K - 1 + 1 = left J K by omega] at hs
      have h0 : ¬ (left J K ≤ left J K - 1 ∧ left J K - 1 < right J K) := by omega
      simpa only [padded, dite_eq_right h0] using hs.symm
    · have hs := padded_step hf her
      rw [show right J K - 1 + 1 = right J K by omega] at hs
      have h0 : padded f (right J K) = 0 := by simp [padded]
      exact (hconst (right J K - 1) (by omega) (by omega)).trans (hs.trans h0)
  funext v
  obtain ⟨hv₁, hv₂⟩ := (common_vertex_bounds v.val).mp v.property
  have hv := padded_at f v.val
  rw [dite_eq_left v.property] at hv
  exact hv.symm.trans ((hconst v.val.val hv₁ hv₂).symm.trans hl)

end Path

section Dimension

variable {k : Type} [Field k] {m : ℕ} {p : Fin m → ℝ}

attribute [local instance] hasExt_sheaf_realLine

local notation "ISh[" hp "," J "]" => Functor.obj (extension k hp) (interval _ J)

private theorem finrank_intervalExtOne_eq_of_injective
    (hp : StrictMono p) (J K : FiniteInterval (2 * m + 1))
    (hinj : Function.Injective (intervalExtDifferential k J K)) :
    Module.finrank k (Ext ISh[hp,J] ISh[hp,K] 1) +
      Fintype.card (intervalCommonVertices J K) = (eligibleEdges J K).card := by
  let d := intervalExtDifferential k J K
  have hquot := (LinearMap.range d).finrank_quotient_add_finrank
  rw [(intervalExtOneEquiv k hp J K).finrank_eq, LinearMap.finrank_range_of_inj hinj,
    Module.finrank_pi, Module.finrank_pi, card_extArrows] at hquot
  exact hquot

private theorem finrank_intervalExtOne_path (hp : StrictMono p)
    (J K : FiniteInterval (2 * m + 1))
    (hh : Module.finrank k (ISh[hp,J] ⟶ ISh[hp,K]) ≤ 1) :
    Module.finrank k (Ext ISh[hp,J] ISh[hp,K] 1) = if extOneOnPath J K then 1 else 0 := by
  by_cases h : left J K < right J K
  · have hc := card_eligibleEdges_overlap J K h
    have hv := card_commonVertices J K
    have hbound (hb : leftBoundary J K ∨ eligible J K (right J K - 1)) :=
      finrank_intervalExtOne_eq_of_injective (k := k) hp J K
        (differential_injective_of_boundary h hb)
    have hsum := finrank_intervalExtOne_add_card k hp J K
    rw [hv, card_extArrows, hc] at hsum
    simp only [extOneOnPath, ite_eq_left h]
    by_cases hl : leftBoundary J K <;> by_cases hr : eligible J K (right J K - 1)
    · have hb := hbound (Or.inl hl)
      rw [hv, hc] at hb
      simp only [hl, hr, and_self, ite_true] at hb ⊢
      omega
    · have hb := hbound (Or.inl hl)
      rw [hv, hc] at hb
      simp only [hl, hr, and_false, ite_true, ite_false] at hb ⊢
      omega
    · have hb := hbound (Or.inr hr)
      rw [hv, hc] at hb
      simp only [hl, hr, false_and, ite_true, ite_false] at hb ⊢
      omega
    · simp only [hl, hr, false_and, ite_false] at hsum ⊢
      omega
  · have hc := card_eligibleEdges_disjoint J K h
    have hv : Fintype.card (intervalCommonVertices J K) = 0 :=
      (card_commonVertices J K).trans (by omega)
    have : IsEmpty (intervalCommonVertices J K) := (Fintype.card_eq_zero_iff).mp hv
    have he := finrank_intervalExtOne_eq_of_injective (k := k) hp J K
      (fun _ _ _ => Subsingleton.elim _ _)
    rw [hv, add_zero, hc] at he
    simpa only [extOneOnPath, ite_eq_right h] using he

end Dimension


section EndpointGrid

private def IntervalEndpoints.finiteBreakpoints : IntervalEndpoints → Finset ℝ
  | .icc a b _ | .ico a b _ | .ioc a b _ | .ioo a b _ => {a, b}
  | .ici a | .iic a | .ioi a | .iio a => {a}
  | .univ => ∅

private def breakpointIndex (S : Finset ℝ) {x : ℝ} (hx : x ∈ S) : Fin S.card :=
  (S.orderIsoOfFin rfl).symm ⟨x, hx⟩

private theorem sortedBreakpoints_index (S : Finset ℝ) {x : ℝ} (hx : x ∈ S) :
    sortedBreakpoints S (breakpointIndex S hx) = x := by
  change ((S.orderIsoOfFin rfl) ((S.orderIsoOfFin rfl).symm ⟨x, hx⟩)).val = x
  rw [OrderIso.apply_symm_apply]

private theorem breakpointIndex_le (S : Finset ℝ) {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S)
    (h : x ≤ y) : (breakpointIndex S hx).val ≤ (breakpointIndex S hy).val :=
  (S.orderIsoOfFin rfl).symm.monotone (show (⟨x, hx⟩ : S) ≤ ⟨y, hy⟩ from h)

private theorem breakpointIndex_lt (S : Finset ℝ) {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S)
    (h : x < y) : (breakpointIndex S hx).val < (breakpointIndex S hy).val :=
  (S.orderIsoOfFin rfl).symm.strictMono (show (⟨x, hx⟩ : S) < ⟨y, hy⟩ from h)

private def IntervalEndpoints.onGrid (E : IntervalEndpoints) (S : Finset ℝ)
    (hS : E.finiteBreakpoints ⊆ S) :
    {J : FiniteInterval (2 * S.card + 1) // intervalSet (sortedBreakpoints S) J = E.support} := by
  have hs := strictMono_sortedBreakpoints S
  cases E with
  | icc a b hab =>
    have ha : a ∈ S := hS (by simp [IntervalEndpoints.finiteBreakpoints])
    have hb : b ∈ S := hS (by simp [IntervalEndpoints.finiteBreakpoints])
    let i := breakpointIndex S ha
    let j := breakpointIndex S hb
    have hij : i.val ≤ j.val := breakpointIndex_le S ha hb hab
    have hj := j.isLt
    let J : FiniteInterval (2 * S.card + 1) :=
      ⟨2 * i.val + 1, 2 * j.val + 2, by omega, by omega⟩
    refine ⟨J, ?_⟩
    rw [intervalSet_eq_Icc hs (i := i) (j := j) rfl rfl]
    simp [i, j, sortedBreakpoints_index, IntervalEndpoints.support]
  | ico a b hab =>
    have ha : a ∈ S := hS (by simp [IntervalEndpoints.finiteBreakpoints])
    have hb : b ∈ S := hS (by simp [IntervalEndpoints.finiteBreakpoints])
    let i := breakpointIndex S ha
    let j := breakpointIndex S hb
    have hij : i.val < j.val := breakpointIndex_lt S ha hb hab
    have hj := j.isLt
    let J : FiniteInterval (2 * S.card + 1) :=
      ⟨2 * i.val + 1, 2 * j.val + 1, by omega, by omega⟩
    refine ⟨J, ?_⟩
    rw [intervalSet_eq_Ico hs (i := i) (j := j) rfl rfl]
    simp [i, j, sortedBreakpoints_index, IntervalEndpoints.support]
  | ioc a b hab =>
    have ha : a ∈ S := hS (by simp [IntervalEndpoints.finiteBreakpoints])
    have hb : b ∈ S := hS (by simp [IntervalEndpoints.finiteBreakpoints])
    let i := breakpointIndex S ha
    let j := breakpointIndex S hb
    have hij : i.val < j.val := breakpointIndex_lt S ha hb hab
    have hj := j.isLt
    let J : FiniteInterval (2 * S.card + 1) :=
      ⟨2 * i.val + 2, 2 * j.val + 2, by omega, by omega⟩
    refine ⟨J, ?_⟩
    rw [intervalSet_eq_Ioc hs (i := i) (j := j) rfl rfl]
    simp [i, j, sortedBreakpoints_index, IntervalEndpoints.support]
  | ioo a b hab =>
    have ha : a ∈ S := hS (by simp [IntervalEndpoints.finiteBreakpoints])
    have hb : b ∈ S := hS (by simp [IntervalEndpoints.finiteBreakpoints])
    let i := breakpointIndex S ha
    let j := breakpointIndex S hb
    have hij : i.val < j.val := breakpointIndex_lt S ha hb hab
    have hj := j.isLt
    let J : FiniteInterval (2 * S.card + 1) :=
      ⟨2 * i.val + 2, 2 * j.val + 1, by omega, by omega⟩
    refine ⟨J, ?_⟩
    rw [intervalSet_eq_Ioo hs (i := i) (j := j) rfl rfl]
    simp [i, j, sortedBreakpoints_index, IntervalEndpoints.support]
  | ici a =>
    have ha : a ∈ S := hS (by simp [IntervalEndpoints.finiteBreakpoints])
    let i := breakpointIndex S ha
    have hi := i.isLt
    let J : FiniteInterval (2 * S.card + 1) := ⟨2 * i.val + 1, 2 * S.card + 1, by omega, le_rfl⟩
    refine ⟨J, ?_⟩
    rw [intervalSet_eq_Ici hs (i := i) rfl rfl]
    simp [i, sortedBreakpoints_index, IntervalEndpoints.support]
  | iic b =>
    have hb : b ∈ S := hS (by simp [IntervalEndpoints.finiteBreakpoints])
    let j := breakpointIndex S hb
    have hj := j.isLt
    let J : FiniteInterval (2 * S.card + 1) := ⟨0, 2 * j.val + 2, by omega, by omega⟩
    refine ⟨J, ?_⟩
    rw [intervalSet_eq_Iic hs (j := j) rfl rfl]
    simp [j, sortedBreakpoints_index, IntervalEndpoints.support]
  | ioi a =>
    have ha : a ∈ S := hS (by simp [IntervalEndpoints.finiteBreakpoints])
    let i := breakpointIndex S ha
    have hi := i.isLt
    let J : FiniteInterval (2 * S.card + 1) := ⟨2 * i.val + 2, 2 * S.card + 1, by omega, le_rfl⟩
    refine ⟨J, ?_⟩
    rw [intervalSet_eq_Ioi hs (i := i) rfl rfl]
    simp [i, sortedBreakpoints_index, IntervalEndpoints.support]
  | iio b =>
    have hb : b ∈ S := hS (by simp [IntervalEndpoints.finiteBreakpoints])
    let j := breakpointIndex S hb
    have hj := j.isLt
    let J : FiniteInterval (2 * S.card + 1) := ⟨0, 2 * j.val + 1, by omega, by omega⟩
    refine ⟨J, ?_⟩
    rw [intervalSet_eq_Iio hs (j := j) rfl rfl]
    simp [j, sortedBreakpoints_index, IntervalEndpoints.support]
  | univ =>
    let J : FiniteInterval (2 * S.card + 1) := ⟨0, 2 * S.card + 1, by omega, le_rfl⟩
    exact ⟨J, intervalSet_eq_univ hs rfl rfl⟩

/-- On the sorted union of finite endpoints, the two endpoint labels admit a first extension
if the common vertex path has eligible arrows at both boundaries. With disjoint supports,
the single possible arrow must join a source point to an adjacent target cell. -/
def IntervalEndpoints.extOneAllowed (E F : IntervalEndpoints) : Prop :=
  let S := E.finiteBreakpoints ∪ F.finiteBreakpoints
  extOneOnPath (E.onGrid S Finset.subset_union_left).val (F.onGrid S Finset.subset_union_right).val

instance IntervalEndpoints.decidableExtOneAllowed (E F : IntervalEndpoints) :
    Decidable (E.extOneAllowed F) := by
  unfold IntervalEndpoints.extOneAllowed
  infer_instance

private theorem two_mul_mod_two (t : ℕ) : (2 * t) % 2 = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right 2 t)

private theorem two_mul_add_one_not_mod_two (t : ℕ) : ¬ (2 * t + 1) % 2 = 0 := by
  have h : (2 * t + 1) % 2 = 1 := by
    rw [Nat.add_mod, two_mul_mod_two, Nat.zero_add]
  omega

private theorem le_iff_breakpointIndex_val (S : Finset ℝ) {x y : ℝ}
    (hx : x ∈ S) (hy : y ∈ S) :
    x ≤ y ↔ (breakpointIndex S hx).val ≤ (breakpointIndex S hy).val := by
  simp only [breakpointIndex]
  rw [← Fin.le_def, (S.orderIsoOfFin rfl).symm.le_iff_le, Subtype.mk_le_mk]

private theorem lt_iff_breakpointIndex_val (S : Finset ℝ) {x y : ℝ}
    (hx : x ∈ S) (hy : y ∈ S) :
    x < y ↔ (breakpointIndex S hx).val < (breakpointIndex S hy).val := by
  simp only [breakpointIndex]
  rw [← Fin.lt_def, (S.orderIsoOfFin rfl).symm.lt_iff_lt, Subtype.mk_lt_mk]

private theorem finiteInterval_eq_of_birth_death {N : ℕ} {J K : FiniteInterval N}
    (hb : J.birth = K.birth) (hd : J.death = K.death) : J = K := by
  cases J
  cases K
  subst hb
  subst hd
  rfl

private theorem finiteInterval_eq_of_intervalSet {m : ℕ} {p : Fin m → ℝ}
    (hp : StrictMono p) {J K : FiniteInterval (2 * m + 1)}
    (h : intervalSet p J = intervalSet p K) : J = K := by
  have halive (v : Fin (2 * m + 1)) : J.alive v ↔ K.alive v := by
    obtain ⟨x, hx⟩ := stratum_nonempty hp v
    have hJ : x ∈ intervalSet p J ↔ J.alive v := mem_intervalSet_iff_alive hx
    have hK : x ∈ intervalSet p K ↔ K.alive v := mem_intervalSet_iff_alive hx
    rw [h] at hJ
    exact hJ.symm.trans hK
  have hb : J.birth = K.birth := by
    have hbd := J.birth_lt_death
    have hds := J.death_le_size
    have hJv : J.alive ⟨J.birth, by omega⟩ := ⟨le_rfl, hbd⟩
    have hKv : K.birth ≤ J.birth := ((halive _).mp hJv).1
    have hbdK := K.birth_lt_death
    have hdsK := K.death_le_size
    have hJv' : J.birth ≤ K.birth :=
      ((halive _).mpr ⟨le_rfl, hbdK⟩ : J.alive ⟨K.birth, by omega⟩).1
    exact le_antisymm hJv' hKv
  have hd : J.death = K.death := by
    have hbd := J.birth_lt_death
    have hds := J.death_le_size
    let vJ : Fin (2 * m + 1) := ⟨J.death - 1, by omega⟩
    have hvJ : (vJ : ℕ) = J.death - 1 := rfl
    have hJlast : J.alive vJ := by
      unfold FiniteInterval.alive
      rw [hvJ]
      exact ⟨by omega, by omega⟩
    have h1 : J.death ≤ K.death := by
      have hlt : (vJ : ℕ) < K.death := ((halive vJ).mp hJlast).2
      rw [hvJ] at hlt
      omega
    have hbdK := K.birth_lt_death
    have hdsK := K.death_le_size
    let vK : Fin (2 * m + 1) := ⟨K.death - 1, by omega⟩
    have hvK : (vK : ℕ) = K.death - 1 := rfl
    have hKlast : K.alive vK := by
      unfold FiniteInterval.alive
      rw [hvK]
      exact ⟨by omega, by omega⟩
    have h2 : K.death ≤ J.death := by
      have hlt : (vK : ℕ) < J.death := ((halive vK).mpr hKlast).2
      rw [hvK] at hlt
      omega
    omega
  exact finiteInterval_eq_of_birth_death hb hd

private theorem birth_death_Icc {m : ℕ} {p : Fin m → ℝ} (hp : StrictMono p)
    (J : FiniteInterval (2 * m + 1)) {i j : Fin m} (hij : i.val ≤ j.val)
    (hJ : intervalSet p J = Set.Icc (p i) (p j)) :
    J.birth = 2 * i.val + 1 ∧ J.death = 2 * j.val + 2 := by
  let J0 : FiniteInterval (2 * m + 1) :=
    ⟨2 * i.val + 1, 2 * j.val + 2, by omega, by have := j.isLt; omega⟩
  have h0 := intervalSet_eq_Icc hp (J := J0) (i := i) (j := j) rfl rfl
  have hEq := finiteInterval_eq_of_intervalSet hp (hJ.trans h0.symm)
  rw [hEq]
  exact ⟨rfl, rfl⟩

private theorem birth_death_Ioo {m : ℕ} {p : Fin m → ℝ} (hp : StrictMono p)
    (J : FiniteInterval (2 * m + 1)) {i j : Fin m} (hij : i.val < j.val)
    (hJ : intervalSet p J = Set.Ioo (p i) (p j)) :
    J.birth = 2 * i.val + 2 ∧ J.death = 2 * j.val + 1 := by
  let J0 : FiniteInterval (2 * m + 1) :=
    ⟨2 * i.val + 2, 2 * j.val + 1, by omega, by have := j.isLt; omega⟩
  have h0 := intervalSet_eq_Ioo hp (J := J0) (i := i) (j := j) rfl rfl
  have hEq := finiteInterval_eq_of_intervalSet hp (hJ.trans h0.symm)
  rw [hEq]
  exact ⟨rfl, rfl⟩

private theorem eligible_icc_ioo_even {m A B C D t : ℕ}
    {J K : FiniteInterval (2 * m + 1)}
    (hJb : J.birth = 2 * A + 1) (hJd : J.death = 2 * B + 2)
    (hKb : K.birth = 2 * C + 2) (hKd : K.death = 2 * D + 1) :
    eligible J K (2 * t) ↔
      2 * t < 2 * m ∧ A ≤ t ∧ t ≤ B ∧ C < t ∧ t ≤ D := by
  unfold eligible pointVertex cellVertex
  simp only [if_pos (two_mul_mod_two t), hJb, hJd, hKb, hKd]
  constructor <;> intro h <;> omega

private theorem eligible_icc_ioo_odd {m A B C D t : ℕ}
    {J K : FiniteInterval (2 * m + 1)}
    (hJb : J.birth = 2 * A + 1) (hJd : J.death = 2 * B + 2)
    (hKb : K.birth = 2 * C + 2) (hKd : K.death = 2 * D + 1) :
    eligible J K (2 * t + 1) ↔
      2 * t + 1 < 2 * m ∧ A ≤ t ∧ t ≤ B ∧ C ≤ t ∧ t < D := by
  unfold eligible pointVertex cellVertex
  simp only [if_neg (two_mul_add_one_not_mod_two t), hJb, hJd, hKb, hKd]
  constructor <;> intro h <;> omega

private theorem eligible_icc_icc_even {m A B C D t : ℕ}
    {J K : FiniteInterval (2 * m + 1)}
    (hJb : J.birth = 2 * A + 1) (hJd : J.death = 2 * B + 2)
    (hKb : K.birth = 2 * C + 1) (hKd : K.death = 2 * D + 2) :
    eligible J K (2 * t) ↔
      2 * t < 2 * m ∧ A ≤ t ∧ t ≤ B ∧ C < t ∧ t ≤ D := by
  unfold eligible pointVertex cellVertex
  simp only [if_pos (two_mul_mod_two t), hJb, hJd, hKb, hKd]
  constructor <;> intro h <;> omega

private theorem eligible_icc_icc_odd {m A B C D t : ℕ}
    {J K : FiniteInterval (2 * m + 1)}
    (hJb : J.birth = 2 * A + 1) (hJd : J.death = 2 * B + 2)
    (hKb : K.birth = 2 * C + 1) (hKd : K.death = 2 * D + 2) :
    eligible J K (2 * t + 1) ↔
      2 * t + 1 < 2 * m ∧ A ≤ t ∧ t ≤ B ∧ C ≤ t ∧ t < D := by
  unfold eligible pointVertex cellVertex
  simp only [if_neg (two_mul_add_one_not_mod_two t), hJb, hJd, hKb, hKd]
  constructor <;> intro h <;> omega

private theorem extOneOnPath_of_boundaries {m : ℕ} {J K : FiniteInterval (2 * m + 1)}
    (hl : leftBoundary J K) (hr : eligible J K (right J K - 1)) :
    extOneOnPath J K := by
  by_cases h : left J K < right J K
  · unfold extOneOnPath
    rw [if_pos h]
    exact ⟨hl, hr⟩
  · unfold extOneOnPath
    rw [if_neg h]
    exact hr

private theorem not_extOneOnPath_of_not_right {m : ℕ}
    {J K : FiniteInterval (2 * m + 1)}
    (hr : ¬ eligible J K (right J K - 1)) : ¬ extOneOnPath J K := by
  intro h
  by_cases hc : left J K < right J K
  · unfold extOneOnPath at h
    rw [if_pos hc] at h
    exact hr h.2
  · unfold extOneOnPath at h
    rw [if_neg hc] at h
    exact hr h

private theorem not_extOneOnPath_of_not_left {m : ℕ}
    {J K : FiniteInterval (2 * m + 1)}
    (hlt : left J K < right J K) (hl : ¬ leftBoundary J K) :
    ¬ extOneOnPath J K := by
  intro h
  unfold extOneOnPath at h
  rw [if_pos hlt] at h
  exact hl h.1

private theorem extOneOnPath_icc_ioo {m : ℕ} {J K : FiniteInterval (2 * m + 1)}
    {A B C D : ℕ} (hAB : A ≤ B) (hCD : C < D)
    (hAm : A < m) (hBm : B < m) (hCm : C < m) (hDm : D < m)
    (hJb : J.birth = 2 * A + 1) (hJd : J.death = 2 * B + 2)
    (hKb : K.birth = 2 * C + 2) (hKd : K.death = 2 * D + 1) :
    extOneOnPath J K ↔ A ≤ D ∧ C ≤ B := by
  have hleft : left J K = max (2 * A + 1) (2 * C + 2) := by
    simp [left, hJb, hKb]
  have hright : right J K = min (2 * B + 2) (2 * D + 1) := by
    simp [right, hJd, hKd]
  constructor
  · intro hExt
    refine ⟨?_, ?_⟩
    · by_contra hDA
      have hDlt : D < A := by omega
      have hr : right J K = 2 * D + 1 := by
        rw [hright]
        exact min_eq_right (by omega)
      have hr1 : right J K - 1 = 2 * D := by rw [hr]; omega
      apply not_extOneOnPath_of_not_right (J := J) (K := K) _ hExt
      rw [hr1]
      intro hE
      have hiff := (eligible_icc_ioo_even (t := D) hJb hJd hKb hKd).mp hE
      omega
    · by_contra hBC
      have hBlt : B < C := by omega
      have hr : right J K = 2 * B + 2 := by
        rw [hright]
        exact min_eq_left (by omega)
      have hr1 : right J K - 1 = 2 * B + 1 := by rw [hr]; omega
      apply not_extOneOnPath_of_not_right (J := J) (K := K) _ hExt
      rw [hr1]
      intro hE
      have hiff := (eligible_icc_ioo_odd (t := B) hJb hJd hKb hKd).mp hE
      omega
  · rintro ⟨hAD, hCB⟩
    have hrighte : eligible J K (right J K - 1) := by
      by_cases hBD : B < D
      · have hr : right J K = 2 * B + 2 := by
          rw [hright]
          exact min_eq_left (by omega)
        have hr1 : right J K - 1 = 2 * B + 1 := by rw [hr]; omega
        rw [hr1]
        exact (eligible_icc_ioo_odd (t := B) hJb hJd hKb hKd).mpr (by omega)
      · have hr : right J K = 2 * D + 1 := by
          rw [hright]
          exact min_eq_right (by omega)
        have hr1 : right J K - 1 = 2 * D := by rw [hr]; omega
        rw [hr1]
        exact (eligible_icc_ioo_even (t := D) hJb hJd hKb hKd).mpr (by omega)
    have hleftb : leftBoundary J K := by
      by_cases hAC : A ≤ C
      · have hl : left J K = 2 * C + 2 := by
          rw [hleft]
          exact max_eq_right (by omega)
        have hl1 : left J K - 1 = 2 * C + 1 := by rw [hl]; omega
        refine ⟨?_, ?_⟩
        · rw [hl]; omega
        · rw [hl1]
          exact (eligible_icc_ioo_odd (t := C) hJb hJd hKb hKd).mpr (by omega)
      · have hl : left J K = 2 * A + 1 := by
          rw [hleft]
          exact max_eq_left (by omega)
        have hl1 : left J K - 1 = 2 * A := by rw [hl]; omega
        refine ⟨?_, ?_⟩
        · rw [hl]; omega
        · rw [hl1]
          exact (eligible_icc_ioo_even (t := A) hJb hJd hKb hKd).mpr (by omega)
    exact extOneOnPath_of_boundaries hleftb hrighte

private theorem extOneOnPath_icc_icc {m : ℕ} {J K : FiniteInterval (2 * m + 1)}
    {A B C D : ℕ} (hAB : A ≤ B) (hCD : C ≤ D)
    (hAm : A < m) (hBm : B < m) (hCm : C < m) (hDm : D < m)
    (hJb : J.birth = 2 * A + 1) (hJd : J.death = 2 * B + 2)
    (hKb : K.birth = 2 * C + 1) (hKd : K.death = 2 * D + 2) :
    extOneOnPath J K ↔ C < A ∧ B < D := by
  have hleft : left J K = max (2 * A + 1) (2 * C + 1) := by
    simp [left, hJb, hKb]
  have hright : right J K = min (2 * B + 2) (2 * D + 2) := by
    simp [right, hJd, hKd]
  constructor
  · intro hExt
    refine ⟨?_, ?_⟩
    · by_contra hAC
      have hAle : A ≤ C := by omega
      have hl : left J K = 2 * C + 1 := by
        rw [hleft]
        exact max_eq_right (by omega)
      have hl1 : left J K - 1 = 2 * C := by rw [hl]; omega
      by_cases hBE : B < D
      · by_cases hCB : C ≤ B
        · have hr : right J K = 2 * B + 2 := by
            rw [hright]
            exact min_eq_left (by omega)
          have hlt : left J K < right J K := by rw [hl, hr]; omega
          have hnot : ¬ leftBoundary J K := by
            intro hbnd
            unfold leftBoundary at hbnd
            rw [hl1] at hbnd
            have hiff := (eligible_icc_icc_even (t := C) hJb hJd hKb hKd).mp hbnd.2
            omega
          exact not_extOneOnPath_of_not_left hlt hnot hExt
        · have hr : right J K = 2 * B + 2 := by
            rw [hright]
            exact min_eq_left (by omega)
          have hr1 : right J K - 1 = 2 * B + 1 := by rw [hr]; omega
          apply not_extOneOnPath_of_not_right (J := J) (K := K) _ hExt
          rw [hr1]
          intro hE
          have hiff := (eligible_icc_icc_odd (t := B) hJb hJd hKb hKd).mp hE
          omega
      · have hr : right J K = 2 * D + 2 := by
          rw [hright]
          exact min_eq_right (by omega)
        have hr1 : right J K - 1 = 2 * D + 1 := by rw [hr]; omega
        apply not_extOneOnPath_of_not_right (J := J) (K := K) _ hExt
        rw [hr1]
        intro hE
        have hiff := (eligible_icc_icc_odd (t := D) hJb hJd hKb hKd).mp hE
        omega
    · by_contra hBD
      have hDle : D ≤ B := by omega
      have hr : right J K = 2 * D + 2 := by
        rw [hright]
        exact min_eq_right (by omega)
      have hr1 : right J K - 1 = 2 * D + 1 := by rw [hr]; omega
      apply not_extOneOnPath_of_not_right (J := J) (K := K) _ hExt
      rw [hr1]
      intro hE
      have hiff := (eligible_icc_icc_odd (t := D) hJb hJd hKb hKd).mp hE
      omega
  · rintro ⟨hCA, hBD⟩
    have hr : right J K = 2 * B + 2 := by
      rw [hright]
      exact min_eq_left (by omega)
    have hr1 : right J K - 1 = 2 * B + 1 := by rw [hr]; omega
    have hl : left J K = 2 * A + 1 := by
      rw [hleft]
      exact max_eq_left (by omega)
    have hl1 : left J K - 1 = 2 * A := by rw [hl]; omega
    have hrighte : eligible J K (right J K - 1) := by
      rw [hr1]
      exact (eligible_icc_icc_odd (t := B) hJb hJd hKb hKd).mpr (by omega)
    have hleftb : leftBoundary J K := by
      refine ⟨?_, ?_⟩
      · rw [hl]; omega
      · rw [hl1]
        exact (eligible_icc_icc_even (t := A) hJb hJd hKb hKd).mpr (by omega)
    exact extOneOnPath_of_boundaries hleftb hrighte

end EndpointGrid

/-- A closed interval admits a first extension into an open interval exactly when
the closures meet. -/
theorem extOneAllowed_icc_iff_closures_meet
    {α β c e : ℝ} (hαβ : α ≤ β) (hce : c < e) :
    (IntervalEndpoints.icc α β hαβ).extOneAllowed (.ioo c e hce) ↔
      α ≤ e ∧ c ≤ β := by
  let E := IntervalEndpoints.icc α β hαβ
  let F := IntervalEndpoints.ioo c e hce
  let S := E.finiteBreakpoints ∪ F.finiteBreakpoints
  have ha : α ∈ S :=
    Finset.subset_union_left (by simp [E, IntervalEndpoints.finiteBreakpoints])
  have hb : β ∈ S :=
    Finset.subset_union_left (by simp [E, IntervalEndpoints.finiteBreakpoints])
  have hc : c ∈ S :=
    Finset.subset_union_right (by simp [F, IntervalEndpoints.finiteBreakpoints])
  have he : e ∈ S :=
    Finset.subset_union_right (by simp [F, IntervalEndpoints.finiteBreakpoints])
  let iα : Fin S.card := breakpointIndex S ha
  let iβ : Fin S.card := breakpointIndex S hb
  let ic : Fin S.card := breakpointIndex S hc
  let ie : Fin S.card := breakpointIndex S he
  have hiα : sortedBreakpoints S iα = α := sortedBreakpoints_index S ha
  have hiβ : sortedBreakpoints S iβ = β := sortedBreakpoints_index S hb
  have hic : sortedBreakpoints S ic = c := sortedBreakpoints_index S hc
  have hie : sortedBreakpoints S ie = e := sortedBreakpoints_index S he
  have hαβi : iα.val ≤ iβ.val := (le_iff_breakpointIndex_val S ha hb).mp hαβ
  have hcei : ic.val < ie.val := (lt_iff_breakpointIndex_val S hc he).mp hce
  let hSE : E.finiteBreakpoints ⊆ S := Finset.subset_union_left
  let hSF : F.finiteBreakpoints ⊆ S := Finset.subset_union_right
  let J := (E.onGrid S hSE).val
  let K := (F.onGrid S hSF).val
  have hJ : intervalSet (sortedBreakpoints S) J =
      Set.Icc (sortedBreakpoints S iα) (sortedBreakpoints S iβ) := by
    have hprop := (E.onGrid S hSE).property
    change intervalSet (sortedBreakpoints S) J = E.support at hprop
    simp only [E, IntervalEndpoints.support] at hprop
    rw [← hiα, ← hiβ] at hprop
    exact hprop
  have hK : intervalSet (sortedBreakpoints S) K =
      Set.Ioo (sortedBreakpoints S ic) (sortedBreakpoints S ie) := by
    have hprop := (F.onGrid S hSF).property
    change intervalSet (sortedBreakpoints S) K = F.support at hprop
    simp only [F, IntervalEndpoints.support] at hprop
    rw [← hic, ← hie] at hprop
    exact hprop
  obtain ⟨hJb, hJd⟩ :=
    birth_death_Icc (strictMono_sortedBreakpoints S) J hαβi hJ
  obtain ⟨hKb, hKd⟩ :=
    birth_death_Ioo (strictMono_sortedBreakpoints S) K hcei hK
  have hpath : E.extOneAllowed F ↔ extOneOnPath J K := by
    unfold IntervalEndpoints.extOneAllowed
    rfl
  rw [hpath]
  rw [extOneOnPath_icc_ioo hαβi hcei iα.isLt iβ.isLt ic.isLt ie.isLt
    hJb hJd hKb hKd]
  rw [le_iff_breakpointIndex_val S ha he, le_iff_breakpointIndex_val S hc hb]

/-- A closed interval admits a first extension into a closed interval exactly when
the source lies in the interior of the target. -/
theorem extOneAllowed_icc_iff_subset_interior
    {α β c e : ℝ} (hαβ : α ≤ β) (hce : c ≤ e) :
    (IntervalEndpoints.icc α β hαβ).extOneAllowed (.icc c e hce) ↔
      c < α ∧ β < e := by
  let E := IntervalEndpoints.icc α β hαβ
  let F := IntervalEndpoints.icc c e hce
  let S := E.finiteBreakpoints ∪ F.finiteBreakpoints
  have ha : α ∈ S :=
    Finset.subset_union_left (by simp [E, IntervalEndpoints.finiteBreakpoints])
  have hb : β ∈ S :=
    Finset.subset_union_left (by simp [E, IntervalEndpoints.finiteBreakpoints])
  have hc : c ∈ S :=
    Finset.subset_union_right (by simp [F, IntervalEndpoints.finiteBreakpoints])
  have he : e ∈ S :=
    Finset.subset_union_right (by simp [F, IntervalEndpoints.finiteBreakpoints])
  let iα : Fin S.card := breakpointIndex S ha
  let iβ : Fin S.card := breakpointIndex S hb
  let ic : Fin S.card := breakpointIndex S hc
  let ie : Fin S.card := breakpointIndex S he
  have hiα : sortedBreakpoints S iα = α := sortedBreakpoints_index S ha
  have hiβ : sortedBreakpoints S iβ = β := sortedBreakpoints_index S hb
  have hic : sortedBreakpoints S ic = c := sortedBreakpoints_index S hc
  have hie : sortedBreakpoints S ie = e := sortedBreakpoints_index S he
  have hαβi : iα.val ≤ iβ.val := (le_iff_breakpointIndex_val S ha hb).mp hαβ
  have hcei : ic.val ≤ ie.val := (le_iff_breakpointIndex_val S hc he).mp hce
  let hSE : E.finiteBreakpoints ⊆ S := Finset.subset_union_left
  let hSF : F.finiteBreakpoints ⊆ S := Finset.subset_union_right
  let J := (E.onGrid S hSE).val
  let K := (F.onGrid S hSF).val
  have hJ : intervalSet (sortedBreakpoints S) J =
      Set.Icc (sortedBreakpoints S iα) (sortedBreakpoints S iβ) := by
    have hprop := (E.onGrid S hSE).property
    change intervalSet (sortedBreakpoints S) J = E.support at hprop
    simp only [E, IntervalEndpoints.support] at hprop
    rw [← hiα, ← hiβ] at hprop
    exact hprop
  have hK : intervalSet (sortedBreakpoints S) K =
      Set.Icc (sortedBreakpoints S ic) (sortedBreakpoints S ie) := by
    have hprop := (F.onGrid S hSF).property
    change intervalSet (sortedBreakpoints S) K = F.support at hprop
    simp only [F, IntervalEndpoints.support] at hprop
    rw [← hic, ← hie] at hprop
    exact hprop
  obtain ⟨hJb, hJd⟩ :=
    birth_death_Icc (strictMono_sortedBreakpoints S) J hαβi hJ
  obtain ⟨hKb, hKd⟩ :=
    birth_death_Icc (strictMono_sortedBreakpoints S) K hcei hK
  have hpath : E.extOneAllowed F ↔ extOneOnPath J K := by
    unfold IntervalEndpoints.extOneAllowed
    rfl
  rw [hpath]
  rw [extOneOnPath_icc_icc hαβi hcei iα.isLt iβ.isLt ic.isLt ie.isLt
    hJb hJd hKb hKd]
  rw [lt_iff_breakpointIndex_val S hc ha, lt_iff_breakpointIndex_val S hb he]

section RealIntervals

variable {k : Type} [Field k] {m n : ℕ} {p : Fin m → ℝ} {q : Fin n → ℝ}

attribute [local instance] hasExt_sheaf_realLine

local notation "Sh" => realLine.Sheaf (ModuleCat k)
local notation "ISh[" hp "," J "]" => Functor.obj (extension k hp) (interval _ J)

private def extLinearCongr (i : ℕ) {A A' B B' : Sh} (a : A ≅ A') (b : B ≅ B') :
    Ext A B i ≃ₗ[k] Ext A' B' i :=
  ((((linearExtFunctor k (C := Sh) i).mapIso a.op.symm).app B) ≪≫
    (linearExtFunctorObj k A' i).mapIso b).toLinearEquiv

/-- The first extension group has dimension one exactly when the endpoint test holds.
Both sheaves may be presented on arbitrary breakpoint grids. -/
theorem IntervalEndpoints.finrank_intervalExtOne (E F : IntervalEndpoints)
    (hp : StrictMono p) (hq : StrictMono q)
    {J : FiniteInterval (2 * m + 1)} {K : FiniteInterval (2 * n + 1)}
    (hJ : intervalSet p J = E.support) (hK : intervalSet q K = F.support) :
    Module.finrank k (Ext ISh[hp,J] ISh[hq,K] 1) = if E.extOneAllowed F then 1 else 0 := by
  let S := E.finiteBreakpoints ∪ F.finiteBreakpoints
  let hs := strictMono_sortedBreakpoints S
  let J' := E.onGrid S Finset.subset_union_left
  let K' := F.onGrid S Finset.subset_union_right
  obtain ⟨a⟩ := nonempty_iso_intervalSheaf_of_intervalSet_eq k hp hs (hJ.trans J'.property.symm)
  obtain ⟨b⟩ := nonempty_iso_intervalSheaf_of_intervalSet_eq k hq hs (hK.trans K'.property.symm)
  have hh := E.finrank_intervalSheaf_hom (k := k) F hs hs J'.property K'.property
  have hle : Module.finrank k (ISh[hs,J'.val] ⟶ ISh[hs,K'.val]) ≤ 1 := by
    rw [hh]
    split_ifs <;> decide
  exact (extLinearCongr 1 a b).finrank_eq.trans (finrank_intervalExtOne_path hs _ _ hle)

variable [HasDerivedCategory (realLine.Sheaf (ModuleCat.{0} k))]

/-- The endpoint test gives the dimension of raw derived morphisms when the source
cohomological degree is one above the target degree. -/
theorem IntervalEndpoints.finrank_gradedInterval_hom_adjacent (E F : IntervalEndpoints)
    (hp : StrictMono p) (hq : StrictMono q) (J : GradedInterval m) (K : GradedInterval n)
    (h : J.degree = K.degree + 1)
    (hJ : intervalSet p J.interval = E.support) (hK : intervalSet q K.interval = F.support) :
    Module.finrank k (J.obj k hp ⟶ K.obj k hq) = if E.extOneAllowed F then 1 else 0 :=
  (singleHomExtLinearEquiv k ISh[hp,J.interval] ISh[hq,K.interval]
      J.degree K.degree 1 (by omega)).finrank_eq.trans
    (E.finrank_intervalExtOne F hp hq hJ hK)

end RealIntervals

end TDA.Sheaf.BandConvolution
