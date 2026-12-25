import TDA.Simplicial.Localization.Lift

set_option autoImplicit false

/-!
# Fixtures for the unit-edge lift

The complex `fan` on `Fin 7` has the triangles `{0, 1, 2}`, `{0, 2, 3}`, `{0, 2, 4}`, which
share the edge `{0, 2}`, and the standalone edge `{5, 6}`. The plan `fanPlan` gives `{0, 2}`
weight `2`, every other edge weight `1`, and depth `2`; every perimeter has length `4`.

* The first perimeter lists the segments of `{0, 2}` in the order `(1, 0)`, the second in the
  order `(0, 1)` (`fan_segment_orders`); each segment lies in three triangles
  (`fan_multiplicity`).
* Lifting the selection of the first two old triangles gives coefficient `0` on both segments of
  `{0, 2}`, and lifting all three gives `1` (`fan_two_cancel`, `fan_three_odd`).
* In the arbitrary fine filling that selects only the outer triangle `(0, 3)` of the first
  collar, the wraparound diagonal `(0, 3)` and the radial edge `(0, 0)` have coefficient `1`
  (`fan_outer_wraparound`).
* The filling by cap `0` of the first collar has boundary on exactly three edges: the last-ring
  edge `0` and the spokes `0` and `1` (`fan_cap_values`, `fan_cap_cost`); the standalone edge
  lies in no triangle and its segment gets coefficient `0` from every fine filling
  (`fan_standalone`).
* `lift_cost` gives `4` on the boundary of the first old triangle (`fan_lift_cost`) and `0` on
  the empty complex on `Fin 0` (`empty_lift_cost`).
* On the down-closure of the edge `{1, 2}` on `Fin 3` the label `0` is unused:
  `oldVertex unusedPlan 0` is not a vertex of the subdivision, lies in none of its edges (the
  segment of `{1, 2}` is one), and the incidence sum of every lifted chain at it is `0`
  (`unused_vertex`).
-/

open TDA.Simplicial TDA.Simplicial.Localization
open TDA.Simplicial.Patch (cycNext cycNext_val cycNext_ne)

namespace TDA.Simplicial.InternalLiftFixtures

/-! ### Sums over the faces of a fixture complex -/

private theorem sum_faces {M : Type*} [AddCommMonoid M] {n d : ℕ} (C : FiniteComplex n)
    {inst : Fintype (Face C.toPre d)} (g : Finset (Fin n) → M) :
    ∑ e : Face C.toPre d, g e.1 = ∑ s ∈ C.faces with s.card = d + 1, g s :=
  (Finset.sum_subtype _ (fun s => by rw [Finset.mem_filter, FiniteComplex.mem_toPre]) g).symm

/-! ### The complex and the plan -/

/-- The faces of `fan`. -/
def fanFaces : Finset (Finset (Fin 7)) :=
  {{0}, {1}, {2}, {3}, {4}, {5}, {6}, {0, 1}, {0, 2}, {1, 2}, {0, 3}, {2, 3}, {0, 4}, {2, 4},
    {5, 6}, {0, 1, 2}, {0, 2, 3}, {0, 2, 4}}

set_option maxRecDepth 10000 in
private theorem fanFaces_closed :
    ∀ s ∈ fanFaces, ∀ u ∈ s.powerset, u.Nonempty → u ∈ fanFaces := by
  decide

set_option maxRecDepth 10000 in
private theorem fanFaces_nonempty : ∀ s ∈ fanFaces, s.Nonempty := by
  decide

set_option maxRecDepth 10000 in
private theorem fanFaces_dim : ∀ s ∈ fanFaces, s.card ≤ 3 := by
  decide

/-- Three triangles around the shared edge `{0, 2}` and the standalone edge `{5, 6}`. -/
def fan : FiniteComplex 7 where
  faces := fanFaces
  nonempty := fanFaces_nonempty
  downClosed := fun hs hu hus => fanFaces_closed _ hs _ (Finset.mem_powerset.mpr hus) hu

/-- Weight `2` on `{0, 2}`, `1` on the other edges, depth `2`. -/
def fanPlan : Plan 7 where
  base := fan
  dim := fanFaces_dim
  weight e := if e.1 = {0, 2} then 2 else 1
  positive e := by by_cases h : e.1 = ({0, 2} : Finset (Fin 7)) <;> simp [h]
  depth := 2
  depth_pos := by omega

/-- The triangle `{0, 1, 2}`. -/
def t012 : Face fanPlan.base.toPre 2 := ⟨{0, 1, 2}, by decide, by decide⟩

/-- The triangle `{0, 2, 3}`. -/
def t023 : Face fanPlan.base.toPre 2 := ⟨{0, 2, 3}, by decide, by decide⟩

/-- The triangle `{0, 2, 4}`. -/
def t024 : Face fanPlan.base.toPre 2 := ⟨{0, 2, 4}, by decide, by decide⟩

/-- The shared edge `{0, 2}`. -/
def e02 : EdgeOf fanPlan.base := ⟨{0, 2}, by decide, by decide⟩

/-- The standalone edge `{5, 6}`. -/
def e56 : EdgeOf fanPlan.base := ⟨{5, 6}, by decide, by decide⟩

/-! ### Sides and perimeters -/

private def emb (a b c : Fin 7) (h : StrictMono ![a, b, c]) : Fin 3 ↪o Fin 7 :=
  OrderEmbedding.ofStrictMono ![a, b, c] h

private theorem t012_vertex : triVertex t012 = emb 0 1 2 (by unfold StrictMono; decide) :=
  (Finset.orderEmbOfFin_unique' t012.2.2 (fun i => by fin_cases i <;> decide)).symm

private theorem t023_vertex : triVertex t023 = emb 0 2 3 (by unfold StrictMono; decide) :=
  (Finset.orderEmbOfFin_unique' t023.2.2 (fun i => by fin_cases i <;> decide)).symm

private theorem fan_weight {e : EdgeOf fanPlan.base} {s : Finset (Fin 7)} (h : e.1 = s) :
    fanPlan.weight e = if s = {0, 2} then 2 else 1 := by
  rw [← h]
  rfl

private theorem t012_sides : (side fanPlan t012 0).1 = {0, 1} ∧
    (side fanPlan t012 1).1 = {1, 2} ∧ (side fanPlan t012 2).1 = {0, 2} := by
  rw [side_zero_val, side_one_val, side_two_val, t012_vertex]
  exact ⟨by decide, by decide, by decide⟩

private theorem t023_sides : (side fanPlan t023 0).1 = {0, 2} ∧
    (side fanPlan t023 1).1 = {2, 3} ∧ (side fanPlan t023 2).1 = {0, 3} := by
  rw [side_zero_val, side_one_val, side_two_val, t023_vertex]
  exact ⟨by decide, by decide, by decide⟩

private theorem fan_weights : fanPlan.weight (side fanPlan t012 0) = 1 ∧
    fanPlan.weight (side fanPlan t012 1) = 1 ∧ fanPlan.weight (side fanPlan t012 2) = 2 ∧
    fanPlan.weight (side fanPlan t023 0) = 2 ∧ fanPlan.weight (side fanPlan t023 1) = 1 ∧
    fanPlan.weight (side fanPlan t023 2) = 1 := by
  obtain ⟨a0, a1, a2⟩ := t012_sides
  obtain ⟨b0, b1, b2⟩ := t023_sides
  rw [fan_weight a0, fan_weight a1, fan_weight a2, fan_weight b0, fan_weight b1,
    fan_weight b2]
  decide

/-- The first two perimeters have length `4`. -/
theorem fan_perimeter : perimeter fanPlan t012 = 4 ∧ perimeter fanPlan t023 = 4 := by
  obtain ⟨a0, a1, a2, b0, b1, b2⟩ := fan_weights
  exact ⟨by rw [perimeter, a0, a1, a2], by rw [perimeter, b0, b1, b2]⟩

/-- Position `k < 4` on the perimeter of `{0, 1, 2}`. -/
def p012 (k : ℕ) (hk : k < 4) : Fin (perimeter fanPlan t012) :=
  ⟨k, by rw [fan_perimeter.1]; exact hk⟩

/-- Position `k < 4` on the perimeter of `{0, 2, 3}`. -/
def p023 (k : ℕ) (hk : k < 4) : Fin (perimeter fanPlan t023) :=
  ⟨k, by rw [fan_perimeter.2]; exact hk⟩

/-- Segment `k < 2` of the shared edge. -/
def s02 (k : ℕ) (hk : k < 2) : Fin (fanPlan.weight e02) := ⟨k, hk⟩

/-! ### Segment orders and multiplicity -/

private theorem perimEquiv_zero {n : ℕ} {L : Plan n} {t : Face L.base.toPre 2}
    {p : Fin (perimeter L t)} (q : Fin (L.weight (side L t 0))) (h : (p : ℕ) = q) :
    perimEquiv p = ⟨0, q⟩ := by
  obtain ⟨p, hp⟩ := p
  dsimp only at h
  subst h
  exact perimEquiv_side_zero q

private theorem perimEquiv_two {n : ℕ} {L : Plan n} {t : Face L.base.toPre 2}
    {p : Fin (perimeter L t)} (q : Fin (L.weight (side L t 2)))
    (h : (p : ℕ) = L.weight (side L t 0) + L.weight (side L t 1) + q) :
    perimEquiv p = ⟨2, q.rev⟩ := by
  obtain ⟨p, hp⟩ := p
  dsimp only at h
  subst h
  exact perimEquiv_side_two q

private theorem segment_congr {n : ℕ} {L : Plan n} {e e' : EdgeOf L.base} (h : e = e')
    {i : Fin (L.weight e)} {i' : Fin (L.weight e')} (hi : (i : ℕ) = i') :
    segment L e i = segment L e' i' := by
  subst h
  rw [Fin.ext hi]

private theorem perimSegment_of {n : ℕ} {L : Plan n} {t : Face L.base.toPre 2}
    {p : Fin (perimeter L t)} {s : Fin 3} {q : Fin (L.weight (side L t s))}
    (h : perimEquiv p = ⟨s, q⟩) : perimSegment L t p = segment L (side L t s) q := by
  unfold perimSegment
  rw [h]

/-- Positions `2` and `3` of the first perimeter carry segments `1` and `0` of `{0, 2}`;
positions `0` and `1` of the second carry segments `0` and `1`. -/
theorem fan_segment_orders :
    perimSegment fanPlan t012 (p012 2 (by omega)) = segment fanPlan e02 (s02 1 (by omega)) ∧
      perimSegment fanPlan t012 (p012 3 (by omega)) = segment fanPlan e02 (s02 0 (by omega)) ∧
      perimSegment fanPlan t023 (p023 0 (by omega)) = segment fanPlan e02 (s02 0 (by omega)) ∧
      perimSegment fanPlan t023 (p023 1 (by omega)) = segment fanPlan e02 (s02 1 (by omega)) := by
  obtain ⟨a0, a1, a2, b0, -, -⟩ := fan_weights
  have h2 : side fanPlan t012 2 = e02 := Subtype.ext t012_sides.2.2
  have h0 : side fanPlan t023 0 = e02 := Subtype.ext t023_sides.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [perimSegment_of (perimEquiv_two ⟨0, by omega⟩ (by simp only [p012]; omega))]
    exact segment_congr h2 (by simp only [Fin.val_rev, s02]; omega)
  · rw [perimSegment_of (perimEquiv_two ⟨1, by omega⟩ (by simp only [p012]; omega))]
    exact segment_congr h2 (by simp only [Fin.val_rev, s02]; omega)
  · rw [perimSegment_of (perimEquiv_zero ⟨0, by omega⟩ rfl)]
    exact segment_congr h0 rfl
  · rw [perimSegment_of (perimEquiv_zero ⟨1, by omega⟩ rfl)]
    exact segment_congr h0 rfl

private theorem card_tri_filter (P : Finset (Fin 7) → Prop) [DecidablePred P] :
    (Finset.univ.filter fun t : Face fanPlan.base.toPre 2 => P t.1).card =
      (fan.faces.filter fun s => s.card = 3 ∧ P s).card := by
  rw [Finset.card_filter, Finset.card_filter]
  refine (sum_faces (M := ℕ) (d := 2) fan fun s => if P s then 1 else 0).trans ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h1 : s.card = 3 <;> by_cases h2 : P s <;> simp [h1, h2]

/-- Each segment of the shared edge lies in three triangles of the subdivision. -/
theorem fan_multiplicity (j : Fin (fanPlan.weight e02)) :
    (Finset.univ.filter fun σ : Face (mesh fanPlan).toPre 2 =>
      (segment fanPlan e02 j).1 ⊆ σ.1).card = 3 := by
  rw [card_segment_cofaces]
  refine (card_tri_filter (fun s => ({0, 2} : Finset (Fin 7)) ⊆ s)).trans ?_
  decide

/-! ### Cancellation on the shared edge -/

/-- The selection of the first two old triangles. -/
def sel2 : Face fanPlan.base.toPre 2 → F :=
  fun t => if t.1 = {0, 1, 2} ∨ t.1 = {0, 2, 3} then 1 else 0

private theorem lifted_segment (x : Face fanPlan.base.toPre 2 → F)
    (j : Fin (fanPlan.weight e02)) :
    (coordinateBoundaryToCycles (mesh fanPlan).toPre F 1 (liftFaces fanPlan x)).val
        (segment fanPlan e02 j) =
      ∑ t : Face fanPlan.base.toPre 2, if e02.1 ⊆ t.1 then x t else 0 := by
  rw [← lift_boundary, liftCycle_val, liftChain_segment, boundary_apply_binary]

/-- Lifting the first two old triangles cancels on both segments of `{0, 2}`. -/
theorem fan_two_cancel (j : Fin (fanPlan.weight e02)) :
    (coordinateBoundaryToCycles (mesh fanPlan).toPre F 1 (liftFaces fanPlan sel2)).val
      (segment fanPlan e02 j) = 0 := by
  rw [lifted_segment]
  refine (sum_faces (M := F) (d := 2) fan fun s => if ({0, 2} : Finset (Fin 7)) ⊆ s then
    (if s = {0, 1, 2} ∨ s = {0, 2, 3} then 1 else 0) else 0).trans ?_
  decide

/-- Lifting all three old triangles leaves coefficient `1` on both segments of `{0, 2}`. -/
theorem fan_three_odd (j : Fin (fanPlan.weight e02)) :
    (coordinateBoundaryToCycles (mesh fanPlan).toPre F 1 (liftFaces fanPlan fun _ => 1)).val
      (segment fanPlan e02 j) = 1 := by
  rw [lifted_segment]
  refine (sum_faces (M := F) (d := 2) fan fun s =>
    if ({0, 2} : Finset (Fin 7)) ⊆ s then 1 else 0).trans ?_
  decide

/-! ### An arbitrary fine filling on the first collar -/

/-- Band `0`. -/
def band0 : Fin fanPlan.depth := ⟨0, by decide⟩

/-- Band `1`, the last band. -/
def band1 : Fin fanPlan.depth := ⟨1, by decide⟩

private theorem single_tri {n : ℕ} {L : Plan n} (a b : TriLabel L) :
    (Pi.single (triEquiv L a) (1 : F) : Face (mesh L).toPre 2 → F) (triEquiv L b) =
      if b = a then 1 else 0 := by
  by_cases h : b = a
  · subst h
    rw [Pi.single_eq_same, ite_eq_left rfl]
  · rw [Pi.single_eq_of_ne ((triEquiv L).injective.ne h), ite_eq_right h]

private theorem one_ne_zero_F : (1 : F) ≠ 0 := by decide

private theorem band_ne_cap {n : ℕ} {L : Plan n} {t t' : Face L.base.toPre 2} {b : Fin L.depth}
    {s : Bool} {i' : Fin (perimeter L t')} {i : Fin (perimeter L t)} :
    (⟨t', .band b s i'⟩ : TriLabel L) ≠ ⟨t, .cap i⟩ := by
  intro h
  cases h

/-- The fine filling selecting only the outer triangle `(0, 3)` of the first collar. -/
noncomputable def outer03 : Face (mesh fanPlan).toPre 2 → F :=
  Pi.single (triEquiv fanPlan ⟨t012, .band band0 false (p012 3 (by omega))⟩) 1

private theorem prev_p012 (k : ℕ) (hk : k + 1 < 4) :
    (finRotate (perimeter fanPlan t012)).symm (p012 (k + 1) hk) = p012 k (by omega) := by
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  change _ = (cycNext (p012 k (by omega))).val
  rw [cycNext_val]
  show k + 1 = (k + 1) % perimeter fanPlan t012
  rw [fan_perimeter.1, Nat.mod_eq_of_lt hk]

private theorem prev_p012_zero :
    (finRotate (perimeter fanPlan t012)).symm (p012 0 (by omega)) = p012 3 (by omega) := by
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  change _ = (cycNext (p012 3 (by omega))).val
  rw [cycNext_val]
  show 0 = (3 + 1) % perimeter fanPlan t012
  rw [fan_perimeter.1]

/-- With only the outer triangle `(0, 3)` selected, the wraparound diagonal `(0, 3)` and the
radial edge `(0, 0)` have coefficient `1`, for every reference cycle `z`. -/
theorem fan_outer_wraparound (z : Cycle1 fanPlan.base) :
    (liftCycle fanPlan z + coordinateBoundaryToCycles (mesh fanPlan).toPre F 1 outer03).val
        (edgeEquiv fanPlan (.inr ⟨t012, .diagonal band0 (p012 3 (by omega))⟩)) = 1 ∧
      (liftCycle fanPlan z + coordinateBoundaryToCycles (mesh fanPlan).toPre F 1 outer03).val
        (edgeEquiv fanPlan (.inr ⟨t012, .radial band0 (p012 0 (by omega))⟩)) = 1 := by
  constructor
  · rw [lift_add_boundary_diagonal, outer03, single_tri, single_tri]
    simp
  · rw [lift_add_boundary_radial, prev_p012_zero, outer03, single_tri, single_tri]
    simp

/-! ### A cap-only filling -/

private theorem cap_boundary_ne_zero {n : ℕ} (L : Plan n) (t : Face L.base.toPre 2)
    (i : Fin (perimeter L t)) (x : EdgeLabel L) :
    (coordinateBoundaryToCycles (mesh L).toPre F 1
        (Pi.single (triEquiv L ⟨t, .cap i⟩) 1)).val (edgeEquiv L x) ≠ 0 ↔
      x = .inr ⟨t, .ring (lastBand L) i⟩ ∨ x = .inr ⟨t, .spoke i⟩ ∨
        x = .inr ⟨t, .spoke (cycNext i)⟩ := by
  rcases x with ⟨e, j⟩ | ⟨t', k⟩
  · change (coordinateBoundaryToCycles (mesh L).toPre F 1 _).val (segment L e j) ≠ 0 ↔ _
    rw [boundary_segment, Finset.sum_eq_zero fun t' _ => Finset.sum_eq_zero fun p _ => by
      rw [single_tri, ite_eq_right band_ne_cap, ite_self]]
    simp
  by_cases ht : t' = t
  swap
  · have hz : (coordinateBoundaryToCycles (mesh L).toPre F 1
        (Pi.single (triEquiv L ⟨t, .cap i⟩) 1)).val (edgeEquiv L (.inr ⟨t', k⟩)) = 0 := by
      have hc : ∀ c : CollarTri L.depth (perimeter L t'),
          (Pi.single (triEquiv L ⟨t, .cap i⟩) (1 : F) : Face (mesh L).toPre 2 → F)
            (triEquiv L ⟨t', c⟩) = 0 := fun c => by
        rw [single_tri, ite_eq_right]
        intro h
        exact ht (Sigma.mk.inj_iff.mp h).1
      cases k with
      | diagonal b i' => rw [boundary_diagonal, hc, hc, add_zero]
      | radial b i' => rw [boundary_radial, hc, hc, add_zero]
      | ring b i' =>
        rcases Nat.lt_or_ge ((b : ℕ) + 1) L.depth with hb | hb
        · rw [boundary_ring_of_lt _ _ b hb, hc, hc, add_zero]
        · rw [boundary_ring_last _ _ b (by have := b.isLt; omega), hc, hc, add_zero]
      | spoke i' => rw [boundary_spoke, hc, hc, add_zero]
    simp [hz, ht]
  subst ht
  cases k with
  | diagonal b i' =>
    rw [boundary_diagonal, single_tri, single_tri]
    simp
  | radial b i' =>
    rw [boundary_radial, single_tri, single_tri]
    simp
  | ring b i' =>
    rcases Nat.lt_or_ge ((b : ℕ) + 1) L.depth with hb | hb
    · rw [boundary_ring_of_lt _ _ b hb, single_tri, single_tri]
      have hne : b ≠ lastBand L := fun h => by
        rw [h] at hb
        simp only [lastBand] at hb
        omega
      simp [hne]
    · rw [boundary_ring_last _ _ b (by have := b.isLt; omega), single_tri, single_tri]
      obtain rfl : b = lastBand L := Fin.ext (by simp only [lastBand]; have := b.isLt; omega)
      by_cases h : i' = i
      · subst h
        simp [one_ne_zero_F]
      · simp [h]
  | spoke i' =>
    rw [boundary_spoke, single_tri, single_tri]
    have e1 : (⟨t', .cap ((finRotate _).symm i')⟩ : TriLabel L) = ⟨t', .cap i⟩ ↔
        i' = cycNext i := by
      rw [Sigma.mk.inj_iff, heq_eq_eq, CollarTri.cap.injEq]
      exact ⟨fun h => (Equiv.symm_apply_eq _).mp h.2, fun h => ⟨rfl, (Equiv.symm_apply_eq _).mpr h⟩⟩
    have e2 : (⟨t', .cap i'⟩ : TriLabel L) = ⟨t', .cap i⟩ ↔ i' = i := by
      rw [Sigma.mk.inj_iff, heq_eq_eq, CollarTri.cap.injEq]
      exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
    have e3 : (.inr ⟨t', .spoke i'⟩ : EdgeLabel L) = .inr ⟨t', .spoke i⟩ ↔ i' = i := by
      rw [Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, CollarEdge.spoke.injEq]
      exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
    have e4 : (.inr ⟨t', .spoke i'⟩ : EdgeLabel L) = .inr ⟨t', .spoke (cycNext i)⟩ ↔
        i' = cycNext i := by
      rw [Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, CollarEdge.spoke.injEq]
      exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
    have e5 : (.inr ⟨t', .spoke i'⟩ : EdgeLabel L) ≠ .inr ⟨t', .ring (lastBand L) i⟩ := by
      rw [Ne, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq]
      simp
    have hne : cycNext i ≠ i := cycNext_ne (by have := three_le_perimeter L t'; omega) i
    simp only [e1, e2, e3, e4, e5, false_or]
    by_cases h1 : i' = i
    · subst h1
      have h2 : ¬ i' = cycNext i' := fun h => hne h.symm
      rw [ite_eq_right h2, ite_eq_left rfl, zero_add]
      simp [one_ne_zero_F]
    · by_cases h2 : i' = cycNext i
      · rw [ite_eq_left h2, ite_eq_right h1, add_zero]
        simp [one_ne_zero_F, h2]
      · rw [ite_eq_right h2, ite_eq_right h1, add_zero]
        simp [h1, h2]

/-- The fine filling by cap `0` of the first collar. -/
noncomputable def cap0 : Face (mesh fanPlan).toPre 2 → F :=
  Pi.single (triEquiv fanPlan ⟨t012, .cap (p012 0 (by omega))⟩) 1

/-- For every reference cycle `z`, `liftCycle fanPlan z + ∂ cap0` is `1` on the last-ring edge `0`
and on the spokes `0` and `1`; these private edges carry no coefficient of the lifted cycle. -/
theorem fan_cap_values (z : Cycle1 fanPlan.base) :
    (liftCycle fanPlan z + coordinateBoundaryToCycles (mesh fanPlan).toPre F 1 cap0).val
        (edgeEquiv fanPlan (.inr ⟨t012, .ring band1 (p012 0 (by omega))⟩)) = 1 ∧
      (liftCycle fanPlan z + coordinateBoundaryToCycles (mesh fanPlan).toPre F 1 cap0).val
        (edgeEquiv fanPlan (.inr ⟨t012, .spoke (p012 0 (by omega))⟩)) = 1 ∧
      (liftCycle fanPlan z + coordinateBoundaryToCycles (mesh fanPlan).toPre F 1 cap0).val
        (edgeEquiv fanPlan (.inr ⟨t012, .spoke (p012 1 (by omega))⟩)) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [lift_add_boundary_ring_last _ _ _ band1 rfl, cap0, single_tri, single_tri]
    simp [p012]
  · rw [lift_add_boundary_spoke, prev_p012_zero, cap0, single_tri, single_tri]
    simp [p012, Fin.ext_iff]
  · rw [lift_add_boundary_spoke, prev_p012 0 (by omega), cap0, single_tri, single_tri]
    simp [p012, Fin.ext_iff]

/-- The boundary of `cap0` has exactly three nonzero edges. -/
theorem fan_cap_cost :
    cost (mesh fanPlan) (fun _ => 1)
      (coordinateBoundaryToCycles (mesh fanPlan).toPre F 1 cap0).val = 3 := by
  rw [cost_one]
  have hs : (Finset.univ.filter fun x : EdgeOf (mesh fanPlan) =>
      (coordinateBoundaryToCycles (mesh fanPlan).toPre F 1 cap0).val x ≠ 0) =
      ({.inr ⟨t012, .ring (lastBand fanPlan) (p012 0 (by omega))⟩,
        .inr ⟨t012, .spoke (p012 0 (by omega))⟩,
        .inr ⟨t012, .spoke (cycNext (p012 0 (by omega)))⟩} : Finset (EdgeLabel fanPlan)).map
        (edgeEquiv fanPlan).toEmbedding := by
    ext x
    obtain ⟨l, rfl⟩ := (edgeEquiv fanPlan).surjective x
    rw [Finset.mem_filter, Finset.mem_map_equiv, Equiv.symm_apply_apply, cap0,
      cap_boundary_ne_zero]
    simp
  rw [hs, Finset.card_map]
  have hne := cycNext_ne (by rw [fan_perimeter.1]; omega) (p012 0 (by omega))
  refine Finset.card_eq_three.mpr ⟨_, _, _, by simp, by simp, ?_, rfl⟩
  simpa using hne.symm

/-! ### The standalone edge -/

set_option maxRecDepth 10000 in
private theorem e56_not_subset : ∀ t : Face fanPlan.base.toPre 2, ¬ e56.1 ⊆ t.1 := by
  have key : ∀ s ∈ fanFaces, s.card = 3 → ¬ ({5, 6} : Finset (Fin 7)) ⊆ s := by decide
  exact fun t => key t.1 t.2.1 t.2.2

/-- The segment of the standalone edge `{5, 6}` lies in no triangle of the subdivision, and every
fine filling gives it coefficient `0`. -/
theorem fan_standalone (j : Fin (fanPlan.weight e56)) :
    (Finset.univ.filter fun σ : Face (mesh fanPlan).toPre 2 =>
      (segment fanPlan e56 j).1 ⊆ σ.1).card = 0 ∧
      ∀ y : Face (mesh fanPlan).toPre 2 → F,
        (coordinateBoundaryToCycles (mesh fanPlan).toPre F 1 y).val (segment fanPlan e56 j) =
          0 := by
  refine ⟨?_, fun y => ?_⟩
  · rw [card_segment_cofaces, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun t _ => e56_not_subset t
  · rw [boundary_segment]
    exact Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun p _ =>
      ite_eq_right (perimSegment_ne_segment (e56_not_subset t) p j)

/-! ### Weighted support of lifted cycles -/

/-- The lift of the boundary of the first old triangle has unit-weight support `1 + 1 + 2`. -/
theorem fan_lift_cost :
    cost (mesh fanPlan) (fun _ => 1) (liftCycle fanPlan
      (coordinateBoundaryToCycles fanPlan.base.toPre F 1 (Pi.single t012 1))).val = 4 := by
  rw [lift_cost]
  have hz : ∀ e : EdgeOf fanPlan.base,
      (coordinateBoundaryToCycles fanPlan.base.toPre F 1 (Pi.single t012 1)).val e =
        if e.1 ⊆ ({0, 1, 2} : Finset (Fin 7)) then 1 else 0 := by
    intro e
    rw [boundary_apply_binary, Finset.sum_eq_single t012
      (fun b _ hb => by simp [hb]) (by simp), Pi.single_eq_same]
    rfl
  unfold cost
  simp only [hz]
  refine (sum_faces (M := ℕ) (d := 1) fan fun s =>
    if (if s ⊆ ({0, 1, 2} : Finset (Fin 7)) then (1 : F) else 0) = 0 then 0
    else if s = {0, 2} then 2 else 1).trans ?_
  decide

/-- The empty complex on `Fin 0`. -/
def emptyComplex : FiniteComplex 0 where
  faces := ∅
  nonempty := by simp
  downClosed := by simp

/-- Unit weights and depth `1` on the empty complex. -/
def emptyPlan : Plan 0 where
  base := emptyComplex
  dim := by simp [emptyComplex]
  weight _ := 1
  positive _ := Nat.one_pos
  depth := 1
  depth_pos := Nat.one_pos

/-- On the empty complex on `Fin 0` every lifted cycle has unit-weight support `0`. -/
theorem empty_lift_cost (z : Cycle1 emptyPlan.base) :
    cost (mesh emptyPlan) (fun _ => 1) (liftCycle emptyPlan z).val = 0 := by
  rw [lift_cost]
  refine Finset.sum_eq_zero fun e _ => ?_
  have := e.2.1
  simp [emptyPlan, emptyComplex, FiniteComplex.mem_toPre] at this

/-- The down-closure of the edge `{1, 2}` on `Fin 3`; the label `0` is unused. -/
def unusedComplex : FiniteComplex 3 where
  faces := {{1}, {2}, {1, 2}}
  nonempty := by decide
  downClosed := by decide

/-- Unit weights and depth `1` on `unusedComplex`. -/
def unusedPlan : Plan 3 where
  base := unusedComplex
  dim := by decide
  weight _ := 1
  positive _ := Nat.one_pos
  depth := 1
  depth_pos := Nat.one_pos

/-- The edge `{1, 2}`. -/
def e12 : EdgeOf unusedPlan.base := ⟨{1, 2}, by decide, by decide⟩

/-- The unused label `0` gives no vertex of the subdivision and lies in none of its edges, and
the incidence sum of every lifted chain at `oldVertex unusedPlan 0` is `0`. The subdivision has
an edge: the segment of `{1, 2}`. -/
theorem unused_vertex (c : Chain1 unusedPlan.base) :
    {oldVertex unusedPlan 0} ∉ (mesh unusedPlan).faces ∧
      (∀ e : EdgeOf (mesh unusedPlan), oldVertex unusedPlan 0 ∉ e.1) ∧
      ∑ e : EdgeOf (mesh unusedPlan),
        (if oldVertex unusedPlan 0 ∈ e.1 then liftChain unusedPlan c e else 0) = 0 := by
  have ha : ({0} : Finset (Fin 3)) ∉ unusedPlan.base.faces := by decide
  exact ⟨by rw [singleton_oldVertex_mem_iff]; exact ha, oldVertex_not_mem_edge ha,
    sum_liftChain_unused c ha⟩

/- The subdivision of `unusedComplex` has an edge, the segment of `{1, 2}`. -/
example : Nonempty (EdgeOf (mesh unusedPlan)) :=
  ⟨segment unusedPlan e12 ⟨0, unusedPlan.positive e12⟩⟩

end TDA.Simplicial.InternalLiftFixtures
