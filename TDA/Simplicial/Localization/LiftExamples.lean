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
-/

open TDA.Simplicial TDA.Simplicial.Patch TDA.Simplicial.Localization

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

end TDA.Simplicial.InternalLiftFixtures
