import TDA.Simplicial.GraphH0
import TDA.Filtration.FilterFunction
import Mathlib.Basic.Real.Basic

set_option autoImplicit false

/-!
# Graph edge-weight filtrations

Nonnegative edge weights define a face filter on a graph complex, with all vertices
born at zero. Its nonnegative sublevels are the graph complexes of the threshold graphs.
-/

universe u

namespace TDA.Filtration

open TDA.Simplicial

variable {V : Type u} [LinearOrder V]

/-- The two-vertex face determined by an edge of a simple graph. -/
def edgeFace (G : SimpleGraph V) {x y : V} (hxy : G.Adj x y) :
    Face (TDA.Simplicial.Graph.complex G) 1 := by
  have hmem : ({x, y} : Finset V) ∈ TDA.Simplicial.Graph.complex G := by
    change ({x, y} : Finset V).Nonempty ∧ ({x, y} : Finset V).card ≤ 2 ∧
      ∀ a ∈ ({x, y} : Finset V), ∀ b ∈ ({x, y} : Finset V), a ≠ b → G.Adj a b
    refine ⟨by simp, ?_, ?_⟩
    · simp [hxy.ne]
    · intro a ha b hb hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · exact hxy
      · exact hxy.symm
      · exact (hab rfl).elim
  exact ⟨{x, y}, hmem, by simp [hxy.ne]⟩

private theorem edgeFace_swap (G : SimpleGraph V) {x y : V} (hxy : G.Adj x y) :
    edgeFace G hxy.symm = edgeFace G hxy := by
  apply Subtype.ext
  simp [edgeFace, Finset.pair_comm]

variable [Fintype V]

/-- Give every vertex value zero and each edge its prescribed weight. -/
def graphFilter (G : SimpleGraph V)
    (w : Face (TDA.Simplicial.Graph.complex G) 1 → ℝ)
    (hw : ∀ e, 0 ≤ w e) : FilterFunction (TDA.Simplicial.Graph.complex G) ℝ where
  value s := if h : s.val.card = 2 then w ⟨s.val, s.property, h⟩ else 0
  mono := by
    intro τ σ hτσ
    have hτ := τ.property
    have hσ := σ.property
    change τ.val.Nonempty ∧ τ.val.card ≤ 2 ∧ _ at hτ
    change σ.val.Nonempty ∧ σ.val.card ≤ 2 ∧ _ at hσ
    by_cases hτ2 : τ.val.card = 2
    · have hσ2 : σ.val.card = 2 := by
        have hle := Finset.card_le_card hτσ
        omega
      have hEq : τ.val = σ.val :=
        Finset.eq_of_subset_of_card_le hτσ (by omega)
      have hedge :
          (⟨τ.val, τ.property, hτ2⟩ : Face (TDA.Simplicial.Graph.complex G) 1) =
            ⟨σ.val, σ.property, hσ2⟩ := by
        apply Subtype.ext
        exact hEq
      rw [dite_eq_left hτ2, dite_eq_left hσ2, hedge]
    · have hτne : τ.val.card ≠ 2 := hτ2
      have hσnonneg :
          0 ≤ if h : σ.val.card = 2 then w ⟨σ.val, σ.property, h⟩ else 0 := by
        by_cases hσ2 : σ.val.card = 2
        · rw [dite_eq_left hσ2]
          exact hw ⟨σ.val, σ.property, hσ2⟩
        · rw [dite_eq_right hσ2]
      rw [dite_eq_right hτne]
      exact hσnonneg

omit [LinearOrder V] [Fintype V] in
/-- The value of a graph filter on an edge face is its edge weight. -/
theorem graphFilter_edge (G : SimpleGraph V)
    (w : Face (TDA.Simplicial.Graph.complex G) 1 → ℝ)
    (hw : ∀ e, 0 ≤ w e) (e : Face (TDA.Simplicial.Graph.complex G) 1) :
    (graphFilter G w hw).value ⟨e.1, e.2.1⟩ = w e := by
  simp [graphFilter, e.2.2]

omit [LinearOrder V] [Fintype V] in
/-- Every vertex has value zero in the graph filter. -/
theorem graphFilter_vertex (G : SimpleGraph V)
    (w : Face (TDA.Simplicial.Graph.complex G) 1 → ℝ)
    (hw : ∀ e, 0 ≤ w e) (v : V) :
    (graphFilter G w hw).value
      ⟨(TDA.Simplicial.Graph.vertex G v).1,
        (TDA.Simplicial.Graph.vertex G v).2.1⟩ = 0 := by
  simp [graphFilter, TDA.Simplicial.Graph.vertex]

/-- Keep precisely the edges whose weights are at most `r`. -/
def thresholdGraph (G : SimpleGraph V)
    (w : Face (TDA.Simplicial.Graph.complex G) 1 → ℝ) (r : ℝ) : SimpleGraph V where
  Adj x y := ∃ hxy : G.Adj x y, w (edgeFace G hxy) ≤ r
  symm := {
    symm := by
      intro x y h
      rcases h with ⟨hxy, hweight⟩
      refine ⟨hxy.symm, ?_⟩
      simpa [edgeFace_swap G hxy] using hweight
  }
  loopless := {
    irrefl := by
      intro x h
      rcases h with ⟨hxx, _⟩
      exact hxx.ne rfl
  }

omit [Fintype V] in
/-- The edge condition in a threshold graph records the original edge and its weight bound. -/
theorem thresholdGraph_adj_iff (G : SimpleGraph V)
    (w : Face (TDA.Simplicial.Graph.complex G) 1 → ℝ) (r : ℝ) (x y : V) :
    (thresholdGraph G w r).Adj x y ↔
      ∃ hxy : G.Adj x y, w (edgeFace G hxy) ≤ r := Iff.rfl

omit [Fintype V] in
private theorem edgeEnds_pair (G : SimpleGraph V)
    (e : Face (TDA.Simplicial.Graph.complex G) 1) :
    ({TDA.Simplicial.Graph.edgeEnds G e 0,
      TDA.Simplicial.Graph.edgeEnds G e 1} : Finset V) = e.1 := by
  have himage :
      Finset.univ.image (TDA.Simplicial.Graph.edgeEnds G e) =
        {TDA.Simplicial.Graph.edgeEnds G e 0,
          TDA.Simplicial.Graph.edgeEnds G e 1} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · change TDA.Simplicial.Graph.edgeEnds G e 0 = x at hi
        exact Finset.mem_insert.mpr (Or.inl hi.symm)
      · change TDA.Simplicial.Graph.edgeEnds G e 1 = x at hi
        exact Finset.mem_insert.mpr
          (Or.inr (Finset.mem_singleton.mpr hi.symm))
    · intro hx
      rcases Finset.mem_insert.mp hx with hx | hx
      · exact ⟨0, hx.symm⟩
      · exact ⟨1, (Finset.mem_singleton.mp hx).symm⟩
  exact himage.symm.trans (TDA.Simplicial.Graph.edgeEnds_range G e)

omit [Fintype V] in
/-- At every nonnegative threshold, the threshold graph complex is the filter sublevel. -/
theorem thresholdGraph_complex_eq_sublevel (G : SimpleGraph V)
    (w : Face (TDA.Simplicial.Graph.complex G) 1 → ℝ)
    (hw : ∀ e, 0 ≤ w e) (r : ℝ) (hr : 0 ≤ r) :
    TDA.Simplicial.Graph.complex (thresholdGraph G w r) =
      (graphFilter G w hw).sublevel r := by
  apply le_antisymm
  · intro s hs
    change s.Nonempty ∧ s.card ≤ 2 ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → (thresholdGraph G w r).Adj x y at hs
    have hsG : s ∈ TDA.Simplicial.Graph.complex G := by
      change s.Nonempty ∧ s.card ≤ 2 ∧
        ∀ x ∈ s, ∀ y ∈ s, x ≠ y → G.Adj x y
      refine ⟨hs.1, hs.2.1, ?_⟩
      intro x hx y hy hxy
      rcases hs.2.2 x hx y hy hxy with ⟨hxyG, _⟩
      exact hxyG
    apply (FilterFunction.mem_sublevel_iff _ _ _).2
    refine ⟨hsG, ?_⟩
    by_cases hcard2 : s.card = 2
    · let e : Face (TDA.Simplicial.Graph.complex G) 1 := ⟨s, hsG, hcard2⟩
      have hendpoints :
          (thresholdGraph G w r).Adj
            (TDA.Simplicial.Graph.edgeEnds G e 0)
            (TDA.Simplicial.Graph.edgeEnds G e 1) := by
        apply hs.2.2
        · exact TDA.Simplicial.Graph.edgeEnds_mem G e 0
        · exact TDA.Simplicial.Graph.edgeEnds_mem G e 1
        · exact TDA.Simplicial.Graph.edgeEnds_ne G e
      rcases (thresholdGraph_adj_iff G w r _ _).1 hendpoints with
        ⟨hedge, hweight⟩
      have hedgeFace :
          edgeFace G hedge = e := by
        apply Subtype.ext
        exact edgeEnds_pair G e
      have hweight' : w e ≤ r := by
        simpa [hedgeFace] using hweight
      rw [graphFilter_edge G w hw e]
      exact hweight'
    · have hcard1 : s.card = 1 := by
        have hpos : 0 < s.card := Finset.card_pos.mpr hs.1
        omega
      simp [graphFilter, hcard2]
      exact hr
  · intro s hs
    rcases (FilterFunction.mem_sublevel_iff (graphFilter G w hw) r s).1 hs with
      ⟨hsG, hvalue⟩
    change s.Nonempty ∧ s.card ≤ 2 ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → (thresholdGraph G w r).Adj x y
    change s.Nonempty ∧ s.card ≤ 2 ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → G.Adj x y at hsG
    refine ⟨hsG.1, hsG.2.1, ?_⟩
    intro x hx y hy hxy
    have hxyG := hsG.2.2 x hx y hy hxy
    let e : Face (TDA.Simplicial.Graph.complex G) 1 := edgeFace G hxyG
    have hesub : e.1 ⊆ s := by
      change ({x, y} : Finset V) ⊆ s
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz
      · rw [hz]
        exact hx
      · rw [hz]
        exact hy
    have hmono := (graphFilter G w hw).mono
      (τ := ⟨e.1, e.2.1⟩) (σ := ⟨s, hsG⟩) hesub
    rw [graphFilter_edge G w hw e] at hmono
    exact (thresholdGraph_adj_iff G w r x y).2 ⟨hxyG, hmono.trans hvalue⟩

end TDA.Filtration
