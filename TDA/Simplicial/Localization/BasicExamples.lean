import TDA.Simplicial.Localization.Basic

/-!
# Fixtures for minimum support in a fixed binary homology class

On `Fin 3`, the three-edge cycle with coefficient `1` on every edge is compared with unit weights
in the filled triangle and in its boundary without the triangle: the filled class attains `0`,
the unfilled class attains `3` but not `2`, and both attain `3`. On the empty complex on
`Fin 0`, the zero reference attains `0`.
-/

open TDA.Simplicial TDA.Simplicial.Localization
open scoped BigOperators Matrix

namespace TDA.Simplicial.InternalLocalizationFixtures

/-! ### Edges and vertices of a complex on `Fin 3` containing the triangle boundary -/

/-- The coefficient `1` on each edge. -/
private def ones {n : ℕ} (C : FiniteComplex n) : Chain1 C := fun _ => 1

/-- Each vertex of the triangle boundary lies on two of its edges. -/
private theorem ones_cycle_arith (j : Fin 3) :
    ((∑ x : Fin (0 + 2), if (if x = 0 then (1 : Fin 3) else 0) = j then (-1 : F) ^ (x : ℕ)
        else 0) +
      ∑ x : Fin (0 + 2), if (if x = 0 then (2 : Fin 3) else 0) = j then (-1 : F) ^ (x : ℕ)
        else 0) +
      (∑ x : Fin (0 + 2), if (if x = 0 then (2 : Fin 3) else 1) = j then (-1 : F) ^ (x : ℕ)
        else 0) = 0 := by
  fin_cases j <;> decide

section Skeleton

variable (C : FiniteComplex 3)
  (hC : ∀ s : Finset (Fin 3), s.Nonempty → s.card ≤ 2 → s ∈ C.faces)

include hC

private def vtx (i : Fin 3) : Face C.toPre 0 :=
  ⟨{i}, hC _ (Finset.singleton_nonempty i) (by simp), by simp⟩

private def e01 : Face C.toPre 1 := ⟨{0, 1}, hC _ (by decide) (by decide), by decide⟩

private def e02 : Face C.toPre 1 := ⟨{0, 2}, hC _ (by decide) (by decide), by decide⟩

private def e12 : Face C.toPre 1 := ⟨{1, 2}, hC _ (by decide) (by decide), by decide⟩

private def edge : Fin 3 → Face C.toPre 1 := ![e01 C hC, e02 C hC, e12 C hC]

private theorem edge_bijective : Function.Bijective (edge C hC) := by
  constructor
  · intro i j h
    have hv := congrArg Subtype.val h
    fin_cases i <;> fin_cases j <;>
      first | rfl | (simp [edge, e01, e02, e12] at hv; exact absurd hv (by decide))
  · intro s
    have h : ∀ t : Finset (Fin 3), t.card = 2 →
        t = {0, 1} ∨ t = {0, 2} ∨ t = {1, 2} := by decide
    rcases h s.1 s.2.2 with hs | hs | hs
    · exact ⟨0, Subtype.ext (by simpa [edge, e01] using hs.symm)⟩
    · exact ⟨1, Subtype.ext (by simpa [edge, e02] using hs.symm)⟩
    · exact ⟨2, Subtype.ext (by simpa [edge, e12] using hs.symm)⟩

private theorem vtx_cases (v : Face C.toPre 0) : ∃ i, v = vtx C hC i := by
  have h : ∀ t : Finset (Fin 3), t.card = 1 →
      t = {0} ∨ t = {1} ∨ t = {2} := by decide
  rcases h v.1 v.2.2 with hv | hv | hv
  · exact ⟨0, Subtype.ext hv⟩
  · exact ⟨1, Subtype.ext hv⟩
  · exact ⟨2, Subtype.ext hv⟩

private theorem vtx_eq_iff (a b : Fin 3) : vtx C hC a = vtx C hC b ↔ a = b := by
  constructor
  · intro h
    simpa [vtx] using congrArg Subtype.val h
  · rintro rfl
    rfl

private theorem sum_edges (g : Face C.toPre 1 → F) :
    ∑ e, g e = g (e01 C hC) + g (e02 C hC) + g (e12 C hC) := by
  rw [← Fintype.sum_bijective (edge C hC) (edge_bijective C hC) (fun i => g (edge C hC i)) g
    (fun _ => rfl), Fin.sum_univ_three]
  rfl

private theorem card_edges : Fintype.card (Face C.toPre 1) = 3 := by
  rw [← Fintype.card_of_bijective (edge_bijective C hC), Fintype.card_fin]

private theorem e01_orderEmb :
    (e01 C hC).1.orderEmbOfFin (e01 C hC).2.2 =
      Fin.castLEOrderEmb (by decide : 2 ≤ 3) := by
  symm
  apply Finset.orderEmbOfFin_unique'
  intro i
  fin_cases i <;> simp [e01, Fin.castLEOrderEmb]

private theorem e02_orderEmb :
    (e02 C hC).1.orderEmbOfFin (e02 C hC).2.2 = Fin.succAboveOrderEmb (1 : Fin 3) := by
  symm
  apply Finset.orderEmbOfFin_unique'
  intro i
  fin_cases i <;> simp [e02, Fin.succAboveOrderEmb, Fin.succAbove]

private theorem e12_orderEmb :
    (e12 C hC).1.orderEmbOfFin (e12 C hC).2.2 = Fin.succAboveOrderEmb (0 : Fin 3) := by
  symm
  apply Finset.orderEmbOfFin_unique'
  intro i
  fin_cases i <;> simp [e12, Fin.succAboveOrderEmb]

private theorem e01_del (i : Fin 2) :
    deletedFace C.toPre 0 (e01 C hC) i = vtx C hC (if i = 0 then 1 else 0) := by
  apply Subtype.ext
  change (e01 C hC).1.erase ((e01 C hC).1.orderEmbOfFin (e01 C hC).2.2 i) = _
  rw [e01_orderEmb]
  fin_cases i
  · simp [e01, vtx, Fin.castLEOrderEmb]
  · simp [e01, vtx, Fin.castLEOrderEmb]
    decide

private theorem e02_del (i : Fin 2) :
    deletedFace C.toPre 0 (e02 C hC) i = vtx C hC (if i = 0 then 2 else 0) := by
  apply Subtype.ext
  change (e02 C hC).1.erase ((e02 C hC).1.orderEmbOfFin (e02 C hC).2.2 i) = _
  rw [e02_orderEmb]
  fin_cases i
  · simp [e02, vtx, Fin.succAboveOrderEmb, Fin.succAbove]
  · simp [e02, vtx, Fin.succAboveOrderEmb, Fin.succAbove]
    decide

private theorem e12_del (i : Fin 2) :
    deletedFace C.toPre 0 (e12 C hC) i = vtx C hC (if i = 0 then 2 else 1) := by
  apply Subtype.ext
  change (e12 C hC).1.erase ((e12 C hC).1.orderEmbOfFin (e12 C hC).2.2 i) = _
  rw [e12_orderEmb]
  fin_cases i
  · simp [e12, vtx, Fin.succAboveOrderEmb]
  · simp [e12, vtx, Fin.succAboveOrderEmb]
    decide

private theorem ones_mem : ones C ∈ Cycle1 C := by
  refine (SetLike.ext_iff.mp (coordinateCycles_succ C.toPre F 0) _).mpr ?_
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  funext v
  obtain ⟨j, rfl⟩ := vtx_cases C hC v
  simp only [Matrix.mulVec, dotProduct, ones, mul_one, Pi.zero_apply]
  rw [sum_edges C hC]
  simp only [boundaryMatrix_apply, e01_del, e02_del, e12_del, vtx_eq_iff]
  exact ones_cycle_arith j

/-- The three-edge reference cycle. -/
def onesCycle : Cycle1 C := ⟨ones C, ones_mem C hC⟩

private theorem cost_ones : cost C (fun _ => 1) (ones C) = 3 := by
  rw [cost_one]
  rw [Finset.filter_true_of_mem (fun e _ => by simp only [ones]; decide), Finset.card_univ,
    card_edges C hC]

private theorem attainable_three : attainable C (fun _ => 1) (onesCycle C hC) 3 := by
  have h := attainable_self C (fun _ => 1) (onesCycle C hC)
  rwa [show (onesCycle C hC).val = ones C from rfl, cost_ones C hC] at h

end Skeleton

/-! ### The filled and the unfilled triangle -/

/-- The filled triangle on `Fin 3`. -/
def filled : FiniteComplex 3 where
  faces := {{0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}}
  nonempty := by decide
  downClosed := by decide

/-- The boundary of the triangle on `Fin 3`, without the triangle. -/
def unfilled : FiniteComplex 3 where
  faces := {{0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}}
  nonempty := by decide
  downClosed := by decide

/-- Every nonempty subset of `Fin 3` with at most two elements is a face of `filled`. -/
theorem filled_skel :
    ∀ s : Finset (Fin 3), s.Nonempty → s.card ≤ 2 → s ∈ filled.faces := by decide

/-- Every nonempty subset of `Fin 3` with at most two elements is a face of `unfilled`. -/
theorem unfilled_skel :
    ∀ s : Finset (Fin 3), s.Nonempty → s.card ≤ 2 → s ∈ unfilled.faces := by decide

private def tri : Face filled.toPre 2 := ⟨{0, 1, 2}, by decide, by decide⟩

private theorem tri_orderEmb :
    tri.1.orderEmbOfFin tri.2.2 = (OrderIso.refl (Fin 3)).toOrderEmbedding := by
  symm
  apply Finset.orderEmbOfFin_unique'
  intro i
  fin_cases i <;> simp [tri]

private theorem tri_del (i : Fin 3) :
    deletedFace filled.toPre 1 tri i =
      edge filled filled_skel (if i = 0 then 2 else if i = 1 then 1 else 0) := by
  apply Subtype.ext
  change tri.1.erase (tri.1.orderEmbOfFin tri.2.2 i) = _
  rw [tri_orderEmb]
  fin_cases i <;> decide

/-- The single filling triangle has the three-edge cycle as its binary boundary. -/
private theorem filled_boundary :
    (onesCycle filled filled_skel).val + boundaryMatrix filled.toPre F 1 *ᵥ (fun _ => 1) =
      0 := by
  funext e
  obtain ⟨j, rfl⟩ := (edge_bijective filled filled_skel).2 e
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply]
  rw [Fintype.sum_eq_single tri (fun σ hσ => absurd (Subtype.ext (by
    have h : ∀ t : Finset (Fin 3), t.card = 3 → t = {0, 1, 2} := by decide
    exact h σ.1 σ.2.2)) hσ)]
  simp only [boundaryMatrix_apply, tri_del]
  fin_cases j <;> decide

/-- At threshold `0` the filled class is attained. -/
theorem filled_zero : attainable filled (fun _ => 1) (onesCycle filled filled_skel) 0 :=
  (attainable_iff_filling filled _ _ 0).mpr
    ⟨fun _ => 1, by rw [filled_boundary, cost_zero]⟩

/-- At threshold `3` the filled class is attained. -/
theorem filled_three : attainable filled (fun _ => 1) (onesCycle filled filled_skel) 3 :=
  attainable_three filled filled_skel

/-- The filled class is a boundary, as the positive-weight threshold-zero criterion states. -/
theorem filled_mem_boundaries :
    onesCycle filled filled_skel ∈ coordinateBoundaries filled.toPre F 1 :=
  (attainable_zero_iff_mem_boundaries filled (fun _ => 1) (fun _ => Nat.one_pos) _).mp
    filled_zero

private theorem unfilled_no_triangle (σ : Face unfilled.toPre 2) : False := by
  have hc : σ.1.card = 3 := σ.2.2
  have hm : σ.1 ∈ unfilled.faces := σ.2.1
  have h : ∀ t ∈ unfilled.faces, t.card ≤ 2 := by decide
  have := h _ hm
  omega

/-- The unfilled class is not attained at threshold `2`. -/
theorem unfilled_not_two :
    ¬ attainable unfilled (fun _ => 1) (onesCycle unfilled unfilled_skel) 2 := by
  rw [attainable_iff_filling]
  rintro ⟨x, hx⟩
  have h0 : boundaryMatrix unfilled.toPre F 1 *ᵥ x = 0 := by
    funext e
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    exact Finset.sum_eq_zero fun σ _ => (unfilled_no_triangle σ).elim
  rw [h0, add_zero, show (onesCycle unfilled unfilled_skel).val = ones unfilled from rfl,
    cost_ones unfilled unfilled_skel] at hx
  omega

/-- The unfilled class is not attained at threshold `0`. -/
theorem unfilled_not_zero :
    ¬ attainable unfilled (fun _ => 1) (onesCycle unfilled unfilled_skel) 0 :=
  fun h => unfilled_not_two (attainable_mono unfilled _ (by norm_num) h)

/-- The unfilled class is not a boundary. -/
theorem unfilled_not_mem_boundaries :
    onesCycle unfilled unfilled_skel ∉ coordinateBoundaries unfilled.toPre F 1 :=
  fun h => unfilled_not_zero
    ((attainable_zero_iff_mem_boundaries unfilled (fun _ => 1) (fun _ => Nat.one_pos) _).mpr h)

/-- At threshold `3` the unfilled class is attained; with `unfilled_not_two` and `attainable_mono`
its minimum is exactly `3`. -/
theorem unfilled_three :
    attainable unfilled (fun _ => 1) (onesCycle unfilled unfilled_skel) 3 :=
  attainable_three unfilled unfilled_skel

/-! ### The empty complex -/

/-- The empty complex on `Fin 0`. -/
def empty0 : FiniteComplex 0 where
  faces := ∅
  nonempty := by simp
  downClosed := by simp

/-- The zero reference on the empty complex attains threshold `0`. -/
theorem empty_zero : attainable empty0 (fun _ => 1) 0 0 :=
  ⟨0, by rw [sub_self]; exact Submodule.zero_mem _, by
    rw [Submodule.coe_zero, cost_zero]⟩

end TDA.Simplicial.InternalLocalizationFixtures
