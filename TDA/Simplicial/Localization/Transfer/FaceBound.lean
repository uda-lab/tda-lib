import TDA.Simplicial.Localization.Subdivision
import TDA.Simplicial.Localization.Transfer.Plan
import TDA.Simplicial.Localization.Weighted
import TDA.Simplicial.Patch.Index
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

open TDA.Simplicial

namespace TDA.Simplicial.Localization

variable {r c : ℕ}

private def faceDimensionEmbedding {n : ℕ} (C : FiniteComplex n)
    (hcard : ∀ s ∈ C.faces, s.card ≤ 3) (s : TotalFace C.toPre) :
    Σ d : Fin 3, Face C.toPre d := by
  have hs : s.1 ∈ C.faces := (FiniteComplex.mem_toPre C s.1).mp s.2
  have hsize : s.1.card ≤ 3 := hcard s.1 hs
  have hpos : 0 < s.1.card := (C.nonempty s.1 hs).card_pos
  refine ⟨⟨s.1.card - 1, ?_⟩, ⟨s.1, s.2, ?_⟩⟩
  · omega
  · exact (Nat.sub_add_cancel (Nat.succ_le_of_lt hpos)).symm

private theorem faceDimensionEmbedding_injective {n : ℕ} (C : FiniteComplex n)
    (hcard : ∀ s ∈ C.faces, s.card ≤ 3) :
    Function.Injective (faceDimensionEmbedding C hcard) := by
  intro a b hab
  apply Subtype.ext
  exact congrArg (fun q : Σ d : Fin 3, Face C.toPre d => q.2.1) hab

private theorem faces_card_le_face_counts {n : ℕ} (C : FiniteComplex n)
    (hcard : ∀ s ∈ C.faces, s.card ≤ 3) :
    C.faces.card ≤ Fintype.card (Face C.toPre 0) +
      Fintype.card (Face C.toPre 1) + Fintype.card (Face C.toPre 2) := by
  calc
    C.faces.card = Fintype.card (TotalFace C.toPre) :=
      (FiniteComplex.card_totalFace C).symm
    _ ≤ Fintype.card (Σ d : Fin 3, Face C.toPre d) :=
      Fintype.card_le_of_injective (faceDimensionEmbedding C hcard)
        (faceDimensionEmbedding_injective C hcard)
    _ = Fintype.card (Face C.toPre 0) + Fintype.card (Face C.toPre 1) +
        Fintype.card (Face C.toPre 2) := by
      simp only [Fintype.card_sigma, Fin.sum_univ_three]
      norm_num

/-- The subdivision has at most `2500 * (r+c+mass+1)^3` stored faces, including the pad. -/
theorem mesh_faces_card_le (P : Patch.Ports r c) :
    (mesh (plan P)).faces.card ≤
      2500 * (r + c + Patch.mass P + 1) ^ 3 := by
  classical
  let L := plan P
  let D := 3 * r + 1
  let m := Patch.mass P
  let S := r + c + m + 1
  have hD : D ≤ 3 * S := by
    dsimp [D, S]
    omega
  have hS : 1 ≤ S := by
    dsimp [S]
    omega
  have hV : Fintype.card (Face L.base.toPre 0) ≤ 5 * S := by
    have hcount : Fintype.card (Face L.base.toPre 0) =
        3 * r + 4 * m + 5 * c + 3 := by
      rw [← Nat.card_eq_fintype_card]
      simpa [L, plan, Patch.size, Patch.K, m] using Patch.card_face_zero P
    rw [hcount]
    dsimp [S]
    omega
  have hE : Fintype.card (Face L.base.toPre 1) ≤ 18 * S := by
    have hcount : Fintype.card (Face L.base.toPre 1) =
        3 * r + 18 * m + 9 * c + 3 := by
      rw [← Nat.card_eq_fintype_card]
      simpa [L, plan, Patch.K, m] using Patch.card_face_one P
    rw [hcount]
    dsimp [S]
    omega
  have hT : Fintype.card (Face L.base.toPre 2) ≤ 13 * S := by
    have hcount : Fintype.card (Face L.base.toPre 2) = 13 * m + 6 * c + 1 := by
      rw [← Nat.card_eq_fintype_card]
      simpa [L, plan, Patch.K, m] using Patch.card_face_two P
    rw [hcount]
    dsimp [S]
    omega
  have hweight (e : EdgeOf L.base) : L.weight e ≤ D := by
    simpa [L, plan, D] using (weights_bounds P e).2
  have hdepth : L.depth = D := by
    simp [L, plan, D]
  have hperimeter (t : Face L.base.toPre 2) : perimeter L t ≤ 3 * D := by
    have h0 := hweight (side L t 0)
    have h1 := hweight (side L t 1)
    have h2 := hweight (side L t 2)
    unfold perimeter
    omega
  have hpath : (∑ e : EdgeOf L.base, (L.weight e - 1)) ≤
      D * Fintype.card (Face L.base.toPre 1) := by
    calc
      _ ≤ ∑ _e : EdgeOf L.base, D :=
        Finset.sum_le_sum (fun e _ => Nat.le_trans (Nat.sub_le _ _) (hweight e))
      _ = D * Fintype.card (EdgeOf L.base) := by simp [mul_comm]
  have hvertexCollar :
      (∑ t : Face L.base.toPre 2, (D * perimeter L t + 1)) ≤
        (3 * D ^ 2 + 1) * Fintype.card (Face L.base.toPre 2) := by
    calc
      _ ≤ ∑ _t : Face L.base.toPre 2, (3 * D ^ 2 + 1) := by
        apply Finset.sum_le_sum
        intro t ht
        nlinarith [hperimeter t]
      _ = (3 * D ^ 2 + 1) * Fintype.card (Face L.base.toPre 2) := by
        simp [mul_comm]
  have hvertex :
      Fintype.card (Face (mesh L).toPre 0) ≤
        Fintype.card (Face L.base.toPre 0) +
          D * Fintype.card (Face L.base.toPre 1) +
          (3 * D ^ 2 + 1) * Fintype.card (Face L.base.toPre 2) := by
    rw [card_vertexFaces, hdepth]
    omega
  have hedgePath : (∑ e : EdgeOf L.base, L.weight e) ≤
      D * Fintype.card (Face L.base.toPre 1) := by
    calc
      _ ≤ ∑ _e : EdgeOf L.base, D :=
        Finset.sum_le_sum (fun e _ => hweight e)
      _ = D * Fintype.card (EdgeOf L.base) := by simp [mul_comm]
  have hedgeCollar :
      (∑ t : Face L.base.toPre 2, (3 * D + 1) * perimeter L t) ≤
        (3 * D + 1) * (3 * D) * Fintype.card (Face L.base.toPre 2) := by
    calc
      _ ≤ ∑ _t : Face L.base.toPre 2, ((3 * D + 1) * (3 * D)) := by
        apply Finset.sum_le_sum
        intro t ht
        exact Nat.mul_le_mul_left (3 * D + 1) (hperimeter t)
      _ = (3 * D + 1) * (3 * D) * Fintype.card (Face L.base.toPre 2) := by
        simp [mul_assoc, mul_comm]
  have hedge : Fintype.card (EdgeOf (mesh L)) ≤
      D * Fintype.card (EdgeOf L.base) +
        (3 * D + 1) * (3 * D) * Fintype.card (Face L.base.toPre 2) := by
    rw [card_edges, hdepth]
    dsimp only [EdgeOf]
    dsimp only [EdgeOf] at hedgePath
    omega
  have htriangle : Fintype.card (Face (mesh L).toPre 2) ≤
      (2 * D + 1) * (3 * D) * Fintype.card (Face L.base.toPre 2) := by
    rw [card_triangles, hdepth]
    calc
      _ ≤ ∑ _t : Face L.base.toPre 2, ((2 * D + 1) * (3 * D)) := by
        apply Finset.sum_le_sum
        intro t ht
        exact Nat.mul_le_mul_left (2 * D + 1) (hperimeter t)
      _ = (2 * D + 1) * (3 * D) * Fintype.card (Face L.base.toPre 2) := by
        simp [mul_assoc, mul_comm]
  have hfaces : (mesh L).faces.card ≤
      Fintype.card (Face L.base.toPre 0) +
        2 * D * Fintype.card (Face L.base.toPre 1) +
        (18 * D ^ 2 + 6 * D + 1) * Fintype.card (Face L.base.toPre 2) := by
    calc
      (mesh L).faces.card ≤ Fintype.card (Face (mesh L).toPre 0) +
          Fintype.card (Face (mesh L).toPre 1) +
          Fintype.card (Face (mesh L).toPre 2) :=
        faces_card_le_face_counts (mesh L) (mesh_card_le L)
      _ ≤ Fintype.card (Face L.base.toPre 0) +
          2 * D * Fintype.card (Face L.base.toPre 1) +
          (18 * D ^ 2 + 6 * D + 1) * Fintype.card (Face L.base.toPre 2) := by
        dsimp only [EdgeOf] at hedge
        nlinarith [hvertex, hedge, htriangle]
  have hde : 2 * D * Fintype.card (Face L.base.toPre 1) ≤ 108 * S ^ 2 := by
    have hmul := Nat.mul_le_mul hD hE
    nlinarith
  have hcoeff : 18 * D ^ 2 + 6 * D + 1 ≤ 162 * S ^ 2 + 18 * S + 1 := by
    have hD2 := Nat.mul_le_mul hD hD
    nlinarith
  have htri :
      (18 * D ^ 2 + 6 * D + 1) * Fintype.card (Face L.base.toPre 2) ≤
        (162 * S ^ 2 + 18 * S + 1) * (13 * S) :=
    Nat.mul_le_mul hcoeff hT
  have hS1 : S ≤ S ^ 2 := by
    calc
      S = S * 1 := by simp
      _ ≤ S * S := Nat.mul_le_mul_left S hS
      _ = S ^ 2 := by ring
  have hS2 : S ^ 2 ≤ S ^ 3 := by
    calc
      S ^ 2 = S ^ 2 * 1 := by simp
      _ ≤ S ^ 2 * S := Nat.mul_le_mul_left (S ^ 2) hS
      _ = S ^ 3 := by ring
  calc
    (mesh (plan P)).faces.card = (mesh L).faces.card := by rfl
    _ ≤ 5 * S + 108 * S ^ 2 + (162 * S ^ 2 + 18 * S + 1) * (13 * S) := by
      calc
        _ ≤ Fintype.card (Face L.base.toPre 0) +
            2 * D * Fintype.card (Face L.base.toPre 1) +
            (18 * D ^ 2 + 6 * D + 1) * Fintype.card (Face L.base.toPre 2) := hfaces
        _ ≤ 5 * S + 108 * S ^ 2 +
            (162 * S ^ 2 + 18 * S + 1) * (13 * S) := by
          nlinarith [hV, hde, htri]
    _ ≤ 2500 * S ^ 3 := by nlinarith [hS1, hS2]

end TDA.Simplicial.Localization
