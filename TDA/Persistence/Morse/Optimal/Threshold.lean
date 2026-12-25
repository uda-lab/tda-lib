import TDA.Persistence.Morse.Optimal.Forward
import TDA.Persistence.Morse.Optimal.Reverse
import Mathlib.Data.Nat.Find

set_option autoImplicit false

open TDA.Simplicial TDA.Persistence.Morse

namespace TDA.Persistence.Morse.Optimal

private theorem pair_add_missed_le_capacity (G : Graph)
    (R : Rel (target G)) (hR : IsAcyclicMatching R) :
    pairs (target G) R + missed (target G) R ≤ capacity G := by
  classical
  let C := Patch.complex (ports G)
  have hdim : ∀ s ∈ C.faces, s.card ≤ 3 := by
    intro s hs
    rcases (Patch.mem_complex (ports G) s).mp ((C.mem_toPre s).mpr hs) with
      ⟨i, t, hne, hsub⟩ | ⟨z, hne, hsub⟩
    · exact (Finset.card_le_card hsub).trans (by rw [Patch.rowEdge_card]; omega)
    · exact (Finset.card_le_card hsub).trans (by rw [Patch.tri_card])
  have hdimRoot : ∀ s ∈ (rooted C).faces, s.card ≤ 3 := rooted_card_le C hdim
  have hverts : lowerCount (target G) R 0 ≤ Patch.size (ports G) := by
    have hnonempty : Nonempty (Face (target G).toPre 0) := by
      have hcard : 0 < Fintype.card (Face (target G).toPre 0) := by
        rw [← Nat.card_eq_fintype_card, card_rooted_vertices C]
        omega
      exact Fintype.card_pos_iff.mp hcard
    have hbound := lowerCount_zero_add_one_le (C := target G) (R := R) hR hnonempty
    rw [card_rooted_vertices C] at hbound
    omega
  have htri : Nat.card (Face (target G).toPre 2) =
      13 * Patch.mass (ports G) + 6 * (G.n + G.edges.length) + 1 := by
    change Nat.card (Face (rooted C).toPre 2) = _
    calc
      Nat.card (Face (rooted C).toPre 2) = Nat.card (Face C.toPre 2) :=
        Nat.card_congr (rootedTriEquiv C).symm
      _ = 13 * Patch.mass (ports G) + 6 * (G.n + G.edges.length) + 1 := by
        exact Patch.card_face_two (ports G)
  calc
    pairs (target G) R + missed (target G) R =
        lowerCount (target G) R 0 +
          (lowerCount (target G) R 1 + missed (target G) R) := by
      rw [pairs_eq_lowerCount (C := target G) (R := R) hdimRoot hR.1]
      omega
    _ = lowerCount (target G) R 0 + Nat.card (Face (target G).toPre 2) := by
      rw [lowerCount_one_add_missed (C := target G) (R := R) hR.1]
    _ ≤ Patch.size (ports G) +
        (13 * Patch.mass (ports G) + 6 * (G.n + G.edges.length) + 1) := by
      rw [htri]
      omega
    _ = capacity G := rfl

/-- A graph has a vertex cover of size at most `k` exactly when its rooted port complex has
an acyclic matching with at least `capacity G - k` pairs. -/
theorem cover_iff_reaches (G : Graph) (k : ℕ) :
    (∃ S : Finset (Fin G.n), covers G S ∧ S.card ≤ k) ↔
      reaches (target G) (capacity G - k) := by
  constructor
  · rintro ⟨S, hcover, hSk⟩
    obtain ⟨R, hR, hcount⟩ := cover_matching G S hcover
    refine ⟨R, hR, ?_⟩
    omega
  · rintro ⟨R, hR, hthreshold⟩
    obtain ⟨S, hcover, hSmissed⟩ := cover_of_matching G R hR
    have hbound := pair_add_missed_le_capacity G R hR
    have hcap : capacity G ≤ pairs (target G) R + k := by omega
    have hmissed : missed (target G) R ≤ k := by omega
    refine ⟨S, hcover, ?_⟩
    exact hSmissed.trans hmissed

/-- A maximum-cardinality acyclic matching determines a minimum vertex cover, with the exact
pair-count and cover-size equality. -/
theorem optimal_pair_count (G : Graph)
    (R : Rel (target G)) (h : IsAcyclicMatching R)
    (best : ∀ Q : Rel (target G), IsAcyclicMatching Q →
      pairs (target G) Q ≤ pairs (target G) R) :
    ∃ S, covers G S ∧ pairs (target G) R + S.card = capacity G ∧
      ∀ U, covers G U → S.card ≤ U.card := by
  obtain ⟨S, hcover, hSmissed⟩ := cover_of_matching G R h
  obtain ⟨Q, hQ, hQcount⟩ := cover_matching G S hcover
  have hbound := pair_add_missed_le_capacity G R h
  have hSbound : S.card ≤ missed (target G) R := hSmissed
  have hupper : pairs (target G) R + S.card ≤ capacity G := by
    calc
      pairs (target G) R + S.card ≤ pairs (target G) R + missed (target G) R :=
        Nat.add_le_add_left hSbound _
      _ ≤ capacity G := hbound
  have hbestQ := best Q hQ
  have hlower : capacity G ≤ pairs (target G) R + S.card := by omega
  have heq : pairs (target G) R + S.card = capacity G := by
    exact le_antisymm hupper hlower
  refine ⟨S, hcover, heq, ?_⟩
  intro U hU
  obtain ⟨Q', hQ', hQ'count⟩ := cover_matching G U hU
  have hbest := best Q' hQ'
  omega

/-- Every finite graph has a globally maximum-cardinality acyclic matching on its rooted port
complex. -/
theorem exists_optimal_matching (G : Graph) :
    ∃ R : Rel (target G), IsAcyclicMatching R ∧
      ∀ Q : Rel (target G), IsAcyclicMatching Q →
        pairs (target G) Q ≤ pairs (target G) R := by
  classical
  let P : ℕ → Prop := fun m =>
    ∃ R : Rel (target G), IsAcyclicMatching R ∧ pairs (target G) R = m
  have hzero : P 0 := by
    refine ⟨fun _ _ => False, isAcyclicMatching_empty, ?_⟩
    simp [pairs]
  have hmax : P (Nat.findGreatest P (capacity G)) :=
    Nat.findGreatest_spec (m := 0) (n := capacity G) (by omega) hzero
  obtain ⟨R, hR, hcount⟩ := hmax
  refine ⟨R, hR, ?_⟩
  intro Q hQ
  have hbound := pair_add_missed_le_capacity G Q hQ
  have hQmem : P (pairs (target G) Q) := ⟨Q, hQ, rfl⟩
  have hQle : pairs (target G) Q ≤ capacity G := by omega
  have hmaxQ := Nat.le_findGreatest hQle hQmem
  rw [hcount]
  exact hmaxQ

end TDA.Persistence.Morse.Optimal
