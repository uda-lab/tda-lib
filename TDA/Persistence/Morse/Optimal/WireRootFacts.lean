import TDA.Persistence.Morse.Optimal.WireBoundsBase

set_option autoImplicit false

open TDA.Persistence.Reduction.FiniteInput TDA.Simplicial

namespace TDA.Persistence.Morse.Optimal

private theorem rooted_face_nat_labels {N : ℕ} (s : Finset (Fin N)) :
    (s.map Fin.castSuccEmb).map Fin.valEmbedding = s.image Fin.val := by
  ext x
  simp

private theorem root_spoke_card {N : ℕ} (v : Fin N) :
    ({Fin.castSucc v, Fin.last N} : Finset (Fin (N + 1))).card = 2 :=
  Finset.card_pair (Fin.castSucc_ne_last v)

/-- The padding vertex triple is present in the decoded finite-input face family. -/
theorem input_pad_is_triangle (G : Graph) :
    padFace G ∈
        (TDA.Persistence.Reduction.FiniteInput.faces (input G)).toFinset ∧
      (padFace G).card = 3 := by
  let P := ports G
  let N := Patch.size P
  let t := Patch.tri P (Sum.inr ())
  have htri : t ∈ (Patch.complex P).faces := Patch.tri_mem P (Sum.inr ())
  have hroot : t.map Fin.castSuccEmb ∈ (target G).faces :=
    (mem_rooted_faces (Patch.complex P) _).mpr (Or.inl ⟨t, htri, rfl⟩)
  have hlabels : (t.map Fin.castSuccEmb).map Fin.valEmbedding = padFace G := by
    simpa [padFace, P, t] using rooted_face_nat_labels t
  have hface : padFace G ∈
      (target G).faces.image (fun s => s.map Fin.valEmbedding) := by
    rw [← hlabels]
    exact Finset.mem_image.mpr ⟨t.map Fin.castSuccEmb, hroot, rfl⟩
  constructor
  · rw [input_faces_targetImage G]
    exact hface
  · rw [padFace, Finset.card_image_of_injective _ Fin.val_injective, Patch.tri_card]

/-- Every emitted root spoke is a maximal edge in the decoded finite-input face family. -/
theorem input_spoke_is_maximal (G : Graph) (v : Fin (Patch.size (ports G))) :
    spokeFace G v ∈
        (TDA.Persistence.Reduction.FiniteInput.faces (input G)).toFinset ∧
      ∀ face ∈ (TDA.Persistence.Reduction.FiniteInput.faces (input G)).toFinset,
        spokeFace G v ⊆ face → face = spokeFace G v := by
  let P := ports G
  let N := Patch.size P
  let spoke := ({Fin.castSucc v, Fin.last N} : Finset (Fin (N + 1)))
  have hlabels : spoke.map Fin.valEmbedding = spokeFace G v := by
    ext x
    simp [spoke, spokeFace, rootId, P, N]
  have hspoke : spoke ∈ (target G).faces :=
    (mem_rooted_faces (Patch.complex P) _).mpr (Or.inr (Or.inr ⟨v, rfl⟩))
  have hmem : spokeFace G v ∈
      (target G).faces.image (fun s => s.map Fin.valEmbedding) := by
    rw [← hlabels]
    exact Finset.mem_image.mpr ⟨spoke, hspoke, rfl⟩
  constructor
  · rw [input_faces_targetImage G]
    exact hmem
  · intro face hface hsub
    have htarget : face ∈ (target G).faces.image (fun s => s.map Fin.valEmbedding) := by
      rw [← input_faces_targetImage G]
      exact hface
    rcases Finset.mem_image.mp htarget with ⟨s, hs, hfaceEq⟩
    have hsubMapped : spoke.map Fin.valEmbedding ⊆ s.map Fin.valEmbedding := by
      rw [hlabels, hfaceEq]
      exact hsub
    have hsubFin : spoke ⊆ s := Finset.map_subset_map.mp hsubMapped
    have hroot : Fin.last N ∈ s := hsubFin (by simp [spoke])
    rcases (mem_rooted_faces (Patch.complex P) s).mp hs with
      ⟨t, ht, hOld⟩ | ⟨x, hSingle⟩ | ⟨i, hSpoke⟩
    · rw [hOld] at hroot
      rcases Finset.mem_map.mp hroot with ⟨x, hx, hlast⟩
      have hval := congrArg Fin.val hlast
      simp [N, P] at hval
      omega
    · rw [hSingle] at hsubFin
      have hle := Finset.card_le_card hsubFin
      have hspcard : spoke.card = 2 := by
        change ({Fin.castSucc v, Fin.last N} : Finset (Fin (N + 1))).card = 2
        exact root_spoke_card v
      rw [hspcard, Finset.card_singleton] at hle
      omega
    · rw [hSpoke] at hsubFin hfaceEq
      have hv : Fin.castSucc v ∈
          ({Fin.castSucc i, Fin.last N} : Finset (Fin (N + 1))) :=
        hsubFin (by simp [spoke])
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with hvi | hrootEq
      · have hEq : v = i := (Fin.castSucc_injective N) hvi
        subst i
        rw [← hfaceEq]
        simp [spokeFace, rootId, P]
      · have hval := congrArg Fin.val hrootEq
        simp [N, P] at hval
        omega

end TDA.Persistence.Morse.Optimal
