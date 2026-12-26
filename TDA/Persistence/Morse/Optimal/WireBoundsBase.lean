import TDA.Persistence.Morse.Optimal.WireCore

set_option autoImplicit false

open TDA.Persistence.Reduction.FiniteInput TDA.Simplicial

namespace TDA.Persistence.Morse.Optimal

/-- The final vertex label reserved for the root of the serialized graph. -/
def rootId (G : Graph) : ℕ := Patch.size (ports G)

/-- The three vertex labels of the padding triangle. -/
def padFace (G : Graph) : Finset ℕ :=
  (Patch.tri (ports G) (Sum.inr ())).image Fin.val

/-- The natural-number labels of the root spoke at vertex `v`. -/
def spokeFace (G : Graph) (v : Fin (Patch.size (ports G))) : Finset ℕ :=
  {v.val, rootId G}

/-- The root label is the patch size and has the exact B7 input-size formula. -/
theorem rootId_eq (G : Graph) :
    rootId G = 12 * G.n + 51 * G.edges.length + 3 := by
  unfold rootId Patch.size
  rw [mass_ports]
  omega

/-- The matching capacity has the exact natural-number formula. -/
theorem capacity_eq (G : Graph) :
    capacity G = 31 * G.n + 187 * G.edges.length + 4 := by
  unfold capacity Patch.size
  rw [mass_ports]
  omega

/-- Every serialized natural label is at most the appended root label. -/
theorem toWire_ids_le_root (G : Graph) (k : ℕ) :
    ∀ face ∈ (toWire G k).1, ∀ id ∈ face, id ≤ rootId G := by
  intro face hface id hid
  rcases List.mem_map.mp hface with ⟨p, hp, rfl⟩
  have hinput : p.1 ∈ TDA.Persistence.Reduction.FiniteInput.faces (input G) :=
    List.mem_map.mpr ⟨p, hp, rfl⟩
  have hinput' : p.1 ∈
      (TDA.Persistence.Reduction.FiniteInput.faces (input G)).toFinset :=
    List.mem_toFinset.mpr hinput
  rw [input_faces_targetImage G] at hinput'
  rcases Finset.mem_image.mp hinput' with ⟨s, hs, hfaceEq⟩
  have hid' : id ∈ s.map Fin.valEmbedding := by
    simpa [hfaceEq] using hid
  rcases Finset.mem_map.mp hid' with ⟨x, hx, hxid⟩
  subst id
  change x.val ≤ Patch.size (ports G)
  omega

/-- Every emitted face is nonempty and has at most three vertices. -/
theorem toWire_face_length_bounds (G : Graph) (k : ℕ) :
    ∀ face ∈ (toWire G k).1, 1 ≤ face.length ∧ face.length ≤ 3 := by
  intro face hface
  rcases List.mem_map.mp hface with ⟨p, hp, rfl⟩
  rcases List.mem_iff_get.mp hp with ⟨i, rfl⟩
  simpa using input_face_card_bounds G i

end TDA.Persistence.Morse.Optimal
