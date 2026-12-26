import TDA.Persistence.Morse.Optimal.WireBoundsBase

set_option autoImplicit false

open TDA.Persistence.Reduction.FiniteInput TDA.Simplicial

namespace TDA.Persistence.Morse.Optimal

variable {n : ℕ}

private theorem toWire_faces_nodup (G : Graph) (k : ℕ) :
    ((toWire G k).1).Nodup := by
  rw [toWire_faces]
  have hmap :
      ((input G).map Prod.fst).map Finset.sort =
        (input G).map (fun p => p.1.sort) := by
    simp [List.map_map, Function.comp_apply]
  have hinj : Function.Injective (fun s : Finset ℕ => s.sort) := by
    intro s t h
    calc
      s = s.sort.toFinset := by simp
      _ = t.sort.toFinset := by simpa using congrArg List.toFinset h
      _ = t := by simp
  rw [← hmap]
  simpa [TDA.Persistence.Reduction.FiniteInput.faces] using (input_valid G).2.1.map hinj

private theorem face_filter_card (C : FiniteComplex n) (d : ℕ) :
    (C.faces.filter (fun s => decide (s.card = d + 1))).card =
      Nat.card (Face C.toPre d) := by
  classical
  have hset : C.faces.filter (fun s => decide (s.card = d + 1)) =
      (Finset.univ : Finset (Face C.toPre d)).image Subtype.val := by
    ext s
    simp [FiniteComplex.mem_toPre]
  rw [hset, Finset.card_image_of_injective _ Subtype.val_injective]
  simp [Nat.card_eq_fintype_card]

private theorem sorted_face_bucket_length (xs : TDA.Persistence.Reduction.FiniteInput.Input)
    (d : ℕ) :
    ((xs.map (fun p => p.1.sort)).filter (fun face => decide (face.length = d + 1))).length =
      ((xs.map Prod.fst).filter (fun face => decide (face.card = d + 1))).length := by
  have hfilter :
      xs.filter (fun p => decide ((p.1.sort).length = d + 1)) =
        xs.filter (fun p => decide (p.1.card = d + 1)) := by
    apply List.filter_congr
    intro p hp
    simp [Finset.length_sort]
  calc
    ((xs.map (fun p => p.1.sort)).filter (fun face => decide (face.length = d + 1))).length =
        (xs.filter (fun p => decide ((p.1.sort).length = d + 1))).length := by
          simp only [List.filter_map, List.length_map]
          rfl
    _ = (xs.filter (fun p => decide (p.1.card = d + 1))).length := by rw [hfilter]
    _ = ((xs.map Prod.fst).filter (fun face => decide (face.card = d + 1))).length := by
          symm
          simp only [List.filter_map, List.length_map]
          rfl

private theorem input_bucket_to_target (G : Graph) (d : ℕ) :
    ((TDA.Persistence.Reduction.FiniteInput.faces (input G)).filter
      (fun s => decide (s.card = d + 1))).toFinset =
      ((target G).faces.filter (fun s => decide (s.card = d + 1))).image
        (fun s => s.map Fin.valEmbedding) := by
  classical
  ext s
  constructor
  · intro hs
    have hs' : s ∈ (TDA.Persistence.Reduction.FiniteInput.faces (input G)).toFinset :=
      List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hs)).1
    rw [input_faces_targetImage G] at hs'
    rcases Finset.mem_image.mp hs' with ⟨t, ht, rfl⟩
    refine Finset.mem_image.mpr ⟨t, ?_, rfl⟩
    refine Finset.mem_filter.mpr ⟨ht, ?_⟩
    have hcard := (List.mem_filter.mp (List.mem_toFinset.mp hs)).2
    simpa [Finset.card_map] using hcard
  · intro hs
    rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
    have hcard : (t.map Fin.valEmbedding).card = d + 1 := by
      simpa [Finset.card_map] using (Finset.mem_filter.mp ht).2
    apply List.mem_toFinset.mpr
    apply List.mem_filter.mpr
    constructor
    · have hmem : (t.map Fin.valEmbedding) ∈
          (TDA.Persistence.Reduction.FiniteInput.faces (input G)).toFinset := by
        rw [input_faces_targetImage G]
        exact Finset.mem_image.mpr ⟨t, (Finset.mem_filter.mp ht).1, rfl⟩
      exact List.mem_toFinset.mp hmem
    · simpa using hcard

private theorem toWire_bucket_card (G : Graph) (k d : ℕ) :
    (((toWire G k).1.filter (fun face => decide (face.length = d + 1))).length) =
      Nat.card (Face (target G).toPre d) := by
  classical
  have hlen :
      ((toWire G k).1.filter (fun face => decide (face.length = d + 1))).length =
        ((TDA.Persistence.Reduction.FiniteInput.faces (input G)).filter
          (fun face => decide (face.card = d + 1))).length := by
    rw [toWire_faces]
    simpa [TDA.Persistence.Reduction.FiniteInput.faces] using
      sorted_face_bucket_length (input G) d
  calc
    _ = ((TDA.Persistence.Reduction.FiniteInput.faces (input G)).filter
        (fun face => decide (face.card = d + 1))).length := hlen
    _ = ((TDA.Persistence.Reduction.FiniteInput.faces (input G)).filter
        (fun face => decide (face.card = d + 1))).toFinset.card := by
      symm
      exact List.toFinset_card_of_nodup ((input_valid G).2.1.filter _)
    _ = ((target G).faces.filter (fun face => decide (face.card = d + 1))).card := by
      rw [input_bucket_to_target]
      rw [Finset.card_image_of_injective _ (Finset.map_injective Fin.valEmbedding)]
    _ = Nat.card (Face (target G).toPre d) := face_filter_card (target G) d

private theorem rooted_edge_card (C : FiniteComplex n) :
    Nat.card (Face (rooted C).toPre 1) = Nat.card (Face C.toPre 1) + n := by
  classical
  have hset : ((rooted C).faces.filter (fun s => decide (s.card = 2))) =
      (C.faces.filter (fun s => decide (s.card = 2))).image
        (fun s => s.map Fin.castSuccEmb) ∪
      (Finset.univ : Finset (Fin n)).image
        (fun i => ({Fin.castSucc i, Fin.last n} : Finset (Fin (n + 1)))) := by
    ext s
    constructor
    · intro hs
      have hmem := (Finset.mem_filter.mp hs).1
      have hcard := (Finset.mem_filter.mp hs).2
      rcases (mem_rooted_faces C s).mp hmem with ⟨t, ht, rfl⟩ | ⟨v, rfl⟩ | ⟨i, rfl⟩
      ·
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
          ⟨t, Finset.mem_filter.mpr ⟨ht, by simpa [Finset.card_map] using hcard⟩, rfl⟩))
      · simp at hcard
      ·
        exact Finset.mem_union.mpr
          (Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
    · intro hs
      rcases Finset.mem_union.mp hs with hold | hspoke
      · rcases Finset.mem_image.mp hold with ⟨t, ht, rfl⟩
        have htmem := (Finset.mem_filter.mp ht).1
        have htcard := (Finset.mem_filter.mp ht).2
        exact Finset.mem_filter.mpr
          ⟨(mem_rooted_faces C _).mpr (Or.inl ⟨t, htmem, rfl⟩),
            by simpa [Finset.card_map] using htcard⟩
      · rcases Finset.mem_image.mp hspoke with ⟨i, hi, rfl⟩
        exact Finset.mem_filter.mpr
          ⟨(mem_rooted_faces C _).mpr (Or.inr (Or.inr ⟨i, rfl⟩)), by simp⟩
  have hdisj : Disjoint
      ((C.faces.filter (fun s => decide (s.card = 2))).image
        (fun s => s.map Fin.castSuccEmb))
      ((Finset.univ : Finset (Fin n)).image
        (fun i => ({Fin.castSucc i, Fin.last n} : Finset (Fin (n + 1))))) := by
    rw [Finset.disjoint_left]
    intro s hsOld hsSpoke
    rcases Finset.mem_image.mp hsOld with ⟨t, ht, rfl⟩
    rcases Finset.mem_image.mp hsSpoke with ⟨i, hi, heq⟩
    have hroot : Fin.last n ∈ t.map Fin.castSuccEmb := by rw [← heq]; simp
    rcases Finset.mem_map.mp hroot with ⟨v, hv, heqv⟩
    have hval := congrArg Fin.val heqv
    simp at hval
    omega
  calc
    Nat.card (Face (rooted C).toPre 1) =
        ((rooted C).faces.filter (fun s => decide (s.card = 2))).card :=
      (face_filter_card (rooted C) 1).symm
    _ = ((C.faces.filter (fun s => decide (s.card = 2))).image
          (fun s => s.map Fin.castSuccEmb)).card +
        ((Finset.univ : Finset (Fin n)).image
          (fun i => ({Fin.castSucc i, Fin.last n} : Finset (Fin (n + 1))))).card := by
      rw [hset, Finset.card_union_of_disjoint hdisj]
    _ = Nat.card (Face C.toPre 1) + n := by
      rw [Finset.card_image_of_injective _ (Finset.map_injective Fin.castSuccEmb),
        face_filter_card, Finset.card_image_of_injective _ (by
          intro i j h
          have hi : Fin.castSucc i ∈ ({Fin.castSucc j, Fin.last n} : Finset (Fin (n + 1))) := by
            change {Fin.castSucc i, Fin.last n} = {Fin.castSucc j, Fin.last n} at h
            rw [← h]
            simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with hij | hroot
          · exact (Fin.castSucc_injective n) hij
          · have hval := congrArg Fin.val hroot
            simp at hval
            omega), Finset.card_univ, Fintype.card_fin]

theorem toWire_vertices_count (G : Graph) (k : ℕ) :
    ((toWire G k).1.filter (fun face => decide (face.length = 1))).length =
      12 * G.n + 51 * G.edges.length + 4 := by
  calc
    _ = Nat.card (Face (target G).toPre 0) := toWire_bucket_card G k 0
    _ = Patch.size (ports G) + 1 := by
      simpa [target] using card_rooted_vertices (Patch.complex (ports G))
    _ = 12 * G.n + 51 * G.edges.length + 4 := by
      change rootId G + 1 = _
      rw [rootId_eq G]

theorem toWire_edges_count (G : Graph) (k : ℕ) :
    ((toWire G k).1.filter (fun face => decide (face.length = 2))).length =
      42 * G.n + 246 * G.edges.length + 6 := by
  calc
    _ = Nat.card (Face (target G).toPre 1) := toWire_bucket_card G k 1
    _ = Nat.card (Face (Patch.complex (ports G)).toPre 1) + Patch.size (ports G) := by
      simpa [target] using rooted_edge_card (Patch.complex (ports G))
    _ = 42 * G.n + 246 * G.edges.length + 6 := by
      rw [Patch.card_face_one, mass_ports G, Patch.size, mass_ports G]
      omega

theorem toWire_triangles_count (G : Graph) (k : ℕ) :
    ((toWire G k).1.filter (fun face => decide (face.length = 3))).length =
      19 * G.n + 136 * G.edges.length + 1 := by
  calc
    _ = Nat.card (Face (target G).toPre 2) := toWire_bucket_card G k 2
    _ = Nat.card (Face (Patch.complex (ports G)).toPre 2) :=
      Nat.card_congr (rootedTriEquiv (Patch.complex (ports G))).symm
    _ = 19 * G.n + 136 * G.edges.length + 1 := by
      rw [Patch.card_face_two, mass_ports G]
      omega

private theorem bucket_aggregates (faces : List (List ℕ))
    (hfaces : ∀ face ∈ faces, face.length = 1 ∨ face.length = 2 ∨ face.length = 3) :
    faces.length = (faces.filter (fun face => decide (face.length = 1))).length +
      (faces.filter (fun face => decide (face.length = 2))).length +
      (faces.filter (fun face => decide (face.length = 3))).length ∧
    (faces.map List.length).sum =
      (faces.filter (fun face => decide (face.length = 1))).length +
        2 * (faces.filter (fun face => decide (face.length = 2))).length +
        3 * (faces.filter (fun face => decide (face.length = 3))).length := by
  induction faces with
  | nil => simp
  | cons face faces ih =>
      have hf := hfaces face (by simp)
      have htail : ∀ x ∈ faces, x.length = 1 ∨ x.length = 2 ∨ x.length = 3 := by
        intro x hx
        exact hfaces x (by simp [hx])
      obtain ⟨hrec, hids⟩ := ih htail
      rcases hf with h1 | h2 | h3
      · constructor <;> simp [h1, hrec, hids] <;> omega
      · constructor <;> simp [h2, hrec, hids] <;> omega
      · constructor <;> simp [h3, hrec, hids] <;> omega

private theorem toWire_face_length_cases (G : Graph) (k : ℕ) (face : List ℕ)
    (hface : face ∈ (toWire G k).1) :
    face.length = 1 ∨ face.length = 2 ∨ face.length = 3 := by
  rcases toWire_face_length_bounds G k face hface with ⟨hlo, hhi⟩
  omega

theorem toWire_record_count (G : Graph) (k : ℕ) :
    (toWire G k).1.length = 73 * G.n + 433 * G.edges.length + 11 := by
  have hagg := (bucket_aggregates (toWire G k).1 (fun face hface =>
    toWire_face_length_cases G k face hface)).1
  rw [toWire_vertices_count, toWire_edges_count, toWire_triangles_count] at hagg
  omega

theorem toWire_id_count (G : Graph) (k : ℕ) :
    ((toWire G k).1.map List.length).sum =
      153 * G.n + 951 * G.edges.length + 19 := by
  have hagg := (bucket_aggregates (toWire G k).1 (fun face hface =>
    toWire_face_length_cases G k face hface)).2
  rw [toWire_vertices_count, toWire_edges_count, toWire_triangles_count] at hagg
  omega

end TDA.Persistence.Morse.Optimal
