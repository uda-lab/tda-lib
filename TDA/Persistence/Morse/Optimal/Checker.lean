import TDA.Persistence.Morse.Optimal.Threshold
import TDA.Simplicial.Patch.Emit
import TDA.Persistence.Morse.FiniteInputMatching

set_option autoImplicit false

open TDA.Persistence.Reduction.FiniteInput TDA.Simplicial

namespace TDA.Persistence.Morse.Optimal

private def sparseInput (G : Graph) : Patch.Sparse where
  r := G.n + 2 * G.edges.length
  cols := List.ofFn (ports G).rows

private theorem sparseInput_rows (G : Graph) (j : Fin (G.n + G.edges.length)) :
    (sparseInput G).ports.rows
      (Fin.cast (by simp [sparseInput]) j) = (ports G).rows j := by
  simp [sparseInput, Patch.Sparse.ports]
  congr 1

private theorem patchFaceLabels_congr {r c d : ℕ}
    (P : Patch.Ports r c) (Q : Patch.Ports r d) (h : c = d)
    (hrows : ∀ j : Fin c, Q.rows (Fin.cast h j) = P.rows j) :
    (Patch.complex Q).faces.image (fun s => s.map Fin.valEmbedding) =
      (Patch.complex P).faces.image (fun s => s.map Fin.valEmbedding) := by
  subst d
  have hPQ : P = Q := by
    cases P with
    | mk p =>
      cases Q with
      | mk q =>
        have hpq : p = q := by
          funext j
          simpa using (hrows j).symm
        cases hpq
        rfl
  cases hPQ
  rfl

private theorem finset_val_map {n : ℕ} (s : Finset (Fin n)) :
    s.image Fin.val = s.map Fin.valEmbedding := by
  ext x
  simp

private theorem decodedFaces_graph (G : Graph) :
    (Patch.decoded (sparseInput G)).toFinset =
      (Patch.complex (ports G)).faces.image (fun s => s.image Fin.val) := by
  calc
    (Patch.decoded (sparseInput G)).toFinset =
        (Patch.complex (sparseInput G).ports).faces.image (fun s => s.image Fin.val) :=
      Patch.decoded_faces (sparseInput G)
    _ = (Patch.complex (sparseInput G).ports).faces.image
        (fun s => s.map Fin.valEmbedding) := by
      congr 1
      funext s
      exact finset_val_map s
    _ = (Patch.complex (ports G)).faces.image (fun s => s.map Fin.valEmbedding) := by
      exact patchFaceLabels_congr (ports G) (sparseInput G).ports
        (by simp [sparseInput]) (sparseInput_rows G)
    _ = (Patch.complex (ports G)).faces.image (fun s => s.image Fin.val) := by
      congr 1
      funext s
      exact (finset_val_map s).symm

private theorem castSucc_label_map {n : ℕ} (s : Finset (Fin n)) :
    (s.map Fin.castSuccEmb).map Fin.valEmbedding = s.map Fin.valEmbedding := by
  ext x
  simp

private def spokeInputFaces (N : ℕ) : List (Finset ℕ) :=
  (List.range N).map fun i => ({i, N} : Finset ℕ)

private theorem mem_spokeInputFaces {N : ℕ} {s : Finset ℕ} :
    s ∈ spokeInputFaces N ↔ ∃ i : Fin N, s = {i.val, N} := by
  constructor
  · intro hs
    rcases List.mem_map.mp hs with ⟨i, hi, hsi⟩
    exact ⟨⟨i, List.mem_range.mp hi⟩, hsi.symm⟩
  · rintro ⟨i, rfl⟩
    apply List.mem_map.mpr
    exact ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩

/-- The decoded patch faces, root singleton, and rooted spokes for a graph. -/
def rootedInputFaces (G : Graph) : List (Finset ℕ) :=
  let N := Patch.size (ports G)
  (Patch.decoded (sparseInput G) ++ [{N}]) ++ spokeInputFaces N

private theorem decoded_label_lt (G : Graph) {face : Finset ℕ}
    (hface : face ∈ Patch.decoded (sparseInput G)) {x : ℕ} (hx : x ∈ face) :
    x < Patch.size (ports G) := by
  have hdecoded : face ∈ (Patch.decoded (sparseInput G)).toFinset :=
    List.mem_toFinset.mpr hface
  rw [decodedFaces_graph G] at hdecoded
  rcases Finset.mem_image.mp hdecoded with ⟨t, ht, rfl⟩
  rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
  exact v.isLt

private theorem spokeInputFaces_nodup (N : ℕ) : (spokeInputFaces N).Nodup := by
  unfold spokeInputFaces
  have hrange : (List.range N).Nodup := List.nodup_range
  apply hrange.map_on
  intro i hi j hj hij
  have hiN : i < N := List.mem_range.mp hi
  have hmem : i ∈ ({j, N} : Finset ℕ) := by
    rw [← hij]
    simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h
  · exact h
  · omega

private theorem rootedInputFaces_nodup (G : Graph) : (rootedInputFaces G).Nodup := by
  classical
  let N := Patch.size (ports G)
  have hfirst : (Patch.decoded (sparseInput G) ++ [{N}]).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨Patch.decoded_nodup _, by simp, ?_⟩
    intro a ha b hb hab
    simp only [List.mem_singleton] at hb
    subst b
    have hN : N ∈ a := by rw [hb]; simp [N]
    have hlt := decoded_label_lt G ha hN
    omega
  apply List.nodup_append.mpr
  refine ⟨hfirst, spokeInputFaces_nodup N, ?_⟩
  intro a ha b hb hab
  obtain ⟨i, hbi⟩ := mem_spokeInputFaces.mp hb
  have hmem : i.val ∈ b := by rw [hbi]; simp
  simp only [List.mem_append, List.mem_singleton] at ha
  rcases ha with ha | ha
  · have hmemB : N ∈ b := by rw [hbi]; simp [N]
    have hmemA : N ∈ a := by rw [hab]; exact hmemB
    have hlt := decoded_label_lt G ha hmemA
    omega
  · have hbeq : b = {N} := hab.symm.trans ha
    rw [hbeq] at hmem
    simp only [Finset.mem_singleton] at hmem
    omega

private theorem rootedInputFaces_toFinset (G : Graph) :
    (rootedInputFaces G).toFinset =
      (target G).faces.image (fun s => s.map Fin.valEmbedding) := by
  classical
  let N := Patch.size (ports G)
  ext s
  rw [List.mem_toFinset, rootedInputFaces]
  simp only [List.mem_append, List.mem_singleton, Finset.mem_image]
  constructor
  · rintro ((hdecode | rroot) | hspoke)
    · have hdecoded : s ∈ (Patch.decoded (sparseInput G)).toFinset :=
        List.mem_toFinset.mpr hdecode
      rw [decodedFaces_graph G] at hdecoded
      rcases Finset.mem_image.mp hdecoded with ⟨t, ht, hst⟩
      subst s
      refine ⟨t.map Fin.castSuccEmb, (mem_rooted_faces _ _).2 (Or.inl ⟨t, ht, rfl⟩), ?_⟩
      calc
        _ = t.map Fin.valEmbedding := castSucc_label_map t
        _ = t.image Fin.val := (finset_val_map t).symm
    · subst s
      refine ⟨{Fin.last N}, (mem_rooted_faces _ _).2
        (Or.inr (Or.inl ⟨Fin.last N, rfl⟩)), ?_⟩
      ext x
      simp [N]
    · obtain ⟨i, hspokeEq⟩ := mem_spokeInputFaces.mp hspoke
      rw [hspokeEq]
      refine ⟨{Fin.castSucc i, Fin.last N}, (mem_rooted_faces _ _).2
        (Or.inr (Or.inr ⟨i, rfl⟩)), ?_⟩
      ext x
      simp [N]
  · rintro ⟨t, ht, rfl⟩
    rcases (mem_rooted_faces _ _).mp ht with ⟨u, hu, rfl⟩ | ⟨v, rfl⟩ | ⟨i, rfl⟩
    · have hdecoded : u.image Fin.val ∈ (Patch.decoded (sparseInput G)).toFinset := by
        rw [decodedFaces_graph G]
        exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
      rw [castSucc_label_map, (finset_val_map u).symm]
      exact Or.inl (Or.inl (List.mem_toFinset.mp hdecoded))
    · cases v using Fin.lastCases with
      | last =>
          exact Or.inl (Or.inr (by ext x; simp))
      | cast i =>
          have hsingle : {i} ∈ (Patch.complex (ports G)).faces :=
            Patch.singleton_mem (ports G) i
          have hdecoded : {i.val} ∈ (Patch.decoded (sparseInput G)).toFinset := by
            rw [decodedFaces_graph G]
            exact Finset.mem_image.mpr ⟨{i}, hsingle, by ext x; simp⟩
          exact Or.inl (Or.inl (by simpa using List.mem_toFinset.mp hdecoded))
    · exact Or.inr (mem_spokeInputFaces.mpr ⟨i, by ext x; simp⟩)

/-- Keep the faces of one cardinality in their original order. -/
def cardinalityBucket (faces : List (Finset ℕ)) (card : ℕ) : List (Finset ℕ) :=
  faces.filter fun face => decide (face.card = card)

private theorem mem_cardinalityBucket (faces : List (Finset ℕ)) (card : ℕ)
    {face : Finset ℕ} :
    face ∈ cardinalityBucket faces card ↔ face ∈ faces ∧ face.card = card := by
  simp [cardinalityBucket]

/-- Order the rooted patch faces by cardinality, preserving stream order within each bucket. -/
def orderedFaces (G : Graph) : List (Finset ℕ) :=
  (cardinalityBucket (rootedInputFaces G) 1 ++
    cardinalityBucket (rootedInputFaces G) 2) ++
      cardinalityBucket (rootedInputFaces G) 3

/-- The rooted patch faces, sorted by dimension and assigned the constant grade zero. -/
def input (G : Graph) : TDA.Persistence.Reduction.FiniteInput.Input :=
  (orderedFaces G).map fun face => (face, (0 : ℤ))

private theorem rootedInputFaces_card_bounds (G : Graph) {face : Finset ℕ}
    (hface : face ∈ rootedInputFaces G) : 1 ≤ face.card ∧ face.card ≤ 3 := by
  have htarget : face ∈ (target G).faces.image (fun s => s.map Fin.valEmbedding) := by
    rw [← rootedInputFaces_toFinset G]
    exact List.mem_toFinset.mpr hface
  rcases Finset.mem_image.mp htarget with ⟨s, hs, rfl⟩
  have hnonempty : s.Nonempty := (target G).nonempty s hs
  have hdim : ∀ t ∈ (Patch.complex (ports G)).faces, t.card ≤ 3 := by
    intro t ht
    exact Patch.card_le_three_of_mem (ports G) ht
  have hcard : s.card ≤ 3 := by
    change s ∈ (rooted (Patch.complex (ports G))).faces at hs
    exact rooted_card_le (Patch.complex (ports G)) hdim s hs
  rw [Finset.card_map]
  exact ⟨Finset.card_pos.mpr hnonempty, hcard⟩

private theorem cardinalityBucket_disjoint (faces : List (Finset ℕ))
    {m n : ℕ} (hmn : m ≠ n) {face : Finset ℕ}
    (hm : face ∈ cardinalityBucket faces m) (hn : face ∈ cardinalityBucket faces n) :
    False := by
  have hmc := (mem_cardinalityBucket faces m).mp hm
  have hnc := (mem_cardinalityBucket faces n).mp hn
  exact hmn (hmc.2.symm.trans hnc.2)

private theorem cardinalityBucket_pairwise (faces : List (Finset ℕ)) (card : ℕ) :
    (cardinalityBucket faces card).Pairwise (fun a b => a.card ≤ b.card) := by
  apply List.pairwise_iff_get.2
  intro i j hij
  have hi := (mem_cardinalityBucket faces card).mp (List.get_mem _ i)
  have hj := (mem_cardinalityBucket faces card).mp (List.get_mem _ j)
  omega

private theorem orderedFaces_pairwise_card (G : Graph) :
    (orderedFaces G).Pairwise (fun a b => a.card ≤ b.card) := by
  let faces := rootedInputFaces G
  let b1 := cardinalityBucket faces 1
  let b2 := cardinalityBucket faces 2
  let b3 := cardinalityBucket faces 3
  have h12 : (b1 ++ b2).Pairwise (fun a b => a.card ≤ b.card) := by
    rw [List.pairwise_append]
    refine ⟨cardinalityBucket_pairwise faces 1, cardinalityBucket_pairwise faces 2, ?_⟩
    intro a ha b hb
    have hca := (mem_cardinalityBucket faces 1).mp ha
    have hcb := (mem_cardinalityBucket faces 2).mp hb
    omega
  change ((b1 ++ b2) ++ b3).Pairwise (fun a b => a.card ≤ b.card)
  rw [List.pairwise_append]
  refine ⟨h12, cardinalityBucket_pairwise faces 3, ?_⟩
  intro a ha b hb
  have hcb := (mem_cardinalityBucket faces 3).mp hb
  simp only [List.mem_append] at ha
  rcases ha with ha | ha
  · have hca := (mem_cardinalityBucket faces 1).mp ha
    omega
  · have hca := (mem_cardinalityBucket faces 2).mp ha
    omega

private theorem orderedFaces_nodup (G : Graph) : (orderedFaces G).Nodup := by
  let faces := rootedInputFaces G
  let b1 := cardinalityBucket faces 1
  let b2 := cardinalityBucket faces 2
  let b3 := cardinalityBucket faces 3
  have h1 : b1.Nodup := (rootedInputFaces_nodup G).filter _
  have h2 : b2.Nodup := (rootedInputFaces_nodup G).filter _
  have h3 : b3.Nodup := (rootedInputFaces_nodup G).filter _
  have h12 : (b1 ++ b2).Nodup := by
    rw [List.nodup_append]
    refine ⟨h1, h2, ?_⟩
    intro a ha b hb hab
    subst b
    exact (cardinalityBucket_disjoint faces (by omega) ha hb).elim
  change ((b1 ++ b2) ++ b3).Nodup
  rw [List.nodup_append]
  refine ⟨h12, h3, ?_⟩
  intro a ha b hb hab
  subst b
  simp only [List.mem_append] at ha
  rcases ha with ha | ha
  · exact (cardinalityBucket_disjoint faces (by omega) ha hb).elim
  · exact (cardinalityBucket_disjoint faces (by omega) ha hb).elim

private theorem orderedFaces_toFinset (G : Graph) :
    (orderedFaces G).toFinset = (rootedInputFaces G).toFinset := by
  ext face
  simp only [orderedFaces, List.mem_toFinset, List.mem_append, mem_cardinalityBucket]
  constructor
  · rintro ((⟨hface, _⟩ | ⟨hface, _⟩) | ⟨hface, _⟩)
    · exact hface
    · exact hface
    · exact hface
  · intro hface
    have hb := rootedInputFaces_card_bounds G hface
    rcases (show face.card = 1 ∨ face.card = 2 ∨ face.card = 3 by omega) with h1 | h2 | h3
    · exact Or.inl (Or.inl ⟨hface, h1⟩)
    · exact Or.inl (Or.inr ⟨hface, h2⟩)
    · exact Or.inr ⟨hface, h3⟩

private theorem orderedFaces_targetImage (G : Graph) {face : Finset ℕ}
    (hface : face ∈ orderedFaces G) :
    face ∈ (target G).faces.image (fun s => s.map Fin.valEmbedding) := by
  have hset : face ∈ (orderedFaces G).toFinset := List.mem_toFinset.mpr hface
  rw [orderedFaces_toFinset G, rootedInputFaces_toFinset G] at hset
  exact hset

private theorem targetImage_subface (G : Graph) {face subface : Finset ℕ}
    (hface : face ∈ (target G).faces.image (fun s => s.map Fin.valEmbedding))
    (hsub : subface ⊆ face) (hne : subface.Nonempty) :
    subface ∈ (target G).faces.image (fun s => s.map Fin.valEmbedding) := by
  rcases Finset.mem_image.mp hface with ⟨s, hs, rfl⟩
  obtain ⟨t, hts, rfl⟩ := Finset.subset_map_iff.mp hsub
  exact Finset.mem_image.mpr
    ⟨t, (target G).downClosed hs (Finset.map_nonempty.mp hne) hts, rfl⟩

private theorem input_faces (G : Graph) :
    TDA.Persistence.Reduction.FiniteInput.faces (input G) = orderedFaces G := by
  change ((orderedFaces G).map (fun face => (face, (0 : ℤ)))).map Prod.fst = orderedFaces G
  apply List.ext_get
  · simp
  · intro i hi hj
    simp

private theorem input_position_face_mem (G : Graph) (i : Fin (input G).length) :
    ((input G).get i).1 ∈ orderedFaces G := by
  have hmem : ((input G).get i).1 ∈
      TDA.Persistence.Reduction.FiniteInput.faces (input G) := by
    change ((input G).get i).1 ∈ (input G).map Prod.fst
    exact List.mem_map.mpr ⟨(input G).get i, List.get_mem _ i, rfl⟩
  simpa [input_faces] using hmem

/-- Every position in the rooted finite input is a nonempty face of dimension at most two. -/
theorem input_face_card_bounds (G : Graph) (i : Fin (input G).length) :
    1 ≤ ((input G).get i).1.card ∧ ((input G).get i).1.card ≤ 3 := by
  have hface : ((input G).get i).1 ∈ orderedFaces G := input_position_face_mem G i
  have hset : ((input G).get i).1 ∈ (orderedFaces G).toFinset :=
    List.mem_toFinset.mpr hface
  rw [orderedFaces_toFinset G] at hset
  exact rootedInputFaces_card_bounds G (List.mem_toFinset.mp hset)

private def orderedIndexOf (G : Graph) (xs : TDA.Persistence.Reduction.FiniteInput.Input)
    (hxs : xs = (orderedFaces G).map fun face => (face, (0 : ℤ)))
    (i : Fin xs.length) : Fin (orderedFaces G).length := by
  exact ⟨i.val, by simpa only [hxs, List.length_map] using i.isLt⟩

private theorem mappedInput_get_face (G : Graph)
    (xs : TDA.Persistence.Reduction.FiniteInput.Input)
    (hxs : xs = (orderedFaces G).map fun face => (face, (0 : ℤ)))
    (i : Fin xs.length) :
    (xs.get i).1 = (orderedFaces G).get (orderedIndexOf G xs hxs i) := by
  cases hxs
  simp [orderedIndexOf]

private theorem mappedInput_grade_zero (G : Graph)
    (xs : TDA.Persistence.Reduction.FiniteInput.Input)
    (hxs : xs = (orderedFaces G).map fun face => (face, (0 : ℤ)))
    (i : Fin xs.length) : (xs.get i).2 = 0 := by
  cases hxs
  simp only [List.get_eq_getElem, List.getElem_map]

private theorem valid_of_mappedInput (G : Graph)
    (xs : TDA.Persistence.Reduction.FiniteInput.Input)
    (hxs : xs = (orderedFaces G).map fun face => (face, (0 : ℤ))) :
    TDA.Persistence.Reduction.FiniteInput.Valid xs := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hface : (xs.get i).1 ∈ orderedFaces G := by
      rw [mappedInput_get_face G xs hxs i]
      exact List.get_mem _ (orderedIndexOf G xs hxs i)
    simp only [orderedFaces, List.mem_append, mem_cardinalityBucket] at hface
    rcases hface with ((⟨_, hcard⟩ | ⟨_, hcard⟩) | ⟨_, hcard⟩)
    · exact Finset.card_pos.mp (by omega)
    · exact Finset.card_pos.mp (by omega)
    · exact Finset.card_pos.mp (by omega)
  · change (xs.map Prod.fst).Nodup
    rw [hxs]
    simpa only [List.map_map, Function.comp_def, Prod.fst, List.map_id'] using
      orderedFaces_nodup G
  · intro i subface hsub hne
    let oi := orderedIndexOf G xs hxs i
    have hface : (orderedFaces G).get oi ∈ orderedFaces G := List.get_mem _ oi
    have htarget := orderedFaces_targetImage G hface
    have hEq : (xs.get i).1 = (orderedFaces G).get oi := mappedInput_get_face G xs hxs i
    have hsubInput : subface ⊆ (xs.get i).1 := Finset.mem_powerset.mp hsub
    have hsub' : subface ⊆ (orderedFaces G).get oi := by
      intro x hx
      have hxInput := hsubInput hx
      rw [hEq] at hxInput
      exact hxInput
    have hsubTarget := targetImage_subface G htarget hsub' hne
    have hsubList : subface ∈ (orderedFaces G).toFinset := by
      rw [orderedFaces_toFinset G, rootedInputFaces_toFinset G]
      exact hsubTarget
    change subface ∈ xs.map Prod.fst
    rw [hxs]
    simpa only [List.map_map, Function.comp_def, Prod.fst, List.map_id'] using
      (List.mem_toFinset.mp hsubList)
  · intro i j hsubset
    have hstrict := Finset.card_lt_card hsubset
    by_contra hnot
    have hji : j.val ≤ i.val := Nat.le_of_not_gt hnot
    rcases hji.eq_or_lt with heq | hjlt
    · have hij : i = j := Fin.ext heq.symm
      subst j
      exact (Finset.ssubset_iff_subset_ne.mp hsubset).2 rfl
    · have hback := (List.pairwise_iff_get.mp (orderedFaces_pairwise_card G))
        (orderedIndexOf G xs hxs j) (orderedIndexOf G xs hxs i)
        (by simpa [orderedIndexOf] using hjlt)
      have hEqJ : (xs.get j).1 = (orderedFaces G).get (orderedIndexOf G xs hxs j) :=
        mappedInput_get_face G xs hxs j
      have hEqI : (xs.get i).1 = (orderedFaces G).get (orderedIndexOf G xs hxs i) :=
        mappedInput_get_face G xs hxs i
      rw [← hEqJ, ← hEqI] at hback
      omega
  · intro i j hij
    rw [mappedInput_grade_zero G xs hxs i, mappedInput_grade_zero G xs hxs j]

/-- The explicit rooted stream is a valid finite input for the constant-grade checker. -/
theorem input_valid (G : Graph) :
    TDA.Persistence.Reduction.FiniteInput.Valid (input G) := by
  exact valid_of_mappedInput G (input G) rfl

/-- The finite-input faces are exactly the rooted target faces under natural-number labels. -/
theorem input_faces_targetImage (G : Graph) :
    (TDA.Persistence.Reduction.FiniteInput.faces (input G)).toFinset =
      (target G).faces.image (fun s => s.map Fin.valEmbedding) := by
  calc
    _ = (orderedFaces G).toFinset := by rw [input_faces]
    _ = (rootedInputFaces G).toFinset := orderedFaces_toFinset G
    _ = (target G).faces.image (fun s => s.map Fin.valEmbedding) :=
      rootedInputFaces_toFinset G

private noncomputable def targetInputEquiv (G : Graph) :
    FaceOf (target G) ≃
      TDA.Simplicial.TotalFace
        (TDA.Persistence.Reduction.FiniteInput.complex (input G) (input_valid G)) :=
  Equiv.ofBijective
    (fun s => ⟨s.val.map Fin.valEmbedding, by
      apply (TDA.Persistence.Reduction.FiniteInput.mem_complex
        (input G) (input_valid G) _).2
      have hm : s.val.map Fin.valEmbedding ∈
          (target G).faces.image (fun t => t.map Fin.valEmbedding) :=
        Finset.mem_image.mpr ⟨s.val, s.property, rfl⟩
      rw [← input_faces_targetImage G] at hm
      exact List.mem_toFinset.mp hm
    ⟩)
    (by
      constructor
      · intro s t hst
        apply Subtype.ext
        exact Finset.map_injective Fin.valEmbedding (congrArg Subtype.val hst)
      · intro s
        have hm : s.val ∈ (target G).faces.image (fun t => t.map Fin.valEmbedding) := by
          rw [← input_faces_targetImage G]
          exact List.mem_toFinset.mpr
            ((TDA.Persistence.Reduction.FiniteInput.mem_complex
              (input G) (input_valid G) s.val).mp s.property)
        rcases Finset.mem_image.mp hm with ⟨t, ht, hst⟩
        refine ⟨⟨t, ht⟩, ?_⟩
        apply Subtype.ext
        exact hst
    )

@[simp] private theorem targetInputEquiv_val (G : Graph) (s : FaceOf (target G)) :
    (targetInputEquiv G s).val = s.val.map Fin.valEmbedding := rfl

private theorem targetInputEquiv_symm_map (G : Graph)
    (s : TDA.Simplicial.TotalFace
      (TDA.Persistence.Reduction.FiniteInput.complex (input G) (input_valid G))) :
    ((targetInputEquiv G).symm s).val.map Fin.valEmbedding = s.val := by
  have h := congrArg Subtype.val ((targetInputEquiv G).apply_symm_apply s)
  simpa only [targetInputEquiv_val] using h

private theorem targetInputEquiv_cover (G : Graph) (a b : FaceOf (target G)) :
    (targetInputEquiv G a).val ⋖ (targetInputEquiv G b).val ↔ a.val ⋖ b.val := by
  rw [TDA.Simplicial.covBy_iff_subset_card, TDA.Simplicial.covBy_iff_subset_card]
  simp only [targetInputEquiv_val]
  constructor
  · rintro ⟨hsub, hcard⟩
    exact ⟨Finset.map_subset_map.mp hsub, by simpa only [Finset.card_map] using hcard⟩
  · rintro ⟨hsub, hcard⟩
    exact ⟨Finset.map_subset_map.mpr hsub, by simpa only [Finset.card_map] using hcard⟩

private noncomputable def positionToTarget (G : Graph) :
    Fin (input G).length ≃ FaceOf (target G) :=
  (TDA.Persistence.Reduction.FiniteInput.listEquiv (input G) (input_valid G)).trans
    (targetInputEquiv G).symm

private def positionRelation (G : Graph) (R : Rel (target G))
    (i j : Fin (input G).length) : Prop :=
  R (positionToTarget G i) (positionToTarget G j)

private def pullbackRelation (G : Graph) (R : Rel (target G)) :
    TDA.Simplicial.TotalFace
      (TDA.Persistence.Reduction.FiniteInput.complex (input G) (input_valid G)) →
    TDA.Simplicial.TotalFace
      (TDA.Persistence.Reduction.FiniteInput.complex (input G) (input_valid G)) → Prop :=
  fun a b => R ((targetInputEquiv G).symm a) ((targetInputEquiv G).symm b)

private theorem pullback_arrow (G : Graph) (R : Rel (target G))
    (a b : TDA.Simplicial.TotalFace
      (TDA.Persistence.Reduction.FiniteInput.complex (input G) (input_valid G))) :
    TDA.Persistence.Morse.arrow (pullbackRelation G R) a b ↔
      TDA.Persistence.Morse.arrow R ((targetInputEquiv G).symm a)
        ((targetInputEquiv G).symm b) := by
  unfold TDA.Persistence.Morse.arrow pullbackRelation
  constructor
  · rintro (⟨hc, hn⟩ | hm)
    · have hc' := (targetInputEquiv_cover G ((targetInputEquiv G).symm b)
        ((targetInputEquiv G).symm a)).mp (by
          simpa only [Equiv.apply_symm_apply] using hc)
      exact Or.inl ⟨hc', hn⟩
    · exact Or.inr hm
  · rintro (⟨hc, hn⟩ | hm)
    · have hc' := (targetInputEquiv_cover G ((targetInputEquiv G).symm b)
        ((targetInputEquiv G).symm a)).mpr hc
      have hc'' : b.val ⋖ a.val := by
        simpa only [Equiv.apply_symm_apply] using hc'
      exact Or.inl ⟨hc'', hn⟩
    · exact Or.inr hm

private theorem target_arrow_pullback (G : Graph) (R : Rel (target G))
    (a b : FaceOf (target G)) :
    TDA.Persistence.Morse.arrow R a b ↔
      TDA.Persistence.Morse.arrow (pullbackRelation G R)
        (targetInputEquiv G a) (targetInputEquiv G b) := by
  simpa only [Equiv.symm_apply_apply] using
    (pullback_arrow G R (targetInputEquiv G a) (targetInputEquiv G b)).symm

private theorem transGen_pullback_to_target (G : Graph) (R : Rel (target G))
    (a b : TDA.Simplicial.TotalFace
      (TDA.Persistence.Reduction.FiniteInput.complex (input G) (input_valid G))) :
    Relation.TransGen (TDA.Persistence.Morse.arrow (pullbackRelation G R)) a b →
      Relation.TransGen (TDA.Persistence.Morse.arrow R)
        ((targetInputEquiv G).symm a) ((targetInputEquiv G).symm b) := by
  intro h
  induction h with
  | single hab => exact Relation.TransGen.single ((pullback_arrow G R _ _).mp hab)
  | tail _ hab ih => exact ih.tail ((pullback_arrow G R _ _).mp hab)

private theorem transGen_target_to_pullback (G : Graph) (R : Rel (target G))
    (a b : FaceOf (target G)) :
    Relation.TransGen (TDA.Persistence.Morse.arrow R) a b →
      Relation.TransGen (TDA.Persistence.Morse.arrow (pullbackRelation G R))
        (targetInputEquiv G a) (targetInputEquiv G b) := by
  intro h
  induction h with
  | single hab =>
    exact Relation.TransGen.single ((target_arrow_pullback G R _ _).mp hab)
  | tail _ hab ih =>
    exact ih.tail ((target_arrow_pullback G R _ _).mp hab)

private theorem acyclicMatching_pullback (G : Graph) (R : Rel (target G)) :
    TDA.Persistence.Morse.IsAcyclicMatching R ↔
      TDA.Persistence.Morse.IsAcyclicMatching (pullbackRelation G R) := by
  constructor
  · rintro ⟨hM, hA⟩
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro a b hab
        have hc := hM.covBy hab
        have hc' := (targetInputEquiv_cover G ((targetInputEquiv G).symm a)
          ((targetInputEquiv G).symm b)).mpr (by
            simpa only [Equiv.apply_symm_apply] using hc)
        simpa only [Equiv.apply_symm_apply] using hc'
      · intro a b c hab hac
        apply (targetInputEquiv G).symm.injective
        exact hM.lower_unique hab hac
      · intro a a' b hab ha'b
        apply (targetInputEquiv G).symm.injective
        exact hM.upper_unique hab ha'b
      · intro a b c hab hbc
        exact hM.disjoint hab hbc
    · intro a ha
      let u := (targetInputEquiv G).symm a
      have hcycle : Relation.TransGen (TDA.Persistence.Morse.arrow R) u u := by
        apply transGen_pullback_to_target G R a a
        simpa [u] using ha
      exact hA u hcycle
  · rintro ⟨hM, hA⟩
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro a b hab
        have hab' : pullbackRelation G R (targetInputEquiv G a) (targetInputEquiv G b) := by
          simpa only [pullbackRelation, Equiv.symm_apply_apply] using hab
        have hc := hM.covBy hab'
        simpa only [Equiv.apply_symm_apply] using (targetInputEquiv_cover G a b).mp hc
      · intro a b c hab hac
        have hab' : pullbackRelation G R (targetInputEquiv G a) (targetInputEquiv G b) := by
          simpa only [pullbackRelation, Equiv.symm_apply_apply] using hab
        have hac' : pullbackRelation G R (targetInputEquiv G a) (targetInputEquiv G c) := by
          simpa only [pullbackRelation, Equiv.symm_apply_apply] using hac
        exact (targetInputEquiv G).injective (hM.lower_unique hab' hac')
      · intro a a' b hab ha'b
        have hab' : pullbackRelation G R (targetInputEquiv G a) (targetInputEquiv G b) := by
          simpa only [pullbackRelation, Equiv.symm_apply_apply] using hab
        have ha'b' : pullbackRelation G R (targetInputEquiv G a') (targetInputEquiv G b) := by
          simpa only [pullbackRelation, Equiv.symm_apply_apply] using ha'b
        exact (targetInputEquiv G).injective (hM.upper_unique hab' ha'b')
      · intro a b c hab hbc
        have hab' : pullbackRelation G R (targetInputEquiv G a) (targetInputEquiv G b) := by
          simpa only [pullbackRelation, Equiv.symm_apply_apply] using hab
        have hbc' : pullbackRelation G R (targetInputEquiv G b) (targetInputEquiv G c) := by
          simpa only [pullbackRelation, Equiv.symm_apply_apply] using hbc
        exact hM.disjoint hab' hbc'
    · intro a ha
      exact hA (targetInputEquiv G a) (transGen_target_to_pullback G R a a ha)

private noncomputable def enumeratedPairs (G : Graph) (R : Rel (target G)) :
    TDA.Persistence.Morse.MatchingInput.Pairs (input G) := by
  classical
  exact ((Finset.univ : Finset (Fin (input G).length × Fin (input G).length)).filter
    fun p => positionRelation G R p.1 p.2).toList

private theorem mem_enumeratedPairs (G : Graph) (R : Rel (target G))
    (p : Fin (input G).length × Fin (input G).length) :
    p ∈ enumeratedPairs G R ↔ positionRelation G R p.1 p.2 := by
  classical
  simp [enumeratedPairs]

private theorem enumeratedPairs_nodup (G : Graph) (R : Rel (target G)) :
    (enumeratedPairs G R).Nodup := by
  classical
  exact Finset.nodup_toList _

private theorem toRel_enumeratedPairs (G : Graph) (R : Rel (target G)) :
    TDA.Persistence.Morse.MatchingInput.toRel (input G) (input_valid G)
      (enumeratedPairs G R) = pullbackRelation G R := by
  funext a b
  apply propext
  change ((TDA.Persistence.Reduction.FiniteInput.listEquiv
      (input G) (input_valid G)).symm a,
    (TDA.Persistence.Reduction.FiniteInput.listEquiv
      (input G) (input_valid G)).symm b) ∈ enumeratedPairs G R ↔
      pullbackRelation G R a b
  rw [mem_enumeratedPairs]
  simp [positionRelation, positionToTarget, pullbackRelation]

private theorem enumeratedPairs_length (G : Graph) (R : Rel (target G)) :
    pairs (target G) R = (enumeratedPairs G R).length := by
  classical
  letI : Fintype (FaceOf (target G)) :=
    Fintype.ofEquiv (Fin (input G).length) (positionToTarget G)
  let e := (positionToTarget G).prodCongr (positionToTarget G)
  have he : ∀ p : Fin (input G).length × Fin (input G).length,
      positionRelation G R p.1 p.2 ↔ R (e p).1 (e p).2 := by
    intro p
    rfl
  calc
    pairs (target G) R =
        Nat.card {p : Fin (input G).length × Fin (input G).length //
          positionRelation G R p.1 p.2} := by
      unfold pairs
      exact (Nat.card_congr (e.subtypeEquiv he)).symm
    _ = Fintype.card {p : Fin (input G).length × Fin (input G).length //
        positionRelation G R p.1 p.2} := by
      rw [Nat.card_eq_fintype_card]
    _ = ((Finset.univ : Finset (Fin (input G).length × Fin (input G).length)).filter
        fun p => positionRelation G R p.1 p.2).card := by
      rw [Fintype.card_subtype]
    _ = (enumeratedPairs G R).length := by
      simp [enumeratedPairs]

private theorem input_gradeFilter_zero (G : Graph)
    (s : TDA.Simplicial.TotalFace
      (TDA.Persistence.Reduction.FiniteInput.complex (input G) (input_valid G))) :
    (TDA.Persistence.Reduction.FiniteInput.gradeFilter (input G) (input_valid G)).value s = 0 := by
  change ((input G).get
    ((TDA.Persistence.Reduction.FiniteInput.listEquiv
      (input G) (input_valid G)).symm s)).2 = 0
  exact mappedInput_grade_zero G (input G) rfl _

private theorem input_gradePreserving (G : Graph) (R : Rel (target G)) :
    TDA.Persistence.Morse.IsGradePreserving
      (TDA.Persistence.Reduction.FiniteInput.gradeFilter (input G) (input_valid G))
      (pullbackRelation G R) := by
  intro a b hab
  rw [input_gradeFilter_zero G a, input_gradeFilter_zero G b]

/-- The checker accepts some list of pairs with at least `b` entries exactly when the
emitted target has an acyclic matching with at least `b` pairs. -/
theorem reaches_iff_checked (G : Graph) (b : ℕ) :
    reaches (target G) b ↔
      ∃ ps : TDA.Persistence.Morse.MatchingInput.Pairs (input G), b ≤ ps.length ∧
        ∃ rank : Fin (input G).length → ℕ,
          TDA.Persistence.Morse.MatchingInput.check (input G) ps rank = true := by
  constructor
  · rintro ⟨R, hR, hb⟩
    let ps := enumeratedPairs G R
    have hA := (acyclicMatching_pullback G R).mp hR
    have hrel : TDA.Persistence.Morse.MatchingInput.toRel (input G) (input_valid G) ps =
        pullbackRelation G R := by
      dsimp [ps]
      exact toRel_enumeratedPairs G R
    have hsem : TDA.Persistence.Morse.IsAcyclicMatching
        (TDA.Persistence.Morse.MatchingInput.toRel (input G) (input_valid G) ps) := by
      rw [hrel]
      exact hA
    have hgrade : TDA.Persistence.Morse.IsGradePreserving
        (TDA.Persistence.Reduction.FiniteInput.gradeFilter (input G) (input_valid G))
        (TDA.Persistence.Morse.MatchingInput.toRel (input G) (input_valid G) ps) := by
      rw [hrel]
      exact input_gradePreserving G R
    obtain ⟨rank, hcheck⟩ :=
      (TDA.Persistence.Morse.MatchingInput.exists_check_iff
        (input G) (input_valid G) ps).mpr
        ⟨enumeratedPairs_nodup G R, hsem, hgrade⟩
    refine ⟨ps, ?_, rank, hcheck⟩
    simpa only [ps] using hb.trans (le_of_eq (enumeratedPairs_length G R))
  · rintro ⟨ps, hb, rank, hcheck⟩
    have hsem :=
      (TDA.Persistence.Morse.MatchingInput.exists_check_iff
        (input G) (input_valid G) ps).mp ⟨rank, hcheck⟩
    let R : Rel (target G) := fun a b =>
      TDA.Persistence.Morse.MatchingInput.toRel (input G) (input_valid G) ps
        (targetInputEquiv G a) (targetInputEquiv G b)
    have hrel : pullbackRelation G R =
        TDA.Persistence.Morse.MatchingInput.toRel (input G) (input_valid G) ps := by
      funext a b
      apply propext
      simp [R, pullbackRelation, Equiv.apply_symm_apply]
    have hA : TDA.Persistence.Morse.IsAcyclicMatching (pullbackRelation G R) := by
      rw [hrel]
      exact hsem.2.1
    have htargetA := (acyclicMatching_pullback G R).mpr hA
    have hpos : ∀ i j : Fin (input G).length,
        positionRelation G R i j ↔ (i, j) ∈ ps := by
      intro i j
      simpa only [positionRelation, R, positionToTarget, Equiv.trans_apply,
        Equiv.apply_symm_apply, TDA.Persistence.Reduction.FiniteInput.listEquiv_apply]
        using TDA.Persistence.Morse.MatchingInput.toRel_listFace
          (input G) (input_valid G) ps i j
    have hsets : (enumeratedPairs G R).toFinset = ps.toFinset := by
      ext p
      simp only [List.mem_toFinset, mem_enumeratedPairs]
      exact hpos p.1 p.2
    have henumNodup := enumeratedPairs_nodup G R
    have hlen : (enumeratedPairs G R).length = ps.length := by
      calc
        (enumeratedPairs G R).length = (enumeratedPairs G R).toFinset.card :=
          (List.toFinset_card_of_nodup henumNodup).symm
        _ = ps.toFinset.card := congrArg Finset.card hsets
        _ = ps.length := List.toFinset_card_of_nodup hsem.1
    refine ⟨R, htargetA, ?_⟩
    calc
      b ≤ ps.length := hb
      _ = (enumeratedPairs G R).length := hlen.symm
      _ = pairs (target G) R := (enumeratedPairs_length G R).symm

/-- A checker certificate witnesses the exact critical-position bound for reaching `b` pairs. -/
theorem reaches_iff_critical_bound (G : Graph) (b : ℕ) :
    reaches (target G) b ↔
      ∃ c : TDA.Persistence.Morse.MatchingInput.CertifiedMatching (input G),
        c.critical.length + 2 * b ≤ (input G).length := by
  rw [reaches_iff_checked]
  constructor
  · rintro ⟨ps, hb, rank, hcheck⟩
    have hc := (TDA.Persistence.Morse.MatchingInput.check_eq_true_iff
      (input G) ps rank).mp hcheck
    let c : TDA.Persistence.Morse.MatchingInput.CertifiedMatching (input G) :=
      ⟨ps, rank, hc.1, hc.2⟩
    refine ⟨c, ?_⟩
    have hcount := TDA.Persistence.Morse.MatchingInput.CertifiedMatching.critical_length_add c
    have hmul : 2 * b ≤ 2 * c.pairs.length := by
      simpa [c] using Nat.mul_le_mul_left 2 hb
    calc
      c.critical.length + 2 * b ≤ c.critical.length + 2 * c.pairs.length :=
        Nat.add_le_add_left hmul _
      _ = (input G).length := hcount
  · rintro ⟨c, hbound⟩
    have hcheck := (TDA.Persistence.Morse.MatchingInput.check_eq_true_iff
      (input G) c.pairs c.rank).mpr ⟨c.isMatching, c.isTopologicalRank⟩
    refine ⟨c.pairs, ?_, c.rank, hcheck⟩
    have hcount := TDA.Persistence.Morse.MatchingInput.CertifiedMatching.critical_length_add c
    have hmul : 2 * b ≤ 2 * c.pairs.length := by
      have hsum : c.critical.length + 2 * b ≤
          c.critical.length + 2 * c.pairs.length :=
        hbound.trans (le_of_eq hcount.symm)
      exact (Nat.add_le_add_iff_left).mp hsum
    omega

end TDA.Persistence.Morse.Optimal
