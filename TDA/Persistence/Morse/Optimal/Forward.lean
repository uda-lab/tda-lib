import TDA.Persistence.Morse.Optimal.PortGraph
import TDA.Persistence.Morse.Optimal.Propagation

set_option autoImplicit false

open TDA.Simplicial

namespace TDA.Persistence.Morse.Optimal

/-- The rooted port complex of a finite graph. -/
abbrev target (G : Graph) := rooted (Patch.complex (ports G))

/-- The capacity associated with the port complex, including its padding triangle. -/
def capacity (G : Graph) : ℕ :=
  Patch.size (ports G) +
    (13 * Patch.mass (ports G) + 6 * (G.n + G.edges.length) + 1)

private def columnPhase (G : Graph) (S : Finset (Fin G.n))
    (j : Fin (G.n + G.edges.length)) : ℕ :=
  match (columnLabelEquiv G).symm j with
  | .inl v => if v ∈ S then 0 else 2
  | .inr _ => 1

private theorem vertexCol_of_symm (G : Graph) {j : Fin (G.n + G.edges.length)}
    {v : Fin G.n} (h : (columnLabelEquiv G).symm j = .inl v) :
    j = vertexCol G v := by
  calc
    j = columnLabelEquiv G ((columnLabelEquiv G).symm j) :=
      (columnLabelEquiv G).apply_symm_apply j |>.symm
    _ = vertexCol G v := by rw [h]; rfl

private theorem edgeCol_of_symm (G : Graph) {j : Fin (G.n + G.edges.length)}
    {e : Fin G.edges.length} (h : (columnLabelEquiv G).symm j = .inr e) :
    j = edgeCol G e := by
  calc
    j = columnLabelEquiv G ((columnLabelEquiv G).symm j) :=
      (columnLabelEquiv G).apply_symm_apply j |>.symm
    _ = edgeCol G e := by rw [h]; rfl

private noncomputable def vertexHit (G : Graph) (v : Fin G.n) :
    {t : Patch.PatchTri (ports G) (vertexCol G v) //
      Patch.incident (ports G) (.inl (vertexRow G v, 0))
        (.inl ⟨vertexCol G v, t⟩)} := by
  have hcard : 0 < Nat.card {t : Patch.PatchTri (ports G) (vertexCol G v) //
      Patch.incident (ports G) (.inl (vertexRow G v, 0))
        (.inl ⟨vertexCol G v, t⟩)} := by
    rw [rowHits_card, vertexRow_count_vertexCol]
    simp
  exact Classical.choice (Nat.card_pos_iff.mp hcard).1

private noncomputable def incidenceHit (G : Graph) (e : Fin G.edges.length) (s : Fin 2) :
    {t : Patch.PatchTri (ports G) (edgeCol G e) //
      Patch.incident (ports G) (.inl (incidenceRow G e s, 0))
        (.inl ⟨edgeCol G e, t⟩)} := by
  have hcard : 0 < Nat.card {t : Patch.PatchTri (ports G) (edgeCol G e) //
      Patch.incident (ports G) (.inl (incidenceRow G e s, 0))
        (.inl ⟨edgeCol G e, t⟩)} := by
    rw [rowHits_card, incidenceRow_count_edgeCol]
    simp
  exact Classical.choice (Nat.card_pos_iff.mp hcard).1

private noncomputable def firstTriangle (G : Graph) (S : Finset (Fin G.n))
    (j : Fin (G.n + G.edges.length)) : Patch.PatchTri (ports G) j :=
  Fin.addCases
    (motive := fun j => Patch.PatchTri (ports G) j)
    (fun v => if v ∈ S then .inl 0 else (vertexHit G v).val)
    (fun e =>
      if endVertex G e 0 ∈ S then (incidenceHit G e 0).val else (incidenceHit G e 1).val)
    j

private theorem firstTriangle_vertex (G : Graph) (S : Finset (Fin G.n)) (v : Fin G.n) :
    firstTriangle G S (vertexCol G v) =
      if v ∈ S then .inl 0 else (vertexHit G v).val := by
  simp [firstTriangle, vertexCol, columnLabelEquiv]
  rfl

private theorem firstTriangle_edge (G : Graph) (S : Finset (Fin G.n))
    (e : Fin G.edges.length) :
    firstTriangle G S (edgeCol G e) =
      if endVertex G e 0 ∈ S then (incidenceHit G e 0).val else (incidenceHit G e 1).val := by
  simp [firstTriangle, edgeCol, columnLabelEquiv]

private theorem row_hit_count_pos (G : Graph) (i : Fin (G.n + 2 * G.edges.length))
    (h : Fin 3) (j : Fin (G.n + G.edges.length)) (t : Patch.PatchTri (ports G) j)
    (ht : Patch.incident (ports G) (.inl (i, h)) (.inl ⟨j, t⟩)) :
    0 < ((ports G).rows j).count i := by
  rw [← rowHits_card]
  exact Nat.card_pos_iff.mpr ⟨⟨⟨t, ht⟩⟩, inferInstance⟩

private theorem row_hit_eq_of_card_one (G : Graph)
    (i : Fin (G.n + 2 * G.edges.length)) (h : Fin 3)
    (j : Fin (G.n + G.edges.length))
    (hcard : Nat.card {t : Patch.PatchTri (ports G) j //
      Patch.incident (ports G) (.inl (i, h)) (.inl ⟨j, t⟩)} = 1)
    {x y : Patch.PatchTri (ports G) j}
    (hx : Patch.incident (ports G) (.inl (i, h)) (.inl ⟨j, x⟩))
    (hy : Patch.incident (ports G) (.inl (i, h)) (.inl ⟨j, y⟩)) : x = y := by
  have hsub : Subsingleton {t : Patch.PatchTri (ports G) j //
      Patch.incident (ports G) (.inl (i, h)) (.inl ⟨j, t⟩)} :=
    (Nat.card_eq_one_iff_unique.mp hcard).1
  exact congrArg Subtype.val (hsub.elim ⟨x, hx⟩ ⟨y, hy⟩)

private theorem vertex_start (G : Graph) (S : Finset (Fin G.n)) (v : Fin G.n)
    (hv : v ∉ S) :
    Patch.incident (ports G) (.inl (vertexRow G v, 0))
      (.inl ⟨vertexCol G v, firstTriangle G S (vertexCol G v)⟩) ∧
    ∀ u : Patch.Tri (ports G),
      Patch.incident (ports G) (.inl (vertexRow G v, 0)) u →
      u ≠ .inl ⟨vertexCol G v, firstTriangle G S (vertexCol G v)⟩ →
      ∃ (k : Fin (G.n + G.edges.length)) (t : Patch.PatchTri (ports G) k),
        u = .inl ⟨k, t⟩ ∧ columnPhase G S k < columnPhase G S (vertexCol G v) := by
  refine ⟨?_, ?_⟩
  · simpa [firstTriangle_vertex, hv] using (vertexHit G v).property
  · intro u hu hne
    obtain ⟨k, s, _, huTag⟩ := (Patch.row_incident_iff (ports G) (vertexRow G v) 0 u).mp hu
    have hport : Patch.incident (ports G) (.inl (vertexRow G v, 0))
        (Patch.portFace (ports G) k s 0) := by
      rw [← huTag]
      exact hu
    have hlocal : Patch.incident (ports G) (.inl (vertexRow G v, 0))
        (.inl ⟨k, .inr (.inr (s, true, true, 0))⟩) := by
      simpa [Patch.portFace] using hport
    have hcnt := row_hit_count_pos G (vertexRow G v) 0 k _ hlocal
    cases hcol : (columnLabelEquiv G).symm k with
    | inl w =>
        have hkw := vertexCol_of_symm G hcol
        rw [hkw, vertexRow_count_vertexCol] at hcnt
        by_cases hwv : w = v
        · subst w
          subst k
          have hcard : Nat.card {t : Patch.PatchTri (ports G) (vertexCol G v) //
              Patch.incident (ports G) (.inl (vertexRow G v, 0))
                (.inl ⟨vertexCol G v, t⟩)} = 1 := by
            rw [rowHits_card, vertexRow_count_vertexCol]
            simp
          have hsame := row_hit_eq_of_card_one G (vertexRow G v) 0 (vertexCol G v)
            hcard hlocal (vertexHit G v).property
          have huSame : u = .inl ⟨vertexCol G v, (vertexHit G v).val⟩ := by
            rw [huTag]
            simp [Patch.portFace, hsame]
          have huFirst : u =
              .inl ⟨vertexCol G v, firstTriangle G S (vertexCol G v)⟩ := by
            simpa [firstTriangle_vertex, hv] using huSame
          exact False.elim (hne huFirst)
        · have hvw : v ≠ w := fun h => hwv h.symm
          simp [hvw] at hcnt
    | inr e =>
        have hke := edgeCol_of_symm G hcol
        rw [hke, vertexRow_count_edgeCol] at hcnt
        have hend : endVertex G e 0 = v ∨ endVertex G e 1 = v := by
          by_contra hnot
          have hnot' := hnot
          rw [endVertex_zero, endVertex_one] at hnot'
          have hnotNat : ¬((G.edges[e.val]).1 = v ∨ (G.edges[e.val]).2 = v) := by
            simpa only [List.get_eq_getElem] using hnot'
          simp [hnotNat] at hcnt
        refine ⟨k, .inr (.inr (s, true, true, 0)), ?_, ?_⟩
        · simpa [Patch.portFace] using huTag
        · simp [columnPhase, edgeCol, vertexCol, hke, hv]

private theorem edge_start (G : Graph) (S : Finset (Fin G.n))
    (e : Fin G.edges.length) (s : Fin 2) (hsel : endVertex G e s ∈ S)
    (hfirst : firstTriangle G S (edgeCol G e) = (incidenceHit G e s).val) :
    Patch.incident (ports G) (.inl (incidenceRow G e s, 0))
      (.inl ⟨edgeCol G e, firstTriangle G S (edgeCol G e)⟩) ∧
    ∀ u : Patch.Tri (ports G),
      Patch.incident (ports G) (.inl (incidenceRow G e s, 0)) u →
      u ≠ .inl ⟨edgeCol G e, firstTriangle G S (edgeCol G e)⟩ →
      ∃ (k : Fin (G.n + G.edges.length)) (t : Patch.PatchTri (ports G) k),
        u = .inl ⟨k, t⟩ ∧ columnPhase G S k < columnPhase G S (edgeCol G e) := by
  refine ⟨?_, ?_⟩
  · rw [hfirst]
    exact (incidenceHit G e s).property
  · intro u hu hne
    obtain ⟨k, o, _, huTag⟩ :=
      (Patch.row_incident_iff (ports G) (incidenceRow G e s) 0 u).mp hu
    have hport : Patch.incident (ports G) (.inl (incidenceRow G e s, 0))
        (Patch.portFace (ports G) k o 0) := by
      rw [← huTag]
      exact hu
    have hlocal : Patch.incident (ports G) (.inl (incidenceRow G e s, 0))
        (.inl ⟨k, .inr (.inr (o, true, true, 0))⟩) := by
      simpa [Patch.portFace] using hport
    have hcnt := row_hit_count_pos G (incidenceRow G e s) 0 k _ hlocal
    cases hcol : (columnLabelEquiv G).symm k with
    | inl v =>
        have hkv := vertexCol_of_symm G hcol
        rw [hkv, incidenceRow_count_vertexCol] at hcnt
        have hend : endVertex G e s = v := by
          by_contra hn
          simp [hn] at hcnt
        subst v
        refine ⟨k, .inr (.inr (o, true, true, 0)), ?_, ?_⟩
        · simpa [Patch.portFace] using huTag
        · simp [columnPhase, vertexCol, edgeCol, hkv, hsel]
    | inr f =>
        have hkf := edgeCol_of_symm G hcol
        rw [hkf, incidenceRow_count_edgeCol] at hcnt
        by_cases hef : e = f
        · subst f
          subst k
          have hcard : Nat.card {t : Patch.PatchTri (ports G) (edgeCol G e) //
              Patch.incident (ports G) (.inl (incidenceRow G e s, 0))
                (.inl ⟨edgeCol G e, t⟩)} = 1 := by
            rw [rowHits_card, incidenceRow_count_edgeCol]
            simp
          have hsame := row_hit_eq_of_card_one G (incidenceRow G e s) 0 (edgeCol G e)
            hcard hlocal (incidenceHit G e s).property
          have huSame : u = .inl ⟨edgeCol G e, (incidenceHit G e s).val⟩ := by
            rw [huTag]
            simp [Patch.portFace, hsame]
          have huFirst : u =
              .inl ⟨edgeCol G e, firstTriangle G S (edgeCol G e)⟩ := by
            simpa [hfirst] using huSame
          exact False.elim (hne huFirst)
        · simp [hef] at hcnt

/-- Every vertex cover gives a peeling order with exactly one skipped first triangle per
selected vertex column. -/
theorem cover_peel (G : Graph) (S : Finset (Fin G.n)) (h : covers G S) :
    ∃ p : Peel (Patch.complex (ports G)), skipped p = S.card := by
  classical
  let skip : Finset (Fin (G.n + G.edges.length)) := S.image (vertexCol G)
  obtain ⟨p, hp⟩ := peel_of_phases (ports G) (columnPhase G S) (firstTriangle G S) skip (by
    intro j hj
    cases hcol : (columnLabelEquiv G).symm j with
    | inl v =>
        have hjv := vertexCol_of_symm G hcol
        subst j
        by_cases hv : v ∈ S
        · exact False.elim (hj (Finset.mem_image.mpr ⟨v, hv, rfl⟩))
        · exact ⟨vertexRow G v, 0, vertex_start G S v hv⟩
    | inr e =>
        have hje := edgeCol_of_symm G hcol
        subst j
        have hedge : endVertex G e 0 ∈ S ∨ endVertex G e 1 ∈ S := by
          have he := h (G.edges.get e) (List.get_mem _ _)
          simpa [endVertex_zero, endVertex_one] using he
        by_cases h0 : endVertex G e 0 ∈ S
        · exact ⟨incidenceRow G e 0, 0,
            edge_start G S e 0 h0
              (by rw [firstTriangle_edge]; split_ifs; rfl)⟩
        · have h1 : endVertex G e 1 ∈ S := hedge.resolve_left h0
          exact ⟨incidenceRow G e 1, 0,
            edge_start G S e 1 h1
              (by rw [firstTriangle_edge]; split_ifs; rfl)⟩)
  refine ⟨p, ?_⟩
  have htags : Nat.card {t : Patch.Tri (ports G) //
      ∃ j ∈ skip, t = .inl ⟨j, firstTriangle G S j⟩} = skip.card := by
    let tagMap : {j // j ∈ skip} →
        {t : Patch.Tri (ports G) // ∃ j ∈ skip, t = .inl ⟨j, firstTriangle G S j⟩} :=
      fun j => ⟨.inl ⟨j, firstTriangle G S j⟩, j.val, j.property, rfl⟩
    have htagMap : Function.Bijective tagMap := by
      constructor
      · intro a b hab
        apply Subtype.ext
        have hval :
            (Sum.inl ⟨a.val, firstTriangle G S a.val⟩ : Patch.Tri (ports G)) =
              Sum.inl ⟨b.val, firstTriangle G S b.val⟩ := congrArg Subtype.val hab
        exact congrArg Sigma.fst (Sum.inl.inj hval)
      · rintro ⟨t, j, hj, ht⟩
        exact ⟨⟨j, hj⟩, Subtype.ext ht.symm⟩
    let tagEquiv := Equiv.ofBijective tagMap htagMap
    calc
      Nat.card {t : Patch.Tri (ports G) //
          ∃ j ∈ skip, t = .inl ⟨j, firstTriangle G S j⟩} = Nat.card {j // j ∈ skip} :=
        Nat.card_congr tagEquiv.symm
      _ = skip.card := Nat.card_eq_finsetCard skip
  have hskip : skip.card = S.card := by
    dsimp [skip]
    exact Finset.card_image_of_injective S (by
      intro v w hvw
      apply Fin.ext
      simpa only [vertexCol_val] using congrArg Fin.val hvw)
  unfold skipped
  let e := Patch.triEquiv (ports G)
  rw [Nat.card_congr ((Equiv.subtypeEquivOfSubtype
    (p := fun f => p.chosen f = none) e).symm)]
  have hpoint (t : Patch.Tri (ports G)) :
      p.chosen (e t) = none ↔ ∃ j ∈ skip, t = .inl ⟨j, firstTriangle G S j⟩ := by
    simpa [e] using hp t
  rw [Nat.card_congr (Equiv.subtypeEquivRight hpoint)]
  exact htags.trans hskip

/-- Every vertex cover gives an acyclic matching on the rooted port complex whose pair count
plus the cover size is the exact port-complex capacity. -/
theorem cover_matching (G : Graph) (S : Finset (Fin G.n)) (h : covers G S) :
    ∃ R : Rel (target G), IsAcyclicMatching R ∧
      pairs (target G) R + S.card = capacity G := by
  obtain ⟨p, hp⟩ := cover_peel G S h
  obtain ⟨R, hR, hcount⟩ := lift_peel p
  have htri : Nat.card (Face (Patch.complex (ports G)).toPre 2) =
      13 * (G.n + 10 * G.edges.length) + 6 * (G.n + G.edges.length) + 1 := by
    simpa [Patch.K, mass_ports] using Patch.card_face_two (ports G)
  refine ⟨R, hR, ?_⟩
  rw [hp, htri] at hcount
  simpa [target, capacity, mass_ports] using hcount

end TDA.Persistence.Morse.Optimal
