import TDA.Persistence.Morse.Optimal.Count
import TDA.Persistence.Morse.Optimal.PortGraph
import TDA.Persistence.Morse.Optimal.Spokes

set_option autoImplicit false

open TDA.Simplicial

namespace TDA.Persistence.Morse.Optimal

/-- A triangle in a graph column patch charges its vertex, or the first endpoint of its edge.
The padding triangle is outside this domain and receives no graph vertex. -/
def chargeVertex (G : Graph) :
    (Σ j : Fin (G.n + G.edges.length), Patch.PatchTri (ports G) j) → Fin G.n :=
  fun z => match (columnLabelEquiv G).symm z.1 with
    | .inl v => v
    | .inr e => endVertex G e 0

private noncomputable def rootedColumnTriangle (G : Graph)
    (z : Σ j : Fin (G.n + G.edges.length), Patch.PatchTri (ports G) j) :
    Face (rooted (Patch.complex (ports G))).toPre 2 :=
  rootedTriEquiv (Patch.complex (ports G))
    (Patch.triEquiv (ports G) (.inl z))

private noncomputable def rootedColumnFace (G : Graph)
    (z : Σ j : Fin (G.n + G.edges.length), Patch.PatchTri (ports G) j) :
    FaceOf (rooted (Patch.complex (ports G))) :=
  ⟨(rootedColumnTriangle G z).val, (rootedColumnTriangle G z).property.1⟩

private noncomputable def missedColumnTriangles (G : Graph)
    (R : Rel (rooted (Patch.complex (ports G)))) :
    Finset (Σ j : Fin (G.n + G.edges.length), Patch.PatchTri (ports G) j) := by
  classical
  exact Finset.univ.filter fun z => ¬ ∃ e, R e (rootedColumnFace G z)

private def obstructionColumns (G : Graph) (e : Fin G.edges.length) :
    Finset (Fin (G.n + G.edges.length)) :=
  {vertexCol G (endVertex G e 0), vertexCol G (endVertex G e 1), edgeCol G e}

private noncomputable def obstruction (G : Graph) (e : Fin G.edges.length) :
    Finset (Σ j : Fin (G.n + G.edges.length), Patch.PatchTri (ports G) j) := by
  classical
  exact Finset.univ.filter fun z => z.1 ∈ obstructionColumns G e

private noncomputable def rowHitsInColumn (G : Graph) (i : Fin (G.n + 2 * G.edges.length))
    (h : Fin 3) (j : Fin (G.n + G.edges.length)) :
    Finset (Patch.PatchTri (ports G) j) := by
  classical
  exact Finset.univ.filter fun t =>
    Patch.incident (ports G) (.inl (i, h)) (.inl ⟨j, t⟩)

private theorem rowHitsInColumn_card (G : Graph) (i : Fin (G.n + 2 * G.edges.length))
    (h : Fin 3) (j : Fin (G.n + G.edges.length)) :
    (rowHitsInColumn G i h j).card = ((ports G).rows j).count i := by
  classical
  calc
    (rowHitsInColumn G i h j).card =
        Nat.card {t : Patch.PatchTri (ports G) j //
          Patch.incident (ports G) (.inl (i, h)) (.inl ⟨j, t⟩)} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rfl
    _ = ((ports G).rows j).count i := rowHits_card G i h j

private theorem rowHitsInColumn_any (G : Graph) (i : Fin (G.n + 2 * G.edges.length))
    (h : Fin 3) (j : Fin (G.n + G.edges.length))
    (hpos : 0 < (rowHitsInColumn G i h j).card) :
    ∃ t, Patch.incident (ports G) (.inl (i, h)) (.inl ⟨j, t⟩) := by
  classical
  obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
  exact ⟨t, (Finset.mem_filter.mp ht).2⟩

private theorem rowHitsInColumn_other (G : Graph) (i : Fin (G.n + 2 * G.edges.length))
    (h : Fin 3) (j : Fin (G.n + G.edges.length))
    (t : Patch.PatchTri (ports G) j)
    (ht : Patch.incident (ports G) (.inl (i, h)) (.inl ⟨j, t⟩))
    (hcard : 2 ≤ (rowHitsInColumn G i h j).card) :
    ∃ t' ≠ t, Patch.incident (ports G) (.inl (i, h)) (.inl ⟨j, t'⟩) := by
  classical
  have hmem : t ∈ rowHitsInColumn G i h j := by
    exact (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
  have hpos : 0 < ((rowHitsInColumn G i h j).erase t).card := by
    rw [Finset.card_erase_of_mem hmem]
    omega
  obtain ⟨t', ht'⟩ := Finset.card_pos.mp hpos
  rcases Finset.mem_erase.mp ht' with ⟨hne, hhit⟩
  exact ⟨t', hne, (Finset.mem_filter.mp hhit).2⟩

private theorem rootedColumnTriangle_injective (G : Graph) :
    Function.Injective (rootedColumnTriangle G) := by
  intro z z' h
  apply Sum.inl_injective
  apply (Patch.triEquiv (ports G)).injective
  apply (rootedTriEquiv (Patch.complex (ports G))).injective
  exact h

private theorem vertexCol_ne_edgeCol (G : Graph) (v : Fin G.n)
    (e : Fin G.edges.length) : vertexCol G v ≠ edgeCol G e := by
  intro h
  have h' := (columnLabelEquiv G).injective h
  have h'' : (Sum.inl v : Fin G.n ⊕ Fin G.edges.length) = Sum.inr e := by
    simp at h'
  cases h''

private theorem obstruction_contains (G : Graph) (e : Fin G.edges.length)
    (j : Fin (G.n + G.edges.length)) (t : Patch.PatchTri (ports G) j)
    (hj : j ∈ obstructionColumns G e) :
    (⟨j, t⟩ : Σ j : Fin (G.n + G.edges.length), Patch.PatchTri (ports G) j) ∈
      obstruction G e := by
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩

private theorem obstruction_has_other (G : Graph) (e : Fin G.edges.length)
    (z : Σ j : Fin (G.n + G.edges.length), Patch.PatchTri (ports G) j)
    (hz : z ∈ obstruction G e) (a : Patch.Edge (ports G))
    (ha : Patch.incident (ports G) a (.inl z)) :
    ∃ z' ∈ obstruction G e, z' ≠ z ∧ Patch.incident (ports G) a (.inl z') := by
  classical
  rcases z with ⟨j, t⟩
  have hj : j ∈ obstructionColumns G e := (Finset.mem_filter.mp hz).2
  have hjcases : j = vertexCol G (endVertex G e 0) ∨
      j = vertexCol G (endVertex G e 1) ∨ j = edgeCol G e := by
    simpa [obstructionColumns] using hj
  rcases a with ⟨i, hside⟩ | rest
  · have hpos : 0 < (rowHitsInColumn G i hside j).card :=
      Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
    have hcountPos : 0 < ((ports G).rows j).count i := by
      rw [← rowHitsInColumn_card]
      exact hpos
    cases hrow : (rowLabelEquiv G).symm i with
    | inl v =>
        have hi : i = vertexRow G v := by
          calc
            i = rowLabelEquiv G ((rowLabelEquiv G).symm i) :=
              (rowLabelEquiv G).apply_symm_apply i |>.symm
            _ = rowLabelEquiv G (.inl v) := congrArg (rowLabelEquiv G) hrow
            _ = vertexRow G v := rfl
        rcases hjcases with hj0 | hj1 | hje
        · have hv : v = endVertex G e 0 := by
            have h := hcountPos
            simp only [hj0, hi, vertexRow_count_vertexCol] at h
            by_cases hv : v = endVertex G e 0
            · exact hv
            · have hv' := hv
              simp only [endVertex_zero, List.get_eq_getElem] at hv'
              simp [hv'] at h
          have hcardEdge : (rowHitsInColumn G i hside (edgeCol G e)).card = 2 := by
            rw [rowHitsInColumn_card, hi, vertexRow_count_edgeCol]
            have hv0 : endVertex G e 0 = v := hv.symm
            simp [hv0]
          have hposEdge : 0 < (rowHitsInColumn G i hside (edgeCol G e)).card := by
            rw [hcardEdge]
            omega
          obtain ⟨t', ht'⟩ := rowHitsInColumn_any G i hside (edgeCol G e) hposEdge
          have hneCol : edgeCol G e ≠ j := by
            intro hEq
            exact (vertexCol_ne_edgeCol G (endVertex G e 0) e)
              (hj0.symm.trans hEq.symm)
          exact ⟨⟨edgeCol G e, t'⟩,
            obstruction_contains G e _ _ (by simp [obstructionColumns]), by
              intro hEq
              exact hneCol (congrArg Sigma.fst hEq), ht'⟩
        · have hv : v = endVertex G e 1 := by
            have h := hcountPos
            simp only [hj1, hi, vertexRow_count_vertexCol] at h
            by_cases hv : v = endVertex G e 1
            · exact hv
            · have hv' := hv
              simp only [endVertex_one, List.get_eq_getElem] at hv'
              simp [hv'] at h
          have hcardEdge : (rowHitsInColumn G i hside (edgeCol G e)).card = 2 := by
            rw [rowHitsInColumn_card, hi, vertexRow_count_edgeCol]
            have hv1 : endVertex G e 1 = v := hv.symm
            simp [hv1]
          have hposEdge : 0 < (rowHitsInColumn G i hside (edgeCol G e)).card := by
            rw [hcardEdge]
            omega
          obtain ⟨t', ht'⟩ := rowHitsInColumn_any G i hside (edgeCol G e) hposEdge
          have hneCol : edgeCol G e ≠ j := by
            intro hEq
            exact (vertexCol_ne_edgeCol G (endVertex G e 1) e)
              (hj1.symm.trans hEq.symm)
          exact ⟨⟨edgeCol G e, t'⟩,
            obstruction_contains G e _ _ (by simp [obstructionColumns]), by
              intro hEq
              exact hneCol (congrArg Sigma.fst hEq), ht'⟩
        · have hv : endVertex G e 0 = v ∨ endVertex G e 1 = v := by
            have h := hcountPos
            simp only [hje, hi, vertexRow_count_edgeCol] at h
            by_cases hv0 : endVertex G e 0 = v
            · exact Or.inl hv0
            · by_cases hv1 : endVertex G e 1 = v
              · exact Or.inr hv1
              · have hv0' := hv0
                have hv1' := hv1
                simp only [endVertex_zero, List.get_eq_getElem] at hv0'
                simp only [endVertex_one, List.get_eq_getElem] at hv1'
                simp [hv0', hv1'] at h
          have hcardCurrent : (rowHitsInColumn G i hside j).card = 2 := by
            rw [rowHitsInColumn_card, hje, hi, vertexRow_count_edgeCol]
            exact ite_eq_left hv
          obtain ⟨t', hne, ht'⟩ :=
            rowHitsInColumn_other G i hside j t ha (by omega)
          exact ⟨⟨j, t'⟩, obstruction_contains G e j t' hj, by
            intro hEq
            cases hEq
            exact hne rfl, ht'⟩
    | inr pair =>
        rcases pair with ⟨f, s⟩
        have hi : i = incidenceRow G f s := by
          calc
            i = rowLabelEquiv G ((rowLabelEquiv G).symm i) :=
              (rowLabelEquiv G).apply_symm_apply i |>.symm
            _ = rowLabelEquiv G (.inr (f, s)) := congrArg (rowLabelEquiv G) hrow
            _ = incidenceRow G f s := rfl
        rcases hjcases with hj0 | hj1 | hje
        · have heq : endVertex G f s = endVertex G e 0 := by
            have h := hcountPos
            simp only [hj0, hi, incidenceRow_count_vertexCol] at h
            by_cases heq : endVertex G f s = endVertex G e 0
            · exact heq
            · have heq' := heq
              simp only [endVertex_zero, List.get_eq_getElem] at heq'
              simp [heq'] at h
          have hcardCurrent : (rowHitsInColumn G i hside j).card = 2 := by
            rw [rowHitsInColumn_card, hj0, hi, incidenceRow_count_vertexCol]
            simp [heq]
          obtain ⟨t', hne, ht'⟩ :=
            rowHitsInColumn_other G i hside j t ha (by omega)
          exact ⟨⟨j, t'⟩, obstruction_contains G e j t' hj, by
            intro hEq
            cases hEq
            exact hne rfl, ht'⟩
        · have heq : endVertex G f s = endVertex G e 1 := by
            have h := hcountPos
            simp only [hj1, hi, incidenceRow_count_vertexCol] at h
            by_cases heq : endVertex G f s = endVertex G e 1
            · exact heq
            · have heq' := heq
              simp only [endVertex_one, List.get_eq_getElem] at heq'
              simp [heq'] at h
          have hcardCurrent : (rowHitsInColumn G i hside j).card = 2 := by
            rw [rowHitsInColumn_card, hj1, hi, incidenceRow_count_vertexCol]
            simp [heq]
          obtain ⟨t', hne, ht'⟩ :=
            rowHitsInColumn_other G i hside j t ha (by omega)
          exact ⟨⟨j, t'⟩, obstruction_contains G e j t' hj, by
            intro hEq
            cases hEq
            exact hne rfl, ht'⟩
        · have hf : f = e := by
            have h := hcountPos
            rw [hje, hi, incidenceRow_count_edgeCol] at h
            by_cases hf : f = e
            · exact hf
            · simp [hf] at h
          have hcardTarget :
              (rowHitsInColumn G i hside (vertexCol G (endVertex G e s))).card = 2 := by
            rw [rowHitsInColumn_card, hi, incidenceRow_count_vertexCol]
            simp [hf]
          have htarget : vertexCol G (endVertex G e s) ∈ obstructionColumns G e := by
            fin_cases s <;> simp [obstructionColumns, endVertex]
          have hposTarget :
              0 < (rowHitsInColumn G i hside (vertexCol G (endVertex G e s))).card := by
            rw [hcardTarget]
            omega
          obtain ⟨t', ht'⟩ :=
            rowHitsInColumn_any G i hside (vertexCol G (endVertex G e s)) hposTarget
          have hneCol : vertexCol G (endVertex G e s) ≠ j := by
            intro hEq
            exact (vertexCol_ne_edgeCol G (endVertex G e s) e) (hEq.trans hje)
          refine ⟨⟨vertexCol G (endVertex G e s), t'⟩,
            obstruction_contains G e _ _ htarget, ?_, ht'⟩
          intro hEq
          exact hneCol (congrArg Sigma.fst hEq)
  · rcases rest with localEdge | padSide
    · rcases localEdge with ⟨j', edge⟩
      obtain ⟨x, y, hxy, hstar⟩ := Patch.private_incident_iff (ports G) j' edge
      rcases (hstar (.inl ⟨j, t⟩)).mp ha with htx | hty
      · have hSigma := Sum.inl_injective htx
        have hj' : j = j' := congrArg Sigma.fst hSigma
        cases hj'
        have ht : t = x := by
          cases hSigma
          rfl
        have hne : y ≠ t := by
          intro hyt
          exact hxy (hyt.trans ht).symm
        have hneSigma : (⟨j, y⟩ : Σ k : Fin (G.n + G.edges.length),
            Patch.PatchTri (ports G) k) ≠ ⟨j, t⟩ := by
          intro heq
          cases heq
          exact hne rfl
        exact ⟨⟨j, y⟩, obstruction_contains G e j y hj, hneSigma,
          (hstar (.inl ⟨j, y⟩)).2 (Or.inr rfl)⟩
      · have hSigma := Sum.inl_injective hty
        have hj' : j = j' := congrArg Sigma.fst hSigma
        cases hj'
        have ht : t = y := by
          cases hSigma
          rfl
        have hne : x ≠ t := by
          intro hxt
          exact hxy (hxt.trans ht)
        have hneSigma : (⟨j, x⟩ : Σ k : Fin (G.n + G.edges.length),
            Patch.PatchTri (ports G) k) ≠ ⟨j, t⟩ := by
          intro heq
          cases heq
          exact hne rfl
        exact ⟨⟨j, x⟩, obstruction_contains G e j x hj, hneSigma,
          (hstar (.inl ⟨j, x⟩)).2 (Or.inl rfl)⟩
    · cases (Patch.pad_incident_iff (ports G) padSide (.inl ⟨j, t⟩)).mp ha

private theorem obstruction_nonempty (G : Graph) (e : Fin G.edges.length) :
    (obstruction G e).Nonempty := by
  classical
  let i := vertexRow G (endVertex G e 0)
  let j := edgeCol G e
  have hpos : 0 < (rowHitsInColumn G i 0 j).card := by
    rw [rowHitsInColumn_card, vertexRow_count_edgeCol]
    simp
  obtain ⟨t, ht⟩ := rowHitsInColumn_any G i 0 j hpos
  refine ⟨⟨j, t⟩, obstruction_contains G e j t ?_⟩
  simp [j, obstructionColumns]

private theorem obstruction_has_missed (G : Graph) (e : Fin G.edges.length)
    (R : Rel (rooted (Patch.complex (ports G))))
    (hR : IsAcyclicMatching R)
    (rank : FaceOf (rooted (Patch.complex (ports G))) → ℕ)
    (hrank : IsTopologicalRank R rank) :
    ∃ z ∈ obstruction G e, ¬ ∃ f, R f (rootedColumnFace G z) := by
  classical
  obtain ⟨z, hz, hmin⟩ :=
    (obstruction G e).exists_min_image (fun w => rank (rootedColumnFace G w))
      (obstruction_nonempty G e)
  refine ⟨z, hz, ?_⟩
  rintro ⟨f, hpair⟩
  have hcov := covBy_iff_subset_card.mp (hR.1.covBy hpair)
  have htriangleCard : (rootedColumnFace G z).val.card = 3 :=
    (rootedColumnTriangle G z).property.2
  have hfCard : f.val.card = 2 := by omega
  let C := Patch.complex (ports G)
  let t : Face C.toPre 2 := Patch.triEquiv (ports G) (.inl z)
  let eRoot : Face (rooted C).toPre 1 := ⟨f.val, f.property, hfCard⟩
  have hsubRoot : f.val ⊆ (rootedTriEquiv C t).val := by
    exact hcov.1
  obtain ⟨eOld, heOldSub, heOldVal⟩ :=
    (subset_rootedTriEquiv_iff C t eRoot).mp hsubRoot
  let a : Patch.Edge (ports G) := (Patch.edgeEquiv (ports G)).symm eOld
  have hinc : Patch.incident (ports G) a (.inl z) := by
    change Patch.edge (ports G) a ⊆ Patch.tri (ports G) (.inl z)
    rw [← Patch.edgeEquiv_val, show Patch.edgeEquiv (ports G) a = eOld by simp [a],
      ← Patch.triEquiv_val]
    exact heOldSub
  obtain ⟨z', hz', hzNe, hinc'⟩ := obstruction_has_other G e z hz a hinc
  have heOldSub' : eOld.val ⊆ (Patch.triEquiv (ports G) (.inl z')).val := by
    change Patch.edge (ports G) a ⊆ Patch.tri (ports G) (.inl z') at hinc'
    rw [← Patch.edgeEquiv_val,
      show Patch.edgeEquiv (ports G) a = eOld by simp [a], ← Patch.triEquiv_val] at hinc'
    exact hinc'
  have hsubRoot' : f.val ⊆
      (rootedTriEquiv C (Patch.triEquiv (ports G) (.inl z'))).val := by
    change eRoot.val ⊆
      (rootedTriEquiv C (Patch.triEquiv (ports G) (.inl z'))).val
    rw [rootedTriEquiv_apply_val, heOldVal]
    exact Finset.map_subset_map.mpr heOldSub'
  have htriangleCard' : (rootedColumnFace G z').val.card = 3 :=
    (rootedColumnTriangle G z').property.2
  have hcov' : f.val ⋖ (rootedColumnFace G z').val := by
    apply covBy_iff_subset_card.mpr
    constructor
    · exact hsubRoot'
    · rw [htriangleCard']
      omega
  have hnotpair : ¬ R f (rootedColumnFace G z') := by
    intro hpair'
    apply hzNe
    have hfaceEq : rootedColumnFace G z' = rootedColumnFace G z :=
      (hR.1.lower_unique hpair hpair').symm
    have htriangleEq : rootedColumnTriangle G z' = rootedColumnTriangle G z := by
      exact Subtype.ext (congrArg
        (fun q : FaceOf (rooted (Patch.complex (ports G))) => q.val) hfaceEq)
    exact rootedColumnTriangle_injective G htriangleEq
  have hback : rank (rootedColumnFace G z') < rank f :=
    hrank _ _ (Or.inl ⟨hcov', hnotpair⟩)
  have hup : rank f < rank (rootedColumnFace G z) := hrank _ _ (Or.inr hpair)
  have hmin' := hmin z' hz'
  omega

/-- Every acyclic matching on the rooted port complex determines a vertex cover whose size is at
most the number of missed triangles of the rooted complex. -/
theorem cover_of_matching (G : Graph)
    (R : Rel (rooted (Patch.complex (ports G))))
    (hR : IsAcyclicMatching R) :
    ∃ S : Finset (Fin G.n), covers G S ∧
      S.card ≤ missed (rooted (Patch.complex (ports G))) R := by
  classical
  let C := Patch.complex (ports G)
  let F := missedColumnTriangles G R
  let S := F.image (chargeVertex G)
  obtain ⟨rank, hrank⟩ := (isAcyclic_iff_exists_rank.mp hR.2)
  have hFbound : F.card ≤ missed (rooted C) R := by
    let embed : {z // z ∈ F} →
        {t : Face (rooted C).toPre 2 // ¬ ∃ f, R f ⟨t.val, t.property.1⟩} := fun z =>
      ⟨rootedColumnTriangle G z.1, by
        have hzmiss : ¬ ∃ f, R f (rootedColumnFace G z.1) := by
          have hzmem : z.1 ∈ missedColumnTriangles G R := z.2
          exact (Finset.mem_filter.mp hzmem).2
        exact hzmiss⟩
    have hembed : Function.Injective embed := by
      rintro ⟨z, hz⟩ ⟨z', hz'⟩ heq
      apply Subtype.ext
      exact rootedColumnTriangle_injective G (congrArg Subtype.val heq)
    calc
      F.card = Nat.card {z // z ∈ F} := (Nat.subtype_card F (fun _ => Iff.rfl)).symm
      _ ≤ Nat.card {t : Face (rooted C).toPre 2 //
          ¬ ∃ f, R f ⟨t.val, t.property.1⟩} := Nat.card_le_card_of_injective embed hembed
      _ = missed (rooted C) R := rfl
  have hSbound : S.card ≤ missed (rooted C) R := by
    calc
      S.card ≤ F.card := by simpa [S] using Finset.card_image_le
      _ ≤ missed (rooted C) R := hFbound
  refine ⟨S, ?_, hSbound⟩
  intro edge hedge
  obtain ⟨e, rfl⟩ := List.mem_iff_get.mp hedge
  obtain ⟨z, hz, hmiss⟩ := obstruction_has_missed G e R hR rank hrank
  have hzF : z ∈ F := by
    change z ∈ Finset.univ.filter
      (fun w => ¬ ∃ f, R f (rootedColumnFace G w))
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmiss⟩
  have hcharge : chargeVertex G z ∈ S :=
    Finset.mem_image.mpr ⟨z, hzF, rfl⟩
  have hzcol : z.1 ∈ obstructionColumns G e := (Finset.mem_filter.mp hz).2
  have hchargeEndpoint : chargeVertex G z = endVertex G e 0 ∨
      chargeVertex G z = endVertex G e 1 := by
    simp only [obstructionColumns, Finset.mem_insert, Finset.mem_singleton] at hzcol
    rcases hzcol with hz0 | hz1 | he
    · left
      simp [chargeVertex, vertexCol, hz0]
    · right
      simp [chargeVertex, vertexCol, hz1]
    · left
      simp [chargeVertex, edgeCol, he]
  rcases hchargeEndpoint with h0 | h1
  · left
    have hmem : endVertex G e 0 ∈ S := by simpa [h0] using hcharge
    simpa only [endVertex_zero] using hmem
  · right
    have hmem : endVertex G e 1 ∈ S := by simpa [h1] using hcharge
    simpa only [endVertex_one] using hmem

end TDA.Persistence.Morse.Optimal
