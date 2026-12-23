import TDA.Persistence.Morse.Optimal.Count
import Mathlib.Data.Finset.Preimage

/-!
# Rooting a finite complex and lifting a peeling order

`rooted C` relabels the faces of `C : FiniteComplex n` along `Fin.castSucc`, adds a singleton for
every label of `Fin (n + 1)` and a spoke `{Fin.castSucc i, Fin.last n}` from each old label to the
root `Fin.last n`. No triangle is added (`rootedTriEquiv`). A `Peel C` assigns each triangle a
time and possibly one of its edges such that every other triangle containing that edge has an
earlier time. `lift_peel` matches each chosen edge with its triangle and each old singleton with
its spoke; the result is an acyclic matching of `rooted C` whose pairs and the skipped triangles
add up to `n` plus the number of triangles.
-/

set_option autoImplicit false

open TDA.Simplicial TDA.Persistence.Morse

namespace TDA.Persistence.Morse.Optimal

variable {n : ℕ}

/-- A peeling order of the triangles: a time for each triangle and possibly one of its edges,
such that every other triangle containing a chosen edge has an earlier time. -/
structure Peel (C : FiniteComplex n) where
  /-- The time of a triangle. -/
  time : Face C.toPre 2 → ℕ
  /-- The edge chosen for a triangle, if any. -/
  chosen : Face C.toPre 2 → Option (Face C.toPre 1)
  /-- A chosen edge lies in its triangle. -/
  inside : ∀ t e, chosen t = some e → e.val ⊆ t.val
  /-- Every other triangle containing a chosen edge has an earlier time. -/
  earlier : ∀ t e, chosen t = some e → ∀ u : Face C.toPre 2,
    e.val ⊆ u.val → u ≠ t → time u < time t

/-- No edge is chosen for two triangles. -/
theorem Peel.chosen_injective {C : FiniteComplex n} (p : Peel C) {t t' : Face C.toPre 2}
    {e : Face C.toPre 1} (h : p.chosen t = some e) (h' : p.chosen t' = some e) : t = t' := by
  by_contra hne
  have h1 := p.earlier t e h t' (p.inside t' e h') (Ne.symm hne)
  have h2 := p.earlier t' e h' t (p.inside t e h) hne
  omega

private theorem last_not_mem_map (t : Finset (Fin n)) : Fin.last n ∉ t.map Fin.castSuccEmb := by
  simp only [Finset.mem_map, not_exists, not_and]
  intro a _ h
  exact Fin.castSucc_ne_last a h

private theorem card_spoke (i : Fin n) :
    ({Fin.castSucc i, Fin.last n} : Finset (Fin (n + 1))).card = 2 :=
  Finset.card_pair_eq_two_iff.mpr (Fin.castSucc_ne_last i)

/-- The faces of the rooted complex: relabelled old faces, all singletons and the spokes. -/
private def rootedFaces (C : FiniteComplex n) : Finset (Finset (Fin (n + 1))) :=
  C.faces.image (fun s => s.map Fin.castSuccEmb) ∪ Finset.univ.image (fun v => {v}) ∪
    Finset.univ.image (fun i : Fin n => {Fin.castSucc i, Fin.last n})

private theorem mem_rootedFaces (C : FiniteComplex n) (s : Finset (Fin (n + 1))) :
    s ∈ rootedFaces C ↔ (∃ t ∈ C.faces, s = t.map Fin.castSuccEmb) ∨
      (∃ v : Fin (n + 1), s = {v}) ∨ ∃ i : Fin n, s = {Fin.castSucc i, Fin.last n} := by
  simp only [rootedFaces, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    or_assoc]
  exact or_congr (exists_congr fun _ => and_congr_right fun _ => eq_comm)
    (or_congr (exists_congr fun _ => eq_comm) (exists_congr fun _ => eq_comm))

/-- `C` relabelled along `Fin.castSucc`, with a singleton for every label of `Fin (n + 1)` and a
spoke from each old label to the root `Fin.last n`. -/
def rooted (C : FiniteComplex n) : FiniteComplex (n + 1) where
  faces := rootedFaces C
  nonempty := by
    intro s hs
    rcases (mem_rootedFaces C s).mp hs with ⟨t, ht, rfl⟩ | ⟨v, rfl⟩ | ⟨i, rfl⟩
    · exact Finset.map_nonempty.mpr (C.nonempty t ht)
    · exact Finset.singleton_nonempty v
    · exact Finset.insert_nonempty _ _
  downClosed := by
    intro s t hs ht hts
    rw [mem_rootedFaces]
    by_cases h1 : t.card = 1
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
      exact Or.inr (Or.inl ⟨v, rfl⟩)
    have htpos := ht.card_pos
    rcases (mem_rootedFaces C s).mp hs with ⟨u, hu, rfl⟩ | ⟨v, rfl⟩ | ⟨i, rfl⟩
    · obtain ⟨w, hwu, rfl⟩ := Finset.subset_map_iff.mp hts
      exact Or.inl ⟨w, C.downClosed hu (Finset.map_nonempty.mp ht) hwu, rfl⟩
    · have := Finset.card_le_card hts
      rw [Finset.card_singleton] at this
      omega
    · have hle := Finset.card_le_card hts
      rw [card_spoke] at hle
      refine Or.inr (Or.inr ⟨i, Finset.eq_of_subset_of_card_le hts ?_⟩)
      rw [card_spoke]
      omega

/-- Membership in the rooted complex: a relabelled old face, a singleton or a spoke. -/
theorem mem_rooted_faces (C : FiniteComplex n) (s : Finset (Fin (n + 1))) :
    s ∈ (rooted C).faces ↔ (∃ t ∈ C.faces, s = t.map Fin.castSuccEmb) ∨
      (∃ v : Fin (n + 1), s = {v}) ∨ ∃ i : Fin n, s = {Fin.castSucc i, Fin.last n} :=
  mem_rootedFaces C s

private theorem map_mem_rooted (C : FiniteComplex n) {t : Finset (Fin n)} (ht : t ∈ C.toPre) :
    t.map Fin.castSuccEmb ∈ (rooted C).toPre :=
  (FiniteComplex.mem_toPre _ _).mpr ((mem_rooted_faces C _).mpr
    (Or.inl ⟨t, (FiniteComplex.mem_toPre _ _).mp ht, rfl⟩))

private theorem singleton_mem_rooted (C : FiniteComplex n) (v : Fin (n + 1)) :
    ({v} : Finset (Fin (n + 1))) ∈ (rooted C).toPre :=
  (FiniteComplex.mem_toPre _ _).mpr ((mem_rooted_faces C _).mpr (Or.inr (Or.inl ⟨v, rfl⟩)))

private theorem spoke_mem_rooted (C : FiniteComplex n) (i : Fin n) :
    ({Fin.castSucc i, Fin.last n} : Finset (Fin (n + 1))) ∈ (rooted C).toPre :=
  (FiniteComplex.mem_toPre _ _).mpr ((mem_rooted_faces C _).mpr (Or.inr (Or.inr ⟨i, rfl⟩)))

/-- A face of the rooted complex with at least three vertices is a relabelled old face. -/
private theorem old_of_three_le (C : FiniteComplex n) {s : Finset (Fin (n + 1))}
    (hs : s ∈ (rooted C).toPre) (h3 : 3 ≤ s.card) :
    ∃ t ∈ C.faces, s = t.map Fin.castSuccEmb := by
  rcases (mem_rooted_faces C s).mp ((FiniteComplex.mem_toPre _ _).mp hs) with
    h | ⟨v, rfl⟩ | ⟨i, rfl⟩
  · exact h
  · rw [Finset.card_singleton] at h3
    omega
  · rw [card_spoke] at h3
    omega

/-- The triangles of `C` and of `rooted C` correspond by relabelling: the spokes add none. -/
noncomputable def rootedTriEquiv (C : FiniteComplex n) :
    Face C.toPre 2 ≃ Face (rooted C).toPre 2 where
  toFun t := ⟨t.val.map Fin.castSuccEmb, map_mem_rooted C t.property.1, by
    rw [Finset.card_map]
    exact t.property.2⟩
  invFun s :=
    have h := old_of_three_le C s.property.1 (by rw [s.property.2])
    ⟨h.choose, (FiniteComplex.mem_toPre _ _).mpr h.choose_spec.1, by
      have hc := s.property.2
      rw [h.choose_spec.2, Finset.card_map] at hc
      exact hc⟩
  left_inv t := by
    apply Subtype.ext
    have h := old_of_three_le C (map_mem_rooted C t.property.1)
      (by rw [Finset.card_map, t.property.2])
    exact Finset.map_injective Fin.castSuccEmb h.choose_spec.2.symm
  right_inv s := by
    apply Subtype.ext
    have h := old_of_three_le C s.property.1 (by rw [s.property.2])
    exact h.choose_spec.2.symm

/-- The forward value of `rootedTriEquiv`. -/
theorem rootedTriEquiv_apply_val (C : FiniteComplex n) (t : Face C.toPre 2) :
    (rootedTriEquiv C t).val = t.val.map Fin.castSuccEmb := rfl

/-- An edge of the rooted complex lies in a relabelled triangle exactly when it is the relabelling
of an old edge of that triangle. -/
theorem subset_rootedTriEquiv_iff (C : FiniteComplex n) (t : Face C.toPre 2)
    (e : Face (rooted C).toPre 1) :
    e.val ⊆ (rootedTriEquiv C t).val ↔
      ∃ e' : Face C.toPre 1, e'.val ⊆ t.val ∧ e.val = e'.val.map Fin.castSuccEmb := by
  rw [rootedTriEquiv_apply_val]
  constructor
  · intro h
    obtain ⟨w, hwt, hw⟩ := Finset.subset_map_iff.mp h
    have hne : w.Nonempty := by
      rw [← Finset.map_nonempty (f := Fin.castSuccEmb), ← hw]
      exact Finset.card_pos.mp (by rw [e.property.2]; omega)
    have hwC : w ∈ C.toPre := (FiniteComplex.mem_toPre _ _).mpr
      (C.downClosed ((FiniteComplex.mem_toPre _ _).mp t.property.1) hne hwt)
    have hwc : w.card = 1 + 1 := by
      have hc := e.property.2
      rw [hw, Finset.card_map] at hc
      exact hc
    exact ⟨⟨w, hwC, hwc⟩, hwt, hw⟩
  · rintro ⟨e', he't, he⟩
    rw [he]
    exact Finset.map_subset_map.mpr he't

/-- If every face of `C` has at most three vertices, so does every face of `rooted C`. -/
theorem rooted_card_le (C : FiniteComplex n) (hd : ∀ s ∈ C.faces, s.card ≤ 3) :
    ∀ s ∈ (rooted C).faces, s.card ≤ 3 := by
  intro s hs
  rcases (mem_rooted_faces C s).mp hs with ⟨t, ht, rfl⟩ | ⟨v, rfl⟩ | ⟨i, rfl⟩
  · rw [Finset.card_map]
    exact hd t ht
  · rw [Finset.card_singleton]
    omega
  · rw [card_spoke]
    omega

/-- The rooted complex has exactly `n + 1` vertices. -/
theorem card_rooted_vertices (C : FiniteComplex n) :
    Nat.card (Face (rooted C).toPre 0) = n + 1 := by
  let f : Fin (n + 1) → Face (rooted C).toPre 0 :=
    fun v => ⟨{v}, singleton_mem_rooted C v, Finset.card_singleton v⟩
  have hf : Function.Bijective f := by
    constructor
    · intro v w h
      exact Finset.singleton_injective (congrArg Subtype.val h)
    · intro s
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp s.property.2
      exact ⟨v, Subtype.ext hv.symm⟩
  rw [← Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The number of triangles with no chosen edge. -/
noncomputable def skipped {C : FiniteComplex n} (p : Peel C) : ℕ :=
  Nat.card {t // p.chosen t = none}

/-! ### The lifted matching -/

section Lift

variable {C : FiniteComplex n} (p : Peel C)

/-- Each chosen edge is matched with its triangle and each old singleton with its spoke. -/
private def peelRel : Rel (rooted C) := fun σ τ =>
  (∃ t e, p.chosen t = some e ∧ σ.val = e.val.map Fin.castSuccEmb ∧
    τ.val = t.val.map Fin.castSuccEmb) ∨
  ∃ i : Fin n, σ.val = {Fin.castSucc i} ∧ τ.val = {Fin.castSucc i, Fin.last n}

private theorem peelRel_isMatching : IsMatching (peelRel p) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro σ τ (⟨t, e, h, hσ, hτ⟩ | ⟨i, hσ, hτ⟩)
    · rw [hσ, hτ, covBy_iff_subset_card, Finset.card_map, Finset.card_map, e.property.2,
        t.property.2]
      exact ⟨Finset.map_subset_map.mpr (p.inside t e h), rfl⟩
    · rw [hσ, hτ, covBy_iff_subset_card, card_spoke, Finset.card_singleton]
      exact ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _), rfl⟩
  · rintro σ τ τ' (⟨t, e, h, hσ, hτ⟩ | ⟨i, hσ, hτ⟩) (⟨t', e', h', hσ', hτ'⟩ | ⟨i', hσ', hτ'⟩)
    · have he : e = e' :=
        Subtype.ext (Finset.map_injective Fin.castSuccEmb (hσ.symm.trans hσ'))
      subst he
      have ht := p.chosen_injective h h'
      subst ht
      exact Subtype.ext (hτ.trans hτ'.symm)
    · have hc := congrArg Finset.card (hσ.symm.trans hσ')
      rw [Finset.card_map, e.property.2, Finset.card_singleton] at hc
      omega
    · have hc := congrArg Finset.card (hσ.symm.trans hσ')
      rw [Finset.card_map, e'.property.2, Finset.card_singleton] at hc
      omega
    · have hi : i = i' := Fin.castSucc_injective n
        (Finset.singleton_injective (hσ.symm.trans hσ'))
      subst hi
      exact Subtype.ext (hτ.trans hτ'.symm)
  · rintro σ σ' τ (⟨t, e, h, hσ, hτ⟩ | ⟨i, hσ, hτ⟩) (⟨t', e', h', hσ', hτ'⟩ | ⟨i', hσ', hτ'⟩)
    · have ht : t = t' :=
        Subtype.ext (Finset.map_injective Fin.castSuccEmb (hτ.symm.trans hτ'))
      subst ht
      have he : e = e' := Option.some_injective _ (h.symm.trans h')
      subst he
      exact Subtype.ext (hσ.trans hσ'.symm)
    · have hc := congrArg Finset.card (hτ.symm.trans hτ')
      rw [Finset.card_map, t.property.2, card_spoke] at hc
      omega
    · have hc := congrArg Finset.card (hτ.symm.trans hτ')
      rw [Finset.card_map, t'.property.2, card_spoke] at hc
      omega
    · have hmem : Fin.castSucc i ∈ τ.val := by
        rw [hτ]
        exact Finset.mem_insert_self _ _
      rw [hτ'] at hmem
      rcases Finset.mem_insert.mp hmem with hi | hi
      · have hi' : i = i' := Fin.castSucc_injective n hi
        subst hi'
        exact Subtype.ext (hσ.trans hσ'.symm)
      · exact absurd (Finset.mem_singleton.mp hi) (Fin.castSucc_ne_last i)
  · rintro σ τ ρ (⟨t, e, h, hσ, hτ⟩ | ⟨i, hσ, hτ⟩) (⟨t', e', h', hσ', hτ'⟩ | ⟨i', hσ', hτ'⟩)
    · have hc := congrArg Finset.card (hτ.symm.trans hσ')
      rw [Finset.card_map, Finset.card_map, t.property.2, e'.property.2] at hc
      omega
    · have hc := congrArg Finset.card (hτ.symm.trans hσ')
      rw [Finset.card_map, t.property.2, Finset.card_singleton] at hc
      omega
    · have hl : Fin.last n ∈ e'.val.map Fin.castSuccEmb := by
        rw [← hσ', hτ]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      exact last_not_mem_map _ hl
    · have hl : Fin.last n ∈ ({Fin.castSucc i'} : Finset (Fin (n + 1))) := by
        rw [← hσ', hτ]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      exact Fin.castSucc_ne_last i' (Finset.mem_singleton.mp hl).symm

open Classical in
/-- The topological rank of the lifted matching. Triangles at time `s` and their chosen edges
get `n + 2 * s + 2` and `n + 2 * s + 1`; above every triangle come the unchosen old edges, the
old vertices, the spokes and the root; faces with at least four vertices get `n - card`. -/
private noncomputable def peelRank (s : Finset (Fin (n + 1))) : ℕ :=
  if Fin.last n ∈ s then
    (if s.card = 1 then n + 2 * Finset.univ.sup p.time + 6
      else n + 2 * Finset.univ.sup p.time + 5)
  else if s.card = 1 then n + 2 * Finset.univ.sup p.time + 4
  else if h : ∃ te : Face C.toPre 2 × Face C.toPre 1,
      p.chosen te.1 = some te.2 ∧ s = te.2.val.map Fin.castSuccEmb then
    n + 2 * p.time h.choose.1 + 1
  else if s.card = 2 then n + 2 * Finset.univ.sup p.time + 3
  else if h : ∃ t : Face C.toPre 2, s = t.val.map Fin.castSuccEmb then
    n + 2 * p.time h.choose + 2
  else n - s.card

private theorem time_le_sup (t : Face C.toPre 2) : p.time t ≤ Finset.univ.sup p.time :=
  Finset.le_sup (Finset.mem_univ t)

private theorem peelRank_chosen {t : Face C.toPre 2} {e : Face C.toPre 1}
    (h : p.chosen t = some e) :
    peelRank p (e.val.map Fin.castSuccEmb) = n + 2 * p.time t + 1 := by
  have hex : ∃ te : Face C.toPre 2 × Face C.toPre 1,
      p.chosen te.1 = some te.2 ∧ e.val.map Fin.castSuccEmb = te.2.val.map Fin.castSuccEmb :=
    ⟨(t, e), h, rfl⟩
  have hc : (e.val.map Fin.castSuccEmb).card ≠ 1 := by
    rw [Finset.card_map, e.property.2]
    omega
  rw [peelRank, ite_eq_right (last_not_mem_map _), ite_eq_right hc, dite_eq_left hex]
  obtain ⟨h1, h2⟩ := hex.choose_spec
  have he : hex.choose.2 = e :=
    Subtype.ext (Finset.map_injective Fin.castSuccEmb h2.symm)
  rw [he] at h1
  rw [p.chosen_injective h1 h]

private theorem peelRank_unchosen {e : Face C.toPre 1}
    (h : ∀ t, p.chosen t ≠ some e) :
    peelRank p (e.val.map Fin.castSuccEmb) = n + 2 * Finset.univ.sup p.time + 3 := by
  have hnex : ¬ ∃ te : Face C.toPre 2 × Face C.toPre 1,
      p.chosen te.1 = some te.2 ∧ e.val.map Fin.castSuccEmb = te.2.val.map Fin.castSuccEmb := by
    rintro ⟨⟨t, e'⟩, h1, h2⟩
    have he : e' = e := Subtype.ext (Finset.map_injective Fin.castSuccEmb h2.symm)
    subst he
    exact h t h1
  have hc : (e.val.map Fin.castSuccEmb).card = 2 := by
    rw [Finset.card_map, e.property.2]
  rw [peelRank, ite_eq_right (last_not_mem_map _), ite_eq_right (by omega), dite_eq_right hnex,
    ite_eq_left hc]

private theorem peelRank_tri (t : Face C.toPre 2) :
    peelRank p (t.val.map Fin.castSuccEmb) = n + 2 * p.time t + 2 := by
  have hc : (t.val.map Fin.castSuccEmb).card = 3 := by
    rw [Finset.card_map, t.property.2]
  have hnex : ¬ ∃ te : Face C.toPre 2 × Face C.toPre 1,
      p.chosen te.1 = some te.2 ∧ t.val.map Fin.castSuccEmb = te.2.val.map Fin.castSuccEmb := by
    rintro ⟨⟨t', e'⟩, -, h2⟩
    have := congrArg Finset.card h2
    rw [hc, Finset.card_map, e'.property.2] at this
    omega
  have hex : ∃ t' : Face C.toPre 2, t.val.map Fin.castSuccEmb = t'.val.map Fin.castSuccEmb :=
    ⟨t, rfl⟩
  rw [peelRank, ite_eq_right (last_not_mem_map _), ite_eq_right (by omega), dite_eq_right hnex,
    ite_eq_right (by omega), dite_eq_left hex]
  have ht : hex.choose = t :=
    Subtype.ext (Finset.map_injective Fin.castSuccEmb hex.choose_spec.symm)
  rw [ht]

private theorem peelRank_big {s : Finset (Fin n)} (h4 : 4 ≤ s.card) :
    peelRank p (s.map Fin.castSuccEmb) = n - s.card := by
  have hc : (s.map Fin.castSuccEmb).card = s.card := Finset.card_map _
  have hnex : ¬ ∃ te : Face C.toPre 2 × Face C.toPre 1,
      p.chosen te.1 = some te.2 ∧ s.map Fin.castSuccEmb = te.2.val.map Fin.castSuccEmb := by
    rintro ⟨⟨t', e'⟩, -, h2⟩
    have := congrArg Finset.card h2
    rw [hc, Finset.card_map, e'.property.2] at this
    omega
  have hnex' : ¬ ∃ t' : Face C.toPre 2, s.map Fin.castSuccEmb = t'.val.map Fin.castSuccEmb := by
    rintro ⟨t', h2⟩
    have := congrArg Finset.card h2
    rw [hc, Finset.card_map, t'.property.2] at this
    omega
  rw [peelRank, ite_eq_right (last_not_mem_map _), ite_eq_right (by omega), dite_eq_right hnex,
    ite_eq_right (by omega), dite_eq_right hnex', hc]

private theorem peelRank_old_vertex (v : Fin n) :
    peelRank p {Fin.castSucc v} = n + 2 * Finset.univ.sup p.time + 4 := by
  have hl : Fin.last n ∉ ({Fin.castSucc v} : Finset (Fin (n + 1))) := fun h =>
    Fin.castSucc_ne_last v (Finset.mem_singleton.mp h).symm
  rw [peelRank, ite_eq_right hl, ite_eq_left (Finset.card_singleton _)]

private theorem peelRank_spoke (i : Fin n) :
    peelRank p {Fin.castSucc i, Fin.last n} = n + 2 * Finset.univ.sup p.time + 5 := by
  rw [peelRank, ite_eq_left (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), card_spoke,
    ite_eq_right (by omega)]

private theorem peelRank_root :
    peelRank p {Fin.last n} = n + 2 * Finset.univ.sup p.time + 6 := by
  rw [peelRank, ite_eq_left (Finset.mem_singleton_self _), ite_eq_left (Finset.card_singleton _)]

/-- The rank of a relabelled old edge is at most the rank of an unchosen edge. -/
private theorem peelRank_edge_le (e : Face C.toPre 1) :
    peelRank p (e.val.map Fin.castSuccEmb) ≤ n + 2 * Finset.univ.sup p.time + 3 := by
  by_cases h : ∃ t, p.chosen t = some e
  · obtain ⟨t, ht⟩ := h
    rw [peelRank_chosen p ht]
    have := time_le_sup p t
    omega
  · push Not at h
    rw [peelRank_unchosen p h]

private theorem peelRank_isTopologicalRank :
    IsTopologicalRank (peelRel p) (fun σ => peelRank p σ.val) := by
  rintro u v (⟨hcov, hn⟩ | (⟨t, e, h, hu, hv⟩ | ⟨i, hu, hv⟩))
  · obtain ⟨hsub, hcard⟩ := covBy_iff_subset_card.mp hcov
    have hvpos : 0 < v.val.card :=
      ((rooted C).nonempty v.val ((FiniteComplex.mem_toPre _ _).mp v.property)).card_pos
    rcases (mem_rooted_faces C u.val).mp ((FiniteComplex.mem_toPre _ _).mp u.property) with
      ⟨s, hs, hus⟩ | ⟨w, hus⟩ | ⟨i, hus⟩
    · -- `u` is a relabelled old face
      rw [hus] at hsub hcard
      obtain ⟨w, hws, hvw⟩ := Finset.subset_map_iff.mp hsub
      rw [hvw, Finset.card_map, Finset.card_map] at hcard
      have hwpos : 0 < w.card := by
        rw [hvw, Finset.card_map] at hvpos
        exact hvpos
      have hwC : w ∈ C.toPre := (FiniteComplex.mem_toPre _ _).mpr
        (C.downClosed hs (Finset.card_pos.mp hwpos) hws)
      have hsC : s ∈ C.toPre := (FiniteComplex.mem_toPre _ _).mpr hs
      change peelRank p u.val < peelRank p v.val
      rw [hus, hvw]
      by_cases hw1 : w.card = 1
      · -- an old edge above an old vertex
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hw1
        rw [Finset.map_singleton, Fin.castSuccEmb_apply, peelRank_old_vertex]
        have := peelRank_edge_le p ⟨s, hsC, by omega⟩
        exact lt_of_le_of_lt this (by omega)
      by_cases hw2 : w.card = 2
      · -- a triangle above an old edge
        let t' : Face C.toPre 2 := ⟨s, hsC, by omega⟩
        let e' : Face C.toPre 1 := ⟨w, hwC, by omega⟩
        change peelRank p (t'.val.map Fin.castSuccEmb) < peelRank p (e'.val.map Fin.castSuccEmb)
        rw [peelRank_tri]
        by_cases hch : ∃ t₀, p.chosen t₀ = some e'
        · obtain ⟨t₀, h₀⟩ := hch
          rw [peelRank_chosen p h₀]
          have hne : t' ≠ t₀ := by
            rintro rfl
            apply hn
            exact Or.inl ⟨t', e', h₀, by rw [hvw], by rw [hus]⟩
          have := p.earlier t₀ e' h₀ t' hws hne
          omega
        · push Not at hch
          rw [peelRank_unchosen p hch]
          have := time_le_sup p t'
          omega
      · -- a face with at least four vertices
        have hs4 : 4 ≤ s.card := by omega
        have hsn : s.card ≤ n := (Finset.card_le_univ s).trans_eq (Fintype.card_fin n)
        rw [peelRank_big p hs4]
        by_cases hw3 : w.card = 3
        · change n - s.card < peelRank p ((⟨w, hwC, hw3⟩ : Face C.toPre 2).val.map
            Fin.castSuccEmb)
          rw [peelRank_tri]
          omega
        · rw [peelRank_big p (by omega)]
          omega
    · -- `u` is a singleton: no face below it
      rw [hus, Finset.card_singleton] at hcard
      omega
    · -- `u` is a spoke: below it are its old vertex, which is matched with it, and the root
      rw [hus, card_spoke] at hcard
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by omega : v.val.card = 1)
      have hxu : x ∈ ({Fin.castSucc i, Fin.last n} : Finset (Fin (n + 1))) := by
        rw [← hus]
        exact hsub (by rw [hx]; exact Finset.mem_singleton_self x)
      change peelRank p u.val < peelRank p v.val
      rw [hus, hx, peelRank_spoke]
      rcases Finset.mem_insert.mp hxu with rfl | hxl
      · exact absurd (Or.inr ⟨i, hx, hus⟩) hn
      · rw [Finset.mem_singleton.mp hxl, peelRank_root]
        omega
  · change peelRank p u.val < peelRank p v.val
    rw [hu, hv, peelRank_chosen p h, peelRank_tri]
    omega
  · change peelRank p u.val < peelRank p v.val
    rw [hu, hv, peelRank_old_vertex, peelRank_spoke]
    omega

/-- The pairs of the lifted matching: the spokes and the chosen edges. -/
private theorem pairs_peelRel :
    pairs (rooted C) (peelRel p) =
      n + Nat.card {te : Face C.toPre 2 × Face C.toPre 1 // p.chosen te.1 = some te.2} := by
  let f : Fin n ⊕ {te : Face C.toPre 2 × Face C.toPre 1 // p.chosen te.1 = some te.2} →
      {q : FaceOf (rooted C) × FaceOf (rooted C) // peelRel p q.1 q.2} :=
    Sum.elim
      (fun i => ⟨(⟨{Fin.castSucc i}, singleton_mem_rooted C _⟩,
        ⟨{Fin.castSucc i, Fin.last n}, spoke_mem_rooted C i⟩), Or.inr ⟨i, rfl, rfl⟩⟩)
      (fun te => ⟨(⟨te.val.2.val.map Fin.castSuccEmb, map_mem_rooted C te.val.2.property.1⟩,
        ⟨te.val.1.val.map Fin.castSuccEmb, map_mem_rooted C te.val.1.property.1⟩),
        Or.inl ⟨te.val.1, te.val.2, te.property, rfl, rfl⟩⟩)
  have hf : Function.Bijective f := by
    constructor
    · rintro (i | ⟨⟨t, e⟩, h⟩) (i' | ⟨⟨t', e'⟩, h'⟩) hq
      · have := congrArg (fun q => q.val.1.val) hq
        simp only [f, Sum.elim_inl] at this
        rw [Fin.castSucc_injective n (Finset.singleton_injective this)]
      · have := congrArg (fun q => q.val.1.val.card) hq
        simp only [f, Sum.elim_inl, Sum.elim_inr, Finset.card_singleton, Finset.card_map,
          e'.property.2] at this
        omega
      · have := congrArg (fun q => q.val.1.val.card) hq
        simp only [f, Sum.elim_inl, Sum.elim_inr, Finset.card_singleton, Finset.card_map,
          e.property.2] at this
        omega
      · have ht := congrArg (fun q => q.val.2.val) hq
        simp only [f, Sum.elim_inr] at ht
        have ht' : t = t' := Subtype.ext (Finset.map_injective Fin.castSuccEmb ht)
        subst ht'
        have he : e = e' := Option.some_injective _ (h.symm.trans h')
        subst he
        rfl
    · rintro ⟨⟨σ, τ⟩, ⟨t, e, h, hσ, hτ⟩ | ⟨i, hσ, hτ⟩⟩
      · refine ⟨Sum.inr ⟨(t, e), h⟩, ?_⟩
        apply Subtype.ext
        apply Prod.ext
        · exact Subtype.ext hσ.symm
        · exact Subtype.ext hτ.symm
      · refine ⟨Sum.inl i, ?_⟩
        apply Subtype.ext
        apply Prod.ext
        · exact Subtype.ext hσ.symm
        · exact Subtype.ext hτ.symm
  unfold pairs
  rw [← Nat.card_eq_of_bijective f hf, Nat.card_sum, Nat.card_eq_fintype_card (α := Fin n),
    Fintype.card_fin]

private theorem card_chosen_add_skipped :
    Nat.card {te : Face C.toPre 2 × Face C.toPre 1 // p.chosen te.1 = some te.2} +
      skipped p = Nat.card (Face C.toPre 2) := by
  have h1 : Nat.card {te : Face C.toPre 2 × Face C.toPre 1 // p.chosen te.1 = some te.2} =
      Nat.card {t : Face C.toPre 2 // ¬ p.chosen t = none} := by
    refine Nat.card_eq_of_bijective (fun te => ⟨te.val.1, by rw [te.property]; simp⟩) ⟨?_, ?_⟩
    · rintro ⟨⟨t, e⟩, h⟩ ⟨⟨t', e'⟩, h'⟩ hq
      have ht : t = t' := congrArg Subtype.val hq
      subst ht
      have he : e = e' := Option.some_injective _ (h.symm.trans h')
      subst he
      rfl
    · rintro ⟨t, ht⟩
      obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp ht
      exact ⟨⟨(t, e), he⟩, rfl⟩
  rw [h1, skipped, add_comm, ← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl _)

end Lift

/-- A peeling order lifts to an acyclic matching of the rooted complex whose pairs and skipped
triangles add up to `n` plus the number of triangles. -/
theorem lift_peel {C : FiniteComplex n} (p : Peel C) :
    ∃ R : Rel (rooted C), IsAcyclicMatching R ∧
      pairs (rooted C) R + skipped p = n + Nat.card (Face C.toPre 2) := by
  refine ⟨peelRel p, ⟨peelRel_isMatching p, (peelRank_isTopologicalRank p).isAcyclic⟩, ?_⟩
  rw [pairs_peelRel, Nat.add_assoc, card_chosen_add_skipped]

end TDA.Persistence.Morse.Optimal
