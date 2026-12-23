import TDA.Persistence.Morse.AcyclicMatching
import TDA.Simplicial.FiniteComplex
import Mathlib.Data.Fintype.Lattice

/-!
# Pair counts of acyclic matchings on a finite complex

For a finite complex `C : FiniteComplex n` and a relation `R` on its faces, `pairs C R` counts
the related pairs, `lowerCount C R d` those whose lower face has `d + 1` vertices, and
`missed C R` the triangles that are not the upper face of a pair. `reaches C b` states that
some acyclic matching has at least `b` pairs. On a complex of dimension at most two a matching
splits its pairs into vertex–edge and edge–triangle pairs (`pairs_eq_lowerCount`), the
edge–triangle pairs and the missed triangles exhaust the triangles
(`lowerCount_one_add_missed`), and on a complex with at least one supported vertex an acyclic
matching leaves at least one supported vertex out of every vertex–edge pair
(`lowerCount_zero_add_one_le`). `critical_add_two_mul_pairs` counts the faces in no
pair.
-/

set_option autoImplicit false

open TDA.Simplicial TDA.Persistence.Morse

namespace TDA.Persistence.Morse.Optimal

variable {n : ℕ}

/-- The supported faces of a finite complex. -/
abbrev FaceOf (C : FiniteComplex n) := TotalFace C.toPre

/-- A relation on the supported faces. -/
abbrev Rel (C : FiniteComplex n) := FaceOf C → FaceOf C → Prop

/-- The number of related pairs. -/
noncomputable def pairs (C : FiniteComplex n) (R : Rel C) : ℕ :=
  Nat.card {p : FaceOf C × FaceOf C // R p.1 p.2}

/-- The number of triangles that are not the upper face of a related pair. -/
noncomputable def missed (C : FiniteComplex n) (R : Rel C) : ℕ :=
  Nat.card {t : Face C.toPre 2 // ¬ ∃ e, R e ⟨t.val, t.property.1⟩}

/-- Some acyclic matching on the faces of `C` has at least `b` pairs. -/
def reaches (C : FiniteComplex n) (b : ℕ) : Prop :=
  ∃ R : Rel C, IsAcyclicMatching R ∧ b ≤ pairs C R

/-- The number of related pairs whose lower face has `d + 1` vertices. -/
noncomputable def lowerCount (C : FiniteComplex n) (R : Rel C) (d : ℕ) : ℕ :=
  Nat.card {p : FaceOf C × FaceOf C // R p.1 p.2 ∧ p.1.val.card = d + 1}

variable (C : FiniteComplex n) (R : Rel C)

/-- On a complex of dimension at most two, the pairs of a matching are the vertex–edge pairs
and the edge–triangle pairs. -/
theorem pairs_eq_lowerCount (hd : ∀ s ∈ C.faces, s.card ≤ 3) (hR : IsMatching R) :
    pairs C R = lowerCount C R 0 + lowerCount C R 1 := by
  classical
  have hcases : ∀ q : {p : FaceOf C × FaceOf C // R p.1 p.2},
      q.1.1.val.card = 0 + 1 ∨ q.1.1.val.card = 1 + 1 := by
    rintro ⟨⟨σ, τ⟩, h⟩
    have hc := (covBy_iff_subset_card.mp (hR.covBy h)).2
    change τ.val.card = σ.val.card + 1 at hc
    have h1 : 0 < σ.val.card :=
      (C.nonempty σ.val ((C.mem_toPre σ.val).mp σ.property)).card_pos
    have h3 := hd τ.val ((C.mem_toPre τ.val).mp τ.property)
    change σ.val.card = 0 + 1 ∨ σ.val.card = 1 + 1
    omega
  unfold pairs lowerCount
  rw [← Nat.card_sum]
  refine Nat.card_congr ((Equiv.sumCompl (fun q : {p : FaceOf C × FaceOf C // R p.1 p.2} =>
    q.1.1.val.card = 0 + 1)).symm.trans (Equiv.sumCongr
      (Equiv.subtypeSubtypeEquivSubtypeInter (fun p : FaceOf C × FaceOf C => R p.1 p.2)
        (fun p : FaceOf C × FaceOf C => p.1.val.card = 0 + 1)) ?_))
  exact (Equiv.subtypeEquivRight (fun q : {p : FaceOf C × FaceOf C // R p.1 p.2} =>
    ⟨fun h => (hcases q).resolve_left h,
    fun h h' => by omega⟩)).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (fun p : FaceOf C × FaceOf C => R p.1 p.2)
        (fun p : FaceOf C × FaceOf C => p.1.val.card = 1 + 1))

/-- The edge–triangle pairs of a matching and the missed triangles exhaust the triangles. -/
theorem lowerCount_one_add_missed (hR : IsMatching R) :
    lowerCount C R 1 + missed C R = Nat.card (Face C.toPre 2) := by
  classical
  have hcov : ∀ {σ τ : FaceOf C}, R σ τ → τ.val.card = σ.val.card + 1 :=
    fun h => (covBy_iff_subset_card.mp (hR.covBy h)).2
  let f : {p : FaceOf C × FaceOf C // R p.1 p.2 ∧ p.1.val.card = 1 + 1} →
      {t : Face C.toPre 2 // ∃ e, R e ⟨t.val, t.property.1⟩} :=
    fun p => ⟨⟨p.1.2.val, p.1.2.property, by
      have h1 := hcov p.2.1
      have h2 := p.2.2
      omega⟩, p.1.1, p.2.1⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨σ, τ⟩, h, hc⟩ ⟨⟨σ', τ'⟩, h', hc'⟩ heq
      have hτ : τ = τ' := Subtype.ext (congrArg (fun t => t.1.val) heq)
      subst hτ
      have hσ := hR.upper_unique h h'
      subst hσ
      rfl
    · rintro ⟨t, e, he⟩
      refine ⟨⟨(e, ⟨t.val, t.property.1⟩), he, ?_⟩, rfl⟩
      have h1 := hcov he
      have h2 : t.val.card = 2 + 1 := t.property.2
      change t.val.card = e.val.card + 1 at h1
      change e.val.card = 1 + 1
      omega
  unfold lowerCount missed
  rw [Nat.card_eq_of_bijective f hf, ← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl _)

/-- On a complex with at least one supported vertex, an acyclic matching leaves a supported vertex
of maximal rank out of every vertex–edge pair. -/
theorem lowerCount_zero_add_one_le (hR : IsAcyclicMatching R)
    (hv : Nonempty (Face C.toPre 0)) :
    lowerCount C R 0 + 1 ≤ Nat.card (Face C.toPre 0) := by
  classical
  obtain ⟨rank, hrank⟩ := isAcyclic_iff_exists_rank.mp hR.2
  have hmax := Finite.exists_max fun v : Face C.toPre 0 =>
    rank (⟨v.val, v.property.1⟩ : FaceOf C)
  obtain ⟨v₀, hv₀⟩ := hmax
  have hfree : ¬ ∃ e, R ⟨v₀.val, v₀.property.1⟩ e := by
    rintro ⟨e, he⟩
    obtain ⟨-, hcard⟩ := covBy_iff_subset_card.mp (hR.1.covBy he)
    have hv₀card : v₀.val.card = 0 + 1 := v₀.property.2
    change e.val.card = v₀.val.card + 1 at hcard
    have hsub : ¬ e.val ⊆ v₀.val := fun h => by
      have := Finset.card_le_card h
      omega
    obtain ⟨a, hae, hav⟩ := Finset.not_subset.mp hsub
    have hmem : ({a} : Finset (Fin n)) ∈ C.toPre :=
      (C.mem_toPre _).mpr (C.downClosed ((C.mem_toPre _).mp e.property)
        (Finset.singleton_nonempty a) (Finset.singleton_subset_iff.mpr hae))
    let w : Face C.toPre 0 := ⟨{a}, hmem, Finset.card_singleton a⟩
    have hcov : ({a} : Finset (Fin n)) ⋖ e.val :=
      covBy_iff_subset_card.mpr ⟨Finset.singleton_subset_iff.mpr hae, by
        rw [Finset.card_singleton]
        omega⟩
    have hnot : ¬ R ⟨{a}, hmem⟩ e := by
      intro h
      have hw := hR.1.upper_unique h he
      apply hav
      have hval : ({a} : Finset (Fin n)) = v₀.val := congrArg Subtype.val hw
      rw [← hval]
      exact Finset.mem_singleton_self a
    have h1 : rank ⟨v₀.val, v₀.property.1⟩ < rank e := hrank _ _ (Or.inr he)
    have h2 : rank e < rank ⟨{a}, hmem⟩ := hrank _ _ (Or.inl ⟨hcov, hnot⟩)
    have h3 := hv₀ w
    change rank ⟨{a}, hmem⟩ ≤ rank ⟨v₀.val, v₀.property.1⟩ at h3
    omega
  let g : {p : FaceOf C × FaceOf C // R p.1 p.2 ∧ p.1.val.card = 0 + 1} →
      {v : Face C.toPre 0 // ∃ e, R ⟨v.val, v.property.1⟩ e} :=
    fun p => ⟨⟨p.1.1.val, p.1.1.property, p.2.2⟩, p.1.2, p.2.1⟩
  have hg : Function.Injective g := by
    rintro ⟨⟨σ, τ⟩, h, hc⟩ ⟨⟨σ', τ'⟩, h', hc'⟩ heq
    have hσ : σ = σ' := Subtype.ext (congrArg (fun v => v.1.val) heq)
    subst hσ
    have hτ := hR.1.lower_unique h h'
    subst hτ
    rfl
  have hle := Nat.card_le_card_of_injective g hg
  have hlt : Nat.card {v : Face C.toPre 0 // ∃ e, R ⟨v.val, v.property.1⟩ e} <
      Nat.card (Face C.toPre 0) := by
    have := Fintype.ofFinite (Face C.toPre 0)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_lt
      (p := fun v : Face C.toPre 0 => ∃ e, R ⟨v.val, v.property.1⟩ e) hfree
  unfold lowerCount
  omega

/-- The faces in no pair of a matching, together with the two faces of each pair, are all the
faces. -/
theorem critical_add_two_mul_pairs (hR : IsMatching R) :
    Nat.card {σ : FaceOf C // (¬ ∃ τ, R σ τ) ∧ ¬ ∃ τ, R τ σ} + 2 * pairs C R =
      Nat.card (FaceOf C) := by
  classical
  have hL : Nat.card {σ : FaceOf C // ∃ τ, R σ τ} = pairs C R := by
    unfold pairs
    symm
    refine Nat.card_eq_of_bijective
      (fun p : {p : FaceOf C × FaceOf C // R p.1 p.2} => ⟨p.1.1, p.1.2, p.2⟩) ⟨?_, ?_⟩
    · rintro ⟨⟨σ, τ⟩, h⟩ ⟨⟨σ', τ'⟩, h'⟩ heq
      have hσ : σ = σ' := congrArg Subtype.val heq
      subst hσ
      have hτ := hR.lower_unique h h'
      subst hτ
      rfl
    · rintro ⟨σ, τ, h⟩
      exact ⟨⟨(σ, τ), h⟩, rfl⟩
  have hU : Nat.card {σ : FaceOf C // ∃ τ, R τ σ} = pairs C R := by
    unfold pairs
    symm
    refine Nat.card_eq_of_bijective
      (fun p : {p : FaceOf C × FaceOf C // R p.1 p.2} => ⟨p.1.2, p.1.1, p.2⟩) ⟨?_, ?_⟩
    · rintro ⟨⟨σ, τ⟩, h⟩ ⟨⟨σ', τ'⟩, h'⟩ heq
      have hτ : τ = τ' := congrArg Subtype.val heq
      subst hτ
      have hσ := hR.upper_unique h h'
      subst hσ
      rfl
    · rintro ⟨τ, σ, h⟩
      exact ⟨⟨(σ, τ), h⟩, rfl⟩
  rw [Nat.card_eq_fintype_card (α := FaceOf C), ← Finset.card_univ]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype] at hL hU ⊢
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun σ : FaceOf C => (∃ τ, R σ τ) ∨ ∃ τ, R τ σ)
  have hdisj : Disjoint (Finset.univ.filter fun σ : FaceOf C => ∃ τ, R σ τ)
      (Finset.univ.filter fun σ : FaceOf C => ∃ τ, R τ σ) :=
    Finset.disjoint_filter.mpr fun _ _ ⟨_, h1⟩ ⟨_, h2⟩ => hR.disjoint h2 h1
  rw [Finset.filter_or, Finset.card_union_of_disjoint hdisj] at hsplit
  have hcrit :
      (Finset.univ.filter fun σ : FaceOf C => (¬ ∃ τ, R σ τ) ∧ ¬ ∃ τ, R τ σ) =
      Finset.univ.filter fun σ : FaceOf C => ¬ ((∃ τ, R σ τ) ∨ ∃ τ, R τ σ) :=
    Finset.filter_congr fun _ _ => not_or.symm
  rw [hcrit]
  omega

end TDA.Persistence.Morse.Optimal
