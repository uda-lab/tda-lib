import TDA.Simplicial.Collapse
import Mathlib.Algebra.BigOperators.Finprod

set_option autoImplicit false

/-!
# Links of vertices

For a vertex `v` and a preabstract simplicial complex `K`, the link `link K v` is the complex
of the nonempty finite sets `σ` with `v ∉ σ` and `insert v σ ∈ K` (`mem_link`). Faces of a
preabstract simplicial complex are nonempty, so the empty set is not a face of the link even
when `{v} ∈ K`. Every face of the link is a face of `K` not containing `v`
(`link_le_deletion`).

When `{v} ∈ K` and `K` has finitely many faces, the alternating face count
`∑ᶠ s ∈ K.faces, (-1) ^ (s.card - 1)` of `K` is that of the deletion `deletion K {v}`, plus `1`
for the face `{v}`, minus that of the link (`finsum_faces_eq_deletion_add_one_sub_link`): the
faces of `K` containing `v` are `{v}` and the sets `insert v σ` with `σ` in the link, and
`insert v σ` has one vertex more than `σ`.
-/

namespace TDA.Simplicial

variable {V : Type*} [DecidableEq V]

/-- The link of `v` in `K`: the nonempty sets `σ` not containing `v` with `insert v σ ∈ K`. -/
def link (K : PreAbstractSimplicialComplex V) (v : V) : PreAbstractSimplicialComplex V where
  faces := {σ | σ.Nonempty ∧ v ∉ σ ∧ insert v σ ∈ K}
  isRelLowerSet_faces := by
    rintro σ ⟨hne, hv, hσ⟩
    refine ⟨hne, fun ρ hρ hρne => ⟨hρne, fun h => hv (hρ h), ?_⟩⟩
    exact (K.isRelLowerSet_faces hσ).2 (Finset.insert_subset_insert v hρ)
      (Finset.insert_nonempty v ρ)

/-- Membership in the link: a nonempty set not containing `v` whose union with `{v}` is a face
of `K`. -/
@[simp] theorem mem_link {K : PreAbstractSimplicialComplex V} {v : V} {σ : Finset V} :
    σ ∈ link K v ↔ σ.Nonempty ∧ v ∉ σ ∧ insert v σ ∈ K :=
  Iff.rfl

/-- Every face of the link of `v` is a face of `K` not containing `v`. -/
theorem link_le_deletion (K : PreAbstractSimplicialComplex V) (v : V) :
    link K v ≤ deletion K {v} := by
  rintro σ ⟨hne, hv, hσ⟩
  exact ⟨(K.isRelLowerSet_faces hσ).2 (Finset.subset_insert v σ) hne,
    fun h => hv (Finset.singleton_subset_iff.mp h)⟩

/-- **Alternating face count along a vertex.** If `K` has finitely many faces and `{v} ∈ K`,
the alternating face count of `K` is that of `deletion K {v}`, plus `1`, minus that of
`link K v`. -/
theorem finsum_faces_eq_deletion_add_one_sub_link {K : PreAbstractSimplicialComplex V}
    (hK : K.faces.Finite) {v : V} (hv : ({v} : Finset V) ∈ K) :
    ∑ᶠ s ∈ K.faces, (-1 : ℤ) ^ (s.card - 1) =
      ∑ᶠ s ∈ (deletion K {v}).faces, (-1 : ℤ) ^ (s.card - 1) + 1 -
        ∑ᶠ s ∈ (link K v).faces, (-1 : ℤ) ^ (s.card - 1) := by
  have hsplit : K.faces = (deletion K {v}).faces ∪
      insert ({v} : Finset V) (insert v '' (link K v).faces) := by
    ext s
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_image]
    constructor
    · intro hs
      by_cases hvs : v ∈ s
      · right
        by_cases hsv : s = {v}
        · exact Or.inl hsv
        · refine Or.inr ⟨s.erase v, ?_, Finset.insert_erase hvs⟩
          refine ⟨?_, Finset.notMem_erase v s, by rwa [Finset.insert_erase hvs]⟩
          rw [Finset.erase_nonempty hvs]
          exact Finset.nontrivial_iff_ne_singleton hvs |>.2 hsv
      · exact Or.inl ⟨hs, fun h => hvs (Finset.singleton_subset_iff.mp h)⟩
    · rintro (hs | rfl | ⟨σ, hσ, rfl⟩)
      · exact hs.1
      · exact hv
      · exact hσ.2.2
  have hlink : (link K v).faces.Finite :=
    (hK.image (Finset.erase · v)).subset fun σ hσ =>
      ⟨insert v σ, hσ.2.2, Finset.erase_insert hσ.2.1⟩
  have hdisj : Disjoint (deletion K {v}).faces
      (insert ({v} : Finset V) (insert v '' (link K v).faces)) := by
    rw [Set.disjoint_left]
    rintro s hs (rfl | ⟨σ, -, rfl⟩)
    · exact hs.2 subset_rfl
    · exact hs.2 (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v σ))
  have hnot : ({v} : Finset V) ∉ insert v '' (link K v).faces := by
    rintro ⟨σ, hσ, h⟩
    obtain ⟨w, hw⟩ := hσ.1
    have : w ∈ ({v} : Finset V) := h ▸ Finset.mem_insert_of_mem hw
    exact hσ.2.1 (Finset.mem_singleton.mp this ▸ hw)
  have hinj : Set.InjOn (insert v) (link K v).faces := fun σ hσ τ hτ h => by
    rw [← Finset.erase_insert hσ.2.1, ← Finset.erase_insert hτ.2.1, h]
  have hsum : ∑ᶠ σ ∈ (link K v).faces, (-1 : ℤ) ^ ((insert v σ).card - 1) =
      -∑ᶠ σ ∈ (link K v).faces, (-1 : ℤ) ^ (σ.card - 1) := by
    rw [← finsum_mem_neg_distrib _ hlink]
    refine finsum_mem_congr rfl fun σ hσ => ?_
    rw [Finset.card_insert_of_notMem hσ.2.1, Nat.add_sub_cancel,
      ← Nat.sub_add_cancel hσ.1.card_pos, pow_succ, Nat.add_sub_cancel]
    ring
  rw [hsplit, finsum_mem_union hdisj (hK.subset (deletion_le K {v}))
      ((hlink.image _).insert _),
    finsum_mem_insert _ hnot (hlink.image _), finsum_mem_image hinj, hsum]
  simp only [Finset.card_singleton, Nat.sub_self, pow_zero]
  ring

end TDA.Simplicial
