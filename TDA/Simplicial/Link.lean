import TDA.Simplicial.Collapse

set_option autoImplicit false

/-!
# Links of vertices

For a vertex `v` and a preabstract simplicial complex `K`, the link `link K v` is the complex
of the nonempty finite sets `σ` with `v ∉ σ` and `insert v σ ∈ K` (`mem_link`). Faces of a
preabstract simplicial complex are nonempty, so the empty set is not a face of the link even
when `{v} ∈ K`. Every face of the link is a face of `K` not containing `v`
(`link_le_deletion`).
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

end TDA.Simplicial
