import TDA.Stability.FlowSpaceTranslation
import Mathlib.Topology.Order

/-!
# Fixed-zero normalization example

The constant map to `False` on the Sierpiński space defines a space translation whose zero
preimage map does not fix the open `{True}`. Thus zero normalization is an independent
hypothesis on a `SpaceTranslation`, not a consequence of its translation laws.
-/

open TopologicalSpace TopCat

namespace TDA.Stability.Examples

private def sierpinskiConstant : TopCat.of Prop ⟶ TopCat.of Prop :=
  TopCat.ofHom ⟨fun _ => False, continuous_const⟩

private theorem generated_open_false {s : Set Prop}
    (hs : TopologicalSpace.GenerateOpen {{True}} s) (hf : False ∈ s) : s = Set.univ := by
  induction hs with
  | basic s hs =>
      have hs' : s = ({True} : Set Prop) := by simpa using hs
      subst s
      simp at hf
  | univ => rfl
  | inter s t hs ht ihs iht =>
      rcases hf with ⟨hfs, hft⟩
      rw [ihs hfs, iht hft]
      simp
  | sUnion S hS ih =>
      obtain ⟨s, hsS, hfs⟩ := hf
      have hsu : s = Set.univ := ih s hsS hfs
      apply Set.eq_univ_iff_forall.mpr
      intro x
      exact Set.mem_sUnion.mpr ⟨s, hsS, by rw [hsu]; simp⟩

private theorem open_eq_univ_of_false_mem {V : Opens (TopCat.of Prop)} (h : False ∈ V) :
    V = ⊤ := by
  have hV : (V : Set Prop) = Set.univ := by
    apply generated_open_false
    · exact V.2
    · exact h
  exact SetLike.coe_injective hV

/-- A constant zero translation on the Sierpiński space, without zero normalization. -/
def nonNormalizedSierpinskiTranslation : TDA.Sheaf.SpaceTranslation (TopCat.of Prop) where
  T _ := sierpinskiConstant
  map_le _ V := by
    intro x hx
    have hfalse : False ∈ V := by
      change False ∈ V at hx
      exact hx
    rw [open_eq_univ_of_false_mem hfalse]
    simp
  map_comp _ _ V := by
    ext x
    change False ∈ V ↔ False ∈ V
    rfl

private def sierpinskiTrueOpen : Opens (TopCat.of Prop) :=
  ⟨{True}, TopologicalSpace.isOpen_generateFrom_of_mem (by simp)⟩

/-- The zero preimage map of this `SpaceTranslation` does not fix the open `{True}`. -/
example :
    (Opens.map (nonNormalizedSierpinskiTranslation.T 0)).obj sierpinskiTrueOpen ≠
      sierpinskiTrueOpen := by
  intro h
  have htrue : True ∈ (Opens.map (nonNormalizedSierpinskiTranslation.T 0)).obj
      sierpinskiTrueOpen := by
    rw [h]
    simp [sierpinskiTrueOpen]
  change False ∈ sierpinskiTrueOpen at htrue
  simp [sierpinskiTrueOpen] at htrue

end TDA.Stability.Examples
