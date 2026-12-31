import ComparatorChallenge.ReferencePersistenceBasic
import Mathlib.Order.Interval.Set.OrdConnected

set_option autoImplicit false

universe u v

namespace TDA.Persistence.SupportInterval

open CategoryTheory
open scoped Classical

section Ring

variable {k : Type u} [Ring k] {P : Type v} [Preorder P]

noncomputable def fiber (S : Set P) (p : P) : Submodule k k := by
  classical
  exact if p ∈ S then ⊤ else ⊥

omit [Preorder P] in
theorem val_eq_zero (S : Set P) {p : P} (hp : p ∉ S)
    (x : fiber (k := k) S p) : (x : k) = 0 := by
  simpa [fiber, hp] using x.property

noncomputable def map (S : Set P) {p q : P} :
    fiber (k := k) S p →ₗ[k] fiber (k := k) S q := by
  classical
  exact if h : p ∈ S ∧ q ∈ S then
    Submodule.inclusion (by simp [fiber, h.1, h.2]) else 0

@[reducible]
noncomputable def module (S : Set P) (hS : S.OrdConnected) : PModule.{u,v,u} k P where
  obj p := ModuleCat.of k (fiber (k := k) S p)
  map _ := ModuleCat.ofHom (map S)
  map_id p := by
    classical
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    by_cases hp : p ∈ S
    · simp [map, hp]
    · simp [map, hp, val_eq_zero S hp x]
  map_comp {p q r} f g := by
    classical
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    by_cases hp : p ∈ S
    · by_cases hr : r ∈ S
      · have hq := hS.out hp hr ⟨leOfHom f, leOfHom g⟩
        simp [map, hp, hq, hr]
      · simp [map, hr]
    · simp [map, hp]

end Ring

end TDA.Persistence.SupportInterval
