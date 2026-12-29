import Mathlib

universe u v w

namespace TDA.Simplicial

-- The opening sentence of compatible-face-order.md identifies the nonempty faces as the codomain.
abbrev TotalFace {V : Type u} (K : PreAbstractSimplicialComplex V) :=
  {s : Finset V // s ∈ K}

end TDA.Simplicial

namespace TDA.Filtration

section

variable {V : Type u} {α : Type w}

-- The FilterFunction note in compatible-face-order.md states weak monotonicity under inclusion.
structure FilterFunction (K : PreAbstractSimplicialComplex V)
    (α : Type w) [LinearOrder α] where
  value : TDA.Simplicial.TotalFace K → α
  mono : ∀ {τ σ : TDA.Simplicial.TotalFace K},
    τ.val ⊆ σ.val → value τ ≤ value σ

end

section

variable {V : Type u} {α : Type w} [LinearOrder α]
variable {K : PreAbstractSimplicialComplex V}

-- The tied-edge example in compatible-face-order.md distinguishes monotone from face_lt.
structure CompatibleOrder [Fintype (TDA.Simplicial.TotalFace K)]
    (f : FilterFunction K α) where
  enum : Fin (Fintype.card (TDA.Simplicial.TotalFace K)) ≃
    TDA.Simplicial.TotalFace K
  face_lt : ∀ i j, (enum i).val ⊂ (enum j).val → i < j
  monotone : Monotone (f.value ∘ enum)

end

variable {V : Type u} {α : Type v} [LinearOrder α]
variable {K : PreAbstractSimplicialComplex V}
variable [Fintype (TDA.Simplicial.TotalFace K)]

-- The second sentence of compatible-order-existence.md asserts existence with both conditions.
theorem exists_compatibleOrder (f : FilterFunction K α) :
    Nonempty (CompatibleOrder f) := by sorry

end TDA.Filtration
