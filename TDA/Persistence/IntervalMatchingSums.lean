import TDA.Persistence.IntervalMatchingSupport
import TDA.Persistence.AlgebraicFamily

/-!
# Interleavings of algebraic sums from matching data
-/

set_option autoImplicit false

universe u

namespace TDA.Persistence.IntervalMatching

open CategoryTheory CategoryTheory.Limits RealShift
open scoped NNReal Classical

variable {k : Type u} [Field k] {ε : ℝ≥0}

private theorem algebraicFamilyHom_ext {ι : Type}
    (F : ι → PModule.{u,0,u} k ℝ) {M : PModule.{u,0,u} k ℝ}
    {f g : AlgebraicFamily.familyModule F ⟶ M}
    (h : ∀ i, AlgebraicFamily.inclusion F i ≫ f =
      AlgebraicFamily.inclusion F i ≫ g) : f = g := by
  apply NatTrans.ext
  funext t
  apply ModuleCat.hom_ext
  apply DirectSum.linearMap_ext
  intro i
  apply LinearMap.ext
  intro x
  change ((f.app t).hom ∘ₗ DirectSum.lof k ι
      (fun i => (F i).obj t) i) x =
    ((g.app t).hom ∘ₗ DirectSum.lof k ι (fun i => (F i).obj t) i) x
  have hi := congrArg (fun α => (α.app t).hom x) (h i)
  change (f.app t).hom (DirectSum.lof k ι (fun j => (F j).obj t) i x) =
    (g.app t).hom (DirectSum.lof k ι (fun j => (F j).obj t) i x) at hi
  exact hi

private noncomputable def matchedFamilyMap {ι κ : Type}
    (F : ι → PModule.{u,0,u} k ℝ) (G : κ → PModule.{u,0,u} k ℝ)
    (σ : ι → Option κ)
    (η : ∀ i j, (σ i = some j) → (F i ⟶ (shift ε).obj (G j))) :
    AlgebraicFamily.familyModule F ⟶ (shift ε).obj (AlgebraicFamily.familyModule G) :=
  AlgebraicFamily.desc F (fun i =>
    if h : ∃ j, σ i = some j then
      η i h.choose h.choose_spec ≫ (shift ε).map (AlgebraicFamily.inclusion G h.choose)
    else 0)

private theorem matchedFamilyMap_restrict_none {ι κ : Type}
    (F : ι → PModule.{u,0,u} k ℝ) (G : κ → PModule.{u,0,u} k ℝ)
    (σ : ι → Option κ)
    (η : ∀ i j, (σ i = some j) → (F i ⟶ (shift ε).obj (G j))) (i : ι)
    (hi : σ i = none) :
    AlgebraicFamily.inclusion F i ≫ matchedFamilyMap F G σ η =
      0 := by
  have hn : ¬ ∃ j, σ i = some j := by simp [hi]
  simp [matchedFamilyMap, AlgebraicFamily.inclusion_desc, hn]

private theorem matchedFamilyMap_restrict_some {ι κ : Type}
    (F : ι → PModule.{u,0,u} k ℝ) (G : κ → PModule.{u,0,u} k ℝ)
    (σ : ι → Option κ)
    (η : ∀ i j, (σ i = some j) → (F i ⟶ (shift ε).obj (G j)))
    (i : ι) (j : κ) (hi : σ i = some j) :
    AlgebraicFamily.inclusion F i ≫ matchedFamilyMap F G σ η =
      η i j hi ≫ (shift ε).map (AlgebraicFamily.inclusion G j) := by
  have h : ∃ l, σ i = some l := ⟨j, hi⟩
  simp only [matchedFamilyMap, AlgebraicFamily.inclusion_desc, dite_eq_left h]
  have heq : h.choose = j := Option.some.inj (h.choose_spec.symm.trans hi)
  subst j
  rfl

private noncomputable def familyInterleavingOfPairs {ι κ : Type} (ε : ℝ≥0)
    (F : ι → PModule.{u,0,u} k ℝ) (G : κ → PModule.{u,0,u} k ℝ)
    (σ : ι → Option κ) (τ : κ → Option ι)
    (hinv : ∀ i j, σ i = some j ↔ τ j = some i)
    (pair : ∀ i j, σ i = some j → RealInterleaving ε (F i) (G j))
    (hF : ∀ i, σ i = none → transition (ε + ε) (F i) = 0)
    (hG : ∀ j, τ j = none → transition (ε + ε) (G j) = 0) :
    RealInterleaving ε (AlgebraicFamily.familyModule F)
      (AlgebraicFamily.familyModule G) := by
  let f := matchedFamilyMap F G σ (fun i j h => (pair i j h).φ)
  let g := matchedFamilyMap G F τ (fun j i h => (pair i j ((hinv i j).mpr h)).ψ)
  refine ⟨f, g, ?_, ?_⟩
  · apply algebraicFamilyHom_ext
    intro i
    cases hi : σ i with
    | none =>
      have hrestrict : AlgebraicFamily.inclusion F i ≫ f = 0 := by
        simpa [f] using matchedFamilyMap_restrict_none F G σ
          (fun i j h => (pair i j h).φ) i hi
      rw [← Category.assoc, hrestrict, zero_comp]
      rw [RealShift.transition_naturality]
      simp [hF i hi]
    | some j =>
      have hj : τ j = some i := (hinv i j).mp hi
      have hrestrictF : AlgebraicFamily.inclusion F i ≫ f =
          (pair i j hi).φ ≫ (shift ε).map (AlgebraicFamily.inclusion G j) := by
        simpa [f] using matchedFamilyMap_restrict_some F G σ
          (fun i j h => (pair i j h).φ) i j hi
      have hrestrictG : AlgebraicFamily.inclusion G j ≫ g =
          (pair i j hi).ψ ≫ (shift ε).map (AlgebraicFamily.inclusion F i) := by
        simpa [g] using matchedFamilyMap_restrict_some G F τ
          (fun j i h => (pair i j ((hinv i j).mpr h)).ψ) j i hj
      rw [← Category.assoc, hrestrictF]
      calc
        ((pair i j hi).φ ≫ (shift ε).map (AlgebraicFamily.inclusion G j)) ≫
            (shift ε).map g ≫ (compIso ε ε (AlgebraicFamily.familyModule F)).hom =
          (pair i j hi).φ ≫ (shift ε).map (AlgebraicFamily.inclusion G j ≫ g) ≫
            (compIso ε ε (AlgebraicFamily.familyModule F)).hom := by
              simp only [Functor.map_comp, Category.assoc]
        _ = (pair i j hi).φ ≫
            (shift ε).map ((pair i j hi).ψ ≫
              (shift ε).map (AlgebraicFamily.inclusion F i)) ≫
            (compIso ε ε (AlgebraicFamily.familyModule F)).hom := by rw [hrestrictG]
        _ = (pair i j hi).φ ≫ (shift ε).map (pair i j hi).ψ ≫
            (compIso ε ε (F i)).hom ≫
            (shift (ε + ε)).map (AlgebraicFamily.inclusion F i) := by
              rw [Functor.map_comp, Category.assoc, RealShift.compIso_naturality]
        _ = transition (ε + ε) (F i) ≫
            (shift (ε + ε)).map (AlgebraicFamily.inclusion F i) := by
              simpa only [Category.assoc] using congrArg
                (fun α => α ≫ (shift (ε + ε)).map (AlgebraicFamily.inclusion F i))
                (pair i j hi).φ_ψ
        _ = AlgebraicFamily.inclusion F i ≫
            transition (ε + ε) (AlgebraicFamily.familyModule F) := by
              rw [RealShift.transition_naturality]
  · apply algebraicFamilyHom_ext
    intro j
    cases hj : τ j with
    | none =>
      have hrestrict : AlgebraicFamily.inclusion G j ≫ g = 0 := by
        simpa [g] using matchedFamilyMap_restrict_none G F τ
          (fun j i h => (pair i j ((hinv i j).mpr h)).ψ) j hj
      rw [← Category.assoc, hrestrict, zero_comp]
      rw [RealShift.transition_naturality]
      simp [hG j hj]
    | some i =>
      have hi : σ i = some j := (hinv i j).mpr hj
      have hrestrictG : AlgebraicFamily.inclusion G j ≫ g =
          (pair i j hi).ψ ≫ (shift ε).map (AlgebraicFamily.inclusion F i) := by
        simpa [g] using matchedFamilyMap_restrict_some G F τ
          (fun j i h => (pair i j ((hinv i j).mpr h)).ψ) j i hj
      have hrestrictF : AlgebraicFamily.inclusion F i ≫ f =
          (pair i j hi).φ ≫ (shift ε).map (AlgebraicFamily.inclusion G j) := by
        simpa [f] using matchedFamilyMap_restrict_some F G σ
          (fun i j h => (pair i j h).φ) i j hi
      rw [← Category.assoc, hrestrictG]
      calc
        ((pair i j hi).ψ ≫ (shift ε).map (AlgebraicFamily.inclusion F i)) ≫
            (shift ε).map f ≫ (compIso ε ε (AlgebraicFamily.familyModule G)).hom =
          (pair i j hi).ψ ≫ (shift ε).map (AlgebraicFamily.inclusion F i ≫ f) ≫
            (compIso ε ε (AlgebraicFamily.familyModule G)).hom := by
              simp only [Functor.map_comp, Category.assoc]
        _ = (pair i j hi).ψ ≫
            (shift ε).map ((pair i j hi).φ ≫
              (shift ε).map (AlgebraicFamily.inclusion G j)) ≫
            (compIso ε ε (AlgebraicFamily.familyModule G)).hom := by rw [hrestrictF]
        _ = (pair i j hi).ψ ≫ (shift ε).map (pair i j hi).φ ≫
            (compIso ε ε (G j)).hom ≫
            (shift (ε + ε)).map (AlgebraicFamily.inclusion G j) := by
              rw [Functor.map_comp, Category.assoc, RealShift.compIso_naturality]
        _ = transition (ε + ε) (G j) ≫
            (shift (ε + ε)).map (AlgebraicFamily.inclusion G j) := by
              simpa only [Category.assoc] using congrArg
                (fun α => α ≫ (shift (ε + ε)).map (AlgebraicFamily.inclusion G j))
                (pair i j hi).ψ_φ
        _ = AlgebraicFamily.inclusion G j ≫
            transition (ε + ε) (AlgebraicFamily.familyModule G) := by
              rw [RealShift.transition_naturality]

/-- A set-level partial matching by `ε`-close supports, with unmatched
`2ε`-thin supports, interleaves the corresponding algebraic direct sums. -/
noncomputable def realInterleaving_of_matchingDatum
    {ι κ : Type} (ε : ℝ≥0) {S : ι → Set ℝ} {T : κ → Set ℝ}
    (hS : ∀ i, (S i).OrdConnected) (hT : ∀ j, (T j).OrdConnected)
    (m : MatchingDatum ε S T) :
    RealInterleaving ε
      (AlgebraicFamily.familyModule
        (fun i => SupportInterval.module (k := k) (S i) (hS i)))
      (AlgebraicFamily.familyModule
        (fun j => SupportInterval.module (k := k) (T j) (hT j))) := by
  let F := fun i => SupportInterval.module (k := k) (S i) (hS i)
  let G := fun j => SupportInterval.module (k := k) (T j) (hT j)
  exact familyInterleavingOfPairs ε F G m.forward m.backward m.matches_iff
    (fun i j hij => matchedSupportInterleaving (hS i) (hT j)
      (m.close_of_forward hij))
    (fun i hi => transition_eq_zero_of_twoThin (hS i)
      (m.thin_of_forward_none i hi))
    (fun j hj => transition_eq_zero_of_twoThin (hT j)
      (m.thin_of_backward_none j hj))

end TDA.Persistence.IntervalMatching
