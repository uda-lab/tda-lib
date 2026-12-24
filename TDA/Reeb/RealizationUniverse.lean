import TDA.Reeb.ConstructibleHom
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Realizations of presentations in different universes

The universal property `CylinderPresentation.lift` of a realization has its target in any
universe, so the realizations of presentations `P : CylinderPresentation.{u} n` and
`P' : CylinderPresentation.{v} n` over the same critical values `S` can be compared directly.

* `CylinderPresentation.realizationHomeomorph`: homeomorphisms of the pieces commuting with both
  endpoint maps induce a height-preserving homeomorphism of the realizations; both directions are
  realizations `CylinderPresentation.Hom.realize` of presentation morphisms.
* `CylinderPresentation.ulift`: every piece lifted by `ULift`; `uliftHomeomorph` is the
  height-preserving homeomorphism between the realizations of `P` and `P.ulift`.
* `FiniteReebData.shrink`: finite data in any universe with every vertex and edge type replaced
  by `Fin` of its cardinality and the endpoint functions transported along `Finite.equivFin`; the
  result is finite data in universe `0`. `FiniteReebData.shrinkHomeomorph` is a height-preserving
  homeomorphism between the realizations of `D` and `D.shrink` over the same `S`.
-/

open Set Topology

universe u v

namespace TDA.Reeb

noncomputable section

namespace CylinderPresentation

section realizationHomeomorph

variable {n : ℕ} (S : CriticalValues n) {P : CylinderPresentation.{u} n}
  {P' : CylinderPresentation.{v} n}

/-- Homeomorphisms of the pieces commuting with both endpoint maps induce a homeomorphism of the
realizations over the same `S`; the inverse is induced by the inverse homeomorphisms. -/
def realizationHomeomorph (fv : ∀ i, P.V i ≃ₜ P'.V i) (fe : ∀ e, P.E e ≃ₜ P'.E e)
    (hl : ∀ e y, P'.left e (fe e y) = fv e.castSucc (P.left e y))
    (hr : ∀ e y, P'.right e (fe e y) = fv e.succ (P.right e y)) :
    P.Realization S ≃ₜ P'.Realization S where
  toFun := (⟨fun i => ⟨fv i, (fv i).continuous⟩, fun e => ⟨fe e, (fe e).continuous⟩, hl, hr⟩ :
    P.Hom P').realize S
  invFun := (⟨fun i => ⟨(fv i).symm, (fv i).symm.continuous⟩,
    fun e => ⟨(fe e).symm, (fe e).symm.continuous⟩,
    fun e y => (fv e.castSucc).injective (by
      have h := hl e ((fe e).symm y)
      rw [Homeomorph.apply_symm_apply] at h
      exact h.symm.trans ((fv e.castSucc).apply_symm_apply _).symm),
    fun e y => (fv e.succ).injective (by
      have h := hr e ((fe e).symm y)
      rw [Homeomorph.apply_symm_apply] at h
      exact h.symm.trans ((fv e.succ).apply_symm_apply _).symm)⟩ : P'.Hom P).realize S
  left_inv q := by
    obtain ⟨x, rfl⟩ := P.quotMk_surjective S q
    rcases x with ⟨i, v⟩ | ⟨e, y, t⟩
    · exact congrArg (P.ofVertex S i) ((fv i).symm_apply_apply v)
    · exact congrArg (fun y => P.ofCylinder S e (y, t)) ((fe e).symm_apply_apply y)
  right_inv q := by
    obtain ⟨x, rfl⟩ := P'.quotMk_surjective S q
    rcases x with ⟨i, v⟩ | ⟨e, y, t⟩
    · exact congrArg (P'.ofVertex S i) ((fv i).apply_symm_apply v)
    · exact congrArg (fun y => P'.ofCylinder S e (y, t)) ((fe e).apply_symm_apply y)
  continuous_toFun := (Hom.realize _ _).continuous
  continuous_invFun := (Hom.realize _ _).continuous

/-- The induced homeomorphism preserves height. -/
theorem height_realizationHomeomorph (fv : ∀ i, P.V i ≃ₜ P'.V i) (fe : ∀ e, P.E e ≃ₜ P'.E e)
    (hl : ∀ e y, P'.left e (fe e y) = fv e.castSucc (P.left e y))
    (hr : ∀ e y, P'.right e (fe e y) = fv e.succ (P.right e y)) (q : P.Realization S) :
    P'.height S (realizationHomeomorph S fv fe hl hr q) = P.height S q :=
  Hom.height_realize (Q := P') S
    ⟨fun i => ⟨fv i, (fv i).continuous⟩, fun e => ⟨fe e, (fe e).continuous⟩, hl, hr⟩ q

end realizationHomeomorph

section ulift

variable {n : ℕ}

/-- The presentation with every vertex and edge piece lifted by `ULift.{v}`. -/
def ulift (P : CylinderPresentation.{u} n) : CylinderPresentation.{max u v} n where
  V i := ULift.{v} (P.V i)
  E e := ULift.{v} (P.E e)
  topV _ := inferInstance
  topE _ := inferInstance
  left e := ⟨fun y => ULift.up (P.left e y.down),
    continuous_uliftUp.comp ((P.left e).continuous.comp continuous_uliftDown)⟩
  right e := ⟨fun y => ULift.up (P.right e y.down),
    continuous_uliftUp.comp ((P.right e).continuous.comp continuous_uliftDown)⟩

variable (S : CriticalValues n) (P : CylinderPresentation.{u} n)

/-- The realizations of `P` and `P.ulift` are homeomorphic over the same `S`. -/
def uliftHomeomorph : P.Realization S ≃ₜ (P.ulift.{u, v}).Realization S :=
  realizationHomeomorph S (fun _ => Homeomorph.ulift.symm) (fun _ => Homeomorph.ulift.symm)
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- The homeomorphism preserves height. -/
theorem height_uliftHomeomorph (q : P.Realization S) :
    (P.ulift.{u, v}).height S (P.uliftHomeomorph S q) = P.height S q :=
  height_realizationHomeomorph S _ _ _ _ q

end ulift

end CylinderPresentation

namespace FiniteReebData

open CylinderPresentation

variable {n : ℕ}

/-- Finite data `D` in any universe, moved to universe `0`: the vertex type `V i` becomes
`Fin (Nat.card (D.V i))`, the edge type `E e` becomes `Fin (Nat.card (D.E e))`, and the endpoint
functions are transported along `Finite.equivFin`. -/
def shrink (D : FiniteReebData.{u} n) : FiniteReebData.{0} n where
  V i := Fin (Nat.card (D.V i))
  E e := Fin (Nat.card (D.E e))
  finiteV _ := inferInstance
  finiteE _ := inferInstance
  left e y := Finite.equivFin (D.V e.castSucc) (D.left e ((Finite.equivFin (D.E e)).symm y))
  right e y := Finite.equivFin (D.V e.succ) (D.right e ((Finite.equivFin (D.E e)).symm y))

/-- The realizations of `D` and `D.shrink` over the same `S` are homeomorphic, by the
equivalences `Finite.equivFin` on the vertex and edge sets. -/
def shrinkHomeomorph (S : CriticalValues n) (D : FiniteReebData.{u} n) :
    (ofFiniteData D).Realization S ≃ₜ (ofFiniteData D.shrink).Realization S :=
  realizationHomeomorph (P := ofFiniteData D) (P' := ofFiniteData D.shrink) S
    (fun i => Equiv.toHomeomorphOfDiscrete (X := (ofFiniteData D).V i)
      (Y := (ofFiniteData D.shrink).V i) (Finite.equivFin (D.V i)))
    (fun e => Equiv.toHomeomorphOfDiscrete (X := (ofFiniteData D).E e)
      (Y := (ofFiniteData D.shrink).E e) (Finite.equivFin (D.E e)))
    (fun e y => congrArg (Finite.equivFin (D.V e.castSucc))
      (congrArg (D.left e) ((Finite.equivFin (D.E e)).symm_apply_apply y)))
    (fun e y => congrArg (Finite.equivFin (D.V e.succ))
      (congrArg (D.right e) ((Finite.equivFin (D.E e)).symm_apply_apply y)))

/-- The homeomorphism preserves height. -/
theorem height_shrinkHomeomorph (S : CriticalValues n) (D : FiniteReebData.{u} n)
    (q : (ofFiniteData D).Realization S) :
    (ofFiniteData D.shrink).height S (shrinkHomeomorph S D q) = (ofFiniteData D).height S q :=
  height_realizationHomeomorph S _ _ _ _ q

end FiniteReebData

end

end TDA.Reeb
