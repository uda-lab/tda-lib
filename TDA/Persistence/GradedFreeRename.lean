import TDA.Persistence.GradedFree

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-!
# Renaming graded generators

Renaming the occurrences of a graded generator family through an equivalence gives an
isomorphic graded free module, with births sent to births.
-/

universe u v w

namespace TDA.Persistence

open CategoryTheory CategoryTheory.Limits

namespace GradedFree

variable {R : Type u} [Ring R] {P : Type v} [Preorder P]

/-- Rename each generator occurrence through an equivalence. -/
def GradedGenerators.rename (W : GradedGenerators.{v,w} P) {β : Type w}
    (e : β ≃ W.Carrier) : GradedGenerators.{v,w} P where
  Carrier := β
  grade := W.grade ∘ e

private def availableEquiv (W : GradedGenerators.{v,w} P) {β : Type w}
    (e : β ≃ W.Carrier) (a : P) :
    {g : β // (W.rename e).grade g ≤ a} ≃ {g : W.Carrier // W.grade g ≤ a} where
  toFun g := ⟨e g.1, by simpa [GradedGenerators.rename] using g.2⟩
  invFun g := ⟨e.symm g.1, by simpa [GradedGenerators.rename] using g.2⟩
  left_inv g := by apply Subtype.ext; simp
  right_inv g := by apply Subtype.ext; simp

private noncomputable def renameFiberEquiv (W : GradedGenerators.{v,w} P) {β : Type w}
    (e : β ≃ W.Carrier) (a : P) :
    fiber (R := R) (W.rename e) a ≃ₗ[R] fiber (R := R) W a :=
  ((fiberEquiv (R := R) (W.rename e) a) ≪≫ₗ
    Finsupp.domLCongr (availableEquiv W e a)) ≪≫ₗ
    (fiberEquiv (R := R) W a).symm

@[simp] private theorem renameFiberEquiv_val (W : GradedGenerators.{v,w} P)
    {β : Type w} (e : β ≃ W.Carrier) (a : P)
    (x : fiber (R := R) (W.rename e) a) (j : W.Carrier) :
    (renameFiberEquiv (R := R) W e a x).val j = x.val (e.symm j) := by
  classical
  let A := {g : W.Carrier // W.grade g ≤ a}
  let B := {g : (W.rename e).Carrier // (W.rename e).grade g ≤ a}
  let E : B ≃ A := availableEquiv W e a
  change ((Finsupp.supportedEquivFinsupp (R := R) {g | W.grade g ≤ a}).symm
      (Finsupp.equivMapDomain E
        (Finsupp.subtypeDomain
          (fun g : (W.rename e).Carrier => (W.rename e).grade g ≤ a) x.val))).val j =
    x.val (e.symm j)
  by_cases hj : W.grade j ≤ a
  · simp [availableEquiv, GradedGenerators.rename, B, E,
      Finsupp.extendDomain, Finsupp.equivMapDomain_apply,
      Finsupp.subtypeDomain_apply, hj]
  · have hnot : ¬ (W.rename e).grade (e.symm j) ≤ a := by
      simpa [GradedGenerators.rename] using hj
    have hx : x.val (e.symm j) = 0 := by
      exact (Finsupp.mem_supported' R x.val).mp x.property (e.symm j) hnot
    simpa [Finsupp.extendDomain, availableEquiv, GradedGenerators.rename,
      Finsupp.equivMapDomain_apply, Finsupp.subtypeDomain_apply, hj] using hx.symm

@[simp] private theorem renameFiberEquiv_symm_val (W : GradedGenerators.{v,w} P)
    {β : Type w} (e : β ≃ W.Carrier) (a : P)
    (x : fiber (R := R) W a) (j : (W.rename e).Carrier) :
    ((renameFiberEquiv (R := R) W e a).symm x).val j = x.val (e j) := by
  have h := renameFiberEquiv_val (R := R) W e a
    ((renameFiberEquiv (R := R) W e a).symm x) (e j)
  simpa using h.symm

/-- The free persistence modules of a family and its renaming are naturally isomorphic. -/
noncomputable def renameModuleIso (W : GradedGenerators.{v,w} P) {β : Type w}
    (e : β ≃ W.Carrier) :
    module (R := R) (W.rename e) ≅ module (R := R) W where
  hom := {
    app a := ModuleCat.ofHom (renameFiberEquiv (R := R) W e a).toLinearMap
    naturality := by
      intro a b f
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      apply Finsupp.ext
      intro j
      change (renameFiberEquiv (R := R) W e b
          (structureMapLinear (module (R := R) (W.rename e)) (leOfHom f) x)).val j =
        (structureMapLinear (module (R := R) W) (leOfHom f)
          ((renameFiberEquiv (R := R) W e a) x)).val j
      simp [renameFiberEquiv_val, structureMapLinear, structureMap, module]
  }
  inv := {
    app a := ModuleCat.ofHom (renameFiberEquiv (R := R) W e a).symm.toLinearMap
    naturality := by
      intro a b f
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      apply Finsupp.ext
      intro j
      change ((renameFiberEquiv (R := R) W e b).symm
          (structureMapLinear (module (R := R) W) (leOfHom f) x)).val j =
        (structureMapLinear (module (R := R) (W.rename e)) (leOfHom f)
          ((renameFiberEquiv (R := R) W e a).symm x)).val j
      simp [renameFiberEquiv_symm_val, structureMapLinear, structureMap, module]
  }
  hom_inv_id := by
    apply NatTrans.ext
    funext a
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (renameFiberEquiv (R := R) W e a).symm_apply_apply x
  inv_hom_id := by
    apply NatTrans.ext
    funext a
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (renameFiberEquiv (R := R) W e a).apply_symm_apply x

/-- The renaming isomorphism reindexes fiber coefficients along the inverse equivalence. -/
@[simp] theorem renameModuleIso_apply_val (W : GradedGenerators.{v,w} P) {β : Type w}
    (e : β ≃ W.Carrier) (a : P)
    (x : fiber (R := R) (W.rename e) a) (j : W.Carrier) :
    ((renameModuleIso (R := R) W e).hom.app a x).val j = x.val (e.symm j) := by
  change (renameFiberEquiv (R := R) W e a x).val j = _
  exact renameFiberEquiv_val (R := R) W e a x j

/-- Renaming sends a birth generator to the same original occurrence. -/
theorem renameModuleIso_birth (W : GradedGenerators.{v,w} P) {β : Type w}
    (e : β ≃ W.Carrier) (g : (W.rename e).Carrier) :
    (renameModuleIso (R := R) W e).hom.app (W.grade (e g))
      (birth (R := R) (W.rename e) g) =
        birth (R := R) W (e g) := by
  classical
  apply Subtype.ext
  apply Finsupp.ext
  intro j
  change (renameFiberEquiv (R := R) W e (W.grade (e g))
      (birth (R := R) (W.rename e) g)).val j =
    (birth (R := R) W (e g)).val j
  rw [renameFiberEquiv_val]
  unfold GradedFree.birth GradedFree.generator
  change (Finsupp.single g (1 : R)) (e.symm j) =
    (Finsupp.single (e g) (1 : R)) j
  rw [Finsupp.single_apply, Finsupp.single_apply]
  have hindices : g = e.symm j ↔ e g = j := by
    constructor
    · intro h
      rw [h, e.apply_symm_apply]
    · intro h
      exact e.injective (by simpa using h)
  rw [hindices]

end GradedFree

end TDA.Persistence
