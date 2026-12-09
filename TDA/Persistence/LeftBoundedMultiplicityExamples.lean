import TDA.Persistence.LeftBoundedMultiplicity
import TDA.Persistence.WholeLineObstructionExamples
import TDA.Persistence.ConstructibleQTameCompatibility

/-!
# Left-bounded multiplicity examples

For a left-bounded pointwise finite-dimensional real persistence module, the canonical
finite-birth multiplicity at an exact decorated cut pair is the number of positive-width
occurrences of the selected scalar decomposition at that pair. The examples check the
boundary strata of cut pairs, the zero module, the constant module on the whole line, for
which the identification fails, and the finitely constructible modules.
-/

set_option autoImplicit false

universe u

namespace TDA.Persistence.LeftBoundedMultiplicityExamples

open CategoryTheory CategoryTheory.Limits
open RealIntervalDecomposition RectangleMeasure
open scoped ZeroObject

section Boundary

variable {k : Type u} [Field k] (M : PModule.{u,0,u} k ℝ) [∀ t, FiniteDimensional k (M.obj t)]

set_option linter.unusedVariables false in
example (hL : M.IsLeftBounded) (p : Cut ℝ × Cut ℝ) :
    moduleExtendedDiagramMultiplicity M
      (PModule.qTame_of_finiteDimensional M (fun t => inferInstance)) p =
      Nat.card (PositiveScalarOccurrence M p) :=
  leftBounded_pfd_multiplicity_eq_card M hL p

/-- The canonical finite-birth multiplicity of a pointwise finite-dimensional real module,
with the q-tameness witness obtained from the finite dimension of its fibres. -/
private noncomputable abbrev mult (p : Cut ℝ × Cut ℝ) : ℕ :=
  moduleExtendedDiagramMultiplicity M
    (PModule.qTame_of_finiteDimensional M (fun _ => inferInstance)) p

/-- A decorated cut pair whose support has at most one point has multiplicity zero, because
no occurrence of the selected scalar decomposition at that pair has positive width. -/
private theorem mult_eq_zero_of_subsingleton_support (hL : M.IsLeftBounded)
    {p : Cut ℝ × Cut ℝ} (h : (Cut.support p.1 p.2).Subsingleton) : mult M p = 0 := by
  rw [mult, leftBounded_pfd_multiplicity_eq_card M hL p]
  have hempty : IsEmpty (PositiveScalarOccurrence M p) := ⟨fun o => by
    refine not_positiveScalarWidth_of_subsingleton_support M o.val ?_ o.property.2
    have hs : scalarSupport M o.val = Cut.support p.1 p.2 := by
      rw [scalarSupport, o.property.1]
    rwa [hs]⟩
  exact Nat.card_of_isEmpty

example (hL : M.IsLeftBounded) (c : Cut ℝ) : mult M (c, c) = 0 :=
  mult_eq_zero_of_subsingleton_support M hL fun _ ha _ _ =>
    (Cut.not_mem_upper ha.2 ha.1).elim

example (hL : M.IsLeftBounded) {a b : ℝ} (hab : a < b) (l r : Cut ℝ)
    (hl : l = minusCut b ∨ l = plusCut b) (hr : r = minusCut a ∨ r = plusCut a) :
    mult M (l, r) = 0 := by
  refine mult_eq_zero_of_subsingleton_support M hL fun x hx => ?_
  exfalso
  have hb : b ≤ x := by
    rcases hl with rfl | rfl
    · exact hx.1
    · exact le_of_lt hx.1
  have ha : x ≤ a := by
    rcases hr with rfl | rfl
    · exact le_of_lt hx.2
    · exact hx.2
  exact lt_irrefl a (hab.trans_le (hb.trans ha))

example (hL : M.IsLeftBounded) (x : ℝ) : mult M (minusCut x, plusCut x) = 0 := by
  refine mult_eq_zero_of_subsingleton_support M hL fun a ha b hb => ?_
  have ha₁ : x ≤ a := ha.1
  have ha₂ : a ≤ x := ha.2
  have hb₁ : x ≤ b := hb.1
  have hb₂ : b ≤ x := hb.2
  exact (le_antisymm ha₂ ha₁).trans (le_antisymm hb₂ hb₁).symm

example (hL : M.IsLeftBounded) (x : ℝ) : mult M (plusCut x, minusCut x) = 0 := by
  refine mult_eq_zero_of_subsingleton_support M hL fun a ha _ _ => ?_
  have ha₁ : x < a := ha.1
  have ha₂ : a < x := ha.2
  exact (lt_irrefl x (ha₁.trans ha₂)).elim

example (hL : M.IsLeftBounded) (r : Cut ℝ) : mult M (infinityCut, r) = 0 :=
  mult_eq_zero_of_subsingleton_support M hL fun a ha _ _ =>
    (not_mem_upper_infinityCut a ha.1).elim

example (hL : M.IsLeftBounded) (l : Cut ℝ) : mult M (l, cutOfLowerSet ⊥) = 0 :=
  mult_eq_zero_of_subsingleton_support M hL fun a ha _ _ =>
    (show False by simpa [cutOfLowerSet] using ha.2).elim

example (hL : M.IsLeftBounded) (r : Cut ℝ) : mult M (cutOfLowerSet ⊥, r) = 0 := by
  rw [mult, leftBounded_pfd_multiplicity_eq_card M hL (cutOfLowerSet ⊥, r)]
  have hempty : IsEmpty (PositiveScalarOccurrence M (cutOfLowerSet ⊥, r)) := ⟨fun o => by
    obtain ⟨a, b, _, hb⟩ := exists_cutCell_birth_of_isLeftBounded M hL o.val
    rw [o.property.1] at hb
    simpa [cutOfLowerSet] using hb.1⟩
  exact Nat.card_of_isEmpty

end Boundary

section Zero

variable {k : Type u} [Field k]

private instance zero_fibre_finiteDimensional (t : ℝ) :
    FiniteDimensional k ((0 : PModule.{u,0,u} k ℝ).obj t) := by
  have : Subsingleton ((0 : PModule.{u,0,u} k ℝ).obj t) :=
    ModuleCat.subsingleton_of_isZero (Functor.zero_obj t)
  exact FiniteDimensional.of_injective
    (0 : ((0 : PModule.{u,0,u} k ℝ).obj t) →ₗ[k] k) (by intro x y _; subsingleton)

example : (0 : PModule.{u,0,u} k ℝ).IsLeftBounded :=
  PModule.isLeftBounded_of_forall_isZero fun t => Functor.zero_obj t

/-- The selected scalar decomposition of the zero module has no occurrence at any exact
decorated cut pair, of positive width or not: every fibre is zero. -/
private theorem zero_positiveScalarOccurrence_isEmpty (p : Cut ℝ × Cut ℝ) :
    IsEmpty (PositiveScalarOccurrence (0 : PModule.{u,0,u} k ℝ) p) :=
  ⟨fun o => by
    obtain ⟨s, hs⟩ := scalarSupport_nonempty (0 : PModule.{u,0,u} k ℝ) o.val
    exact not_mem_scalarSupport_of_isZero _ (Functor.zero_obj s) o.val hs⟩

example (p : Cut ℝ × Cut ℝ) : mult (0 : PModule.{u,0,u} k ℝ) p = 0 := by
  rw [mult, leftBounded_pfd_multiplicity_eq_card (0 : PModule.{u,0,u} k ℝ)
    (PModule.isLeftBounded_of_forall_isZero fun t => Functor.zero_obj t) p]
  have := zero_positiveScalarOccurrence_isEmpty (k := k) p
  exact Nat.card_of_isEmpty

end Zero

section Constant

private instance constant_fibre_finiteDimensional {k : Type u} [Field k] (t : ℝ) :
    FiniteDimensional k ((WholeLineObstructionExamples.constant k).obj t) := by
  change FiniteDimensional k k
  infer_instance

/-- The constant scalar module on the whole real line is not left bounded. -/
theorem constant_not_isLeftBounded (k : Type u) [Field k] :
    ¬ (WholeLineObstructionExamples.constant k).IsLeftBounded := by
  rintro ⟨a, ha⟩
  obtain ⟨t, hta, ht⟩ := WholeLineObstructionExamples.constant_no_zero_left_bound k a
  exact ht (ha t hta)

/-- Left boundedness cannot be dropped from the identification of the canonical multiplicity
with the number of positive-width occurrences of the selected scalar decomposition: the
canonical multiplicity of the constant module is zero at every decorated cut pair, but some
exact cut pair carries a positive-width occurrence of its selected scalar decomposition. -/
theorem constant_multiplicity_ne_card (k : Type u) [Field k] :
    ∃ p : Cut ℝ × Cut ℝ,
      moduleExtendedDiagramMultiplicity (WholeLineObstructionExamples.constant k)
        (WholeLineObstructionExamples.constant_qTame k) p ≠
        Nat.card (PositiveScalarOccurrence (WholeLineObstructionExamples.constant k) p) := by
  have himage : persistenceImage (WholeLineObstructionExamples.constant k)
      (show (0 : ℝ) ≤ 1 by norm_num) = ⊤ := by
    rw [persistenceImage, WholeLineObstructionExamples.constant_structureMapLinear k]
    exact LinearMap.range_id
  have hcross := persistenceImage_finrank_eq_scalar_crossing
    (WholeLineObstructionExamples.constant k) 0 1 zero_lt_one
  rw [himage, finrank_top] at hcross
  have hpos : 0 < Nat.card {j : ScalarIndex (WholeLineObstructionExamples.constant k) //
      (0 : ℝ) ∈ scalarSupport (WholeLineObstructionExamples.constant k) j ∧
        (1 : ℝ) ∈ scalarSupport (WholeLineObstructionExamples.constant k) j} := by
    rw [← hcross]
    change 0 < Module.finrank k k
    rw [Module.finrank_self]
    exact one_pos
  obtain ⟨⟨⟨j, hj0, hj1⟩⟩, _⟩ := Nat.card_pos_iff.mp hpos
  have : Nonempty (PositiveScalarOccurrence (WholeLineObstructionExamples.constant k)
      j.1.val) := ⟨⟨j, rfl, 0, 1, zero_lt_one, hj0, hj1⟩⟩
  have hocc : 0 < Nat.card (PositiveScalarOccurrence
      (WholeLineObstructionExamples.constant k) j.1.val) := Nat.card_pos
  exact ⟨j.1.val, fun h =>
    hocc.ne ((WholeLineObstructionExamples.constant_multiplicity_zero k j.1.val).symm.trans h)⟩

end Constant

section Constructible

open FiniteConstructible
open scoped Classical

variable {k : Type u} [Field k]

example {n : ℕ} (c : Fin n ↪o ℝ) (M : PModule.{u,0,u} k ℝ) (hM : IsConstructible c M)
    (hfd : ∀ i, FiniteDimensional k (M.obj (c i))) (p : Cut ℝ × Cut ℝ) :
    haveI : ∀ t, FiniteDimensional k (M.obj t) := finiteDimensional_of_isConstructible M hM hfd
    Nat.card (PositiveScalarOccurrence M p) =
      ((moduleDiagram c M hfd).points.map diagramDecoratedPoint).count p := by
  have : ∀ t, FiniteDimensional k (M.obj t) := finiteDimensional_of_isConstructible M hM hfd
  exact (leftBounded_pfd_multiplicity_eq_card M hM.isLeftBounded p).symm.trans
    (moduleExtendedDiagramMultiplicity_eq_count c M hM hfd p)

example {n : ℕ} (c : Fin (n + 1) ↪o ℝ) (M : PModule.{u,0,u} k ℝ) (hM : IsConstructible c M)
    (hfd : ∀ i, FiniteDimensional k (M.obj (c i))) {p : Cut ℝ × Cut ℝ}
    (o : PositiveScalarOccurrence M p) : c 0 ≤ RectangleMeasure.cutEndpoint p.1 := by
  have : ∀ t, FiniteDimensional k (M.obj t) := finiteDimensional_of_isConstructible M hM hfd
  exact le_cutEndpoint_birth_of_positiveScalarOccurrence M (T := c 0)
    (fun t ht => hM.zero_left t fun i => ht.trans_le (c.monotone (Fin.zero_le i))) o

end Constructible

end TDA.Persistence.LeftBoundedMultiplicityExamples
