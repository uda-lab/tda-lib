import TDA.Topology.DualCochains

/-!
# Dual cochain fixtures

Over `ℚ`, include the degree-zero copy of `ℚ` in the two-term complex
`ℚ ⟶ ℚ` with identity differential. The quotient is the degree-one copy of `ℚ`.
Pairing the cochain connecting image of the identity functional with the class of
`1` in the quotient gives `1`.
-/

namespace TDA.Topology.DualCochainsExamples

open CategoryTheory Limits HomologicalComplex DualCochains

noncomputable section

set_option quotPrecheck false in
local notation "V" => ModuleCat.{0} ℚ

private abbrev Q : V := ModuleCat.of ℚ ℚ
private abbrev Z : V := ModuleCat.of ℚ PUnit

private abbrev terms (X₀ X₁ : V) : ℕ → V
  | 0 => X₀
  | 1 => X₁
  | _ + 2 => Z

private abbrev differential {X₀ X₁ : V} (d : X₁ ⟶ X₀) :
    ∀ i : ℕ, terms X₀ X₁ (i + 1) ⟶ terms X₀ X₁ i
  | 0 => d
  | _ + 1 => 0

private abbrev twoTerm {X₀ X₁ : V} (d : X₁ ⟶ X₀) : ChainComplex V ℕ :=
  ChainComplex.of (terms X₀ X₁) (differential d) (by intro i; simp [differential])

private abbrev A : ChainComplex V ℕ := twoTerm (0 : Z ⟶ Q)
private abbrev B : ChainComplex V ℕ := twoTerm (𝟙 Q)
private abbrev C : ChainComplex V ℕ := twoTerm (0 : Q ⟶ Z)

private abbrev inclusion : A ⟶ B := ChainComplex.ofHom
  (fun | 0 => 𝟙 Q | _ + 1 => 0)
  (by
    intro i
    cases i with
    | zero => rfl
    | succ i =>
      have hA : A.d (i + 1 + 1) (i + 1) = 0 := ChainComplex.of_d _ _ _
      have hB : B.d (i + 1 + 1) (i + 1) = 0 := ChainComplex.of_d _ _ _
      rw [hA, hB, comp_zero, zero_comp])

private abbrev projection : B ⟶ C := ChainComplex.ofHom
  (fun | 0 => 0 | 1 => 𝟙 Q | _ + 2 => 0)
  (by
    intro i
    cases i with
    | zero => rfl
    | succ i =>
      have hB : B.d (i + 1 + 1) (i + 1) = 0 := ChainComplex.of_d _ _ _
      have hC : C.d (i + 1 + 1) (i + 1) = 0 := ChainComplex.of_d _ _ _
      rw [hB, hC, comp_zero, zero_comp])

private abbrev diskSequence : ShortComplex (ChainComplex V ℕ) :=
  ShortComplex.mk inclusion projection (by
    apply HomologicalComplex.Hom.ext
    funext i
    rcases i with _ | _ | i <;> rfl)

private theorem diskSequence_shortExact : diskSequence.ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro i
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · apply (ShortComplex.moduleCat_exact_iff _).2
    rcases i with _ | _ | i
    · intro x _
      exact ⟨x, rfl⟩
    · intro x hx
      exact ⟨0, hx.symm⟩
    · intro x _
      exact ⟨0, (Subsingleton.elim (α := PUnit) _ _)⟩
  · apply (ModuleCat.mono_iff_injective _).2
    rcases i with _ | _ | i
    · exact Function.injective_id
    · intro x y _
      exact Subsingleton.elim (α := PUnit) x y
    · intro x y _
      exact Subsingleton.elim (α := PUnit) x y
  · apply (ModuleCat.epi_iff_surjective _).2
    rcases i with _ | _ | i
    · intro x
      exact ⟨0, Subsingleton.elim (α := PUnit) _ x⟩
    · exact Function.surjective_id
    · intro x
      exact ⟨0, Subsingleton.elim (α := PUnit) _ x⟩

private def a : A.cycles 0 :=
  A.cyclesMk (1 : ℚ) 0 (by simp) (by rfl)

private def z : C.cycles 1 :=
  C.cyclesMk (1 : ℚ) 0 (by simp) (by rfl)

private def functional : (dualCochain A).cycles 0 :=
  (dualCochain A).cyclesMk (LinearMap.id : Module.Dual ℚ ℚ) 1 (by simp) (by rfl)

private theorem evaluation_one :
    (evaluationIso A 0).hom ((dualCochain A).homologyπ 0 functional) (A.homologyπ 0 a) = 1 := by
  rw [evaluationIso_hom, evaluation_apply]
  have hfunctional : (dualCochain A).iCycles 0 functional = (LinearMap.id : Module.Dual ℚ ℚ) :=
    (dualCochain A).i_cyclesMk _ _ _ _
  have ha : A.iCycles 0 a = (1 : ℚ) := A.i_cyclesMk _ _ _ _
  rw [hfunctional, ha]
  rfl

private theorem connecting_one :
    diskSequence_shortExact.δ 1 0 (ComplexShape.down_mk 1 0 rfl) (C.homologyπ 1 z) =
      A.homologyπ 0 a :=
  diskSequence_shortExact.δ_apply 1 0 (ComplexShape.down_mk 1 0 rfl)
    (1 : ℚ) (by rfl) (1 : ℚ) rfl
    (1 : ℚ) rfl 0 (by simp)

example :
    evaluation C 1 ((dualSequence_shortExact diskSequence_shortExact).δ
      0 1 (ComplexShape.up_mk 0 1 rfl) ((dualCochain A).homologyπ 0 functional))
      (C.homologyπ 1 z) = 1 := by
  refine (evaluation_connecting_apply diskSequence_shortExact 0
    ((dualCochain A).homologyπ 0 functional) (C.homologyπ 1 z)).trans ?_
  exact (congrArg (fun x => evaluation A 0 ((dualCochain A).homologyπ 0 functional) x)
    connecting_one).trans evaluation_one

end

end TDA.Topology.DualCochainsExamples
