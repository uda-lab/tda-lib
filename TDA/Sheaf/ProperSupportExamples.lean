import TDA.Sheaf.ProperSupport
import TDA.Sheaf.LocallyClosedConstant
import TDA.Sheaf.RealLine

/-!
# Properly supported sections on the real line

The constant rational section with value one belongs to ordinary global sections.
Its support is the entire real line, so it is excluded from global sections with
proper support.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory Opposite Set TopologicalSpace Topology
open TopCat.Presheaf

namespace TDA.Sheaf.ProperSupportExamples

private abbrev F : TopologicalSheaf (ModuleCat.{0} ℚ) realLine :=
  locallyClosedConstant ℚ Set.univ isClosed_univ.isLocallyClosed

private def oneSection : F.presheaf.obj (op (⊤ : Opens realLine)) :=
  locallyClosedConstantSection ℚ isClosed_univ.isLocallyClosed ⊤ (LocallyConstant.const _ 1)
    (fun _ _ => Set.mem_univ _)

private theorem germ_oneSection_ne_zero (x : realLine) :
    F.presheaf.germ ⊤ x trivial oneSection ≠ 0 := by
  intro h
  obtain ⟨W, hx, i, j, hw⟩ := F.presheaf.germ_eq x (by trivial) (by trivial) oneSection 0
    (h.trans (F.presheaf.germ ⊤ x trivial).hom.map_zero.symm)
  rw [(F.presheaf.map j.op).hom.map_zero] at hw
  let y : locallyClosedConstantDomain (Set.univ : Set realLine) W := ⟨⟨x, trivial⟩, hx⟩
  have e := (locallyClosedConstantToFunction_map_apply ℚ
    isClosed_univ.isLocallyClosed i oneSection y).symm
  rw [hw, (locallyClosedConstantToFunction ℚ isClosed_univ.isLocallyClosed W).map_zero] at e
  exact one_ne_zero e

example : (oneSection : ((TopologicalSheaf.pushforward (ModuleCat.{0} ℚ)
    (toPt realLine)).obj F).presheaf.obj (op (⊤ : Opens pt))) ∉
    properSupportSections ℚ (toPt realLine) F ⊤ := by
  intro h
  have hp := (mem_properSupportSections_iff ℚ (toPt realLine) F ⊤ oneSection).mp h
  let y : (⊤ : Opens pt) := ⟨PUnit.unit, trivial⟩
  have hc := hp.isCompact_preimage (isCompact_singleton (x := y))
  let q : sectionGermSupport ℚ F (Opens.map (toPt realLine) |>.obj ⊤) oneSection → ℝ :=
    fun z => z.val.val
  have hm : Set.range q = Set.univ := Set.range_eq_univ.mpr fun x =>
    ⟨⟨⟨x, trivial⟩, germ_oneSection_ne_zero x⟩, rfl⟩
  have hfibre : (fun z : sectionGermSupport ℚ F
      (Opens.map (toPt realLine) |>.obj ⊤) oneSection => (⟨toPt realLine z.val.val,
        z.val.property⟩ : (⊤ : Opens pt))) ⁻¹' {y} = Set.univ :=
    Set.eq_univ_of_forall (fun _ => Set.mem_singleton_iff.mpr (Subsingleton.elim _ _))
  rw [hfibre] at hc
  have hi := hc.image (show Continuous q from continuous_subtype_val.comp continuous_subtype_val)
  rw [Set.image_univ, hm] at hi
  exact noncompact_univ ℝ hi

end TDA.Sheaf.ProperSupportExamples
