import TDA.Reeb.FunctionalDistortion
import TDA.Reeb.RGraphCosheafEquivalence

/-!
# Functional distortion distance on finite real graph objects

The functional distortion distance is the ENNReal infimum of the finite radii admitting a
continuous map-pair witness on the carriers and heights of two graph objects. The carrier types
may be empty or disconnected.
-/

open CategoryTheory
open scoped NNReal ENNReal

namespace TDA.Reeb

namespace RGraph

/-- The infimum of finite functional-distortion witness radii for two graph objects. -/
noncomputable def dFD (A B : RGraphCat) : ℝ≥0∞ :=
  ⨅ r : ℝ≥0,
    ⨅ (_ : Nonempty (FunctionalDistortionWitness (overBaseMap A.obj)
      (overBaseMap B.obj) r)), (r : ℝ≥0∞)

/-- A functional-distortion witness bounds `dFD` by its radius. -/
theorem dFD_le_of_witness {A B : RGraphCat} {r : ℝ≥0}
    (w : FunctionalDistortionWitness (overBaseMap A.obj) (overBaseMap B.obj) r) :
    dFD A B ≤ r := by
  rw [dFD]
  exact iInf₂_le r ⟨w⟩

/-- A lower bound for `dFD` is exactly a lower bound for every witness radius. -/
theorem le_dFD_iff (A B : RGraphCat) {r : ℝ≥0∞} :
    r ≤ dFD A B ↔
      ∀ ε : ℝ≥0,
        Nonempty (FunctionalDistortionWitness (overBaseMap A.obj)
          (overBaseMap B.obj) ε) → r ≤ ε :=
  le_iInf₂_iff

/-- Infinite `dFD` means that no finite radius has a functional-distortion witness. -/
theorem dFD_eq_top_iff (A B : RGraphCat) :
    dFD A B = ⊤ ↔
      ∀ ε : ℝ≥0,
        IsEmpty (FunctionalDistortionWitness (overBaseMap A.obj)
          (overBaseMap B.obj) ε) := by
  simp only [dFD, iInf_eq_top, ENNReal.coe_ne_top, imp_false, not_nonempty_iff]

/-- The identity correspondence gives zero functional-distortion distance. -/
theorem dFD_self (A : RGraphCat) : dFD A A = 0 := by
  apply nonpos_iff_eq_zero.1
  exact dFD_le_of_witness
    (FunctionalDistortionWitness.ofHeightPreservingHomeomorph
      (Homeomorph.refl A.obj.left) (fun _ => rfl))

/-- A height-preserving isomorphism of graph objects gives zero functional-distortion distance. -/
theorem dFD_eq_zero_of_iso {A B : RGraphCat} (i : A ≅ B) : dFD A B = 0 := by
  let e : A.obj.left ≃ₜ B.obj.left := {
    toFun := i.hom.hom.left.hom
    invFun := i.inv.hom.left.hom
    left_inv := fun x => congrArg (fun φ : A ⟶ A => φ.hom.left.hom x) i.hom_inv_id
    right_inv := fun y => congrArg (fun φ : B ⟶ B => φ.hom.left.hom y) i.inv_hom_id
    continuous_toFun := i.hom.hom.left.hom.continuous
    continuous_invFun := i.inv.hom.left.hom.continuous
  }
  have he : ∀ x, overBaseMap B.obj (e x) = overBaseMap A.obj x := by
    intro x
    exact overBaseMap_comm i.hom.hom x
  apply nonpos_iff_eq_zero.1
  exact dFD_le_of_witness
    (FunctionalDistortionWitness.ofHeightPreservingHomeomorph e he)

/-- Two graph objects with empty carriers have functional-distortion distance zero. -/
theorem dFD_eq_zero_of_isEmpty {A B : RGraphCat}
    (hA : IsEmpty A.obj.left) (hB : IsEmpty B.obj.left) : dFD A B = 0 :=
  dFD_eq_zero_of_iso <| ObjectProperty.isoMk _ <|
    Over.isoMk (TopCat.isoOfHomeo Homeomorph.empty) (by ext x; exact hA.elim x)

/-- An empty graph object and a nonempty one have no map-pair witness at any finite radius. -/
theorem dFD_eq_top_of_empty_nonempty {A B : RGraphCat}
    (hA : IsEmpty A.obj.left) (hB : Nonempty B.obj.left) : dFD A B = ⊤ := by
  apply (dFD_eq_top_iff A B).2
  intro r
  refine ⟨fun w => ?_⟩
  obtain ⟨y⟩ := hB
  exact hA.elim (w.ψ y)

/-- A nonempty graph object and an empty one have no map-pair witness at any finite radius. -/
theorem dFD_eq_top_of_nonempty_empty {A B : RGraphCat}
    (hA : Nonempty A.obj.left) (hB : IsEmpty B.obj.left) : dFD A B = ⊤ := by
  apply (dFD_eq_top_iff A B).2
  intro r
  refine ⟨fun w => ?_⟩
  obtain ⟨x⟩ := hA
  exact hB.elim (w.φ x)

end RGraph

end TDA.Reeb
