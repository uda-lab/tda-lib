import TDA.Persistence.InterleavingComplexity.Certificate
import TDA.Persistence.FinitePresentationComparison

/-!
# Fibers of validated presentations as supported columns

At a grade `p`, a vector of the free generator fiber of a validated presentation `X` is a
column `v : G X → F` that vanishes outside the generators born by `p`; `pack` and `packRel`
make this identification for generators and relations. The relation map sends a supported
relation column `w` to the generator column `D X *ᵥ w`, so the class `cls X p v hv` of a
supported column in the presented module vanishes exactly when `v = D X *ᵥ w` for a relation
column `w` supported at `p`.
-/

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity

open GradedFree CategoryTheory
open scoped Matrix

open TDA.Persistence.RationalPresentationInput

/-- The graded-free presentation of a validated presentation. -/
noncomputable abbrev P (X : ValidatedPresentation) :=
  X.toMatrixPresentation.toPresentation

private noncomputable abbrev generatorsFintype {X : ValidatedPresentation} :
    Fintype (P X).generators.Carrier :=
  inferInstanceAs (Fintype (Fin X.raw.generatorCount))

private noncomputable abbrev relationsFintype {X : ValidatedPresentation} :
    Fintype (P X).relations.Carrier :=
  inferInstanceAs (Fintype (Fin X.raw.relationCount))

attribute [local instance] generatorsFintype relationsFintype

/-- A column is live at `p` when each of its nonzero entries is born at or before `p`. -/
def live {α : Type} (b : α → Grade) (p : Grade) (v : α → F) : Prop :=
  ∀ i, v i ≠ 0 → b i ≤ p

/-- A column live at `p` remains live at every `q ≥ p`. -/
theorem live.mono {α : Type} {b : α → Grade} {p q : Grade} {v : α → F}
    (hv : live b p v) (h : p ≤ q) : live b q v :=
  fun i hi => (hv i hi).trans h

/-- The sum of two columns live at the same grade is live there. -/
theorem live.add {α : Type} {b : α → Grade} {p : Grade} {v u : α → F}
    (hv : live b p v) (hu : live b p u) : live b p (v + u) := by
  intro i hi
  by_cases hvi : v i = 0
  · exact hu i (by simpa [hvi] using hi)
  · exact hv i hvi

/-- A supported generator column as a vector of the free generator fiber at `p`. -/
noncomputable def pack (X : ValidatedPresentation) (p : Grade)
    (v : G X → F) (hv : live (gen X) p v) :
    (GradedFree.module (R := F) (P X).generators).obj p :=
  ⟨(Finsupp.equivFunOnFinite.symm v : G X →₀ F), by
    show (Finsupp.equivFunOnFinite.symm v : G X →₀ F) ∈
      Finsupp.supported F F {j : G X | gen X j ≤ p}
    rw [Finsupp.mem_supported']
    intro j hj
    by_contra hne
    exact hj (hv j (by simpa using hne))⟩

/-- A supported relation column as a vector of the free relation fiber at `p`. -/
noncomputable def packRel (X : ValidatedPresentation) (p : Grade)
    (w : R X → F) (hw : live (rel X) p w) :
    (GradedFree.module (R := F) (P X).relations).obj p :=
  ⟨(Finsupp.equivFunOnFinite.symm w : R X →₀ F), by
    show (Finsupp.equivFunOnFinite.symm w : R X →₀ F) ∈
      Finsupp.supported F F {i : R X | rel X i ≤ p}
    rw [Finsupp.mem_supported']
    intro i hi
    by_contra hne
    exact hi (hw i (by simpa using hne))⟩

/-- The class of a supported generator column in the presented module. -/
noncomputable def cls (X : ValidatedPresentation) (p : Grade)
    (v : G X → F) (hv : live (gen X) p v) : X.presentedModule.obj p :=
  ((P X).cover.app p).hom (pack X p v hv)

variable {X : ValidatedPresentation} {p : Grade}

/-- The packed generator column evaluates to the input coordinate. -/
@[simp] theorem pack_apply (v : G X → F) (hv : live (gen X) p v) (j : G X) :
    (pack X p v hv).val j = v j := by
  show (Finsupp.equivFunOnFinite.symm v : G X →₀ F) j = v j
  simp

/-- The packed relation column evaluates to the input coordinate. -/
@[simp] theorem packRel_apply (w : R X → F) (hw : live (rel X) p w) (i : R X) :
    (packRel X p w hw).val i = w i := by
  show (Finsupp.equivFunOnFinite.symm w : R X →₀ F) i = w i
  simp

/-- Equal packed generator columns have equal input columns. -/
theorem pack_injective {v u : G X → F} (hv : live (gen X) p v) (hu : live (gen X) p u)
    (h : pack X p v hv = pack X p u hu) : v = u := by
  funext j
  rw [← pack_apply v hv j, ← pack_apply u hu j, h]

/-- The column of a free generator fiber vector is live. -/
theorem live_val (x : (GradedFree.module (R := F) (P X).generators).obj p) :
    live (gen X) p (fun j : G X => x.val j) := by
  intro j hj
  have hx := (Finsupp.mem_supported' F (x.val : G X →₀ F)).mp x.property
  by_contra hjp
  exact hj (hx j hjp)

/-- The column of a free relation fiber vector is live. -/
theorem live_val_rel (y : (GradedFree.module (R := F) (P X).relations).obj p) :
    live (rel X) p (fun i : R X => y.val i) := by
  intro i hi
  have hy := (Finsupp.mem_supported' F (y.val : R X →₀ F)).mp y.property
  by_contra hip
  exact hi (hy i hip)

/-- Every free generator fiber vector is the pack of its column. -/
theorem eq_pack (x : (GradedFree.module (R := F) (P X).generators).obj p) :
    x = pack X p (fun j : G X => x.val j) (live_val x) := by
  apply Subtype.ext
  ext j
  exact (pack_apply (fun j : G X => x.val j) (live_val x) j).symm

/-- Every free relation fiber vector is the pack of its column. -/
theorem eq_packRel (y : (GradedFree.module (R := F) (P X).relations).obj p) :
    y = packRel X p (fun i : R X => y.val i) (live_val_rel y) := by
  apply Subtype.ext
  ext i
  exact (packRel_apply (fun i : R X => y.val i) (live_val_rel y) i).symm

/-- Inclusion into a higher grade keeps the column of a pack. -/
theorem structureMap_pack {q : Grade} (h : p ≤ q) (v : G X → F)
    (hv : live (gen X) p v) :
    structureMapLinear (GradedFree.module (R := F) (P X).generators) h (pack X p v hv) =
      pack X q v (hv.mono h) := by
  apply Subtype.ext
  rfl

/-- Inclusion into a higher grade keeps the column of a relation pack. -/
theorem structureMap_packRel {q : Grade} (h : p ≤ q) (w : R X → F)
    (hw : live (rel X) p w) :
    structureMapLinear (GradedFree.module (R := F) (P X).relations) h (packRel X p w hw) =
      packRel X q w (hw.mono h) := by
  apply Subtype.ext
  rfl

/-- The matrix image of a live relation column is a live generator column. -/
theorem live_mulVec (w : R X → F) (hw : live (rel X) p w) :
    live (gen X) p (D X *ᵥ w) := by
  intro j hj
  obtain ⟨i, hi⟩ : ∃ i, D X j i * w i ≠ 0 := by
    by_contra hall
    simp only [ne_eq, not_exists, not_not] at hall
    apply hj
    show ∑ i, D X j i * w i = 0
    exact Finset.sum_eq_zero fun i _ => hall i
  have hD : X.raw.coefficients i j ≠ 0 := left_ne_zero_of_mul hi
  have hwi : w i ≠ 0 := right_ne_zero_of_mul hi
  exact (X.toMatrixPresentation.support i j hD).trans (hw i hwi)

/-- A relation generator, at any grade where it is available, maps to its coefficient row. -/
theorem relationMap_generator (i : R X) (h : rel X i ≤ p) :
    (((P X).relationMap.app p).hom
      (GradedFree.generator (R := F) (P X).relations i h)).val =
      (Finsupp.equivFunOnFinite.symm (X.raw.coefficients i) : G X →₀ F) := by
  have hn := congrArg (fun f => f.hom (GradedFree.birth (R := F) (P X).relations i))
    ((P X).relationMap.naturality (homOfLE h))
  change ((P X).relationMap.app p).hom (GradedFree.generator (R := F) (P X).relations i h) =
    ((GradedFree.module (R := F) (P X).generators).map (homOfLE h)).hom
      (((P X).relationMap.app (rel X i)).hom
        (GradedFree.birth (R := F) (P X).relations i)) at hn
  rw [hn]
  ext j
  change (((P X).relationMap.app (X.toMatrixPresentation.relationGrade i)).hom
    (GradedFree.birth (R := F) X.toMatrixPresentation.relations i)).val j = _
  rw [MatrixPresentation.toPresentation_relation_at_birth]
  exact (MatrixPresentation.relationVector_apply _ i j).trans
    (congrFun (Finsupp.coe_equivFunOnFinite_symm (X.raw.coefficients i)) j).symm

/-- The relation map sends a supported relation column `w` to the column `D X *ᵥ w`. -/
theorem relationMap_packRel (w : R X → F) (hw : live (rel X) p w) :
    ((P X).relationMap.app p).hom (packRel X p w hw) =
      pack X p (D X *ᵥ w) (live_mulVec w hw) := by
  classical
  have hw0 : ∀ i, ¬ rel X i ≤ p → w i = 0 := fun i h => by
    by_contra hne
    exact h (hw i hne)
  have hsum : packRel X p w hw = ∑ i : R X,
      (if h : rel X i ≤ p then w i • GradedFree.generator (R := F) (P X).relations i h
        else 0) := by
    apply Subtype.ext
    ext i'
    erw [packRel_apply, Submodule.coe_sum, Finsupp.finsetSum_apply,
      Finset.sum_eq_single (i' : R X)]
    · by_cases h : rel X i' ≤ p
      · simp only [h, dite_true]
        show w i' = (w i' • Finsupp.single (i' : R X) (1 : F)) i'
        rw [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
      · simp only [h, dite_false]
        exact hw0 i' h
    · intro i _ hi
      by_cases h : rel X i ≤ p
      · simp only [h, dite_true]
        show (w i • Finsupp.single (i : R X) (1 : F)) i' = 0
        rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne' hi, smul_zero]
      · simp only [h, dite_false]
        rfl
    · intro hi
      exact absurd (Finset.mem_univ _) hi
  apply Subtype.ext
  ext j
  rw [hsum]
  erw [map_sum, Submodule.coe_sum, Finsupp.finsetSum_apply, pack_apply]
  change _ = ∑ i, X.raw.coefficients i j * w i
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : rel X i ≤ p
  · simp only [h, dite_true]
    erw [map_smul, Submodule.coe_smul, Finsupp.smul_apply, relationMap_generator i h]
    rw [smul_eq_mul, mul_comm]
    exact congrArg (· * w i) (congrFun (Finsupp.coe_equivFunOnFinite_symm _) j)
  · simp only [h, dite_false, hw0 i h, mul_zero]
    erw [map_zero]
    rfl

/-- A supported column has zero class exactly when it is the image of a supported relation
column. -/
theorem cls_zero_iff (v : G X → F) (hv : live (gen X) p v) :
    cls X p v hv = 0 ↔ ∃ w : R X → F, live (rel X) p w ∧ D X *ᵥ w = v := by
  refine (Presentation.cover_eq_zero_iff_mem_relation_range (P X) p (pack X p v hv)).trans ?_
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨fun i : R X => y.val i, live_val_rel y, ?_⟩
    have h := (congrArg (fun z => ((P X).relationMap.app p).hom z) (eq_packRel y)).symm.trans hy
    rw [relationMap_packRel] at h
    exact pack_injective _ _ h
  · rintro ⟨w, hw, rfl⟩
    exact ⟨packRel X p w hw, relationMap_packRel w hw⟩

/-- Two supported columns have equal classes exactly when their sum is the image of a
supported relation column. -/
theorem cls_eq_iff (v u : G X → F) (hv : live (gen X) p v) (hu : live (gen X) p u) :
    cls X p v hv = cls X p u hu ↔
      ∃ w : R X → F, live (rel X) p w ∧ D X *ᵥ w = v + u := by
  have hsub : cls X p v hv - cls X p u hu = cls X p (v + u) (hv.add hu) := by
    unfold cls
    erw [← map_sub]
    congr 1
    apply Subtype.ext
    ext j
    erw [Submodule.coe_sub, Finsupp.sub_apply, pack_apply, pack_apply, pack_apply]
    exact CharTwo.sub_eq_add (v j) (u j)
  rw [← sub_eq_zero, hsub, cls_zero_iff]

/-- Every element of the presented module at `p` is the class of a supported column. -/
theorem cls_surjective (y : X.presentedModule.obj p) :
    ∃ (v : G X → F) (hv : live (gen X) p v), cls X p v hv = y := by
  obtain ⟨x, hx⟩ := (P X).cover_surjective p y
  exact ⟨fun j : G X => x.val j, live_val x,
    (congrArg (fun z => ((P X).cover.app p).hom z) (eq_pack x)).symm.trans hx⟩

end TDA.Persistence.InterleavingComplexity
