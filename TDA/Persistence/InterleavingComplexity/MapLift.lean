import TDA.Persistence.InterleavingComplexity.Fiber
import TDA.Persistence.FinitePresentationLifting

/-!
# Shifted morphisms of validated presentations as supported lifts

A morphism `f : X.presentedModule ⟶ (shift ε).obj Y.presentedModule` is represented by a
matrix `A : Matrix (G Y) (G X) F` when `f` sends the class of every live column `v` to the class
of `A *ᵥ v`. `lift_map` produces, for every such `f`, a representing matrix that respects the
shift: its support fits `ε` on generators, and `A * D X = D Y * U` for a relation matrix `U`
whose support fits `ε` on relations. Conversely `descend_map` builds a morphism represented by
every respecting matrix. The matrix is not unique: lifts differing by live relations represent
the same morphism.
-/

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity

open CategoryTheory CoordinateShift RationalPresentationInput
open scoped NNReal Matrix

/-- Morphisms from the presented module of `X` to the `ε`-shift of the presented module of
`Y`. -/
abbrev MapAt (ε : ℝ≥0) (X Y : ValidatedPresentation) :=
  X.presentedModule ⟶ (shift ε).obj Y.presentedModule

/-- `A` lifts generators across the shift by `ε` and some relation matrix `U`, which lifts
relations across the same shift, satisfies `A * D X = D Y * U`. -/
def Respects (ε : ℝ≥0) (X Y : ValidatedPresentation)
    (A : Matrix (G Y) (G X) F) : Prop :=
  fits ε (gen X) (gen Y) A ∧
  ∃ U : Matrix (R Y) (R X) F, fits ε (rel X) (rel Y) U ∧
    A * D X = D Y * U

/-- `f` sends the class of every live column `v` at `p` to the class of `A *ᵥ v` at the
translated grade; the column `A *ᵥ v` is live there. -/
def Represents (ε : ℝ≥0) (X Y : ValidatedPresentation) (A : Matrix (G Y) (G X) F)
    (f : MapAt ε X Y) : Prop :=
  ∀ (p : Grade) (v : G X → F) (hv : live (gen X) p v),
    ∃ hw : live (gen Y) (translation ε p) (A *ᵥ v),
      (f.app p).hom (cls X p v hv) = cls Y (translation ε p) (A *ᵥ v) hw

/-- A matrix whose support fits `ε` sends live columns at `p` to live columns at the
translated grade. -/
theorem live_mulVec_of_fits {α β : Type} [Fintype α] {ε : ℝ≥0} {s : α → Grade}
    {t : β → Grade} {A : Matrix β α F} {p : Grade} {v : α → F}
    (hA : fits ε s t A) (hv : live s p v) : live t (translation ε p) (A *ᵥ v) := by
  intro i hi
  obtain ⟨j, hj⟩ : ∃ j, A i j * v j ≠ 0 := by
    by_contra hall
    simp only [ne_eq, not_exists, not_not] at hall
    apply hi
    show ∑ j, A i j * v j = 0
    exact Finset.sum_eq_zero fun j _ => hall j
  exact (hA i j (left_ne_zero_of_mul hj)).trans
    ((translation ε).monotone (hv j (right_ne_zero_of_mul hj)))

/-- Scalar multiplication preserves liveness at the same grade. -/
theorem live.smul {α : Type} {b : α → Grade} {p : Grade} {v : α → F}
    (hv : live b p v) (c : F) : live b p (c • v) := fun i hi =>
  hv i (right_ne_zero_of_mul hi)

/-- The coordinate vector at `i` is live at its birth grade `b i`. -/
theorem live_single {α : Type} [DecidableEq α] {b : α → Grade} (i : α) :
    live b (b i) (Pi.single i 1) := by
  intro j hj
  by_cases h : j = i
  · rw [h]
  · exact (hj (Pi.single_eq_of_ne h 1)).elim

variable {ε : ℝ≥0} {X Y : ValidatedPresentation}

/-- Classes do not depend on the liveness proof, and equal columns have equal classes. -/
theorem cls_congr {p : Grade} {v u : G X → F} (e : v = u) (hv : live (gen X) p v)
    (hu : live (gen X) p u) : cls X p v hv = cls X p u hu := by
  subst e
  rfl

/-- The class of a sum of live columns is the sum of their classes. -/
theorem cls_add {p : Grade} (v u : G X → F) (hv : live (gen X) p v)
    (hu : live (gen X) p u) (hvu : live (gen X) p (v + u)) :
    cls X p (v + u) hvu = cls X p v hv + cls X p u hu := by
  have hpack : pack X p (v + u) hvu = pack X p v hv + pack X p u hu := by
    apply Subtype.ext
    ext j
    refine (pack_apply _ _ j).trans ?_
    exact congrArg₂ (· + ·) (pack_apply v hv j).symm (pack_apply u hu j).symm
  show ((P X).cover.app p).hom (pack X p (v + u) hvu) =
    ((P X).cover.app p).hom (pack X p v hv) + ((P X).cover.app p).hom (pack X p u hu)
  rw [hpack, map_add]

/-- The class of a scaled live column is the scalar multiple of its class. -/
theorem cls_smul {p : Grade} (c : F) (v : G X → F) (hv : live (gen X) p v)
    (hcv : live (gen X) p (c • v)) : cls X p (c • v) hcv = c • cls X p v hv := by
  have hpack : pack X p (c • v) hcv = c • pack X p v hv := by
    apply Subtype.ext
    ext j
    refine (pack_apply _ _ j).trans ?_
    exact congrArg (c * ·) (pack_apply v hv j).symm
  show ((P X).cover.app p).hom (pack X p (c • v) hcv) = c • ((P X).cover.app p).hom
    (pack X p v hv)
  rw [hpack, map_smul]

/-- The structure maps of the presented module keep the column of a class. -/
theorem cls_structureMap {p q : Grade} (h : p ≤ q) (v : G X → F) (hv : live (gen X) p v) :
    (structureMap X.presentedModule h).hom (cls X p v hv) = cls X q v (hv.mono h) := by
  have hn := congrArg (fun φ => φ.hom (pack X p v hv)) ((P X).cover.naturality (homOfLE h))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hn
  exact hn.symm.trans (congrArg _ (structureMap_pack h v hv))

/-- The free generator vector at its birth is the pack of its unit column. -/
theorem birth_eq_pack (j : G X) :
    GradedFree.birth (R := F) (P X).generators j =
      pack X (gen X j) (Pi.single j 1) (live_single j) := by
  apply Subtype.ext
  refine Finsupp.ext fun (k : G X) => ?_
  refine Eq.trans ?_ (pack_apply _ _ k).symm
  show (Finsupp.single j (1 : F) : G X →₀ F) k = (Pi.single j (1 : F) : G X → F) k
  by_cases h : k = j
  · subst h
    simp
  · rw [Finsupp.single_eq_of_ne' (Ne.symm h), Pi.single_eq_of_ne h]

/-- The free relation generator at its birth is the pack of its unit column. -/
theorem birth_eq_packRel (i : R X) :
    GradedFree.birth (R := F) (P X).relations i =
      packRel X (rel X i) (Pi.single i 1) (live_single i) := by
  apply Subtype.ext
  refine Finsupp.ext fun (k : R X) => ?_
  refine Eq.trans ?_ (packRel_apply _ _ k).symm
  show (Finsupp.single i (1 : F) : R X →₀ F) k = (Pi.single i (1 : F) : R X → F) k
  by_cases h : k = i
  · subst h
    simp
  · rw [Finsupp.single_eq_of_ne' (Ne.symm h), Pi.single_eq_of_ne h]

/-- The morphism from the free generator module that sends each live column `v` at `p` to the
class of `A *ᵥ v` at the translated grade. -/
noncomputable def colMap (A : Matrix (G Y) (G X) F) (hA : fits ε (gen X) (gen Y) A) :
    GradedFree.module (R := F) (P X).generators ⟶ (shift ε).obj Y.presentedModule where
  app p := ModuleCat.ofHom
    { toFun := fun x => cls Y (translation ε p) (A *ᵥ fun j : G X => x.val j)
        (live_mulVec_of_fits hA (live_val x))
      map_add' := fun x y => by
        have e : (A *ᵥ fun j : G X => (x + y).val j) =
            (A *ᵥ fun j : G X => x.val j) + (A *ᵥ fun j : G X => y.val j) := by
          rw [← Matrix.mulVec_add]
          rfl
        exact (cls_congr e _ ((live_mulVec_of_fits hA (live_val x)).add
          (live_mulVec_of_fits hA (live_val y)))).trans (cls_add _ _ _ _ _)
      map_smul' := fun c x => by
        have e : (A *ᵥ fun j : G X => (c • x).val j) = c • (A *ᵥ fun j : G X => x.val j) := by
          rw [← Matrix.mulVec_smul]
          rfl
        exact (cls_congr e _ ((live_mulVec_of_fits hA (live_val x)).smul c)).trans
          (cls_smul _ _ _ _) }
  naturality p q h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    show cls Y (translation ε q) (A *ᵥ fun j : G X => x.val j) _ =
      (structureMap Y.presentedModule ((translation ε).monotone (leOfHom h))).hom
        (cls Y (translation ε p) (A *ᵥ fun j : G X => x.val j) _)
    rw [cls_structureMap]

theorem colMap_app_pack (A : Matrix (G Y) (G X) F) (hA : fits ε (gen X) (gen Y) A)
    {p : Grade} (v : G X → F) (hv : live (gen X) p v) :
    ((colMap A hA).app p).hom (pack X p v hv) =
      cls Y (translation ε p) (A *ᵥ v) (live_mulVec_of_fits hA hv) :=
  cls_congr (congrArg (A *ᵥ ·) (funext fun j => pack_apply v hv j)) _ _

/-- A morphism that factors through `colMap A hA` on the free cover is represented by `A`. -/
theorem represents_of_cover_comp (A : Matrix (G Y) (G X) F)
    (hA : fits ε (gen X) (gen Y) A) (f : MapAt ε X Y) (hf : (P X).cover ≫ f = colMap A hA) :
    Represents ε X Y A f := by
  intro p v hv
  refine ⟨live_mulVec_of_fits hA hv, ?_⟩
  exact (congrArg (fun φ => (φ.app p).hom (pack X p v hv)) hf).trans
    (colMap_app_pack A hA v hv)

/-- Every morphism into the shifted module is represented by a matrix that respects the
shift. -/
theorem lift_map (f : MapAt ε X Y) :
    ∃ A, Respects ε X Y A ∧ Represents ε X Y A f := by
  classical
  have hcol : ∀ j : G X, ∃ (a : G Y → F) (ha : live (gen Y) (translation ε (gen X j)) a),
      cls Y (translation ε (gen X j)) a ha =
        (f.app (gen X j)).hom (cls X (gen X j) (Pi.single j 1) (live_single j)) :=
    fun j => cls_surjective _
  choose a ha hacls using hcol
  let A : Matrix (G Y) (G X) F := Matrix.of fun i j => a j i
  have hA : fits ε (gen X) (gen Y) A := fun i j hij => ha j i hij
  have hAcol : ∀ j, A *ᵥ Pi.single j 1 = a j := fun j => by
    funext i
    simp [A]
  have hcover : (P X).cover ≫ f = colMap A hA := by
    apply GradedFree.hom_ext_birth
    intro (j : G X)
    have e := birth_eq_pack (X := X) j
    exact (congrArg (fun x => (f.app (gen X j)).hom (((P X).cover.app (gen X j)).hom x)) e).trans
      ((hacls j).symm.trans ((cls_congr (hAcol j).symm _ _).trans
        ((colMap_app_pack A hA _ _).symm.trans
          (congrArg (fun x => ((colMap A hA).app (gen X j)).hom x) e.symm))))
  have hrep := represents_of_cover_comp A hA f hcover
  have hrel : ∀ i : R X, ∃ (u : R Y → F) (hu : live (rel Y) (translation ε (rel X i)) u),
      D Y *ᵥ u = A *ᵥ fun j => D X j i := by
    intro i
    have hd : live (gen X) (rel X i) fun j => D X j i := fun j hj =>
      X.toMatrixPresentation.support i j hj
    have hzero : cls X (rel X i) (fun j => D X j i) hd = 0 := by
      rw [cls_zero_iff]
      exact ⟨Pi.single i 1, live_single i, by
        funext j
        simp⟩
    obtain ⟨hw, himg⟩ := hrep (rel X i) _ hd
    rw [hzero, map_zero] at himg
    obtain ⟨u, hu, hDu⟩ := (cls_zero_iff _ hw).mp himg.symm
    exact ⟨u, hu, hDu⟩
  choose u hu hDu using hrel
  refine ⟨A, ⟨hA, Matrix.of fun k i => u i k, fun k i hki => hu i k hki, ?_⟩, hrep⟩
  ext k i
  have h := congrFun (hDu i) k
  simp only [Matrix.mulVec, dotProduct] at h
  simp only [Matrix.mul_apply, Matrix.of_apply]
  exact h.symm

/-- Every respecting matrix represents some morphism into the shifted module. -/
theorem descend_map {A : Matrix (G Y) (G X) F} (h : Respects ε X Y A) :
    ∃ f : MapAt ε X Y, Represents ε X Y A f := by
  classical
  obtain ⟨hA, U, hU, hAU⟩ := h
  have hzero : (P X).relationMap ≫ colMap A hA = 0 := by
    apply GradedFree.hom_ext_birth
    intro (i : R X)
    have e := birth_eq_packRel (X := X) i
    have hw : live (gen X) (rel X i) (D X *ᵥ Pi.single i 1) := live_mulVec _ (live_single i)
    have hcls : cls Y (translation ε (rel X i)) (A *ᵥ (D X *ᵥ Pi.single i 1))
        (live_mulVec_of_fits hA hw) = 0 := by
      rw [cls_zero_iff]
      refine ⟨U *ᵥ Pi.single i 1, live_mulVec_of_fits hU (live_single i), ?_⟩
      rw [Matrix.mulVec_mulVec, ← hAU, ← Matrix.mulVec_mulVec]
    exact (congrArg (fun y => ((colMap A hA).app (rel X i)).hom
        (((P X).relationMap.app (rel X i)).hom y)) e).trans
      ((congrArg (fun x => ((colMap A hA).app (rel X i)).hom x)
        (relationMap_packRel _ (live_single i))).trans
        ((colMap_app_pack A hA _ hw).trans hcls))
  exact ⟨(P X).desc (colMap A hA) hzero,
    represents_of_cover_comp A hA _ ((P X).cover_desc _ hzero)⟩

/-- At shift `0`, the identity matrix represents the canonical identification
`(zeroIso X.presentedModule).inv`. -/
theorem represents_zeroIso_inv (X : ValidatedPresentation) :
    Represents 0 X X 1 (zeroIso X.presentedModule).inv := by
  intro p v hv
  have hp : p ≤ translation 0 p := fun c => by simp
  have hw : live (gen X) (translation 0 p) ((1 : Matrix (G X) (G X) F) *ᵥ v) := by
    rw [Matrix.one_mulVec]
    exact hv.mono hp
  refine ⟨hw, ?_⟩
  rw [zeroIso_inv_app]
  have hmap : X.presentedModule.map (eqToHom (show translation 0 p = p by
      funext i; simp).symm) = structureMap X.presentedModule hp :=
    congrArg X.presentedModule.map (Subsingleton.elim _ _)
  exact (congrArg (fun φ => φ.hom (cls X p v hv)) hmap).trans
    ((cls_structureMap hp v hv).trans (cls_congr (Matrix.one_mulVec v).symm _ _))

end TDA.Persistence.InterleavingComplexity
