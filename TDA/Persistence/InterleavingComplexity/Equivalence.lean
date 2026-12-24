import TDA.Persistence.InterleavingComplexity.MapLift
import TDA.Persistence.CoordinateInterleaving

/-!
# Finite certificates and coordinate interleavings

`cert_iff` states that two validated presentations admit a certificate valid at `ε` exactly
when their presented modules are `ε`-interleaved. The proof compares one composite equation at
a time: for morphisms represented by `A` and `B`, the composite of the first with the shift of
the second is the structure map to the twice-translated grade exactly when `B * A + 1 = D X * H`
for a relation matrix `H` whose support fits the doubled shift.
-/

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity

open CategoryTheory CoordinateShift RationalPresentationInput GradedFree
open scoped TDA.Persistence NNReal Matrix

/-- Two successive translations by `ε` are the translation by `ε + ε`. -/
theorem translation_translation (ε : ℝ≥0) (p : Grade) :
    translation ε (translation ε p) = translation (ε + ε) p := by
  funext i
  simp [add_assoc]

variable {ε : ℝ≥0} {X Y : ValidatedPresentation}

/-- For morphisms represented by `A` and `B`, the first composite equals the structure map to
the twice-translated grade at every grade exactly when `B * A + 1 = D X * H` for a relation
matrix `H` whose support fits the doubled shift. -/
theorem composite_iff {A : Matrix (G Y) (G X) F} {B : Matrix (G X) (G Y) F}
    {f : MapAt ε X Y} {g : MapAt ε Y X}
    (hf : Represents ε X Y A f) (hg : Represents ε Y X B g) :
    (∀ p, f.app p ≫ g.app (translation ε p) =
        structureMap X.presentedModule (CoordinateInterleaving.twice_le ε p)) ↔
      ∃ H : Matrix (R X) (G X) F, fits (ε + ε) (gen X) (rel X) H ∧
        B * A + 1 = D X * H := by
  classical
  -- the image of a live column under the composite
  have hcomp : ∀ (p : Grade) (v : G X → F) (hv : live (gen X) p v),
      ∃ hw : live (gen X) (translation ε (translation ε p)) (B *ᵥ (A *ᵥ v)),
        (g.app (translation ε p)).hom ((f.app p).hom (cls X p v hv)) =
          cls X (translation ε (translation ε p)) (B *ᵥ (A *ᵥ v)) hw := by
    intro p v hv
    obtain ⟨hw₁, h₁⟩ := hf p v hv
    obtain ⟨hw₂, h₂⟩ := hg (translation ε p) (A *ᵥ v) hw₁
    exact ⟨hw₂, (congrArg (g.app (translation ε p)).hom h₁).trans h₂⟩
  constructor
  · intro h
    have hcol : ∀ j : G X, ∃ (w : R X → F)
        (hw : live (rel X) (translation ε (translation ε (gen X j))) w),
        D X *ᵥ w = (B * A + 1) *ᵥ Pi.single j 1 := by
      intro j
      obtain ⟨hw, himg⟩ := hcomp (gen X j) (Pi.single j 1) (live_single j)
      have hstr := congrArg (fun φ => φ.hom (cls X (gen X j) (Pi.single j 1) (live_single j)))
        (h (gen X j))
      have heq :
          cls X (translation ε (translation ε (gen X j))) (B *ᵥ (A *ᵥ Pi.single j 1)) hw =
          cls X (translation ε (translation ε (gen X j))) (Pi.single j 1)
            ((live_single j).mono (CoordinateInterleaving.twice_le ε (gen X j))) :=
        himg.symm.trans (hstr.trans (cls_structureMap _ _ _))
      obtain ⟨w, hwl, hDw⟩ := (cls_eq_iff _ _ _ _).mp heq
      refine ⟨w, hwl, ?_⟩
      rw [hDw, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
    choose w hw hDw using hcol
    refine ⟨Matrix.of fun i j => w j i, fun i j hij => ?_, ?_⟩
    · rw [← translation_translation]
      exact hw j i hij
    · ext i j
      have hc := congrFun (hDw j) i
      rw [Matrix.mulVec_single_one] at hc
      simp only [Matrix.mulVec, dotProduct] at hc
      simp only [Matrix.mul_apply, Matrix.of_apply]
      exact hc.symm
  · rintro ⟨H, hH, hBA⟩ p
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    obtain ⟨v, hv, rfl⟩ := cls_surjective y
    obtain ⟨hw, himg⟩ := hcomp p v hv
    refine himg.trans (Eq.trans ?_ (cls_structureMap _ v hv).symm)
    apply (cls_eq_iff _ _ _ _).mpr
    refine ⟨H *ᵥ v, ?_, ?_⟩
    · rw [translation_translation]
      exact live_mulVec_of_fits hH hv
    · rw [Matrix.mulVec_mulVec, ← hBA, Matrix.add_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_mulVec]

/-- A certificate valid at `ε` exists exactly when the presented modules are `ε`-interleaved. -/
theorem cert_iff (ε : ℝ≥0) (X Y : ValidatedPresentation) :
    (∃ w : Cert X Y, ValidAt ε X Y w) ↔
      Nonempty (CoordinateInterleaving ε X.presentedModule Y.presentedModule) := by
  constructor
  · rintro ⟨w, h⟩
    obtain ⟨f, hf⟩ := descend_map (A := w.A) ⟨h.fits_A, w.U, h.fits_U, h.A_mul_D⟩
    obtain ⟨g, hg⟩ := descend_map (A := w.B) ⟨h.fits_B, w.V, h.fits_V, h.B_mul_D⟩
    exact ⟨CoordinateInterleaving.ofStructureMapEquations f g
      ((composite_iff hf hg).mpr ⟨w.H, h.fits_H, h.B_mul_A_add_one⟩)
      ((composite_iff hg hf).mpr ⟨w.K, h.fits_K, h.A_mul_B_add_one⟩)⟩
  · rintro ⟨i⟩
    obtain ⟨A, ⟨hA, U, hU, hAU⟩, hf⟩ := lift_map i.φ
    obtain ⟨B, ⟨hB, V, hV, hBV⟩, hg⟩ := lift_map i.ψ
    obtain ⟨H, hH, hBA⟩ := (composite_iff hf hg).mp i.φ_ψ_structureMap
    obtain ⟨K, hK, hAB⟩ := (composite_iff hg hf).mp i.symm.φ_ψ_structureMap
    exact ⟨⟨A, B, U, V, H, K⟩, ValidAt.intro hA hB hU hV hH hK hAU hBV hBA hAB⟩

end TDA.Persistence.InterleavingComplexity
