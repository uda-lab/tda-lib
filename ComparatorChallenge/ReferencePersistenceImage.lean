import ComparatorChallenge.ReferencePersistenceGaussianKernel

namespace TDA.Persistence.PersistenceImage

open MeasureTheory Set
open GaussianKernel

section

variable {K : Type*} [Fintype K]

-- Fixed data and construction, coordinate integration over Pₖ with product Lebesgue measure and target PiLp 1.
noncomputable def pixelIntegral (P : K → Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) :
    PiLp 1 (fun _ : K => ℝ) := WithLp.toLp 1 (fun k => ∫ z in P k, f z)

-- Fixed data and construction, w satisfies the pointwise bounds, Lipschitz bound and zero-persistence condition.
structure Weight (A B : ℝ) where
  toFun : ℝ × ℝ → ℝ
  nonneg : ∀ u, 0 ≤ toFun u
  bounded : ∀ u, toFun u ≤ B
  lipschitz : ∀ u v, |toFun u - toFun v| ≤ A * ‖u - v‖
  zero_persistence : ∀ b, toFun (b, 0) = 0

-- Fixed data and construction, the pointwise values w(u) in the weight conditions.
instance {A B : ℝ} : CoeFun (Weight A B) (fun _ => ℝ × ℝ → ℝ) := ⟨Weight.toFun⟩

-- Fixed data and construction, the one-occurrence feature F(p)ₖ = ∫_{Pₖ} w(Tp) gσ,Tp(z) dz.
noncomputable def feature {A B : ℝ} (σ : ℝ) (w : Weight A B)
    (P : K → Set (ℝ × ℝ)) (p : ℝ × ℝ) : PiLp 1 (fun _ : K => ℝ) :=
  w (birthPersistence p) • pixelIntegral P (density2D σ (birthPersistence p))

-- Every-matching estimate, “C = 2A + 3B cσ.”
noncomputable def stabilityConstant (σ A B : ℝ) : ℝ :=
  2 * A + 3 * B * translationConstant σ

-- Fixed data and construction, the persistence image sums the one-occurrence pixel features.
noncomputable def image {I : Type*} [Fintype I] {A B : ℝ} (σ : ℝ) (w : Weight A B)
    (P : K → Set (ℝ × ℝ)) (x : I → ℝ × ℝ) : PiLp 1 (fun _ : K => ℝ) :=
  finiteFeatureSum (feature σ w P) x

end

-- Every-matching estimate, the ℓ¹ image error bound for every partial matching with common fixed data.
theorem norm_image_sub_le_matching.{u_1, u_2, u_3} {K : Type u_1} [Fintype K]
    {I : Type u_2} {J : Type u_3} [Fintype I] [Fintype J]
    {σ A B : ℝ} (hσ : 0 < σ) (hA : 0 ≤ A) (hB : 0 ≤ B) (w : Weight A B)
    (P : K → Set (ℝ × ℝ)) (hm : ∀ k, MeasurableSet (P k))
    (hd : Pairwise (fun i j => Disjoint (P i) (P j)))
    (M : OccurrenceMatching I J PEmpty.{1} PEmpty.{1})
    (x : I → ℝ × ℝ) (y : J → ℝ × ℝ)
    (hx : ∀ i, (x i).1 < (x i).2) (hy : ∀ j, (y j).1 < (y j).2) :
    ‖image σ w P x - image σ w P y‖ ≤
      stabilityConstant σ A B * M.totalFiniteCost x y := by sorry

end TDA.Persistence.PersistenceImage
