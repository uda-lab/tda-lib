import TDA.Sheaf.FiniteClosedResolution
import TDA.Sheaf.BandDirectImageApplications
import Mathlib.Algebra.Field.Rat

/-!
# Rational stalks of two closed covers of an interval

The labels in order are `[0,1]`, `[1,2]` and `[1/2,2]`. The first two already cover.
-/

noncomputable section

open CategoryTheory Limits TDA.Simplicial TDA.Sheaf.BandConvolution
open TDA.Sheaf.FiniteClosedResolution

namespace TDA.Sheaf.FiniteClosedResolutionExamples

private abbrev X := TopCat.of (Set.Icc (0 : ℝ) 2)
private def p : X := ⟨1, by norm_num, by norm_num⟩
private def q : X := ⟨2, by norm_num, by norm_num⟩

private def A : ℕ → Set X
  | 0 => {x | x.val ≤ 1}
  | 1 => {x | 1 ≤ x.val}
  | _ => {x | 1 / 2 ≤ x.val}

private theorem hc (n : ℕ) : ∀ i ∈ Finset.range n, IsClosed (A i) := by
  rintro (_ | _ | i) _
  · exact isClosed_le continuous_subtype_val continuous_const
  · exact isClosed_le continuous_const continuous_subtype_val
  · exact isClosed_le continuous_const continuous_subtype_val

private theorem cover (n : ℕ) (hn : n = 2 ∨ n = 3) (x : X) :
    ∃ i ∈ Finset.range n, x ∈ A i := by
  rcases le_total x.val 1 with h | h
  · exact ⟨0, Finset.mem_range.mpr (by omega), h⟩
  · exact ⟨1, Finset.mem_range.mpr (by omega), h⟩

private abbrev F : TopologicalSheaf (ModuleCat.{0} ℚ) X :=
  TopologicalSheaf.ofMathlib (constSh ℚ X (pointCoefficients ℚ))

private local instance stalkAdditive (x : X) : (st (k := ℚ) x).Additive := by
  have : PreservesFiniteLimits (st (k := ℚ) x) := stalk_preservesFiniteLimits (X := X) ℚ x
  exact Functor.additive_of_preserves_binary_products _
private abbrev L (n : ℕ) (x : X) := survivors (Finset.range n) A x
private abbrev S (n : ℕ) (x : X) := Face (simplexOn (L n x))

attribute [local instance] Classical.propDecidable

private def coeff (x : X) : (st x).obj F ≅ ModuleCat.of ℚ ℚ :=
  (stalkPullbackSheafIso ℚ (toPt X) (pointCoefficients ℚ) x).symm ≪≫
    skyscraperPresheafStalkOfSpecializes (X := pt) (y := toPt X x) PUnit.unit
      (ModuleCat.of ℚ ℚ) specializes_rfl

private abbrev E (n : ℕ) (x : X) := stalkEquiv (Finset.range n) A F (hc n) x

private def evalDiag (n : ℕ) (x : X) (a : ℚ) (s : S n x 0) : ℚ :=
  (coeff x).hom (E n x 0 ((st x).map (diagonal (Finset.range n) A F) ((coeff x).inv a)) s)

private def evalD (n : ℕ) (x : X) (r : ℕ) (c : S n x r → ℚ) (t : S n x (r + 1)) : ℚ :=
  (coeff x).hom (E n x (r + 1)
    ((st x).map ((C (Finset.range n) A F (hc n)).d r (r + 1))
      ((E n x r).symm (fun s => (coeff x).inv (c s)))) t)

private theorem coeff_cancel (x : X) (a : ℚ) : (coeff x).hom ((coeff x).inv a) = a := by
  change ((coeff x).inv ≫ (coeff x).hom) a = a
  rw [Iso.inv_hom_id]
  rfl

private theorem evalD_eq (n : ℕ) (x : X) (r : ℕ) (c : S n x r → ℚ) (t : S n x (r + 1)) :
    evalD n x r c t =
      ∑ j : Fin (r + 2), (-1 : ℤ) ^ j.val • c (deletedFace _ r t j) := by
  unfold evalD E
  rw [d_eq, stalkEquiv_delta, LinearEquiv.apply_symm_apply]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul]
  exact congrArg (fun z : ℚ => (-1 : ℤ) ^ j.val • z) (coeff_cancel x _)

private theorem labels (n : ℕ) : L n p = Finset.range n := by
  classical
  apply Finset.filter_true_of_mem
  rintro (_ | _ | i) _ <;> norm_num [p, A]

private theorem at_two : L 3 q = {1, 2} := by
  classical
  ext i
  simp only [L, survivors, Finset.mem_filter, Finset.mem_range]
  by_cases h : i < 3
  · interval_cases i <;> norm_num [q, A]
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    omega

private def face (n : ℕ) (x : X) (r : ℕ) (s : Finset ℕ) (h : s ⊆ L n x)
    (hs : s.card = r + 1) : S n x r :=
  ⟨s, ⟨Finset.card_pos.mp (by omega), h⟩, hs⟩

private def v0 := face 2 p 0 {0} (by rw [labels]; decide) (by decide)
private def v1 := face 2 p 0 {1} (by rw [labels]; decide) (by decide)
private def edge := face 2 p 1 {0, 1} (by rw [labels]; decide) (by decide)
private def e01 := face 3 p 1 {0, 1} (by rw [labels]; decide) (by decide)
private def e02 := face 3 p 1 {0, 2} (by rw [labels]; decide) (by decide)
private def e12 := face 3 p 1 {1, 2} (by rw [labels]; decide) (by decide)
private def tri := face 3 p 2 {0, 1, 2} (by rw [labels]; decide) (by decide)
private def lastEdge := face 3 q 1 {1, 2} (by rw [at_two]) (by decide)

private theorem ordered {n r : ℕ} {x : X} (t : S n x (r + 1)) (a : ℕ)
    (h : ∀ i : Fin (r + 2), i.val + a ∈ t.1) (j : Fin (r + 2)) :
    (deletedFace _ r t j).1 = t.1.erase (j.val + a) := by
  have he : (fun i : Fin (r + 2) => i.val + a) = t.1.orderEmbOfFin t.2.2 :=
    Finset.orderEmbOfFin_unique t.2.2 h (fun _ _ hij => Nat.add_lt_add_right hij a)
  exact congrArg t.1.erase (congrFun he.symm j)

/-- At the shared endpoint the actual augmentation sends one to both ones. -/
theorem two_diagonal : evalDiag 2 p 1 v0 = 1 ∧ evalDiag 2 p 1 v1 = 1 := by
  simp only [evalDiag, E, stalkEquiv_diagonal, and_self]
  exact coeff_cancel p 1

/-- The first and second vertex basis vectors have opposite ordered differences. -/
theorem two_basis : evalD 2 p 0 (Pi.single v0 1) edge = -1 ∧
    evalD 2 p 0 (Pi.single v1 1) edge = 1 := by
  have d0 : deletedFace _ 0 edge 0 = v1 :=
    Subtype.ext ((ordered edge 0 (by decide) 0).trans (by decide))
  have d1 : deletedFace _ 0 edge 1 = v0 :=
    Subtype.ext ((ordered edge 0 (by decide) 1).trans (by decide))
  have ne : v0 ≠ v1 := fun h => (by decide : v0.1 ≠ v1.1) (congrArg Subtype.val h)
  constructor <;> rw [evalD_eq, Fin.sum_univ_two, d0, d1] <;>
    norm_num [Pi.single_apply, ne, Ne.symm ne]

/-- At the triple overlap the edge coordinates occur in signed deletion order. -/
theorem three_edges (c : S 3 p 1 → ℚ) :
    evalD 3 p 1 c tri = c e12 - c e02 + c e01 := by
  have d0 : deletedFace _ 1 tri 0 = e12 :=
    Subtype.ext ((ordered tri 0 (by decide) 0).trans (by decide))
  have d1 : deletedFace _ 1 tri 1 = e02 :=
    Subtype.ext ((ordered tri 0 (by decide) 1).trans (by decide))
  have d2 : deletedFace _ 1 tri 2 = e01 :=
    Subtype.ext ((ordered tri 0 (by decide) 2).trans (by decide))
  rw [evalD_eq, Fin.sum_univ_three, d0, d1, d2]
  norm_num [sub_eq_add_neg, add_assoc]

/-- All three edge basis vectors are detected over the rationals. -/
theorem three_basis : evalD 3 p 1 (Pi.single e01 1) tri = 1 ∧
    evalD 3 p 1 (Pi.single e02 1) tri = -1 ∧ evalD 3 p 1 (Pi.single e12 1) tri = 1 := by
  have h : e01 ≠ e02 := fun e => (by decide : e01.1 ≠ e02.1) (congrArg Subtype.val e)
  have i : e01 ≠ e12 := fun e => (by decide : e01.1 ≠ e12.1) (congrArg Subtype.val e)
  have j : e02 ≠ e12 := fun e => (by decide : e02.1 ≠ e12.1) (congrArg Subtype.val e)
  norm_num [three_edges, Pi.single_apply, h, i, j, Ne.symm h, Ne.symm i, Ne.symm j]

/-- On the triple overlap the two successive stalk differentials compose to zero. -/
theorem three_square (c : S 3 p 0 → ℚ) : evalD 3 p 1 (evalD 3 p 0 c) tri = 0 := by
  let v := (E 3 p 0).symm (fun s => (coeff p).inv (c s))
  let D := C (Finset.range 3) A F (hc 3)
  have h : (fun s => (coeff p).inv (evalD 3 p 0 c s)) =
      E 3 p 1 ((st p).map (D.d 0 1) v) := by
    funext s
    let u := E 3 p 1 ((st p).map (D.d 0 1) v) s
    change ((coeff p).hom ≫ (coeff p).inv) u = u
    rw [Iso.hom_inv_id]
    rfl
  change (coeff p).hom (E 3 p 2 ((st p).map (D.d 1 2)
    ((E 3 p 1).symm (fun s => (coeff p).inv (evalD 3 p 0 c s)))) tri) = 0
  rw [h, LinearEquiv.symm_apply_apply]
  have hz : (st p).map (D.d 1 2) ((st p).map (D.d 0 1) v) = 0 := by
    change ((st p).map (D.d 0 1) ≫ (st p).map (D.d 1 2)) v = 0
    rw [← Functor.map_comp, D.d_comp_d, Functor.map_zero]
    rfl
  rw [hz, map_zero, Pi.zero_apply, map_zero]

/-- The two surviving labels at the right endpoint have least label one and difference two. -/
theorem endpoint : L 3 q = {1, 2} ∧
    evalD 3 q 0 (fun s => if 1 ∈ s.1 then 3 else 5) lastEdge = 2 := by
  refine ⟨at_two, ?_⟩
  rw [evalD_eq, Fin.sum_univ_two, ordered lastEdge 1 (by decide),
    ordered lastEdge 1 (by decide)]
  norm_num [lastEdge, face]

/-- Every stalk coordinate involving the first interval vanishes at the right endpoint. -/
theorem missing_zero (r : ℕ) (s : Face (simplexOn (Finset.range 3)) r) (h : 0 ∈ s.1) :
    IsZero ((st q).obj (piece A F s.1)) := by
  have he : locus A s.1 = ⋂ i ∈ s.1, A i := by ext; simp [locus]
  have hclosed : IsClosed (locus A s.1) := by
    rw [he]
    exact isClosed_biInter (s := (s.1 : Set ℕ)) (f := A)
      (fun i hi => hc 3 i (s.2.1.2 hi))
  exact isZero_stalk_subspaceRestriction ℚ hclosed F (x := q)
    (fun hx => (by norm_num [q, A] : q ∉ A 0) (hx 0 h))

/-- Both interval covers give exact augmented stalk complexes in every degree. -/
theorem exact_at (n : ℕ) (h : n = 2 ∨ n = 3) (x : X) (r : ℕ) :
    (((aug (Finset.range n) A F (hc n)).sc r).map (st (k := ℚ) x)).Exact :=
  exact_st _ _ _ _ (cover n h) x r

/-- Both interval covers resolve the constant rational sheaf, also after extension by zero. -/
theorem resolves (n : ℕ) (h : n = 2 ∨ n = 3) :
    (aug (Finset.range n) A F (hc n)).Acyclic ∧
    QuasiIso (a (Finset.range n) A F (hc n)) ∧
    CochainComplex.Plus.quasiIso _ (aPlus (Finset.range n) A F (hc n)) :=
  ⟨exact_aug _ _ _ _ (cover n h), quasi_a _ _ _ _ (cover n h),
    quasi_aPlus _ _ _ _ (cover n h)⟩

end TDA.Sheaf.FiniteClosedResolutionExamples
