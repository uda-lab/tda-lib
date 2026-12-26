import TDA.Sheaf.ClosedCover
import TDA.Sheaf.RightDerivedHomology
import TDA.Simplicial.BarycentricHomology
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.Augment
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts

/-!
# Resolution by a finite closed cover

The alternating restriction maps on all intersections become simplex coboundaries
at each stalk. Coning to the least label through the point contracts this augmented
simplex, even for coefficients in an arbitrary left module.
-/

noncomputable section

open CategoryTheory Limits HomologicalComplex
open TDA.Simplicial

namespace TDA.Sheaf.FiniteClosedResolution

variable {I : Type} [LinearOrder I]

section Cochains

variable {K : PreAbstractSimplicialComplex I} {M : Type} [AddCommGroup M]

private def cob (r : ℕ) (c : Face K r → M) (t : Face K (r + 1)) : M :=
  ∑ j : Fin (r + 2), (-1 : ℤ) ^ j.val • c (deletedFace K r t j)

private theorem pair_cob (r : ℕ) (c : Face K r → M) :
    Finsupp.linearCombination ℤ (cob r c) =
      (Finsupp.linearCombination ℤ c).comp (boundary K ℤ r) := by
  apply Finsupp.lhom_ext
  intro s a
  simp [boundary_single, cob, map_sum]

private theorem cob_sq (r : ℕ) (c : Face K r → M) :
    cob (r + 1) (cob r c) = 0 := by
  have h : Finsupp.linearCombination ℤ (cob (r + 1) (cob r c)) = 0 := by
    rw [pair_cob, pair_cob, LinearMap.comp_assoc, boundary_comp_boundary, LinearMap.comp_zero]
  funext t
  simpa using LinearMap.congr_fun h (Finsupp.single t 1)

private theorem cob_const (m : M) : cob (K := K) 0 (fun _ => m) = 0 := by
  funext t
  simp [cob, Fin.sum_univ_two]

variable {b : I} (H : IsApexCone K b)

private def contract (r : ℕ) (c : Face K (r + 1) → M) (s : Face K r) : M :=
  if h : b ∈ s.1 then 0 else c (H.coneFace s h)

private theorem pair_contract (r : ℕ) (c : Face K (r + 1) → M) :
    Finsupp.linearCombination ℤ (contract H r c) =
      (Finsupp.linearCombination ℤ c).comp (H.coneOperator ℤ r) := by
  apply Finsupp.lhom_ext
  intro s a
  by_cases h : b ∈ s.1
  · simp [contract, h, H.coneOperator_single_of_mem ℤ s a h]
  · simp [contract, h, H.coneOperator_single_of_notMem ℤ s a h]

private theorem contract_add (r : ℕ) (c : Face K (r + 1) → M) :
    contract H (r + 1) (cob (r + 1) c) + cob r (contract H r c) = c := by
  funext t
  suffices h : Finsupp.linearCombination ℤ (contract H (r + 1) (cob (r + 1) c))
        (Finsupp.single t 1) +
      Finsupp.linearCombination ℤ (cob r (contract H r c)) (Finsupp.single t 1) =
        Finsupp.linearCombination ℤ c (Finsupp.single t 1) by
    simpa using h
  rw [pair_contract, pair_cob, pair_cob, pair_contract]
  simp only [LinearMap.comp_apply, ← map_add, H.boundary_coneOperator_add]

private theorem contract_zero (c : Face K 0 → M) (s : Face K 0) :
    contract H 0 (cob 0 c) s + c H.apexFace = c s := by
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp s.2.2
  by_cases hs : b ∈ s.1
  · have he : s = H.apexFace := by
      apply Subtype.ext
      change s.1 = {b}
      rw [hw, ← (Finset.mem_singleton.mp (hw ▸ hs : b ∈ ({w} : Finset I)))]
    rw [contract, dite_eq_left hs, zero_add, he]
  let t := H.coneFace s hs
  have hb : b ∈ t.1 := Finset.mem_insert_self _ _
  have h0 : t.1.orderEmbOfFin t.2.2 0 = b := by
    change t.1.orderEmbOfFin t.2.2 (⟨0, by decide⟩ : Fin 2) = b
    rw [Finset.orderEmbOfFin_zero t.2.2 (by decide)]
    exact le_antisymm (Finset.min'_le _ _ hb)
      (Finset.le_min' _ _ _ (H.apex_le t.1 t.2.1))
  have d0 : deletedFace K 0 t 0 = s := by
    apply Subtype.ext
    change t.1.erase (t.1.orderEmbOfFin t.2.2 0) = s.1
    rw [h0]
    exact Finset.erase_insert hs
  have d1 : deletedFace K 0 t 1 = H.apexFace := by
    apply Subtype.ext
    have he : b ∈ (deletedFace K 0 t 1).1 :=
      Finset.mem_erase.mpr ⟨by
        exact h0 ▸ (t.1.orderEmbOfFin t.2.2).injective.ne
          (show (0 : Fin 2) ≠ 1 by decide), hb⟩
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (deletedFace K 0 t 1).2.2
    rw [hu] at he
    change (deletedFace K 0 t 1).1 = {b}
    rw [hu, Finset.mem_singleton.mp he]
  rw [contract, dite_eq_right hs]
  change cob 0 c t + c H.apexFace = _
  simp [cob, Fin.sum_univ_two, d0, d1]

omit [AddCommGroup M] in
private theorem contract_diagonal (m : M) : (fun _ : Face K 0 => m) H.apexFace = m := rfl

end Cochains

variable (J : Finset I) {X : TopCat.{0}} (A : I → Set X) {k : Type} [Ring k]
  (F : TopologicalSheaf (ModuleCat.{0} k) X)

/-- The face set of the simplex is finite even for an infinite ambient label type. -/
instance finiteSimplexFaces : Finite (TotalFace (simplexOn J)) :=
  Finite.of_injective (fun s => (⟨s.1, Finset.mem_powerset.mpr s.2.2⟩ : ↥J.powerset))
    (fun _ _ h => Subtype.ext (congrArg (fun t : ↥J.powerset => t.val) h))

private theorem sheafBiproducts : HasFiniteBiproducts (TopologicalSheaf (ModuleCat.{0} k) X) :=
  Abelian.hasFiniteBiproducts

attribute [local instance] sheafBiproducts

section Product

variable {D : Type} [Finite D] (G : TopologicalSheaf (ModuleCat.{0} k) X ⥤ ModuleCat.{0} k)
  [G.Additive] (B : D → TopologicalSheaf (ModuleCat.{0} k) X)

/-- Apply an additive functor to a finite biproduct and read its module coordinates. -/
def productIso : G.obj (⨁ B) ≅ ModuleCat.of k (∀ i, G.obj (B i)) :=
  G.mapBiproduct B ≪≫ ModuleCat.biproductIsoPi (fun i => G.obj (B i))

/-- The coordinate at a label is the image of the biproduct projection. -/
theorem productIso_apply (v : G.obj (⨁ B)) (i : D) :
    (productIso G B).hom v i = G.map (biproduct.π B i) v := by
  have h : (productIso G B).hom ≫ ModuleCat.ofHom (LinearMap.proj i) =
      G.map (biproduct.π B i) := by
    let P := fun j => G.obj (B j)
    change ((G.mapBiproduct B).hom ≫ (ModuleCat.biproductIsoPi P).hom) ≫ _ = _
    rw [Category.assoc, ← ModuleCat.biproductIsoPi_inv_comp_π P i, Iso.hom_inv_id_assoc]
    exact biproduct.lift_π _ i
  exact congrArg (fun f : G.obj (⨁ B) ⟶ G.obj (B i) => f v) h

end Product

/-- Points common to the subspaces with labels in a finite set. -/
def locus (S : Finset I) : Set X := {x | ∀ i ∈ S, x ∈ A i}

/-- Restrict to an intersection and take the direct image on the ambient space. -/
abbrev piece (S : Finset I) := (subspaceRestriction k (locus A S)).obj F

omit [LinearOrder I] in
/-- A missed intersection contributes a zero sheaf. -/
theorem isZero_piece (S : Finset I) (h : locus A S = ∅) : IsZero (piece A F S) := by
  apply (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).2
  intro x
  exact isZero_stalk_subspaceRestriction k (A := locus A S) (by rw [h]; exact isClosed_empty)
    F (x := x) (by simp [h])

/-- The family indexed by all subsets of size `r + 1`, including empty intersections. -/
abbrev family (r : ℕ) (s : Face (simplexOn J) r) := piece A F s.1

/-- The degree `r` sheaf of the closed cover complex. -/
abbrev term (r : ℕ) := ⨁ (family J A F r)

omit [LinearOrder I] in
/-- At and above the number of labels the indexing family is empty. -/
theorem isZero_term (r : ℕ) (hr : J.card ≤ r) : IsZero (term J A F r) := by
  rw [IsZero.iff_id_eq_zero]
  apply biproduct.hom_ext
  intro s
  have h : s.1.card ≤ J.card := Finset.card_le_card s.2.1.2
  rw [s.2.2] at h
  exact (Nat.not_succ_le_self r (h.trans hr)).elim

/-- Restrict from the face obtained by deleting vertex number `j` in increasing order. -/
def row (r : ℕ) (t : Face (simplexOn J) (r + 1)) (j : Fin (r + 2)) :
    term J A F r ⟶ family J A F (r + 1) t :=
  let s := deletedFace (simplexOn J) r t j
  biproduct.π (family J A F r) s ≫
    (subspaceRestrictionMap k (A := locus A s.1) (B := locus A t.1)
      (fun _ hx i hi => hx i (Finset.erase_subset _ _ hi))).app F

/-- Alternating sum of restrictions, starting with positive sign at position zero. -/
def delta (r : ℕ) : term J A F r ⟶ term J A F (r + 1) :=
  biproduct.lift fun t => ∑ j : Fin (r + 2), (-1 : ℤ) ^ j.val • row J A F r t j

/-- The restriction units at the vertices give the diagonal augmentation. -/
def diagonal : F ⟶ term J A F 0 :=
  biproduct.lift fun s => (subspaceRestrictionUnit k (locus A s.1)).app F

omit [LinearOrder I] in
/-- Each vertex coordinate of the diagonal is its restriction unit. -/
theorem diagonal_proj (s : Face (simplexOn J) 0) :
    diagonal J A F ≫ biproduct.π (family J A F 0) s =
      (subspaceRestrictionUnit k (locus A s.1)).app F :=
  biproduct.lift_π _ s

/-- Stalks of sheaves of modules on the ambient space. -/
abbrev st (x : X) := TopologicalSheaf.forget (ModuleCat.{0} k) X ⋙
  TopCat.Presheaf.stalkFunctor (ModuleCat.{0} k) x

/-- Labels whose subspaces contain the point. -/
def survivors (x : X) : Finset I := by
  classical
  exact J.filter (fun i => x ∈ A i)

omit [LinearOrder I] in
/-- Every surviving label belongs to the indexing set. -/
theorem survivors_subset (x : X) : survivors J A x ⊆ J := by
  classical
  exact Finset.filter_subset _ _

variable (hc : ∀ i ∈ J, IsClosed (A i))

omit [LinearOrder I] in
private theorem survives (x : X) {r : ℕ} (s : Face (simplexOn (survivors J A x)) r) :
    x ∈ locus A s.1 := by
  classical
  exact fun i hi => (Finset.mem_filter.mp (s.2.1.2 hi)).2

omit [LinearOrder I] in
include hc in
private theorem closed_locus {S : Finset I} (h : S ⊆ J) : IsClosed (locus A S) := by
  have he : locus A S = ⋂ i ∈ S, A i := by ext; simp [locus]
  rw [he]
  exact isClosed_biInter (s := (S : Set I)) (f := A) (fun i hi => hc i (h hi))

private def unitIso (x : X) {r : ℕ} (s : Face (simplexOn (survivors J A x)) r) :
    (st x).obj F ≅ (st x).obj (piece A F s.1) :=
  @asIso _ _ _ _ _ (isIso_stalk_subspaceRestrictionUnit k _ F (survives J A x s))

private abbrev incl (x : X) (r : ℕ) :=
  faceIncl (simplexOn_mono (survivors_subset J A x)) r

private def readStalk (x : X) (r : ℕ) :
    (st x).obj (term J A F r) →ₗ[k] (Face (simplexOn (survivors J A x)) r → (st x).obj F) :=
  LinearMap.pi fun s =>
    ((st x).map (biproduct.π (family J A F r) (incl J A x r s)) ≫ (unitIso J A F x s).inv).hom

omit [LinearOrder I] in
private theorem read_proj (x : X) (r : ℕ) (v : (st x).obj (term J A F r))
    (s : Face (simplexOn (survivors J A x)) r) :
    (unitIso J A F x s).hom (readStalk J A F x r v s) =
      (st x).map (biproduct.π (family J A F r) (incl J A x r s)) v := by
  let e := unitIso J A F x s
  let z : (st x).obj (piece A F s.1) :=
    (st x).map (biproduct.π (family J A F r) (incl J A x r s)) v
  change (e.inv ≫ e.hom) z = z
  rw [e.inv_hom_id]
  rfl

private def insertStalk (x : X) (r : ℕ)
    (c : Face (simplexOn (survivors J A x)) r → (st x).obj F)
    (s : Face (simplexOn J) r) : (st x).obj (family J A F r s) := by
  classical
  exact if h : x ∈ locus A s.1 then
    (st x).map ((subspaceRestrictionUnit k (locus A s.1)).app F)
      (c ⟨s.1, ⟨s.2.1.1, fun i hi =>
        Finset.mem_filter.mpr ⟨s.2.1.2 hi, h i hi⟩⟩, s.2.2⟩)
    else 0

omit [LinearOrder I] in
include hc in
private theorem read_bijective (x : X) (r : ℕ) :
    Function.Bijective (readStalk J A F x r) := by
  classical
  let P := productIso (st x) (family J A F r)
  constructor
  · intro v w h
    apply (ModuleCat.mono_iff_injective P.hom).mp inferInstance
    funext s
    by_cases hx : x ∈ locus A s.1
    · let t : Face (simplexOn (survivors J A x)) r :=
        ⟨s.1, ⟨s.2.1.1, fun i hi => Finset.mem_filter.mpr ⟨s.2.1.2 hi, hx i hi⟩⟩, s.2.2⟩
      have he := congrArg (fun c => (unitIso J A F x t).hom (c t)) h
      rw [read_proj, read_proj] at he
      rw [productIso_apply, productIso_apply]
      exact he
    · exact (ModuleCat.subsingleton_of_isZero (isZero_stalk_subspaceRestriction k
        (closed_locus J A hc s.2.1.2) F hx)).elim _ _
  · intro c
    let u := insertStalk J A F x r c
    refine ⟨P.inv u, ?_⟩
    funext t
    apply (ModuleCat.mono_iff_injective (unitIso J A F x t).hom).mp inferInstance
    rw [read_proj, ← productIso_apply]
    have he : P.hom (P.inv u) = u := by
      change (P.inv ≫ P.hom) u = u
      rw [P.inv_hom_id]
      rfl
    rw [he]
    dsimp only [u, insertStalk]
    rw [dite_eq_left (show x ∈ locus A (incl J A x r t).1 from survives J A x t)]
    rfl

/-- At a point the term has one copy of the ambient stalk per surviving face. -/
def stalkEquiv (x : X) (r : ℕ) :
    (st x).obj (term J A F r) ≃ₗ[k] (Face (simplexOn (survivors J A x)) r → (st x).obj F) :=
  LinearEquiv.ofBijective _ (read_bijective J A F hc x r)

omit [LinearOrder I] in
/-- Applying the unit to a surviving coordinate recovers the stalk projection. -/
theorem stalkEquiv_proj (x : X) (r : ℕ) (v : (st x).obj (term J A F r))
    (s : Face (simplexOn (survivors J A x)) r) :
    (st x).map ((subspaceRestrictionUnit k (locus A s.1)).app F)
        (stalkEquiv J A F hc x r v s) =
      (st x).map (biproduct.π (family J A F r)
        (faceIncl (simplexOn_mono (survivors_subset J A x)) r s)) v :=
  read_proj J A F x r v s

private theorem map_comp_apply {U V W : TopologicalSheaf (ModuleCat.{0} k) X} (x : X)
    (f : U ⟶ V) (g : V ⟶ W) (v : (st x).obj U) :
    (st x).map g ((st x).map f v) = (st x).map (f ≫ g) v := by
  rw [Functor.map_comp]
  rfl

omit [LinearOrder I] in
/-- On surviving vertices the stalk augmentation is constant. -/
theorem stalkEquiv_diagonal (x : X) (v : (st x).obj F) :
    stalkEquiv J A F hc x 0 ((st x).map (diagonal J A F) v) = fun _ => v := by
  funext s
  have := isIso_stalk_subspaceRestrictionUnit k _ F (survives J A x s)
  apply (ModuleCat.mono_iff_injective ((st x).map
    ((subspaceRestrictionUnit k (locus A s.1)).app F))).mp inferInstance
  rw [stalkEquiv_proj, map_comp_apply, diagonal_proj]
  rfl

private theorem row_apply (x : X) (r : ℕ) (v : (st x).obj (term J A F r))
    (t : Face (simplexOn (survivors J A x)) (r + 1)) (j : Fin (r + 2)) :
    (st x).map (row J A F r (incl J A x (r + 1) t) j) v =
      (st x).map ((subspaceRestrictionUnit k (locus A t.1)).app F)
        (stalkEquiv J A F hc x r v (deletedFace _ r t j)) := by
  let s := deletedFace _ r t j
  have h : locus A t.1 ⊆ locus A s.1 :=
    fun _ hx i hi => hx i (Finset.erase_subset _ _ hi)
  rw [row, ← map_comp_apply, ← subspaceRestrictionUnit_comp_map k h F,
    ← map_comp_apply, stalkEquiv_proj]
  rfl

private def evalStalk {U V : TopologicalSheaf (ModuleCat.{0} k) X} (x : X) (v : (st x).obj U) :
    (U ⟶ V) →+ (st x).obj V where
  toFun f := (st x).map f v
  map_zero' := by rw [Functor.map_zero]; rfl
  map_add' f g := by rw [Functor.map_add]; rfl

/-- At a stalk each surviving target face reads the alternating sum on its deletions. -/
theorem stalkEquiv_delta (x : X) (r : ℕ) (v : (st x).obj (term J A F r))
    (t : Face (simplexOn (survivors J A x)) (r + 1)) :
    stalkEquiv J A F hc x (r + 1) ((st x).map (delta J A F r) v) t =
      ∑ j : Fin (r + 2), (-1 : ℤ) ^ j.val •
        stalkEquiv J A F hc x r v (deletedFace _ r t j) := by
  have := isIso_stalk_subspaceRestrictionUnit k _ F (survives J A x t)
  apply (ModuleCat.mono_iff_injective ((st x).map
    ((subspaceRestrictionUnit k (locus A t.1)).app F))).mp inferInstance
  rw [stalkEquiv_proj, map_comp_apply, delta, biproduct.lift_π]
  change evalStalk x v (∑ j : Fin (r + 2), (-1 : ℤ) ^ j.val •
    row J A F r (incl J A x (r + 1) t) j) = _
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul, map_zsmul]
  exact congrArg (fun z => (-1 : ℤ) ^ j.val • z) (row_apply J A F hc x r v t j)

private theorem stalk_cob (x : X) (r : ℕ) (v : (st x).obj (term J A F r)) :
    stalkEquiv J A F hc x (r + 1) ((st x).map (delta J A F r) v) =
      cob r (stalkEquiv J A F hc x r v) :=
  funext (stalkEquiv_delta J A F hc x r v)

private theorem zero_of_stalk {U V : TopologicalSheaf (ModuleCat.{0} k) X} (f : U ⟶ V)
    (h : ∀ (x : X) (v : (st x).obj U), (st x).map f v = 0) : f = 0 := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext W
  change f.hom.app W = 0
  ext s : 2
  change f.hom.app W s = (0 : V.presheaf.obj W)
  refine TopCat.Presheaf.section_ext V W.unop _ _ fun x hx => ?_
  rw [← TopCat.Presheaf.stalkFunctor_map_germ_apply W.unop x hx f.hom, map_zero]
  exact h x _

include hc in
/-- Two consecutive alternating restrictions compose to zero for a closed family. -/
theorem delta_sq (r : ℕ) : delta J A F r ≫ delta J A F (r + 1) = 0 := by
  apply zero_of_stalk
  intro x v
  apply (stalkEquiv J A F hc x (r + 2)).injective
  rw [← map_comp_apply, stalk_cob, stalk_cob, cob_sq, map_zero]

/-- The complex of restrictions to finite intersections of closed subspaces. -/
abbrev C : CochainComplex (TopologicalSheaf (ModuleCat.{0} k) X) ℕ :=
  CochainComplex.of (term J A F) (delta J A F) (delta_sq J A F hc)

/-- The consecutive differential is the alternating restriction map. -/
theorem d_eq (r : ℕ) : (C J A F hc).d r (r + 1) = delta J A F r :=
  CochainComplex.of_d (term J A F) (delta J A F) r

/-- Projection of the differential onto one intersection. -/
theorem d_proj (r : ℕ) (t : Face (simplexOn J) (r + 1)) :
    (C J A F hc).d r (r + 1) ≫ biproduct.π (family J A F (r + 1)) t =
      ∑ j : Fin (r + 2), (-1 : ℤ) ^ j.val • row J A F r t j := by
  rw [d_eq, delta, biproduct.lift_π]

/-- The diagonal lands in the kernel of the first differential. -/
theorem diagonal_d : diagonal J A F ≫ (C J A F hc).d 0 1 = 0 := by
  rw [d_eq]
  apply zero_of_stalk
  intro x v
  apply (stalkEquiv J A F hc x 1).injective
  rw [← map_comp_apply, stalk_cob, stalkEquiv_diagonal, cob_const, map_zero]

/-- The augmented complex has the original sheaf in degree zero. -/
abbrev aug := (C J A F hc).augment (diagonal J A F) (diagonal_d J A F hc)

/-- The diagonal as a morphism from the single complex in degree zero. -/
def a : (CochainComplex.single₀ _).obj F ⟶ C J A F hc :=
  (CochainComplex.fromSingle₀Equiv _ _).symm ⟨_, diagonal_d J A F hc⟩

private theorem cone {L : Finset I} (h : L.Nonempty) :
    IsApexCone (simplexOn L) (L.min' h) where
  apex_mem := ⟨Finset.singleton_nonempty _, Finset.singleton_subset_iff.mpr (L.min'_mem h)⟩
  insert_mem _ hs := ⟨Finset.insert_nonempty _ _, Finset.insert_subset (L.min'_mem h) hs.2⟩
  apex_le _ hs i hi := L.min'_le i (hs.2 hi)

variable (cov : ∀ x : X, ∃ i ∈ J, x ∈ A i)

include cov in
/-- Every short complex of the augmented resolution is exact at every stalk of a cover. -/
theorem exact_st (x : X) (r : ℕ) :
    (((aug J A F hc).sc r).map (st (k := k) x)).Exact := by
  classical
  have hL : (survivors J A x).Nonempty := by
    obtain ⟨i, hi, hx⟩ := cov x
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hx⟩⟩
  let H := cone hL
  let E := stalkEquiv J A F hc x
  let P := ((st x).mapHomologicalComplex (ComplexShape.up ℕ)).obj (aug J A F hc)
  change P.ExactAt r
  match r with
  | 0 =>
    rw [exactAt_iff' P 0 0 1 (by simp) (by simp)]
    apply ((P.sc' 0 0 1).exact_iff_mono (P.shape 0 0 (by decide))).2
    change Mono ((st x).map (diagonal J A F))
    rw [ModuleCat.mono_iff_injective]
    intro v w hvw
    have h := congrArg (E 0) hvw
    rw [stalkEquiv_diagonal, stalkEquiv_diagonal] at h
    exact (contract_diagonal H v).symm.trans ((congrFun h H.apexFace).trans
      (contract_diagonal H w))
  | 1 =>
    rw [exactAt_iff' P 0 1 2 (by simp) (by simp), ShortComplex.moduleCat_exact_iff]
    intro v hv
    change (st x).map ((C J A F hc).d 0 1) v = 0 at hv
    rw [d_eq] at hv
    have hz := (stalk_cob J A F hc x 0 v).symm
    rw [hv, map_zero] at hz
    refine ⟨E 0 v H.apexFace, ?_⟩
    change (st x).map (diagonal J A F) _ = v
    apply (E 0).injective
    rw [stalkEquiv_diagonal]
    funext s
    have he := contract_zero H (E 0 v) s
    rw [hz] at he
    have hzero : contract H 0 (0 : Face _ 1 → (st x).obj F) s = 0 := by
      unfold contract
      split <;> rfl
    rwa [hzero, zero_add] at he
  | n + 2 =>
    rw [exactAt_iff' P (n + 1) (n + 2) (n + 3) (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff]
    intro v hv
    change (st x).map ((C J A F hc).d (n + 1) (n + 2)) v = 0 at hv
    rw [d_eq] at hv
    have hz := (stalk_cob J A F hc x (n + 1) v).symm
    rw [hv, map_zero] at hz
    refine ⟨(E n).symm (contract H n (E (n + 1) v)), ?_⟩
    change (st x).map ((C J A F hc).d n (n + 1)) _ = v
    rw [d_eq]
    apply (E (n + 1)).injective
    rw [stalk_cob, LinearEquiv.apply_symm_apply]
    have he := contract_add H n (E (n + 1) v)
    rw [hz] at he
    have hzero : contract H (n + 1) (0 : Face _ (n + 2) → (st x).obj F) = 0 := by
      funext s
      unfold contract
      split <;> rfl
    rwa [hzero, zero_add] at he

include cov in
/-- For a finite closed cover the augmented complex of sheaves is acyclic. -/
theorem exact_aug : (aug J A F hc).Acyclic := fun r =>
  (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).2 fun x => exact_st J A F hc cov x r

include cov in
/-- The diagonal resolves the given sheaf by restrictions to closed intersections. -/
theorem quasi_a : QuasiIso (a J A F hc) := by
  let B := aug J A F hc
  have ha : B.Acyclic := exact_aug J A F hc cov
  constructor
  intro n
  cases n with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros _ rfl rfl
      ((C J A F hc).shape 0 0 (by decide))]
    change (ShortComplex.mk ((a J A F hc).f 0) _ _).Exact ∧ Mono ((a J A F hc).f 0)
    simp only [a]
    refine ⟨(B.exactAt_iff' 0 1 2 (by simp) (by simp)).1 (ha 1), ?_⟩
    apply ((B.sc' 0 0 1).exact_iff_mono (B.shape 0 0 (by decide))).1
    exact (B.exactAt_iff' 0 0 1 (by simp) (by simp)).1 (ha 0)
  | succ n =>
    rw [quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_succ_single_obj ..)]
    rw [exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp)]
    exact (B.exactAt_iff' (n + 1) (n + 2) (n + 3) (by simp) (by simp)).1 (ha (n + 2))

local notation "e" => ComplexShape.embeddingUpNat

/-- The resolution extended by zero to negative integer degrees. -/
abbrev R : CochainComplex.Plus (TopologicalSheaf (ModuleCat.{0} k) X) :=
  ⟨(C J A F hc).extend e, 0, inferInstance⟩

/-- The diagonal from the degree-zero single complex in the bounded below category. -/
abbrev aPlus : singlePlus 0 F ⟶ R J A F hc :=
  ObjectProperty.homMk ((extendSingleIso e F 0 0 rfl).inv ≫ extendMap (a J A F hc) e)

include cov in
/-- The extended diagonal of a finite closed cover is a quasi-isomorphism. -/
theorem quasi_aPlus : CochainComplex.Plus.quasiIso _ (aPlus J A F hc) := by
  have := quasi_a J A F hc cov
  change QuasiIso ((extendSingleIso e F 0 0 rfl).inv ≫ extendMap (a J A F hc) e)
  infer_instance

end TDA.Sheaf.FiniteClosedResolution
