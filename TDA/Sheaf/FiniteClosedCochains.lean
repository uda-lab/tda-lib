import TDA.Sheaf.PLClosedFaceSections
import TDA.Topology.DualCochains

/-!
# Scalar cochains of a finite closed resolution

On a subcomplex of the label simplex the ambient scalar sections give coordinates.
The other factors vanish. Ordered face deletion then gives the transpose of the
simplicial boundary, compatibly with restriction to a smaller window.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace HomologicalComplex
open TDA.Simplicial TDA.Topology.DualCochains

namespace TDA.Sheaf.FiniteClosedResolution

open BandConvolution

variable (k : Type) [Field k] {I : Type} [LinearOrder I] (J : Finset I)
  {X : TopCat.{0}} (A : I → Set X) (f : X ⟶ realLine)

local notation "F₀" => constSh k X (pointCoefficients k)
set_option quotPrecheck false in
local notation "G[" U "]" => openSections k ((Opens.map f).obj U)

/-- Scalar sections identify the pieces on the subcomplex and the remaining pieces
have zero sections over the preimage of the window. -/
def coordinates (U : Opens realLine) (L : PreAbstractSimplicialComplex I) : Prop :=
  L ≤ simplexOn J ∧ ∀ S ∈ simplexOn J,
    (S ∈ L → IsIso (u k A f S U)) ∧
    (S ∉ L → IsZero ((G[U]).obj (piece A F₀ S)))

section Read

private theorem cochainBiproducts : HasFiniteBiproducts (TopologicalSheaf (ModuleCat.{0} k) X) :=
  Abelian.hasFiniteBiproducts

attribute [local instance] cochainBiproducts

variable {U : Opens realLine} {L : PreAbstractSimplicialComplex I}
  (h : coordinates k J A f U L)

omit [LinearOrder I] in
include h in
private theorem scalar_iso {r : ℕ} (s : Face L r) : IsIso (u k A f s.1 U) :=
  (h.2 s.1 (h.1 s.2.1)).1 s.2.1

private def scalarIso {r : ℕ} (s : Face L r) :
    ModuleCat.of k k ≅ (G[U]).obj (piece A F₀ s.1) :=
  @asIso _ _ _ _ (u k A f s.1 U) (scalar_iso k J A f h s)

private def readScalar (r : ℕ) :
    (G[U]).obj (term J A F₀ r) →ₗ[k] (Face L r → k) :=
  LinearMap.pi fun (s : Face L r) =>
    ((G[U]).map (biproduct.π (family J A F₀ r) (faceIncl h.1 r s)) ≫
      (scalarIso k J A f h s).inv).hom

omit [LinearOrder I] in
private theorem readScalar_proj (r : ℕ) (v : (G[U]).obj (term J A F₀ r)) (s : Face L r) :
    u k A f s.1 U (readScalar k J A f h r v s) =
      (G[U]).map (biproduct.π (family J A F₀ r) (faceIncl h.1 r s)) v := by
  let e := scalarIso k J A f h s
  let z : (G[U]).obj (piece A F₀ s.1) :=
    (G[U]).map (biproduct.π (family J A F₀ r) (faceIncl h.1 r s)) v
  change (e.inv ≫ e.hom) z = z
  rw [e.inv_hom_id]
  rfl

omit [LinearOrder I] in
private theorem readScalar_bijective (r : ℕ) :
    Function.Bijective (readScalar k J A f h r) := by
  classical
  let P := productIso (G[U]) (family J A F₀ r)
  constructor
  · intro v w e
    apply (ModuleCat.mono_iff_injective P.hom).mp inferInstance
    funext s
    by_cases hs : s.1 ∈ L
    · let t : Face L r := ⟨s.1, hs, s.2.2⟩
      have he := congrArg (fun c => u k A f t.1 U (c t)) e
      rw [readScalar_proj, readScalar_proj] at he
      rw [productIso_apply, productIso_apply]
      exact he
    · exact (ModuleCat.subsingleton_of_isZero ((h.2 s.1 s.2.1).2 hs)).elim _ _
  · intro c
    let ins : ∀ s : Face (simplexOn J) r, (G[U]).obj (family J A F₀ r s) := fun s =>
      if hs : s.1 ∈ L then u k A f s.1 U (c ⟨s.1, hs, s.2.2⟩) else 0
    refine ⟨P.inv ins, ?_⟩
    funext t
    have := scalar_iso k J A f h t
    apply (ModuleCat.mono_iff_injective (u k A f t.1 U)).mp inferInstance
    rw [readScalar_proj, ← productIso_apply]
    have he : P.hom (P.inv ins) = ins := by
      change (P.inv ≫ P.hom) ins = ins
      rw [P.inv_hom_id]
      rfl
    rw [he]
    dsimp only [ins]
    rewrite [dite_eq_left (show (faceIncl h.1 r t).1 ∈ L from t.2.1)]
    rfl

private theorem row_scalar (r : ℕ) (v : (G[U]).obj (term J A F₀ r))
    (t : Face L (r + 1)) (j : Fin (r + 2)) :
    (G[U]).map (row J A F₀ r (faceIncl h.1 (r + 1) t) j) v =
      u k A f t.1 U (readScalar k J A f h r v (deletedFace L r t j)) := by
  have hs : (deletedFace L r t j).1 ⊆ t.1 := Finset.erase_subset _ _
  delta row
  rewrite [Functor.map_comp, ModuleCat.comp_apply, ← u_face k A f hs U,
    ModuleCat.comp_apply, readScalar_proj]
  rfl

private def evalSection {D D' : TopologicalSheaf (ModuleCat.{0} k) X} (U : Opens realLine)
    (v : (G[U]).obj D) : (D ⟶ D') →+ (G[U]).obj D' where
  toFun g := (G[U]).map g v
  map_zero' := by rw [Functor.map_zero]; rfl
  map_add' _ _ := by rw [Functor.map_add]; rfl

private theorem readScalar_delta (r : ℕ) (v : (G[U]).obj (term J A F₀ r))
    (t : Face L (r + 1)) :
    readScalar k J A f h (r + 1) ((G[U]).map (delta J A F₀ r) v) t =
      ∑ j : Fin (r + 2), (-1 : ℤ) ^ j.val •
        readScalar k J A f h r v (deletedFace L r t j) := by
  have := scalar_iso k J A f h t
  apply (ModuleCat.mono_iff_injective (u k A f t.1 U)).mp inferInstance
  rw [readScalar_proj, ← ModuleCat.comp_apply, ← Functor.map_comp]
  delta FiniteClosedResolution.delta
  rw [biproduct.lift_π]
  change evalSection k f U v (∑ j : Fin (r + 2), (-1 : ℤ) ^ j.val •
    row J A F₀ r (faceIncl h.1 (r + 1) t) j) = _
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul, map_zsmul]
  exact congrArg (fun z => (-1 : ℤ) ^ j.val • z) (row_scalar k J A f h r v t j)

omit [LinearOrder I] in
private theorem readScalar_res {W : Opens realLine} (i : W ≤ U)
    {M : PreAbstractSimplicialComplex I} (j : M ≤ L) (hW : coordinates k J A f W M)
    (r : ℕ) (v : (G[U]).obj (term J A F₀ r)) (s : Face M r) :
    readScalar k J A f hW r
        ((openSectionsRestr k ((Opens.map f).monotone i)).app (term J A F₀ r) v) s =
      readScalar k J A f h r v (faceIncl j r s) := by
  let τ := openSectionsRestr k ((Opens.map f).monotone i)
  let π := biproduct.π (family J A F₀ r) (faceIncl hW.1 r s)
  have := scalar_iso k J A f hW s
  apply (ModuleCat.mono_iff_injective (u k A f s.1 W)).mp inferInstance
  rw [readScalar_proj, ← u_res k A f s.1 i, ModuleCat.comp_apply]
  have he := readScalar_proj k J A f h r v (faceIncl j r s)
  exact (ConcreteCategory.congr_hom (τ.naturality π).symm v).trans
    (congrArg (τ.app (piece A F₀ s.1)) he.symm)

end Read

variable (hc : ∀ i ∈ J, IsClosed (A i))

section Differential

variable {U : Opens realLine} {L : PreAbstractSimplicialComplex I}
  (h : coordinates k J A f U L)

private def scalarComponent (r : ℕ) :
    (B J A F₀ hc f U).X r ≅ (dualCochain (simplicialChainComplex L k)).X r :=
  ((LinearEquiv.ofBijective _ (readScalar_bijective k J A f h r)).trans
    (Finsupp.llift k k k (Face L r))).toModuleIso

private theorem scalarComponent_single (r : ℕ) (v : (G[U]).obj (term J A F₀ r))
    (s : Face L r) :
    (scalarComponent k J A f hc h r).hom v (Finsupp.single s 1) =
      readScalar k J A f h r v s :=
  congrFun ((Finsupp.llift k k k (Face L r)).symm_apply_apply
    (readScalar k J A f h r v)) s

private theorem scalarComponent_d (r : ℕ) :
    (scalarComponent k J A f hc h r).hom ≫
        (dualCochain (simplicialChainComplex L k)).d r (r + 1) =
    (B J A F₀ hc f U).d r (r + 1) ≫ (scalarComponent k J A f hc h (r + 1)).hom := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun v => ?_
  apply (Finsupp.llift k k k (Face L (r + 1))).symm.injective
  funext t
  change ((dualCochain (simplicialChainComplex L k)).d r (r + 1)
    ((scalarComponent k J A f hc h r).hom v)) (Finsupp.single t 1) =
    (scalarComponent k J A f hc h (r + 1)).hom
      ((G[U]).map ((C J A F₀ hc).d r (r + 1)) v) (Finsupp.single t 1)
  erw [dualCochain_d_apply, simplicialChainComplex_d, d_eq,
    scalarComponent_single k J A f hc h (r + 1), readScalar_delta]
  let φ : Chain L k r →ₗ[k] k := (scalarComponent k J A f hc h r).hom v
  change φ (boundary L k r (Finsupp.single t 1)) = _
  rw [boundary_single, one_smul, map_sum φ]
  apply Finset.sum_congr rfl
  intro j _
  have hs (s : Face L r) (a : k) :
      φ (Finsupp.single s a) = a • readScalar k J A f h r v s := by
    have he : φ (Finsupp.single s 1) = readScalar k J A f h r v s :=
      scalarComponent_single k J A f hc h r v s
    rw [← he, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hs, ← Int.cast_smul_eq_zsmul k]
  simp

end Differential

/-- Scalar coordinates on the surviving faces identify the section complex with
the dual of ordered simplicial chains. -/
def E (U : Opens realLine) (L : PreAbstractSimplicialComplex I)
    (h : coordinates k J A f U L) :
    B J A F₀ hc f U ≅ dualCochain (simplicialChainComplex L k) :=
  Hom.isoOfComponents (scalarComponent k J A f hc h) (by
    intro r s hrs
    change r + 1 = s at hrs
    subst s
    exact scalarComponent_d k J A f hc h r)

/-- Window restriction in scalar coordinates is the transpose of chain inclusion. -/
theorem E_res {W U : Opens realLine} (i : W ≤ U)
    {L M : PreAbstractSimplicialComplex I} (j : M ≤ L)
    (hU : coordinates k J A f U L) (hW : coordinates k J A f W M) :
    res J A F₀ hc f i ≫ (E k J A f hc W M hW).hom =
      (E k J A f hc U L hU).hom ≫ dualCochainMap (simplicialChainIncl k j) := by
  apply HomologicalComplex.hom_ext
  intro r
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun v => ?_
  apply (Finsupp.llift k k k (Face M r)).symm.injective
  funext s
  change (scalarComponent k J A f hc hW r).hom
      ((openSectionsRestr k ((Opens.map f).monotone i)).app (term J A F₀ r) v)
      (Finsupp.single s 1) =
    ((dualCochainMap (simplicialChainIncl k j)).f r
      ((scalarComponent k J A f hc hU r).hom v)) (Finsupp.single s 1)
  erw [dualCochainMap_f_apply, simplicialChainIncl_f, ModuleCat.ofHom_apply, chainIncl_single,
    scalarComponent_single k J A f hc hW, scalarComponent_single k J A f hc hU]
  exact readScalar_res k J A f hU i j hW r v s

end TDA.Sheaf.FiniteClosedResolution
