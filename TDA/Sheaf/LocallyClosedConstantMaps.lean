import TDA.Sheaf.LocallyClosedConstant
import TDA.Sheaf.RealLine
import Mathlib.Topology.Order.IntermediateValue

/-!
# Maps of locally closed constant sheaves

Restriction to a relatively closed subset and extension by zero from a relatively open
subset act on the underlying locally constant functions.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory Opposite TopologicalSpace Topology

namespace TDA.Sheaf

variable (k : Type) [Ring k] {X : TopCat.{0}} {A B : Set X}

local notation "D[" A ", " U "]" => locallyClosedConstantDomain A U

private theorem isInducing_domainVal (A : Set X) (U : Opens X) :
    IsInducing (fun x : D[A, U] => x.val.val) :=
  (IsInducing.subtypeVal (t := A)).comp
    (IsInducing.subtypeVal (t := (D[A, U] : Set A)))

private def domainInclusion (hAB : A ⊆ B) (U : Opens X) : C(D[A, U], D[B, U]) where
  toFun x := ⟨⟨x.val.val, hAB x.val.property⟩, x.property⟩
  continuous_toFun := (isInducing_domainVal B U).continuous_iff.2
    (isInducing_domainVal A U).continuous

private def liftSectionMap {A B : Set X} {hA : IsLocallyClosed A} {hB : IsLocallyClosed B}
    (U : Opens X)
    (f : (locallyClosedConstant k A hA).presheaf.obj (op U) → LocallyConstant D[B, U] k)
    (hs : ∀ s, closure (locallyClosedConstantSupport k (f s)) ∩ (U : Set X) ⊆ B)
    (ha : ∀ s t, f (s + t) = f s + f t) (hm : ∀ (a : k) s, f (a • s) = a • f s) :
    (locallyClosedConstant k A hA).presheaf.obj (op U) →ₗ[k]
      (locallyClosedConstant k B hB).presheaf.obj (op U) where
  toFun s := locallyClosedConstantSection k hB U (f s) (hs s)
  map_add' s t := by
    apply locallyClosedConstantToFunction_injective k hB U
    rw [map_add]
    exact ha s t
  map_smul' a s := by
    apply locallyClosedConstantToFunction_injective k hB U
    rw [map_smul]
    exact hm a s

private def restrictSections (hA : IsLocallyClosed A) (hB : IsLocallyClosed B) (hAB : A ⊆ B)
    (hclosed : IsClosed ((Subtype.val : B → X) ⁻¹' A)) (U : Opens X) :
    (locallyClosedConstant k B hB).presheaf.obj (op U) →ₗ[k]
      (locallyClosedConstant k A hA).presheaf.obj (op U) := by
  let f := (LocallyConstant.comapₗ k (domainInclusion hAB U)).comp
    (locallyClosedConstantToFunction k hB U)
  refine liftSectionMap k U f (fun s => ?_) f.map_add f.map_smul
  obtain ⟨C, hC, he⟩ := isClosed_induced_iff.1 hclosed
  have hsub : locallyClosedConstantSupport k (f s) ⊆
      locallyClosedConstantSupport k (locallyClosedConstantToFunction k hB U s) ∩ C := by
    intro x hx
    obtain ⟨hxA, hxU, hn⟩ := hx
    let y : B := ⟨x, hAB hxA⟩
    have hy : y ∈ (Subtype.val : B → X) ⁻¹' A := hxA
    exact ⟨⟨hAB hxA, hxU, hn⟩,
      show y ∈ (Subtype.val : B → X) ⁻¹' C from he.symm ▸ hy⟩
  rintro x ⟨hx, hxU⟩
  have hc := closure_mono hsub hx
  have hxB := locallyClosedConstantToFunction_supported k hB U s
    ⟨closure_mono Set.inter_subset_left hc, hxU⟩
  have hxC : x ∈ C := hC.closure_eq ▸ closure_mono Set.inter_subset_right hc
  exact show (⟨x, hxB⟩ : B) ∈ (Subtype.val : B → X) ⁻¹' A from
    he ▸ (show (⟨x, hxB⟩ : B) ∈ (Subtype.val : B → X) ⁻¹' C from hxC)

/-- Restrict sections to a locally closed subset that is closed in the larger subset. -/
def locallyClosedConstantRestrict (hA : IsLocallyClosed A) (hB : IsLocallyClosed B)
    (hAB : A ⊆ B) (hclosed : IsClosed ((Subtype.val : B → X) ⁻¹' A)) :
    locallyClosedConstant k B hB ⟶ locallyClosedConstant k A hA :=
  ObjectProperty.homMk
    { app := fun U => ModuleCat.ofHom (restrictSections k hA hB hAB hclosed U.unop)
      naturality := by
        intro U V i
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro s
        apply locallyClosedConstantToFunction_injective k hA V.unop
        apply LocallyConstant.ext
        intro x
        rfl }

/-- Restriction takes the value of the original function at each point of the smaller subset. -/
theorem locallyClosedConstantRestrict_app_apply (hA : IsLocallyClosed A) (hB : IsLocallyClosed B)
    (hAB : A ⊆ B) (hclosed : IsClosed ((Subtype.val : B → X) ⁻¹' A)) (U : Opens X)
    (s : (locallyClosedConstant k B hB).presheaf.obj (op U)) (x : D[A, U]) :
    locallyClosedConstantToFunction k hA U
      ((locallyClosedConstantRestrict k hA hB hAB hclosed).hom.app (op U) s) x =
      locallyClosedConstantToFunction k hB U s ⟨⟨x.val.val, hAB x.val.property⟩, x.property⟩ :=
  rfl

/-- Restriction between nested closed order-connected subsets of the real line is invertible
on any order-connected open that meets the smaller subset. -/
theorem isIso_locallyClosedConstantRestrict_app_of_closed {A B : Set realLine}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : A ⊆ B)
    (hcA : A.OrdConnected) (hcB : B.OrdConnected) (U : Opens realLine)
    (hU : (U : Set ℝ).OrdConnected) (hne : (A ∩ (U : Set ℝ)).Nonempty) :
    IsIso ((locallyClosedConstantRestrict k hA.isLocallyClosed hB.isLocallyClosed hAB
      (hA.preimage continuous_subtype_val)).hom.app (op U)) := by
  have hrel : IsClosed ((Subtype.val : B → realLine) ⁻¹' A) :=
    hA.preimage continuous_subtype_val
  let r := (locallyClosedConstantRestrict k hA.isLocallyClosed hB.isLocallyClosed hAB
    hrel).hom.app (op U)
  obtain ⟨x, hxA, hxU⟩ := hne
  let xA : D[A, U] := ⟨⟨x, hxA⟩, hxU⟩
  let xB : D[B, U] := ⟨⟨x, hAB hxA⟩, hxU⟩
  have connected {I : Set realLine} (hc : I.OrdConnected) : PreconnectedSpace D[I, U] := by
    have hr : (fun y : D[I, U] => y.val.val) '' Set.univ = I ∩ (U : Set ℝ) := by
      ext y
      constructor
      · rintro ⟨z, -, rfl⟩
        exact ⟨z.val.property, z.property⟩
      · rintro ⟨hyI, hyU⟩
        exact ⟨⟨⟨y, hyI⟩, hyU⟩, Set.mem_univ _, rfl⟩
    apply preconnectedSpace_iff_univ.mpr
    apply (isInducing_domainVal I U).isPreconnected_image.mp
    rw [hr]
    exact (hc.inter hU).isPreconnected
  let := connected hcA
  let := connected hcB
  have atPoint (s : (locallyClosedConstant k B hB.isLocallyClosed).presheaf.obj (op U)) :
      locallyClosedConstantToFunction k hA.isLocallyClosed U (r s) xA =
        locallyClosedConstantToFunction k hB.isLocallyClosed U s xB :=
    locallyClosedConstantRestrict_app_apply k _ _ hAB hrel U s xA
  apply (ConcreteCategory.isIso_iff_bijective r).mpr
  constructor
  · intro s t hst
    apply locallyClosedConstantToFunction_injective k hB.isLocallyClosed U
    ext y
    calc
      _ = locallyClosedConstantToFunction k hB.isLocallyClosed U s xB :=
        LocallyConstant.apply_eq_of_preconnectedSpace _ y xB
      _ = locallyClosedConstantToFunction k hB.isLocallyClosed U t xB := by
        rw [← atPoint s, ← atPoint t, hst]
      _ = _ := LocallyConstant.apply_eq_of_preconnectedSpace _ xB y
  · intro s
    let c := LocallyConstant.const (D[B, U]) (locallyClosedConstantToFunction k
      hA.isLocallyClosed U s xA)
    have hc : locallyClosedConstantSupport k c ⊆ B := fun _ hc => hc.1
    have hs : closure (locallyClosedConstantSupport k c) ∩ (U : Set ℝ) ⊆ B :=
      fun _ hz => hB.closure_eq ▸ closure_mono hc hz.1
    refine ⟨locallyClosedConstantSection k hB.isLocallyClosed U c hs, ?_⟩
    apply locallyClosedConstantToFunction_injective k hA.isLocallyClosed U
    apply LocallyConstant.ext
    intro y
    rw [LocallyConstant.apply_eq_of_preconnectedSpace _ y xA, atPoint,
      locallyClosedConstantToFunction_section]
    exact LocallyConstant.apply_eq_of_preconnectedSpace _ xA y

private def extendValue {U : Opens X} (f : LocallyConstant D[A, U] k) (x : D[B, U]) : k := by
  classical
  exact if h : x.val.val ∈ A then f ⟨⟨x.val.val, h⟩, x.property⟩ else 0

private theorem extendValue_eq_zero_of_notMem_support {U : Opens X}
    (f : LocallyConstant D[A, U] k) (x : D[B, U])
    (hx : x.val.val ∉ locallyClosedConstantSupport k f) : extendValue k f x = 0 := by
  classical
  by_cases hxA : x.val.val ∈ A
  · refine (dite_eq_left hxA).trans ?_
    by_contra h
    exact hx ⟨hxA, x.property, h⟩
  · exact dite_eq_right hxA

private def extendLocallyConstant (hopen : IsOpen ((Subtype.val : B → X) ⁻¹' A))
    {U : Opens X} (f : LocallyConstant D[A, U] k)
    (hf : closure (locallyClosedConstantSupport k f) ∩ (U : Set X) ⊆ A) :
    LocallyConstant D[B, U] k := by
  classical
  refine ⟨extendValue k f, (IsLocallyConstant.iff_exists_open _).2 fun x => ?_⟩
  by_cases hx : x.val.val ∈ A
  · let x' : D[A, U] := ⟨⟨x.val.val, hx⟩, x.property⟩
    obtain ⟨V, hV, hxV, hconst⟩ := f.isLocallyConstant.exists_open x'
    obtain ⟨W, hW, hWV⟩ := (isInducing_domainVal A U).isOpen_iff.1 hV
    let N : Set D[B, U] :=
      (fun y => y.val.val) ⁻¹' W ∩ (fun y => y.val) ⁻¹' ((Subtype.val : B → X) ⁻¹' A)
    have hxW : x.val.val ∈ W := show x' ∈ _ from hWV.symm ▸ hxV
    refine ⟨N, (hW.preimage (isInducing_domainVal B U).continuous).inter
      (hopen.preimage continuous_subtype_val), ⟨hxW, hx⟩, fun y hy => ?_⟩
    have hyA : y.val.val ∈ A := hy.2
    let y' : D[A, U] := ⟨⟨y.val.val, hyA⟩, y.property⟩
    have hyV : y' ∈ V := hWV ▸ (show y' ∈ _ from hy.1)
    have he := hconst y' hyV
    change f y' = f x' at he
    simp only [extendValue, dite_eq_left hx, dite_eq_left hyA]
    exact he
  · let S := locallyClosedConstantSupport k f
    let N : Set D[B, U] := (fun y => y.val.val) ⁻¹' (closure S)ᶜ
    have hxN : x ∈ N := fun h => hx (hf ⟨h, x.property⟩)
    refine ⟨N, isClosed_closure.isOpen_compl.preimage
      (isInducing_domainVal B U).continuous, hxN, fun y hy => ?_⟩
    have hz := extendValue_eq_zero_of_notMem_support k f y
      (fun h => hy (subset_closure h))
    exact hz.trans (show extendValue k f x = 0 from dite_eq_right hx).symm

private theorem support_extendLocallyConstant (hAB : A ⊆ B)
    (hopen : IsOpen ((Subtype.val : B → X) ⁻¹' A)) {U : Opens X}
    (f : LocallyConstant D[A, U] k)
    (hf : closure (locallyClosedConstantSupport k f) ∩ (U : Set X) ⊆ A) :
    locallyClosedConstantSupport k (extendLocallyConstant k hopen f hf) =
      locallyClosedConstantSupport k f := by
  classical
  ext x
  constructor
  · rintro ⟨hxB, hxU, hn⟩
    change extendValue k f (⟨⟨x, hxB⟩, hxU⟩ : D[B, U]) ≠ 0 at hn
    by_cases hxA : x ∈ A
    · exact ⟨hxA, hxU, fun hz => hn ((dite_eq_left hxA).trans hz)⟩
    · exact (hn (dite_eq_right hxA)).elim
  · rintro ⟨hxA, hxU, hn⟩
    refine ⟨hAB hxA, hxU, ?_⟩
    change extendValue k f (⟨⟨x, hAB hxA⟩, hxU⟩ : D[B, U]) ≠ 0
    exact fun hz => hn ((dite_eq_left hxA).symm.trans hz)

private def extendSections (hA : IsLocallyClosed A) (hB : IsLocallyClosed B) (hAB : A ⊆ B)
    (hopen : IsOpen ((Subtype.val : B → X) ⁻¹' A)) (U : Opens X) :
    (locallyClosedConstant k A hA).presheaf.obj (op U) →ₗ[k]
      (locallyClosedConstant k B hB).presheaf.obj (op U) := by
  classical
  let F := locallyClosedConstantToFunction k hA U
  let f := fun s => extendLocallyConstant k hopen (F s)
    (locallyClosedConstantToFunction_supported k hA U s)
  refine liftSectionMap k U f (fun s => ?_) (fun s t => ?_) (fun a s => ?_)
  · change closure (locallyClosedConstantSupport k (extendLocallyConstant k hopen (F s) _)) ∩
      (U : Set X) ⊆ B
    rw [support_extendLocallyConstant k hAB]
    exact (locallyClosedConstantToFunction_supported k hA U s).trans hAB
  · ext x
    change extendValue k (F (s + t)) x = extendValue k (F s) x + extendValue k (F t) x
    by_cases hx : x.val.val ∈ A <;> simp [extendValue, hx, F.map_add]
  · ext x
    change extendValue k (F (a • s)) x = a • extendValue k (F s) x
    by_cases hx : x.val.val ∈ A <;> simp [extendValue, hx, F.map_smul]

/-- Extend sections by zero from a locally closed subset that is open in the larger subset. -/
def locallyClosedConstantExtend (hA : IsLocallyClosed A) (hB : IsLocallyClosed B)
    (hAB : A ⊆ B) (hopen : IsOpen ((Subtype.val : B → X) ⁻¹' A)) :
    locallyClosedConstant k A hA ⟶ locallyClosedConstant k B hB :=
  ObjectProperty.homMk
    { app := fun U => ModuleCat.ofHom (extendSections k hA hB hAB hopen U.unop)
      naturality := by
        intro U V i
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro s
        apply locallyClosedConstantToFunction_injective k hB V.unop
        apply LocallyConstant.ext
        intro x
        rfl }

/-- Extension by zero preserves values in the smaller subset and has value zero elsewhere. -/
theorem locallyClosedConstantExtend_app_apply (hA : IsLocallyClosed A) (hB : IsLocallyClosed B)
    (hAB : A ⊆ B) (hopen : IsOpen ((Subtype.val : B → X) ⁻¹' A)) (U : Opens X)
    (s : (locallyClosedConstant k A hA).presheaf.obj (op U)) (x : D[B, U])
    [Decidable (x.val.val ∈ A)] :
    locallyClosedConstantToFunction k hB U
        ((locallyClosedConstantExtend k hA hB hAB hopen).hom.app (op U) s) x =
      if h : x.val.val ∈ A then
        locallyClosedConstantToFunction k hA U s ⟨⟨x.val.val, h⟩, x.property⟩ else 0 := by
  change extendValue k (locallyClosedConstantToFunction k hA U s) x = _
  by_cases hx : x.val.val ∈ A <;> simp [extendValue, hx]

end TDA.Sheaf
