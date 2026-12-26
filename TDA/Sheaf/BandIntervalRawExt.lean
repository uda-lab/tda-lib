import TDA.Sheaf.BandMatchingLowerBound
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear

/-!
# Extension groups of real interval sheaves

The point-to-cell resolution computes the first extension group on any common
stratification. The vertex coordinates correspond to common strata and the
arrow coordinates to arrows from a source point to a target cell.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian DerivedCategory
open TDA.Persistence TDA.Sheaf.AlternatingDiagram TDA.Sheaf.RealConstructible
open TDA.Sheaf.RealStratification

namespace TDA.Sheaf.BandConvolution

variable {k : Type} [Field k]

section Resolution

variable {n : ℕ} {o : Fin n → Bool}
variable {I : Type} [Fintype I] (σ : I → Fin (n + 1)) (V : I → ModuleCat.{0} k)

/-- Maps from a sum of path tensors are determined by the maps on the identity slots. -/
private def sumTensorHom (N : Diagram k o) :
    (sumTensor (o := o) σ V ⟶ N) ≃ₗ[k] (∀ i, V i ⟶ N.obj (vtx o (σ i))) where
  toFun f i := sumSlot σ V i (𝟙 _) ≫ f.app _
  invFun := sumTensorDesc σ V N
  left_inv f := by
    apply NatTrans.ext
    funext t
    apply sumTensor_hom_ext σ V
    intro i a
    rw [sumSlot_sumTensorDesc_app, Category.assoc, ← f.naturality a, ← Category.assoc,
      sumSlot_map, Category.id_comp]
  right_inv f := by
    funext i
    change sumSlot σ V i (𝟙 _) ≫ (sumTensorDesc σ V N f).app _ = f i
    rw [sumSlot_sumTensorDesc_app, N.map_id, Category.comp_id]
  map_add' f g := by
    funext i
    simp
  map_smul' c f := by
    funext i
    simp

variable [HasExt.{0} (Diagram k o)]

private def resolutionPrecomp (M N : Diagram k o) :
    (resolutionMiddle M ⟶ N) →ₗ[k] (resolutionLeft M ⟶ N) :=
  (CategoryTheory.Linear.leftComp k N) (resolutionDifferential M)

private def resolutionConnect (M N : Diagram k o) :
    (resolutionLeft M ⟶ N) →ₗ[k] Ext M N 1 :=
  (Ext.precompOfLinear (resolution_shortExact M).extClass k N (add_zero 1)).comp
    (Ext.linearEquiv₀ (R := k)).symm.toLinearMap

private theorem resolution_exact (M N : Diagram k o) :
    Function.Exact (resolutionPrecomp M N) (resolutionConnect M N) := by
  intro f
  change (resolution_shortExact M).extClass.comp (Ext.mk₀ f) (add_zero 1) = 0 ↔
    ∃ g, resolutionDifferential M ≫ g = f
  constructor
  · intro h
    obtain ⟨g, hg⟩ := Ext.contravariant_sequence_exact₁ (resolution_shortExact M) N
      (add_zero 1) (x₁ := Ext.mk₀ f) h
    change Ext (resolutionMiddle M) N 0 at g
    have hg' : (Ext.mk₀ (resolutionDifferential M)).comp g (zero_add 0) = Ext.mk₀ f := hg
    refine ⟨Ext.linearEquiv₀ (R := k) g, Ext.mk₀_bijective _ _ |>.injective ?_⟩
    rw [← Ext.mk₀_comp_mk₀, Ext.mk₀_linearEquiv₀_apply]
    exact hg'
  · rintro ⟨g, rfl⟩
    change (resolution M).X₂ ⟶ N at g
    change (resolution_shortExact M).extClass.comp (Ext.mk₀ ((resolution M).f ≫ g)) _ = 0
    rw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero,
      ShortComplex.ShortExact.extClass_comp, Ext.zero_comp]

private theorem resolutionConnect_surjective (M N : Diagram k o) :
    Function.Surjective (resolutionConnect M N) := by
  intro x
  have : Projective (resolution M).X₂ := projective_resolutionMiddle M
  obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ (resolution_shortExact M) N x
    (Ext.eq_zero_of_projective (n := 0) _) (add_zero 1)
  change Ext (resolutionLeft M) N 0 at y
  refine ⟨Ext.linearEquiv₀ (R := k) y, ?_⟩
  exact (congrArg ((resolution_shortExact M).extClass.comp · (add_zero 1))
    (Ext.mk₀_linearEquiv₀_apply (R := k) y)).trans hy

private def resolutionKernelEquiv (M N : Diagram k o) :
    (M ⟶ N) ≃ₗ[k] LinearMap.ker (resolutionPrecomp M N) := by
  let f : (M ⟶ N) →ₗ[k] (resolutionMiddle M ⟶ N) :=
    (CategoryTheory.Linear.leftComp k N) (resolutionAugmentation M)
  have hf : Function.Injective f := by
    have : Epi (resolutionAugmentation M) := (resolution_shortExact M).epi_g
    intro a b h
    exact (cancel_epi (resolutionAugmentation M)).mp h
  have hr : LinearMap.range f = LinearMap.ker (resolutionPrecomp M N) := by
    ext a
    change (∃ g, resolutionAugmentation M ≫ g = a) ↔ resolutionDifferential M ≫ a = 0
    constructor
    · rintro ⟨g, rfl⟩
      rw [← Category.assoc, resolutionDifferential_comp_augmentation, zero_comp]
    · intro h
      obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₂ (resolution_shortExact M) N
        (x₂ := Ext.mk₀ a) (by
          change (Ext.mk₀ (resolutionDifferential M)).comp (Ext.mk₀ a) _ = 0
          simp [h])
      change Ext M N 0 at y
      have hy' : (Ext.mk₀ (resolutionAugmentation M)).comp y (zero_add 0) = Ext.mk₀ a := hy
      refine ⟨Ext.linearEquiv₀ (R := k) y, Ext.mk₀_bijective _ _ |>.injective ?_⟩
      rw [← Ext.mk₀_comp_mk₀, Ext.mk₀_linearEquiv₀_apply]
      exact hy'
  exact (LinearEquiv.ofInjective f hf).trans (LinearEquiv.ofEq _ _ hr)

end Resolution

section Coordinates

variable {m : ℕ}

local notation "Vertex" => Fin (2 * m + 1)
local notation "JDiagram[" J "]" => interval (k := k) (orient m) J

/-- The vertices supported by both interval diagrams. -/
abbrev intervalCommonVertices (J K : FiniteInterval (2 * m + 1)) :=
  {v : Vertex // J.alive v ∧ K.alive v}

/-- The arrows whose source lies in the first interval and target in the second. -/
abbrev intervalExtArrows (J K : FiniteInterval (2 * m + 1)) :=
  {e : Edge (orient m) // J.alive e.1.1 ∧ K.alive e.1.2}

private def fiberHomScalar {J K : FiniteInterval (2 * m + 1)} {v w : Vertex}
    (f : JDiagram[J].obj (vtx (orient m) v) ⟶ JDiagram[K].obj (vtx (orient m) w)) : k :=
  ival (f (unitVec J v))

private theorem fiberHomScalar_add {J K : FiniteInterval (2 * m + 1)} {v w : Vertex}
    (f g : JDiagram[J].obj (vtx (orient m) v) ⟶ JDiagram[K].obj (vtx (orient m) w)) :
    fiberHomScalar (f + g) = fiberHomScalar f + fiberHomScalar g := rfl

private theorem fiberHomScalar_smul {J K : FiniteInterval (2 * m + 1)} {v w : Vertex}
    (c : k) (f : JDiagram[J].obj (vtx (orient m) v) ⟶ JDiagram[K].obj (vtx (orient m) w)) :
    fiberHomScalar (c • f) = c * fiberHomScalar f := rfl

private theorem fiberHom_eq_smul_unit {J : FiniteInterval (2 * m + 1)} {v : Vertex}
    (hv : J.alive v) (x : JDiagram[J].obj (vtx (orient m) v)) :
    x = ival x • unitVec J v :=
  ival_injective (by simp [ival_unitVec, hv])

private def scalarFiberHom (J K : FiniteInterval (2 * m + 1)) {v w : Vertex} (c : k) :
    JDiagram[J].obj (vtx (orient m) v) ⟶ JDiagram[K].obj (vtx (orient m) w) :=
  ModuleCat.ofHom
    { toFun := fun x => (c * ival x) • unitVec K w
      map_add' := fun x y => ival_injective (show
        (c * (ival x + ival y)) * ival (unitVec (o := orient m) K w) =
          (c * ival x) * ival (unitVec (o := orient m) K w) +
          (c * ival y) * ival (unitVec (o := orient m) K w) by ring)
      map_smul' := fun r x => ival_injective (show
        (c * (r * ival x)) * ival (unitVec (o := orient m) K w) =
          r * ((c * ival x) * ival (unitVec (o := orient m) K w)) by ring) }

private theorem scalarFiberHom_apply_scalar {J K : FiniteInterval (2 * m + 1)} {v w : Vertex}
    (hv : J.alive v) (hw : K.alive w) (c : k) :
    fiberHomScalar (scalarFiberHom J K c :
      JDiagram[J].obj (vtx (orient m) v) ⟶ JDiagram[K].obj (vtx (orient m) w)) = c := by
  change (c * ival (unitVec (o := orient m) J v)) * ival (unitVec (o := orient m) K w) = c
  simp [ival_unitVec, hv, hw]

private def scalarCoordinates {I : Type} (s t : I → Fin (2 * m + 1))
    (J K : FiniteInterval (2 * m + 1)) :
    (∀ i, JDiagram[J].obj (vtx (orient m) (s i)) ⟶
      JDiagram[K].obj (vtx (orient m) (t i))) ≃ₗ[k]
      ({i : I // J.alive (s i) ∧ K.alive (t i)} → k) where
  toFun f i := fiberHomScalar (f i)
  invFun c i := if h : J.alive (s i) ∧ K.alive (t i) then scalarFiberHom J K (c ⟨i, h⟩) else 0
  left_inv f := by
    funext i
    change (if h : J.alive (s i) ∧ K.alive (t i)
      then scalarFiberHom J K (fiberHomScalar (f i)) else 0) = f i
    split
    · rename_i h
      ext x : 2
      change (fiberHomScalar (f i) * ival x) • unitVec K (t i) = f i x
      conv_rhs => rw [fiberHom_eq_smul_unit h.1 x, map_smul, fiberHom_eq_smul_unit h.2
        (f i (unitVec J (s i)))]
      rw [smul_smul]
      exact congrArg (fun z : k => z • unitVec K (t i)) (mul_comm _ _)
    · rename_i h
      ext x : 2
      change 0 = f i x
      by_cases hs : J.alive (s i)
      · exact ival_injective
          (by simpa using (ival_eq_zero (fun ht => h ⟨hs, ht⟩) (f i x)).symm)
      · have hx : x = 0 := ival_injective (by simpa using ival_eq_zero hs x)
        rw [hx, map_zero]
  right_inv c := by
    funext i
    change fiberHomScalar (if h : J.alive (s i) ∧ K.alive (t i)
      then scalarFiberHom J K (v := s i) (w := t i) (c ⟨i, h⟩) else 0) = c i
    rw [dite_eq_left i.property]
    exact scalarFiberHom_apply_scalar i.property.1 i.property.2 (c i)
  map_add' f g := by
    funext i
    exact fiberHomScalar_add (f i) (g i)
  map_smul' c f := by
    funext i
    exact fiberHomScalar_smul c (f i)

private def vertexCoordinates (J K : FiniteInterval (2 * m + 1)) :
    (resolutionMiddle JDiagram[J] ⟶ JDiagram[K]) ≃ₗ[k] (intervalCommonVertices J K → k) :=
  (sumTensorHom id _ _).trans
    (scalarCoordinates id id J K)

private def arrowCoordinates (J K : FiniteInterval (2 * m + 1)) :
    (resolutionLeft JDiagram[J] ⟶ JDiagram[K]) ≃ₗ[k] (intervalExtArrows J K → k) :=
  (sumTensorHom (fun e : Edge (orient m) => e.1.2) _ _).trans
    (scalarCoordinates (fun e : Edge (orient m) => e.1.1) (fun e => e.1.2) J K)

variable (k) in
/-- The point-to-cell coboundary on an endpoint refinement. A vertex coordinate is
read as zero when that vertex is outside the common support. -/
def intervalExtDifferential (J K : FiniteInterval (2 * m + 1)) :
    (intervalCommonVertices J K → k) →ₗ[k] (intervalExtArrows J K → k) :=
  (arrowCoordinates J K).toLinearMap.comp
    ((CategoryTheory.Linear.leftComp k JDiagram[K] (resolutionDifferential JDiagram[J])).comp
      (vertexCoordinates J K).symm.toLinearMap)

private theorem vertexCoordinate_zeroExtended (J K : FiniteInterval (2 * m + 1))
    (c : intervalCommonVertices J K → k) (v : Vertex) :
    fiberHomScalar (middleSlot JDiagram[J] v (𝟙 _) ≫
      ((vertexCoordinates J K).symm c).app _) =
      if h : J.alive v ∧ K.alive v then c ⟨v, h⟩ else 0 := by
  split
  · rename_i h
    exact congrFun ((vertexCoordinates J K).apply_symm_apply c) ⟨v, h⟩
  · rename_i h
    by_cases hv : J.alive v
    · exact ival_eq_zero (fun hk => h ⟨hv, hk⟩) _
    · have hu : unitVec (k := k) (o := orient m) J v = 0 :=
        ival_injective (by simp [ival_unitVec, hv])
      simp [fiberHomScalar, hu]

private theorem intervalMap_val {J : FiniteInterval (2 * m + 1)} {v w : Vertex}
    (a : Arrow (orient m) v w) (x : JDiagram[J].obj (vtx (orient m) v)) :
    ival (JDiagram[J].map (gen a) x) = if J.alive v ∧ J.alive w then ival x else 0 := by
  simpa only [arr_of_arrow _ a, a, true_and] using arr_interval_val J v w x

variable (k) in
/-- On an eligible arrow the differential is the source coordinate minus the target coordinate,
with absent coordinates set to zero. -/
theorem intervalExtDifferential_apply (J K : FiniteInterval (2 * m + 1))
    (c : intervalCommonVertices J K → k) (e : intervalExtArrows J K) :
    intervalExtDifferential k J K c e =
      (if h : J.alive e.1.1.1 ∧ K.alive e.1.1.1 then c ⟨_, h⟩ else 0) -
        (if h : J.alive e.1.1.2 ∧ K.alive e.1.1.2 then c ⟨_, h⟩ else 0) := by
  let v := e.1.1.1
  let w := e.1.1.2
  let g := (vertexCoordinates J K).symm c
  let a := gen e.1.2
  have hslot := middleSlot_map JDiagram[J] v (𝟙 _) a
  rw [Category.id_comp] at hslot
  change fiberHomScalar (leftSlot JDiagram[J] e.1 (𝟙 _) ≫
    ((resolutionDifferential JDiagram[J]) ≫ g).app _) = _
  rw [NatTrans.comp_app, ← Category.assoc, leftSlot_resolutionDifferential_app,
    Category.comp_id, Preadditive.sub_comp, Category.assoc, ← hslot,
    Category.assoc, g.naturality a, ← Category.assoc]
  change ival (JDiagram[K].map a ((middleSlot JDiagram[J] v (𝟙 _) ≫ g.app _)
      (unitVec J v))) -
    ival ((middleSlot JDiagram[J] w (𝟙 _) ≫ g.app _)
      (JDiagram[J].map a (unitVec J v))) = _
  have hv : J.alive v := e.2.1
  have hw : K.alive w := e.2.2
  have hleft := vertexCoordinate_zeroExtended J K c v
  have hright := vertexCoordinate_zeroExtended J K c w
  unfold fiberHomScalar at hleft hright
  congr 1
  · rw [intervalMap_val e.1.2, hleft]
    by_cases h : K.alive v <;> simp [v, w, hv, hw, h]
  · by_cases h : J.alive w
    · have heq : JDiagram[J].map a (unitVec J v) = unitVec J w :=
        ival_injective (by
          rw [intervalMap_val e.1.2, ite_eq_left (show J.alive v ∧ J.alive w from
            ⟨hv, h⟩), ival_unitVec, ival_unitVec, ite_eq_left hv, ite_eq_left h])
      rw [heq, hright]
    · have heq : JDiagram[J].map a (unitVec J v) = 0 :=
        ival_injective (by
          rw [intervalMap_val e.1.2, ite_eq_right (show ¬ (J.alive v ∧ J.alive w) from
            fun hab => h hab.2), ival_zero])
      rw [heq, map_zero, ival_zero]
      split
      · rename_i h'
        exact (h h'.1).elim
      · rfl

end Coordinates


section IntervalExt

variable {m : ℕ} {p : Fin m → ℝ}

local notation "Sh" => TopologicalSheaf (ModuleCat k) realLine
local notation "D[" J "]" => interval (k := k) (orient m) J
local notation "ISh[" hp "," J "]" => Functor.obj (TopologicalSheaf.asTarget (extension k hp)) D[J]

attribute [local instance] hasExt_diagram hasExt_sheaf_realLine

instance realLineSheafLinear : CategoryTheory.Linear k (TopologicalSheaf (ModuleCat.{0} k) realLine) :=
  inferInstanceAs (CategoryTheory.Linear k
    (CategoryTheory.Sheaf (Opens.grothendieckTopology realLine) (ModuleCat.{0} k)))

private theorem extension_map_smul (hp : StrictMono p) {M N : Diagram k (orient m)}
    (f : M ⟶ N) (c : k) : (TopologicalSheaf.asTarget (extension k hp)).map (c • f) = c • (TopologicalSheaf.asTarget (extension k hp)).map f := by
  let E := TopologicalSheaf.asTarget (extension k hp)
  let S := TopologicalSheaf.asSource (sections k p)
  change E.map (c • f) = c • E.map f
  have hfull : E.Full := inferInstanceAs (TopologicalSheaf.asTarget (extension k hp)).Full
  obtain ⟨g, hg⟩ := E.map_surjective (c • E.map f)
  rw [← hg]
  congr 1
  let e : 𝟭 (Diagram k (orient m)) ≅ E ⋙ S := (extensionSectionsIso k hp).symm
  have hf : f ≫ e.hom.app N = e.hom.app M ≫ S.map (E.map f) := e.hom.naturality f
  have hg' : g ≫ e.hom.app N = e.hom.app M ≫ S.map (E.map g) := e.hom.naturality g
  have hmap : S.map (c • E.map f) = c • S.map (E.map f) := rfl
  apply (cancel_mono (e.hom.app N)).mp
  rw [Linear.smul_comp, hf, hg', hg, hmap, Linear.comp_smul]

private def intervalExtensionLinearEquiv (hp : StrictMono p)
    (M N : Diagram k (orient m)) (i : ℕ) :
    Ext M N i ≃ₗ[k] Ext ((TopologicalSheaf.asTarget (extension k hp)).obj M) ((TopologicalSheaf.asTarget (extension k hp)).obj N) i where
  __ := extensionExtEquiv k hp M N i
  map_smul' c x := by
    change extensionExtEquiv k hp M N i (c • x) = c • extensionExtEquiv k hp M N i x
    simp only [extensionExtEquiv_apply]
    rw [Ext.smul_eq_comp_mk₀ x c, Ext.smul_eq_comp_mk₀ (x.mapExactFunctor (TopologicalSheaf.asTarget (extension k hp))) c,
      Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, extension_map_smul,
      (TopologicalSheaf.asTarget (extension k hp)).map_id]

variable (k) in
/-- The first extension group of two interval sheaves on a common stratification
is the cokernel of the point-to-cell coboundary. -/
def intervalExtOneEquiv (hp : StrictMono p) (J K : FiniteInterval (2 * m + 1)) :
    ((intervalExtArrows J K → k) ⧸ LinearMap.range (intervalExtDifferential k J K)) ≃ₗ[k]
      Ext ISh[hp,J] ISh[hp,K] 1 := by
  let c := (resolutionConnect D[J] D[K]).comp (arrowCoordinates J K).symm.toLinearMap
  have hc : Function.Surjective c :=
    (resolutionConnect_surjective D[J] D[K]).comp (arrowCoordinates J K).symm.surjective
  have hker : LinearMap.range (intervalExtDifferential k J K) = LinearMap.ker c := by
    ext x
    change (∃ y, arrowCoordinates J K ((resolutionPrecomp D[J] D[K])
        ((vertexCoordinates J K).symm y)) = x) ↔
      resolutionConnect D[J] D[K] ((arrowCoordinates J K).symm x) = 0
    rw [resolution_exact]
    change (∃ y, arrowCoordinates J K (resolutionPrecomp D[J] D[K]
        ((vertexCoordinates J K).symm y)) = x) ↔
      ∃ y, resolutionPrecomp D[J] D[K] y = (arrowCoordinates J K).symm x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨(vertexCoordinates J K).symm y, ((arrowCoordinates J K).symm_apply_apply _).symm⟩
    · rintro ⟨y, hy⟩
      refine ⟨vertexCoordinates J K y, ?_⟩
      rw [(vertexCoordinates J K).symm_apply_apply, hy, (arrowCoordinates J K).apply_symm_apply]
  exact (Submodule.quotEquivOfEq _ _ hker).trans
    ((c.quotKerEquivOfSurjective hc).trans (intervalExtensionLinearEquiv hp D[J] D[K] 1))

variable (k) in
/-- The first extension group has dimension equal to the number of arrow coordinates,
minus the number of vertex coordinates, plus the dimension of the sheaf morphism space. -/
theorem finrank_intervalExtOne_add_card (hp : StrictMono p)
    (J K : FiniteInterval (2 * m + 1)) :
    Module.finrank k (Ext ISh[hp,J] ISh[hp,K] 1) + Fintype.card (intervalCommonVertices J K) =
      Fintype.card (intervalExtArrows J K) + Module.finrank k (ISh[hp,J] ⟶ ISh[hp,K]) := by
  let d := intervalExtDifferential k J K
  have hleft := (intervalExtOneEquiv k hp J K).finrank_eq
  change Module.finrank k ((intervalExtArrows J K → k) ⧸ LinearMap.range d) =
    Module.finrank k (Ext ISh[hp,J] ISh[hp,K] 1) at hleft
  have hquot := (LinearMap.range d).finrank_quotient_add_finrank
  have hrank := d.finrank_range_add_finrank_ker
  have hker : Module.finrank k (LinearMap.ker d) =
      Module.finrank k (ISh[hp,J] ⟶ ISh[hp,K]) := by
    let e : (D[J] ⟶ D[K]) ≃ₗ[k] (ISh[hp,J] ⟶ ISh[hp,K]) :=
      { __ := (Functor.FullyFaithful.ofFullyFaithful (TopologicalSheaf.asTarget (extension k hp))).homEquiv
        map_add' := by simp
        map_smul' := fun c f => extension_map_smul hp f c }
    let f : LinearMap.ker (resolutionPrecomp D[J] D[K]) ≃ₗ[k] LinearMap.ker d :=
      (vertexCoordinates J K).ofSubmodules _ _ (by
        ext x
        simp [d, intervalExtDifferential, resolutionPrecomp, LinearMap.mem_ker])
    exact (f.symm.trans ((resolutionKernelEquiv D[J] D[K]).symm.trans e)).finrank_eq
  rw [Module.finrank_pi] at hquot hrank
  omega

end IntervalExt


section Hom

variable {m n : ℕ} {p : Fin m → ℝ} {q : Fin n → ℝ}

local notation "ISh[" hp "," J "]" => Functor.obj (TopologicalSheaf.asTarget (extension k hp)) (interval _ J)

local instance : Linear k (TopCat.Presheaf (ModuleCat.{0} k) realLine) :=
  inferInstanceAs (Linear k ((TopologicalSpace.Opens realLine)ᵒᵖ ⥤ ModuleCat.{0} k))

open Classical in
/-- The dimension of the space of interval sheaf morphisms is one exactly when the
supports meet and their endpoint cuts admit a map. -/
theorem IntervalEndpoints.finrank_intervalSheaf_hom (E F : IntervalEndpoints)
    (hp : StrictMono p) (hq : StrictMono q)
    {J : FiniteInterval (2 * m + 1)} {K : FiniteInterval (2 * n + 1)}
    (hJ : intervalSet p J = E.support) (hK : intervalSet q K = F.support) :
    Module.finrank k (ISh[hp,J] ⟶ ISh[hq,K]) = if E.homAllowed F then 1 else 0 := by
  by_cases h : E.homAllowed F
  · rw [ite_eq_left h]
    let A := ISh[hp,J]
    let B := ISh[hq,K]
    let Fg := TopologicalSheaf.forget (ModuleCat.{0} k) realLine
    have : Fg.Additive := ⟨fun {_ _} _ _ => rfl⟩
    have : Fg.Faithful := TopologicalSheaf.faithful_forget (ModuleCat.{0} k) realLine
    have : Fg.Full := TopCat.Sheaf.forget_full (ModuleCat.{0} k) realLine
    have : Fg.Linear k := ⟨fun _ _ => rfl⟩
    let e : (A ⟶ B) ≃ₗ[k] (A.presheaf ⟶ B.presheaf) :=
      LinearEquiv.ofBijective (Fg.mapLinearMap k) ⟨Fg.map_injective, Fg.map_surjective⟩
    exact e.finrank_eq.trans (E.finrank_hom_of_homAllowed k hp hq F hJ hK h)
  · rw [ite_eq_right h]
    have : Subsingleton (ISh[hp,J] ⟶ ISh[hq,K]) :=
      subsingleton_of_forall_eq 0 (E.hom_eq_zero_of_not_homAllowed k hp hq F hJ hK h)
    exact Module.finrank_zero_of_subsingleton

end Hom

section Graded

local notation "Sh" => TopologicalSheaf (ModuleCat k) realLine
local notation "D⁺" => Plus Sh
local notation "Single" => Plus.singleFunctor Sh

attribute [local instance] hasExt_sheaf_realLine

variable [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) realLine)]

variable (k) in
/-- A morphism between singles in degrees `a` and `b`, with `a - b = i ≥ 0`,
is an `Ext^i` class between the underlying sheaves. -/
def singleHomExtLinearEquiv (X Y : Sh) (a b : ℤ) (i : ℕ) (h : (i : ℤ) = a - b) :
    ((Single a).obj X ⟶ (Single b).obj Y) ≃ₗ[k] Ext X Y i := by
  let S := DerivedCategory.singleFunctors Sh
  let F := shiftFunctor (DerivedCategory Sh) a
  let eX := (S.shiftIso a 0 a (add_zero a)).app X
  let eY := (S.shiftIso a (b - a) b (by omega)).app Y ≪≫
    ((S.shiftIso (i : ℤ) (b - a) 0 (by omega)).app Y).symm
  let f : ((Single a).obj X ⟶ (Single b).obj Y) ≃ₗ[k]
      ((DerivedCategory.singleFunctor Sh a).obj X ⟶
        (DerivedCategory.singleFunctor Sh b).obj Y) :=
    LinearEquiv.ofBijective (Plus.ι.mapLinearMap k)
      ⟨Plus.ι.map_injective, Plus.ι.map_surjective⟩
  let g := LinearEquiv.ofBijective
    (F.mapLinearMap k (X := (DerivedCategory.singleFunctor Sh a).obj X)
      (Y := (DerivedCategory.singleFunctor Sh b).obj Y)) ⟨F.map_injective, F.map_surjective⟩
  exact f.trans (g.trans ((Linear.homCongr k eX eY).trans (Ext.homLinearEquiv (R := k)).symm))

variable {m n : ℕ} {p : Fin m → ℝ} {q : Fin n → ℝ}

open Classical in
/-- In equal cohomological degrees the dimension is given by the interval endpoint cuts. -/
theorem IntervalEndpoints.finrank_gradedInterval_hom_same_degree (E F : IntervalEndpoints)
    (hp : StrictMono p) (hq : StrictMono q)
    (J : GradedInterval m) (K : GradedInterval n) (h : J.degree = K.degree)
    (hJ : intervalSet p J.interval = E.support) (hK : intervalSet q K.interval = F.support) :
    Module.finrank k (J.obj k hp ⟶ K.obj k hq) = if E.homAllowed F then 1 else 0 := by
  let e := singleHomExtLinearEquiv k
    ((TopologicalSheaf.asTarget (extension k hp)).obj (interval _ J.interval))
    ((TopologicalSheaf.asTarget (extension k hq)).obj (interval _ K.interval))
    J.degree K.degree 0 (by omega)
  exact (e.trans (Ext.linearEquiv₀ (R := k))).finrank_eq.trans
    (E.finrank_intervalSheaf_hom F hp hq hJ hK)

variable (k) in
/-- In adjacent cohomological degrees, the arrow and vertex counts compute
the dimension of the derived morphism space. -/
theorem finrank_gradedInterval_hom_adjacent_add_card (hp : StrictMono p)
    (J K : GradedInterval m) (h : J.degree = K.degree + 1) :
    Module.finrank k (J.obj k hp ⟶ K.obj k hp) +
        Fintype.card (intervalCommonVertices J.interval K.interval) =
      Fintype.card (intervalExtArrows J.interval K.interval) +
        Module.finrank k ((TopologicalSheaf.asTarget (extension k hp)).obj (interval _ J.interval) ⟶
          (TopologicalSheaf.asTarget (extension k hp)).obj (interval _ K.interval)) := by
  let e := singleHomExtLinearEquiv k
    ((TopologicalSheaf.asTarget (extension k hp)).obj (interval _ J.interval))
    ((TopologicalSheaf.asTarget (extension k hp)).obj (interval _ K.interval))
    J.degree K.degree 1 (by omega)
  have hrank : Module.finrank k (J.obj k hp ⟶ K.obj k hp) = Module.finrank k
      (Ext ((TopologicalSheaf.asTarget (extension k hp)).obj (interval _ J.interval))
        ((TopologicalSheaf.asTarget (extension k hp)).obj (interval _ K.interval)) 1) := e.finrank_eq
  rw [hrank]
  exact finrank_intervalExtOne_add_card k hp J.interval K.interval

variable (k) in
/-- A map from an interval sheaf in a lower degree to one in a higher degree vanishes. -/
theorem gradedInterval_hom_eq_zero_of_lt_degree (hp : StrictMono p) (hq : StrictMono q)
    (J : GradedInterval m) (K : GradedInterval n) (h : J.degree < K.degree)
    (f : J.obj k hp ⟶ K.obj k hq) : f = 0 := by
  change (Single J.degree).obj _ ⟶ (Single K.degree).obj _ at f
  exact Plus.TStructure.t.zero_of_isLE_of_isGE f J.degree K.degree h inferInstance inferInstance

variable (k) in
/-- A map between interval sheaves vanishes when the source degree exceeds the target
degree by at least two. -/
theorem gradedInterval_hom_eq_zero_of_two_le_degree_sub (hp : StrictMono p) (hq : StrictMono q)
    (J : GradedInterval m) (K : GradedInterval n) (h : 2 ≤ J.degree - K.degree)
    (f : J.obj k hp ⟶ K.obj k hq) : f = 0 := by
  let B := breakpoints p ∪ breakpoints q
  let s := sortedBreakpoints B
  let hs := strictMono_sortedBreakpoints B
  have hps : breakpoints p ⊆ breakpoints s := by
    rw [breakpoints_sortedBreakpoints]
    exact Finset.subset_union_left
  have hqs : breakpoints q ⊆ breakpoints s := by
    rw [breakpoints_sortedBreakpoints]
    exact Finset.subset_union_right
  obtain ⟨X⟩ := nonempty_iso_intervalSheaf_of_intervalSet_eq k hp hs
    (intervalSet_refineInterval hp hs hps J.interval).symm
  obtain ⟨Y⟩ := nonempty_iso_intervalSheaf_of_intervalSet_eq k hq hs
    (intervalSet_refineInterval hq hs hqs K.interval).symm
  let e := (Linear.homCongr k ((Single J.degree).mapIso X) ((Single K.degree).mapIso Y)).trans
    (singleHomExtLinearEquiv k _ _ J.degree K.degree
      (J.degree - K.degree).toNat (Int.toNat_of_nonneg (by omega)))
  exact e.injective ((ext_extension_eq_zero_of_two_le k hs _ _ (by omega) (e f)).trans
    e.map_zero.symm)

end Graded

end TDA.Sheaf.BandConvolution
