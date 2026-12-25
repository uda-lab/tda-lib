import TDA.Sheaf.BandIntervalWindowPull
import TDA.Reeb.Smoothing

/-!
# Derived witnesses from interval window interleavings

For a finite graded interval sum, a common convolution above every bounded-open
threshold places each occurrence in a degree with ordinary window sections.
The degreewise window transformations lift to maps of the convolved sums.
Their two composites agree on windows with the augmentations and are detected
on pairs of summands in the same degree.
-/


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory DerivedCategory Limits Opposite TopologicalSpace
open TDA.Reeb TDA.Persistence
open scoped BigOperators NNReal

namespace TDA.Sheaf.BandConvolution

open RealConstructible RealStratification AlternatingDiagram

variable {k : Type} [Field k] [HasDerivedCategory.{1} (ModuleCat.{0} k)]
  [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) realLine)]

set_option quotPrecheck false in
local notation "Sh" => TopologicalSheaf (ModuleCat.{0} k) realLine
local notation "D⁺" => Plus Sh
local notation "W" => windowCohomology k
local notation "Single" => Plus.singleFunctor Sh

private def pureWindowIso {X : D⁺} {n : ℤ} {F : Sh}
    (e : X ≅ (Single n).obj F) :
    (W n).obj X ≅ windowSections k F :=
  (W n).mapIso e ≪≫ windowCohomologySingleIso k n F

private theorem windowCohomology_map_bijective {X Y : D⁺} {n : ℤ} {F G : Sh}
    (e : X ≅ (Single n).obj F) (i : Y ≅ (Single n).obj G) :
    Function.Bijective ((W n).map : (X ⟶ Y) → _) := by
  let P := pureWindowIso e
  let Q := pureWindowIso i
  have map_eq (f : F ⟶ G) :
      (W n).map (e.hom ≫ (Single n).map f ≫ i.inv) =
        P.hom ≫ Functor.whiskerLeft OpenInterval.toOpensFunctor.op f.hom ≫ Q.inv := by
    have h := windowCohomologySingleIso_naturality k n f
    have h' : (W n).map ((Single n).map f) =
        (windowCohomologySingleIso k n F).hom ≫
          Functor.whiskerLeft OpenInterval.toOpensFunctor.op f.hom ≫
            (windowCohomologySingleIso k n G).inv := by
      apply (cancel_mono (windowCohomologySingleIso k n G).hom).1
      simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using h
    simp only [Functor.map_comp, P, Q, pureWindowIso, Iso.trans_hom, Iso.trans_inv,
      Functor.mapIso_hom, Functor.mapIso_inv, Category.assoc, h']
  have lift (f : X ⟶ Y) : ∃ u : F ⟶ G, f = e.hom ≫ (Single n).map u ≫ i.inv := by
    obtain ⟨u, hu⟩ := (DerivedCategory.singleFunctor Sh n).map_surjective
      (Plus.ι.map (e.inv ≫ f ≫ i.hom))
    have hu' : (Single n).map u = e.inv ≫ f ≫ i.hom := Plus.ι.map_injective hu
    exact ⟨u, by simp [hu']⟩
  constructor
  · intro f g h
    obtain ⟨u, rfl⟩ := lift f
    obtain ⟨v, rfl⟩ := lift g
    rw [map_eq, map_eq] at h
    have h' : Functor.whiskerLeft OpenInterval.toOpensFunctor.op u.hom =
        Functor.whiskerLeft OpenInterval.toOpensFunctor.op v.hom := by
      apply (cancel_mono Q.inv).1
      exact (cancel_epi P.hom).1 h
    have huv : u = v := (windowSectionsHomEquiv k F G).symm.injective (by
      apply NatTrans.ext
      funext U
      exact (windowSectionsHomEquiv_symm_apply k F G u U.unop).trans
        ((NatTrans.congr_app h' U).trans (windowSectionsHomEquiv_symm_apply k F G v U.unop).symm))
    rw [huv]
  · intro f
    let a := P.inv ≫ f ≫ Q.hom
    let u := windowSectionsHomEquiv k F G a
    refine ⟨e.hom ≫ (Single n).map u ≫ i.inv, ?_⟩
    have he : Functor.whiskerLeft OpenInterval.toOpensFunctor.op u.hom = a := by
      apply NatTrans.ext
      funext U
      exact windowSectionsHomEquiv_apply k F G a U.unop
    rw [map_eq, he]
    simp [a]

omit [HasDerivedCategory.{1} (ModuleCat.{0} k)] [HasDerivedCategory.{1} Sh] in
private theorem isZero_presheaf_of_isZero_obj
    (F : OpenIntervalᵒᵖ ⥤ ModuleCat k) (h : ∀ U, IsZero (F.obj U)) : IsZero F := by
  rw [IsZero.iff_id_eq_zero]
  apply NatTrans.ext
  funext U
  exact (h U).eq_of_src _ _

private structure WindowSplit {I : Type} [Fintype I] (d : I → ℤ) (X : D⁺) where
  summand : I → D⁺
  iso : X ≅ ⨁ summand
  coeff : I → Sh
  single : ∀ i, summand i ≅ (Single (d i)).obj (coeff i)
  isZero : ∀ i n, n ≠ d i → IsZero ((W n).obj (summand i))

private def WindowSplit.ι {I : Type} [Fintype I] {d : I → ℤ} {X : D⁺}
    (a : WindowSplit (k := k) d X) (i : I) : a.summand i ⟶ X :=
  biproduct.ι _ i ≫ a.iso.inv

private def WindowSplit.π {I : Type} [Fintype I] {d : I → ℤ} {X : D⁺}
    (a : WindowSplit (k := k) d X) (i : I) : X ⟶ a.summand i :=
  a.iso.hom ≫ biproduct.π _ i

private theorem WindowSplit.total {I : Type} [Fintype I] {d : I → ℤ} {X : D⁺}
    (a : WindowSplit (k := k) d X) : ∑ i, a.π i ≫ a.ι i = 𝟙 X := by
  calc
    _ = a.iso.hom ≫ (∑ i, biproduct.π a.summand i ≫ biproduct.ι a.summand i) ≫ a.iso.inv := by
      rw [Preadditive.sum_comp, Preadditive.comp_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [WindowSplit.π, WindowSplit.ι, Category.assoc]
    _ = _ := by rw [biproduct.total, Category.id_comp, Iso.hom_inv_id]

private theorem WindowSplit.ι_π_of_ne {I : Type} [Fintype I] {d : I → ℤ} {X : D⁺}
    (A : WindowSplit (k := k) d X) {i j : I} (h : i ≠ j) : A.ι i ≫ A.π j = 0 := by
  classical
  simp [WindowSplit.ι, WindowSplit.π, Category.assoc, h]

private def WindowSplit.map {I : Type} [Fintype I] {d : I → ℤ} {X : D⁺}
    (A : WindowSplit (k := k) d X) (C : D⁺ ⥤ D⁺) [C.Additive]
    (F : I → Sh) (e : ∀ i, C.obj (A.summand i) ≅ (Single (d i)).obj (F i))
    (h : ∀ i n, n ≠ d i → IsZero ((W n).obj (C.obj (A.summand i)))) :
    WindowSplit (k := k) d (C.obj X) where
  summand := C.obj ∘ A.summand
  iso := C.mapIso A.iso ≪≫ C.mapBiproduct A.summand
  coeff := F
  single := e
  isZero := h

private theorem WindowSplit.map_ι {I : Type} [Fintype I] {d : I → ℤ} {X : D⁺}
    (A : WindowSplit (k := k) d X) (C : D⁺ ⥤ D⁺) [C.Additive]
    (F : I → Sh) (e : ∀ i, C.obj (A.summand i) ≅ (Single (d i)).obj (F i))
    (h : ∀ i n, n ≠ d i → IsZero ((W n).obj (C.obj (A.summand i)))) (i : I) :
    (A.map C F e h).ι i = C.map (A.ι i) := by
  simp only [WindowSplit.ι, WindowSplit.map, Iso.trans_inv, Functor.mapIso_inv,
    Functor.mapBiproduct_inv, biproduct.ι_desc_assoc, Functor.map_comp]

private theorem WindowSplit.map_π {I : Type} [Fintype I] {d : I → ℤ} {X : D⁺}
    (A : WindowSplit (k := k) d X) (C : D⁺ ⥤ D⁺) [C.Additive]
    (F : I → Sh) (e : ∀ i, C.obj (A.summand i) ≅ (Single (d i)).obj (F i))
    (h : ∀ i n, n ≠ d i → IsZero ((W n).obj (C.obj (A.summand i)))) (i : I) :
    (A.map C F e h).π i = C.map (A.π i) := by
  change (C.mapIso A.iso ≪≫ C.mapBiproduct A.summand).hom ≫
    biproduct.π (C.obj ∘ A.summand) i = C.map (A.iso.hom ≫ biproduct.π A.summand i)
  rw [Iso.trans_hom, Category.assoc]
  exact (congrArg (C.map A.iso.hom ≫ ·) (Functor.biproductComparison_π C A.summand i)).trans
    (C.map_comp _ _).symm

section Matrix

variable {I J : Type} [Fintype I] [Fintype J] {d : I → ℤ} {e : J → ℤ}
variable {X Y : DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} k) realLine)}
variable (A : WindowSplit (k := k) d X) (B : WindowSplit (k := k) e Y)

private def block (i : I) (j : J) (f : X ⟶ Y) :
    @Quiver.Hom D⁺ _ (A.summand i) (B.summand j) :=
  A.ι i ≫ f ≫ B.π j

private def degreePreserving (f : X ⟶ Y) : Prop :=
  ∀ i j, d i ≠ e j → block A B i j f = 0

private theorem blocks_ext {f g : X ⟶ Y}
    (h : ∀ i j, block A B i j f = block A B i j g) : f = g := by
  have h' : A.iso.inv ≫ f ≫ B.iso.hom = A.iso.inv ≫ g ≫ B.iso.hom := by
    apply biproduct.hom_ext
    intro j
    apply biproduct.hom_ext'
    intro i
    simpa only [block, WindowSplit.ι, WindowSplit.π, Category.assoc] using h i j
  exact (cancel_mono B.iso.hom).1 ((cancel_epi A.iso.inv).1 h')

private theorem window_detects_blocks {f g : X ⟶ Y}
    (hf : degreePreserving A B f) (hg : degreePreserving A B g)
    (h : ∀ n, (W n).map f = (W n).map g) : f = g := by
  apply blocks_ext A B
  intro i j
  by_cases hij : d i = e j
  · have i' : B.summand j ≅ (Single (d i)).obj (B.coeff j) := by
      rw [hij]
      exact B.single j
    apply (windowCohomology_map_bijective (A.single i) i').injective
    simp only [block, Functor.map_comp, h]
  · rw [hf i j hij, hg i j hij]

private theorem window_lifts_blocks (f : ∀ n, (W n).obj X ⟶ (W n).obj Y) :
    ∃ g : X ⟶ Y, degreePreserving A B g ∧ ∀ n, (W n).map g = f n := by
  classical
  let a (i : I) (j : J) (n : ℤ) := (W n).map (A.ι i) ≫ f n ≫ (W n).map (B.π j)
  have lift (i : I) (j : J) (hij : d i = e j) :
      ∃ u : A.summand i ⟶ B.summand j, (W (d i)).map u = a i j (d i) := by
    have i' : B.summand j ≅ (Single (d i)).obj (B.coeff j) := by
      rw [hij]
      exact B.single j
    exact (windowCohomology_map_bijective (A.single i) i').surjective _
  let u (i : I) (j : J) : A.summand i ⟶ B.summand j :=
    if hij : d i = e j then (lift i j hij).choose else 0
  let g := A.iso.hom ≫ biproduct.matrix u ≫ B.iso.inv
  have hg (i j) : block A B i j g = u i j := by
    simp only [g, block, WindowSplit.ι, WindowSplit.π, Category.assoc, Iso.inv_hom_id_assoc]
    exact biproduct.matrix_components u i j
  refine ⟨g, fun i j hij => by simp [hg, u, hij], fun n => ?_⟩
  have hu (i j) : (W n).map (u i j) = a i j n := by
    by_cases hi : n = d i
    · by_cases hj : n = e j
      · subst n
        simpa only [u, dite_eq_left hj] using (lift i j hj).choose_spec
      · exact (B.isZero j n hj).eq_of_tgt _ _
    · exact (A.isZero i n hi).eq_of_src _ _
  have hmap := fun i j => (congrArg ((W n).map) (hg i j)).trans (hu i j)
  have htA : ∑ i, (W n).map (A.π i) ≫ (W n).map (A.ι i) = 𝟙 _ := by
    simp_rw [← Functor.map_comp]
    rw [← Functor.map_sum, A.total, (W n).map_id]
  have htB : ∑ j, (W n).map (B.π j) ≫ (W n).map (B.ι j) = 𝟙 _ := by
    simp_rw [← Functor.map_comp]
    rw [← Functor.map_sum, B.total, (W n).map_id]
  have h' (i j) :
      (W n).map (A.ι i) ≫ (W n).map g ≫ (W n).map (B.π j) =
      (W n).map (A.ι i) ≫ f n ≫ (W n).map (B.π j) := by
    simpa only [block, Functor.map_comp, a] using hmap i j
  have mid (i) : (W n).map (A.ι i) ≫ (W n).map g = (W n).map (A.ι i) ≫ f n := by
    rw [← Category.comp_id ((W n).map (A.ι i) ≫ (W n).map g), ← htB, Preadditive.comp_sum,
      ← Category.comp_id ((W n).map (A.ι i) ≫ f n), ← htB, Preadditive.comp_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Category.assoc, reassoc_of% h' i j]
  rw [← Category.id_comp ((W n).map g), ← htA, Preadditive.sum_comp,
    ← Category.id_comp (f n), ← htA, Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Category.assoc, mid i]

private theorem degreePreserving_comp {K : Type} [Fintype K] {d' : K → ℤ} {Z : D⁺}
    (C : WindowSplit (k := k) d' Z) {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : degreePreserving A B f) (hg : degreePreserving B C g) :
    degreePreserving A C (f ≫ g) := by
  intro i l hil
  have h : block A C i l (f ≫ g) =
      ∑ j, block A B i j f ≫ block B C j l g := by
    calc
      _ = A.ι i ≫ f ≫ (∑ j, B.π j ≫ B.ι j) ≫ g ≫ C.π l := by
        rw [B.total]
        simp only [block, Category.assoc, Category.id_comp]
      _ = _ := by simp only [Preadditive.sum_comp, Preadditive.comp_sum, block, Category.assoc]
  rw [h]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hij : d i = e j
  · simp only [hg j l (hij ▸ hil), comp_zero]
  · simp only [hf i j hij, zero_comp]

private theorem degreePreserving_map (D : D⁺ ⥤ D⁺) [D.Additive]
    (F : I → Sh) (eF : ∀ i, D.obj (A.summand i) ≅ (Single (d i)).obj (F i))
    (hF : ∀ i n, n ≠ d i → IsZero ((W n).obj (D.obj (A.summand i))))
    (G : J → Sh) (eG : ∀ j, D.obj (B.summand j) ≅ (Single (e j)).obj (G j))
    (hG : ∀ j n, n ≠ e j → IsZero ((W n).obj (D.obj (B.summand j))))
    {f : X ⟶ Y} (hf : degreePreserving A B f) :
    degreePreserving (A.map D F eF hF) (B.map D G eG hG) (D.map f) := by
  intro i j hij
  simp only [block, WindowSplit.map_ι, WindowSplit.map_π, ← Functor.map_comp]
  rw [show A.ι i ≫ f ≫ B.π j = 0 from hf i j hij, Functor.map_zero]

end Matrix

section IntervalSplits

private structure StableSummand (d : ℤ) (X : D⁺) where
  m : ℕ
  p : Fin m → ℝ
  hp : StrictMono p
  interval : FiniteInterval (2 * m + 1)
  endpoints : IntervalEndpoints
  stable : endpoints.hasDegreeOneOutput = false
  support_eq : intervalSet p interval = endpoints.support
  iso : X ≅ (GradedInterval.mk interval d).obj k hp

private def StableSummand.coeff {d : ℤ} {X : D⁺} (S : StableSummand d X) : Sh :=
  (extension k S.hp).obj (AlternatingDiagram.interval _ S.interval)

private def StableSummand.single {d : ℤ} {X : D⁺} (S : StableSummand d X) :
    X ≅ (Single d).obj S.coeff :=
  S.iso

variable [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) pt)]

private theorem StableSummand.isZero {d : ℤ} {X : D⁺} (S : StableSummand d X)
    (n : ℤ) (hn : n ≠ d) : IsZero ((W n).obj X) := by
  apply isZero_presheaf_of_isZero_obj
  intro U
  exact (isZero_windowCohomology_gradedInterval S.hp _ S.endpoints S.support_eq S.stable
    U.unop hn).of_iso (((W n).mapIso S.iso).app U)

variable [∀ a : ℝ, HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (D a))]
  [∀ u v : ℝ, HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Set.Icc u v)))]

private def StableSummand.convolve {d : ℤ} {X : D⁺} (S : StableSummand d X)
    {r : ℝ} (hr : 0 ≤ r) : StableSummand d ((T k r).obj X) := by
  let B := bandBreakpoints S.p r
  have h := exists_iso_convolved_endpoints (k := k) S.hp S.interval d hr
    S.endpoints S.stable S.support_eq
  refine ⟨B.card, sortedBreakpoints B, strictMono_sortedBreakpoints B, h.choose,
    S.endpoints.convolved r hr, ?_, h.choose_spec.1,
    (T k r).mapIso S.iso ≪≫ h.choose_spec.2.some⟩
  have stable (E : IntervalEndpoints) (hE : E.hasDegreeOneOutput = false) :
      (E.convolved r hr).hasDegreeOneOutput = false := by
    cases E <;> exact hE
  exact stable _ S.stable

private def WindowSplit.ofStableSummands {I : Type} [Fintype I] {d : I → ℤ} {X : D⁺}
    {F : I → D⁺} (e : X ≅ ⨁ F) (S : ∀ i, StableSummand (d i) (F i)) :
    WindowSplit (k := k) d X where
  summand := F
  iso := e
  coeff i := (S i).coeff
  single i := (S i).single
  isZero i := (S i).isZero

private def WindowSplit.convolve {I : Type} [Fintype I] {d : I → ℤ} {X : D⁺}
    (A : WindowSplit (k := k) d X) (S : ∀ i, StableSummand (d i) (A.summand i))
    {r : ℝ} (hr : 0 ≤ r) :
    WindowSplit (k := k) d ((T k r).obj X) :=
  A.map (T k r) (fun i => ((S i).convolve hr).coeff)
    (fun i => ((S i).convolve hr).single) (fun i => ((S i).convolve hr).isZero)

end IntervalSplits

section Interleavings

open OpenInterval

variable [∀ a : ℝ, HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (D a))]

/-- The ordinary cohomological window equations in every integer degree at one radius. -/
abbrev HasWindowCohomologyInterleaving (ε : ℝ≥0) (F G : D⁺) : Prop :=
  ∀ n : ℤ, Nonempty (Interleaving ε ((W n).obj F).rightOp ((W n).obj G).rightOp)

private def rightOpWindowIso {F G : OpenIntervalᵒᵖ ⥤ ModuleCat k} (e : F ≅ G) :
    F.rightOp ≅ G.rightOp :=
  NatIso.ofComponents (fun U => (e.app (op U)).op.symm) (by
    intro U V i
    apply Quiver.Hom.unop_inj
    exact (e.inv.naturality i.op).symm)

private def windowBandIso (ε : ℝ≥0) (n : ℤ) (F : D⁺) :
    (W n).obj ((T k ε).obj F) ≅ ((thickenFunctor ε).op ⋙ (W n).obj F) := by
  let H := Plus.homologyFunctor (ModuleCat k) n
  let e (U : OpenInterval) := (intervalBandWindowSectionsIso k ε U).app F
  let A := (W n).obj ((T k ε).obj F)
  let B := (thickenFunctor ε).op ⋙ (W n).obj F
  change A ≅ B
  refine NatIso.ofComponents (fun (U : OpenIntervalᵒᵖ) => ?_) ?_
  · exact H.mapIso (e U.unop)
  intro U V i
  let j := i.unop.le
  let S := (derivedSectionsRestr (X := realLine) k (toOpens_monotone j)).app ((T k ε).obj F)
  let R := (derivedSectionsRestr (X := realLine) k
    (toOpens_monotone (thicken_mono (ε := ε) j))).app F
  let x := e U.unop
  let y := e V.unop
  have idPull (J : OpenInterval) :
      windowPull k (ε := ε) (𝟙 ((T k ε).obj F)) J = (e J).inv := by
    let Γ := derivedSections (X := realLine) k J.toOpens
    change (e J).inv ≫ Γ.map (𝟙 ((T k ε).obj F)) = (e J).inv
    exact (congrArg ((e J).inv ≫ ·) (Γ.map_id _)).trans (Category.comp_id _)
  have h : R ≫ y.inv = x.inv ≫ S := by
    have h₀ := windowPull_restrict k (ε := ε) (𝟙 ((T k ε).obj F)) j
    rw [idPull, idPull] at h₀
    exact h₀
  have h' : S ≫ y.hom = x.hom ≫ R :=
    x.inv_comp_eq.mp ((Category.assoc _ _ _).symm.trans (y.comp_inv_eq.mp h).symm)
  change H.map S ≫ H.map y.hom = H.map x.hom ≫ H.map R
  simp only [← H.map_comp, h']

private def interleavingCongr {C : Type*} [Category* C] {F G F' G' : OpenInterval ⥤ C}
    {ε : ℝ≥0} (w : Interleaving ε F G) (e : F ≅ F') (i : G ≅ G') :
    Interleaving ε F' G' := by
  simpa only [zero_add, add_zero] using
    ((Interleaving.ofIso e.symm).trans w).trans (Interleaving.ofIso i)

private def interleavingThicken {C : Type*} [Category* C] {F G : OpenInterval ⥤ C}
    {ε : ℝ≥0} (w : Interleaving ε F G) (s : ℝ≥0) :
    Interleaving ε ((smoothing s).obj F) ((smoothing s).obj G) := by
  have comp {F G : OpenInterval ⥤ C} (w : Interleaving ε F G) (U : OpenInterval) :
      w.φ.app (thicken s U) ≫ G.map (homOfLE (thicken_comm ε s U).le) ≫
        w.ψ.app (thicken s (thicken ε U)) ≫
          F.map (homOfLE (thicken_comm ε s (thicken ε U)).le) =
      ((smoothing s).obj F).map (homOfLE ((le_thicken ε U).trans (le_thicken ε _))) := by
    rw [w.φ_map_ψ_assoc]
    interval_coherence
  refine Interleaving.ofApp
    ((smoothing s).map w.φ ≫ (smoothingCommIso ε s).hom.app G)
    ((smoothing s).map w.ψ ≫ (smoothingCommIso ε s).hom.app F) ?_ ?_
  · intro U
    simpa only [NatTrans.comp_app, Category.assoc, smoothingCommIso_hom_app_app] using comp w U
  · intro U
    simpa only [NatTrans.comp_app, Category.assoc, smoothingCommIso_hom_app_app,
      Interleaving.symm] using comp w.symm U

omit [∀ a : ℝ, HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (D a))] in
/-- An isomorphism on either input transports its ordinary window equations. -/
theorem HasWindowCohomologyInterleaving.congr {ε : ℝ≥0} {F G F' G' : D⁺}
    (h : HasWindowCohomologyInterleaving ε F G) (e : F ≅ F') (i : G ≅ G') :
    HasWindowCohomologyInterleaving ε F' G' := fun n =>
  ⟨interleavingCongr (h n).some (rightOpWindowIso ((W n).mapIso e))
    (rightOpWindowIso ((W n).mapIso i))⟩

private theorem hasWindowCohomologyInterleaving_thicken {ε : ℝ≥0} {F G : D⁺}
    (h : HasWindowCohomologyInterleaving ε F G) (s : ℝ≥0) :
    HasWindowCohomologyInterleaving ε ((T k s).obj F) ((T k s).obj G) := fun n => by
  let a := (rightOpWindowIso (windowBandIso s n F)) ≪≫
    Functor.rightOpCompOp (thickenFunctor s) ((W n).obj F)
  let b := (rightOpWindowIso (windowBandIso s n G)) ≪≫
    Functor.rightOpCompOp (thickenFunctor s) ((W n).obj G)
  exact ⟨interleavingCongr (interleavingThicken (h n).some s) a.symm b.symm⟩

end Interleavings

section Witness

open OpenInterval

variable [∀ a : ℝ, HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (D a))]
  [∀ a b : ℝ, HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (Z a b))]
  [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) pt)]
  [∀ u v : ℝ, HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Set.Icc u v)))]

local notation "Γ" => derivedSections (X := realLine) k
local notation "ρ" => derivedSectionsRestr (X := realLine) k
local notation "H" => Plus.homologyFunctor (ModuleCat k)

private theorem window_comp_eq {ε : ℝ≥0} {F G : D⁺} (f : (T k ε).obj F ⟶ G)
    (g : (T k ε).obj G ⟶ F) (n : ℤ)
    (h : ∀ U : OpenInterval, (H n).map (windowPull k f (thicken ε U)) ≫
      (H n).map (windowPull k g U) =
        (H n).map ((ρ (toOpens_monotone
          ((le_thicken ε U).trans (le_thicken ε (thicken ε U))))).app F)) :
    (W n).map ((TComp k ε.coe_nonneg ε.coe_nonneg).inv.app F ≫ (T k ε).map f ≫ g) =
      (W n).map ((aug k (add_nonneg ε.coe_nonneg ε.coe_nonneg)).app F) := by
  apply NatTrans.ext
  funext U
  let V := U.unop
  let e := (intervalBandWindowSectionsIso k (ε + ε) V).app F
  let j := toOpens_monotone (thicken_thicken' ε ε V).ge
  let R := (ρ j).app F
  let c := (TComp k ε.coe_nonneg ε.coe_nonneg).inv.app F ≫ (T k ε).map f ≫ g
  let a := (aug k (add_nonneg ε.coe_nonneg ε.coe_nonneg)).app F
  have hr : IsIso R := by
    let j' := toOpens_monotone (thicken_thicken' ε ε V).le
    refine ⟨⟨(ρ j').app F, ?_, ?_⟩⟩
    · rw [← NatTrans.comp_app, derivedSectionsRestr_comp, derivedSectionsRestr_id]
      rfl
    · rw [← NatTrans.comp_app, derivedSectionsRestr_comp, derivedSectionsRestr_id]
      rfl
  change (H n).map ((Γ V.toOpens).map c) = (H n).map ((Γ V.toOpens).map a)
  apply (cancel_epi ((H n).map R ≫ (H n).map e.inv)).1
  have hc : (H n).map (windowPull k f (thicken ε V)) ≫ (H n).map (windowPull k g V) =
      (H n).map R ≫ (H n).map e.inv ≫ (H n).map ((Γ V.toOpens).map c) := by
    have h₀ := congrArg (H n).map (windowPull_comp_map k f g V)
    change (H n).map (windowPull k f (thicken ε V) ≫ windowPull k g V) =
      (H n).map (R ≫ e.inv ≫ (Γ V.toOpens).map c) at h₀
    simpa only [(H n).map_comp] using h₀
  have ha : (H n).map e.inv ≫ (H n).map ((Γ V.toOpens).map a) =
      (H n).map ((ρ (toOpens_monotone (le_thicken (ε + ε) V))).app F) := by
    rw [← (H n).map_comp]
    exact congrArg (H n).map (windowPull_aug k (ε := ε + ε) F V)
  rw [Category.assoc, Category.assoc, ← hc, h V, ha, ← (H n).map_comp]
  exact congrArg (H n).map (NatTrans.congr_app (derivedSectionsRestr_comp k _ _) F).symm

omit [∀ a b : ℝ, HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (Z a b))]
  [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) pt)]
  [∀ u v : ℝ, HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Set.Icc u v)))] in
private theorem windowCohomologyPull_eq {ε : ℝ≥0} {F G : D⁺}
    (n : ℤ) (f : (T k ε).obj F ⟶ G)
    (w : ((W n).obj G).rightOp ⟶ (smoothing ε).obj (((W n).obj F).rightOp))
    (h : (W n).map f = (windowBandIso ε n F).hom ≫
      NatTrans.removeRightOp (G := (thickenFunctor ε).op ⋙ (W n).obj F) w) (U : OpenInterval) :
    (H n).map (windowPull k f U) = (w.app U).unop := by
  let e := (intervalBandWindowSectionsIso k ε U).app F
  have h' := NatTrans.congr_app h (op U)
  change (H n).map ((Γ U.toOpens).map f) = (H n).map e.hom ≫ (w.app U).unop at h'
  change (H n).map (e.inv ≫ (Γ U.toOpens).map f) = (w.app U).unop
  rw [Functor.map_comp, h', ← Category.assoc, ← Functor.map_comp, e.inv_hom_id,
    (H n).map_id, Category.id_comp]

private def windowAugmentation {ε : ℝ≥0} :
    T k ε ⋙ T k ε ⟶ 𝟭 D⁺ :=
  (TComp k ε.coe_nonneg ε.coe_nonneg).hom ≫ aug k (add_nonneg ε.coe_nonneg ε.coe_nonneg)

private theorem windowAugmentation_degreePreserving
    {I : Type} [Fintype I] {d : I → ℤ} {F : D⁺}
    (A : WindowSplit (k := k) d F) (S : ∀ i, StableSummand (d i) (A.summand i)) (ε : ℝ≥0) :
    degreePreserving
      ((A.convolve S ε.coe_nonneg).convolve
        (fun i => (S i).convolve ε.coe_nonneg) ε.coe_nonneg) A
      ((windowAugmentation (k := k) (ε := ε)).app F) := by
  intro i j hij
  let α := windowAugmentation (k := k) (ε := ε)
  have hn := α.naturality (A.ι i)
  change (T k ε).map ((T k ε).map (A.ι i)) ≫ α.app F = α.app _ ≫ A.ι i at hn
  simp only [block, WindowSplit.convolve, WindowSplit.map_ι]
  change (T k ε).map ((T k ε).map (A.ι i)) ≫ α.app F ≫ A.π j = 0
  rw [← Category.assoc, hn, Category.assoc,
    A.ι_π_of_ne (fun h => hij (congrArg d h)), comp_zero]

private theorem nonempty_witness_of_stableWindowSplits {I J : Type} [Fintype I] [Fintype J]
    {d : I → ℤ} {e : J → ℤ} {F G : D⁺}
    (A : WindowSplit (k := k) d F) (B : WindowSplit (k := k) e G)
    (S : ∀ i, StableSummand (d i) (A.summand i)) (L : ∀ j, StableSummand (e j) (B.summand j))
    {ε : ℝ≥0} (w : HasWindowCohomologyInterleaving ε F G) :
    Nonempty (Witness k ε.coe_nonneg F G) := by
  let A₁ := A.convolve S ε.coe_nonneg
  let B₁ := B.convolve L ε.coe_nonneg
  let a (n : ℤ) : (W n).obj ((T k ε).obj F) ⟶ (W n).obj G :=
    (windowBandIso ε n F).hom ≫ NatTrans.removeRightOp
      (G := (thickenFunctor ε).op ⋙ (W n).obj F) (w n).some.ψ
  let b (n : ℤ) : (W n).obj ((T k ε).obj G) ⟶ (W n).obj F :=
    (windowBandIso ε n G).hom ≫ NatTrans.removeRightOp
      (G := (thickenFunctor ε).op ⋙ (W n).obj G) (w n).some.φ
  obtain ⟨f, hdf, hf⟩ := window_lifts_blocks A₁ B a
  obtain ⟨g, hdg, hg⟩ := window_lifts_blocks B₁ A b
  have hcomp {I J : Type} [Fintype I] [Fintype J] {d : I → ℤ} {e : J → ℤ}
      {X Y : D⁺} {A : WindowSplit (k := k) d X} {B : WindowSplit (k := k) e Y}
      (S : ∀ i, StableSummand (d i) (A.summand i))
      (L : ∀ j, StableSummand (e j) (B.summand j))
      (f : (T k ε).obj X ⟶ Y) (g : (T k ε).obj Y ⟶ X)
      (hf : degreePreserving (A.convolve S ε.coe_nonneg) B f)
      (hg : degreePreserving (B.convolve L ε.coe_nonneg) A g)
      (h : ∀ n, (W n).map
        ((TComp k ε.coe_nonneg ε.coe_nonneg).inv.app X ≫ (T k ε).map f ≫ g) =
          (W n).map ((aug k (add_nonneg ε.coe_nonneg ε.coe_nonneg)).app X)) :
      (TComp k ε.coe_nonneg ε.coe_nonneg).inv.app X ≫ (T k ε).map f ≫ g =
        (aug k (add_nonneg ε.coe_nonneg ε.coe_nonneg)).app X := by
    let A' := A.convolve S ε.coe_nonneg
    let B' := B.convolve L ε.coe_nonneg
    let A'' := A'.convolve (fun i => (S i).convolve ε.coe_nonneg) ε.coe_nonneg
    have hTf : degreePreserving A'' B' ((T k ε).map f) :=
      degreePreserving_map A' B _ _ _ _ _ _ _ hf
    have he := window_detects_blocks A'' A (degreePreserving_comp A'' B' A hTf hg)
      (windowAugmentation_degreePreserving A S ε) ?_
    · have hh := congrArg ((TComp k ε.coe_nonneg ε.coe_nonneg).inv.app X ≫ ·) he
      simpa only [windowAugmentation, NatTrans.comp_app, Category.assoc,
        Iso.inv_hom_id_app_assoc] using hh
    · intro n
      let i := (TComp k ε.coe_nonneg ε.coe_nonneg).app X
      let a := (aug k (add_nonneg ε.coe_nonneg ε.coe_nonneg)).app X
      change (W n).map ((T k ε).map f ≫ g) = (W n).map (i.hom ≫ a)
      calc
        _ = (W n).map (i.hom ≫ i.inv ≫ (T k ε).map f ≫ g) := by rw [i.hom_inv_id_assoc]
        _ = (W n).map i.hom ≫ (W n).map (i.inv ≫ (T k ε).map f ≫ g) :=
          (W n).map_comp _ _
        _ = _ := (congrArg ((W n).map i.hom ≫ ·) (h n)).trans ((W n).map_comp _ _).symm
  refine ⟨⟨f, g, hcomp S L f g hdf hdg ?_, hcomp L S g f hdg hdf ?_⟩⟩
  · intro n
    apply window_comp_eq
    intro U
    rw [windowCohomologyPull_eq n f (w n).some.ψ (hf n),
      windowCohomologyPull_eq n g (w n).some.φ (hg n)]
    exact congrArg Quiver.Hom.unop ((w n).some.φ_ψ_app U)
  · intro n
    apply window_comp_eq
    intro U
    rw [windowCohomologyPull_eq n g (w n).some.φ (hg n),
      windowCohomologyPull_eq n f (w n).some.ψ (hf n)]
    exact congrArg Quiver.Hom.unop ((w n).some.ψ_φ_app U)

/-- Common convolution identifies each summand with the interval of normalized support
in the effective degree. The ordinary window equations then give a band witness on the
normalized biproducts at the original radius. -/
theorem HasWindowCohomologyInterleaving.exists_normalized_biproduct
    {I L : Type} [Fintype I] [Fintype L]
    {m : I → ℕ} {n : L → ℕ} {p : (i : I) → Fin (m i) → ℝ} {q : (j : L) → Fin (n j) → ℝ}
    (hp : ∀ i, StrictMono (p i)) (hq : ∀ j, StrictMono (q j))
    {X : (i : I) → GradedInterval (m i)} {Y : (j : L) → GradedInterval (n j)}
    {ε : ℝ≥0}
    (w : HasWindowCohomologyInterleaving ε
      (⨁ fun i => (X i).obj k (hp i)) (⨁ fun j => (Y j).obj k (hq j)))
    (E : I → IntervalEndpoints) (F : L → IntervalEndpoints)
    (hX : ∀ i, intervalSet (p i) (X i).interval = (E i).support)
    (hY : ∀ j, intervalSet (q j) (Y j).interval = (F j).support)
    {s : ℝ} (hs : 0 ≤ s) (hE : ∀ i, (E i).normalizationThreshold < 2 * s)
    (hF : ∀ j, (F j).normalizationThreshold < 2 * s) :
    ∃ (X' : (i : I) → GradedInterval (bandBreakpoints (p i) s).card)
      (Y' : (j : L) → GradedInterval (bandBreakpoints (q j) s).card),
      (∀ i, intervalSet (sortedBreakpoints (bandBreakpoints (p i) s)) (X' i).interval =
          ((E i).normalized hs (hE i)).support ∧
        (X' i).degree = (E i).effectiveDegree (X i).degree ∧
        Nonempty ((T k s).obj ((X i).obj k (hp i)) ≅
          (X' i).obj k (strictMono_sortedBreakpoints (bandBreakpoints (p i) s)))) ∧
      (∀ j, intervalSet (sortedBreakpoints (bandBreakpoints (q j) s)) (Y' j).interval =
          ((F j).normalized hs (hF j)).support ∧
        (Y' j).degree = (F j).effectiveDegree (Y j).degree ∧
        Nonempty ((T k s).obj ((Y j).obj k (hq j)) ≅
          (Y' j).obj k (strictMono_sortedBreakpoints (bandBreakpoints (q j) s)))) ∧
      Nonempty (Witness k ε.coe_nonneg
        (⨁ fun i => (X' i).obj k (strictMono_sortedBreakpoints (bandBreakpoints (p i) s)))
        (⨁ fun j => (Y' j).obj k (strictMono_sortedBreakpoints (bandBreakpoints (q j) s)))) := by
  classical
  have hx := fun i => (E i).exists_iso_normalized k (hp i) (X i) (hX i) hs (hE i)
  have hy := fun j => (F j).exists_iso_normalized k (hq j) (Y j) (hY j) hs (hF j)
  choose J hJ e using hx
  choose K hK f using hy
  let X' (i : I) : GradedInterval (bandBreakpoints (p i) s).card :=
    ⟨J i, (E i).effectiveDegree (X i).degree⟩
  let Y' (j : L) : GradedInterval (bandBreakpoints (q j) s).card :=
    ⟨K j, (F j).effectiveDegree (Y j).degree⟩
  let P (i : I) := (X' i).obj k (strictMono_sortedBreakpoints (bandBreakpoints (p i) s))
  let Q (j : L) := (Y' j).obj k (strictMono_sortedBreakpoints (bandBreakpoints (q j) s))
  let A (i : I) : StableSummand (X' i).degree (P i) :=
    ⟨_, _, _, _, (E i).normalized hs (hE i),
      (E i).normalized_hasDegreeOneOutput hs (hE i), hJ i, Iso.refl _⟩
  let B (j : L) : StableSummand (Y' j).degree (Q j) :=
    ⟨_, _, _, _, (F j).normalized hs (hF j),
      (F j).normalized_hasDegreeOneOutput hs (hF j), hK j, Iso.refl _⟩
  let eP : (T k s).obj (⨁ fun i => (X i).obj k (hp i)) ≅ ⨁ P :=
    (T k s).mapBiproduct _ ≪≫ biproduct.mapIso fun i => (e i).some
  let eQ : (T k s).obj (⨁ fun j => (Y j).obj k (hq j)) ≅ ⨁ Q :=
    (T k s).mapBiproduct _ ≪≫ biproduct.mapIso fun j => (f j).some
  refine ⟨X', Y', fun i => ⟨hJ i, rfl, e i⟩, fun j => ⟨hK j, rfl, f j⟩, ?_⟩
  exact nonempty_witness_of_stableWindowSplits
    (WindowSplit.ofStableSummands (Iso.refl (⨁ P)) A)
    (WindowSplit.ofStableSummands (Iso.refl (⨁ Q)) B) A B
    (HasWindowCohomologyInterleaving.congr
      (hasWindowCohomologyInterleaving_thicken w ⟨s, hs⟩) eP eQ)

end Witness

end TDA.Sheaf.BandConvolution
