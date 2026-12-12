import TDA.Sheaf.SingularCochainSections
import TDA.Topology.SmallChainsQuasiIso
import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Cohomology of sections of the singular cochain sheaves

A locally zero cocycle vanishes on the chains small for some open cover. The kernel of
restriction to those chains is acyclic, so a primitive can be chosen that still vanishes
on the same cover.
-/

noncomputable section

open CategoryTheory Limits AlgebraicTopology HomologicalComplex Opposite TopologicalSpace Set
open TDA.Topology TDA.Topology.DualCochains
open scoped Simplicial

namespace TDA.Sheaf.SingularCochains

variable (k : Type) [Field k] {X : TopCat.{0}}

set_option quotPrecheck false in
local notation "Mod" => ModuleCat.{0} k

/-- The comparison from ordinary cochains to sections, as a natural cochain map on opens. -/
abbrev sectionsMap (X : TopCat.{0}) : (presheafComplex k X).asFunctor ⟶
    (((TopCat.Sheaf.forget Mod X).mapHomologicalComplex _).obj (sheafComplex k X)).asFunctor :=
  complexOfFunctorsToFunctorToComplex.map (toSheafComplex k X)

/-- On each degree the comparison over an open sends an ordinary cochain to its sheafification. -/
theorem sectionsMap_f (U : Opens X) (n : ℕ) :
    ((sectionsMap k X).app (op U)).f n = ((toSheafComplex k X).f n).app (op U) := rfl

private theorem kernel_acyclic_iff {A B : CochainComplex Mod ℕ} (f : A ⟶ B) :
    (kernel f).Acyclic ↔ ∀ n (z : A.X n), f.f n z = 0 →
      A.d n ((ComplexShape.up ℕ).next n) z = 0 →
        ∃ w : A.X ((ComplexShape.up ℕ).prev n), f.f _ w = 0 ∧ A.d _ n w = z := by
  let K := kernel f
  let ι := kernel.ι f
  have lift (i : ℕ) (a : A.X i) (h : f.f i a = 0) : ∃ b : K.X i, ι.f i b = a :=
    (ShortComplex.moduleCat_exact_iff _).1
      ((exact_iff_degreewise_exact _).1 (ShortComplex.exact_kernel f) i) a h
  have zero (i : ℕ) (b : K.X i) : f.f i (ι.f i b) = 0 :=
    ConcreteCategory.congr_hom (congrArg (fun g => Hom.f g i) (kernel.condition f)) b
  have inj (i : ℕ) : Function.Injective (ι.f i) :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have comm (i j : ℕ) (a : K.X i) : ι.f j (K.d i j a) = A.d i j (ι.f i a) :=
    (ConcreteCategory.congr_hom (ι.comm i j) a).symm
  constructor
  · intro h n z hz hd
    obtain ⟨b, rfl⟩ := lift _ z hz
    have hb : K.d n _ b = 0 := inj _ ((comm _ _ b).trans (hd.trans (ι.f _).hom.map_zero.symm))
    obtain ⟨a, ha⟩ := (ShortComplex.moduleCat_exact_iff _).1 (h n) b hb
    exact ⟨ι.f _ a, zero _ a, (comm _ _ a).symm.trans (congrArg (ι.f n) ha)⟩
  · intro h n
    apply (ShortComplex.moduleCat_exact_iff _).2
    intro b hb
    obtain ⟨a, ha, hda⟩ := h n (ι.f n b) (zero _ b)
      ((comm _ _ b).symm.trans ((congrArg (ι.f _) hb).trans (ι.f _).hom.map_zero))
    obtain ⟨w, rfl⟩ := lift _ a ha
    exact ⟨w, inj _ ((comm _ _ w).trans hda)⟩

private theorem quasiIso_of_acyclic_kernel {A B : CochainComplex Mod ℕ} (f : A ⟶ B)
    [Epi f] (h : (kernel f).Acyclic) : QuasiIso f := by
  let S := ShortComplex.mk _ _ (kernel.condition f)
  have hs : S.ShortExact := { exact := ShortComplex.exact_kernel f }
  have hz (i : ℕ) := ((kernel f).exactAt_iff_isZero_homology i).1 (h i)
  constructor
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hm : Mono (homologyMap f i) := (ShortComplex.exact_iff_mono _
    ((hz i).eq_of_src _ _)).1 (hs.homology_exact₂ i)
  have he : Epi (homologyMap f i) := (ShortComplex.exact_iff_epi _
    ((hz (i + 1)).eq_of_tgt _ _)).1 (hs.homology_exact₃ i (i + 1) rfl)
  exact isIso_of_mono_of_epi _

private theorem dual_map_eq_zero_iff {S T : SSet.{0}} (f : S ⟶ T) (n : ℕ)
    (a : (dualCochain (T.chainComplex (ModuleCat.of k k))).X n) :
    (dualCochainMap (SSet.chainComplexMap f (ModuleCat.of k k))).f n a = 0 ↔
      ∀ σ : S _⦋n⦌, a ((T.ιChainComplex (R := ModuleCat.of k k) (f.app _ σ)) 1) = 0 := by
  let b := (dualCochainMap (SSet.chainComplexMap f (ModuleCat.of k k))).f n a
  have e (σ : S _⦋n⦌) : b ((S.ιChainComplex (R := ModuleCat.of k k) σ) 1) =
      a ((T.ιChainComplex (R := ModuleCat.of k k) (f.app _ σ)) 1) :=
    congrArg a (ConcreteCategory.congr_hom
      (SSet.ι_chainComplexMap_f S T f (ModuleCat.of k k) σ) 1)
  change b = 0 ↔ _
  constructor
  · intro h σ
    rw [← e, h]
    rfl
  · intro h
    suffices eq : ModuleCat.ofHom b = (0 : (S.chainComplex (ModuleCat.of k k)).X n ⟶
        ModuleCat.of k k) from congrArg ModuleCat.Hom.hom eq
    apply SSet.chainComplex_hom_ext
    intro σ
    exact ModuleCat.hom_ext (LinearMap.ext_ring ((e σ).trans (h σ)))

private abbrev coverSets {U : Opens X} {ι : Type} {W : ι → Opens X} (j : ∀ i, W i ⟶ U)
    (i : ι) : Set ((Opens.toTopCat X).obj U) := range ((Opens.toTopCat X).map (j i))

private theorem coverSets_eq {U : Opens X} {ι : Type} {W : ι → Opens X} (j : ∀ i, W i ⟶ U)
    (i : ι) : coverSets j i = Subtype.val ⁻¹' (W i : Set X) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact y.2
  · intro h
    exact ⟨⟨x.val, h⟩, Subtype.ext rfl⟩

/-- Restriction of ordinary cochains to chains supported on the simplices small for a family
of subopens, by transposing the inclusion of the small chains. -/
abbrev smallCochainRestriction {U : Opens X} {ι : Type} {W : ι → Opens X} (j : ∀ i, W i ⟶ U) :
    (presheafComplex k X).asFunctor.obj (op U) ⟶
      dualCochain (smallChainsCover (fun i => range ((Opens.toTopCat X).map (j i)))
        (ModuleCat.of k k)) :=
  dualCochainMap (smallChainsCoverι (fun i => range ((Opens.toTopCat X).map (j i)))
    (ModuleCat.of k k))

/-- A cochain annihilates small chains exactly when it restricts to zero on every member. -/
theorem smallCochainRestriction_eq_zero_iff {U : Opens X} {ι : Type} {W : ι → Opens X}
    (j : ∀ i, W i ⟶ U) (n : ℕ) (a : ((presheafComplex k X).X n).obj (op U)) :
    (smallCochainRestriction k j).f n a = 0 ↔
      ∀ i, ((presheafComplex k X).X n).map (j i).op a = 0 := by
  let g (i : ι) := (Opens.toTopCat X).map (j i)
  have hr (i : ι) :
      SSet.Subcomplex.range (TopCat.toSSet.map (g i)) = simplicesIn (coverSets j i) :=
    range_toSSet_map_eq_simplicesIn _ (U.isOpenEmbedding.toIsEmbedding.of_comp_iff.1
      (W i).isOpenEmbedding.toIsEmbedding)
  refine (dual_map_eq_zero_iff k (smallSimplicesCover (coverSets j)).ι n a).trans ?_
  constructor
  · intro h i
    apply (dual_map_eq_zero_iff k (TopCat.toSSet.map (g i)) n a).2
    intro σ
    refine h ⟨_, (mem_smallSimplicesCover_iff _ _).2 ⟨i, (mem_simplicesIn_iff _ _).1 ?_⟩⟩
    rw [← hr]
    exact ⟨σ, rfl⟩
  · intro h σ
    obtain ⟨i, hi⟩ := (mem_smallSimplicesCover_iff _ _).1 σ.2
    have hm := (mem_simplicesIn_iff _ _).2 hi
    rw [← hr] at hm
    obtain ⟨τ, hτ⟩ := hm
    change a ((_ : SSet).ιChainComplex (R := ModuleCat.of k k) σ.1 1) = 0
    rw [← hτ]
    exact (dual_map_eq_zero_iff k (TopCat.toSSet.map (g i)) n a).1 (h i) τ

/-- The kernel of sheafification in each degree is the union of the kernels of restriction
to small chains. Covers are indexed by their chosen neighbourhood at each point. -/
theorem sectionsMap_eq_zero_iff_exists_cover (U : Opens X) (n : ℕ)
    (a : ((presheafComplex k X).X n).obj (op U)) :
    ((sectionsMap k X).app (op U)).f n a = 0 ↔
      ∃ (W : U → Opens X) (j : ∀ i, W i ⟶ U), (∀ x : U, x.val ∈ W x) ∧
        (smallCochainRestriction k j).f n a = 0 := by
  refine (toSheafComplex_app_eq_zero_iff k U a).trans ?_
  constructor
  · intro h
    choose W j hx hw using fun x : U => h x x.2
    exact ⟨W, j, hx, (smallCochainRestriction_eq_zero_iff k j n a).2 hw⟩
  · rintro ⟨W, j, hx, h⟩ x hxU
    let y : U := ⟨x, hxU⟩
    exact ⟨W y, j y, hx y, (smallCochainRestriction_eq_zero_iff k j n a).1 h y⟩

/-- The kernel complex of locally zero cochains on an open is acyclic. -/
theorem acyclic_kernel_sectionsMap (U : Opens X) :
    (kernel ((sectionsMap k X).app (op U))).Acyclic := by
  apply (kernel_acyclic_iff k _).2
  intro n a ha da
  obtain ⟨W, j, hx, hw⟩ := (sectionsMap_eq_zero_iff_exists_cover k U n a).1 ha
  let inc := smallChainsCoverι (coverSets j) (ModuleCat.of k k)
  let q := dualCochainMap inc
  have hc : ⋃ i, interior (coverSets j i) = univ := by
    apply iUnion_eq_univ_iff.2
    intro x
    refine ⟨x, ?_⟩
    rw [coverSets_eq j (x : U)]
    exact mem_interior_iff_mem_nhds.2 (((W x).isOpen.preimage continuous_subtype_val).mem_nhds
      (x := (x : U)) (hx x))
  have : QuasiIso inc := quasiIso_smallChainsCoverι _ _ hc
  have hq : QuasiIso q := quasiIso_dualCochainMap inc
  have : Epi q := epi_of_epi_f _ fun i => (ModuleCat.epi_iff_surjective _).2
    (LinearMap.dualMap_surjective_of_injective ((ModuleCat.mono_iff_injective (inc.f i)).1
      inferInstance))
  have hs : (ShortComplex.mk _ _ (kernel.condition q)).ShortExact :=
    { exact := ShortComplex.exact_kernel q }
  have hk : (kernel q).Acyclic := hs.acyclic_X₁ hq
  obtain ⟨b, hb, hdb⟩ := (kernel_acyclic_iff k q).1 hk n a hw da
  exact ⟨b, (sectionsMap_eq_zero_iff_exists_cover k U _ b).2 ⟨W, j, hx, hb⟩, hdb⟩

/-- On a paracompact R₁ open the canonical map from singular cochains to sections of the
sheafified complex is a quasi-isomorphism. -/
theorem quasiIso_sectionsMap (U : Opens X) [R1Space U] [ParacompactSpace U] :
    QuasiIso ((sectionsMap k X).app (op U)) := by
  have : Epi ((sectionsMap k X).app (op U)) := epi_of_epi_f _ fun n =>
    (ModuleCat.epi_iff_surjective _).2 (surjective_toSheafComplex_app k U n)
  exact quasiIso_of_acyclic_kernel k _ (acyclic_kernel_sectionsMap k U)

end TDA.Sheaf.SingularCochains
