import TDA.Sheaf.SingularCochains
import Mathlib.Topology.Sheaves.Flasque
import Mathlib.Topology.ShrinkingLemma
import Mathlib.Topology.Compactness.Paracompact

/-!
# Sections of the sheaves of singular cochains

On a paracompact R₁ open, a locally finite closed shrinking allows local representatives
of a section to be combined into a single cochain. Its value on a simplex uses a representative
at the first vertex. Equality of representatives is tested on ordinary cochain germs.
-/

noncomputable section

open CategoryTheory Limits AlgebraicTopology Opposite TopologicalSpace Set Filter
open scoped Simplicial Topology

namespace TDA.Sheaf.SingularCochains

variable (k : Type) [CommRing k] {X : TopCat.{0}} {n : ℕ}

private abbrev Simplex (U : Opens X) (n : ℕ) :=
  (TopCat.toSSet.obj ((Opens.toTopCat X).obj U)) _⦋n⦌

private abbrev includeSimplex {U V : Opens X} (i : U ⟶ V) (σ : Simplex U n) : Simplex V n :=
  (TopCat.toSSet.map ((Opens.toTopCat X).map i)).app _ σ

private theorem includeSimplex_injective {U V : Opens X} (i : U ⟶ V) :
    Function.Injective (includeSimplex (n := n) i) := by
  intro σ τ h
  apply (TopCat.toSSetObjEquiv _ _).injective
  ext p
  apply Subtype.ext
  exact congrArg (fun s => ((Opens.toTopCat X).obj V).toSSetObjEquiv _ s p |>.val) h

private abbrev value {U : Opens X} (φ : ((presheafComplex k X).X n).obj (op U))
    (σ : Simplex U n) : k :=
  φ (((TopCat.toSSet.obj ((Opens.toTopCat X).obj U)).ιChainComplex
    (R := ModuleCat.of k k) σ) 1)

private def ofValues {U : Opens X} (a : Simplex U n → k) :
    ((presheafComplex k X).X n).obj (op U) :=
  (Cofan.IsColimit.desc ((TopCat.toSSet.obj _).isColimitChainComplexXCofan (ModuleCat.of k k) n)
    (fun σ => ModuleCat.ofHom ((a σ) • (LinearMap.id (R := k) (M := k))))).hom

private theorem value_ofValues {U : Opens X} (a : Simplex U n → k) (σ : Simplex U n) :
    value k (ofValues k a) σ = a σ := by
  have e := Cofan.IsColimit.fac ((TopCat.toSSet.obj _).isColimitChainComplexXCofan
    (ModuleCat.of k k) n) (fun τ => ModuleCat.ofHom (a τ • (LinearMap.id (R := k) (M := k)))) σ
  exact (ConcreteCategory.congr_hom e 1).trans (mul_one _)

private theorem ext_values {U : Opens X} {a b : ((presheafComplex k X).X n).obj (op U)}
    (h : ∀ σ : Simplex U n, value k a σ = value k b σ) : a = b := by
  suffices e : ModuleCat.ofHom a = ModuleCat.ofHom b from congrArg ModuleCat.Hom.hom e
  apply SSet.chainComplex_hom_ext
  intro σ
  exact ModuleCat.hom_ext (LinearMap.ext_ring (h σ))

private theorem value_restrict {U V : Opens X} (i : U ⟶ V)
    (a : ((presheafComplex k X).X n).obj (op V)) (σ : Simplex U n) :
    value k (((presheafComplex k X).X n).map i.op a) σ = value k a (includeSimplex i σ) := by
  exact congrArg a (ConcreteCategory.congr_hom
    (SSet.ι_chainComplexMap_f _ _ _ (ModuleCat.of k k) σ) 1)

/-- Ordinary cochains extend by zero on the simplex basis. -/
theorem surjective_restrict (n : ℕ) {U V : Opens X} (i : U ⟶ V) :
    Function.Surjective (((presheafComplex k X).X n).map i.op) := by
  intro a
  refine ⟨ofValues k (Function.extend (includeSimplex i) (value k a) 0),
    ext_values k fun σ => ?_⟩
  rw [value_restrict, value_ofValues, (includeSimplex_injective i).extend_apply]

/-- On a cochain germ the stalk identification sends a representative to its sheafification. -/
theorem stalkIso_hom_germ (U : Opens X) (x : X) (hx : x ∈ U)
    (a : ((presheafComplex k X).X n).obj (op U)) :
    (stalkIso k X n x).hom (((presheafComplex k X).X n).germ U x hx a) =
      ((sheafComplex k X).X n).presheaf.germ U x hx (((toSheafComplex k X).f n).app (op U) a) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx _ a

/-- A cochain maps to zero in the sheaf exactly when it vanishes on a neighbourhood
of each point of its domain. -/
theorem toSheafComplex_app_eq_zero_iff (U : Opens X)
    (a : ((presheafComplex k X).X n).obj (op U)) :
    ((toSheafComplex k X).f n).app (op U) a = 0 ↔
      ∀ x ∈ U, ∃ (V : Opens X) (i : V ⟶ U), x ∈ V ∧
        ((presheafComplex k X).X n).map i.op a = 0 := by
  let P := (presheafComplex k X).X n
  let S := (sheafComplex k X).X n
  constructor
  · intro h x hx
    have hg : P.germ U x hx a = P.germ U x hx 0 := by
      apply (ModuleCat.mono_iff_injective (stalkIso k X n x).hom).1 inferInstance
      rw [stalkIso_hom_germ, stalkIso_hom_germ, h, map_zero]
    obtain ⟨V, hv, i, j, he⟩ := P.germ_eq x hx hx a 0 hg
    exact ⟨V, i, hv, he.trans (map_zero _)⟩
  · intro h
    apply TopCat.Presheaf.section_ext S
    intro x hx
    obtain ⟨V, i, hv, he⟩ := h x hx
    rw [← stalkIso_hom_germ, ← P.germ_res_apply i x hv a, he, map_zero, map_zero]
    exact (S.presheaf.germ U x hx).hom.map_zero.symm

private theorem local_representative (U : Opens X) (s : ((sheafComplex k X).X n).1.obj (op U))
    (x : U) : ∃ (O : Opens X) (_ : x.val ∈ O) (a : ((presheafComplex k X).X n).obj (op U)),
      ∀ (y : U) (_ : y.val ∈ O), (stalkIso k X n y).hom
        (((presheafComplex k X).X n).germ U y y.2 a) =
          ((sheafComplex k X).X n).presheaf.germ U y y.2 s := by
  let η := (toSheafComplex k X).f n
  have hl : TopCat.Presheaf.IsLocallySurjective η :=
    inferInstanceAs (CategoryTheory.Presheaf.IsLocallySurjective _
      (toSheafify (Opens.grothendieckTopology X) ((presheafComplex k X).X n)))
  obtain ⟨O, i, ⟨t, ht⟩, hx⟩ := (TopCat.Presheaf.isLocallySurjective_iff η).1 hl U s x x.2
  obtain ⟨a, ha⟩ := surjective_restrict k n (homOfLE i) t
  refine ⟨O, hx, a, fun y hy => ?_⟩
  rw [← ((presheafComplex k X).X n).germ_res_apply (homOfLE i) y hy a, ha, stalkIso_hom_germ]
  change η.app (op O) t = ((sheafComplex k X).X n).1.map (homOfLE i).op s at ht
  rw [ht, TopCat.Presheaf.germ_res_apply]

private abbrev firstVertex {U : Opens X} (σ : Simplex U n) : U :=
  ((Opens.toTopCat X).obj U).toSSetObjEquiv _ σ (.single 0)

/-- On a paracompact R₁ open every section of a sheaf of singular cochains has an ordinary
cochain representative. -/
theorem surjective_toSheafComplex_app (U : Opens X) [R1Space U] [ParacompactSpace U] (n : ℕ) :
    Function.Surjective (((toSheafComplex k X).f n).app (op U)) := by
  classical
  intro s
  let P := (presheafComplex k X).X n
  let S := (sheafComplex k X).X n
  choose O hx a ha using local_representative k U s
  let D (i : U) : Set U := Subtype.val ⁻¹' (O i : Set X)
  have hD (i : U) : IsOpen (D i) := (O i).isOpen.preimage continuous_subtype_val
  obtain ⟨B, hBo, hBc, hBf, hBD⟩ := precise_refinement D hD
    (iUnion_eq_univ_iff.2 fun x => ⟨x, hx x⟩)
  obtain ⟨C, hCc, hCcl, hCB⟩ := exists_iUnion_eq_closed_subset hBo hBf.point_finite hBc
  have hCf : LocallyFinite C := hBf.subset hCB
  choose idx hidx using iUnion_eq_univ_iff.1 hCc
  let b := ofValues k fun σ : Simplex U n => value k (a (idx (firstVertex σ))) σ
  refine ⟨b, TopCat.Presheaf.section_ext S U _ _ fun z hz => ?_⟩
  let x : U := ⟨z, hz⟩
  -- Only finitely many closed pieces meet x. All their representatives agree near x.
  let I : Set U := {i | x ∈ C i}
  have hI : I.Finite := hCf.point_finite x
  have hlocal (i : I) : P.germ U x x.2 (a i) = P.germ U x x.2 (a x) := by
    apply (ModuleCat.mono_iff_injective (stalkIso k X n x).hom).1 inferInstance
    exact (ha i x (hBD i (hCB i i.2))).trans (ha x x (hx x)).symm
  choose E hE j _ he using fun i : I => P.germ_eq x x.2 x.2 (a i) (a x) (hlocal i)
  have : Finite I := hI.to_subtype
  have hnear : ∀ᶠ y : U in 𝓝 x, (idx y ∈ I) ∧ (∀ i : I, y.val ∈ E i) := by
    have hn (i : I) : ∀ᶠ y : U in 𝓝 x, y.val ∈ E i :=
      ((E i).isOpen.preimage continuous_subtype_val).mem_nhds (hE i)
    filter_upwards [hCf.eventually_subset hCcl x, eventually_all.2 hn] with y hy h
    exact ⟨hy (hidx y), h⟩
  obtain ⟨W', hW', hWo, hxW'⟩ := mem_nhds_iff.1 hnear
  let W : Opens X := ⟨Subtype.val '' W', U.isOpen.isOpenMap_subtype_val _ hWo⟩
  have hWU : W ≤ U := by rintro _ ⟨y, _, rfl⟩; exact y.2
  have hxW : z ∈ W := ⟨x, hxW', rfl⟩
  have hWE (i : I) : W ≤ E i := by rintro _ ⟨y, hy, rfl⟩; exact (hW' hy).2 i
  have hb : P.map (homOfLE hWU).op b = P.map (homOfLE hWU).op (a x) := by
    apply ext_values k
    intro σ
    let y := firstVertex (includeSimplex (homOfLE hWU) σ)
    have hyW : y.val ∈ W := (firstVertex σ).2
    obtain ⟨w, hw, hw'⟩ := hyW
    have hw_eq : w = y := Subtype.ext hw'
    let i : I := ⟨idx y, (hW' (hw_eq ▸ hw)).1⟩
    have eq := congrArg (P.map (homOfLE (hWE i)).op) (he i)
    simp only [← Functor.map_comp_apply] at eq
    have eq' : P.map (homOfLE hWU).op (a i) = P.map (homOfLE hWU).op (a x) := eq
    rw [value_restrict, value_ofValues]
    exact (value_restrict k (homOfLE hWU) (a i) σ).symm.trans
      (congrArg (fun c => value k c σ) eq')
  rw [← stalkIso_hom_germ, ← P.germ_res_apply (homOfLE hWU) z hxW b, hb, P.germ_res_apply]
  exact ha x x (hx x)

/-- The singular cochain sheaves are flasque on an R₁ space with paracompact opens. -/
theorem isFlasque_sheafComplex [R1Space X] (h : ∀ U : Opens X, ParacompactSpace U) (n : ℕ) :
    TopCat.Sheaf.IsFlasque ((sheafComplex k X).X n) where
  epi {U V} i := by
    have := h V.unop
    rw [ModuleCat.epi_iff_surjective]
    intro s
    obtain ⟨a, rfl⟩ := surjective_toSheafComplex_app k V.unop n s
    obtain ⟨b, rfl⟩ := surjective_restrict k n i.unop a
    exact ⟨_, (((toSheafComplex k X).f n).naturality_apply i b).symm⟩

end TDA.Sheaf.SingularCochains
