import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Dual cochains and evaluation on homology

The linear dual of a chain complex has the transpose differential. Evaluating cocycles on
cycles induces a natural pairing on (co)homology. Over a field it identifies cohomology with
the dual of homology and makes the cochain connecting map the transpose of the chain
connecting map. Finite-dimensional homology is recovered by double-dual evaluation.
-/

namespace TDA.Topology.DualCochains

open CategoryTheory Limits Opposite HomologicalComplex

noncomputable section

universe u v

variable (k : Type u)

section CommRing

variable [CommRing k]

/-- The contravariant linear dual of a module. -/
abbrev moduleDual : (ModuleCat.{max u v} k)ᵒᵖ ⥤ ModuleCat.{max u v} k where
  obj M := ModuleCat.of k (Module.Dual k (↥(unop M : ModuleCat.{max u v} k)))
  map f := ModuleCat.ofHom f.unop.hom.dualMap
  map_id _ := ModuleCat.hom_ext LinearMap.dualMap_id
  map_comp _ _ := rfl

instance moduleDual_additive : (moduleDual.{u, v} k).Additive where
  map_add := by
    intro X Y f g
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun φ => ?_
    change ((f + g).unop.hom.dualMap φ : Module.Dual k (unop Y : ModuleCat.{max u v} k)) =
      f.unop.hom.dualMap φ + g.unop.hom.dualMap φ
    exact LinearMap.ext fun x => map_add φ (f.unop x) (g.unop x)

private abbrev oppositeDualFunctor : (ChainComplex (ModuleCat.{max u v} k) ℕ)ᵒᵖ ⥤
    CochainComplex (ModuleCat.{max u v} k) ℕ :=
  opFunctor _ (ComplexShape.down ℕ) ⋙
    (moduleDual.{u, v} k).mapHomologicalComplex (ComplexShape.up ℕ)

variable {k}

/-- The dual cochain complex has term `Module.Dual k (C.X n)` in degree `n`. -/
abbrev dualCochain (C : ChainComplex (ModuleCat.{max u v} k) ℕ) :
    CochainComplex (ModuleCat.{max u v} k) ℕ where
  X n := ModuleCat.of k (Module.Dual k (C.X n))
  d i j := ModuleCat.ofHom (C.d j i).hom.dualMap
  shape i j h := ((oppositeDualFunctor.{u, v} k).obj (op C)).shape i j h
  d_comp_d' i j l hij hjl :=
    ((oppositeDualFunctor.{u, v} k).obj (op C)).d_comp_d' i j l hij hjl

variable (k)

/-- The dual cochain functor. Its differential is the unsigned transpose
`d^∨ λ = λ ∘ d`. -/
abbrev dualCochainFunctor : (ChainComplex (ModuleCat.{max u v} k) ℕ)ᵒᵖ ⥤
    CochainComplex (ModuleCat.{max u v} k) ℕ where
  obj C := dualCochain (unop C)
  map f := (oppositeDualFunctor.{u, v} k).map f
  map_id C := (oppositeDualFunctor.{u, v} k).map_id C
  map_comp f g := (oppositeDualFunctor.{u, v} k).map_comp f g

instance dualCochainFunctor_additive : (dualCochainFunctor.{u, v} k).Additive where
  map_add := by
    intro X Y f g
    apply HomologicalComplex.Hom.ext
    funext n
    exact (moduleDual.{u, v} k).map_add

variable {k}

/-- The transpose of a chain map. -/
abbrev dualCochainMap {C D : ChainComplex (ModuleCat.{max u v} k) ℕ} (f : C ⟶ D) :
    dualCochain D ⟶ dualCochain C :=
  (dualCochainFunctor.{u, v} k).map f.op

/-- The differential acts by precomposition with the chain differential. -/
@[simp]
theorem dualCochain_d_apply (C : ChainComplex (ModuleCat.{max u v} k) ℕ) (i j : ℕ)
    (φ : (dualCochain C).X i) (z : C.X j) :
    ((dualCochain C).d i j φ) z = φ (C.d j i z) := rfl

/-- The map of dual cochains acts by precomposition with the chain map. -/
@[simp]
theorem dualCochainMap_f_apply {C D : ChainComplex (ModuleCat.{max u v} k) ℕ}
    (f : C ⟶ D) (n : ℕ)
    (φ : (dualCochain D).X n) (z : C.X n) :
    ((dualCochainMap f).f n φ) z = φ (f.f n z) := rfl

/-- A chain homotopy transposes to a cochain homotopy. -/
def dualCochainHomotopy {C D : ChainComplex (ModuleCat.{max u v} k) ℕ}
    {f g : C ⟶ D} (h : Homotopy f g) :
    Homotopy (dualCochainMap f) (dualCochainMap g) :=
  (moduleDual.{u, v} k).mapHomotopy h.op

/-- A chain homotopy equivalence transposes to a cochain homotopy equivalence. -/
def dualCochainHomotopyEquiv {C D : ChainComplex (ModuleCat.{max u v} k) ℕ}
    (e : HomotopyEquiv C D) :
    HomotopyEquiv (dualCochain D) (dualCochain C) where
  hom := dualCochainMap e.hom
  inv := dualCochainMap e.inv
  homotopyHomInvId := by
    change Homotopy ((dualCochainFunctor.{u, v} k).map e.hom.op ≫
      (dualCochainFunctor.{u, v} k).map e.inv.op) (𝟙 _)
    rw [← (dualCochainFunctor.{u, v} k).map_comp,
      ← (dualCochainFunctor.{u, v} k).map_id (op D)]
    exact dualCochainHomotopy e.homotopyInvHomId
  homotopyInvHomId := by
    change Homotopy ((dualCochainFunctor.{u, v} k).map e.inv.op ≫
      (dualCochainFunctor.{u, v} k).map e.hom.op) (𝟙 _)
    rw [← (dualCochainFunctor.{u, v} k).map_comp,
      ← (dualCochainFunctor.{u, v} k).map_id (op C)]
    exact dualCochainHomotopy e.homotopyHomInvId

private theorem cocycle_apply_d (C : ChainComplex (ModuleCat.{max u v} k) ℕ) (i j : ℕ)
    (φ : (dualCochain C).cycles j) (x : C.X i) : (dualCochain C).iCycles j φ (C.d i j x) = 0 := by
  have h := DFunLike.congr_fun (congr_arg ModuleCat.Hom.hom ((dualCochain C).iCycles_d j i)) φ
  exact DFunLike.congr_fun h x

private theorem d_apply_cycle {ι : Type*} {c : ComplexShape ι}
    (C : HomologicalComplex (ModuleCat.{max u v} k) c) (i j : ι) (z : C.cycles i) :
    C.d i j (C.iCycles i z) = 0 :=
  DFunLike.congr_fun (congr_arg ModuleCat.Hom.hom (C.iCycles_d i j)) z

private def cyclePairing (C : ChainComplex (ModuleCat.{max u v} k) ℕ) (n : ℕ) :
    C.cycles n ⟶ ModuleCat.of k (Module.Dual k ((dualCochain C).cycles n)) :=
  ModuleCat.ofHom ((((dualCochain C).iCycles n).hom.flip).comp (C.iCycles n).hom)

private def homologyPairing (C : ChainComplex (ModuleCat.{max u v} k) ℕ) (n : ℕ) :
    C.homology n ⟶ ModuleCat.of k (Module.Dual k ((dualCochain C).cycles n)) :=
  (C.sc n).descHomology (cyclePairing C n) (by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x => LinearMap.ext fun φ => ?_
    let m := (ComplexShape.down ℕ).prev n
    change ↥(C.X m) at x
    change (dualCochain C).iCycles n φ (C.iCycles n (C.toCycles m n x)) = 0
    rw [← ModuleCat.comp_apply (C.toCycles m n), toCycles_i, cocycle_apply_d])

private theorem homologyPairing_apply (C : ChainComplex (ModuleCat.{max u v} k) ℕ) (n : ℕ)
    (z : C.cycles n) (φ : (dualCochain C).cycles n) :
    homologyPairing C n (C.homologyπ n z) φ = (dualCochain C).iCycles n φ (C.iCycles n z) := by
  have h : C.homologyπ n ≫ homologyPairing C n = cyclePairing C n :=
    (C.sc n).π_descHomology _ _
  exact DFunLike.congr_fun (ConcreteCategory.congr_hom h z) φ

/-- Evaluation of a cohomology class on a homology class. -/
def evaluation (C : ChainComplex (ModuleCat.{max u v} k) ℕ) (n : ℕ) :
    (dualCochain C).homology n ⟶ ModuleCat.of k (Module.Dual k (C.homology n)) :=
  ((dualCochain C).sc n).descHomology (ModuleCat.ofHom (homologyPairing C n).hom.flip) (by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun φ => LinearMap.ext fun x => ?_
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ n)).mp inferInstance x
    let m := (ComplexShape.up ℕ).prev n
    change ↥((dualCochain C).X m) at φ
    change homologyPairing C n (C.homologyπ n z) ((dualCochain C).toCycles m n φ) = 0
    rw [homologyPairing_apply, ← ModuleCat.comp_apply ((dualCochain C).toCycles m n),
      toCycles_i, dualCochain_d_apply,
      d_apply_cycle, map_zero])

/-- Evaluating the class of a cocycle on the class of a cycle gives its value on the cycle. -/
@[simp]
theorem evaluation_apply (C : ChainComplex (ModuleCat.{max u v} k) ℕ) (n : ℕ)
    (φ : (dualCochain C).cycles n) (z : C.cycles n) :
    evaluation C n ((dualCochain C).homologyπ n φ) (C.homologyπ n z) =
      (dualCochain C).iCycles n φ (C.iCycles n z) := by
  have h : (dualCochain C).homologyπ n ≫ evaluation C n =
      ModuleCat.ofHom (homologyPairing C n).hom.flip :=
    ((dualCochain C).sc n).π_descHomology _ _
  exact (DFunLike.congr_fun (ConcreteCategory.congr_hom h φ) (C.homologyπ n z)).trans
    (homologyPairing_apply C n z φ)

/-- The evaluation pairing commutes with a chain map and its transpose. -/
@[reassoc]
theorem evaluation_naturality {C D : ChainComplex (ModuleCat.{max u v} k) ℕ}
    (f : C ⟶ D) (n : ℕ) :
    homologyMap (dualCochainMap f) n ≫ evaluation C n =
      evaluation D n ≫ (moduleDual.{u, v} k).map (homologyMap f n).op := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun φ => LinearMap.ext fun x => ?_
  obtain ⟨μ, rfl⟩ :=
    (ModuleCat.epi_iff_surjective ((dualCochain D).homologyπ n)).mp inferInstance φ
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ n)).mp inferInstance x
  change evaluation C n (homologyMap (dualCochainMap f) n ((dualCochain D).homologyπ n μ))
      (C.homologyπ n z) =
    evaluation D n ((dualCochain D).homologyπ n μ) (homologyMap f n (C.homologyπ n z))
  have hμ := ConcreteCategory.congr_hom (homologyπ_naturality (dualCochainMap f) n) μ
  have hz := ConcreteCategory.congr_hom (homologyπ_naturality f n) z
  simp only [ModuleCat.comp_apply] at hμ hz
  rw [hμ, hz]
  rw [evaluation_apply, evaluation_apply]
  have hμ : (dualCochain C).iCycles n (cyclesMap (dualCochainMap f) n μ) =
      (dualCochainMap f).f n ((dualCochain D).iCycles n μ) :=
    ConcreteCategory.congr_hom (cyclesMap_i (dualCochainMap f) n) μ
  have hz : D.iCycles n (cyclesMap f n z) = f.f n (C.iCycles n z) :=
    ConcreteCategory.congr_hom (cyclesMap_i f n) z
  rw [hμ, hz, dualCochainMap_f_apply]

/-- Evaluation as a natural transformation on the opposite category of chain complexes. -/
def evaluationNatTrans (n : ℕ) :
    dualCochainFunctor k ⋙ homologyFunctor _ (ComplexShape.up ℕ) n ⟶
      (homologyFunctor _ (ComplexShape.down ℕ) n).op ⋙ moduleDual.{u, v} k where
  app C := evaluation (unop C) n
  naturality _ _ f := evaluation_naturality f.unop n

end CommRing

section Field

variable {k} [Field k]

private theorem range_iCycles {ι : Type*} {c : ComplexShape ι}
    (C : HomologicalComplex (ModuleCat.{max u v} k) c) (i : ι) :
    LinearMap.range (C.iCycles i).hom = LinearMap.ker (C.d i (c.next i)).hom :=
  (ShortComplex.exact_of_f_is_kernel (ShortComplex.mk _ _ (C.iCycles_d i (c.next i)))
    (C.cyclesIsKernel i (c.next i) rfl)).moduleCat_range_eq_ker

private theorem evaluation_bijective (C : ChainComplex (ModuleCat.{max u v} k) ℕ) (n : ℕ) :
    Function.Bijective (evaluation C n) := by
  constructor
  · apply (injective_iff_map_eq_zero (evaluation C n).hom).2
    intro ξ hξ
    obtain ⟨φ, rfl⟩ :=
      (ModuleCat.epi_iff_surjective ((dualCochain C).homologyπ n)).mp inferInstance ξ
    let m := (ComplexShape.down ℕ).next n
    have hμ : (dualCochain C).iCycles n φ ∈ LinearMap.range (C.d n m).hom.dualMap := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, ← range_iCycles C n,
        ← LinearMap.ker_dualMap_eq_dualAnnihilator_range]
      refine LinearMap.ext fun z => ?_
      change (dualCochain C).iCycles n φ (C.iCycles n z) = 0
      rw [← evaluation_apply, show evaluation C n _ = 0 from hξ, LinearMap.zero_apply]
    obtain ⟨μ, hμ⟩ := hμ
    have hφ : (dualCochain C).toCycles m n μ = φ := by
      apply (ModuleCat.mono_iff_injective ((dualCochain C).iCycles n)).mp inferInstance
      rwa [← ModuleCat.comp_apply, toCycles_i]
    rw [← hφ, ← ModuleCat.comp_apply, toCycles_comp_homologyπ]
    rfl
  · intro ψ
    obtain ⟨φ, hφ⟩ := LinearMap.dualMap_surjective_of_injective
      ((ModuleCat.mono_iff_injective (C.iCycles n)).mp inferInstance)
      (ψ.comp (C.homologyπ n).hom)
    have hφz (z : C.cycles n) : φ (C.iCycles n z) = ψ (C.homologyπ n z) :=
      DFunLike.congr_fun hφ z
    have hcycle : φ ∈ LinearMap.range ((dualCochain C).iCycles n).hom := by
      rw [range_iCycles, CochainComplex.next]
      refine LinearMap.ext fun x => ?_
      change φ (C.d (n + 1) n x) = 0
      rw [← toCycles_i C (n + 1) n, ModuleCat.comp_apply, hφz, ← ModuleCat.comp_apply,
        toCycles_comp_homologyπ]
      simp
    obtain ⟨μ, hμ⟩ := hcycle
    refine ⟨(dualCochain C).homologyπ n μ, LinearMap.ext fun x => ?_⟩
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ n)).mp inferInstance x
    rw [evaluation_apply, show (dualCochain C).iCycles n μ = φ from hμ, hφz]

/-- Over a field the homology evaluation map is invertible. -/
instance evaluation_isIso (C : ChainComplex (ModuleCat.{max u v} k) ℕ) (n : ℕ) :
    IsIso (evaluation C n) :=
  (ConcreteCategory.isIso_iff_bijective _).2 (evaluation_bijective C n)

/-- Over a field, evaluation identifies dual cochain cohomology with the dual of homology. -/
def evaluationIso (C : ChainComplex (ModuleCat.{max u v} k) ℕ) (n : ℕ) :
    (dualCochain C).homology n ≅ ModuleCat.of k (Module.Dual k (C.homology n)) :=
  asIso (evaluation C n)

/-- The forward map of the evaluation isomorphism is evaluation. -/
@[simp]
theorem evaluationIso_hom (C : ChainComplex (ModuleCat.{max u v} k) ℕ) (n : ℕ) :
    (evaluationIso C n).hom = evaluation C n := rfl

/-- Over a field evaluation gives a natural isomorphism in the chain complex. -/
def evaluationNatIso (k : Type u) [Field k] (n : ℕ) :
    dualCochainFunctor k ⋙ homologyFunctor _ (ComplexShape.up ℕ) n ≅
      (homologyFunctor _ (ComplexShape.down ℕ) n).op ⋙ moduleDual.{u, v} k :=
  NatIso.ofComponents (fun C => evaluationIso (unop C) n) (fun f => evaluation_naturality f.unop n)

/-- The transpose of a quasi-isomorphism of field-valued complexes is a quasi-isomorphism. -/
theorem quasiIso_dualCochainMap {C D : ChainComplex (ModuleCat.{max u v} k) ℕ}
    (f : C ⟶ D) [QuasiIso f] :
    QuasiIso (dualCochainMap f) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have : IsIso ((moduleDual.{u, v} k).map (homologyMap f n).op) :=
    (moduleDual.{u, v} k).map_isIso _
  rw [← isIso_comp_right_iff (homologyMap (dualCochainMap f) n) (evaluation C n),
    evaluation_naturality]
  infer_instance

end Field

section ExactSequence

variable {k} [CommRing k]

/-- The dual sequence with maps in reversed order. -/
abbrev dualSequence (S : ShortComplex (ChainComplex (ModuleCat.{max u v} k) ℕ)) :
    ShortComplex (CochainComplex (ModuleCat.{max u v} k) ℕ) :=
  ShortComplex.mk (dualCochainMap S.g) (dualCochainMap S.f)
    (S.op.map (dualCochainFunctor.{u, v} k)).zero

private theorem connecting_lifts {ι : Type*} {c : ComplexShape ι}
    {S : ShortComplex (HomologicalComplex (ModuleCat.{max u v} k) c)}
    (hS : S.ShortExact) {i j : ι} (hij : c.Rel i j) (z : S.X₃.cycles i) :
    ∃ (b : S.X₂.X i) (a : S.X₁.cycles j),
      S.g.f i b = S.X₃.iCycles i z ∧ S.f.f j (S.X₁.iCycles j a) = S.X₂.d i j b ∧
        hS.δ i j hij (S.X₃.homologyπ i z) = S.X₁.homologyπ j a := by
  have hi := (shortExact_iff_degreewise_shortExact S).mp hS i
  have hj := (shortExact_iff_degreewise_shortExact S).mp hS j
  obtain ⟨b, hb⟩ := hi.moduleCat_surjective_g (S.X₃.iCycles i z)
  change S.g.f i b = S.X₃.iCycles i z at hb
  have hzero : S.g.f j (S.X₂.d i j b) = 0 := by
    rw [← ModuleCat.comp_apply, ← S.g.comm, ModuleCat.comp_apply, hb, d_apply_cycle]
  obtain ⟨a, ha⟩ := (ShortComplex.moduleCat_exact_iff _).mp hj.exact _ hzero
  change S.f.f j a = S.X₂.d i j b at ha
  have hz : S.X₃.d i j (S.X₃.iCycles i z) = 0 := d_apply_cycle _ _ _ _
  let m := c.next j
  have ha' : S.X₁.d j m a = 0 := hS.d_eq_zero_of_f_eq_d_apply i j b a ha m
  let aCycle := S.X₁.cyclesMk a m rfl ha'
  have haCycle : S.X₁.iCycles j aCycle = a := S.X₁.i_cyclesMk a m rfl ha'
  have hzCycle : S.X₃.cyclesMk (S.X₃.iCycles i z) j (c.next_eq' hij) hz = z :=
    (ModuleCat.mono_iff_injective (S.X₃.iCycles i)).mp inferInstance
      (S.X₃.i_cyclesMk _ _ _ _)
  refine ⟨b, aCycle, hb, ?_, ?_⟩
  · rwa [haCycle]
  · have h := hS.δ_apply i j hij (S.X₃.iCycles i z) hz b hb a ha m rfl
    change hS.δ i j hij (S.X₃.homologyπ i
      (S.X₃.cyclesMk (S.X₃.iCycles i z) j (c.next_eq' hij) hz)) =
      S.X₁.homologyπ j aCycle at h
    rwa [hzCycle] at h

/-- The connecting map of a short exact dual sequence is the unsigned transpose of the chain
connecting map under evaluation. Both connecting maps use Mathlib's `ShortExact.δ`. -/
@[reassoc]
theorem evaluation_comp_connecting {S : ShortComplex (ChainComplex (ModuleCat.{max u v} k) ℕ)}
    (hS : S.ShortExact) (hD : (dualSequence S).ShortExact) (n : ℕ) :
    hD.δ n (n + 1) (ComplexShape.up_mk _ _ rfl) ≫ evaluation S.X₃ (n + 1) =
      evaluation S.X₁ n ≫
        (moduleDual.{u, v} k).map (hS.δ (n + 1) n (ComplexShape.down_mk _ _ rfl)).op := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun ξ => LinearMap.ext fun y => ?_
  obtain ⟨φ, rfl⟩ :=
    (ModuleCat.epi_iff_surjective ((dualCochain S.X₁).homologyπ n)).mp inferInstance ξ
  obtain ⟨z, rfl⟩ :=
    (ModuleCat.epi_iff_surjective (S.X₃.homologyπ (n + 1))).mp inferInstance y
  obtain ⟨b, a, hb, ha, hδ⟩ :=
    connecting_lifts hS (ComplexShape.down_mk (n + 1) n rfl) z
  obtain ⟨μ, ν, hμ, hν, hδ'⟩ :=
    connecting_lifts hD (ComplexShape.up_mk n (n + 1) rfl) φ
  change evaluation S.X₃ (n + 1)
      (hD.δ n (n + 1) _ ((dualCochain S.X₁).homologyπ n φ))
      (S.X₃.homologyπ (n + 1) z) =
    evaluation S.X₁ n ((dualCochain S.X₁).homologyπ n φ)
      (hS.δ (n + 1) n _ (S.X₃.homologyπ (n + 1) z))
  rw [hδ, hδ', evaluation_apply, evaluation_apply, ← hb]
  change ((dualSequence S).f.f (n + 1) ((dualCochain S.X₃).iCycles (n + 1) ν)) b =
    (dualCochain S.X₁).iCycles n φ (S.X₁.iCycles n a)
  rw [hν]
  change μ (S.X₂.d (n + 1) n b) = (dualCochain S.X₁).iCycles n φ (S.X₁.iCycles n a)
  rw [← ha]
  change ((dualSequence S).g.f n μ) (S.X₁.iCycles n a) = _
  rw [hμ]

end ExactSequence

section Field

variable {k} [Field k]

/-- The dual of a degreewise short exact sequence over a field is degreewise short exact. -/
theorem dualSequence_shortExact {S : ShortComplex (ChainComplex (ModuleCat.{max u v} k) ℕ)}
    (hS : S.ShortExact) :
    (dualSequence S).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro n
  let e := (shortExact_iff_degreewise_shortExact S).mp hS n
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · apply (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr
    change LinearMap.range (S.g.f n).hom.dualMap = LinearMap.ker (S.f.f n).hom.dualMap
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,
      LinearMap.ker_dualMap_eq_dualAnnihilator_range]
    exact congrArg Submodule.dualAnnihilator e.exact.moduleCat_range_eq_ker.symm
  · exact (ModuleCat.mono_iff_injective _).mpr
      (LinearMap.dualMap_injective_of_surjective e.moduleCat_surjective_g)
  · exact (ModuleCat.epi_iff_surjective _).mpr
      (LinearMap.dualMap_surjective_of_injective e.moduleCat_injective_f)

/-- On a short exact sequence over a field, the cochain connecting map pairs with homology
as the chain connecting map pairs with cohomology, with positive sign. -/
theorem evaluation_connecting_apply {S : ShortComplex (ChainComplex (ModuleCat.{max u v} k) ℕ)}
    (hS : S.ShortExact) (n : ℕ)
    (ξ : (dualCochain S.X₁).homology n) (z : S.X₃.homology (n + 1)) :
    evaluation S.X₃ (n + 1)
      ((dualSequence_shortExact hS).δ n (n + 1) (ComplexShape.up_mk _ _ rfl) ξ) z =
    evaluation S.X₁ n ξ (hS.δ (n + 1) n (ComplexShape.down_mk _ _ rfl) z) :=
  DFunLike.congr_fun (DFunLike.congr_fun
    (congr_arg ModuleCat.Hom.hom (evaluation_comp_connecting hS (dualSequence_shortExact hS) n))
    ξ) z

/-- Reflexive homology, including finite-dimensional homology, is the dual of the
cohomology of the dual cochain complex. The equivalence is double-dual evaluation followed by
the transpose of `evaluationIso`. -/
def homologyDualCohomologyEquiv (C : ChainComplex (ModuleCat.{max u v} k) ℕ) (n : ℕ)
    [Module.IsReflexive k (C.homology n)] :
    C.homology n ≃ₗ[k] Module.Dual k ((dualCochain C).homology n) :=
  (Module.evalEquiv k (C.homology n)).trans (evaluationIso C n).toLinearEquiv.dualMap

/-- The double-dual equivalence sends a homology class to evaluation on that class. -/
@[simp]
theorem homologyDualCohomologyEquiv_apply (C : ChainComplex (ModuleCat.{max u v} k) ℕ) (n : ℕ)
    [Module.IsReflexive k (C.homology n)] (z : C.homology n) (ξ : (dualCochain C).homology n) :
    homologyDualCohomologyEquiv C n z ξ = evaluation C n ξ z := rfl

/-- The double-dual equivalences give a commuting square for a chain map between complexes
with reflexive homology in degree `n`. -/
theorem homologyDualCohomologyEquiv_naturality {C D : ChainComplex (ModuleCat.{max u v} k) ℕ}
    (f : C ⟶ D) (n : ℕ)
    [Module.IsReflexive k (C.homology n)] [Module.IsReflexive k (D.homology n)] :
    (homologyDualCohomologyEquiv D n).toLinearMap.comp (homologyMap f n).hom =
      (homologyMap (dualCochainMap f) n).hom.dualMap.comp
        (homologyDualCohomologyEquiv C n).toLinearMap := by
  refine LinearMap.ext fun z => LinearMap.ext fun ξ => ?_
  change evaluation D n ξ (homologyMap f n z) =
    evaluation C n (homologyMap (dualCochainMap f) n ξ) z
  exact (DFunLike.congr_fun (DFunLike.congr_fun
    (congr_arg ModuleCat.Hom.hom (evaluation_naturality f n)) ξ) z).symm

end Field

end

end TDA.Topology.DualCochains
