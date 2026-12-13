import TDA.Sheaf.FiniteClosedComparisonExamples
import TDA.Sheaf.PLClosedFaceCech
import TDA.Simplicial.H0Augmentation
import TDA.Simplicial.VertexChainMap
import TDA.Topology.Nerve

/-!
# The three-arm Čech restriction regression
-/

noncomputable section

open CategoryTheory Limits DerivedCategory TopologicalSpace HomologicalComplex
open TDA.Simplicial TDA.Topology TDA.Topology.DualCochains
open TDA.Sheaf.FiniteClosedResolution
open TDA.Sheaf.BandConvolution

namespace TDA.Sheaf.FiniteClosedComparisonExamples

attribute [local instance] HasDerivedCategory.standard

private theorem valid : ∀ i ∈ J, armVertices i ∈ tripod := by
  intro i _
  change (armVertices i).Nonempty ∧
    ∃ j : Fin 3, armVertices i ⊆ armVertices j
  exact ⟨by simp [armVertices], i, Finset.Subset.rfl⟩

/-- The nerve of the arms clipped to a real open. -/
def L (U : Opens realLine) : PreAbstractSimplicialComplex (Fin 3) :=
  nerve fun i => {x : X | x ∈ A i ∧ f x ∈ U}

private theorem memL (S : Finset (Fin 3)) (U : Opens realLine) :
    S ∈ L U ↔ S.Nonempty ∧ S ⊆ J ∧ hit A f S U := by
  rw [L, mem_nerve_iff]
  constructor
  · rintro ⟨hne, x, hx⟩
    obtain ⟨i, hi⟩ := id hne
    refine ⟨hne, Finset.subset_univ _, ⟨x, ?_⟩⟩
    change x ∈ locus A S ∧ x ∈ ((Opens.map f).obj U : Set X)
    exact ⟨fun j hj => (hx j hj).1, (hx i hi).2⟩
  · rintro ⟨hne, _, ⟨x, hx⟩⟩
    refine ⟨hne, x, ?_⟩
    intro i hi
    exact ⟨hx.1 i hi, hx.2⟩

private theorem windowOrdConnected (l : ℝ) :
    ((O l : Opens realLine) : Set ℝ).OrdConnected := by
  change (Set.Ioo l 2).OrdConnected
  exact Set.ordConnected_Ioo

/-- The degree-zero comparison on the window above `l` and below two. -/
abbrev c (l : ℝ) :=
  FiniteClosedResolution.cech ℚ J tripod armVertices height valid cover L memL
    (O l) (windowOrdConnected l) 0

/-- Restriction of degree-zero derived sections on the three arms. -/
abbrev r {l m : ℝ} (i : O m ≤ O l) :=
  (Plus.homologyFunctor (ModuleCat.{0} ℚ) 0).map
    ((derivedSectionsRestr ℚ i).app ((pushforwardPlus ℚ f).obj
      (constantCoefficients ℚ X)))

private theorem nerveIncl {l m : ℝ} (i : O m ≤ O l) :
    L (O m) ≤ L (O l) := by
  apply nerve_mono
  intro a x hx
  exact ⟨hx.1, i hx.2⟩

private theorem common_of_not_singleton (S : Finset (Fin 3)) (hne : S.Nonempty)
    (hs : ¬ ∃ i, S = {i}) : locus A S = locus A J := by
  change locus (faces tripod armVertices) S = locus (faces tripod armVertices) J
  rw [locus_faces, locus_faces]
  congr 1
  ext v
  simp only [commonVertices, Finset.mem_filter, Finset.mem_univ, true_and]
  have hcard := Finset.card_pos.mpr hne
  have hne1 := mt Finset.card_eq_one.mp hs
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
  have hpair : ∀ (a b : Fin 3) (w : Fin 4), a ≠ b →
      w ∈ armVertices a → w ∈ armVertices b → ∀ c, w ∈ armVertices c := by decide
  exact ⟨fun hh c _ => hpair i j v hij (hh i hi) (hh j hj) c,
    fun hh c _ => hh c trivial⟩

/-- The center joins all three arms in the first window. Only single arms
survive the second window, and the third misses every arm. -/
theorem shapes :
    L (O (-1)) = simplexOn J ∧
      (∀ S : Finset (Fin 3), S ∈ L (O 0) ↔ ∃ i, S = {i}) ∧
      L (O 1) = ⊥ := by
  refine ⟨?_, ?_, ?_⟩
  · apply PreAbstractSimplicialComplex.ext
    ext S
    change S ∈ L (O (-1)) ↔ S.Nonempty ∧ S ⊆ J
    rw [memL]
    constructor
    · exact fun h => ⟨h.1, h.2.1⟩
    · rintro ⟨hne, hSJ⟩
      obtain ⟨x, hx, hU⟩ := triple_hit
      exact ⟨hne, hSJ, x, fun i hi => hx i (hSJ hi), hU⟩
  · intro S
    rw [memL]
    constructor
    · rintro ⟨hne, _, hh⟩
      by_contra hs
      unfold hit at hh
      rw [common_of_not_singleton S hne hs] at hh
      exact triple_miss hh
    · rintro ⟨i, rfl⟩
      exact ⟨by simp, Finset.subset_univ _, arm_hit i⟩
  · apply le_bot_iff.mp
    intro S hS
    obtain ⟨⟨i, hi⟩, _, x, hx, hU⟩ := (memL S (O 1)).mp hS
    exact (endpoint_miss i ⟨x, fun j hj => (Finset.mem_singleton.mp hj).symm ▸ hx i hi,
      hU⟩).elim

/-- The three labels enumerate all middle-window vertices. -/
def vertices : Fin 3 ≃ Face (L (O 0)) 0 :=
  Equiv.ofBijective (fun i => ⟨{i}, (shapes.2.1 {i}).2 ⟨i, rfl⟩, by simp⟩) (by
    constructor
    · intro i j he
      exact Finset.singleton_inj.mp (congrArg Subtype.val he)
    · intro s
      obtain ⟨i, hi⟩ := (shapes.2.1 s.1).mp s.2.1
      exact ⟨i, Subtype.ext hi.symm⟩)

set_option backward.isDefEq.respectTransparency false in
/-- The degree-zero functional induced by summing the vertex coefficients. -/
def allOnes (D : PreAbstractSimplicialComplex (Fin 3)) :
    Module.Dual ℚ (simplicialHomology D ℚ 0) := by
  let g := (zeroChainSum D ℚ).comp (simplicialCycles D ℚ 0).subtype
  have hg : simplicialBoundaries D ℚ 0 ≤ LinearMap.ker g := by
    intro z hz
    obtain ⟨d, hd⟩ := (mem_simplicialBoundaries_iff ℚ D 0 z).mp hz
    change zeroChainSum D ℚ (z : Chain D ℚ 0) = 0
    rw [← hd]
    exact LinearMap.congr_fun (zeroChainSum_boundary D ℚ) d
  exact ((simplicialBoundaries D ℚ 0).liftQ g hg).comp
    (homologyKernelQuotient.{0,0,0} ℚ (simplicialChainComplex D ℚ) 0).hom.hom

private theorem allOnes_incl_vertex {D E : PreAbstractSimplicialComplex (Fin 3)}
    (h : D ≤ E) (v : Face D 0) :
    allOnes E ((simplicialHomologyIncl ℚ h 0).hom
      (simplicialHomologyClass ℚ D 0 (zeroVertexCycle D ℚ v))) = 1 := by
  rw [← simplicialHomologyMap_inclusion, simplicialHomologyMap_class _ _ _ _
    (zeroVertexCycle E ℚ (faceIncl h 0 v)) (by
      rw [vertexChainMap_inclusion]
      exact chainIncl_single ℚ h 0 v 1)]
  dsimp only [allOnes]
  erw [LinearMap.comp_apply, simplicialHomologyClass_quotient]
  exact zeroChainSum_single E ℚ (faceIncl h 0 v) 1

private abbrev sections (l : ℝ) :=
  (Plus.homologyFunctor (ModuleCat.{0} ℚ) 0).obj
    ((derivedSections ℚ (O l)).obj ((pushforwardPlus ℚ f).obj (constantCoefficients ℚ X)))

private theorem restriction_eval {l m : ℝ} (i : O m ≤ O l)
    (z : sections l) (y : simplicialHomology (L (O m)) ℚ 0) :
    (c m).hom (r i z) y = (c l).hom z ((simplicialHomologyIncl ℚ (nerveIncl i) 0).hom y) := by
  have hsq := FiniteClosedResolution.cech_res ℚ J tripod armVertices height valid cover
    L memL i (nerveIncl i) (windowOrdConnected l) (windowOrdConnected m) 0
  exact DFunLike.congr_fun (ConcreteCategory.congr_hom hsq z) y

private theorem restriction_zero_to_empty {l : ℝ} (i : O 1 ≤ O l)
    (z : sections l) : r i z = 0 := by
  have hz : ∀ y : simplicialHomology (L (O 1)) ℚ 0, y = 0 := by
    rw [shapes.2.2]
    exact simplicialHomology_bot_zero ℚ
  apply (ModuleCat.mono_iff_injective (c 1).hom).mp inferInstance
  rw [map_zero]
  refine LinearMap.ext fun y => ?_
  rw [restriction_eval, hz y, map_zero, map_zero]
  rfl

/-- The all-ones class restricts to one on each middle vertex and to zero
above the tips, both successively and directly. -/
theorem threeArms :
    let i := nested.1
    let j := nested.2
    let x := (c (-1)).inv (allOnes (L (O (-1))))
    (∀ t : Fin 3, (c 0).hom (r i x)
      (simplicialHomologyClass ℚ (L (O 0)) 0
        (zeroVertexCycle (L (O 0)) ℚ (vertices t))) = 1) ∧
    r j (r i x) = 0 ∧ r (j.trans i) x = 0 := by
  intro i j x
  refine ⟨?_, restriction_zero_to_empty j (r i x), restriction_zero_to_empty (j.trans i) x⟩
  intro t
  rw [restriction_eval]
  dsimp only [x]
  rw [ModuleCat.hom_inv_apply]
  exact allOnes_incl_vertex (nerveIncl i) (vertices t)

end TDA.Sheaf.FiniteClosedComparisonExamples
