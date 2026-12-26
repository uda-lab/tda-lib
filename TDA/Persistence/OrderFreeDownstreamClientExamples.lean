import TDA.Persistence.FiniteFilterStabilityOrderFree
import TDA.Persistence.UniverseDescentBarcode
import TDA.Simplicial.HomologyOrderFreeCrossUniverseComposition
import TDA.Simplicial.HomologyOrderFreeCrossUniverseLaws
import TDA.Filtration.SparseRips.OrderFree

set_option autoImplicit false

universe u v w

namespace TDA.Persistence.OrderFreeDownstreamClientExamples

open CategoryTheory TDA.Simplicial TDA.Filtration TDA.Persistence TDA.Filtration.SparseRips

variable {V : Type u} {K : PreAbstractSimplicialComplex V} [Fintype (TotalFace K)]

/-- A facewise error bound is directly usable for order-free diagrams. -/
private theorem face_error_gives_orderfree_bound (k : Type v) [Field k]
    (f g : FilterFunction K ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ s : TotalFace K, |f.value s - g.value s| ≤ ε) (n : ℕ) :
    bottleneck (dgmOrderFree k f n) (dgmOrderFree k g n) ≤ ENNReal.ofReal ε :=
  bottleneck_dgmOrderFree_le_of_abs_sub_le k f g hε h n

/-- The same facewise bound rewrites to the released ordered diagram interface. -/
private theorem face_error_gives_ordered_bound [LinearOrder V] (k : Type u) [Field k]
    (f g : FilterFunction K ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ s : TotalFace K, |f.value s - g.value s| ≤ ε) (n : ℕ) :
    bottleneck (dgm k f n) (dgm k g n) ≤ ENNReal.ofReal ε := by
  rw [← dgmOrderFree_eq_dgm k f n, ← dgmOrderFree_eq_dgm k g n]
  exact face_error_gives_orderfree_bound k f g hε h n

private def clientComplex : PreAbstractSimplicialComplex (Fin 3) := ⊤

private noncomputable instance : Fintype (TotalFace clientComplex) := by
  classical
  exact Fintype.ofFinite _

private def clientConstantFilter (c : ℝ) : FilterFunction clientComplex ℝ where
  value := fun _ => c
  mono := by
    intro _ _ _
    exact le_rfl

/-- A fresh three-vertex complex exercises both diagram entry points. -/
private theorem clientConstantFilter_orderfree_bound (k : Type v) [Field k] (n : ℕ) :
    bottleneck (dgmOrderFree k (clientConstantFilter 0) n)
      (dgmOrderFree k (clientConstantFilter 1) n) ≤ ENNReal.ofReal 1 := by
  apply face_error_gives_orderfree_bound k (clientConstantFilter 0) (clientConstantFilter 1)
  · exact zero_le_one
  · intro s
    simp [clientConstantFilter]

/-- The client-owned ordered specialization uses the same fresh finite complex. -/
private theorem clientConstantFilter_ordered_bound (k : Type) [Field k] (n : ℕ) :
    bottleneck (dgm k (clientConstantFilter 0) n) (dgm k (clientConstantFilter 1) n) ≤
      ENNReal.ofReal 1 := by
  rw [← dgmOrderFree_eq_dgm k (clientConstantFilter 0) n,
    ← dgmOrderFree_eq_dgm k (clientConstantFilter 1) n]
  exact clientConstantFilter_orderfree_bound k n

private def clientFullComplex (α : Type u) : PreAbstractSimplicialComplex α where
  faces := {s | s.Nonempty}
  isRelLowerSet_faces := fun {_} hs => ⟨hs, fun _ _ ht => ht⟩

private theorem clientFullComplex_mem_iff (α : Type u) (s : Finset α) :
    s ∈ clientFullComplex α ↔ s.Nonempty := Iff.rfl

private abbrev clientSourceComplex : PreAbstractSimplicialComplex (Fin 2) :=
  clientFullComplex (Fin 2)

private abbrev clientMiddleComplex :
    PreAbstractSimplicialComplex (ULift.{1} (Fin 3)) :=
  clientFullComplex (ULift.{1} (Fin 3))

private abbrev clientTargetComplex :
    PreAbstractSimplicialComplex (ULift.{2} (Fin 4)) :=
  clientFullComplex (ULift.{2} (Fin 4))

private def clientFirstVertexMap : VertexMap clientSourceComplex clientMiddleComplex :=
  VertexMap.ofFaceImage (fun _ => ULift.up (0 : Fin 3)) (by
    intro s hs
    apply (clientFullComplex_mem_iff (ULift.{1} (Fin 3)) _).mpr
    exact ((clientFullComplex_mem_iff (Fin 2) s).mp hs).image _)

private def clientSecondVertexMap : VertexMap clientMiddleComplex clientTargetComplex :=
  VertexMap.ofFaceImage (fun _ => ULift.up (0 : Fin 4)) (by
    intro s hs
    apply (clientFullComplex_mem_iff (ULift.{2} (Fin 4)) _).mpr
    exact ((clientFullComplex_mem_iff (ULift.{1} (Fin 3)) s).mp hs).image _)

private def clientSourceVertex : Face clientSourceComplex 0 :=
  ⟨{0}, (clientFullComplex_mem_iff (Fin 2) {0}).mpr (by simp), by decide⟩

private noncomputable def clientSourceCycle (R : Type) [Ring R] :
    simplicialCycles clientSourceComplex R 0 :=
  ⟨Finsupp.single clientSourceVertex 1, by rw [simplicialCycles_zero]; trivial⟩

/-- The cross-universe composition law evaluates on a client cycle class. -/
private theorem cross_universe_composition_on_client_class (R : Type) [Ring R] :
    let Ff := ModuleCat.uliftFunctor.{2,1} R
    let Fg := ModuleCat.uliftFunctor.{0,2} R
    let Ffg := ModuleCat.uliftFunctor.{1,2} R
    let eK := moduleCatULiftSwapIso.{2,1,0,0} R
      (simplicialHomologyOrderFree clientSourceComplex R 0)
    let eL := moduleCatULiftSwapIso.{0,2,1,0} R
      (simplicialHomologyOrderFree clientMiddleComplex R 0)
    let eM := moduleCatULiftSwapIso.{1,0,2,0} R
      (simplicialHomologyOrderFree clientTargetComplex R 0)
    let y := (simplicialHomologyOrderFreeIso clientSourceComplex R 0).inv.hom
      (simplicialHomologyClass R clientSourceComplex 0 (clientSourceCycle R))
    let x : ULift.{1} (ULift.{2} (simplicialHomologyOrderFree clientSourceComplex R 0)) :=
      ULift.up (ULift.up y)
    (Ffg.map (simplicialHomologyMapOrderFreeCrossUniverse R 0
      (VertexMap.comp clientFirstVertexMap clientSecondVertexMap))).hom x =
        (eK.hom ≫ Ff.map (simplicialHomologyMapOrderFreeCrossUniverse R 0
          clientFirstVertexMap) ≫ eL.hom ≫
          Fg.map (simplicialHomologyMapOrderFreeCrossUniverse R 0
            clientSecondVertexMap) ≫ eM.hom).hom x := by
  let Ff := ModuleCat.uliftFunctor.{2,1} R
  let Fg := ModuleCat.uliftFunctor.{0,2} R
  let Ffg := ModuleCat.uliftFunctor.{1,2} R
  let eK := moduleCatULiftSwapIso.{2,1,0,0} R
    (simplicialHomologyOrderFree clientSourceComplex R 0)
  let eL := moduleCatULiftSwapIso.{0,2,1,0} R
    (simplicialHomologyOrderFree clientMiddleComplex R 0)
  let eM := moduleCatULiftSwapIso.{1,0,2,0} R
    (simplicialHomologyOrderFree clientTargetComplex R 0)
  let y := (simplicialHomologyOrderFreeIso clientSourceComplex R 0).inv.hom
    (simplicialHomologyClass R clientSourceComplex 0 (clientSourceCycle R))
  let x : ULift.{1} (ULift.{2} (simplicialHomologyOrderFree clientSourceComplex R 0)) :=
    ULift.up (ULift.up y)
  exact congrArg (fun q => q.hom x)
    (simplicialHomologyMapOrderFreeCrossUniverse_comp
      (R := R) (n := 0) clientFirstVertexMap clientSecondVertexMap)

/-- Original structure-map ranks characterize the barcode after universe descent. -/
private theorem descended_barcode_of_client_ranks {N : ℕ} {k : Type u} [Field k]
    (M : PModule.{u,0,w} k (Fin N)) [∀ i, FiniteDimensional k (M.obj i)]
    (B : Multiset (FiniteInterval N))
    (hrank : ∀ (i j : Fin N) (hij : i ≤ j),
      B.countP (fun I => I.birth ≤ i.val ∧ j.val < I.death) =
        Module.finrank k (LinearMap.range (structureMapLinear M hij))) :
    rankBarcode (PModule.descend M) = B :=
  (rankBarcode_descend_eq_iff M B).2 hrank

private def clientLongBar : FiniteInterval 4 where
  birth := 0
  death := 3
  birth_lt_death := by decide
  death_le_size := by decide

private def clientLateBar : FiniteInterval 4 where
  birth := 1
  death := 4
  birth_lt_death := by decide
  death_le_size := by decide

private def clientBarcode : Multiset (FiniteInterval 4) := {clientLongBar, clientLateBar}

private noncomputable abbrev clientBarcodeModule (k : Type u) [Field k] :
    PModule.{u,0,u} k (Fin 4) := barcodeModule (k := k) clientBarcode

/-- A fresh overlapping two-bar client barcode is recovered from the module's original ranks. -/
private theorem clientBarcode_descends_from_ranks (k : Type u) [Field k] :
    rankBarcode (PModule.descend (clientBarcodeModule k)) = clientBarcode := by
  apply descended_barcode_of_client_ranks (clientBarcodeModule k) clientBarcode
  intro i j hij
  calc
    clientBarcode.countP (fun I => I.birth ≤ i.val ∧ j.val < I.death) =
        structureMapRank (clientBarcodeModule k) i j hij :=
      (rank_barcodeMap (k := k) clientBarcode i j hij).symm
    _ = Module.finrank k
        (LinearMap.range (structureMapLinear (clientBarcodeModule k) hij)) :=
      structureMapRank_eq_finrank_range (clientBarcodeModule k) i j hij

private noncomputable def clientPoints : Finset (ℝ × ℝ) :=
  {(0, 0), (2, 0), (0, 3), (2, 3)}

private abbrev ClientPoint : Type := clientPoints

private def clientSeed : ClientPoint :=
  ⟨(0, 0), by classical simp [clientPoints]⟩

/-- A fresh four-point metric space exercises the independent-field sparse-to-full bound. -/
private theorem client_sparse_to_full_log_rips (k : Type v) [Field k] :
    bottleneck (logDgmOrderFree k (sparseFilter clientSeed (1 / 4)) 1)
      (logDgmOrderFree k (Rips.filter (V := ClientPoint) inferInstance) 1) ≤
        ENNReal.ofReal (Real.log (approximationFactor (1 / 4))) :=
  sparseLogDiagramOrderFree_bottleneck_le k clientSeed (by norm_num) (by norm_num) (by norm_num)

end TDA.Persistence.OrderFreeDownstreamClientExamples
