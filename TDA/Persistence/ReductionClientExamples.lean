import TDA.Persistence.Reduction.PersistencePairs
import TDA.Persistence.Reduction.PresentationBarcodeCorrectness
import TDA.Persistence.Reduction.SimplicialAdapter
import TDA.Persistence.Reduction.SimplicialReductionBasis
import TDA.Persistence.SublevelDiagramOrderFreeTransport

set_option autoImplicit false

namespace TDA.Persistence.ReductionClientExamples

open TDA.Persistence TDA.Persistence.Reduction TDA.Simplicial TDA.Filtration
open TDA.Persistence.Reduction.PresentationBarcode

private def clientComplex : PreAbstractSimplicialComplex (Fin 2) := ⊤

private noncomputable instance : Fintype (TotalFace clientComplex) :=
  Fintype.ofFinite _

private def clientFilter : FilterFunction clientComplex ℝ where
  value := fun s => s.val.card
  mono := by
    intro s t hst
    exact_mod_cast Finset.card_le_card hst

private noncomputable def clientOrder : CompatibleOrder clientFilter :=
  Classical.choice (exists_compatibleOrder clientFilter)

/-- A pivot in the client filtration produces the corresponding finite barcode point. -/
private theorem clientPivot_mem_finiteDiagram
    {b : Face clientComplex 0} {d : Face clientComplex 1}
    (hb : clientFilter.value ⟨b.1, b.2.1⟩ = 1)
    (hd : clientFilter.value ⟨d.1, d.2.1⟩ = 2)
    (hp : columnPivot
      ((reducedFaceBoundary (k := ZMod 2) clientOrder).col
        (degreewiseFaceIndex clientOrder 1 d)) =
      some (degreewiseFaceIndex clientOrder 0 b)) :
    (1, 2) ∈ finitePart (dgm (ZMod 2) clientFilter 0).points := by
  apply (mem_finitePart_dgm_iff_exists_isPersistencePair
    (k := ZMod 2) clientOrder 0 (1 : ℝ) 2).mpr
  refine ⟨b, d, ?_, by norm_num, hb, hd⟩
  exact (isPersistencePair_iff_columnPivot
    (k := ZMod 2) clientOrder b d).mpr hp

/-- The pair diagram retains exactly the positive-length points, with multiplicity. -/
private theorem clientPairDiagram_eq_finitePart :
    (persistencePairDiagram (ZMod 2) clientOrder 0).points =
      (finitePart (dgm (ZMod 2) clientFilter 0).points).map
        (fun q => (q.1, (q.2 : WithTop ℝ))) :=
  persistencePairDiagram_points_eq_finitePart_dgm
    (k := ZMod 2) clientOrder 0

/-- Degree zero of the ordered client diagram is the order-free diagram. -/
private theorem clientDegreeZero_orderFree :
    dgmOrderFree (ZMod 2) clientFilter 0 = dgm (ZMod 2) clientFilter 0 :=
  dgmOrderFree_eq_dgm (ZMod 2) clientFilter 0

private noncomputable def clientAlivePairIndex
    {b : Face clientComplex 0} {d : Face clientComplex 1}
    (hpair : IsPersistencePair (ZMod 2) clientOrder b d)
    (hb : clientFilter.value ⟨b.1, b.2.1⟩ = 1)
    (hd : clientFilter.value ⟨d.1, d.2.1⟩ = 2) :
    AliveFaceIndex (ZMod 2) clientOrder
      (reducedFaceBoundary (k := ZMod 2) clientOrder) 0
      (clientOrder.sublevelCount (3 / 2 : ℝ)) := by
  have hb' : clientFilter.value
      (clientOrder.enum (degreewiseFaceIndex clientOrder 0 b)) = 1 := by
    simpa only [enum_degreewiseFaceIndex] using hb
  have hd' : clientFilter.value
      (clientOrder.enum (degreewiseFaceIndex clientOrder 1 d)) = 2 := by
    simpa only [enum_degreewiseFaceIndex] using hd
  have hbLe : clientFilter.value
      (clientOrder.enum (degreewiseFaceIndex clientOrder 0 b)) ≤ (3 / 2 : ℝ) := by
    rw [hb']
    norm_num
  have hbIndex := (clientOrder.value_le_iff_index_lt_sublevelCount
    (3 / 2 : ℝ) (degreewiseFaceIndex clientOrder 0 b)).mp hbLe
  have hdIndex : clientOrder.sublevelCount (3 / 2 : ℝ) ≤
      (degreewiseFaceIndex clientOrder 1 d).val := by
    apply le_of_not_gt
    intro hlt
    have hdLe := (clientOrder.value_le_iff_index_lt_sublevelCount
      (3 / 2 : ℝ) (degreewiseFaceIndex clientOrder 1 d)).mpr hlt
    rw [hd'] at hdLe
    norm_num at hdLe
  exact Sum.inl ⟨(b, d), hpair, hbIndex, hdIndex⟩

/-- The returned sublevel basis represents the class for the client pair before its death. -/
private theorem clientSublevelBasis_representsPair
    {b : Face clientComplex 0} {d : Face clientComplex 1}
    (hpair : IsPersistencePair (ZMod 2) clientOrder b d)
    (hb : clientFilter.value ⟨b.1, b.2.1⟩ = 1)
    (hd : clientFilter.value ⟨d.1, d.2.1⟩ = 2) :
    ∃ B : Module.Basis
      (AliveFaceIndex (ZMod 2) clientOrder
        (reducedFaceBoundary (k := ZMod 2) clientOrder) 0
        (clientOrder.sublevelCount (3 / 2 : ℝ))) (ZMod 2)
      (simplicialHomology (clientFilter.sublevel (3 / 2 : ℝ)) (ZMod 2) 0),
      B (clientAlivePairIndex hpair hb hd) =
        sublevelReductionClass (ZMod 2) clientOrder
          (matrixReductionTrace_isColumnReduction
            (faceBoundaryMatrix (ZMod 2) clientOrder)) 0 (3 / 2 : ℝ)
          (clientAlivePairIndex hpair hb hd) := by
  obtain ⟨B, hB⟩ := exists_sublevelHomologyBasis_of_isColumnReduction
    (k := ZMod 2) clientOrder
    (matrixReductionTrace_isColumnReduction
      (faceBoundaryMatrix (ZMod 2) clientOrder)) 0 (3 / 2 : ℝ)
  exact ⟨B, congrFun hB (clientAlivePairIndex hpair hb hd)⟩

/-- A pair read directly from the computed pivot gives the same pre-death basis class. -/
private theorem clientPivot_sublevelBasis_representsPair
    {b : Face clientComplex 0} {d : Face clientComplex 1}
    (hb : clientFilter.value ⟨b.1, b.2.1⟩ = 1)
    (hd : clientFilter.value ⟨d.1, d.2.1⟩ = 2)
    (hp : columnPivot
      ((reducedFaceBoundary (k := ZMod 2) clientOrder).col
        (degreewiseFaceIndex clientOrder 1 d)) =
      some (degreewiseFaceIndex clientOrder 0 b)) :
    ∃ B : Module.Basis
      (AliveFaceIndex (ZMod 2) clientOrder
        (reducedFaceBoundary (k := ZMod 2) clientOrder) 0
        (clientOrder.sublevelCount (3 / 2 : ℝ))) (ZMod 2)
      (simplicialHomology (clientFilter.sublevel (3 / 2 : ℝ)) (ZMod 2) 0),
      B (clientAlivePairIndex
        ((isPersistencePair_iff_columnPivot (k := ZMod 2) clientOrder b d).mpr hp)
        hb hd) =
        sublevelReductionClass (ZMod 2) clientOrder
          (matrixReductionTrace_isColumnReduction
            (faceBoundaryMatrix (ZMod 2) clientOrder)) 0 (3 / 2 : ℝ)
          (clientAlivePairIndex
            ((isPersistencePair_iff_columnPivot (k := ZMod 2) clientOrder b d).mpr hp)
            hb hd) := by
  exact clientSublevelBasis_representsPair
    ((isPersistencePair_iff_columnPivot (k := ZMod 2) clientOrder b d).mpr hp) hb hd

private def clientCoefficients : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  fun i j => if i.val = 0 ∧ j.val = 0 then 1 else 0

private def clientGeneratorGrade : Fin 2 → ℚ :=
  fun j => if j.val = 0 then 0 else 2

private def clientRelationGrade : Fin 2 → ℚ :=
  fun i => if i.val = 0 then 0 else 3

private def clientInvalidRelationGrade : Fin 2 → ℚ :=
  fun i => if i.val = 0 then -1 else 3

private def clientPresentation : MatrixPresentation (ZMod 2) ℚ 2 2 where
  generatorGrade := clientGeneratorGrade
  relationGrade := clientRelationGrade
  coefficients := clientCoefficients
  support := by
    intro i j hij
    by_cases hi : i.val = 0
    · by_cases hj : j.val = 0
      · simp [clientGeneratorGrade, clientRelationGrade, hi, hj]
      · have hz : clientCoefficients i j = 0 := by
          simp [clientCoefficients, hi, hj]
        exact (hij hz).elim
    · have hz : clientCoefficients i j = 0 := by
        simp [clientCoefficients, hi]
      exact (hij hz).elim

/-- The executable client output agrees with the regraded ordinary barcode. -/
private theorem clientBarcode_matchesRegradedOrdinary :
    barcodeOutputDiagram clientPresentation.coefficients
      clientPresentation.generatorGrade clientPresentation.relationGrade =
      (clientPresentation.regradeLabels
        (fun j => (clientPresentation.generatorGrade j : ℝ))
        (fun i => (clientPresentation.relationGrade i : ℝ))
        (fun i j hij => by
          exact_mod_cast clientPresentation.support i j hij)).ordinaryBarcode :=
  barcodeOutputDiagram_eq_ordinaryBarcode clientPresentation
    clientPresentation.generatorGrade clientPresentation.relationGrade
    clientPresentation.support

#eval barcodeOutput clientCoefficients clientGeneratorGrade clientRelationGrade
#eval barcodeOutput clientCoefficients clientGeneratorGrade clientInvalidRelationGrade

end TDA.Persistence.ReductionClientExamples
