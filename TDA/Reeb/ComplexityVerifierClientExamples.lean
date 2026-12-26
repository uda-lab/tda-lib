import TDA.Reeb.Complexity.Wire
import TDA.Reeb.Complexity.Verifier
import TDA.Reeb.Complexity.MergeBridge
import TDA.Reeb.Complexity.CellShifts

namespace TDA.Reeb.Complexity

private def clientGrid : Grid 0 where
  q := fun _ => 0
  increasing := by intro i j hij; omega

private def clientMerge : Merge 0 where
  size := fun _ => 1
  step := fun e => Fin.elim0 e
  root := rfl

private def clientLayers : Layers 0 := clientMerge.layers

private def clientRadius : Radius := ⟨0, le_rfl⟩

private def clientDecision : DecisionCode :=
  writeDecision clientGrid clientLayers clientLayers clientRadius

private theorem clientDecision_decodes :
    readR clientDecision = some ⟨0, clientGrid, clientLayers, clientLayers, clientRadius⟩ :=
  readR_writeDecision clientGrid clientLayers clientLayers clientRadius

private theorem clientDecision_decoded_counts :
    1 = clientDecision.2.1.length ∧
      ((List.ofFn clientLayers.verts).sum =
          (clientDecision.2.2.1.1.map List.length).sum ∧
        (List.ofFn clientLayers.arcs).sum =
          (clientDecision.2.2.1.2.map List.length).sum) ∧
      ((List.ofFn clientLayers.verts).sum =
          (clientDecision.2.2.2.1.map List.length).sum ∧
        (List.ofFn clientLayers.arcs).sum =
          (clientDecision.2.2.2.2.map List.length).sum) :=
  readR_counts clientDecision_decodes

private theorem clientReebAt : ReebAt clientGrid clientLayers clientLayers (eps clientRadius) := by
  apply (reebAt_iff clientGrid clientLayers clientLayers (eps clientRadius)).2
  have hradius : eps clientRadius = 0 := by simpa [clientRadius] using eps_zero
  rw [hradius]
  exact ⟨TDA.Reeb.RGraph.GeometricInterleaving.refl 0
    ((TDA.Reeb.RGraph.toRGraph clientGrid.real).obj clientLayers.data)⟩

private theorem clientDecision_is_reebProblem : clientDecision ∈ reebProblem := by
  apply (mem_reebProblem_iff clientDecision).2
  rw [clientDecision, readR_writeDecision]
  exact clientReebAt

private theorem acceptedCertificate_length (z : List Bool)
    (hz : checkReeb clientGrid clientLayers clientLayers clientRadius z = true) :
    z.length = proofBits clientGrid clientLayers clientLayers clientRadius :=
  checkReeb_length clientGrid clientLayers clientLayers clientRadius z hz

private theorem clientHasAcceptedCertificate :
    ∃ z, checkReeb clientGrid clientLayers clientLayers clientRadius z = true ∧
      z.length = proofBits clientGrid clientLayers clientLayers clientRadius := by
  obtain ⟨z, hz⟩ := (checkReeb_iff clientGrid clientLayers clientLayers clientRadius).2
    clientReebAt
  exact ⟨z, hz, acceptedCertificate_length z hz⟩

private theorem acceptedCertificate_gives_wire_and_geometry (z : List Bool)
    (hz : checkReeb clientGrid clientLayers clientLayers clientRadius z = true) :
    clientDecision ∈ reebProblem ∧
      Nonempty (TDA.Reeb.RGraph.GeometricInterleaving (eps clientRadius)
        ((TDA.Reeb.RGraph.toRGraph clientGrid.real).obj clientLayers.data)
        ((TDA.Reeb.RGraph.toRGraph clientGrid.real).obj clientLayers.data)) := by
  have hreeb : ReebAt clientGrid clientLayers clientLayers (eps clientRadius) :=
    (checkReeb_iff clientGrid clientLayers clientLayers clientRadius).1 ⟨z, hz⟩
  constructor
  · apply (mem_reebProblem_iff clientDecision).2
    rw [clientDecision, readR_writeDecision]
    exact hreeb
  · exact (reebAt_iff clientGrid clientLayers clientLayers (eps clientRadius)).1 hreeb

private def clientMergeDecision : DecisionCode :=
  writeDecision clientGrid clientMerge.layers clientMerge.layers clientRadius

private theorem clientMergeDecision_decodes :
    readM clientMergeDecision =
      some ⟨0, clientGrid, clientMerge, clientMerge, clientRadius⟩ :=
  readM_writeDecision clientGrid clientMerge clientMerge clientRadius

private theorem clientMergeDecision_decoded_counts :
    1 = clientMergeDecision.2.1.length ∧
      ((List.ofFn clientMerge.layers.verts).sum =
          (clientMergeDecision.2.2.1.1.map List.length).sum ∧
        (List.ofFn clientMerge.layers.arcs).sum =
          (clientMergeDecision.2.2.1.2.map List.length).sum) ∧
      ((List.ofFn clientMerge.layers.verts).sum =
          (clientMergeDecision.2.2.2.1.map List.length).sum ∧
        (List.ofFn clientMerge.layers.arcs).sum =
          (clientMergeDecision.2.2.2.2.map List.length).sum) :=
  readM_counts clientMergeDecision_decodes

private theorem clientMergeDecision_agrees_with_reeb_decode :
    readR clientMergeDecision =
      some ⟨0, clientGrid, clientMerge.layers, clientMerge.layers, clientRadius⟩ :=
  readR_of_readM clientMergeDecision_decodes

private theorem acceptedCertificate_gives_merge_wire_and_geometry (z : List Bool)
    (hz : checkReeb clientGrid clientLayers clientLayers clientRadius z = true) :
    clientMergeDecision ∈ mergeProblem ∧
      Nonempty (TDA.Reeb.RGraph.GeometricInterleaving (eps clientRadius)
        ((TDA.Reeb.RGraph.toRGraph clientGrid.real).obj clientMerge.layers.data)
        ((TDA.Reeb.RGraph.toRGraph clientGrid.real).obj clientMerge.layers.data)) := by
  have hreeb : ReebAt clientGrid clientLayers clientLayers (eps clientRadius) :=
    (checkReeb_iff clientGrid clientLayers clientLayers clientRadius).1 ⟨z, hz⟩
  have htree : TreeAt clientGrid clientMerge clientMerge .strict (eps clientRadius) :=
    (treeAt_strict_iff clientGrid clientMerge clientMerge (eps clientRadius)).2 hreeb
  constructor
  · apply (mem_mergeProblem_iff clientMergeDecision).2
    rw [clientMergeDecision, readM_writeDecision]
    exact htree
  · exact (treeAt_geometric_iff clientGrid clientMerge clientMerge .strict
      (eps clientRadius)).1 htree

private theorem oneAcceptedCertificate_reaches_both_routes :
    ∃ z, checkReeb clientGrid clientLayers clientLayers clientRadius z = true ∧
      z.length = proofBits clientGrid clientLayers clientLayers clientRadius ∧
      clientDecision ∈ reebProblem ∧ clientMergeDecision ∈ mergeProblem ∧
      Nonempty (TDA.Reeb.RGraph.GeometricInterleaving (eps clientRadius)
        ((TDA.Reeb.RGraph.toRGraph clientGrid.real).obj clientLayers.data)
        ((TDA.Reeb.RGraph.toRGraph clientGrid.real).obj clientLayers.data)) ∧
      Nonempty (TDA.Reeb.RGraph.GeometricInterleaving (eps clientRadius)
        ((TDA.Reeb.RGraph.toRGraph clientGrid.real).obj clientMerge.layers.data)
        ((TDA.Reeb.RGraph.toRGraph clientGrid.real).obj clientMerge.layers.data)) := by
  obtain ⟨z, hz, hlen⟩ := clientHasAcceptedCertificate
  obtain ⟨hreeb, hreebGeom⟩ := acceptedCertificate_gives_wire_and_geometry z hz
  obtain ⟨hmerge, hmergeGeom⟩ := acceptedCertificate_gives_merge_wire_and_geometry z hz
  exact ⟨z, hz, hlen, hreeb, hmerge, hreebGeom, hmergeGeom⟩

private def emptyClientLayers : Layers 0 where
  verts := fun _ => 0
  arcs := fun e => Fin.elim0 e
  left := fun e => Fin.elim0 e
  right := fun e => Fin.elim0 e

private def malformedRadiusDecision : DecisionCode :=
  ((false, 0, 0), writePair clientGrid clientLayers clientLayers)

private def wrongLengthCertificate : List Bool :=
  List.replicate (proofBits clientGrid clientLayers clientLayers clientRadius + 1) false

private theorem wrongLengthCertificate_rejected :
    checkReeb clientGrid clientLayers clientLayers clientRadius wrongLengthCertificate = false := by
  cases h : checkReeb clientGrid clientLayers clientLayers clientRadius wrongLengthCertificate with
  | false => rfl
  | true =>
    have hlen := checkReeb_length clientGrid clientLayers clientLayers clientRadius
      wrongLengthCertificate h
    simp [wrongLengthCertificate] at hlen

#eval (readR malformedRadiusDecision).isNone
#eval (readR clientDecision).isSome
#eval (readM clientMergeDecision).isSome
#eval checkReeb clientGrid emptyClientLayers emptyClientLayers clientRadius []
#eval checkReeb clientGrid clientLayers clientLayers clientRadius wrongLengthCertificate

end TDA.Reeb.Complexity
