import TDA.Simplicial.Localization.Rounding
import TDA.Simplicial.Localization.SubdivisionExamples

set_option autoImplicit false

open TDA.Simplicial TDA.Simplicial.Localization
open TDA.Simplicial.Patch (cycNext stripTri stripEdge outer)
open TDA.Simplicial.InternalSubdivisionFixtures
  (kitePlan t012 t023 e02 kite_perimeter kite_perimEquiv t012_side_two t023_side_zero)

namespace TDA.Simplicial.InternalRoundingKiteFixtures

private abbrev kite : Plan 4 := { kitePlan with depth := 6, depth_pos := by decide }

private def firstPosition (p : Fin 4) : Fin (perimeter kite t012) :=
  ⟨p.val, by
    change p.val < perimeter kitePlan t012
    rw [kite_perimeter.1]
    exact p.isLt⟩

private def secondPosition (p : Fin 4) : Fin (perimeter kite t023) :=
  ⟨p.val, by
    change p.val < perimeter kitePlan t023
    rw [kite_perimeter.2]
    exact p.isLt⟩

private def sharedIndex (j : Fin 2) : Fin (kite.weight e02) :=
  j.cast (show 2 = kite.weight e02 from rfl)

-- Positions 2 and 3 of the first collar reverse positions 0 and 1 of the second collar.
private theorem shared_order :
    perimSegment kite t012 (firstPosition 2) = segment kite e02 (sharedIndex 1) ∧
      perimSegment kite t012 (firstPosition 3) = segment kite e02 (sharedIndex 0) ∧
      perimSegment kite t023 (secondPosition 0) = segment kite e02 (sharedIndex 0) ∧
      perimSegment kite t023 (secondPosition 1) = segment kite e02 (sharedIndex 1) := by
  obtain ⟨h₂, h₃, h₀, h₁⟩ := kite_perimEquiv
  change perimEquiv (L := kite) (t := t012) (firstPosition 2) = _ at h₂
  change perimEquiv (L := kite) (t := t012) (firstPosition 3) = _ at h₃
  change perimEquiv (L := kite) (t := t023) (secondPosition 0) = _ at h₀
  change perimEquiv (L := kite) (t := t023) (secondPosition 1) = _ at h₁
  have hs : side kite t012 2 = e02 := t012_side_two
  have hs' : side kite t023 0 = e02 := t023_side_zero
  have segment_eq {e e' : EdgeOf kite.base} (h : e = e')
      {i : Fin (kite.weight e)} {j : Fin (kite.weight e')} (hij : i.val = j.val) :
      segment kite e i = segment kite e' j := by
    obtain rfl := h
    exact congrArg (segment kite e) (Fin.ext hij)
  let segmentAt (t : Face kite.base.toPre 2)
      (a : Σ s : Fin 3, Fin (kite.weight (side kite t s))) :=
    segment kite (side kite t a.1) a.2
  exact ⟨(congrArg (segmentAt t012) h₂).trans (segment_eq hs rfl),
    (congrArg (segmentAt t012) h₃).trans (segment_eq hs rfl),
    (congrArg (segmentAt t023) h₀).trans (segment_eq hs' rfl),
    (congrArg (segmentAt t023) h₁).trans (segment_eq hs' rfl)⟩

private def unit {α : Type*} [DecidableEq α] (a x : α) : F := if x = a then 1 else 0

private theorem boundary_unit {n : ℕ} {C : FiniteComplex n} (t : Face C.toPre 2)
    (e : EdgeOf C) :
    (coordinateBoundaryToCycles C.toPre F 1 (unit t)).val e =
      if e.val ⊆ t.val then 1 else 0 := by
  rw [boundary_apply_binary, Fintype.sum_eq_single t]
  · simp [unit]
  · intro s hs
    simp [unit, hs]

private noncomputable abbrev z : Cycle1 kite.base :=
  coordinateBoundaryToCycles kite.base.toPre F 1 (unit t012)

private def band0 : Fin kite.depth := ⟨0, by decide⟩

private def band1 : Fin kite.depth := ⟨1, by decide⟩

private noncomputable abbrev selected : Face (mesh kite).toPre 2 :=
  triEquiv kite ⟨t012, .band band0 false (firstPosition 2)⟩

private noncomputable abbrev outerSegment : EdgeOf (mesh kite) :=
  segment kite e02 (sharedIndex 1)

private noncomputable abbrev diagonal : EdgeOf (mesh kite) :=
  edgeEquiv kite (.inr ⟨t012, .diagonal band0 (firstPosition 2)⟩)

private noncomputable abbrev radial : EdgeOf (mesh kite) :=
  edgeEquiv kite (.inr ⟨t012, .radial band0 (cycNext (firstPosition 2))⟩)

private noncomputable abbrev baseLift : Chain1 (mesh kite) := (liftCycle kite z).val

private noncomputable abbrev fineResidual : Chain1 (mesh kite) :=
  (liftCycle kite z + coordinateBoundaryToCycles (mesh kite).toPre F 1 (unit selected)).val

private theorem base_cost : cost kite.base kite.weight z.val = 4 := by
  unfold cost
  simp only [z, boundary_unit (C := kite.base) t012]
  have hsum :
      ∑ e : EdgeOf kite.base,
        (if (if e.val ⊆ t012.val then (1 : F) else 0) = 0 then 0
          else if e.val = {0, 2} then 2 else 1) =
      ∑ s ∈ kite.base.faces with s.card = 2,
        (if (if s ⊆ t012.val then (1 : F) else 0) = 0 then 0
          else if s = {0, 2} then 2 else 1) :=
    (Finset.sum_subtype (kite.base.faces.filter fun s => s.card = 2)
      (fun s => by rw [Finset.mem_filter, FiniteComplex.mem_toPre])
      (fun s : Finset (Fin 4) => if (if s ⊆ t012.val then (1 : F) else 0) = 0
        then (0 : ℕ) else if s = {0, 2} then 2 else 1)).symm
  rw [show kite.weight = (fun e => if e.val = {0, 2} then 2 else 1) from rfl, hsum]
  decide

private theorem outerSegment_subset : outerSegment.val ⊆ selected.val := by
  change (segment kite e02 (sharedIndex 1)).val ⊆ _
  rw [← shared_order.1, perimSegment_val (L := kite) t012 (firstPosition 2)]
  simp only [selected, triEquiv_band_val (L := kite) t012 band0 false (firstPosition 2)]
  simp only [stripTri, outer, show band0.castSucc = 0 by rfl, ringVertex_zero]
  simp

private theorem diagonal_subset : diagonal.val ⊆ selected.val := by
  simp only [diagonal, selected, edgeEquiv_diagonal_val (L := kite) t012 band0 (firstPosition 2),
    triEquiv_band_val (L := kite) t012 band0 false (firstPosition 2)]
  simp [stripEdge, stripTri, outer]

private theorem radial_subset : radial.val ⊆ selected.val := by
  simp only [radial, selected,
    edgeEquiv_radial_val (L := kite) t012 band0 (cycNext (firstPosition 2)),
    triEquiv_band_val (L := kite) t012 band0 false (firstPosition 2)]
  simp [stripEdge, stripTri, outer]

private theorem diagonal_ne_radial : diagonal ≠ radial := by
  intro h
  have he := Sum.inr.inj ((edgeEquiv kite).injective h)
  have ha : (CollarEdge.diagonal band0 (firstPosition 2) :
      CollarEdge kite.depth (perimeter kite t012)) =
      CollarEdge.radial band0 (cycNext (firstPosition 2)) :=
    eq_of_heq (Sigma.mk.inj_iff.mp he).2
  cases ha

private theorem segment_ne_diagonal : outerSegment ≠ diagonal := by
  intro h
  have he := (edgeEquiv kite).injective h
  cases he

private theorem segment_ne_radial : outerSegment ≠ radial := by
  intro h
  have he := (edgeEquiv kite).injective h
  cases he

private theorem selected_edges :
    (Finset.univ.filter fun e : EdgeOf (mesh kite) => e.val ⊆ selected.val) =
      {outerSegment, diagonal, radial} := by
  classical
  let cofaces := Finset.univ.filter fun e : EdgeOf (mesh kite) => e.val ⊆ selected.val
  have hcard : cofaces.card ≤ 3 := by
    have hle : cofaces.card ≤ (selected.val.powersetCard 2).card := by
      apply Finset.card_le_card_of_injOn Subtype.val
      · intro e he
        exact Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp he).2, e.2.2⟩
      · exact Subtype.val_injective.injOn
    rw [Finset.card_powersetCard, selected.2.2] at hle
    exact hle.trans_eq (by decide)
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;>
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        first | exact outerSegment_subset | exact diagonal_subset | exact radial_subset⟩
  · have hc : ({outerSegment, diagonal, radial} : Finset _).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [segment_ne_diagonal, segment_ne_radial]),
        Finset.card_insert_of_notMem (fun h => diagonal_ne_radial (Finset.mem_singleton.mp h)),
        Finset.card_singleton]
    exact hc ▸ hcard

private theorem lift_values :
    baseLift outerSegment = 1 ∧ baseLift diagonal = 0 ∧ baseLift radial = 0 := by
  refine ⟨?_, liftChain_private (L := kite) z.val t012 _,
    liftChain_private (L := kite) z.val t012 _⟩
  change liftChain kite z.val (segment kite e02 (sharedIndex 1)) = 1
  rw [liftChain_segment (L := kite) z.val e02 (sharedIndex 1)]
  change (coordinateBoundaryToCycles kite.base.toPre F 1 (unit t012)).val e02 = 1
  rw [boundary_unit (C := kite.base) t012 e02]
  decide

private theorem fine_support :
    (Finset.univ.filter fun e => fineResidual e ≠ 0) =
      insert diagonal (insert radial ((Finset.univ.filter fun e => baseLift e ≠ 0).erase
        outerSegment)) := by
  classical
  obtain ⟨hs, hd, hr⟩ := lift_values
  ext e
  have hb : e.val ⊆ selected.val ↔
      e = outerSegment ∨ e = diagonal ∨ e = radial := by
    have he := Finset.ext_iff.mp selected_edges e
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] using he
  simp only [fineResidual, Submodule.coe_add, Pi.add_apply, boundary_unit, hb,
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
  by_cases he : e = outerSegment
  · subst e
    simp [hs, segment_ne_diagonal, segment_ne_radial, CharTwo.add_self_eq_zero]
  by_cases he' : e = diagonal
  · subst e
    simp [hd]
  by_cases he'' : e = radial
  · subst e
    simp [hr]
  simp [he, he', he'']

private theorem fine_cost : cost (mesh kite) (fun _ => 1) fineResidual = 5 := by
  rw [cost_one, fine_support]
  obtain ⟨hs, hd, hr⟩ := lift_values
  have hsupp : (Finset.univ.filter fun e => baseLift e ≠ 0).card = 4 := by
    rw [← cost_one, lift_cost, base_cost]
  rw [Finset.card_insert_of_notMem (by
    simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun h => h.elim diagonal_ne_radial (fun h => h.2 hd)),
    Finset.card_insert_of_notMem (by simp [hr]),
    Finset.card_erase_of_mem (by simp [hs]), hsupp]

private theorem zero_band_one (t : Face kite.base.toPre 2) (inner : Bool)
    (p : Fin (perimeter kite t)) :
    unit selected (triEquiv kite ⟨t, .band band1 inner p⟩) = 0 := by
  have hne : (⟨t, .band band1 inner p⟩ : TriLabel kite) ≠
      ⟨t012, .band band0 false (firstPosition 2)⟩ := by
    rintro h
    have ht := congrArg Sigma.fst h
    obtain rfl := ht
    have ha := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    exact (by decide : band1 ≠ band0) (CollarTri.band.inj ha).1
  exact ite_eq_right (fun h => hne ((triEquiv kite).injective h))

private theorem band_one_clean (t : Face kite.base.toPre 2) (p : Fin (perimeter kite t)) :
    fineResidual (edgeEquiv kite (.inr ⟨t, .radial band1 p⟩)) = 0 ∧
      fineResidual (edgeEquiv kite (.inr ⟨t, .diagonal band1 p⟩)) = 0 := by
  constructor
  · simp only [fineResidual, lift_add_boundary_radial (L := kite) z (unit selected) t band1 p,
      zero_band_one, add_zero]
  · simp only [fineResidual, lift_add_boundary_diagonal (L := kite) z (unit selected) t band1 p,
      zero_band_one, add_zero]

private noncomputable def kiteRounded (t : Face kite.base.toPre 2) : F :=
  unit selected (triEquiv kite ⟨t, .band band1 false
    ⟨0, by have := three_le_perimeter kite t; omega⟩⟩)

-- Reading the clean band 1 of each collar gives a base filling with weighted cost four.
example :
    cost (mesh kite) (fun _ => 1) fineResidual = 5 ∧
      (∀ (t : Face kite.base.toPre 2) (p : Fin (perimeter kite t)),
        fineResidual (edgeEquiv kite (.inr ⟨t, .radial band1 p⟩)) = 0 ∧
        fineResidual (edgeEquiv kite (.inr ⟨t, .diagonal band1 p⟩)) = 0) ∧
      (∀ t, kiteRounded t = 0) ∧
      cost kite.base kite.weight
        (z + coordinateBoundaryToCycles kite.base.toPre F 1 kiteRounded).val = 4 ∧
      attainable (mesh kite) (fun _ => 1) (liftCycle kite z) 4 := by
  have hround (t : Face kite.base.toPre 2) : kiteRounded t = 0 :=
    zero_band_one t false _
  have hzero : kiteRounded = 0 := funext hround
  refine ⟨fine_cost, band_one_clean, hround, ?_, ?_⟩
  · simpa only [hzero, map_zero, add_zero] using base_cost
  · apply (collar_iff kite z 4 (by decide)).mpr
    refine (attainable_iff_filling kite.base kite.weight z 4).mpr ⟨kiteRounded, ?_⟩
    simp only [hzero, Matrix.mulVec_zero, add_zero]
    exact base_cost.le

end TDA.Simplicial.InternalRoundingKiteFixtures
