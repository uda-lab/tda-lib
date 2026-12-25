import TDA.Simplicial.Localization.Rounding
import TDA.Simplicial.Localization.BasicExamples
import TDA.Simplicial.Localization.SubdivisionExamples

set_option autoImplicit false

open TDA.Simplicial TDA.Simplicial.Localization
open TDA.Simplicial.InternalSubdivisionFixtures (heavy tri3Face heavy_perimeter heavy_triangles)
open TDA.Simplicial.Patch (cycNext cycNext_val)
open scoped Matrix

namespace TDA.Simplicial.InternalRoundingFixtures

private noncomputable abbrev after {n : ℕ} {C : FiniteComplex n} (z : Cycle1 C)
    (x : Face C.toPre 2 → F) : Cycle1 C :=
  z + coordinateBoundaryToCycles C.toPre F 1 x

private noncomputable abbrev triangleReference : Cycle1 heavy.base :=
  coordinateBoundaryToCycles heavy.base.toPre F 1 (fun _ => 1)

-- The twelve fine triangles have coefficient one, and the only band is band zero.
example :
    Fintype.card (Face (mesh heavy).toPre 2) = 12 ∧
      (∀ b : Fin heavy.depth, b.val = 0) ∧
      cost (mesh heavy) (fun _ => 1) (after (liftCycle heavy triangleReference) (fun _ => 1)).val =
        0 ∧
      ∃ x : Face heavy.base.toPre 2 → F, cost heavy.base heavy.weight
        (after triangleReference x).val = 0 := by
  have hlift : liftFaces heavy (fun _ => 1) = fun _ => 1 := by
    funext σ
    obtain ⟨⟨t, a⟩, rfl⟩ := (triEquiv heavy).surjective σ
    exact liftFaces_apply (fun _ => 1) t a
  have hzero : after (liftCycle heavy triangleReference) (fun _ => 1) = 0 := by
    change liftCycle heavy (coordinateBoundaryToCycles heavy.base.toPre F 1 (fun _ => 1)) +
      coordinateBoundaryToCycles (mesh heavy).toPre F 1 (fun _ => 1) = 0
    rw [lift_boundary, hlift]
    apply Subtype.ext
    rw [Submodule.coe_add, Submodule.coe_zero]
    funext e
    exact CharTwo.add_self_eq_zero
      ((coordinateBoundaryToCycles (mesh heavy).toPre F 1 (fun _ => 1)).val e)
  have hfine : cost (mesh heavy) (fun _ => 1)
      (after (liftCycle heavy triangleReference) (fun _ => 1)).val = 0 := by
    rw [hzero]
    exact cost_zero _ _
  obtain ⟨x, hx⟩ := round_cost heavy triangleReference (fun _ => 1) (by rw [hfine]; decide)
  refine ⟨heavy_triangles, fun b => ?_, hfine, x, ?_⟩
  · have hb := b.isLt
    change b.val < 1 at hb
    omega
  · rw [hfine] at hx
    exact Nat.eq_zero_of_le_zero hx

private def loop : Plan 3 where
  base := InternalLocalizationFixtures.unfilled
  dim := by decide
  weight e := if e.val = {0, 2} then 2 else 1
  positive e := by split <;> decide
  depth := 5
  depth_pos := by decide

private noncomputable abbrev loopReference : Cycle1 loop.base :=
  InternalLocalizationFixtures.onesCycle loop.base InternalLocalizationFixtures.unfilled_skel

private theorem loop_reference_cost : cost loop.base loop.weight loopReference.val = 4 := by
  let g (s : Finset (Fin 3)) : ℕ :=
    if (1 : F) = 0 then 0 else if s = {0, 2} then 2 else 1
  have h (s : Finset (Fin 3)) :
      s ∈ loop.base.faces.filter (fun s => s.card = 2) ↔
        s ∈ loop.base.toPre ∧ s.card = 2 := by
    rw [Finset.mem_filter, FiniteComplex.mem_toPre]
  change (∑ e : EdgeOf loop.base, g e.val) = 4
  rw [← Finset.sum_subtype _ h g]
  decide

private theorem loop_no_triangles (t : Face loop.base.toPre 2) : False := by
  have h : ∀ s ∈ loop.base.faces, s.card ≠ 3 := by decide
  exact h t.val t.2.1 t.2.2

private theorem loop_not_attainable : ¬ attainable loop.base loop.weight loopReference 3 := by
  intro h
  obtain ⟨x, hx⟩ := (attainable_iff_filling loop.base loop.weight loopReference 3).mp h
  have hx' : x = 0 := funext fun t => (loop_no_triangles t).elim
  rw [hx', Matrix.mulVec_zero, add_zero, loop_reference_cost] at hx
  omega

-- Every fine edge is a segment and every segment has zero triangle cofaces.
example (e : EdgeOf loop.base) (j : Fin (loop.weight e)) :
    (Finset.univ.filter fun σ : Face (mesh loop).toPre 2 => (segment loop e j).1 ⊆ σ.1).card =
      0 := by
  rw [card_segment_cofaces]
  rw [Finset.filter_false_of_mem]
  · rfl
  · exact fun t _ => (loop_no_triangles t).elim

example :
    cost loop.base loop.weight loopReference.val = 4 ∧
      cost (mesh loop) (fun _ => 1) (liftCycle loop loopReference).val = 4 ∧
      ¬ attainable loop.base loop.weight loopReference 3 ∧
      ¬ attainable (mesh loop) (fun _ => 1) (liftCycle loop loopReference) 3 ∧
      attainable loop.base loop.weight loopReference 4 ∧
      attainable (mesh loop) (fun _ => 1) (liftCycle loop loopReference) 4 := by
  have hfour : attainable loop.base loop.weight loopReference 4 := by
    simpa only [loop_reference_cost] using attainable_self loop.base loop.weight loopReference
  exact ⟨loop_reference_cost, (lift_cost loopReference).trans loop_reference_cost,
    loop_not_attainable, fun h => loop_not_attainable ((collar_iff loop _ 3 (by decide)).mp h),
    hfour, (collar_iff loop _ 4 (by decide)).mpr hfour⟩

example :
    let L := InternalSubdivisionFixtures.emptyPlan 0
    attainable L.base L.weight 0 0 ∧ attainable (mesh L) (fun _ => 1) (liftCycle L 0) 0 := by
  dsimp only
  let L := InternalSubdivisionFixtures.emptyPlan 0
  have h : attainable L.base L.weight 0 0 := by
    simpa only [Submodule.coe_zero, cost_zero] using attainable_self L.base L.weight 0
  exact ⟨h, (collar_iff L 0 0 (by decide)).mpr h⟩

private def capPlan : Plan 3 := { heavy with depth := 5, depth_pos := by decide }

private abbrev capTriangle : Face capPlan.base.toPre 2 := tri3Face heavy rfl

private def capBand : Fin capPlan.depth := ⟨4, by decide⟩

private def capValue : TriLabel capPlan → F
  | ⟨_, .cap _⟩ => 1
  | ⟨_, .band _ _ _⟩ => 0

private noncomputable def capOnly (σ : Face (mesh capPlan).toPre 2) : F :=
  capValue ((triEquiv capPlan).symm σ)

private theorem capOnly_cap (t : Face capPlan.base.toPre 2) (p : Fin (perimeter capPlan t)) :
    capOnly (triEquiv capPlan ⟨t, .cap p⟩) = 1 := by
  simp only [capOnly, Equiv.symm_apply_apply, capValue]

private theorem capOnly_band (t : Face capPlan.base.toPre 2) (j : Fin capPlan.depth)
    (inner : Bool) (p : Fin (perimeter capPlan t)) :
    capOnly (triEquiv capPlan ⟨t, .band j inner p⟩) = 0 := by
  simp only [capOnly, Equiv.symm_apply_apply, capValue]

private noncomputable abbrev capResidual : Chain1 (mesh capPlan) :=
  (coordinateBoundaryToCycles (mesh capPlan).toPre F 1 capOnly).val

private theorem cap_after :
    (after (liftCycle capPlan 0) capOnly).val = capResidual := by
  simp only [after, map_zero, zero_add]

private theorem cap_perimeter_zero (e : EdgeOf capPlan.base) (j : Fin (capPlan.weight e)) :
    capResidual (segment capPlan e j) = 0 := by
  simp only [capResidual, boundary_segment (L := capPlan) capOnly e j, capOnly_band, ite_self,
    Finset.sum_const_zero]

private theorem cap_private_value (t : Face capPlan.base.toPre 2)
    (a : CollarEdge capPlan.depth (perimeter capPlan t)) :
    capResidual (edgeEquiv capPlan (.inr ⟨t, a⟩)) =
      match a with
      | .ring j _ => if j = capBand then 1 else 0
      | _ => 0 := by
  cases a with
  | diagonal j i =>
    simp only [capResidual, boundary_diagonal (L := capPlan) capOnly t j i, capOnly_band,
      add_zero]
  | radial j i =>
    simp only [capResidual, boundary_radial (L := capPlan) capOnly t j i, capOnly_band, add_zero]
  | spoke i =>
    simp only [capResidual, boundary_spoke (L := capPlan) capOnly t i, capOnly_cap]
    decide
  | ring j i =>
    by_cases h : j = capBand
    · subst j
      simp only [capResidual, boundary_ring_last (L := capPlan) capOnly t capBand (by decide) i,
        capOnly_band, capOnly_cap, zero_add, ite_true]
    · have hj : j.val + 1 < capPlan.depth := by
        have hne : j.val ≠ 4 := fun he => h (Fin.ext he)
        have hj := j.isLt
        change j.val < 5 at hj
        change j.val + 1 < 5
        omega
      simp only [capResidual, boundary_ring_of_lt (L := capPlan) capOnly t j hj i, capOnly_band,
        add_zero, ite_eq_right h]

private theorem cap_cost : cost (mesh capPlan) (fun _ => 1) capResidual = 4 := by
  classical
  have ht (t : Face capPlan.base.toPre 2) : t = capTriangle := by
    apply Subtype.ext
    have h : ∀ s ∈ capPlan.base.faces, s.card = 3 → s = capTriangle.val := by decide
    exact h t.val t.2.1 t.2.2
  let lastRing : Fin (perimeter capPlan capTriangle) ↪ EdgeOf (mesh capPlan) :=
    ⟨fun p => edgeEquiv capPlan (.inr ⟨capTriangle, .ring capBand p⟩), by
      intro p q h
      simpa using Sum.inr.inj ((edgeEquiv capPlan).injective h)⟩
  have hsupport : (Finset.univ.filter fun e => capResidual e ≠ 0) =
      Finset.univ.map lastRing := by
    ext e
    obtain ⟨label, rfl⟩ := (edgeEquiv capPlan).surjective e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    change _ ↔ ∃ p, edgeEquiv capPlan (.inr ⟨capTriangle, .ring capBand p⟩) =
      edgeEquiv capPlan label
    simp only [(edgeEquiv capPlan).injective.eq_iff]
    rcases label with ⟨e, j⟩ | ⟨t, a⟩
    · rw [edgeEquiv_inl, cap_perimeter_zero]
      simp
    · obtain rfl := ht t
      cases a with
      | ring j p =>
        by_cases h : j = capBand
        · subst j
          simp [cap_private_value]
        · simp [cap_private_value, h, Ne.symm h]
      | diagonal j p => simp [cap_private_value]
      | radial j p => simp [cap_private_value]
      | spoke p => simp [cap_private_value]
  rw [cost_one, hsupport, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  exact heavy_perimeter

private def capChosenBand : Fin capPlan.depth := ⟨0, by decide⟩

private noncomputable def capRounded (t : Face capPlan.base.toPre 2) : F :=
  capOnly (triEquiv capPlan ⟨t, .band capChosenBand false
    ⟨0, by have := three_le_perimeter capPlan t; omega⟩⟩)

-- Band 0 supplies the rounded coefficient even though the last ring has nonzero residual.
example :
    cost (mesh capPlan) (fun _ => 1) (after (liftCycle capPlan 0) capOnly).val = 4 ∧
      (∀ p, capResidual (perimSegment capPlan capTriangle p) = 0) ∧
      (∃ σ τ, capOnly σ ≠ capOnly τ) ∧
      (∀ (t : Face capPlan.base.toPre 2) (i : Fin (perimeter capPlan t)),
        capResidual (edgeEquiv capPlan (.inr ⟨t, .radial capChosenBand i⟩)) = 0 ∧
        capResidual (edgeEquiv capPlan (.inr ⟨t, .diagonal capChosenBand i⟩)) = 0) ∧
      (∀ t, capRounded t = 0) ∧
      cost capPlan.base capPlan.weight (after 0 capRounded).val = 0 := by
  have hround (t : Face capPlan.base.toPre 2) : capRounded t = 0 :=
    capOnly_band t capChosenBand false _
  refine ⟨by rw [cap_after, cap_cost], fun p => cap_perimeter_zero _ _, ?_, ?_, hround, ?_⟩
  · let p : Fin (perimeter capPlan capTriangle) := ⟨0, by
      change 0 < perimeter heavy (tri3Face heavy rfl)
      rw [heavy_perimeter]
      decide⟩
    refine ⟨triEquiv capPlan ⟨capTriangle, .cap p⟩,
      triEquiv capPlan ⟨capTriangle, .band capBand false p⟩, ?_⟩
    rw [capOnly_cap, capOnly_band]
    decide
  · intro t i
    exact ⟨cap_private_value t (.radial capChosenBand i),
      cap_private_value t (.diagonal capChosenBand i)⟩
  · have hzero : capRounded = 0 := funext hround
    simp only [after, hzero, map_zero, add_zero, Submodule.coe_zero, cost_zero]

private theorem cap_perimeter : perimeter capPlan capTriangle = 4 := heavy_perimeter

private def capPosition (i : Fin 4) : Fin (perimeter capPlan capTriangle) :=
  i.cast cap_perimeter.symm

-- At position 0, the spoke joins cap 3 to cap 0, which cancel over F₂.
example :
    cycNext (capPosition 3) = capPosition 0 ∧
      capResidual (edgeEquiv capPlan (.inr ⟨capTriangle, .spoke (capPosition 0)⟩)) = 0 := by
  have hnext : cycNext (capPosition 3) = capPosition 0 := by
    apply Fin.ext
    rw [cycNext_val]
    change (3 + 1) % perimeter capPlan capTriangle = 0
    rw [cap_perimeter]
  refine ⟨hnext, ?_⟩
  have hprev : (finRotate (perimeter capPlan capTriangle)).symm
      (capPosition 0) = capPosition 3 := (Equiv.symm_apply_eq _).mpr hnext.symm
  simp only [capResidual, boundary_spoke (L := capPlan) capOnly capTriangle (capPosition 0),
    hprev, capOnly_cap]
  decide

end TDA.Simplicial.InternalRoundingFixtures
