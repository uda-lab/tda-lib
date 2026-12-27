import TDA.Simplicial.Localization.Lift
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

/-!
# Rounding a low-cost filling on a collar subdivision

In each collar, a band with zero radial and diagonal residuals supplies one old triangle
coefficient. A segment of a supported old edge is charged either to itself or to the first
nonzero residual along a column of an incident collar. The columns for distinct segments in
a collar cross disjoint private edges.
-/

open TDA.Simplicial.Patch (cycNext cycNext_val)
open scoped Matrix

namespace TDA.Simplicial.Localization

variable {n : ℕ} {L : Plan n}

private noncomputable abbrev residual {m : ℕ} {C : FiniteComplex m} (z : Cycle1 C)
    (x : Face C.toPre 2 → F) : Chain1 C :=
  (z + coordinateBoundaryToCycles C.toPre F 1 x).val

private noncomputable abbrev bandCoeff (y : Face (mesh L).toPre 2 → F) (t : Face L.base.toPre 2)
    (j : Fin L.depth) (inner : Bool) (i : Fin (perimeter L t)) : F :=
  y (triEquiv L ⟨t, .band j inner i⟩)

private noncomputable abbrev privateEdge (t : Face L.base.toPre 2)
    (a : CollarEdge L.depth (perimeter L t)) : EdgeOf (mesh L) :=
  edgeEquiv L (.inr ⟨t, a⟩)

private def bandEdge {D m : ℕ} (j : Fin D) (i : Fin m) (radial : Bool) : CollarEdge D m :=
  if radial then .radial j i else .diagonal j i

private def bandIndex {D m : ℕ} : CollarEdge D m → Option (Fin D)
  | .ring j _ | .radial j _ | .diagonal j _ => some j
  | .spoke _ => none

private def cleanBand (r : Chain1 (mesh L)) (t : Face L.base.toPre 2) (j : Fin L.depth) : Prop :=
  ∀ i : Fin (perimeter L t), ∀ radial : Bool, r (privateEdge t (bandEdge j i radial)) = 0

private theorem exists_cleanBand (r : Chain1 (mesh L)) (t : Face L.base.toPre 2)
    (h : cost (mesh L) (fun _ => 1) r < L.depth) : ∃ j, cleanBand r t j := by
  classical
  by_contra! hnone
  have bad (j : Fin L.depth) :
      ∃ i : Fin (perimeter L t), ∃ radial, r (privateEdge t (bandEdge j i radial)) ≠ 0 := by
    simpa only [cleanBand, not_forall] using hnone j
  choose i radial hbad using bad
  have hcard : (Finset.univ : Finset (Fin L.depth)).card ≤
      (Finset.univ.filter fun e => r e ≠ 0).card := by
    apply Finset.card_le_card_of_injOn (fun j => privateEdge t (bandEdge j (i j) (radial j)))
    · intro j _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad j⟩
    · intro j _ k _ hjk
      have hlabel : bandEdge j (i j) (radial j) = bandEdge k (i k) (radial k) := by
        simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using
          Sum.inr.inj ((edgeEquiv L).injective hjk)
      have hi := congrArg bandIndex hlabel
      cases hj : radial j <;> cases hk : radial k <;>
        simpa [bandEdge, bandIndex, hj, hk] using hi
  rw [Finset.card_univ, Fintype.card_fin, ← cost_one] at hcard
  exact (Nat.not_lt_of_ge hcard) h

private theorem cleanBand_eq (z : Cycle1 L.base) (y : Face (mesh L).toPre 2 → F)
    (t : Face L.base.toPre 2) (b : Fin L.depth)
    (hc : cleanBand (residual (liftCycle L z) y) t b)
    (i i₀ : Fin (perimeter L t)) :
    bandCoeff y t b false i = bandCoeff y t b false i₀ ∧
      bandCoeff y t b true i = bandCoeff y t b false i₀ := by
  have diagonal (p : Fin (perimeter L t)) :
      bandCoeff y t b false p = bandCoeff y t b true p := by
    have hp := hc p false
    change residual (liftCycle L z) y (privateEdge t (.diagonal b p)) = 0 at hp
    simp only [residual, privateEdge, lift_add_boundary_diagonal (L := L) z y t b p] at hp
    exact (CharTwo.add_eq_zero (R := F)).mp hp
  have radial (p : Fin (perimeter L t)) :
      bandCoeff y t b true p = bandCoeff y t b false ((finRotate _).symm p) := by
    have hp := hc p true
    change residual (liftCycle L z) y (privateEdge t (.radial b p)) = 0 at hp
    simp only [residual, privateEdge, lift_add_boundary_radial (L := L) z y t b p] at hp
    exact (CharTwo.add_eq_zero (R := F)).mp hp
  have fromZero (p : ℕ) (hp : p < perimeter L t) :
      bandCoeff y t b false ⟨p, hp⟩ =
        bandCoeff y t b false ⟨0, by have := three_le_perimeter L t; omega⟩ := by
    induction p with
    | zero => rfl
    | succ p ih =>
      have hp' : p < perimeter L t := by omega
      have hnext : cycNext (⟨p, hp'⟩ : Fin (perimeter L t)) = ⟨p + 1, hp⟩ := by
        apply Fin.ext
        rw [cycNext_val, Nat.mod_eq_of_lt hp]
      have hprev : (finRotate (perimeter L t)).symm ⟨p + 1, hp⟩ = ⟨p, hp'⟩ :=
        (Equiv.symm_apply_eq _).mpr hnext.symm
      refine (diagonal _).trans ((radial _).trans ?_)
      rw [hprev]
      exact ih hp'
  have h := (fromZero i.val i.isLt).trans (fromZero i₀.val i₀.isLt).symm
  exact ⟨h, (diagonal i).symm.trans h⟩

private def pathEdge {D m : ℕ} (j : Fin D) (i : Fin m) (ring : Bool) : CollarEdge D m :=
  if ring then .ring j i else .diagonal j i

private theorem outer_eq_of_zero_path (z : Cycle1 L.base) (y : Face (mesh L).toPre 2 → F)
    (t : Face L.base.toPre 2) (i : Fin (perimeter L t)) (b : ℕ) (hb : b < L.depth)
    (hzero : ∀ j : Fin L.depth, j.val < b → ∀ ring,
      residual (liftCycle L z) y (privateEdge t (pathEdge j i ring)) = 0) :
    bandCoeff y t ⟨0, L.depth_pos⟩ false i = bandCoeff y t ⟨b, hb⟩ false i := by
  induction b with
  | zero => rfl
  | succ b ih =>
    let j : Fin L.depth := ⟨b, by omega⟩
    have hj : j.val < b.succ := Nat.lt_succ_self _
    have hd := hzero j hj false
    have hr := hzero j hj true
    change residual (liftCycle L z) y (privateEdge t (.diagonal j i)) = 0 at hd
    change residual (liftCycle L z) y (privateEdge t (.ring j i)) = 0 at hr
    simp only [residual, privateEdge, lift_add_boundary_diagonal (L := L) z y t j i] at hd
    simp only [residual, privateEdge, lift_add_boundary_ring_of_lt (L := L) z y t j hb i] at hr
    exact (ih j.isLt fun k hk ring => hzero k (Nat.lt_succ_of_lt hk) ring).trans
      (((CharTwo.add_eq_zero (R := F)).mp hd).trans ((CharTwo.add_eq_zero (R := F)).mp hr))

private def crossingIndex {D : ℕ} (j : Fin D) (ring : Bool) : ℕ :=
  2 * j.val + if ring then 1 else 0

private theorem first_path_change (z : Cycle1 L.base) (y : Face (mesh L).toPre 2 → F)
    (t : Face L.base.toPre 2) (i : Fin (perimeter L t)) (b : Fin L.depth)
    (h : bandCoeff y t ⟨0, L.depth_pos⟩ false i ≠ bandCoeff y t b false i) :
    ∃ (j : Fin L.depth) (ring : Bool), j.val < b.val ∧
      residual (liftCycle L z) y (privateEdge t (pathEdge j i ring)) ≠ 0 ∧
      ∀ (k : Fin L.depth) (next : Bool), crossingIndex k next < crossingIndex j ring →
        residual (liftCycle L z) y (privateEdge t (pathEdge k i next)) = 0 := by
  classical
  let ChangesAt (pos : ℕ) := ∃ (j : Fin L.depth) (ring : Bool),
    j.val < b.val ∧ crossingIndex j ring = pos ∧
      residual (liftCycle L z) y (privateEdge t (pathEdge j i ring)) ≠ 0
  have changeExists : ∃ pos, ChangesAt pos := by
    by_contra! hn
    apply h
    apply outer_eq_of_zero_path z y t i b.val b.isLt
    intro j hj ring
    by_contra hz
    exact hn _ ⟨j, ring, hj, rfl, hz⟩
  obtain ⟨j, ring, hj, hindex, hnonzero⟩ := Nat.find_spec changeExists
  refine ⟨j, ring, hj, hnonzero, fun k next hbefore => ?_⟩
  have hk : k.val < b.val := by
    cases ring <;> cases next <;> simp [crossingIndex] at hbefore <;> omega
  by_contra hz
  exact Nat.find_min changeExists (hindex ▸ hbefore) ⟨k, next, hk, rfl, hz⟩

private theorem exists_mismatched_incidence (z : Cycle1 L.base)
    (y : Face (mesh L).toPre 2 → F) (x : Face L.base.toPre 2 → F)
    (e : EdgeOf L.base) (j : Fin (L.weight e))
    (hold : residual z x e ≠ 0) (hfine : residual (liftCycle L z) y (segment L e j) = 0) :
    ∃ (t : Face L.base.toPre 2) (i : Fin (perimeter L t)),
      perimSegment L t i = segment L e j ∧
        bandCoeff y t ⟨0, L.depth_pos⟩ false i ≠ x t := by
  by_contra! hn
  apply hold
  rw [← hfine]
  simp only [residual, lift_add_boundary_segment (L := L) z y e j]
  rw [Submodule.coe_add, Pi.add_apply, boundary_apply_binary]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht : e.val ⊆ t.val
  · obtain ⟨i, hi, unique⟩ := existsUnique_perimSegment_eq ht j
    rw [ite_eq_left ht, Finset.sum_eq_single i
      (fun p _ hp => ite_eq_right (fun h => hp (unique p h))) (by simp),
      ite_eq_left hi]
    exact (hn t i hi).symm
  · rw [ite_eq_right ht]
    exact (Finset.sum_eq_zero fun p _ => ite_eq_right (perimSegment_ne_segment ht p j)).symm

private def collarPosition {D m : ℕ} : CollarEdge D m → Fin m
  | .ring _ i | .radial _ i | .diagonal _ i | .spoke i => i

private noncomputable def perimeterOrigin (L : Plan n) (e : EdgeOf (mesh L)) :
    (Σ e : EdgeOf L.base, Fin (L.weight e)) ⊕
      (Σ t : Face L.base.toPre 2, Fin (perimeter L t)) :=
  match (edgeEquiv L).symm e with
  | .inl a => .inl a
  | .inr ⟨t, a⟩ => .inr ⟨t, collarPosition a⟩

/-- Crossings recover their private column, making distinct columns edge-disjoint. -/
private theorem perimeterOrigin_pathEdge (t : Face L.base.toPre 2) (j : Fin L.depth)
    (i : Fin (perimeter L t)) (ring : Bool) :
    perimeterOrigin L (privateEdge t (pathEdge j i ring)) = .inr ⟨t, i⟩ := by
  rw [perimeterOrigin, Equiv.symm_apply_apply]
  cases ring <;> rfl

private noncomputable def representedSegment (L : Plan n) (e : EdgeOf (mesh L)) :
    EdgeOf (mesh L) :=
  match perimeterOrigin L e with
  | .inl ⟨e, j⟩ => segment L e j
  | .inr ⟨t, i⟩ => perimSegment L t i

private theorem representedSegment_segment (e : EdgeOf L.base) (j : Fin (L.weight e)) :
    representedSegment L (segment L e j) = segment L e j := by
  change representedSegment L (edgeEquiv L (.inl ⟨e, j⟩)) = segment L e j
  rw [representedSegment, perimeterOrigin, Equiv.symm_apply_apply]

private theorem representedSegment_pathEdge (t : Face L.base.toPre 2) (j : Fin L.depth)
    (i : Fin (perimeter L t)) (ring : Bool) :
    representedSegment L (privateEdge t (pathEdge j i ring)) = perimSegment L t i := by
  rw [representedSegment, perimeterOrigin_pathEdge]

private theorem exists_charge (z : Cycle1 L.base) (y : Face (mesh L).toPre 2 → F)
    (band : Face L.base.toPre 2 → Fin L.depth)
    (x : Face L.base.toPre 2 → F)
    (hx : ∀ t, ∀ i, bandCoeff y t (band t) false i = x t)
    (e : EdgeOf L.base) (j : Fin (L.weight e)) (hold : residual z x e ≠ 0) :
    ∃ q, residual (liftCycle L z) y q ≠ 0 ∧ representedSegment L q = segment L e j := by
  by_cases hfine : residual (liftCycle L z) y (segment L e j) = 0
  · obtain ⟨t, i, hi, hne⟩ := exists_mismatched_incidence z y x e j hold hfine
    obtain ⟨k, ring, -, hq, -⟩ :=
      first_path_change z y t i (band t) (by simpa only [hx] using hne)
    exact ⟨_, hq, (representedSegment_pathEdge t k i ring).trans hi⟩
  · exact ⟨_, hfine, representedSegment_segment e j⟩

/-- `round_cost` with the coefficients of the base filling: its value on each old triangle `t` is
the common value of the fine filling on all triangles of one band of the collar of `t`. -/
theorem exists_band_round_cost (L : Plan n) (z : Cycle1 L.base) (y : Face (mesh L).toPre 2 → F)
    (h : cost (mesh L) (fun _ => 1)
      (liftCycle L z + coordinateBoundaryToCycles (mesh L).toPre F 1 y).val < L.depth) :
    ∃ x : Face L.base.toPre 2 → F,
      (∀ t, ∃ j : Fin L.depth, ∀ inner i, y (triEquiv L ⟨t, .band j inner i⟩) = x t) ∧
      cost L.base L.weight (z + coordinateBoundaryToCycles L.base.toPre F 1 x).val ≤
        cost (mesh L) (fun _ => 1)
          (liftCycle L z + coordinateBoundaryToCycles (mesh L).toPre F 1 y).val := by
  classical
  choose band hband using fun t => exists_cleanBand (residual (liftCycle L z) y) t h
  let x (t : Face L.base.toPre 2) : F :=
    bandCoeff y t (band t) false ⟨0, by have := three_le_perimeter L t; omega⟩
  have hband_eq (t : Face L.base.toPre 2) (i : Fin (perimeter L t)) :=
    cleanBand_eq z y t (band t) (hband t) i
      ⟨0, by have := three_le_perimeter L t; omega⟩
  have hx (t : Face L.base.toPre 2) (i : Fin (perimeter L t)) :
      bandCoeff y t (band t) false i = x t := (hband_eq t i).1
  refine ⟨x, fun t => ⟨band t, fun inner i => ?_⟩, ?_⟩
  · cases inner
    · exact (hband_eq t i).1
    · exact (hband_eq t i).2
  let support := Finset.univ.filter fun e : EdgeOf L.base => residual z x e ≠ 0
  let segments := support.sigma fun e => (Finset.univ : Finset (Fin (L.weight e)))
  have hsegments : segments.card = cost L.base L.weight (residual z x) := by
    simp only [segments, Finset.card_sigma, Finset.card_univ, Fintype.card_fin]
    dsimp only [support]
    rw [Finset.sum_filter, cost]
    exact Finset.sum_congr rfl fun e _ => by by_cases he : residual z x e = 0 <;> simp [he]
  let fineSupport := Finset.univ.filter fun q => residual (liftCycle L z) y q ≠ 0
  have select (a : Σ e : EdgeOf L.base, Fin (L.weight e)) (ha : a ∈ segments) :
      ∃ q, q ∈ fineSupport ∧ representedSegment L q = segment L a.1 a.2 := by
    have he := (Finset.mem_filter.mp (Finset.mem_sigma.mp ha).1).2
    obtain ⟨q, hq, heq⟩ := exists_charge z y band x hx a.1 a.2 he
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, heq⟩
  choose charge hmem hrepr using select
  let f (a : Σ e : EdgeOf L.base, Fin (L.weight e)) :=
    if ha : a ∈ segments then charge a ha else segment L a.1 a.2
  change cost L.base L.weight (residual z x) ≤ cost (mesh L) (fun _ => 1) _
  rw [← hsegments, cost_one]
  apply Finset.card_le_card_of_injOn f
  · intro a ha
    change a ∈ segments at ha
    change f a ∈ fineSupport
    rw [show f a = charge a ha by simp only [f, dite_eq_left ha]]
    exact hmem a ha
  · intro a ha b hb hab
    change a ∈ segments at ha
    change b ∈ segments at hb
    have heq : charge a ha = charge b hb := by
      simpa only [f, dite_eq_left ha, dite_eq_left hb] using hab
    apply segment_injective L
    calc
      segment L a.1 a.2 = representedSegment L (charge a ha) := (hrepr a ha).symm
      _ = representedSegment L (charge b hb) := congrArg _ heq
      _ = segment L b.1 b.2 := hrepr b hb

/-- Round any fine filling with unit-weight residual cost strictly below the collar depth to a
base filling whose weighted residual cost is at most the fine residual cost. -/
theorem round_cost (L : Plan n) (z : Cycle1 L.base) (y : Face (mesh L).toPre 2 → F)
    (h : cost (mesh L) (fun _ => 1)
      (liftCycle L z + coordinateBoundaryToCycles (mesh L).toPre F 1 y).val < L.depth) :
    ∃ x : Face L.base.toPre 2 → F,
      cost L.base L.weight (z + coordinateBoundaryToCycles L.base.toPre F 1 x).val ≤
        cost (mesh L) (fun _ => 1)
          (liftCycle L z + coordinateBoundaryToCycles (mesh L).toPre F 1 y).val :=
  (exists_band_round_cost L z y h).imp fun _ => And.right

/-- Below the collar depth, the unit-weight subdivision and the weighted base have equivalent
attainability of a binary support threshold, for the lifted and original references. -/
theorem collar_iff (L : Plan n) (z : Cycle1 L.base) (k : ℕ) (hk : k < L.depth) :
    attainable (mesh L) (fun _ => 1) (liftCycle L z) k ↔
      attainable L.base L.weight z k := by
  refine ⟨?_, lift_attainable L z k⟩
  intro h
  obtain ⟨y, hy⟩ := (attainable_iff_filling (mesh L) _ _ k).mp h
  have heq {m : ℕ} {C : FiniteComplex m} (w : Cycle1 C) (x : Face C.toPre 2 → F) :
      residual w x = w.val + boundaryMatrix C.toPre F 1 *ᵥ x := by
    change (w + coordinateBoundaryToCycles C.toPre F 1 x).val = _
    rw [Submodule.coe_add, coordinateBoundaryToCycles_coe]
  rw [← heq] at hy
  obtain ⟨x, hx⟩ := round_cost L z y (hy.trans_lt hk)
  apply (attainable_iff_filling L.base _ z k).mpr
  exact ⟨x, (heq z x) ▸ hx.trans hy⟩

end TDA.Simplicial.Localization
