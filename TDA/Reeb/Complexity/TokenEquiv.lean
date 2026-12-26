import TDA.Reeb.Complexity.Tokens
import TDA.Reeb.ConstructibleRepresentation

open TDA.Reeb CategoryTheory

namespace TDA.Reeb.Complexity

variable {n : ℕ}

private def partsFunctor (S : CriticalValues n) (L : Layers n) : OpenInterval ⥤ Type where
  obj I := Parts S L I
  map h := TypeCat.ofHom (push S L (leOfHom h))
  map_id := by
    intro I
    ext x
    exact push_id S L x
  map_comp := by
    intro I J K f g
    ext x
    exact (push_comp S L (leOfHom f) (leOfHom g) x).symm

private noncomputable def activeLabel (S : CriticalValues n) (L : Layers n) {I : OpenInterval}
    (x : Active S L I) : (L.data.toCosheaf S).obj (S.envelope I) := by
  rcases x with ⟨x, hx⟩
  cases x with
  | inl v =>
    exact (L.data.toCosheaf S).map (homOfLE hx) (L.data.vertexLabel S v.1 v.2)
  | inr e =>
    exact (L.data.toCosheaf S).map (homOfLE hx) (L.data.edgeLabel S e.1 e.2)

private theorem activeLabel_eq_vertex_arc (S : CriticalValues n) (L : Layers n)
    {I : OpenInterval} {i : Fin (n + 1)} {v : Fin (L.verts i)} {e : Fin n}
    {z : Fin (L.arcs e)} (hV : S.J i ≤ S.envelope I) (hE : S.K e ≤ S.envelope I)
    (hinc : incident L (.inl ⟨i, v⟩) (.inr ⟨e, z⟩) = true) :
    activeLabel S L
      (⟨.inl ⟨i, v⟩, show support S L (.inl ⟨i, v⟩) ≤ S.envelope I from hV⟩ :
        Active S L I) =
    activeLabel S L
      (⟨.inr ⟨e, z⟩, show support S L (.inr ⟨e, z⟩) ≤ S.envelope I from hE⟩ :
        Active S L I) := by
  change (decide ((⟨i, v⟩ : Σ j : Fin (n + 1), Fin (L.verts j)) =
        ⟨e.castSucc, L.left e z⟩) ||
      decide ((⟨i, v⟩ : Σ j : Fin (n + 1), Fin (L.verts j)) =
        ⟨e.succ, L.right e z⟩)) = true at hinc
  rcases (Bool.or_eq_true_eq_eq_true_or_eq_true _ _).mp hinc with hleft | hright
  · have hleft := decide_eq_true_eq.mp hleft
    have hparts := (Sigma.mk.inj_iff).1 hleft
    cases hparts.1
    have hv : v = L.left e z := eq_of_heq hparts.2
    subst v
    change (L.data.toCosheaf S).map (homOfLE hV)
        (L.data.vertexLabel S e.castSucc (L.left e z)) =
      (L.data.toCosheaf S).map (homOfLE hE) (L.data.edgeLabel S e z)
    calc
      _ = (L.data.toCosheaf S).map (homOfLE hV)
            ((L.data.toCosheaf S).map (homOfLE (S.K_le_J_castSucc e))
              (L.data.edgeLabel S e z)) := by rw [← L.data.map_K_le_J_castSucc_edgeLabel]
      _ = _ := TDA.Topology.map_map_apply_of_thin (L.data.toCosheaf S)
        (homOfLE (S.K_le_J_castSucc e)) (homOfLE hV) (homOfLE hE) (L.data.edgeLabel S e z)
  · have hright := decide_eq_true_eq.mp hright
    have hparts := (Sigma.mk.inj_iff).1 hright
    cases hparts.1
    have hv : v = L.right e z := eq_of_heq hparts.2
    subst v
    change (L.data.toCosheaf S).map (homOfLE hV)
        (L.data.vertexLabel S e.succ (L.right e z)) =
      (L.data.toCosheaf S).map (homOfLE hE) (L.data.edgeLabel S e z)
    calc
      _ = (L.data.toCosheaf S).map (homOfLE hV)
            ((L.data.toCosheaf S).map (homOfLE (S.K_le_J_succ e))
              (L.data.edgeLabel S e z)) := by rw [← L.data.map_K_le_J_succ_edgeLabel]
      _ = _ := TDA.Topology.map_map_apply_of_thin (L.data.toCosheaf S)
        (homOfLE (S.K_le_J_succ e)) (homOfLE hV) (homOfLE hE) (L.data.edgeLabel S e z)

private theorem activeLabel_eq_of_link (S : CriticalValues n) (L : Layers n)
    {I : OpenInterval} {x y : Active S L I} (hxy : link x y) :
    activeLabel S L x = activeLabel S L y := by
  rcases x with ⟨x, hx⟩
  rcases y with ⟨y, hy⟩
  cases x with
  | inl v =>
    cases y with
    | inl w => simp [link, incident] at hxy
    | inr e =>
      exact activeLabel_eq_vertex_arc S L hx hy hxy
  | inr e =>
    cases y with
    | inl v =>
      apply (activeLabel_eq_vertex_arc S L hy hx _).symm
      rw [← incident_symm]
      exact hxy
    | inr z => simp [link, incident] at hxy

private noncomputable def quotientLabelMap (S : CriticalValues n) (L : Layers n) (I : OpenInterval) :
    Parts S L I → (L.data.toCosheaf S).obj (S.envelope I) :=
  Quot.lift (activeLabel S L) (fun _ _ h => activeLabel_eq_of_link S L h)

private noncomputable def cosheafToPartsShortMaps (S : CriticalValues n) (L : Layers n) :
    S.ShortMaps (L.data.toCosheaf S) (partsFunctor S L) where
  star i x :=
    let v := (L.data.vertexLabel S i).symm x
    Quot.mk link ⟨.inl ⟨i, v⟩,
      show support S L (.inl ⟨i, v⟩) ≤ S.envelope (S.J i) from
        S.J_le_envelope (S.value_mem_J i)⟩
  gap e x :=
    let z := (L.data.edgeLabel S e).symm x
    Quot.mk link ⟨.inr ⟨e, z⟩, by
      change S.K e ≤ S.envelope (S.K e)
      rw [S.envelope_K]⟩
  left_comm := by
    intro e x
    let z := (L.data.edgeLabel S e).symm x
    have hz : L.data.edgeLabel S e z = x := Equiv.apply_symm_apply _ _
    have hleft : (L.data.vertexLabel S e.castSucc).symm
        ((L.data.toCosheaf S).map (homOfLE (S.K_le_J_castSucc e)) x) = L.left e z := by
      rw [← hz, L.data.map_K_le_J_castSucc_edgeLabel]
      exact Equiv.symm_apply_apply _ _
    change push S L (S.K_le_J_castSucc e)
        (Quot.mk link ⟨.inr ⟨e, z⟩, by
          change S.K e ≤ S.envelope (S.K e)
          rw [S.envelope_K]⟩) =
      Quot.mk link ⟨.inl ⟨e.castSucc,
        (L.data.vertexLabel S e.castSucc).symm
          ((L.data.toCosheaf S).map (homOfLE (S.K_le_J_castSucc e)) x)⟩,
        S.J_le_envelope (S.value_mem_J e.castSucc)⟩
    rw [push_mk]
    apply Quot.sound
    rw [link_iff]
    rw [hleft]
    simp [incident]
  right_comm := by
    intro e x
    let z := (L.data.edgeLabel S e).symm x
    have hz : L.data.edgeLabel S e z = x := Equiv.apply_symm_apply _ _
    have hright : (L.data.vertexLabel S e.succ).symm
        ((L.data.toCosheaf S).map (homOfLE (S.K_le_J_succ e)) x) = L.right e z := by
      rw [← hz, L.data.map_K_le_J_succ_edgeLabel]
      exact Equiv.symm_apply_apply _ _
    change push S L (S.K_le_J_succ e)
        (Quot.mk link ⟨.inr ⟨e, z⟩, by
          change S.K e ≤ S.envelope (S.K e)
          rw [S.envelope_K]⟩) =
      Quot.mk link ⟨.inl ⟨e.succ,
        (L.data.vertexLabel S e.succ).symm
          ((L.data.toCosheaf S).map (homOfLE (S.K_le_J_succ e)) x)⟩,
        S.J_le_envelope (S.value_mem_J e.succ)⟩
    rw [push_mk]
    apply Quot.sound
    rw [link_iff]
    rw [hright]
    simp [incident]

private noncomputable def normalForward (S : CriticalValues n) (L : Layers n)
    (U : OpenInterval) (hU : S.envelope U = U) :
    Parts S L U → (L.data.toCosheaf S).obj U :=
  fun x => (L.data.toCosheaf S).map (homOfLE hU.le) (quotientLabelMap S L U x)

private noncomputable def normalBackward (S : CriticalValues n) (L : Layers n)
    (U : OpenInterval) (hU : S.envelope U = U) :
    (L.data.toCosheaf S).obj U → Parts S L U :=
  (cosheafToPartsShortMaps S L).extendNormal
    (L.data.toCosheaf_isConstructibleAt S)
    (L.data.toCosheaf_isIntervalCosheaf.{0, 0} S) hU

private theorem normalForward_vertex (S : CriticalValues n) (L : Layers n)
    (U : OpenInterval) (hU : S.envelope U = U) (i : Fin (n + 1))
    (v : Fin (L.verts i)) (h : support S L (.inl ⟨i, v⟩) ≤ S.envelope U) :
    normalForward S L U hU
      (Quot.mk link (⟨.inl ⟨i, v⟩, h⟩ : Active S L U)) =
    (L.data.toCosheaf S).map (homOfLE (h.trans hU.le)) ((L.data.vertexLabel S i) v) := by
  simp only [normalForward, quotientLabelMap, activeLabel]
  change (L.data.toCosheaf S).map (homOfLE hU.le)
      ((L.data.toCosheaf S).map (homOfLE h) ((L.data.vertexLabel S i) v)) = _
  exact TDA.Topology.map_map_apply_of_thin (L.data.toCosheaf S)
    (homOfLE h) (homOfLE hU.le) (homOfLE (h.trans hU.le)) _

private theorem normalForward_arc (S : CriticalValues n) (L : Layers n)
    (U : OpenInterval) (hU : S.envelope U = U) (e : Fin n)
    (z : Fin (L.arcs e)) (h : support S L (.inr ⟨e, z⟩) ≤ S.envelope U) :
    normalForward S L U hU
      (Quot.mk link (⟨.inr ⟨e, z⟩, h⟩ : Active S L U)) =
    (L.data.toCosheaf S).map (homOfLE (h.trans hU.le)) ((L.data.edgeLabel S e) z) := by
  simp only [normalForward, quotientLabelMap, activeLabel]
  change (L.data.toCosheaf S).map (homOfLE hU.le)
      ((L.data.toCosheaf S).map (homOfLE h) ((L.data.edgeLabel S e) z)) = _
  exact TDA.Topology.map_map_apply_of_thin (L.data.toCosheaf S)
    (homOfLE h) (homOfLE hU.le) (homOfLE (h.trans hU.le)) _

private theorem normalBackward_forward_vertex (S : CriticalValues n) (L : Layers n)
    (U : OpenInterval) (hU : S.envelope U = U) (i : Fin (n + 1))
    (v : Fin (L.verts i)) (h : support S L (.inl ⟨i, v⟩) ≤ S.envelope U) :
    normalBackward S L U hU
      (normalForward S L U hU
        (Quot.mk link (⟨.inl ⟨i, v⟩, h⟩ : Active S L U))) =
    Quot.mk link (⟨.inl ⟨i, v⟩, h⟩ : Active S L U) := by
  rw [normalForward_vertex S L U hU i v h]
  have hpiece : S.J i ≤ U := by simpa [support] using h.trans hU.le
  change (cosheafToPartsShortMaps S L).extendNormal
      (L.data.toCosheaf_isConstructibleAt S)
      (L.data.toCosheaf_isIntervalCosheaf.{0, 0} S) hU
      ((L.data.toCosheaf S).map (homOfLE (h.trans hU.le)) ((L.data.vertexLabel S i) v)) =
    (Quot.mk link (⟨.inl ⟨i, v⟩, h⟩ : Active S L U) : (partsFunctor S L).obj U)
  have hmap : (L.data.toCosheaf S).map (homOfLE (h.trans hU.le))
      ((L.data.vertexLabel S i) v) =
      (L.data.toCosheaf S).map (homOfLE hpiece) ((L.data.vertexLabel S i) v) := by
    exact TDA.Topology.map_apply_eq_of_thin (L.data.toCosheaf S)
      (homOfLE hpiece) (homOfLE hpiece) ((L.data.vertexLabel S i) v)
  rw [hmap]
  have hext := (cosheafToPartsShortMaps S L).extendNormal_map
    (L.data.toCosheaf_isConstructibleAt S)
    (L.data.toCosheaf_isIntervalCosheaf.{0, 0} S) hU (p := .star i) hpiece
    ((L.data.vertexLabel S i) v)
  have hpush : (partsFunctor S L).map (homOfLE hpiece)
      ((cosheafToPartsShortMaps S L).onPiece
        (L.data.toCosheaf_isConstructibleAt S) (.star i) ((L.data.vertexLabel S i) v)) =
      Quot.mk link (⟨.inl ⟨i, v⟩, h⟩ : Active S L U) := by
    change push S L hpiece
      (Quot.mk link
        (⟨.inl ⟨i, (L.data.vertexLabel S i).symm ((L.data.vertexLabel S i) v)⟩,
          S.J_le_envelope (S.value_mem_J i)⟩ : Active S L (S.J i))) = _
    rw [push_mk]
    simp only [Equiv.symm_apply_apply]
  exact (congrArg (fun y => (cosheafToPartsShortMaps S L).extendNormal
      (L.data.toCosheaf_isConstructibleAt S)
      (L.data.toCosheaf_isIntervalCosheaf.{0, 0} S) hU y) hmap).trans (hext.trans hpush)

private theorem normalBackward_forward_arc (S : CriticalValues n) (L : Layers n)
    (U : OpenInterval) (hU : S.envelope U = U) (e : Fin n)
    (z : Fin (L.arcs e)) (h : support S L (.inr ⟨e, z⟩) ≤ S.envelope U) :
    normalBackward S L U hU
      (normalForward S L U hU
        (Quot.mk link (⟨.inr ⟨e, z⟩, h⟩ : Active S L U))) =
    Quot.mk link (⟨.inr ⟨e, z⟩, h⟩ : Active S L U) := by
  rw [normalForward_arc S L U hU e z h]
  have hpiece : S.K e ≤ U := by simpa [support] using h.trans hU.le
  change (cosheafToPartsShortMaps S L).extendNormal
      (L.data.toCosheaf_isConstructibleAt S)
      (L.data.toCosheaf_isIntervalCosheaf.{0, 0} S) hU
      ((L.data.toCosheaf S).map (homOfLE (h.trans hU.le)) ((L.data.edgeLabel S e) z)) =
    (Quot.mk link (⟨.inr ⟨e, z⟩, h⟩ : Active S L U) : (partsFunctor S L).obj U)
  have hmap : (L.data.toCosheaf S).map (homOfLE (h.trans hU.le))
      ((L.data.edgeLabel S e) z) =
      (L.data.toCosheaf S).map (homOfLE hpiece) ((L.data.edgeLabel S e) z) := by
    exact TDA.Topology.map_apply_eq_of_thin (L.data.toCosheaf S)
      (homOfLE hpiece) (homOfLE hpiece) ((L.data.edgeLabel S e) z)
  rw [hmap]
  have hext := (cosheafToPartsShortMaps S L).extendNormal_map
    (L.data.toCosheaf_isConstructibleAt S)
    (L.data.toCosheaf_isIntervalCosheaf.{0, 0} S) hU (p := .gap e) hpiece
    ((L.data.edgeLabel S e) z)
  have hpush : (partsFunctor S L).map (homOfLE hpiece)
      ((cosheafToPartsShortMaps S L).onPiece
        (L.data.toCosheaf_isConstructibleAt S) (.gap e) ((L.data.edgeLabel S e) z)) =
      Quot.mk link (⟨.inr ⟨e, z⟩, h⟩ : Active S L U) := by
    change push S L hpiece
      (Quot.mk link
        (⟨.inr ⟨e, (L.data.edgeLabel S e).symm ((L.data.edgeLabel S e) z)⟩,
          by change S.K e ≤ S.envelope (S.K e); rw [S.envelope_K]⟩ :
            Active S L (S.K e))) = _
    rw [push_mk]
    simp only [Equiv.symm_apply_apply]
  exact (congrArg (fun y => (cosheafToPartsShortMaps S L).extendNormal
      (L.data.toCosheaf_isConstructibleAt S)
      (L.data.toCosheaf_isIntervalCosheaf.{0, 0} S) hU y) hmap).trans (hext.trans hpush)

private theorem normalForward_push_star (S : CriticalValues n) (L : Layers n)
    (U : OpenInterval) (hU : S.envelope U = U) (i : Fin (n + 1))
    (h : S.J i ≤ U) (y : (L.data.toCosheaf S).obj (S.J i)) :
    normalForward S L U hU
      (push S L h ((cosheafToPartsShortMaps S L).star i y)) =
    (L.data.toCosheaf S).map (homOfLE h) y := by
  let v := (L.data.vertexLabel S i).symm y
  have hactive : support S L (.inl ⟨i, v⟩) ≤ S.envelope U := by
    simpa [support] using
      (S.J_le_envelope (S.value_mem_J i)).trans (S.envelope_mono h)
  change normalForward S L U hU
    (push S L h (Quot.mk link
      (⟨.inl ⟨i, v⟩, by
        simpa [support] using S.J_le_envelope (S.value_mem_J i)⟩ :
        Active S L (S.J i)))) = _
  rw [push_mk, normalForward_vertex S L U hU i v
    hactive]
  simp only [v, Equiv.apply_symm_apply]
  exact TDA.Topology.map_apply_eq_of_thin (L.data.toCosheaf S)
    (homOfLE (((S.J_le_envelope (S.value_mem_J i)).trans (S.envelope_mono h)).trans hU.le))
    (homOfLE h) y

private theorem normalForward_push_gap (S : CriticalValues n) (L : Layers n)
    (U : OpenInterval) (hU : S.envelope U = U) (e : Fin n)
    (h : S.K e ≤ U) (y : (L.data.toCosheaf S).obj (S.K e)) :
    normalForward S L U hU
      (push S L h ((cosheafToPartsShortMaps S L).gap e y)) =
    (L.data.toCosheaf S).map (homOfLE h) y := by
  let z := (L.data.edgeLabel S e).symm y
  have hpiece : S.K e ≤ S.envelope (S.K e) := by rw [S.envelope_K]
  have hactive : S.K e ≤ S.envelope U := hpiece.trans (S.envelope_mono h)
  have hpiece' : support S L (.inr ⟨e, z⟩) ≤ S.envelope (S.K e) := by
    simpa [support] using hpiece
  have hactive' : support S L (.inr ⟨e, z⟩) ≤ S.envelope U := by
    simpa [support] using hactive
  change normalForward S L U hU
    (push S L h (Quot.mk link
      (⟨.inr ⟨e, z⟩, hpiece'⟩ : Active S L (S.K e)))) = _
  rw [push_mk, normalForward_arc S L U hU e z hactive']
  simp only [z, Equiv.apply_symm_apply]
  exact TDA.Topology.map_apply_eq_of_thin (L.data.toCosheaf S)
    (homOfLE (hactive.trans hU.le))
    (homOfLE h) y

private theorem normalForward_normalBackward (S : CriticalValues n) (L : Layers n)
    (U : OpenInterval) (hU : S.envelope U = U) (x : (L.data.toCosheaf S).obj U) :
    normalForward S L U hU (normalBackward S L U hU x) = x := by
  let hF := L.data.toCosheaf_isConstructibleAt S
  let hFc := L.data.toCosheaf_isIntervalCosheaf.{0, 0} S
  obtain ⟨p, y, hy⟩ := hFc.exists_map_eq
    (fun p : {p : CriticalValues.Piece n // S.piece p ≤ U} => S.piece p.1)
    (S.iUnion_piece_eq hU) x
  rcases p with ⟨p, hp⟩
  rw [← hy]
  cases p with
  | star i =>
    change normalForward S L U hU
      ((cosheafToPartsShortMaps S L).extendNormal hF hFc hU
        ((L.data.toCosheaf S).map (homOfLE hp) y)) = _
    rw [(cosheafToPartsShortMaps S L).extendNormal_map hF hFc hU (p := .star i) hp y]
    exact normalForward_push_star S L U hU i hp y
  | gap e =>
    change normalForward S L U hU
      ((cosheafToPartsShortMaps S L).extendNormal hF hFc hU
        ((L.data.toCosheaf S).map (homOfLE hp) y)) = _
    rw [(cosheafToPartsShortMaps S L).extendNormal_map hF hFc hU (p := .gap e) hp y]
    exact normalForward_push_gap S L U hU e hp y
  | lowerTail => exact (hF.isEmpty_lowerTail.false y).elim
  | upperTail => exact (hF.isEmpty_upperTail.false y).elim

private noncomputable def normalEquiv (S : CriticalValues n) (L : Layers n)
    (U : OpenInterval) (hU : S.envelope U = U) :
    Parts S L U ≃ (L.data.toCosheaf S).obj U where
  toFun := normalForward S L U hU
  invFun := normalBackward S L U hU
  left_inv x := by
    induction x using Quot.ind with
    | _ x =>
      cases x with
      | mk token h =>
        cases token with
        | inl v => exact normalBackward_forward_vertex S L U hU v.1 v.2 h
        | inr e => exact normalBackward_forward_arc S L U hU e.1 e.2 h
  right_inv := normalForward_normalBackward S L U hU

private theorem normalBackward_natural (S : CriticalValues n) (L : Layers n)
    {U V : OpenInterval} (hU : S.envelope U = U) (hV : S.envelope V = V)
    (h : U ≤ V) (x : (L.data.toCosheaf S).obj U) :
    push S L h (normalBackward S L U hU x) =
      normalBackward S L V hV ((L.data.toCosheaf S).map (homOfLE h) x) :=
  (cosheafToPartsShortMaps S L).extendNormal_comp_map
    (L.data.toCosheaf_isConstructibleAt S)
    (L.data.toCosheaf_isIntervalCosheaf.{0, 0} S) hU hV h x

private theorem normalEquiv_natural (S : CriticalValues n) (L : Layers n)
    {U V : OpenInterval} (hU : S.envelope U = U) (hV : S.envelope V = V)
    (h : U ≤ V) (x : Parts S L U) :
    normalEquiv S L V hV (push S L h x) =
      (L.data.toCosheaf S).map (homOfLE h) (normalEquiv S L U hU x) := by
  apply (normalEquiv S L V hV).symm.injective
  calc
    normalBackward S L V hV (normalEquiv S L V hV (push S L h x)) = push S L h x :=
      (normalEquiv S L V hV).symm_apply_apply _
    _ = push S L h (normalBackward S L U hU (normalEquiv S L U hU x)) := by
      congr 1
      exact ((normalEquiv S L U hU).symm_apply_apply x).symm
    _ = normalBackward S L V hV
          ((L.data.toCosheaf S).map (homOfLE h) (normalEquiv S L U hU x)) :=
      normalBackward_natural S L hU hV h (normalEquiv S L U hU x)

private theorem moveEq_natural (S : CriticalValues n) (L : Layers n)
    {I J : OpenInterval} (h : I ≤ J) (x : Parts S L I) :
    moveEq S L (S.envelope_envelope J).symm (push S L h x) =
      push S L (S.envelope_mono h) (moveEq S L (S.envelope_envelope I).symm x) := by
  rw [moveEq_eq_push S L (S.envelope_envelope J).symm (S.le_envelope J),
    moveEq_eq_push S L (S.envelope_envelope I).symm (S.le_envelope I)]
  rw [push_comp S L h (S.le_envelope J) x,
    push_comp S L (S.le_envelope I) (S.envelope_mono h) x]

private theorem normalEquiv_vertex (S : CriticalValues n) (L : Layers n)
    (U : OpenInterval) (hU : S.envelope U = U) (i : Fin (n + 1))
    (v : Fin (L.verts i)) (h : support S L (.inl ⟨i, v⟩) ≤ S.envelope U) :
    normalEquiv S L U hU (Quot.mk link (⟨.inl ⟨i, v⟩, h⟩ : Active S L U)) =
      (L.data.toCosheaf S).map (homOfLE (h.trans hU.le)) ((L.data.vertexLabel S i) v) := by
  simpa [normalEquiv] using normalForward_vertex S L U hU i v h

private theorem normalEquiv_arc (S : CriticalValues n) (L : Layers n)
    (U : OpenInterval) (hU : S.envelope U = U) (e : Fin n)
    (z : Fin (L.arcs e)) (h : support S L (.inr ⟨e, z⟩) ≤ S.envelope U) :
    normalEquiv S L U hU (Quot.mk link (⟨.inr ⟨e, z⟩, h⟩ : Active S L U)) =
      (L.data.toCosheaf S).map (homOfLE (h.trans hU.le)) ((L.data.edgeLabel S e) z) := by
  simpa [normalEquiv] using normalForward_arc S L U hU e z h

private noncomputable def envelopeUnitEquiv (S : CriticalValues n) (L : Layers n)
    (I : OpenInterval) :
    (L.data.toCosheaf S).obj (S.envelope I) ≃ (L.data.toCosheaf S).obj I :=
  (Equiv.ofBijective _ (S.bijective_map_envelopeUnit
    (L.data.toCosheaf_isConstructibleAt S)
    (L.data.toCosheaf_isIntervalCosheaf.{0, 0} S) I)).symm

noncomputable def partsEquiv (S : CriticalValues n) (L : Layers n) (I : OpenInterval) :
    Parts S L I ≃ (L.data.toCosheaf S).obj I :=
  (moveEq S L (S.envelope_envelope I).symm).trans
    ((normalEquiv S L (S.envelope I) (S.envelope_envelope I)).trans
      (envelopeUnitEquiv S L I))

private theorem partsEquiv_vertex_rep (S : CriticalValues n) (L : Layers n)
    {I : OpenInterval} (i : Fin (n + 1)) (v : Fin (L.verts i))
    (h : S.J i ≤ S.envelope I) :
    partsEquiv S L I (Quot.mk link
      (⟨.inl ⟨i, v⟩, by simpa [support] using h⟩ : Active S L I)) =
      (Equiv.ofBijective ((L.data.toCosheaf S).map (S.envelopeUnit.app I))
        (S.bijective_map_envelopeUnit (L.data.toCosheaf_isConstructibleAt S)
          (L.data.toCosheaf_isIntervalCosheaf.{0, 0} S) I)).symm
        ((L.data.toCosheaf S).map (homOfLE h) ((L.data.vertexLabel S i) v)) := by
  let x : Active S L I := ⟨.inl ⟨i, v⟩, by simpa [support] using h⟩
  let hU := S.envelope_envelope I
  change envelopeUnitEquiv S L I
    (normalEquiv S L (S.envelope I) hU
      (moveEq S L hU.symm (Quot.mk link x))) = _
  rw [moveEq_mk S L hU.symm x,
    normalEquiv_vertex S L (S.envelope I) hU i v (x.property.trans hU.symm.le)]
  exact congrArg ((Equiv.ofBijective ((L.data.toCosheaf S).map (S.envelopeUnit.app I))
      (S.bijective_map_envelopeUnit (L.data.toCosheaf_isConstructibleAt S)
        (L.data.toCosheaf_isIntervalCosheaf.{0, 0} S) I)).symm)
    (TDA.Topology.map_apply_eq_of_thin (L.data.toCosheaf S)
      (homOfLE ((x.property.trans hU.symm.le).trans hU.le))
      (homOfLE (by simpa [support] using h)) ((L.data.vertexLabel S i) v))

private theorem partsEquiv_arc_rep (S : CriticalValues n) (L : Layers n)
    {I : OpenInterval} (e : Fin n) (z : Fin (L.arcs e))
    (h : S.K e ≤ S.envelope I) :
    partsEquiv S L I (Quot.mk link
      (⟨.inr ⟨e, z⟩, by simpa [support] using h⟩ : Active S L I)) =
      (Equiv.ofBijective ((L.data.toCosheaf S).map (S.envelopeUnit.app I))
        (S.bijective_map_envelopeUnit (L.data.toCosheaf_isConstructibleAt S)
          (L.data.toCosheaf_isIntervalCosheaf.{0, 0} S) I)).symm
        ((L.data.toCosheaf S).map (homOfLE h) ((L.data.edgeLabel S e) z)) := by
  let x : Active S L I := ⟨.inr ⟨e, z⟩, by simpa [support] using h⟩
  let hU := S.envelope_envelope I
  change envelopeUnitEquiv S L I
    (normalEquiv S L (S.envelope I) hU
      (moveEq S L hU.symm (Quot.mk link x))) = _
  rw [moveEq_mk S L hU.symm x,
    normalEquiv_arc S L (S.envelope I) hU e z (x.property.trans hU.symm.le)]
  exact congrArg ((Equiv.ofBijective ((L.data.toCosheaf S).map (S.envelopeUnit.app I))
      (S.bijective_map_envelopeUnit (L.data.toCosheaf_isConstructibleAt S)
        (L.data.toCosheaf_isIntervalCosheaf.{0, 0} S) I)).symm)
    (TDA.Topology.map_apply_eq_of_thin (L.data.toCosheaf S)
      (homOfLE ((x.property.trans hU.symm.le).trans hU.le))
      (homOfLE (by simpa [support] using h)) ((L.data.edgeLabel S e) z))

/-- The class of an active vertex token, through the vertex label mapped into the envelope and
back along the envelope unit. `partsEquiv_mk_vertex` names the component by a point. -/
theorem partsEquiv_vertexLabel (S : CriticalValues n) (L : Layers n)
    {I : OpenInterval} (i : Fin (n + 1)) (v : Fin (L.verts i))
    (h : S.J i ≤ S.envelope I) :
    partsEquiv S L I (Quot.mk link
      (⟨.inl ⟨i, v⟩, by simpa [support] using h⟩ : Active S L I)) =
      (Equiv.ofBijective ((L.data.toCosheaf S).map (S.envelopeUnit.app I))
        (S.bijective_map_envelopeUnit (L.data.toCosheaf_isConstructibleAt S)
          (L.data.toCosheaf_isIntervalCosheaf.{0, 0} S) I)).symm
        ((L.data.toCosheaf S).map (homOfLE h) ((L.data.vertexLabel S i) v)) := by
  exact partsEquiv_vertex_rep S L i v h

/-- The class of an active arc token, through the arc label mapped into the envelope and back
along the envelope unit. `partsEquiv_mk_arc` names the component by a point. -/
theorem partsEquiv_arcLabel (S : CriticalValues n) (L : Layers n)
    {I : OpenInterval} (e : Fin n) (z : Fin (L.arcs e))
    (h : S.K e ≤ S.envelope I) :
    partsEquiv S L I (Quot.mk link
      (⟨.inr ⟨e, z⟩, by simpa [support] using h⟩ : Active S L I)) =
      (Equiv.ofBijective ((L.data.toCosheaf S).map (S.envelopeUnit.app I))
        (S.bijective_map_envelopeUnit (L.data.toCosheaf_isConstructibleAt S)
          (L.data.toCosheaf_isIntervalCosheaf.{0, 0} S) I)).symm
        ((L.data.toCosheaf S).map (homOfLE h) ((L.data.edgeLabel S e) z)) := by
  exact partsEquiv_arc_rep S L e z h

/-- The inverse form of `partsEquiv_vertexLabel`. -/
theorem partsEquiv_symm_vertexLabel (S : CriticalValues n) (L : Layers n)
    {I : OpenInterval} (i : Fin (n + 1)) (v : Fin (L.verts i))
    (h : S.J i ≤ S.envelope I) :
    (partsEquiv S L I).symm
      ((Equiv.ofBijective ((L.data.toCosheaf S).map (S.envelopeUnit.app I))
        (S.bijective_map_envelopeUnit (L.data.toCosheaf_isConstructibleAt S)
          (L.data.toCosheaf_isIntervalCosheaf.{0, 0} S) I)).symm
        ((L.data.toCosheaf S).map (homOfLE h) ((L.data.vertexLabel S i) v))) =
    Quot.mk link
      (⟨.inl ⟨i, v⟩, by simpa [support] using h⟩ : Active S L I) := by
  let eI := envelopeUnitEquiv S L I
  let hU := S.envelope_envelope I
  have h' : support S L (.inl ⟨i, v⟩) ≤ S.envelope (S.envelope I) := by
    simpa [support] using h.trans hU.ge
  let x' : Active S L (S.envelope I) := ⟨.inl ⟨i, v⟩, h'⟩
  change (moveEq S L hU.symm).symm
      ((normalEquiv S L (S.envelope I) hU).symm
        (eI.symm (eI ((L.data.toCosheaf S).map (homOfLE h)
          ((L.data.vertexLabel S i) v))))) = _
  rw [eI.symm_apply_apply]
  have hnormal : normalEquiv S L (S.envelope I) hU (Quot.mk link x') =
      (L.data.toCosheaf S).map (homOfLE h) ((L.data.vertexLabel S i) v) := by
    rw [normalEquiv_vertex]
    exact TDA.Topology.map_apply_eq_of_thin (L.data.toCosheaf S)
      (homOfLE (x'.property.trans hU.le))
      (homOfLE (by simpa [support] using h)) ((L.data.vertexLabel S i) v)
  rw [← hnormal, Equiv.symm_apply_apply, moveEq_symm_mk S L hU.symm x']

/-- The inverse form of `partsEquiv_arcLabel`. -/
theorem partsEquiv_symm_arcLabel (S : CriticalValues n) (L : Layers n)
    {I : OpenInterval} (e : Fin n) (z : Fin (L.arcs e))
    (h : S.K e ≤ S.envelope I) :
    (partsEquiv S L I).symm
      ((Equiv.ofBijective ((L.data.toCosheaf S).map (S.envelopeUnit.app I))
        (S.bijective_map_envelopeUnit (L.data.toCosheaf_isConstructibleAt S)
          (L.data.toCosheaf_isIntervalCosheaf.{0, 0} S) I)).symm
        ((L.data.toCosheaf S).map (homOfLE h) ((L.data.edgeLabel S e) z))) =
    Quot.mk link
      (⟨.inr ⟨e, z⟩, by simpa [support] using h⟩ : Active S L I) := by
  let eI := envelopeUnitEquiv S L I
  let hU := S.envelope_envelope I
  have h' : support S L (.inr ⟨e, z⟩) ≤ S.envelope (S.envelope I) := by
    simpa [support] using h.trans hU.ge
  let x' : Active S L (S.envelope I) := ⟨.inr ⟨e, z⟩, h'⟩
  change (moveEq S L hU.symm).symm
      ((normalEquiv S L (S.envelope I) hU).symm
        (eI.symm (eI ((L.data.toCosheaf S).map (homOfLE h)
          ((L.data.edgeLabel S e) z))))) = _
  rw [eI.symm_apply_apply]
  have hnormal : normalEquiv S L (S.envelope I) hU (Quot.mk link x') =
      (L.data.toCosheaf S).map (homOfLE h) ((L.data.edgeLabel S e) z) := by
    rw [normalEquiv_arc]
    exact TDA.Topology.map_apply_eq_of_thin (L.data.toCosheaf S)
      (homOfLE (x'.property.trans hU.le))
      (homOfLE (by simpa [support] using h)) ((L.data.edgeLabel S e) z)
  rw [← hnormal, Equiv.symm_apply_apply, moveEq_symm_mk S L hU.symm x']

/-- `partsEquiv` carries `push` along `I ≤ J` to the map of the component cosheaf. -/
theorem partsEquiv_natural (S : CriticalValues n) (L : Layers n)
    {I J : OpenInterval} (h : I ≤ J) (x : Parts S L I) :
    partsEquiv S L J (push S L h x) =
      (L.data.toCosheaf S).map (homOfLE h) (partsEquiv S L I x) := by
  let eI := envelopeUnitEquiv S L I
  let eJ := envelopeUnitEquiv S L J
  let hI := S.envelope_envelope I
  let hJ := S.envelope_envelope J
  change eJ
      (normalEquiv S L (S.envelope J) hJ
        (moveEq S L hJ.symm (push S L h x))) =
    (L.data.toCosheaf S).map (homOfLE h)
      (eI (normalEquiv S L (S.envelope I) hI
        (moveEq S L hI.symm x)))
  rw [moveEq_natural, normalEquiv_natural]
  apply eJ.symm.injective
  rw [eJ.symm_apply_apply]
  let z := normalEquiv S L (S.envelope I) hI (moveEq S L hI.symm x)
  have hunit : (L.data.toCosheaf S).map (S.envelopeUnit.app I) (eI z) = z :=
    eI.symm_apply_apply z
  change (L.data.toCosheaf S).map (homOfLE (S.envelope_mono h)) z =
    (L.data.toCosheaf S).map (S.envelopeUnit.app J)
      ((L.data.toCosheaf S).map (homOfLE h) (eI z))
  have hA : (L.data.toCosheaf S).map (homOfLE (S.envelope_mono h)) z =
      (L.data.toCosheaf S).map (homOfLE (S.envelope_mono h))
        ((L.data.toCosheaf S).map (S.envelopeUnit.app I) (eI z)) :=
    congrArg ((L.data.toCosheaf S).map (homOfLE (S.envelope_mono h))) hunit.symm
  have hB : (L.data.toCosheaf S).map (homOfLE (S.envelope_mono h))
        ((L.data.toCosheaf S).map (S.envelopeUnit.app I) (eI z)) =
      (L.data.toCosheaf S).map
        (S.envelopeUnit.app I ≫ homOfLE (S.envelope_mono h)) (eI z) :=
    TDA.Topology.map_map_apply_of_thin (L.data.toCosheaf S)
      (S.envelopeUnit.app I) (homOfLE (S.envelope_mono h))
      (S.envelopeUnit.app I ≫ homOfLE (S.envelope_mono h)) (eI z)
  have hC : (L.data.toCosheaf S).map
        (S.envelopeUnit.app I ≫ homOfLE (S.envelope_mono h)) (eI z) =
      (L.data.toCosheaf S).map (homOfLE h ≫ S.envelopeUnit.app J) (eI z) :=
    TDA.Topology.map_apply_eq_of_thin (L.data.toCosheaf S)
      (S.envelopeUnit.app I ≫ homOfLE (S.envelope_mono h))
      (homOfLE h ≫ S.envelopeUnit.app J) (eI z)
  have hD : (L.data.toCosheaf S).map (homOfLE h ≫ S.envelopeUnit.app J) (eI z) =
      (L.data.toCosheaf S).map (S.envelopeUnit.app J)
        ((L.data.toCosheaf S).map (homOfLE h) (eI z)) :=
    (TDA.Topology.map_map_apply_of_thin (L.data.toCosheaf S)
      (homOfLE h) (S.envelopeUnit.app J) (homOfLE h ≫ S.envelopeUnit.app J) (eI z)).symm
  exact hA.trans (hB.trans (hC.trans hD))

/-- The class of a vertex token active in `I` is the path component, in the part of the realization
with height in `I`, of the vertex point. -/
theorem partsEquiv_mk_vertex (S : CriticalValues n) (L : Layers n) {I : OpenInterval}
    (i : Fin (n + 1)) (v : Fin (L.verts i)) (h : S.value i ∈ I) :
    partsEquiv S L I
        (Quot.mk link ⟨.inl ⟨i, v⟩, (support_inl_le_envelope_iff S L i v).2 h⟩) =
      ZerothHomotopy.mk (⟨(CylinderPresentation.ofFiniteData L.data).ofVertex S i v, h⟩ :
        (CylinderPresentation.ofFiniteData L.data).heightPreimage S I) :=
  (partsEquiv_vertexLabel S L i v (S.J_le_envelope h)).trans <| (Equiv.symm_apply_eq _).2 rfl

/-- The class of an arc token active in `I` is the path component, in the part of the realization
with height in `I`, of the point of that arc at any height `t ∈ I` in the gap. -/
theorem partsEquiv_mk_arc (S : CriticalValues n) (L : Layers n) {I : OpenInterval}
    (e : Fin n) (z : Fin (L.arcs e)) (t : (S.K e : Set ℝ)) (h : (t : ℝ) ∈ I) :
    partsEquiv S L I
        (Quot.mk link ⟨.inr ⟨e, z⟩, (support_inr_le_envelope_iff S L e z).2 ⟨t, h, t.2⟩⟩) =
      ZerothHomotopy.mk
        (⟨(CylinderPresentation.ofFiniteData L.data).ofStrip S e (z, t), h⟩ :
          (CylinderPresentation.ofFiniteData L.data).heightPreimage S I) :=
  have hK : S.K e ≤ S.envelope I := (support_inr_le_envelope_iff S L e z).2 ⟨t, h, t.2⟩
  (partsEquiv_arcLabel S L e z hK).trans <| (Equiv.symm_apply_eq _).2 <|
    congrArg ((L.data.toCosheaf S).map (homOfLE hK)) (L.data.edgeLabel_apply S e t z)

end TDA.Reeb.Complexity
