import TDA.Reeb.Complexity.TokenEquiv
import TDA.Reeb.Complexity.Tokens

open TDA.Reeb OpenInterval CategoryTheory

namespace TDA.Reeb.Complexity

noncomputable section

private noncomputable def levels012 : CriticalValues 2 where
  value i := (i.val : ℝ)
  strictMono := by
    intro i j hij
    change (i.val : ℝ) < (j.val : ℝ)
    have hval : i.val < j.val := by omega
    exact_mod_cast hval

private abbrev branching : Layers 2 where
  verts i := if i.val = 1 then 2 else 1
  arcs e := if e.val = 0 then 2 else 0
  left e z := by
    cases e using Fin.cases with
    | zero => exact 0
    | succ e =>
      cases e using Fin.cases with
      | zero => exact Fin.elim0 z
      | succ e => exact Fin.elim0 e
  right e z := by
    cases e using Fin.cases with
    | zero => exact z
    | succ e =>
      cases e using Fin.cases with
      | zero => exact Fin.elim0 z
      | succ e => exact Fin.elim0 e

private theorem branching_left_zero (z : Fin 2) : branching.left 0 z = 0 := by
  change (0 : Fin 1) = 0
  rfl

private theorem branching_right_zero (z : Fin 2) : branching.right 0 z = z := by
  change (z : Fin 2) = z
  rfl

example : branching.verts 0 = 1 ∧ branching.verts 1 = 2 ∧ branching.verts 2 = 1 ∧
    branching.arcs 0 = 2 ∧ branching.arcs 1 = 0 := by
  decide

example (z : Fin 2) : branching.left 0 z = 0 ∧ branching.right 0 z = z := by
  exact ⟨branching_left_zero z, branching_right_zero z⟩

private def gapClass (z : Fin 2) : Parts levels012 branching (levels012.K 0) :=
  Quot.mk link
    (⟨.inr ⟨0, z⟩,
      by simpa [support] using (levels012.le_envelope (levels012.K 0))⟩ :
      Active levels012 branching (levels012.K 0))

private theorem gapWindow_le : ioo (1 / 4 : ℝ) (3 / 4) ≤ levels012.K 0 := by
  intro x hx
  change (1 / 4 : ℝ) < x ∧ x < 3 / 4 at hx
  rw [CriticalValues.mem_K]
  norm_num [levels012] at hx ⊢
  exact ⟨by linarith, by linarith⟩

private theorem gapWindow_envelope :
    levels012.envelope (ioo (1 / 4 : ℝ) (3 / 4)) = levels012.K 0 := by
  apply levels012.envelope_eq_K gapWindow_le
  refine ⟨1 / 2, ?_, ?_⟩ <;> norm_num [levels012, mem_ioo]

private theorem card_of_cover {α : Type*} {k : ℕ} (f : Fin k → α)
    (hinj : Function.Injective f) (hsurj : Function.Surjective f) : Nat.card α = k := by
  rw [← Nat.card_eq_of_bijective f ⟨hinj, hsurj⟩, Nat.card_fin]

private theorem upperCut0_eq : levels012.upperCut 0 = (1 : EReal) := by
  rw [show (0 : Fin 3) = Fin.castSucc (0 : Fin 2) by rfl,
    CriticalValues.upperCut_castSucc]
  simp [levels012]

private theorem lowerCut1_eq : levels012.lowerCut 1 = (0 : EReal) := by
  rw [show (1 : Fin 3) = (0 : Fin 2).succ by rfl,
    CriticalValues.lowerCut_succ]
  simp [levels012]

private theorem upperCut1_eq : levels012.upperCut 1 = (2 : EReal) := by
  rw [show (1 : Fin 3) = Fin.castSucc (1 : Fin 2) by rfl,
    CriticalValues.upperCut_castSucc]
  simp [levels012]
  exact EReal.coe_natCast

private theorem star0_le_iio2 : levels012.J 0 ≤ iio (2 : ℝ) := by
  intro x hx
  have hxupper : (x : EReal) < levels012.upperCut 0 := (levels012.mem_J.1 hx).2
  rw [upperCut0_eq] at hxupper
  have hxone : (x : EReal) < (1 : EReal) := by
    exact hxupper
  change x < 2
  have hxreal : x < 1 := EReal.coe_lt_coe_iff.mp hxone
  linarith

private theorem star1_le_iio2 : levels012.J 1 ≤ iio (2 : ℝ) := by
  intro x hx
  have hxupper : (x : EReal) < levels012.upperCut 1 := (levels012.mem_J.1 hx).2
  rw [upperCut1_eq] at hxupper
  have hxtwo : (x : EReal) < (2 : EReal) := by
    exact hxupper
  change x < 2
  exact EReal.coe_lt_coe_iff.mp hxtwo

private def branchUnion : OpenInterval := iio (2 : ℝ)

private theorem branchUnion_eq_star_union :
    (levels012.J 0 : Set ℝ) ∪ levels012.J 1 = (branchUnion : Set ℝ) := by
  ext x
  constructor
  · rintro (hx | hx)
    · exact star0_le_iio2 hx
    · exact star1_le_iio2 hx
  · intro hx2
    change x < 2 at hx2
    by_cases hx1 : x < 1
    · apply Or.inl
      apply (levels012.mem_J).2
      constructor
      · exact EReal.bot_lt_coe x
      · rw [upperCut0_eq]
        exact EReal.coe_lt_coe_iff.mpr hx1
    · apply Or.inr
      apply (levels012.mem_J).2
      constructor
      · rw [lowerCut1_eq]
        have hxpos : 0 < x := lt_of_lt_of_le (by norm_num) (le_of_not_gt hx1)
        exact EReal.coe_lt_coe_iff.mpr hxpos
      · rw [upperCut1_eq]
        exact EReal.coe_lt_coe_iff.mpr hx2

example : (levels012.J 0 : Set ℝ) ∪ levels012.J 1 = (branchUnion : Set ℝ) :=
  branchUnion_eq_star_union

example : Nat.card (Parts levels012 branching (ioo (1 / 4 : ℝ) (3 / 4))) = 2 := by
  rw [Nat.card_congr ((moveEq levels012 branching
      (gapWindow_envelope.trans (levels012.envelope_K 0).symm)).trans
    ((partsEquiv levels012 branching (levels012.K 0)).trans
      (branching.data.edgeLabel levels012 0).symm))]
  simp

example : Nat.card (Parts levels012 branching (levels012.J 0)) = 1 := by
  rw [Nat.card_congr ((partsEquiv levels012 branching (levels012.J 0)).trans
    (branching.data.vertexLabel levels012 0).symm)]
  simp

example : Nat.card (Parts levels012 branching (levels012.J 1)) = 2 := by
  rw [Nat.card_congr ((partsEquiv levels012 branching (levels012.J 1)).trans
    (branching.data.vertexLabel levels012 1).symm)]
  simp

example : Nat.card (Parts levels012 branching branchUnion) = 1 := by
  have h0 : levels012.value 0 ∈ branchUnion := star0_le_iio2 (levels012.value_mem_J 0)
  have h1 : levels012.value 1 ∈ branchUnion := star1_le_iio2 (levels012.value_mem_J 1)
  have hK : levels012.K 0 ≤ branchUnion :=
    (levels012.K_le_J_castSucc 0).trans star0_le_iio2
  let I : OpenInterval := branchUnion
  let v0 : Active levels012 branching I :=
    ⟨.inl ⟨0, 0⟩, (support_inl_le_envelope_iff levels012 branching 0 0).2 h0⟩
  let c0 : Parts levels012 branching I := Quot.mk link v0
  refine card_of_cover (fun _ : Fin 1 => c0) (fun _ _ _ => Subsingleton.elim _ _) ?_
  intro p
  induction p using Quot.ind with
  | _ x =>
    rcases x with ⟨tok, hx⟩
    cases tok with
    | inl v =>
      rcases v with ⟨i, v⟩
      fin_cases i
      · fin_cases v
        exact ⟨0, rfl⟩
      · let a : Active levels012 branching I :=
          ⟨.inr ⟨0, v⟩,
            (support_inr_le_envelope_iff levels012 branching 0 v).2
              ⟨1 / 2, hK (by norm_num [CriticalValues.mem_K, levels012]),
                by norm_num [CriticalValues.mem_K, levels012]⟩⟩
        have h01 : link v0 a := by
          simp [link, incident, branching, v0, a]
        have h12 : link a ⟨.inl ⟨1, v⟩, hx⟩ := by
          simp [link, incident, branching, a]
        refine ⟨0, ?_⟩
        apply (mk_eq_mk_iff _ _).2
        exact Relation.ReflTransGen.head h01 (.single h12)
      · have hi : levels012.value (Fin.last 2) ∈ I :=
          (support_inl_le_envelope_iff levels012 branching (Fin.last 2) v).1 hx
        change levels012.value (Fin.last 2) ∈ branchUnion at hi
        simp [levels012, branchUnion, mem_iio] at hi
    | inr e =>
      rcases e with ⟨e, z⟩
      fin_cases e
      · have hlink : link v0 ⟨.inr ⟨0, z⟩, hx⟩ := by
          simp [link, incident, branching, v0]
        refine ⟨0, ?_⟩
        apply (mk_eq_mk_iff _ _).2
        exact .single hlink
      · exact Fin.elim0 z

private def topCode : Token branching → Fin 2
  | .inl ⟨i, _⟩ => if i.val = 2 then 1 else 0
  | .inr _ => 0

private theorem topCode_vertex_arc (i : Fin 3) (v : Fin (branching.verts i))
    (e : Fin 2) (z : Fin (branching.arcs e))
    (h : incident branching (.inl ⟨i, v⟩) (.inr ⟨e, z⟩) = true) :
    topCode (.inl ⟨i, v⟩) = topCode (.inr ⟨e, z⟩) := by
  cases e using Fin.cases with
  | zero =>
    fin_cases i <;> simp [topCode, incident, branching] at h ⊢
  | succ e =>
    cases e using Fin.cases with
    | zero =>
      have hz : Fin 0 := by simpa [branching] using z
      exact Fin.elim0 hz
    | succ e => exact Fin.elim0 e

private theorem topCode_eq_of_incident {x y : Token branching}
    (h : incident branching x y = true) : topCode x = topCode y := by
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      change false = true at h
      cases h
    | inr y =>
      rcases x with ⟨i, v⟩
      rcases y with ⟨e, z⟩
      exact topCode_vertex_arc i v e z h
  | inr x =>
    cases y with
    | inl y =>
      change incident branching (.inl y) (.inr x) = true at h
      rcases y with ⟨i, v⟩
      rcases x with ⟨e, z⟩
      exact (topCode_vertex_arc i v e z h).symm
    | inr y =>
      change false = true at h
      cases h

private theorem topCode_respects {x y : Active levels012 branching ⊤} (h : link x y) :
    topCode x.val = topCode y.val := by
  exact topCode_eq_of_incident h

private def topVertex0 : Active levels012 branching ⊤ :=
  ⟨.inl ⟨0, 0⟩, le_top.trans (levels012.le_envelope ⊤)⟩

private def topVertex2 : Active levels012 branching ⊤ :=
  ⟨.inl ⟨2, 0⟩, le_top.trans (levels012.le_envelope ⊤)⟩

private def topClass0 : Parts levels012 branching ⊤ := Quot.mk link topVertex0
private def topClass2 : Parts levels012 branching ⊤ := Quot.mk link topVertex2

private def topRep (j : Fin 2) : Parts levels012 branching ⊤ :=
  if j = 0 then topClass0 else topClass2

private def topCodePart : Parts levels012 branching ⊤ → Fin 2 :=
  Quot.lift (fun x => topCode x.val) (fun _ _ h => topCode_respects h)

private theorem topRep_injective : Function.Injective topRep := by
  intro a b h
  have hc := congrArg topCodePart h
  fin_cases a <;> fin_cases b <;>
    simp [topRep, topClass0, topClass2, topVertex0, topVertex2,
      topCodePart, topCode] at hc ⊢

private theorem topRep_surjective : Function.Surjective topRep := by
  intro p
  induction p using Quot.ind with
  | _ x =>
    rcases x with ⟨tok, hx⟩
    cases tok with
    | inl v =>
      rcases v with ⟨i, v⟩
      fin_cases i
      · fin_cases v
        exact ⟨0, by simp [topRep, topClass0, topVertex0]⟩
      · let a : Active levels012 branching ⊤ :=
          ⟨.inr ⟨0, v⟩, le_top.trans (levels012.le_envelope ⊤)⟩
        have h01 : link topVertex0 a := by simp [link, incident, branching, topVertex0, a]
        have h12 : link a ⟨.inl ⟨1, v⟩, hx⟩ := by simp [link, incident, branching, a]
        refine ⟨0, ?_⟩
        change Quot.mk link topVertex0 = Quot.mk link ⟨.inl ⟨1, v⟩, hx⟩
        apply (mk_eq_mk_iff _ _).2
        exact Relation.ReflTransGen.head h01 (.single h12)
      · fin_cases v
        exact ⟨1, by simp [topRep, topClass2, topVertex2]⟩
    | inr e =>
      rcases e with ⟨e, z⟩
      fin_cases e
      · have hlink : link topVertex0
            ⟨.inr ⟨0, z⟩, le_top.trans (levels012.le_envelope ⊤)⟩ := by
          simp [link, incident, branching, topVertex0]
        refine ⟨0, ?_⟩
        change Quot.mk link topVertex0 =
          Quot.mk link ⟨.inr ⟨0, z⟩, le_top.trans (levels012.le_envelope ⊤)⟩
        apply (mk_eq_mk_iff _ _).2
        exact .single hlink
      · exact Fin.elim0 z

example : Nat.card (Parts levels012 branching ⊤) = 2 :=
  card_of_cover topRep topRep_injective topRep_surjective

private noncomputable def envelopeEquivAt (S : CriticalValues 2) (L : Layers 2)
    (I : OpenInterval) :
    (L.data.toCosheaf S).obj I ≃ (L.data.toCosheaf S).obj (S.envelope I) :=
  Equiv.ofBijective ((L.data.toCosheaf S).map (S.envelopeUnit.app I))
    (S.bijective_map_envelopeUnit (L.data.toCosheaf_isConstructibleAt S)
      (L.data.toCosheaf_isIntervalCosheaf.{0, 0} S) I)

private theorem vertexStar_to_label (i : Fin 3) (v : Fin (branching.verts i)) :
    partsEquiv levels012 branching (levels012.J i)
      (Quot.mk link
        (⟨.inl ⟨i, v⟩,
          by simpa [support] using
            (levels012.J_le_envelope (levels012.value_mem_J i))⟩ :
          Active levels012 branching (levels012.J i))) =
      (branching.data.vertexLabel levels012 i) v := by
  let h := levels012.J_le_envelope (levels012.value_mem_J i)
  let F := branching.data.toCosheaf levels012
  let e := envelopeEquivAt levels012 branching (levels012.J i)
  have hmap : F.map (homOfLE h) ((branching.data.vertexLabel levels012 i) v) =
      e ((branching.data.vertexLabel levels012 i) v) := by
    change F.map (homOfLE h) ((branching.data.vertexLabel levels012 i) v) =
      F.map (levels012.envelopeUnit.app (levels012.J i))
        ((branching.data.vertexLabel levels012 i) v)
    exact TDA.Topology.map_apply_eq_of_thin F (homOfLE h)
      (levels012.envelopeUnit.app (levels012.J i)) ((branching.data.vertexLabel levels012 i) v)
  rw [partsEquiv_vertexLabel]
  change e.symm (F.map (homOfLE h) ((branching.data.vertexLabel levels012 i) v)) = _
  rw [hmap]
  exact e.symm_apply_apply _

private theorem gapClass_to_label (z : Fin 2) :
    partsEquiv levels012 branching (levels012.K 0) (gapClass z) =
      branching.data.edgeLabel levels012 0 z := by
  let h := levels012.le_envelope (levels012.K 0)
  let F := branching.data.toCosheaf levels012
  let e := envelopeEquivAt levels012 branching (levels012.K 0)
  have hmap : F.map (homOfLE h) ((branching.data.edgeLabel levels012 0) z) =
      e ((branching.data.edgeLabel levels012 0) z) := by
    change F.map (homOfLE h) ((branching.data.edgeLabel levels012 0) z) =
      F.map (levels012.envelopeUnit.app (levels012.K 0))
        ((branching.data.edgeLabel levels012 0) z)
    exact TDA.Topology.map_apply_eq_of_thin F (homOfLE h)
      (levels012.envelopeUnit.app (levels012.K 0)) ((branching.data.edgeLabel levels012 0) z)
  unfold gapClass
  rw [partsEquiv_arcLabel]
  change e.symm (F.map (homOfLE h) ((branching.data.edgeLabel levels012 0) z)) = _
  rw [hmap]
  exact e.symm_apply_apply _

private theorem gapClass_push_to_left (z : Fin 2) :
    partsEquiv levels012 branching (levels012.J 0)
        (push levels012 branching (levels012.K_le_J_castSucc 0) (gapClass z)) =
      branching.data.vertexLabel levels012 0 0 := by
  rw [partsEquiv_natural, gapClass_to_label]
  exact branching.data.map_K_le_J_castSucc_edgeLabel levels012 0 z

private theorem gapClass_push_to_right (z : Fin 2) :
    partsEquiv levels012 branching (levels012.J 1)
        (push levels012 branching (levels012.K_le_J_succ 0) (gapClass z)) =
      branching.data.vertexLabel levels012 1 z := by
  rw [partsEquiv_natural, gapClass_to_label]
  simpa [branching] using branching.data.map_K_le_J_succ_edgeLabel levels012 0 z

example (z : Fin 2) :
    partsEquiv levels012 branching (levels012.K 0) (gapClass z) =
      (branching.data.edgeLabel levels012 0) z := gapClass_to_label z

example :
    partsEquiv levels012 branching (levels012.J 0)
        (Quot.mk link
          (⟨.inl ⟨0, 0⟩,
            by simpa [support] using
              (levels012.J_le_envelope (levels012.value_mem_J 0))⟩ :
            Active levels012 branching (levels012.J 0))) =
      (branching.data.vertexLabel levels012 0) 0 := vertexStar_to_label 0 0

example (z : Fin 2) :
    (partsEquiv levels012 branching (levels012.K 0)).symm
        ((branching.data.edgeLabel levels012 0) z) = gapClass z := by
  rw [← gapClass_to_label]
  exact (partsEquiv levels012 branching (levels012.K 0)).symm_apply_apply _

example :
    (partsEquiv levels012 branching (levels012.J 0)).symm
        ((branching.data.vertexLabel levels012 0) 0) =
      Quot.mk link
        (⟨.inl ⟨0, 0⟩,
          by simpa [support] using
            (levels012.J_le_envelope (levels012.value_mem_J 0))⟩ :
          Active levels012 branching (levels012.J 0)) := by
  rw [← vertexStar_to_label 0 0]
  exact (partsEquiv levels012 branching (levels012.J 0)).symm_apply_apply _

example :
    partsEquiv levels012 branching (levels012.J 0)
        (push levels012 branching (levels012.K_le_J_castSucc 0) (gapClass 0)) =
      partsEquiv levels012 branching (levels012.J 0)
        (push levels012 branching (levels012.K_le_J_castSucc 0) (gapClass 1)) := by
  rw [gapClass_push_to_left, gapClass_push_to_left]

example :
    partsEquiv levels012 branching (levels012.J 1)
        (push levels012 branching (levels012.K_le_J_succ 0) (gapClass 0)) ≠
      partsEquiv levels012 branching (levels012.J 1)
        (push levels012 branching (levels012.K_le_J_succ 0) (gapClass 1)) := by
  rw [gapClass_push_to_right, gapClass_push_to_right]
  intro h
  have h' := (branching.data.vertexLabel levels012 1).injective h
  exact Fin.zero_ne_one h'

example : Nat.card (Parts levels012 branching levels012.lowerTail) = 0 := by
  rw [Nat.card_congr (partsEquiv levels012 branching levels012.lowerTail)]
  have hempty : IsEmpty ((branching.data.toCosheaf levels012).obj levels012.lowerTail) :=
    ⟨fun x => (branching.data.toCosheaf_isConstructibleAt levels012).isEmpty_lowerTail.false x⟩
  exact Nat.card_of_isEmpty

example : Nat.card (Parts levels012 branching levels012.upperTail) = 0 := by
  rw [Nat.card_congr (partsEquiv levels012 branching levels012.upperTail)]
  have hempty : IsEmpty ((branching.data.toCosheaf levels012).obj levels012.upperTail) :=
    ⟨fun x => (branching.data.toCosheaf_isConstructibleAt levels012).isEmpty_upperTail.false x⟩
  exact Nat.card_of_isEmpty

example : Nat.card (Parts levels012 branching ⊥) = 0 := by
  have hempty := isEmpty_parts levels012 branching (I := ⊥) (fun ⟨_, h⟩ => h)
  exact Nat.card_of_isEmpty

private noncomputable def oneLevel : CriticalValues 0 where
  value _ := 0
  strictMono := fun i j h => absurd h (by
    rw [show i = j from Fin.ext (by have := i.isLt; have := j.isLt; omega)]
    exact lt_irrefl j)

private def oneLevelLayers (k : ℕ) : Layers 0 where
  verts _ := k
  arcs e := Fin.elim0 e
  left e := Fin.elim0 e
  right e := Fin.elim0 e

private abbrev noVertices : Layers 0 := oneLevelLayers 0
private abbrev twoVertices : Layers 0 := oneLevelLayers 2

example : Nat.card (Parts oneLevel noVertices ⊤) = 0 := by
  rw [← oneLevel.J_eq_top_of_zero,
    Nat.card_congr ((partsEquiv oneLevel noVertices (oneLevel.J 0)).trans
      (noVertices.data.vertexLabel oneLevel 0).symm)]
  simp [noVertices, oneLevelLayers]

example : Nat.card (Parts oneLevel twoVertices ⊤) = 2 := by
  rw [← oneLevel.J_eq_top_of_zero,
    Nat.card_congr ((partsEquiv oneLevel twoVertices (oneLevel.J 0)).trans
      (twoVertices.data.vertexLabel oneLevel 0).symm)]
  simp [twoVertices, oneLevelLayers]

end

end TDA.Reeb.Complexity
