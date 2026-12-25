import TDA.Persistence.Reduction.ReductionDegreeComponents
import TDA.Persistence.Reduction.PersistencePairs
import TDA.Simplicial.VertexChainMap

/-!
# Homology bases from simplicial column reductions

Live persistence pairs and essential births label explicit homology bases in
each degree of a prefix and of a closed grade sublevel.
-/

universe u w

namespace TDA.Persistence.Reduction

open TDA.Simplicial TDA.Filtration

variable {V : Type u} [LinearOrder V]
variable {K : PreAbstractSimplicialComplex V} [Fintype (TotalFace K)]
variable {α : Type w} [LinearOrder α] {f : FilterFunction K α}
variable (k : Type u) [Field k] [DecidableEq k]

/-- The degree-`p` labels at stage `t` consist of pairs born before `t` and dying at or after it,
and essential faces born before `t`. -/
abbrev AliveFaceIndex (e : CompatibleOrder f)
    (R : Matrix (Fin (faceCount K)) (Fin (faceCount K)) k) (p t : ℕ) : Type u :=
  {q : Face K p × Face K (p + 1) //
      IsPersistencePair k e q.1 q.2 ∧
        (degreewiseFaceIndex e p q.1).val < t ∧
        t ≤ (degreewiseFaceIndex e (p + 1) q.2).val} ⊕
    {b : Face K p // IsEssential R (degreewiseFaceIndex e p b) ∧
        (degreewiseFaceIndex e p b).val < t}

/-- The homogeneous reduced death column of a live pair, or the homogeneous change column
of an essential face. -/
def reductionCycleVector (e : CompatibleOrder f)
    (R U : Matrix (Fin (faceCount K)) (Fin (faceCount K)) k) (p t : ℕ) :
    AliveFaceIndex k e R p t → Fin (faceCount K) → k
  | .inl q => faceDegreeComponent e p (R.col (degreewiseFaceIndex e (p + 1) q.1.2))
  | .inr b => faceDegreeComponent e p (U.col (degreewiseFaceIndex e p b.1))

private theorem reductionCycleVector_isOriginalCycle (e : CompatibleOrder f)
    {R U : Matrix (Fin (faceCount K)) (Fin (faceCount K)) k}
    (h : IsColumnReduction (faceBoundaryMatrix k e) R U) (p t : ℕ)
    (i : AliveFaceIndex k e R p t) :
    OriginalCycle (faceDegree e) (faceBoundaryMatrix k e) p t
      (reductionCycleVector k e R U p t i) := by
  cases i with
  | inl q =>
    let b := degreewiseFaceIndex e p q.1.1
    let d := degreewiseFaceIndex e (p + 1) q.1.2
    have hp : columnPivot (R.col d) = some b :=
      (isPersistencePair_iff_columnPivot_of_isColumnReduction k e h q.1.1 q.1.2).mp q.2.1
    have hb : faceDegree e b = p := degreewiseFaceIndex_degree e p q.1.1
    have hp' := faceDegreeComponent_reducedColumn_pivot k e R hp
    rw [hb] at hp'
    change OriginalCycle (faceDegree e) (faceBoundaryMatrix k e) p t
      (faceDegreeComponent e p (R.col d))
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      exact ((columnPivot_some_iff _ _).mp hp').2 i
        (show b < i from show b.val < i.val from lt_of_lt_of_le q.2.2.1 hi)
    · intro i hi
      simp [faceDegreeComponent, hi]
    · rw [← faceBoundaryMatrix_mulVec_faceDegreeComponent k e h p d,
        Matrix.mulVec_mulVec, faceBoundaryMatrix_sq_zero]
      simp
  | inr b =>
    let j := degreewiseFaceIndex e p b.1
    have hd : faceDegree e j = p := degreewiseFaceIndex_degree e p b.1
    have hz : R.col j = 0 := funext ((columnPivot_none_iff _).mp b.2.1.1)
    change OriginalCycle (faceDegree e) (faceBoundaryMatrix k e) p t
      (faceDegreeComponent e p (U.col j))
    rw [← hd]
    refine ⟨?_, ?_, faceBoundaryMatrix_mulVec_faceDegreeComponent_of_zero_reducedColumn k e h hz⟩
    · intro i hi
      exact faceDegreeComponent_changeColumn_eq_zero k e h (Or.inl
        (show j < i from show j.val < i.val from lt_of_lt_of_le b.2.2 hi))
    · intro i hi
      simp [faceDegreeComponent, hi]

/-- The prefix cycle with the all-face coordinates of the labeled reduction vector. -/
noncomputable def prefixReductionCycle (e : CompatibleOrder f)
    {R U : Matrix (Fin (faceCount K)) (Fin (faceCount K)) k}
    (h : IsColumnReduction (faceBoundaryMatrix k e) R U) (p t : ℕ)
    (i : AliveFaceIndex k e R p t) : simplicialCycles (e.prefixComplex t) k p :=
  (prefixCycleCoordinateEquiv k e t p).symm
    ⟨reductionCycleVector k e R U p t i, reductionCycleVector_isOriginalCycle k e h p t i⟩

/-- The all-face coordinates of the prefix cycle recover the labeled reduction vector. -/
theorem prefixReductionCycle_coordinates (e : CompatibleOrder f)
    {R U : Matrix (Fin (faceCount K)) (Fin (faceCount K)) k}
    (h : IsColumnReduction (faceBoundaryMatrix k e) R U) (p t : ℕ)
    (i : AliveFaceIndex k e R p t) :
    (prefixChainEquiv k e t p (prefixReductionCycle k e h p t i).1).1 =
      reductionCycleVector k e R U p t i := by
  exact congrArg Subtype.val ((prefixCycleCoordinateEquiv k e t p).apply_symm_apply _)

/-- The homology class of the labeled reduction cycle in the prefix. -/
noncomputable def prefixReductionClass (e : CompatibleOrder f)
    {R U : Matrix (Fin (faceCount K)) (Fin (faceCount K)) k}
    (h : IsColumnReduction (faceBoundaryMatrix k e) R U) (p t : ℕ)
    (i : AliveFaceIndex k e R p t) : simplicialHomology (e.prefixComplex t) k p :=
  simplicialHomologyClass k (e.prefixComplex t) p (prefixReductionCycle k e h p t i)

/-- The labeled reduction class carried from the prefix to the equal closed grade sublevel. -/
noncomputable def sublevelReductionClass (e : CompatibleOrder f)
    {R U : Matrix (Fin (faceCount K)) (Fin (faceCount K)) k}
    (h : IsColumnReduction (faceBoundaryMatrix k e) R U) (p : ℕ) (a : α)
    (i : AliveFaceIndex k e R p (e.sublevelCount a)) :
    simplicialHomology (f.sublevel a) k p :=
  (simplicialHomologyIncl k (e.sublevel_eq_prefixComplex a).symm.le p).hom
    (prefixReductionClass k e h p (e.sublevelCount a) i)

omit [DecidableEq k] in
private theorem changeCertificate {m : ℕ} (degree : Fin m → ℕ)
    (A : Matrix (Fin m) (Fin m) k) (hu : A.IsUpperTriangular)
    (hd : ∀ i, A i i = 1) (hg : ∀ i j, degree i ≠ degree j → A i j = 0) :
    TraceChangeCertificate degree A A⁻¹ := by
  have hdet : IsUnit A.det := by
    rw [Matrix.det_of_isUpperTriangular hu]
    simp [hd]
  let : Invertible A :=
    ((Matrix.isUnit_iff_isUnit_det _).mpr hdet).nonempty_invertible.some
  have hmul := Matrix.mul_nonsing_inv A hdet
  have hui := Matrix.blockTriangular_inv_of_blockTriangular hu
  refine ⟨hmul, Matrix.nonsing_inv_mul A hdet, hu, hd, hui, ?_, hg, ?_⟩
  · intro i
    have he := congrFun (congrFun hmul i) i
    rw [Matrix.mul_apply, Finset.sum_eq_single i] at he
    · simpa [hd] using he
    · intro j _ hji
      rcases lt_or_gt_of_ne hji with h | h
      · rw [hu h, zero_mul]
      · rw [hui h, mul_zero]
    · simp
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · have hb : A.BlockTriangular (OrderDual.toDual ∘ degree) :=
        fun r s hrs => hg r s (ne_of_lt hrs)
      exact (Matrix.blockTriangular_inv_of_blockTriangular hb) h
    · have hb : A.BlockTriangular degree := fun r s hrs => hg r s (ne_of_gt hrs)
      exact (Matrix.blockTriangular_inv_of_blockTriangular hb) h

private def labelBirth (e : CompatibleOrder f)
    {R : Matrix (Fin (faceCount K)) (Fin (faceCount K)) k} {p t : ℕ} :
    AliveFaceIndex k e R p t → Fin (faceCount K)
  | .inl q => degreewiseFaceIndex e p q.1.1
  | .inr b => degreewiseFaceIndex e p b.1

private noncomputable def labelEquiv (e : CompatibleOrder f)
    {R U : Matrix (Fin (faceCount K)) (Fin (faceCount K)) k}
    (h : IsColumnReduction (faceBoundaryMatrix k e) R U) (p t : ℕ) :
    AliveFaceIndex k e R p t ≃ {i // AliveCoordinate (faceDegree e) R p t i} := by
  let pairPivot := fun {b : Face K p} {d : Face K (p + 1)} =>
    (isPersistencePair_iff_columnPivot_of_isColumnReduction k e h b d).mp
  let toLive : AliveFaceIndex k e R p t → {i // AliveCoordinate (faceDegree e) R p t i} :=
    fun i => ⟨labelBirth k e i, by
      cases i with
      | inl q =>
        have hp := pairPivot q.2.1
        have hb : IsPivot R (degreewiseFaceIndex e p q.1.1) := ⟨_, hp⟩
        refine ⟨degreewiseFaceIndex_degree e p _, Or.inl ⟨hb, q.2.2.1, ?_⟩⟩
        change t ≤ (deathOfPivot R (degreewiseFaceIndex e p q.1.1) hb).val
        rw [deathOfPivot_unique R h.distinct _ _ hb hp]
        exact q.2.2.2
      | inr b => exact ⟨degreewiseFaceIndex_degree e p _, Or.inr b.2⟩⟩
  refine Equiv.ofBijective toLive ⟨?_, ?_⟩
  · intro x y hxy
    have hb : labelBirth k e x = labelBirth k e y := congrArg Subtype.val hxy
    have eqFace {q : ℕ} {b d : Face K q}
        (he : degreewiseFaceIndex e q b = degreewiseFaceIndex e q d) : b = d :=
      Subtype.ext ((degreewiseFaceIndex_eq_iff e b d).mp he)
    cases x with
    | inl x =>
      have hx := pairPivot x.2.1
      cases y with
      | inl y =>
        have he : x.val.1 = y.val.1 := eqFace hb
        have hp := pairPivot y.2.1
        rw [← he] at hp
        exact congrArg Sum.inl (Subtype.ext (Prod.ext he (eqFace (h.distinct _ _ _ hx hp))))
      | inr y =>
        exact (y.2.1.2 ⟨_, hx.trans (congrArg some hb)⟩).elim
    | inr x =>
      cases y with
      | inl y =>
        exact (x.2.1.2 ⟨_, (pairPivot y.2.1).trans (congrArg some hb.symm)⟩).elim
      | inr y => exact congrArg Sum.inr (Subtype.ext (eqFace hb))
  · rintro ⟨i, hi, hp | he⟩
    · let b := indexedFace e i p hi
      have hb := degreewiseFaceIndex_indexedFace e i p hi
      obtain ⟨hp, hlt, hge⟩ := hp
      let j := deathOfPivot R i hp
      have hj : columnPivot (R.col j) = some i := deathOfPivot_spec R i hp
      have hd := (h.faceDegree_eq_succ_of_columnPivot_eq_some k e hj).trans (congrArg (· + 1) hi)
      let d := indexedFace e j (p + 1) hd
      have hdi : degreewiseFaceIndex e (p + 1) d = j := degreewiseFaceIndex_indexedFace e j _ hd
      have hpair : IsPersistencePair k e b d := by
        apply (isPersistencePair_iff_columnPivot_of_isColumnReduction k e h b d).mpr
        rwa [hb, hdi]
      refine ⟨Sum.inl ⟨(b, d), hpair, ?_, ?_⟩, Subtype.ext hb⟩
      · rwa [hb]
      · rwa [hdi]
    · let b := indexedFace e i p hi
      have hb := degreewiseFaceIndex_indexedFace e i p hi
      exact ⟨Sum.inr ⟨b, by simpa only [b, hb, EssentialAlive] using he⟩, Subtype.ext hb⟩

private noncomputable def liveBasis {m : ℕ} (degree : Fin m → ℕ)
    (R : Matrix (Fin m) (Fin m) k) (p t : ℕ) :
    Module.Basis {i // AliveCoordinate degree R p t i} k (aliveSpace degree R p t) :=
  (Module.Basis.span ((Pi.basisFun k (Fin m)).linearIndependent.comp
    (Subtype.val : {i // AliveCoordinate degree R p t i} → Fin m) Subtype.val_injective)).map
    (LinearEquiv.ofEq _ _ (by
      rw [aliveSpace_eq_spanSubset, Pi.spanSubset, Set.range_comp, Subtype.range_coe_subtype]))

private theorem liveBasis_val {m : ℕ} (degree : Fin m → ℕ)
    (R : Matrix (Fin m) (Fin m) k) (p t : ℕ) (i : {j // AliveCoordinate degree R p t j}) :
    (liveBasis k degree R p t i).val = Pi.single i.val 1 := by
  simp [liveBasis, Module.Basis.map_apply]

private theorem liveSingleton_cycle {m : ℕ} {degree : Fin m → ℕ}
    {R : Matrix (Fin m) (Fin m) k} {p t : ℕ} {i : Fin m}
    (hi : AliveCoordinate degree R p t i) (hz : columnPivot (R.col i) = none) :
    NormalCycle degree R p t (Pi.single i 1) := by
  have ht : i.val < t := by
    rcases hi.2 with ⟨_, ht, _⟩ | ⟨_, ht⟩ <;> exact ht
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    exact Pi.single_eq_of_ne (fun h => (Nat.not_lt_of_ge (h ▸ hj)) ht) _
  · intro j hj
    exact Pi.single_eq_of_ne (fun h => hj ((congrArg degree h).trans hi.1)) _
  · rw [Matrix.mulVec_single_one, normalDifferential_zero_column R i hz]

omit [LinearOrder V] [DecidableEq k] in
private theorem restrictedReducedColumn (e : CompatibleOrder f)
    (R U : Matrix (Fin (faceCount K)) (Fin (faceCount K)) k)
    (j : Fin (faceCount K)) (p : ℕ) (hd : faceDegree e j = p + 1) :
    (degreeRestrictedReduction e R U).1.col j = faceDegreeComponent e p (R.col j) := by
  funext i
  change (if faceDegree e j = faceDegree e i + 1 then R i j else 0) =
    (if faceDegree e i = p then R i j else 0)
  simp [hd, eq_comm]

/-- The labeled reduction classes form a basis of prefix homology. -/
theorem exists_prefixHomologyBasis_of_isColumnReduction (e : CompatibleOrder f)
    {R U : Matrix (Fin (faceCount K)) (Fin (faceCount K)) k}
    (h : IsColumnReduction (faceBoundaryMatrix k e) R U) (p t : ℕ) :
    ∃ B : Module.Basis (AliveFaceIndex k e R p t) k
        (simplicialHomology (e.prefixComplex t) k p),
      ⇑B = prefixReductionClass k e h p t := by
  let D := faceBoundaryMatrix k e
  let degree := faceDegree e
  let R' := (degreeRestrictedReduction e R U).1
  let U' := (degreeRestrictedReduction e R U).2
  have h' : IsColumnReduction D R' U' := h.degreeRestricted k e
  have hD2 : D * D = 0 := faceBoundaryMatrix_sq_zero k e
  have hdegree : LowersDegree degree R' := by
    intro i j hn
    by_contra hd
    exact hn (ite_eq_right hd)
  have hc : TraceChangeCertificate degree U' U'⁻¹ :=
    changeCertificate k degree U' h'.upper h'.diag (by
      intro i j hn
      exact ite_eq_right hn)
  let C := prefixCycleCoordinateEquiv k e t p
  let L := originalLiveMap degree D R' U' U'⁻¹ hD2 h'.eq_mul hc hdegree h'.distinct p t
  have hbound : (simplicialBoundaries (e.prefixComplex t) k p).map C.toLinearMap =
      LinearMap.ker L := by
    ext x
    rw [Submodule.map_equiv_eq_comap_symm]
    change C.symm x ∈ simplicialBoundaries (e.prefixComplex t) k p ↔ x ∈ LinearMap.ker L
    have hx : (prefixChainEquiv k e t p (C.symm x).1).1 = x.1 :=
      congrArg Subtype.val (C.apply_symm_apply x)
    rw [prefixChainEquiv_boundary_iff, hx]
    exact (originalHomology_kernel_eq_boundaries degree D R' U' U'⁻¹
      hD2 h'.eq_mul hc hdegree h'.distinct p t x).symm
  let Q := Submodule.Quotient.equiv (R := k) (R₂ := k)
    (M := simplicialCycles (e.prefixComplex t) k p)
    (N := originalCycleSpace degree D p t)
    (σ₁₂ := RingHom.id k) (σ₂₁ := RingHom.id k)
    (simplicialBoundaries (e.prefixComplex t) k p) (LinearMap.ker L) C hbound
  let H := (homologyKernelQuotient.{u,u,u} k (simplicialChainComplex (e.prefixComplex t) k) p)
  let A := originalHomologyEquivAlive degree D R' U' U'⁻¹ hD2 h'.eq_mul hc hdegree h'.distinct p t
  let E := H.toLinearEquiv.trans (Q.trans A)
  have hclass (z : simplicialCycles (e.prefixComplex t) k p) :
      E (simplicialHomologyClass k (e.prefixComplex t) p z) = L (C z) := by
    change A (Q (H.hom.hom (simplicialHomologyClass k (e.prefixComplex t) p z))) = _
    rw [simplicialHomologyClass_quotient]
    change A (Submodule.Quotient.mk (C z)) = _
    exact LinearMap.quotKerEquivOfSurjective_apply_mk _ _ _
  let labels : AliveFaceIndex k e R p t ≃ AliveFaceIndex k e R' p t :=
    Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight (fun b =>
      and_congr_left' (h.degreeRestricted_isEssential_iff k e (degreewiseFaceIndex e p b)).symm))
  let I := labels.trans (labelEquiv k e h' p t)
  have hbirth (i : AliveFaceIndex k e R p t) : (I i).val = labelBirth k e i := by
    cases i <;> rfl
  have pairPivot (q : {q : Face K p × Face K (p + 1) //
      IsPersistencePair k e q.1 q.2 ∧ (degreewiseFaceIndex e p q.1).val < t ∧
        t ≤ (degreewiseFaceIndex e (p + 1) q.2).val}) :
      columnPivot (R'.col (degreewiseFaceIndex e (p + 1) q.1.2)) =
        some (degreewiseFaceIndex e p q.1.1) :=
    (h.degreeRestricted_columnPivot k e _).trans
      ((isPersistencePair_iff_columnPivot_of_isColumnReduction k e h _ _).mp q.2.1)
  let scale : AliveFaceIndex k e R p t → kˣ
    | .inl q => Units.mk0 _ ((columnPivot_some_iff _ _).mp (pairPivot q)).1
    | .inr _ => 1
  have hvector (i : AliveFaceIndex k e R p t) :
      (scale i : k) • normalColumn R' U' (I i).val = reductionCycleVector k e R U p t i := by
    rw [hbirth]
    cases i with
    | inl q =>
      let b := degreewiseFaceIndex e p q.1.1
      let d := degreewiseFaceIndex e (p + 1) q.1.2
      have hp : IsPivot R' b := ⟨d, pairPivot q⟩
      have hn : R' b d ≠ 0 := ((columnPivot_some_iff _ _).mp (pairPivot q)).1
      change R' b d • normalColumn R' U' b = faceDegreeComponent e p (R.col d)
      rw [normalColumn_pivot R' U' b hp, deathOfPivot_unique R' h'.distinct b d hp (pairPivot q),
        smul_smul, mul_inv_cancel₀ hn, one_smul]
      exact restrictedReducedColumn k e R U d p (degreewiseFaceIndex_degree e (p + 1) q.1.2)
    | inr b =>
      let j := degreewiseFaceIndex e p b.1
      have he := (h.degreeRestricted_isEssential_iff k e j).mpr b.2.1
      change (1 : k) • normalColumn R' U' j = faceDegreeComponent e p (U.col j)
      rw [one_smul, normalColumn_nonpivot R' U' j he.2]
      change faceDegreeComponent e (faceDegree e j) (U.col j) = _
      rw [degreewiseFaceIndex_degree]
  let B := ((liveBasis k degree R' p t).reindex I.symm).unitsSMul scale
  refine ⟨B.map E.symm, ?_⟩
  funext i
  let j := I i
  have hz : columnPivot (R'.col j.val) = none := by
    rcases j.property.2 with ⟨hp, _, _⟩ | he
    · exact pivot_not_death degree D R' U' U'⁻¹ hD2 h'.eq_mul hc h'.distinct _ hp
    · exact he.1.1
  let y : normalCycleSpace degree R' p t :=
    ⟨Pi.single j.val 1, liveSingleton_cycle k j.property hz⟩
  let F := cycleBasisEquiv degree D R' U' U'⁻¹ hD2 h'.eq_mul hc hdegree h'.distinct p t
  have hFy : (F y).val = normalColumn R' U' j.val := by
    change (normalMatrix R' U').mulVec (Pi.single j.val 1) = _
    rw [Matrix.mulVec_single_one]
    rfl
  have hcyc : C (prefixReductionCycle k e h p t i) = (scale i : k) • F y := by
    apply Subtype.ext
    change (prefixChainEquiv k e t p (prefixReductionCycle k e h p t i).1).1 =
      (scale i : k) • (F y).val
    rw [prefixReductionCycle_coordinates, hFy, hvector]
  have hL : L (F y) = liveBasis k degree R' p t j := by
    change cycleLiveMap degree R' p t (F.symm (F y)) = _
    rw [F.symm_apply_apply]
    apply Subtype.ext
    rw [liveBasis_val]
    exact aliveRepresentative_single_survives degree R' p t j.val j.property
  apply E.injective
  change E (E.symm (B i)) =
    E (simplicialHomologyClass k (e.prefixComplex t) p (prefixReductionCycle k e h p t i))
  rw [E.apply_symm_apply, hclass, hcyc, map_smul, hL]
  simp [B, Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply, j, Units.smul_def]

/-- The labeled reduction classes form a basis of closed sublevel homology. -/
theorem exists_sublevelHomologyBasis_of_isColumnReduction (e : CompatibleOrder f)
    {R U : Matrix (Fin (faceCount K)) (Fin (faceCount K)) k}
    (h : IsColumnReduction (faceBoundaryMatrix k e) R U) (p : ℕ) (a : α) :
    ∃ B : Module.Basis (AliveFaceIndex k e R p (e.sublevelCount a)) k
        (simplicialHomology (f.sublevel a) k p),
      ⇑B = sublevelReductionClass k e h p a := by
  let he := (e.sublevel_eq_prefixComplex a).symm
  let incl := simplicialHomologyIncl k he.le p
  let instIso := simplicialHomologyIncl_isIso_of_eq k he.le he p
  let iso := CategoryTheory.asIso incl
  let E : simplicialHomology (e.prefixComplex (e.sublevelCount a)) k p ≃ₗ[k]
      simplicialHomology (f.sublevel a) k p :=
    { incl.hom with
      invFun := iso.inv.hom
      left_inv := fun x => congrArg (fun m => ModuleCat.Hom.hom m x) iso.hom_inv_id
      right_inv := fun x => congrArg (fun m => ModuleCat.Hom.hom m x) iso.inv_hom_id }
  obtain ⟨B, hB⟩ := exists_prefixHomologyBasis_of_isColumnReduction k e h p (e.sublevelCount a)
  refine ⟨B.map E, ?_⟩
  funext i
  change incl.hom (B i) = incl.hom (prefixReductionClass k e h p (e.sublevelCount a) i)
  rw [congrFun hB i]

/-- The dimension of prefix homology counts its live pairs and essential faces. -/
theorem finrank_prefixHomology_of_isColumnReduction (e : CompatibleOrder f)
    {R U : Matrix (Fin (faceCount K)) (Fin (faceCount K)) k}
    (h : IsColumnReduction (faceBoundaryMatrix k e) R U) (p t : ℕ) :
    Module.finrank k (simplicialHomology (e.prefixComplex t) k p) =
      Nat.card (AliveFaceIndex k e R p t) := by
  obtain ⟨B, _⟩ := exists_prefixHomologyBasis_of_isColumnReduction k e h p t
  exact Module.finrank_eq_nat_card_basis B

/-- The dimension of closed sublevel homology counts its live pairs and essential faces. -/
theorem finrank_sublevelHomology_of_isColumnReduction (e : CompatibleOrder f)
    {R U : Matrix (Fin (faceCount K)) (Fin (faceCount K)) k}
    (h : IsColumnReduction (faceBoundaryMatrix k e) R U) (p : ℕ) (a : α) :
    Module.finrank k (simplicialHomology (f.sublevel a) k p) =
      Nat.card (AliveFaceIndex k e R p (e.sublevelCount a)) := by
  obtain ⟨B, _⟩ := exists_sublevelHomologyBasis_of_isColumnReduction k e h p a
  exact Module.finrank_eq_nat_card_basis B

end TDA.Persistence.Reduction
