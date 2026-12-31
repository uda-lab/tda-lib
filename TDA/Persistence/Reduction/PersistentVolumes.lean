import TDA.Persistence.Reduction.PersistencePairs
import TDA.Persistence.Reduction.ReductionDegreeComponents

/-!
# Persistent volume constraints for simplex pairs

The constraint set is expressed using the library's filtered face order,
simplicial boundary, and column reduction.
-/

universe u w

namespace TDA.Persistence.Reduction

open TDA.Persistence TDA.Simplicial TDA.Filtration

variable {V : Type u} [LinearOrder V]
variable {K : PreAbstractSimplicialComplex V} [Fintype (TotalFace K)]
variable {α : Type w} [LinearOrder α] {f : FilterFunction K α}
variable (k : Type u) [Field k] [DecidableEq k]

/-- The constraint set for a birth–death pair, using the library's normalization and boundary
data. Correspondence locator: `Obayashi23-VoR`, §2.3, p. 679, Eq. 10. -/
def persistentVolumes (e : CompatibleOrder f) {p : ℕ}
    (b : Face K p) (d : Face K (p + 1)) : Set (Chain K k (p + 1)) :=
  {v | v d = 1 ∧
    (∀ s : Face K (p + 1),
      (degreewiseFaceIndex e (p + 1) s ≤ degreewiseFaceIndex e p b ∨
        degreewiseFaceIndex e (p + 1) d < degreewiseFaceIndex e (p + 1) s) →
      v s = 0) ∧
    (boundary K k p v) b ≠ 0 ∧
    ∀ s : Face K p,
      degreewiseFaceIndex e p b < degreewiseFaceIndex e p s →
      degreewiseFaceIndex e p s < degreewiseFaceIndex e (p + 1) d →
      (boundary K k p v) s = 0}

omit [LinearOrder V] in
/-- Every prefix complex from a compatible order is a subcomplex of the original complex. -/
theorem prefixComplex_le_self (e : CompatibleOrder f) (t : ℕ) :
    e.prefixComplex t ≤ K := by
  intro s hs
  exact ((e.mem_prefixComplex t s).mp hs).1

omit [Fintype (TotalFace K)] in
private theorem boundary_single_coeff
    (R : Type*) [CommRing R] {p : ℕ} (b : Face K p) (d : Face K (p + 1)) :
    (boundary K R p (Finsupp.single d (1 : R))) b =
      ∑ i : Fin (p + 2),
        if deletedFace K p d i = b then (-1 : R) ^ (i : ℕ) else 0 := by
  classical
  rw [boundary_single]
  rw [smul_apply, one_smul, sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hdel : deletedFace K p d i = b
  · simp [hdel]
  · simp [hdel]

/-- Evaluation of a single-face boundary is the corresponding degreewise matrix entry. -/
theorem boundary_single_faceBoundaryMatrix
    {p : ℕ} (e : CompatibleOrder f) (b : Face K p) (d : Face K (p + 1)) :
    (boundary K k p (Finsupp.single d (1 : k))) b =
      faceBoundaryMatrix (K := K) k e (degreewiseFaceIndex (K := K) e p b)
        (degreewiseFaceIndex (K := K) e (p + 1) d) := by
  have hcoeff := boundary_single_coeff (K := K) k b d
  letI : Fintype (Face K (p + 1)) := Fintype.ofFinite _
  have hentry := faceBoundaryMatrix_of_degree (K := K) k e
    (degreewiseFaceIndex (K := K) e p b)
    (degreewiseFaceIndex (K := K) e (p + 1) d) p
    (degreewiseFaceIndex_degree e p b) (degreewiseFaceIndex_degree e (p + 1) d)
  rw [indexedFace_degreewiseFaceIndex e p b,
    indexedFace_degreewiseFaceIndex e (p + 1) d] at hentry
  have hmatrix := boundaryMatrix_apply K k p b d
  rw [hmatrix] at hentry
  exact hcoeff.trans hentry.symm

omit [LinearOrder V] in
private theorem faceIncl_injective {L M : PreAbstractSimplicialComplex V}
    (h : L ≤ M) (q : ℕ) : Function.Injective (faceIncl h q) := by
  intro s t hst
  apply Subtype.ext
  exact congrArg (fun x : Face M q => x.1) hst

omit [LinearOrder V] [DecidableEq k] in
private theorem chainIncl_apply {L M : PreAbstractSimplicialComplex V}
    (h : L ≤ M) (q : ℕ) (c : Chain L k q) (s : Face L q) :
    chainIncl k h q c (faceIncl h q s) = c s := by
  classical
  change Finsupp.mapDomain (faceIncl h q) c (faceIncl h q s) = c s
  exact Finsupp.mapDomain_apply_of_injective (faceIncl_injective h q) c s

private def prefixFace (e : CompatibleOrder f) (t q : ℕ)
    (s : Face K q) (hs : (degreewiseFaceIndex e q s).val < t) :
    Face (e.prefixComplex t) q :=
  ⟨s.1, (e.mem_prefixComplex t s.1).mpr
      ⟨s.2.1, by simpa only [degreewiseFaceIndex] using hs⟩,
    s.2.2⟩

omit [LinearOrder V] in
private theorem prefixFace_incl (e : CompatibleOrder f) (t q : ℕ)
    (s : Face K q) (hs : (degreewiseFaceIndex e q s).val < t) :
    faceIncl (prefixComplex_le_self e t) q (prefixFace e t q s hs) = s := by
  apply Subtype.ext
  rfl

private theorem prefixIndexedFace_prefixFace (e : CompatibleOrder f) (t q : ℕ)
    (s : Face K q) (hs : (degreewiseFaceIndex e q s).val < t) :
    prefixIndexedFace e t q
        ⟨degreewiseFaceIndex e q s,
          ⟨hs, degreewiseFaceIndex_degree e q s⟩⟩ = prefixFace e t q s hs := by
  apply Subtype.ext
  change (e.enum (e.enum.symm ⟨s.1, s.2.1⟩)).val = s.1
  exact congrArg Subtype.val (e.enum.apply_symm_apply ⟨s.1, s.2.1⟩)

private noncomputable def restrictChainToPrefix (e : CompatibleOrder f) (t q : ℕ)
    (c : Chain K k q) :
    Chain (e.prefixComplex t) k q :=
  Finsupp.lcomapDomain (R := k) (M := k) (faceIncl (prefixComplex_le_self e t) q)
    (faceIncl_injective (prefixComplex_le_self e t) q) c

omit [LinearOrder V] [DecidableEq k] in
private theorem restrictChainToPrefix_incl (e : CompatibleOrder f) (t q : ℕ)
    (c : Chain K k q)
    (hc : ∀ s : Face K q, c s ≠ 0 → (degreewiseFaceIndex e q s).val < t) :
    chainIncl k (prefixComplex_le_self e t) q
      (restrictChainToPrefix k e t q c) = c := by
  classical
  change Finsupp.mapDomain (faceIncl (prefixComplex_le_self e t) q)
    (Finsupp.comapDomain (faceIncl (prefixComplex_le_self e t) q) c
      (faceIncl_injective (prefixComplex_le_self e t) q).injOn) = c
  apply Finsupp.mapDomain_comapDomain _
    (faceIncl_injective (prefixComplex_le_self e t) q) c
  intro s hs
  have hcs : c s ≠ 0 := Finsupp.mem_support_iff.mp hs
  exact ⟨prefixFace e t q s (hc s hcs), prefixFace_incl e t q s (hc s hcs)⟩

omit [LinearOrder V] [DecidableEq k] in
private theorem chainIncl_apply_zero_of_not_range {L M : PreAbstractSimplicialComplex V}
    (h : L ≤ M) (q : ℕ) (c : Chain L k q) (s : Face M q)
    (hs : s ∉ Set.range (faceIncl h q)) : chainIncl k h q c s = 0 := by
  classical
  change Finsupp.mapDomain (faceIncl h q) c s = 0
  exact Finsupp.mapDomain_of_notMem_range c s hs

omit [LinearOrder V] in
private theorem prefix_not_range (e : CompatibleOrder f) (t q : ℕ)
    (s : Face K q) (hs : ¬ (degreewiseFaceIndex e q s).val < t) :
    s ∉ Set.range (faceIncl (prefixComplex_le_self e t) q) := by
  rintro ⟨s', hss'⟩
  have hmem : s.1 ∈ e.prefixComplex t := by
    rw [← congrArg Subtype.val hss']
    exact s'.2.1
  obtain ⟨_, hidx⟩ := (e.mem_prefixComplex t s.1).mp hmem
  exact hs (by simpa only [degreewiseFaceIndex] using hidx)

private theorem prefixCoordinate (e : CompatibleOrder f) (t q : ℕ)
    (c : Chain (e.prefixComplex t) k q) (s : Face K q)
    (hs : (degreewiseFaceIndex e q s).val < t) :
    (prefixChainEquiv k e t q c).1 (degreewiseFaceIndex e q s) =
      chainIncl k (prefixComplex_le_self e t) q c s := by
  let s' := prefixFace e t q s hs
  have hi : (degreewiseFaceIndex e q s).val < t ∧
      faceDegree e (degreewiseFaceIndex e q s) = q :=
    ⟨hs, degreewiseFaceIndex_degree e q s⟩
  have hface : prefixIndexedFace e t q ⟨degreewiseFaceIndex e q s, hi⟩ = s' := by
    exact prefixIndexedFace_prefixFace e t q s hs
  rw [prefixChainEquiv_apply k e t q c _ hi, hface]
  rw [← prefixFace_incl e t q s hs]
  exact (chainIncl_apply k (prefixComplex_le_self e t) q c s').symm

private theorem prefixBoundary_eval (e : CompatibleOrder f) (t p : ℕ)
    (c : Chain (e.prefixComplex t) k (p + 1)) (s : Face K p)
    (hs : (degreewiseFaceIndex e p s).val < t) :
    (faceBoundaryMatrix k e).mulVec
        (prefixChainEquiv k e t (p + 1) c).1 (degreewiseFaceIndex e p s) =
      (boundary K k p (chainIncl k (prefixComplex_le_self e t) (p + 1) c)) s := by
  let s' := prefixFace e t p s hs
  have hi : (degreewiseFaceIndex e p s).val < t ∧
      faceDegree e (degreewiseFaceIndex e p s) = p :=
    ⟨hs, degreewiseFaceIndex_degree e p s⟩
  have hface : prefixIndexedFace e t p ⟨degreewiseFaceIndex e p s, hi⟩ = s' := by
    exact prefixIndexedFace_prefixFace e t p s hs
  have hmat := congrFun (faceBoundaryMatrix_mulVec_prefix k e t p c)
    (degreewiseFaceIndex e p s)
  rw [prefixChainEquiv_apply k e t p _ _ hi, hface] at hmat
  have hnat := congrArg (fun z : Chain K k p => z s)
    (LinearMap.congr_fun (boundary_chainIncl k (prefixComplex_le_self e t) p) c)
  have hnat' : (boundary K k p
      (chainIncl k (prefixComplex_le_self e t) (p + 1) c)) s =
      (boundary (e.prefixComplex t) k p c) s' := by
    calc
      _ = chainIncl k (prefixComplex_le_self e t) p
          (boundary (e.prefixComplex t) k p c) s := hnat
      _ = _ := by
        rw [← prefixFace_incl e t p s hs]
        exact chainIncl_apply k (prefixComplex_le_self e t) p
          (boundary (e.prefixComplex t) k p c) s'
  exact hmat.trans hnat'.symm

omit [DecidableEq k] in
private theorem boundary_of_chain_is_cycle (L : PreAbstractSimplicialComplex V)
    {p : ℕ} (c : Chain L k (p + 1)) :
    boundary L k p c ∈ simplicialCycles L k p := by
  cases p with
  | zero => rw [simplicialCycles_zero]; trivial
  | succ q =>
      rw [simplicialCycles_succ, LinearMap.mem_ker]
      have h := congrArg (fun F => F c) (boundary_comp_boundary L k q)
      simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using h

omit [DecidableEq k] in
theorem persistentVolume_boundary_not_cycle_before_birth
    (e : CompatibleOrder f) {p : ℕ} (b : Face K p) (d : Face K (p + 1))
    (v : Chain K k (p + 1))
    (hv : v ∈ persistentVolumes k e b d) :
    ¬ ∃ z : simplicialCycles
        (e.prefixComplex (degreewiseFaceIndex e p b).val) k p,
      chainIncl k
        (prefixComplex_le_self e (degreewiseFaceIndex e p b).val) p z.1 =
          boundary K k p v := by
  rintro ⟨z, hz⟩
  have hbnot : b ∉ Set.range
      (faceIncl (prefixComplex_le_self e (degreewiseFaceIndex e p b).val) p) :=
    prefix_not_range e (degreewiseFaceIndex e p b).val p b (by simp)
  have hzero := chainIncl_apply_zero_of_not_range k
    (prefixComplex_le_self e (degreewiseFaceIndex e p b).val) p z.1 b hbnot
  have hbirth := hv.2.2.1
  have heval := congrArg (fun c : Chain K k p => c b) hz
  rw [hzero] at heval
  exact hbirth heval.symm

omit [DecidableEq k] in
theorem persistentVolume_boundary_cycle_at_birth
    (e : CompatibleOrder f) {p : ℕ} (b : Face K p) (d : Face K (p + 1))
    (v : Chain K k (p + 1))
    (hv : v ∈ persistentVolumes k e b d) :
    ∃ z : simplicialCycles
        (e.prefixComplex ((degreewiseFaceIndex e p b).val + 1)) k p,
      chainIncl k
        (prefixComplex_le_self e ((degreewiseFaceIndex e p b).val + 1)) p z.1 =
          boundary K k p v := by
  rcases hv with ⟨_, hvSupport, _, hvBoundary⟩
  let td := (degreewiseFaceIndex e (p + 1) d).val + 1
  have hvThroughDeath : ∀ s : Face K (p + 1), v s ≠ 0 →
      (degreewiseFaceIndex e (p + 1) s).val < td := by
    intro s hs
    by_contra hnot
    have hdeath : degreewiseFaceIndex e (p + 1) d <
        degreewiseFaceIndex e (p + 1) s := by
      apply Fin.lt_iff_val_lt_val.mpr
      omega
    exact hs (hvSupport s (Or.inr hdeath))
  let cD := restrictChainToPrefix k e td (p + 1) v
  have hincD : chainIncl k (prefixComplex_le_self e td) (p + 1) cD = v :=
    restrictChainToPrefix_incl k e td (p + 1) v hvThroughDeath
  let y := boundary K k p v
  let yD := boundary (e.prefixComplex td) k p cD
  have hyD : chainIncl k (prefixComplex_le_self e td) p yD = y := by
    calc
      _ = boundary K k p (chainIncl k (prefixComplex_le_self e td) (p + 1) cD) :=
        (LinearMap.congr_fun (boundary_chainIncl k (prefixComplex_le_self e td) p) cD).symm
      _ = y := by rw [hincD]
  let tb := (degreewiseFaceIndex e p b).val + 1
  have hySupport : ∀ s : Face K p, y s ≠ 0 →
      (degreewiseFaceIndex e p s).val < tb := by
    intro s hys
    by_contra hnot
    have hbLt : degreewiseFaceIndex e p b < degreewiseFaceIndex e p s := by
      apply Fin.lt_iff_val_lt_val.mpr
      omega
    by_cases hbeforeDeath : (degreewiseFaceIndex e p s).val < td
    · have hsNeD : degreewiseFaceIndex e p s ≠ degreewiseFaceIndex e (p + 1) d := by
        intro heq
        have hsp := degreewiseFaceIndex_degree e p s
        rw [heq, degreewiseFaceIndex_degree e (p + 1) d] at hsp
        omega
      have hsLtD : degreewiseFaceIndex e p s < degreewiseFaceIndex e (p + 1) d := by
        apply Fin.lt_iff_val_lt_val.mpr
        omega
      exact hys (hvBoundary s hbLt hsLtD)
    · have hnotRange := prefix_not_range e td p s (by omega)
      have hz := chainIncl_apply_zero_of_not_range k
        (prefixComplex_le_self e td) p yD s hnotRange
      exact hys (by rw [← hyD]; exact hz)
  let cB := restrictChainToPrefix k e tb p y
  have hincB : chainIncl k (prefixComplex_le_self e tb) p cB = y :=
    restrictChainToPrefix_incl k e tb p y hySupport
  have hcycle : cB ∈ simplicialCycles (e.prefixComplex tb) k p := by
    cases p with
    | zero => rw [simplicialCycles_zero]; trivial
    | succ q =>
        rw [simplicialCycles_succ, LinearMap.mem_ker]
        have hmap : chainIncl k (prefixComplex_le_self e tb) q
            (boundary (e.prefixComplex tb) k q cB) = 0 := by
          calc
            chainIncl k (prefixComplex_le_self e tb) q
                (boundary (e.prefixComplex tb) k q cB) =
              boundary K k q (chainIncl k (prefixComplex_le_self e tb) (q + 1) cB) :=
                (LinearMap.congr_fun (boundary_chainIncl k
                  (prefixComplex_le_self e tb) q) cB).symm
            _ = boundary K k q (boundary K k (q + 1) v) := by rw [hincB]
            _ = 0 := by
              have h := congrArg (fun F => F v) (boundary_comp_boundary K k q)
              simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using h
        have hmap' : chainIncl k (prefixComplex_le_self e tb) q
            (boundary (e.prefixComplex tb) k q cB) =
              chainIncl k (prefixComplex_le_self e tb) q 0 := by
          simpa using hmap
        exact (Finsupp.mapDomain_injective
          (faceIncl_injective (prefixComplex_le_self e tb) q)) hmap'
  exact ⟨⟨cB, hcycle⟩, hincB⟩

theorem persistentVolume_boundary_not_boundary_before_death
    (e : CompatibleOrder f) {p : ℕ} (b : Face K p) (d : Face K (p + 1))
    (hpair : IsPersistencePair k e b d) (v : Chain K k (p + 1))
    (hv : v ∈ persistentVolumes k e b d) :
    ¬ ∃ z : simplicialBoundaries
        (e.prefixComplex (degreewiseFaceIndex e (p + 1) d).val) k p,
      chainIncl k
        (prefixComplex_le_self e (degreewiseFaceIndex e (p + 1) d).val) p z.1.1 =
          boundary K k p v := by
  classical
  let j := degreewiseFaceIndex e (p + 1) d
  let t := j.val + 1
  rcases hv with ⟨hvd, hvSupport, _, _⟩
  have hvThrough : ∀ s : Face K (p + 1), v s ≠ 0 →
      (degreewiseFaceIndex e (p + 1) s).val < t := by
    intro s hs
    by_contra hnot
    have hdeath : j < degreewiseFaceIndex e (p + 1) s := by
      apply Fin.lt_iff_val_lt_val.mpr
      omega
    exact hs (hvSupport s (Or.inr hdeath))
  let cV := restrictChainToPrefix k e t (p + 1) v
  have hVincl : chainIncl k (prefixComplex_le_self e t) (p + 1) cV = v :=
    restrictChainToPrefix_incl k e t (p + 1) v hvThrough
  rintro ⟨z, hz⟩
  obtain ⟨w, hw⟩ := (mem_simplicialBoundaries_iff k
    (e.prefixComplex j.val) p z.1).mp z.2
  have hJ : e.prefixComplex j.val ≤ K := prefixComplex_le_self e j.val
  have hT : e.prefixComplex t ≤ K := prefixComplex_le_self e t
  have hJT : e.prefixComplex j.val ≤ e.prefixComplex t :=
    e.prefixComplex_mono (Nat.le_succ j.val)
  let wT := chainIncl k hJT (p + 1) w
  let c := cV - wT
  have hcIncl : chainIncl k (prefixComplex_le_self e t) (p + 1) c =
      v - chainIncl k (prefixComplex_le_self e j.val) (p + 1) w := by
    calc
      _ = chainIncl k hT (p + 1) cV - chainIncl k hT (p + 1) wT := by
        simp [c, map_sub]
      _ = v - chainIncl k hJ (p + 1) w := by
        rw [hVincl]
        congr 1
        change ((chainIncl k hT (p + 1)).comp (chainIncl k hJT (p + 1))) w =
          chainIncl k hJ (p + 1) w
        rw [← chainIncl_comp k hJT hT (p + 1)]
  have hcycle : boundary (e.prefixComplex t) k p c = 0 := by
    have hmap : chainIncl k hT p (boundary (e.prefixComplex t) k p c) = 0 := by
      calc
        chainIncl k hT p (boundary (e.prefixComplex t) k p c) =
            boundary K k p (chainIncl k hT (p + 1) c) :=
          (LinearMap.congr_fun (boundary_chainIncl k hT p) c).symm
        _ = boundary K k p (v - chainIncl k hJ (p + 1) w) := by rw [hcIncl]
        _ = 0 := by
          have heq : boundary K k p v =
              boundary K k p (chainIncl k hJ (p + 1) w) := by
            calc
              _ = chainIncl k hJ p z.1 := hz.symm
              _ = chainIncl k hJ p (boundary (e.prefixComplex j.val) k p w) := by rw [hw]
              _ = _ := (LinearMap.congr_fun (boundary_chainIncl k hJ p) w).symm
          rw [map_sub, heq, sub_self]
    have hmap' : chainIncl k hT p (boundary (e.prefixComplex t) k p c) =
        chainIncl k hT p 0 := by
      simpa using hmap
    exact (Finsupp.mapDomain_injective (faceIncl_injective hT p)) hmap'
  have hcoordZero : (faceBoundaryMatrix k e).mulVec
      (prefixChainEquiv k e t (p + 1) c).1 = 0 := by
    calc
      _ = (prefixChainEquiv k e t p (boundary (e.prefixComplex t) k p c)).1 :=
        faceBoundaryMatrix_mulVec_prefix k e t p c
      _ = 0 := by rw [hcycle]; simp
  let D := faceBoundaryMatrix k e
  let R := reducedFaceBoundary k e
  let U := faceReductionChange k e
  let W := faceReductionChangeInv k e
  have hred : IsColumnReduction D R U :=
    matrixReductionTrace_isColumnReduction D
  have hcert := matrixReductionTrace_certificate D
  rcases hcert with ⟨hDU, hUW, _, _, _, hWupper, hWdiag, _, _⟩
  have hp : columnPivot (R.col j) = some (degreewiseFaceIndex e p b) :=
    (isPersistencePair_iff_columnPivot k e b d).mp hpair
  have hdeath : IsDeath R j := by
    simp [IsDeath, hp]
  let x := (prefixChainEquiv k e t (p + 1) c).1
  let a := W.mulVec x
  have hUW' : U * W = 1 := by
    change traceChange (matrixReductionTrace D) *
      traceChangeInv (matrixReductionTrace D) = 1
    exact hUW
  have hRW : R * W = D := by
    rw [hred.eq_mul, Matrix.mul_assoc, hUW', Matrix.mul_one]
  have hker : R.mulVec a = 0 := by
    change R.mulVec (W.mulVec x) = 0
    rw [Matrix.mulVec_mulVec, hRW]
    exact hcoordZero
  have hzero := reduced_mulVec_kernel R hred.distinct a hker j hdeath
  have hxj : x j = 1 := by
    have hjt : j.val < t := by simp [t]
    have hcoord := prefixCoordinate k e t (p + 1) c d hjt
    have hnotJ : ¬ (degreewiseFaceIndex e (p + 1) d).val < j.val := by simp [j]
    have hwzero : chainIncl k hJ (p + 1) w d = 0 :=
      chainIncl_apply_zero_of_not_range k hJ (p + 1) w d
        (prefix_not_range e j.val (p + 1) d hnotJ)
    have heval := congrArg (fun q : Chain K k (p + 1) => q d) hcIncl
    calc
      x j = chainIncl k hT (p + 1) c d := hcoord
      _ = v d - chainIncl k hJ (p + 1) w d := heval
      _ = 1 := by rw [hvd, hwzero]; simp
  have htop : (W.mulVec x) j = x j := by
    rw [Matrix.mulVec_apply_eq_sum]
    calc
      (∑ q : Fin (faceCount K), W j q * x q) = W j j * x j := by
        apply Finset.sum_eq_single j
        · intro q _ hq
          rcases lt_trichotomy q j with hqj | hqj | hjq
          · have hWzero : W j q = 0 := hWupper hqj
            simp [hWzero]
          · exact (hq hqj).elim
          · have hxq : x q = 0 :=
              prefixChainEquiv_apply_zero k e t (p + 1) c q (by omega)
            simp [hxq]
        · intro h
          exact (h (Finset.mem_univ j)).elim
      _ = x j := by
        change traceChangeInv (matrixReductionTrace D) j j * x j = x j
        rw [hWdiag j, one_mul]
  have hone : (W.mulVec x) j = 1 := htop.trans hxj
  exact one_ne_zero (hone.symm.trans hzero)

omit [DecidableEq k] in
theorem persistentVolume_boundary_boundary_at_death
    (e : CompatibleOrder f) {p : ℕ} (b : Face K p) (d : Face K (p + 1))
    (v : Chain K k (p + 1))
    (hv : v ∈ persistentVolumes k e b d) :
    ∃ z : simplicialBoundaries
        (e.prefixComplex ((degreewiseFaceIndex e (p + 1) d).val + 1)) k p,
      chainIncl k
        (prefixComplex_le_self e ((degreewiseFaceIndex e (p + 1) d).val + 1)) p z.1.1 =
          boundary K k p v := by
  rcases hv with ⟨_, hvSupport, _, _⟩
  let td := (degreewiseFaceIndex e (p + 1) d).val + 1
  have hvThroughDeath : ∀ s : Face K (p + 1), v s ≠ 0 →
      (degreewiseFaceIndex e (p + 1) s).val < td := by
    intro s hs
    by_contra hnot
    have hdeath : degreewiseFaceIndex e (p + 1) d <
        degreewiseFaceIndex e (p + 1) s := by
      apply Fin.lt_iff_val_lt_val.mpr
      omega
    exact hs (hvSupport s (Or.inr hdeath))
  let cD := restrictChainToPrefix k e td (p + 1) v
  have hincD : chainIncl k (prefixComplex_le_self e td) (p + 1) cD = v :=
    restrictChainToPrefix_incl k e td (p + 1) v hvThroughDeath
  let yD := boundary (e.prefixComplex td) k p cD
  have hyD : chainIncl k (prefixComplex_le_self e td) p yD =
      boundary K k p v := by
    calc
      _ = boundary K k p (chainIncl k (prefixComplex_le_self e td) (p + 1) cD) :=
        (LinearMap.congr_fun (boundary_chainIncl k (prefixComplex_le_self e td) p) cD).symm
      _ = _ := by rw [hincD]
  let z : simplicialCycles (e.prefixComplex td) k p :=
    ⟨yD, boundary_of_chain_is_cycle k (e.prefixComplex td) cD⟩
  have hz : z ∈ simplicialBoundaries (e.prefixComplex td) k p :=
    (mem_simplicialBoundaries_iff k (e.prefixComplex td) p z).2 ⟨cD, rfl⟩
  exact ⟨⟨z, hz⟩, hyD⟩

theorem exists_persistentVolume_of_isPersistencePair
    (e : CompatibleOrder f) {p : ℕ} (b : Face K p) (d : Face K (p + 1))
    (hpair : IsPersistencePair k e b d) :
    ∃ v : Chain K k (p + 1), v ∈ persistentVolumes k e b d := by
  classical
  let i := degreewiseFaceIndex e p b
  let j := degreewiseFaceIndex e (p + 1) d
  let t := j.val + 1
  let D := faceBoundaryMatrix k e
  let R := reducedFaceBoundary k e
  let U := faceReductionChange k e
  have hred : IsColumnReduction D R U := matrixReductionTrace_isColumnReduction D
  have hp : columnPivot (R.col j) = some i :=
    (isPersistencePair_iff_columnPivot k e b d).mp hpair
  have hij : i < j := hpair.index_lt
  let x₀ := faceDegreeComponent e (p + 1) (U.col j)
  let x : Fin (faceCount K) → k := fun q => if i < q then x₀ q else 0
  have hxSpace : x ∈ prefixDegreeSpace k e t (p + 1) := by
    rw [mem_prefixDegreeSpace_iff k e t (p + 1) x]
    constructor
    · intro q hq
      by_cases hd : faceDegree e q = p + 1
      · have hjq : j < q := by
          apply Fin.lt_iff_val_lt_val.mpr
          omega
        have hUzero : U q j = 0 := hred.upper hjq
        simp [x, x₀, faceDegreeComponent, hd, hUzero]
      · simp [x, x₀, faceDegreeComponent, hd]
    · intro q hq
      simp [x, x₀, faceDegreeComponent, hq]
  let vT := (prefixChainEquiv k e t (p + 1)).symm ⟨x, hxSpace⟩
  let v := chainIncl k (prefixComplex_le_self e t) (p + 1) vT
  have hcoords : (prefixChainEquiv k e t (p + 1) vT).1 = x := by
    exact congrArg Subtype.val ((prefixChainEquiv k e t (p + 1)).apply_symm_apply ⟨x, hxSpace⟩)
  have hfull : D.mulVec x₀ = faceDegreeComponent e p (R.col j) :=
    faceBoundaryMatrix_mulVec_faceDegreeComponent k e hred p j
  have hproject (q : Fin (faceCount K)) (hq : i ≤ q) :
      (D.mulVec x) q = (D.mulVec x₀) q := by
    rw [Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum]
    apply Finset.sum_congr rfl
    intro l _
    by_cases hil : i < l
    · simp [x, hil]
    · have hli : l ≤ i := le_of_not_gt hil
      have hzero : D q l = 0 := by
        by_contra hne
        have hstrict := faceBoundaryMatrix_strict k e q l hne
        omega
      simp [x, hil, hzero]
  have hxDeath : v d = 1 := by
    have hjt : j.val < t := by simp [t]
    have hcoord := prefixCoordinate k e t (p + 1) vT d hjt
    have hdiag : x j = 1 := by
      dsimp [x]
      rw [if_pos hij]
      dsimp [x₀]
      have hdeg : faceDegree e j = p + 1 := degreewiseFaceIndex_degree e (p + 1) d
      rw [← hdeg]
      exact faceDegreeComponent_changeColumn_diag k e hred j
    have hcoord' : x j = v d := by simpa [v, hcoords] using hcoord
    exact hcoord'.symm.trans hdiag
  have hxSupport : ∀ s : Face K (p + 1),
      (degreewiseFaceIndex e (p + 1) s ≤ i ∨ j < degreewiseFaceIndex e (p + 1) s) → v s = 0 := by
    intro s hs
    rcases hs with hsi | hjs
    · have hsjt : (degreewiseFaceIndex e (p + 1) s).val < t := by
        apply Nat.lt_succ_of_le
        exact Nat.le_trans (Fin.le_iff_val_le_val.mp hsi)
          (Nat.le_of_lt (Fin.lt_iff_val_lt_val.mp hij))
      have hcoord := prefixCoordinate k e t (p + 1) vT s hsjt
      have hzero : x (degreewiseFaceIndex e (p + 1) s) = 0 := by
        have hnot : ¬ i < degreewiseFaceIndex e (p + 1) s := not_lt_of_ge hsi
        simp [x, hnot]
      have hvalue : v s = x (degreewiseFaceIndex e (p + 1) s) := by
        change chainIncl k (prefixComplex_le_self e t) (p + 1) vT s = _
        calc
          _ = (prefixChainEquiv k e t (p + 1) vT).1
              (degreewiseFaceIndex e (p + 1) s) := hcoord.symm
          _ = x (degreewiseFaceIndex e (p + 1) s) := congrFun hcoords _
      exact hvalue.trans hzero
    · have hnot := prefix_not_range e t (p + 1) s (by
          have hjsVal := Fin.lt_iff_val_lt_val.mp hjs
          simp [t]
          omega)
      exact chainIncl_apply_zero_of_not_range k
        (prefixComplex_le_self e t) (p + 1) vT s hnot
  have hyBirth : (boundary K k p v) b ≠ 0 := by
    have hiT : i.val < t := by omega
    have heval := prefixBoundary_eval k e t p vT b hiT
    rw [hcoords] at heval
    have hbdeg : faceDegree e i = p := degreewiseFaceIndex_degree e p b
    have hcoeff : (faceDegreeComponent e p (R.col j)) i = R i j := by
      simp [faceDegreeComponent, hbdeg]
    have hneq : R i j ≠ 0 := ((columnPivot_some_iff (R.col j) i).mp hp).1
    have hboundary : (boundary K k p v) b = R i j := by
      calc
        _ = (D.mulVec x) i := heval.symm
        _ = (D.mulVec x₀) i := hproject i (le_rfl)
        _ = (faceDegreeComponent e p (R.col j)) i := congrFun hfull i
        _ = R i j := hcoeff
    exact fun heq => hneq (hboundary.symm.trans heq)
  have hyAfterBirth : ∀ s : Face K p,
      i < degreewiseFaceIndex e p s →
      degreewiseFaceIndex e p s < j → (boundary K k p v) s = 0 := by
    intro s his hsj
    have hsT : (degreewiseFaceIndex e p s).val < t := by omega
    have heval := prefixBoundary_eval k e t p vT s hsT
    rw [hcoords] at heval
    have hrow := hproject (degreewiseFaceIndex e p s) (le_of_lt his)
    rw [hrow, hfull] at heval
    have hsdeg : faceDegree e (degreewiseFaceIndex e p s) = p :=
      degreewiseFaceIndex_degree e p s
    have hzero : R (degreewiseFaceIndex e p s) j = 0 :=
      ((columnPivot_some_iff (R.col j) i).mp hp).2
        (degreewiseFaceIndex e p s) his
    have hval : (faceDegreeComponent e p (R.col j))
        (degreewiseFaceIndex e p s) = 0 := by
      simp [faceDegreeComponent, hsdeg, hzero]
    rw [hval] at heval
    exact heval.symm
  refine ⟨v, ?_⟩
  exact ⟨hxDeath, hxSupport, hyBirth, hyAfterBirth⟩

end TDA.Persistence.Reduction
