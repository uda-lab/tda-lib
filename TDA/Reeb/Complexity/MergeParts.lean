import TDA.Reeb.Complexity.TokenEquiv
import TDA.Reeb.Complexity.Merge

open TDA.Reeb OpenInterval CategoryTheory

namespace TDA.Reeb.Complexity

variable {n : ℕ} (g : Grid n) (X : Merge n)

/-- An interval is live when it meets the closed height range of the grid. -/
def Live (g : Grid n) (I : OpenInterval) : Prop :=
  ∃ x ∈ I, g.real.value 0 ≤ x ∧ x ≤ g.real.value (Fin.last n)

variable {I : OpenInterval} {u : ℝ}

/-- An interval whose upper endpoint is `u` is contained in the open lower ray at `u`. -/
theorem le_iio_of_upper_eq {I : OpenInterval} {u : ℝ}
    (hu : I.upper = (u : EReal)) : I ≤ iio u := by
  intro x hx
  have hx' : x ∈ ofEReal I.lower I.upper := by
    rw [ofEReal_lower_upper]
    exact hx
  have hxu : (x : EReal) < (u : EReal) := by
    rw [← hu]
    exact (mem_ofEReal.mp hx').2
  exact mem_iio.2 (EReal.coe_lt_coe_iff.mp hxu)

private theorem strict_stage_eq_succ (g : Grid n) {u : ℝ}
    (h0 : g.real.value 0 < u) :
    ∃ i : Fin (n + 1), stage g .strict u = i.succ ∧
      ∀ j : Fin (n + 1), (g.real.value j < u ↔ j ≤ i) := by
  classical
  let S := g.real
  let s : Finset (Fin (n + 1)) := Finset.univ.filter fun j => S.value j < u
  have hs : s.Nonempty := ⟨0, by simp [s, S, h0]⟩
  let i := s.max' hs
  have hi : S.value i < u := by simpa [s] using s.max'_mem hs
  have hs_eq : s = Finset.Iic i := by
    ext j
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
    constructor
    · intro hj
      exact s.le_max' j (by simpa [s] using hj)
    · intro hji
      exact lt_of_le_of_lt (S.strictMono.monotone hji) hi
  refine ⟨i, ?_, ?_⟩
  · apply Fin.ext
    rw [stage_strict_val]
    change s.card = (i.succ).val
    rw [hs_eq, Fin.card_Iic]
    rfl
  · intro j
    constructor
    · intro hj
      have hjmem : j ∈ s := by simpa [s] using hj
      exact s.le_max' j hjmem
    · intro hji
      exact lt_of_le_of_lt (S.strictMono.monotone hji) hi

private theorem strict_stage_eq_zero_of_le_first (g : Grid n) {u : ℝ}
    (h0 : u ≤ g.real.value 0) : stage g .strict u = 0 := by
  apply Fin.ext
  rw [stage_strict_val]
  have hempty : Finset.univ.filter (fun j : Fin (n + 1) => (g.q j : ℝ) < u) = ∅ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hj : ¬ (g.q j : ℝ) < u :=
      not_lt_of_ge (h0.trans (g.real.strictMono.monotone (Fin.zero_le j)))
    simp [hj]
  rw [hempty]
  rfl

private theorem live_iio_iff (g : Grid n) (u : ℝ) :
    Live g (iio u) ↔ g.real.value 0 < u := by
  constructor
  · rintro ⟨x, hx, hx0, -⟩
    exact lt_of_le_of_lt hx0 (mem_iio.mp hx)
  · intro hu
    refine ⟨g.real.value 0, mem_iio.mpr hu, le_rfl, ?_⟩
    exact (g.real.strictMono.monotone (Fin.zero_le (Fin.last n)))

private theorem exists_mem_above_of_upper_eq {I : OpenInterval} {u y : ℝ}
    (hu : I.upper = (u : EReal)) (hy : y < u) : ∃ x ∈ I, y < x := by
  have hlt : (y : EReal) < I.upper := by
    rw [hu]
    exact EReal.coe_lt_coe_iff.mpr hy
  obtain ⟨_, ⟨x, hx, rfl⟩, hyx⟩ := lt_sSup_iff.1 hlt
  exact ⟨x, hx, EReal.coe_lt_coe_iff.mp hyx⟩

private theorem active_vertex_level_le_of_stage {I : OpenInterval} {u : ℝ}
    (hI : I ≤ iio u) (i j : Fin (n + 1)) (v : Fin (X.size j))
    (hmax : ∀ k : Fin (n + 1), (g.real.value k < u ↔ k ≤ i))
    (ha : support g.real X.layers (.inl ⟨j, v⟩) ≤ g.real.envelope I) : j ≤ i := by
  have hmem := (support_inl_le_envelope_iff g.real X.layers j v).1 ha
  exact (hmax j).mp (mem_iio.mp (hI hmem))

private theorem active_arc_level_le_of_stage {I : OpenInterval} {u : ℝ}
    (hI : I ≤ iio u) (i : Fin (n + 1)) (e : Fin n) (z : Fin (X.size e.castSucc))
    (hmax : ∀ k : Fin (n + 1), (g.real.value k < u ↔ k ≤ i))
    (ha : support g.real X.layers (.inr ⟨e, z⟩) ≤ g.real.envelope I) :
    e.castSucc ≤ i := by
  obtain ⟨t, ht, hgap⟩ :=
    (support_inr_le_envelope_iff g.real X.layers e z).1 ha
  have htu : t < u := mem_iio.mp (hI ht)
  exact (hmax e.castSucc).mp (lt_trans (g.real.mem_K.1 hgap).1 htu)

private theorem fin_succ_mono {m : ℕ} {a b : Fin m} (h : a ≤ b) : a.succ ≤ b.succ :=
  Fin.le_iff_val_le_val.mpr (Nat.succ_le_succ (Fin.le_iff_val_le_val.mp h))

private theorem mergeArcStage_eq (e : Fin n) : e.castSucc.succ = e.succ.castSucc := by
  apply Fin.ext
  rfl

private theorem advance_source_cast {p q r : Fin (n + 2)} (hpq : p = q) (hqr : q ≤ r)
    (x : Fin (width X p)) :
    advance X hqr (Fin.cast (congrArg (width X) hpq) x) =
      advance X (hpq.le.trans hqr) x := by
  rw [← advance_of_eq X hpq x]
  exact advance_trans X hpq.le hqr x

private def arcStageLabel (e : Fin n) (z : Fin (X.size e.castSucc)) :
    Fin (width X e.succ.castSucc) :=
  Fin.cast (congrArg (width X) (mergeArcStage_eq e)) z

private def activeProjection {I : OpenInterval} {u : ℝ} (i : Fin (n + 1))
    (hI : I ≤ iio u)
    (hmax : ∀ k : Fin (n + 1), (g.real.value k < u ↔ k ≤ i))
    (a : Active g.real X.layers I) : Fin (X.size i) := by
  rcases a with ⟨a, ha⟩
  cases a with
  | inl v =>
    exact advance X (fin_succ_mono
      (active_vertex_level_le_of_stage g X hI i v.1 v.2 hmax ha)) v.2
  | inr e =>
    have he : e.1.castSucc ≤ i :=
      active_arc_level_le_of_stage g X hI i e.1 e.2 hmax ha
    have hi : e.1.succ.castSucc ≤ i.succ := by
      rw [← mergeArcStage_eq]
      exact fin_succ_mono he
    exact advance X hi (arcStageLabel X e.1 e.2)

private theorem activeProjection_vertex_arc {I : OpenInterval} {u : ℝ}
    (i : Fin (n + 1)) (hI : I ≤ iio u)
    (hmax : ∀ k : Fin (n + 1), (g.real.value k < u ↔ k ≤ i))
    {j : Fin (n + 1)} {v : Fin (X.size j)} {e : Fin n} {z : Fin (X.size e.castSucc)}
    (ha : support g.real X.layers (.inl ⟨j, v⟩) ≤ g.real.envelope I)
    (hb : support g.real X.layers (.inr ⟨e, z⟩) ≤ g.real.envelope I)
    (hinc : incident X.layers (.inl ⟨j, v⟩) (.inr ⟨e, z⟩) = true) :
    activeProjection g X i hI hmax ⟨.inl ⟨j, v⟩, ha⟩ =
      activeProjection g X i hI hmax ⟨.inr ⟨e, z⟩, hb⟩ := by
  change (decide ((⟨j, v⟩ : Σ k : Fin (n + 1), Fin (X.layers.verts k)) =
      ⟨e.castSucc, X.layers.left e z⟩) ||
    decide ((⟨j, v⟩ : Σ k : Fin (n + 1), Fin (X.layers.verts k)) =
      ⟨e.succ, X.layers.right e z⟩)) = true at hinc
  rcases (Bool.or_eq_true_eq_eq_true_or_eq_true _ _).mp hinc with hleft | hright
  · have hp := (Sigma.mk.inj_iff).1 (decide_eq_true_eq.mp hleft)
    cases hp.1
    have hv : v = X.layers.left e z := eq_of_heq hp.2
    subst v
    have hvertex : e.castSucc ≤ i :=
      active_vertex_level_le_of_stage g X hI i e.castSucc (X.layers.left e z) hmax ha
    have harc : e.castSucc ≤ i := active_arc_level_le_of_stage g X hI i e z hmax hb
    have hstage : e.succ.castSucc ≤ i.succ := by
      rw [← mergeArcStage_eq]
      exact fin_succ_mono harc
    change advance X (fin_succ_mono hvertex) (X.layers.left e z) =
      advance X hstage (arcStageLabel X e z)
    simp only [Merge.layers]
    calc
      advance X (fin_succ_mono hvertex) z = advance X
          ((mergeArcStage_eq e).le.trans hstage) z := by rfl
      _ = advance X hstage (arcStageLabel X e z) :=
        (advance_source_cast X (mergeArcStage_eq e) hstage z).symm
  · have hp := (Sigma.mk.inj_iff).1 (decide_eq_true_eq.mp hright)
    cases hp.1
    have hv : v = X.layers.right e z := eq_of_heq hp.2
    subst v
    have hnext : e.succ ≤ i :=
      active_vertex_level_le_of_stage g X hI i e.succ (X.layers.right e z) hmax ha
    have harc : e.castSucc ≤ i := active_arc_level_le_of_stage g X hI i e z hmax hb
    have hstage : e.succ.castSucc ≤ i.succ := by
      rw [← mergeArcStage_eq]
      exact fin_succ_mono harc
    have hnextStage : e.succ.succ ≤ i.succ := fin_succ_mono hnext
    have hhop : advance X (Fin.castSucc_le_succ e.succ) (arcStageLabel X e z) = X.step e z := by
      rw [advance_hop, hop_succ]
      apply Fin.ext
      rfl
    change advance X hnextStage (X.layers.right e z) = advance X hstage (arcStageLabel X e z)
    calc
      advance X hnextStage (X.layers.right e z) =
          advance X hnextStage (advance X (Fin.castSucc_le_succ e.succ) (arcStageLabel X e z)) := by
            change advance X hnextStage (X.step e z) = _
            rw [← hhop]
      _ = advance X ((Fin.castSucc_le_succ e.succ).trans hnextStage) (arcStageLabel X e z) :=
        advance_trans X (Fin.castSucc_le_succ e.succ) hnextStage (arcStageLabel X e z)
      _ = advance X hstage (arcStageLabel X e z) := by
        congr 1

private theorem activeProjection_link {I : OpenInterval} {u : ℝ}
    (i : Fin (n + 1)) (hI : I ≤ iio u)
    (hmax : ∀ k : Fin (n + 1), (g.real.value k < u ↔ k ≤ i))
    {a b : Active g.real X.layers I} (hab : link a b) :
    activeProjection g X i hI hmax a = activeProjection g X i hI hmax b := by
  rcases a with ⟨a, ha⟩
  rcases b with ⟨b, hb⟩
  cases a with
  | inl v =>
    cases b with
    | inl w => simp [link, incident] at hab
    | inr e => exact activeProjection_vertex_arc g X i hI hmax ha hb hab
  | inr e =>
    cases b with
    | inl v =>
      change incident X.layers (.inr e) (.inl v) = true at hab
      rw [incident_symm] at hab
      exact (activeProjection_vertex_arc g X i hI hmax hb ha hab).symm
    | inr f => simp [link, incident] at hab

private def partsProjection {I : OpenInterval} {u : ℝ} (i : Fin (n + 1))
    (hI : I ≤ iio u)
    (hmax : ∀ k : Fin (n + 1), (g.real.value k < u ↔ k ≤ i)) :
    Parts g.real X.layers I → Fin (X.size i) :=
  Quot.lift (activeProjection g X i hI hmax)
    (fun _ _ hab => activeProjection_link g X i hI hmax hab)

private theorem vertexPathAux {I : OpenInterval} (i : Fin (n + 1))
    (hi : g.real.value i ∈ I) :
    ∀ (d : ℕ) (j : Fin (n + 1)) (v : Fin (X.size j))
      (_hval : i.val = j.val + d) (hji : j ≤ i) (hj : g.real.value j ∈ I),
      Relation.ReflTransGen (link (S := g.real) (L := X.layers) (I := I))
        ⟨.inl ⟨j, v⟩, (support_inl_le_envelope_iff g.real X.layers j v).2 hj⟩
        ⟨.inl ⟨i, advance X (fin_succ_mono hji) v⟩,
          (support_inl_le_envelope_iff g.real X.layers i
            (advance X (fin_succ_mono hji) v)).2 hi⟩ := by
  intro d
  induction d with
  | zero =>
    intro j v hval hji hj
    have hji' : j = i := Fin.ext (by omega)
    subst j
    have hp : fin_succ_mono hji = le_refl i.succ := Subsingleton.elim _ _
    have hv : advance X (fin_succ_mono hji) v = v := by
      rw [hp]
      change advance X (le_refl i.succ)
          (Fin.cast (width_succ X i).symm v) = Fin.cast (width_succ X i).symm v
      exact advance_refl X _
    rw [hv]
  | succ d ih =>
    intro j v hval hji hj
    have hjlt : j.val < i.val := by omega
    have hjne : j ≠ Fin.last n := by
      intro hjlast
      subst j
      have hlast : (Fin.last n).val = n := rfl
      simp only [Fin.val_last] at hval
      omega
    obtain ⟨e, he⟩ := Fin.exists_castSucc_eq.2 hjne
    subst j
    have hnext : e.succ ≤ i := by
      have hval' : i.val = e.val + (d + 1) := by
        simpa only [Fin.val_castSucc] using hval
      apply Fin.le_iff_val_le_val.mpr
      have hstep : e.val + 1 ≤ i.val := by omega
      simpa only [Fin.val_succ] using hstep
    have hjnext : g.real.value e.succ ∈ I :=
      OpenInterval.mem_of_le_of_le hj hi
        (g.real.strictMono (Fin.castSucc_lt_succ (i := e))).le
        (g.real.strictMono.monotone hnext)
    let t : ℝ := (g.real.value e.castSucc + g.real.value e.succ) / 2
    have hgap : t ∈ g.real.K e := by
      apply g.real.mem_K.mpr
      dsimp [t]
      constructor <;> linarith [g.real.strictMono (Fin.castSucc_lt_succ (i := e))]
    have ht : t ∈ I := OpenInterval.mem_of_le_of_le hj hjnext hgap.1.le hgap.2.le
    have ha : support g.real X.layers (.inl ⟨e.castSucc, v⟩) ≤ g.real.envelope I :=
      (support_inl_le_envelope_iff g.real X.layers e.castSucc v).2 hj
    have hb : support g.real X.layers (.inr ⟨e, v⟩) ≤ g.real.envelope I :=
      (support_inr_le_envelope_iff g.real X.layers e v).2 ⟨t, ht, hgap⟩
    have hc : support g.real X.layers (.inl ⟨e.succ, X.step e v⟩) ≤ g.real.envelope I :=
      (support_inl_le_envelope_iff g.real X.layers e.succ (X.step e v)).2 hjnext
    let a : Active g.real X.layers I := ⟨.inl ⟨e.castSucc, v⟩, ha⟩
    let b : Active g.real X.layers I := ⟨.inr ⟨e, v⟩, hb⟩
    let c : Active g.real X.layers I := ⟨.inl ⟨e.succ, X.step e v⟩, hc⟩
    have hab : link a b := by
      change incident X.layers (.inl ⟨e.castSucc, v⟩) (.inr ⟨e, v⟩) = true
      simp [incident, Merge.layers]
    have hbc : link b c := by
      change incident X.layers (.inr ⟨e, v⟩) (.inl ⟨e.succ, X.step e v⟩) = true
      simp [incident, Merge.layers]
    have hpath : Relation.ReflTransGen (link (S := g.real) (L := X.layers) (I := I)) a c :=
      Relation.ReflTransGen.head hab (.single hbc)
    have htailval : i.val = e.succ.val + d := by
      have hval' : i.val = e.val + (d + 1) := by
        simpa only [Fin.val_castSucc] using hval
      simp only [Fin.val_succ]
      omega
    have htail := ih e.succ (X.step e v) htailval hnext hjnext
    have hhop : advance X (Fin.castSucc_le_succ e.succ) (arcStageLabel X e v) = X.step e v := by
      rw [advance_hop, hop_succ]
      apply Fin.ext
      rfl
    have hfinal :
        advance X (fin_succ_mono hnext) (X.step e v) =
          advance X (fin_succ_mono hji) v := by
      calc
        advance X (fin_succ_mono hnext) (X.step e v) =
            advance X (fin_succ_mono hnext)
              (advance X (Fin.castSucc_le_succ e.succ) (arcStageLabel X e v)) := by rw [hhop]
        _ = advance X ((Fin.castSucc_le_succ e.succ).trans (fin_succ_mono hnext))
              (arcStageLabel X e v) :=
              advance_trans X (Fin.castSucc_le_succ e.succ) (fin_succ_mono hnext)
                (arcStageLabel X e v)
        _ = advance X ((mergeArcStage_eq e).le.trans
              ((Fin.castSucc_le_succ e.succ).trans (fin_succ_mono hnext))) v :=
              advance_source_cast X (mergeArcStage_eq e)
                ((Fin.castSucc_le_succ e.succ).trans (fin_succ_mono hnext)) v
        _ = advance X (fin_succ_mono hji) v := by congr 1
    have htail' : Relation.ReflTransGen (link (S := g.real) (L := X.layers) (I := I)) c
        ⟨.inl ⟨i, advance X (fin_succ_mono hji) v⟩,
          (support_inl_le_envelope_iff g.real X.layers i
            (advance X (fin_succ_mono hji) v)).2 hi⟩ := by
      simpa [hfinal] using htail
    exact hpath.trans htail'

private def topVertexActive {I : OpenInterval} (i : Fin (n + 1))
    (hi : g.real.value i ∈ I) (v : Fin (X.size i)) : Active g.real X.layers I :=
  ⟨.inl ⟨i, v⟩, (support_inl_le_envelope_iff g.real X.layers i v).2 hi⟩

private theorem activeProjection_topVertex {I : OpenInterval} {u : ℝ}
    (i : Fin (n + 1)) (hI : I ≤ iio u)
    (hmax : ∀ k : Fin (n + 1), (g.real.value k < u ↔ k ≤ i))
    (hi : g.real.value i ∈ I) (v : Fin (X.size i)) :
    activeProjection g X i hI hmax (topVertexActive g X i hi v) = v := by
  change advance X (fin_succ_mono
      (active_vertex_level_le_of_stage g X hI i i v hmax
        ((support_inl_le_envelope_iff g.real X.layers i v).2 hi))) v = v
  have hp : fin_succ_mono
      (active_vertex_level_le_of_stage g X hI i i v hmax
        ((support_inl_le_envelope_iff g.real X.layers i v).2 hi)) = le_refl i.succ :=
    Subsingleton.elim _ _
  change advance X (le_refl i.succ)
      (Fin.cast (width_succ X i).symm v) = Fin.cast (width_succ X i).symm v
  exact advance_refl X _

private theorem activeClass_eq_topVertex {I : OpenInterval} {u : ℝ}
    (i : Fin (n + 1)) (hI : I ≤ iio u)
    (hmax : ∀ k : Fin (n + 1), (g.real.value k < u ↔ k ≤ i))
    (hi : g.real.value i ∈ I) (a : Active g.real X.layers I) :
    Quot.mk (link (S := g.real) (L := X.layers) (I := I)) a =
      Quot.mk (link (S := g.real) (L := X.layers) (I := I))
        (topVertexActive g X i hi (activeProjection g X i hI hmax a)) := by
  rcases a with ⟨a, ha⟩
  cases a with
  | inl v =>
    have hji : v.1 ≤ i := active_vertex_level_le_of_stage g X hI i v.1 v.2 hmax ha
    have hj : g.real.value v.1 ∈ I :=
      (support_inl_le_envelope_iff g.real X.layers v.1 v.2).1 ha
    have hpath := vertexPathAux g X i hi (i.val - v.1.val) v.1 v.2 (by omega) hji hj
    have hproj : activeProjection g X i hI hmax ⟨.inl v, ha⟩ =
        advance X (fin_succ_mono hji) v.2 := by
      rfl
    rw [hproj]
    exact (mk_eq_mk_iff _ _).2 hpath
  | inr e =>
    obtain ⟨t, ht, hgap⟩ :=
      (support_inr_le_envelope_iff g.real X.layers e.1 e.2).1 ha
    have hele : e.1.castSucc ≤ i := active_arc_level_le_of_stage g X hI i e.1 e.2 hmax ha
    by_cases heq : e.1.castSucc = i
    · let v : Fin (X.size i) := Fin.cast (congrArg X.size heq) e.2
      have hav : support g.real X.layers (.inl ⟨i, v⟩) ≤ g.real.envelope I :=
        (support_inl_le_envelope_iff g.real X.layers i v).2 hi
      have hinc : incident X.layers (.inl ⟨i, v⟩) (.inr e) = true := by
        cases heq
        simp [incident, Merge.layers, v]
      have hproj := activeProjection_vertex_arc g X i hI hmax hav ha hinc
      have hq : Quot.mk (link (S := g.real) (L := X.layers) (I := I))
            (topVertexActive g X i hi v) =
          Quot.mk (link (S := g.real) (L := X.layers) (I := I)) ⟨.inr e, ha⟩ :=
        Quot.sound hinc
      have htop := activeProjection_topVertex g X i hI hmax hi v
      have hactive : (⟨.inl ⟨i, v⟩, hav⟩ : Active g.real X.layers I) =
          topVertexActive g X i hi v := by
        apply Subtype.ext
        rfl
      have htop' : activeProjection g X i hI hmax ⟨.inl ⟨i, v⟩, hav⟩ = v := by
        rw [hactive]
        exact htop
      rw [← hproj, htop']
      exact hq.symm
    · have hstrict : e.1.castSucc < i := lt_of_le_of_ne hele heq
      have hstrictVal : e.1.castSucc.val < i.val := Fin.lt_def.mp hstrict
      have hnext : e.1.succ ≤ i := Fin.le_iff_val_le_val.mpr (by
        have hstrictVal' : e.1.val < i.val := by
          simpa only [Fin.val_castSucc] using hstrictVal
        have hstep : e.1.val + 1 ≤ i.val := by omega
        simpa only [Fin.val_succ] using hstep)
      have hnextMem : g.real.value e.1.succ ∈ I :=
        OpenInterval.mem_of_le_of_le ht hi hgap.2.le
          (g.real.strictMono.monotone hnext)
      have hnextActive : support g.real X.layers
          (.inl ⟨e.1.succ, X.step e.1 e.2⟩) ≤ g.real.envelope I :=
        (support_inl_le_envelope_iff g.real X.layers e.1.succ (X.step e.1 e.2)).2 hnextMem
      have hinc : incident X.layers (.inl ⟨e.1.succ, X.step e.1 e.2⟩) (.inr e) = true := by
        simp [incident, Merge.layers]
      have hclass : Quot.mk (link (S := g.real) (L := X.layers) (I := I))
            ⟨.inr e, ha⟩ =
          Quot.mk (link (S := g.real) (L := X.layers) (I := I))
            ⟨.inl ⟨e.1.succ, X.step e.1 e.2⟩, hnextActive⟩ := by
        exact Quot.sound (link_symm hinc)
      have hpath := vertexPathAux g X i hi (i.val - e.1.succ.val) e.1.succ
        (X.step e.1 e.2) (by omega) hnext hnextMem
      change link ⟨.inl ⟨e.1.succ, X.step e.1 e.2⟩, hnextActive⟩ ⟨.inr e, ha⟩ at hinc
      have hproj := activeProjection_link g X i hI hmax (link_symm hinc)
      have htailClass : Quot.mk (link (S := g.real) (L := X.layers) (I := I))
          ⟨.inl ⟨e.1.succ, X.step e.1 e.2⟩, hnextActive⟩ =
          Quot.mk (link (S := g.real) (L := X.layers) (I := I))
            (topVertexActive g X i hi
              (activeProjection g X i hI hmax
                ⟨.inl ⟨e.1.succ, X.step e.1 e.2⟩, hnextActive⟩)) :=
        (mk_eq_mk_iff _ _).2 hpath
      have htailClass' : Quot.mk (link (S := g.real) (L := X.layers) (I := I))
          ⟨.inl ⟨e.1.succ, X.step e.1 e.2⟩, hnextActive⟩ =
          Quot.mk (link (S := g.real) (L := X.layers) (I := I))
            (topVertexActive g X i hi
              (activeProjection g X i hI hmax ⟨.inr e, ha⟩)) := by
        rw [hproj]
        exact htailClass
      exact hclass.trans htailClass'

private noncomputable def partsProjectionEquiv {I : OpenInterval} {u : ℝ}
    (i : Fin (n + 1)) (hI : I ≤ iio u)
    (hmax : ∀ k : Fin (n + 1), (g.real.value k < u ↔ k ≤ i))
    (hi : g.real.value i ∈ I) : Parts g.real X.layers I ≃ Fin (X.size i) where
  toFun := partsProjection g X i hI hmax
  invFun := fun v => Quot.mk (link (S := g.real) (L := X.layers) (I := I))
    (topVertexActive g X i hi v)
  left_inv := by
    intro q
    induction q using Quot.ind with
    | _ a =>
      exact (activeClass_eq_topVertex g X i hI hmax hi a).symm
  right_inv := by
    intro v
    exact activeProjection_topVertex g X i hI hmax hi v

private theorem parts_iio_empty {u : ℝ} (h0 : u ≤ g.real.value 0) :
    IsEmpty (Parts g.real X.layers (iio u)) := by
  refine ⟨fun q => ?_⟩
  induction q using Quot.ind with
  | _ a =>
    rcases a with ⟨tok, ha⟩
    cases tok with
    | inl v =>
      have hv := (support_inl_le_envelope_iff g.real X.layers v.1 v.2).1 ha
      have hlt : g.real.value v.1 < u := mem_iio.mp hv
      exact (not_lt_of_ge (h0.trans (g.real.strictMono.monotone (Fin.zero_le v.1)))) hlt
    | inr e =>
      obtain ⟨t, ht, hgap⟩ := (support_inr_le_envelope_iff g.real X.layers e.1 e.2).1 ha
      have hlt : t < u := mem_iio.mp ht
      have hzero : g.real.value 0 ≤ g.real.value e.1.castSucc :=
        g.real.strictMono.monotone (Fin.zero_le e.1.castSucc)
      have hgap' := (g.real.mem_K.1 hgap).1
      linarith

private theorem cosheaf_iio_empty {u : ℝ} (h0 : u ≤ g.real.value 0) :
    IsEmpty ((X.layers.data.toCosheaf g.real).obj (iio u)) := by
  let e := partsEquiv g.real X.layers (iio u)
  exact ⟨fun x => (parts_iio_empty g X h0).false (e.symm x)⟩

/-- The strict merge tree at a real height is the fibre of its interval cosheaf below that height. -/
noncomputable def ray (g : Grid n) (X : Merge n) (u : ℝ) :
    (X.layers.data.toCosheaf g.real).obj (iio u) ≃ (tree g X .strict).obj u := by
  classical
  by_cases hfirst : g.real.value 0 < u
  · let i := Classical.choose (strict_stage_eq_succ g hfirst)
    have hstage := (Classical.choose_spec (strict_stage_eq_succ g hfirst)).1
    have hmax := (Classical.choose_spec (strict_stage_eq_succ g hfirst)).2
    have hi : g.real.value i ∈ iio u := mem_iio.mpr ((hmax i).2 le_rfl)
    let P := (partsEquiv g.real X.layers (iio u)).symm
    let Q := partsProjectionEquiv g X i (le_rfl) hmax hi
    let R := P.trans (Q.trans
      (finCongr ((width_succ X i).symm.trans (congrArg (width X) hstage.symm))))
    exact R.trans (Equiv.cast (tree_obj g X .strict u).symm)
  · have h0 : u ≤ g.real.value 0 := le_of_not_gt hfirst
    have hstage := strict_stage_eq_zero_of_le_first g h0
    have htarget : IsEmpty ((tree g X .strict).obj u) := by
      change IsEmpty (Fin (width X (stage g .strict u)))
      rw [hstage, width_zero]
      infer_instance
    let hsource := cosheaf_iio_empty g X h0
    exact
      { toFun := fun x => False.elim (hsource.false x)
        invFun := fun y => False.elim (htarget.false y)
        left_inv := fun x => False.elim (hsource.false x)
        right_inv := fun y => False.elim (htarget.false y) }

end TDA.Reeb.Complexity

namespace TDA.Reeb.Complexity

variable {n : ℕ} (g : Grid n) (X : Merge n)

private theorem parts_empty_of_dead {I : OpenInterval} (hI : ¬ Live g I) :
    IsEmpty (Parts g.real X.layers I) := by
  refine ⟨fun q => ?_⟩
  induction q using Quot.ind with
  | _ a =>
    rcases a with ⟨tok, ha⟩
    cases tok with
    | inl v =>
      have hv := (support_inl_le_envelope_iff g.real X.layers v.1 v.2).1 ha
      exact hI ⟨g.real.value v.1, hv,
        g.real.strictMono.monotone (Fin.zero_le v.1),
        g.real.strictMono.monotone (Fin.le_iff_val_le_val.mpr (by
          have := v.1.isLt
          simp only [Fin.val_last]
          omega))⟩
    | inr e =>
      obtain ⟨t, ht, hgap⟩ := (support_inr_le_envelope_iff g.real X.layers e.1 e.2).1 ha
      have hlow := g.real.strictMono.monotone (Fin.zero_le e.1.castSucc)
      have hhigh : e.1.succ ≤ Fin.last n := Fin.le_iff_val_le_val.mpr (by
        have := e.1.isLt
        simp only [Fin.val_succ, Fin.val_last]
        omega)
      have htop := g.real.strictMono.monotone hhigh
      have hgap' := g.real.mem_K.1 hgap
      exact hI ⟨t, ht, le_trans hlow hgap'.1.le, le_trans hgap'.2.le htop⟩

/-- An interval outside the grid's closed height span has no components. -/
theorem dead_empty {I : OpenInterval} (hI : ¬ Live g I) :
    IsEmpty ((X.layers.data.toCosheaf g.real).obj I) := by
  let e := partsEquiv g.real X.layers I
  exact ⟨fun x => (parts_empty_of_dead g X hI).false (e.symm x)⟩

private theorem exists_mem_above_of_upper_top {I : OpenInterval}
    (hu : I.upper = ⊤) (y : ℝ) : ∃ x ∈ I, y < x := by
  have hlt : (y : EReal) < I.upper := by rw [hu]; exact EReal.coe_lt_top y
  obtain ⟨_, ⟨x, hx, rfl⟩, hyx⟩ := lt_sSup_iff.1 hlt
  exact ⟨x, hx, EReal.coe_lt_coe_iff.mp hyx⟩

private def terminalVertexActive {I : OpenInterval} (hi : g.real.value (Fin.last n) ∈ I)
    (v : Fin (X.size (Fin.last n))) : Active g.real X.layers I :=
  ⟨.inl ⟨Fin.last n, v⟩,
    (support_inl_le_envelope_iff g.real X.layers (Fin.last n) v).2 hi⟩

private theorem activeVertexClass_eq_terminal {I : OpenInterval}
    (hi : g.real.value (Fin.last n) ∈ I) {j : Fin (n + 1)}
    (v : Fin (X.size j)) (hj : g.real.value j ∈ I) :
    Quot.mk (link (S := g.real) (L := X.layers) (I := I))
        (⟨.inl ⟨j, v⟩, (support_inl_le_envelope_iff g.real X.layers j v).2 hj⟩) =
      Quot.mk (link (S := g.real) (L := X.layers) (I := I))
        (terminalVertexActive g X hi (Fin.cast X.root.symm (0 : Fin 1))) := by
  have hji : j ≤ Fin.last n := Fin.le_iff_val_le_val.mpr (by
    have := j.isLt
    simp only [Fin.val_last]
    omega)
  have hpath := vertexPathAux g X (Fin.last n) hi (n - j.val) j v (by
    simp only [Fin.val_last]
    omega) hji hj
  have hroot : Subsingleton (Fin (X.size (Fin.last n))) := by
    rw [X.root]
    infer_instance
  have hv : advance X (fin_succ_mono hji) v = Fin.cast X.root.symm (0 : Fin 1) :=
    hroot.elim _ _
  rw [hv] at hpath
  exact (mk_eq_mk_iff _ _).2 hpath

private theorem activeClass_eq_terminal {I : OpenInterval}
    (hu : I.upper = ⊤) (hi : g.real.value (Fin.last n) ∈ I)
    (a : Active g.real X.layers I) :
    Quot.mk (link (S := g.real) (L := X.layers) (I := I)) a =
      Quot.mk (link (S := g.real) (L := X.layers) (I := I))
        (terminalVertexActive g X hi (Fin.cast X.root.symm (0 : Fin 1))) := by
  rcases a with ⟨tok, ha⟩
  cases tok with
  | inl v =>
    exact activeVertexClass_eq_terminal g X hi v.2
      ((support_inl_le_envelope_iff g.real X.layers v.1 v.2).1 ha)
  | inr e =>
    obtain ⟨t, ht, hgap⟩ :=
      (support_inr_le_envelope_iff g.real X.layers e.1 e.2).1 ha
    obtain ⟨y, hy, hlasty⟩ := exists_mem_above_of_upper_top hu (g.real.value (Fin.last n))
    have hright : e.1.succ ≤ Fin.last n := Fin.le_iff_val_le_val.mpr (by
      have := e.1.isLt
      simp only [Fin.val_succ, Fin.val_last]
      omega)
    have hrightMem : g.real.value e.1.succ ∈ I :=
      OpenInterval.mem_of_le_of_le ht hy hgap.2.le
        ((g.real.strictMono.monotone hright).trans (le_of_lt hlasty))
    have hrightActive : support g.real X.layers
        (.inl ⟨e.1.succ, X.step e.1 e.2⟩) ≤ g.real.envelope I :=
      (support_inl_le_envelope_iff g.real X.layers e.1.succ (X.step e.1 e.2)).2 hrightMem
    have hinc : incident X.layers (.inl ⟨e.1.succ, X.step e.1 e.2⟩) (.inr e) = true := by
      simp [incident, Merge.layers]
    have hclass : Quot.mk (link (S := g.real) (L := X.layers) (I := I))
        ⟨.inr e, ha⟩ = Quot.mk (link (S := g.real) (L := X.layers) (I := I))
          ⟨.inl ⟨e.1.succ, X.step e.1 e.2⟩, hrightActive⟩ := Quot.sound (link_symm hinc)
    exact hclass.trans (activeVertexClass_eq_terminal g X hi (X.step e.1 e.2) hrightMem)

/-- Every live interval unbounded above has exactly one component. -/
theorem live_top_unique {I : OpenInterval} (hI : Live g I) (hu : I.upper = ⊤) :
    Nonempty (Unique ((X.layers.data.toCosheaf g.real).obj I)) := by
  obtain ⟨x, hx, _, hxlast⟩ := hI
  obtain ⟨y, hy, hlasty⟩ := exists_mem_above_of_upper_top hu (g.real.value (Fin.last n))
  have htop : g.real.value (Fin.last n) ∈ I :=
    OpenInterval.mem_of_le_of_le hx hy hxlast (le_of_lt hlasty)
  let v0 : Fin (X.size (Fin.last n)) := Fin.cast X.root.symm (0 : Fin 1)
  let a0 : Active g.real X.layers I := terminalVertexActive g X htop v0
  let E := partsEquiv g.real X.layers I
  have hparts : Unique (Parts g.real X.layers I) := by
    refine ⟨⟨Quot.mk (link (S := g.real) (L := X.layers) (I := I)) a0⟩, ?_⟩
    intro q
    induction q using Quot.ind with
    | _ a => exact activeClass_eq_terminal g X hu htop a
  refine ⟨⟨⟨E hparts.default⟩, ?_⟩⟩
  intro x
  change x = E hparts.default
  simpa using congrArg E (hparts.uniq (E.symm x))

end TDA.Reeb.Complexity
