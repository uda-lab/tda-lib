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

private theorem advance_step (e : Fin n) (z : Fin (X.size e.castSucc)) :
    advance X (fin_succ_mono (Fin.castSucc_le_succ e)) z = X.step e z := by
  let w : Fin (width X e.succ.castSucc) :=
    Fin.cast (congrArg (width X) (mergeArcStage_eq e)) z
  have he := advance_source_cast X (mergeArcStage_eq e) (Fin.castSucc_le_succ e.succ) z
  refine he.symm.trans ?_
  change advance X (Fin.castSucc_le_succ e.succ) w = (X.step e z : Fin (width X e.succ.succ))
  rw [advance_hop, hop_succ]
  exact Fin.ext rfl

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
    exact advance X (fin_succ_mono
      (active_arc_level_le_of_stage g X hI i e.1 e.2 hmax ha)) e.2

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
    rfl
  · have hp := (Sigma.mk.inj_iff).1 (decide_eq_true_eq.mp hright)
    cases hp.1
    have hv : v = X.layers.right e z := eq_of_heq hp.2
    subst v
    have hnext : e.succ ≤ i :=
      active_vertex_level_le_of_stage g X hI i e.succ (X.layers.right e z) hmax ha
    have hstep := fin_succ_mono (Fin.castSucc_le_succ e)
    change advance X (fin_succ_mono hnext) (X.step e z) =
      advance X (hstep.trans (fin_succ_mono hnext)) z
    exact (congrArg (advance X (fin_succ_mono hnext)) (advance_step X e z).symm).trans
      (advance_trans X hstep (fin_succ_mono hnext) z)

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

private def topVertexActive {I : OpenInterval} (i : Fin (n + 1))
    (hi : g.real.value i ∈ I) (v : Fin (X.size i)) : Active g.real X.layers I :=
  ⟨.inl ⟨i, v⟩, (support_inl_le_envelope_iff g.real X.layers i v).2 hi⟩

private def gapArcActive {I : OpenInterval} (e : Fin n)
    (hgap : ∃ x ∈ I, x ∈ g.real.K e) (z : Fin (X.size e.castSucc)) :
    Active g.real X.layers I :=
  ⟨.inr ⟨e, z⟩, (support_inr_le_envelope_iff g.real X.layers e z).2 hgap⟩

private theorem left_link {I : OpenInterval} (e : Fin n) (z : Fin (X.size e.castSucc))
    (hl : g.real.value e.castSucc ∈ I) (ha : ∃ x ∈ I, x ∈ g.real.K e) :
    link (topVertexActive g X e.castSucc hl z) (gapArcActive g X e ha z) := by
  change incident X.layers (.inl ⟨e.castSucc, z⟩) (.inr ⟨e, z⟩) = true
  simp [incident, Merge.layers]

private theorem right_link {I : OpenInterval} (e : Fin n) (z : Fin (X.size e.castSucc))
    (hr : g.real.value e.succ ∈ I) (ha : ∃ x ∈ I, x ∈ g.real.K e) :
    link (gapArcActive g X e ha z) (topVertexActive g X e.succ hr (X.step e z)) := by
  change incident X.layers (.inr ⟨e, z⟩) (.inl ⟨e.succ, X.step e z⟩) = true
  simp [incident, Merge.layers]

private theorem next_le_of_lt {e : Fin n} {i : Fin (n + 1)} (h : e.castSucc < i) :
    e.succ ≤ i := by
  exact Fin.le_iff_val_le_val.2 (Nat.succ_le_of_lt (Fin.lt_def.mp h))

private theorem vertexClass_reaches {I : OpenInterval} (i : Fin (n + 1))
    (hi : g.real.value i ∈ I) :
    ∀ (d : ℕ) (j : Fin (n + 1)) (hj : g.real.value j ∈ I) (v : Fin (X.size j)),
      i.val = j.val + d → ∃ w : Fin (X.size i),
        Quot.mk link (topVertexActive g X j hj v) = Quot.mk link (topVertexActive g X i hi w) := by
  intro d
  induction d with
  | zero =>
    intro j hj v hval
    have he : j = i := Fin.ext (by omega)
    subst j
    exact ⟨v, rfl⟩
  | succ d ih =>
    intro j hj v hval
    have hjlt : j < i := Fin.lt_def.2 (by omega)
    obtain ⟨e, rfl⟩ := Fin.exists_castSucc_eq.2 (ne_of_lt (hjlt.trans_le (Fin.le_last i)))
    have hnext := next_le_of_lt hjlt
    have hr := mem_of_le_of_le hj hi
      (g.real.strictMono Fin.castSucc_lt_succ).le (g.real.strictMono.monotone hnext)
    obtain ⟨t, ht⟩ := g.real.K_nonempty e
    have ht' := g.real.mem_K.1 ht
    have ha : ∃ x ∈ I, x ∈ g.real.K e := ⟨t, mem_of_le_of_le hj hr ht'.1.le ht'.2.le, ht⟩
    obtain ⟨w, hw⟩ := ih e.succ hr (X.step e v) (by
      simp only [Fin.val_castSucc, Fin.val_succ] at *
      omega)
    exact ⟨w, (Quot.sound (left_link g X e v hj ha)).trans
      ((Quot.sound (right_link g X e v hr ha)).trans hw)⟩

private theorem activeClass_reaches {I : OpenInterval} (i : Fin (n + 1))
    (hi : g.real.value i ∈ I)
    (hv : ∀ j, g.real.value j ∈ I → j ≤ i)
    (he : ∀ e, (∃ x ∈ I, x ∈ g.real.K e) → e.castSucc ≤ i)
    (a : Active g.real X.layers I) :
    ∃ w : Fin (X.size i), Quot.mk link a = Quot.mk link (topVertexActive g X i hi w) := by
  obtain ⟨⟨j, v⟩ | ⟨e, z⟩, ha⟩ := a
  · have hj := (support_inl_le_envelope_iff g.real X.layers j v).1 ha
    have hji : j.val ≤ i.val := hv j hj
    exact vertexClass_reaches g X i hi _ j hj v (Nat.add_sub_of_le hji).symm
  · have hgap := (support_inr_le_envelope_iff g.real X.layers e z).1 ha
    by_cases h : e.castSucc = i
    · subst i
      exact ⟨z, (Quot.sound (left_link g X e z hi hgap)).symm⟩
    · have hnext := next_le_of_lt (lt_of_le_of_ne (he e hgap) h)
      have hnext' : e.succ.val ≤ i.val := hnext
      obtain ⟨t, ht, htK⟩ := hgap
      have hr := mem_of_le_of_le ht hi (g.real.mem_K.1 htK).2.le
        (g.real.strictMono.monotone hnext)
      obtain ⟨w, hw⟩ := vertexClass_reaches g X i hi _ e.succ hr (X.step e z)
        (Nat.add_sub_of_le hnext').symm
      exact ⟨w, (Quot.sound (right_link g X e z hr ⟨t, ht, htK⟩)).trans hw⟩

private theorem activeProjection_topVertex {I : OpenInterval} {u : ℝ}
    (i : Fin (n + 1)) (hI : I ≤ iio u)
    (hmax : ∀ k : Fin (n + 1), g.real.value k < u ↔ k ≤ i)
    (hi : g.real.value i ∈ I) (v : Fin (X.size i)) :
    activeProjection g X i hI hmax (topVertexActive g X i hi v) = v :=
  advance_refl X (i := i.succ) v

private noncomputable def partsProjectionEquiv {I : OpenInterval} {u : ℝ}
    (i : Fin (n + 1)) (hI : I ≤ iio u)
    (hmax : ∀ k : Fin (n + 1), (g.real.value k < u ↔ k ≤ i))
    (hi : g.real.value i ∈ I) : Parts g.real X.layers I ≃ Fin (X.size i) where
  toFun := partsProjection g X i hI hmax
  invFun := fun v => Quot.mk link (topVertexActive g X i hi v)
  left_inv q := by
    induction q using Quot.ind with
    | mk a =>
      obtain ⟨w, hw⟩ := activeClass_reaches g X i hi
        (fun j hj => (hmax j).1 (mem_iio.1 (hI hj)))
        (fun e ⟨t, ht, htK⟩ => (hmax e.castSucc).1
          ((g.real.mem_K.1 htK).1.trans (mem_iio.1 (hI ht)))) a
      have hp := congrArg (partsProjection g X i hI hmax) hw
      change activeProjection g X i hI hmax a =
        activeProjection g X i hI hmax (topVertexActive g X i hi w) at hp
      rw [activeProjection_topVertex] at hp
      change Quot.mk link (topVertexActive g X i hi (activeProjection g X i hI hmax a)) = _
      rw [hp]
      exact hw.symm
  right_inv := activeProjection_topVertex g X i hI hmax hi

private theorem next_gap_of_missing_height {I : OpenInterval} {u : ℝ}
    (hI : Live g I) (hu : I.upper = (u : EReal)) (i : Fin (n + 1))
    (hmax : ∀ k : Fin (n + 1), g.real.value k < u ↔ k ≤ i)
    (hi : g.real.value i ∉ I) :
    ∃ e : Fin n, e.castSucc = i ∧ I ≤ g.real.K e := by
  obtain ⟨y, hy, hiy⟩ := exists_mem_above_of_upper_eq hu ((hmax i).2 le_rfl)
  have habove : ∀ x ∈ I, g.real.value i < x := by
    intro x hx
    exact lt_of_not_ge fun h => hi (mem_of_le_of_le hx hy h hiy.le)
  obtain ⟨x, hx, _, hxlast⟩ := hI
  have hne : i ≠ Fin.last n := fun he => (not_lt_of_ge hxlast) (he ▸ habove x hx)
  obtain ⟨e, rfl⟩ := Fin.exists_castSucc_eq.2 hne
  refine ⟨e, rfl, fun t ht => g.real.mem_K.mpr ⟨habove t ht, ?_⟩⟩
  have hnext : u ≤ g.real.value e.succ :=
    le_of_not_gt fun h => (not_le_of_gt Fin.castSucc_lt_succ) ((hmax e.succ).1 h)
  exact (mem_iio.mp (le_iio_of_upper_eq hu ht)).trans_le hnext

private theorem activeProjection_gapArc {I : OpenInterval} {u : ℝ} (e : Fin n)
    (hI : I ≤ iio u) (hmax : ∀ k : Fin (n + 1), g.real.value k < u ↔ k ≤ e.castSucc)
    (hgap : ∃ x ∈ I, x ∈ g.real.K e) (z : Fin (X.size e.castSucc)) :
    activeProjection g X e.castSucc hI hmax (gapArcActive g X e hgap z) = z :=
  advance_refl X (i := e.castSucc.succ) z

private theorem partsProjection_bijective {I : OpenInterval} {u : ℝ}
    (hI : Live g I) (hu : I.upper = (u : EReal)) (i : Fin (n + 1))
    (hmax : ∀ k : Fin (n + 1), g.real.value k < u ↔ k ≤ i) :
    Function.Bijective (partsProjection g X i (le_iio_of_upper_eq hu) hmax) := by
  by_cases hi : g.real.value i ∈ I
  · exact (partsProjectionEquiv g X i (le_iio_of_upper_eq hu) hmax hi).bijective
  · obtain ⟨e, rfl, hK⟩ := next_gap_of_missing_height g hI hu i hmax hi
    obtain ⟨x, hx, _, _⟩ := hI
    let hgap : ∃ x ∈ I, x ∈ g.real.K e := ⟨x, hx, hK hx⟩
    let inv (z : Fin (X.size e.castSucc)) : Parts g.real X.layers I :=
      Quot.mk link (gapArcActive g X e hgap z)
    have hright : Function.RightInverse inv
        (partsProjection g X e.castSucc (le_iio_of_upper_eq hu) hmax) :=
      activeProjection_gapArc g X e (le_iio_of_upper_eq hu) hmax hgap
    refine ⟨?_, hright.surjective⟩
    have hleft : Function.LeftInverse inv
        (partsProjection g X e.castSucc (le_iio_of_upper_eq hu) hmax) := by
      intro q
      induction q using Quot.ind with
      | mk a =>
        obtain ⟨⟨j, v⟩ | ⟨f, z⟩, ha⟩ := a
        · have hj := (support_inl_le_envelope_iff g.real X.layers j v).1 ha
          have hj' := g.real.mem_K.1 (hK hj)
          have hje : j ≤ e.castSucc :=
            active_vertex_level_le_of_stage g X (le_iio_of_upper_eq hu) _ j v hmax ha
          exact (hj'.1.not_ge (g.real.strictMono.monotone hje)).elim
        · obtain ⟨t, ht, hft⟩ := (support_inr_le_envelope_iff g.real X.layers f z).1 ha
          have hef : e ≤ f := by
            by_contra h
            have hfe : f.succ ≤ e.castSucc := by
              simpa using (Fin.lt_def.mp (lt_of_not_ge h))
            exact (g.real.mem_K.1 (hK ht)).1.not_ge
              ((g.real.mem_K.1 hft).2.le.trans (g.real.strictMono.monotone hfe))
          have hfe : f ≤ e :=
            active_arc_level_le_of_stage g X (le_iio_of_upper_eq hu) _ f z hmax ha
          obtain rfl : f = e := le_antisymm hfe hef
          exact congrArg inv (hright z)
    exact hleft.injective

/-- A live interval and the lower ray with the same finite upper endpoint have the same
components under inclusion. -/
theorem live_ray_bijective (hI : Live g I) (hu : I.upper = (u : EReal))
    (h : I ≤ iio u) :
    Function.Bijective ((X.layers.data.toCosheaf g.real).map (homOfLE h)) := by
  have hfirst : g.real.value 0 < u := by
    obtain ⟨x, hx, hlow, _⟩ := hI
    exact hlow.trans_lt (mem_iio.mp (h hx))
  obtain ⟨i, _, hmax⟩ := strict_stage_eq_succ g hfirst
  let P := partsProjection g X i (le_iio_of_upper_eq hu) hmax
  let Q := partsProjectionEquiv g X i (le_refl (iio u)) hmax
    (mem_iio.2 ((hmax i).2 le_rfl))
  have hpush (a : Parts g.real X.layers I) : Q (push g.real X.layers h a) = P a := by
    induction a using Quot.ind with
    | mk a =>
      rw [push_mk]
      obtain ⟨tok, ha⟩ := a
      cases tok <;> rfl
  let E := partsEquiv g.real X.layers I
  let F := partsEquiv g.real X.layers (iio u)
  let e := E.symm.trans ((Equiv.ofBijective P
    (partsProjection_bijective g X hI hu i hmax)).trans (Q.symm.trans F))
  have he (x : (X.layers.data.toCosheaf g.real).obj I) :
      e x = (X.layers.data.toCosheaf g.real).map (homOfLE h) x := by
    change F (Q.symm (P (E.symm x))) = _
    rw [← hpush, Q.symm_apply_apply, partsEquiv_natural, E.apply_symm_apply]
  exact (show (e : _ → _) = _ from funext he) ▸ e.bijective

private theorem parts_empty_of_dead {I : OpenInterval} (hI : ¬ Live g I) :
    IsEmpty (Parts g.real X.layers I) := by
  refine ⟨fun q => ?_⟩
  induction q using Quot.ind with
  | mk a =>
    obtain ⟨⟨j, v⟩ | ⟨e, z⟩, ha⟩ := a
    · have hv := (support_inl_le_envelope_iff g.real X.layers j v).1 ha
      exact hI ⟨_, hv, g.real.strictMono.monotone (Fin.zero_le j),
        g.real.strictMono.monotone (Fin.le_last j)⟩
    · obtain ⟨t, ht, htK⟩ := (support_inr_le_envelope_iff g.real X.layers e z).1 ha
      have hg := g.real.mem_K.1 htK
      exact hI ⟨t, ht, (g.real.strictMono.monotone (Fin.zero_le e.castSucc)).trans hg.1.le,
        hg.2.le.trans (g.real.strictMono.monotone (Fin.le_last e.succ))⟩

private theorem cosheaf_iio_empty {u : ℝ} (h0 : u ≤ g.real.value 0) :
    IsEmpty ((X.layers.data.toCosheaf g.real).obj (iio u)) := by
  have hdead : ¬ Live g (iio u) := fun h => h0.not_gt ((live_iio_iff g u).1 h)
  exact ⟨fun x => (parts_empty_of_dead g X hdead).false
    ((partsEquiv g.real X.layers (iio u)).symm x)⟩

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

private theorem ray_cast {u : ℝ} (i : Fin (n + 1)) (hs : stage g .strict u = i.succ)
    (hm : ∀ k : Fin (n + 1), g.real.value k < u ↔ k ≤ i)
    (x : (X.layers.data.toCosheaf g.real).obj (iio u)) :
    Fin.cast (congrArg (width X) hs) (ray g X u x) =
      partsProjection g X i le_rfl hm ((partsEquiv g.real X.layers (iio u)).symm x) := by
  have hfirst := (hm 0).2 (Fin.zero_le i)
  have hchosen := (Classical.choose_spec (strict_stage_eq_succ g hfirst)).1
  have heq : i = Classical.choose (strict_stage_eq_succ g hfirst) := by
    apply Fin.ext
    have he := congrArg Fin.val (hs.symm.trans hchosen)
    simpa only [Fin.val_succ, Nat.add_right_cancel_iff] using he
  subst i
  unfold ray
  rw [dite_eq_left hfirst]
  apply Fin.ext
  rfl

private theorem partsProjection_ray_push {u v : ℝ} {i j : Fin (n + 1)}
    (h : iio u ≤ iio v) (hij : i ≤ j)
    (hu : ∀ k : Fin (n + 1), g.real.value k < u ↔ k ≤ i)
    (hv : ∀ k : Fin (n + 1), g.real.value k < v ↔ k ≤ j)
    (q : Parts g.real X.layers (iio u)) :
    partsProjection g X j le_rfl hv (push g.real X.layers h q) =
      advance X (fin_succ_mono hij) (partsProjection g X i le_rfl hu q) := by
  induction q using Quot.ind with
  | mk a =>
    rw [push_mk]
    obtain ⟨tok, ha⟩ := a
    cases tok with
    | inl w =>
      have hw := active_vertex_level_le_of_stage g X le_rfl i w.1 w.2 hu ha
      exact (advance_trans X (fin_succ_mono hw) (fin_succ_mono hij) w.2).symm
    | inr e =>
      have he := active_arc_level_le_of_stage g X le_rfl i e.1 e.2 hu ha
      exact (advance_trans X (fin_succ_mono he) (fin_succ_mono hij) e.2).symm

/-- The lower-ray equivalences commute with inclusion of rays and advancement in the strict
merge tree. -/
theorem ray_natural (g : Grid n) (X : Merge n) {u v : ℝ}
    (h : u ≤ v) (x : (X.layers.data.toCosheaf g.real).obj (iio u)) :
    ray g X v ((X.layers.data.toCosheaf g.real).map
      (homOfLE (show iio u ≤ iio v from fun _ hx =>
        mem_iio.2 (lt_of_lt_of_le (mem_iio.1 hx) h))) x) =
    (tree g X .strict).map (homOfLE h) (ray g X u x) := by
  by_cases hu : g.real.value 0 < u
  · obtain ⟨i, hsi, hi⟩ := strict_stage_eq_succ g hu
    obtain ⟨j, hsj, hj⟩ := strict_stage_eq_succ g (hu.trans_le h)
    have hij : i ≤ j := (hj i).1 (((hi i).2 le_rfl).trans_le h)
    let hR : iio u ≤ iio v := fun _ hx => mem_iio.2 ((mem_iio.1 hx).trans_le h)
    let q := (partsEquiv g.real X.layers (iio u)).symm x
    have hx := partsEquiv_natural g.real X.layers hR q
    rw [Equiv.apply_symm_apply] at hx
    change ray g X v ((X.layers.data.toCosheaf g.real).map (homOfLE hR) x) = _
    rw [← hx]
    apply (finCongr (congrArg (width X) hsj)).injective
    change Fin.cast (congrArg (width X) hsj)
      (ray g X v (partsEquiv g.real X.layers (iio v) (push g.real X.layers hR q))) =
      Fin.cast (congrArg (width X) hsj) ((tree g X .strict).map (homOfLE h) (ray g X u x))
    rw [ray_cast g X j hsj hj, Equiv.symm_apply_apply,
      tree_map_cast g X .strict h hsi hsj (fin_succ_mono hij), ray_cast g X i hsi hi]
    exact partsProjection_ray_push g X hR hij hi hj q
  · exact ((cosheaf_iio_empty g X (le_of_not_gt hu)).false x).elim

/-- The component of a vertex token below `u` is read in the merge tree at `u` as the label
advanced from its own level. -/
theorem ray_mk_vertex (g : Grid n) (X : Merge n) {u : ℝ} (i : Fin (n + 1)) (v : Fin (X.size i))
    (h : g.real.value i < u) :
    ray g X u (partsEquiv g.real X.layers (iio u) (Quot.mk link
        ⟨.inl ⟨i, v⟩, (support_inl_le_envelope_iff g.real X.layers i v).2 (mem_iio.2 h)⟩)) =
      advance X ((succ_le_stage_iff g .strict u i).2 h) v := by
  obtain ⟨j, hs, hm⟩ := strict_stage_eq_succ g
    ((g.real.strictMono.monotone (Fin.zero_le i)).trans_lt h)
  apply (finCongr (congrArg (width X) hs)).injective
  refine (ray_cast g X j hs hm _).trans ?_
  rw [Equiv.symm_apply_apply]
  exact (advance_trans X (i := i.succ) _ hs.le v).symm.trans (advance_of_eq X hs _)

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
  topVertexActive g X (Fin.last n) hi v

private theorem activeClass_eq_terminal {I : OpenInterval}
    (_hu : I.upper = ⊤) (hi : g.real.value (Fin.last n) ∈ I)
    (a : Active g.real X.layers I) :
    Quot.mk link a =
      Quot.mk link (terminalVertexActive g X hi (Fin.cast X.root.symm (0 : Fin 1))) := by
  obtain ⟨v, hv⟩ := activeClass_reaches g X (Fin.last n) hi
    (fun j _ => Fin.le_last j) (fun e _ => Fin.le_last e.castSucc) a
  have hone : Subsingleton (Fin (X.size (Fin.last n))) := by
    rw [X.root]
    infer_instance
  exact hv.trans (congrArg (fun w => Quot.mk link (terminalVertexActive g X hi w)) (hone.elim _ _))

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
