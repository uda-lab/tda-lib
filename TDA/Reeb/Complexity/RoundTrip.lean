import TDA.Reeb.Complexity.ShiftTable

open TDA.Reeb OpenInterval CategoryTheory
open scoped NNReal

namespace TDA.Reeb.Complexity

variable {n m k : ℕ}
variable {S : CriticalValues n} {T : CriticalValues m} {U : CriticalValues k}
variable {L N : Layers n}
variable {ε : ℝ≥0}

private theorem eps_zero_radius : eps ⟨0, le_rfl⟩ = 0 := by
  apply NNReal.eq
  change ((0 : ℚ) : ℝ) = 0
  norm_num

/-- The two composites of natural tables agree with the double-thickening maps on every cell
of the test grid. -/
def Round (h : Adequate S T ε) (U : CriticalValues k)
    (a : Table S T L N ε) (b : Table S T N L ε) : Prop :=
  ∀ (c : Cell k) (x : Parts S L (view U c)),
    applyAt h b (thicken ε (view U c)) (applyAt h a (view U c) x) =
      push S L ((le_thicken ε (view U c)).trans (le_thicken ε _)) x

private theorem round_allIntervals
    (h : Adequate S T ε) {U : CriticalValues k} (q : Adequate T U ε)
    (a : Table S T L N ε) (b : Table S T N L ε) (hr : Round h U a b)
    (I : OpenInterval) (x : Parts S L I) :
    applyAt h b (thicken ε I) (applyAt h a I x) =
      push S L ((le_thicken ε I).trans (le_thicken ε _)) x := by
  obtain ⟨c, hc⟩ := envelope_cell (S := U) I
  have hIJ : I ≤ view U c := by rw [hc]; exact U.le_envelope I
  have hT : T.envelope (thicken ε I) = T.envelope (thicken ε (view U c)) := by
    rw [hc]
    exact (envelope_shift q.shift I).symm
  have hfinal : S.envelope (thicken ε (thicken ε I)) =
      S.envelope (thicken ε (thicken ε (view U c))) := by
    calc
      S.envelope (thicken ε (thicken ε I)) =
          S.envelope (thicken ε (T.envelope (thicken ε I))) :=
        (envelope_shift h.shift (thicken ε I)).symm
      _ = S.envelope (thicken ε (T.envelope (thicken ε (view U c)))) :=
        congrArg (fun J => S.envelope (thicken ε J)) hT
      _ = S.envelope (thicken ε (thicken ε (view U c))) :=
        envelope_shift h.shift (thicken ε (view U c))
  let hI2 : I ≤ thicken ε (thicken ε I) :=
    (le_thicken ε I).trans (le_thicken ε (thicken ε I))
  let hJ2 : view U c ≤ thicken ε (thicken ε (view U c)) :=
    (le_thicken ε (view U c)).trans (le_thicken ε (thicken ε (view U c)))
  let h22 : thicken ε (thicken ε I) ≤ thicken ε (thicken ε (view U c)) :=
    thicken_mono (thicken_mono hIJ)
  let e := moveEq S L hfinal
  have hcomp :
      push S L h22 (applyAt h b (thicken ε I) (applyAt h a I x)) =
        applyAt h b (thicken ε (view U c))
          (applyAt h a (view U c) (push S L hIJ x)) := by
    calc
      push S L h22 (applyAt h b (thicken ε I) (applyAt h a I x)) =
          applyAt h b (thicken ε (view U c))
            (push S N (thicken_mono hIJ) (applyAt h a I x)) :=
        applyAt_natural h b (thicken_mono hIJ) (applyAt h a I x)
      _ = applyAt h b (thicken ε (view U c))
            (applyAt h a (view U c) (push S L hIJ x)) := by
        rw [applyAt_natural h a hIJ x]
  have hright : e (push S L hI2 x) =
      push S L hJ2 (push S L hIJ x) := by
    calc
      e (push S L hI2 x) = push S L h22 (push S L hI2 x) :=
        moveEq_eq_push S L hfinal h22 _
      _ = push S L (hI2.trans h22) x := push_comp S L hI2 h22 x
      _ = push S L (hIJ.trans hJ2) x := by
        congr 1
      _ = push S L hJ2 (push S L hIJ x) := (push_comp S L hIJ hJ2 x).symm
  apply e.injective
  calc
    e (applyAt h b (thicken ε I) (applyAt h a I x)) =
        push S L h22 (applyAt h b (thicken ε I) (applyAt h a I x)) :=
      moveEq_eq_push S L hfinal h22 _
    _ = applyAt h b (thicken ε (view U c))
          (applyAt h a (view U c) (push S L hIJ x)) := hcomp
    _ = push S L hJ2 (push S L hIJ x) := hr c (push S L hIJ x)
    _ = e (push S L hI2 x) := hright.symm

/-- A specified-radius interleaving is equivalent to a pair of natural tables whose composites
agree with the double-thickening maps on the second finite grid. -/
theorem tables_iff (h : Adequate S T ε) (q : Adequate T U ε) :
    Nonempty (Interleaving ε (L.data.toCosheaf S) (N.data.toCosheaf S)) ↔
      ∃ a : Table S T L N ε, ∃ b : Table S T N L ε,
        Round h U a b ∧ Round h U b a := by
  constructor
  · rintro ⟨i⟩
    let a : Table S T L N ε := (tableEquiv h).symm i.φ
    let b : Table S T N L ε := (tableEquiv h).symm i.ψ
    have ha : tableEquiv h a = i.φ := Equiv.apply_symm_apply _ _
    have hb : tableEquiv h b = i.ψ := Equiv.apply_symm_apply _ _
    refine ⟨a, b, ?_, ?_⟩
    · intro c x
      let I := view U c
      apply (partsEquiv S L (thicken ε (thicken ε I))).injective
      calc
        partsEquiv S L (thicken ε (thicken ε I))
            (applyAt h b (thicken ε I) (applyAt h a I x)) =
          ((tableEquiv h b).app (thicken ε I))
            (((tableEquiv h a).app I) (partsEquiv S L I x)) := by
              rw [tableEquiv_app, tableEquiv_app]
        _ = (L.data.toCosheaf S).map
              (homOfLE ((le_thicken ε I).trans (le_thicken ε _)))
              (partsEquiv S L I x) := by
                rw [ha, hb]
                exact types_congr_hom (i.φ_ψ_app I) (partsEquiv S L I x)
        _ = partsEquiv S L (thicken ε (thicken ε I))
              (push S L ((le_thicken ε I).trans (le_thicken ε _)) x) :=
                (partsEquiv_natural S L _ x).symm
    · intro c x
      let I := view U c
      apply (partsEquiv S N (thicken ε (thicken ε I))).injective
      calc
        partsEquiv S N (thicken ε (thicken ε I))
            (applyAt h a (thicken ε I) (applyAt h b I x)) =
          ((tableEquiv h a).app (thicken ε I))
            (((tableEquiv h b).app I) (partsEquiv S N I x)) := by
              rw [tableEquiv_app, tableEquiv_app]
        _ = (N.data.toCosheaf S).map
              (homOfLE ((le_thicken ε I).trans (le_thicken ε _)))
              (partsEquiv S N I x) := by
                rw [hb, ha]
                exact types_congr_hom (i.ψ_φ_app I) (partsEquiv S N I x)
        _ = partsEquiv S N (thicken ε (thicken ε I))
              (push S N ((le_thicken ε I).trans (le_thicken ε _)) x) :=
                (partsEquiv_natural S N _ x).symm
  · rintro ⟨a, b, hab, hba⟩
    refine ⟨Interleaving.ofApp (tableEquiv h a) (tableEquiv h b) ?_ ?_⟩
    · intro I
      ext z
      change ((tableEquiv h b).app (thicken ε I))
          (((tableEquiv h a).app I) z) = _
      let x := (partsEquiv S L I).symm z
      have hz : partsEquiv S L I x = z := Equiv.apply_symm_apply _ _
      rw [← hz, tableEquiv_app, tableEquiv_app]
      exact (congrArg (partsEquiv S L (thicken ε (thicken ε I)))
          (round_allIntervals h q a b hab I x)).trans
        (partsEquiv_natural S L _ x)
    · intro I
      ext z
      change ((tableEquiv h a).app (thicken ε I))
          (((tableEquiv h b).app I) z) = _
      let x := (partsEquiv S N I).symm z
      have hz : partsEquiv S N I x = z := Equiv.apply_symm_apply _ _
      rw [← hz, tableEquiv_app, tableEquiv_app]
      exact (congrArg (partsEquiv S N (thicken ε (thicken ε I)))
          (round_allIntervals h q b a hba I x)).trans
        (partsEquiv_natural S N _ x)

private theorem sourceCellEq {S : CriticalValues n} {T : CriticalValues m}
    {ε : ℝ≥0} (h : Adequate S T ε) (I : OpenInterval)
    (c : Cell m) (hc : view T c = T.envelope I) :
    S.envelope I = S.envelope (view T c) := by
  calc
    S.envelope I = S.envelope (T.envelope I) := (envelope_refine h.base I).symm
    _ = S.envelope (view T c) := congrArg S.envelope hc.symm

private theorem targetCellEq {S : CriticalValues n} {T : CriticalValues m}
    {ε : ℝ≥0} (h : Adequate S T ε) (I : OpenInterval)
    (c : Cell m) (hc : view T c = T.envelope I) :
    S.envelope (thicken ε I) = S.envelope (thicken ε (view T c)) := by
  calc
    S.envelope (thicken ε I) = S.envelope (thicken ε (T.envelope I)) :=
      (envelope_shift h.shift I).symm
    _ = S.envelope (thicken ε (view T c)) :=
      congrArg (fun J => S.envelope (thicken ε J)) hc.symm

private theorem applyAt_on_cell {S : CriticalValues n} {T : CriticalValues m}
    {L N : Layers n} {ε : ℝ≥0} (h : Adequate S T ε) (a : Table S T L N ε)
    (I : OpenInterval) (c : Cell m) (hc : view T c = T.envelope I)
    (x : Parts S L I) :
    applyAt h a I x = (moveEq S N (targetCellEq h I c hc)).symm
      (a.run c (moveEq S L (sourceCellEq h I c hc) x)) := by
  let d := Classical.choose (envelope_cell (S := T) I)
  have hd : view T d = T.envelope I := Classical.choose_spec (envelope_cell (S := T) I)
  have hdc : d = c := by
    apply view_injective T
    rw [hd, hc]
  subst c
  have hproof : hc = hd := Subsingleton.elim _ _
  cases hproof
  unfold applyAt
  rfl

private theorem selectedCell_iff
    (g : Grid n) (t : Grid m) (u : Grid k) (r : Radius)
    (h : Adequate g.real t.real (eps r))
    (a : Table g.real t.real L N (eps r))
    (b : Table g.real t.real N L (eps r))
    (selectA : ∀ d : Cell m, Active g.real L (view t.real d) →
      Active g.real N (thicken (eps r) (view t.real d)))
    (selectB : ∀ d : Cell m, Active g.real N (view t.real d) →
      Active g.real L (thicken (eps r) (view t.real d)))
    (ha : ∀ (d : Cell m) (x : Active g.real L (view t.real d)),
      a.run d (Quot.mk link x) = Quot.mk link (selectA d x))
    (hb : ∀ (d : Cell m) (x : Active g.real N (view t.real d)),
      b.run d (Quot.mk link x) = Quot.mk link (selectB d x))
    (c : Cell k) (x : Active g.real L (view u.real c)) :
    applyAt h b (thicken (eps r) (view u.real c))
        (applyAt h a (view u.real c) (Quot.mk link x)) =
      push g.real L
        ((le_thicken (eps r) (view u.real c)).trans
          (le_thicken (eps r) (thicken (eps r) (view u.real c))))
        (Quot.mk link x) ↔
      let I := view u.real c
      let c₀ := roundCell t u ⟨0, le_rfl⟩ c
      let c₁ := roundCell t u r c
      let c₂ := roundCell g u ⟨r.val + r.val, add_nonneg r.property r.property⟩ c
      let h₀ : g.real.envelope I = g.real.envelope (view t.real c₀) := by
        rw [roundCell_spec, eps_zero_radius, thicken_zero]
        exact (envelope_refine h.base I).symm
      let h₁ : g.real.envelope (thicken (eps r) (view t.real c₀)) =
          g.real.envelope (view t.real c₁) := by
        calc
          g.real.envelope (thicken (eps r) (view t.real c₀)) =
              g.real.envelope (thicken (eps r) I) := by
                rw [roundCell_spec, eps_zero_radius, thicken_zero]
                exact envelope_shift h.shift I
          _ = g.real.envelope (view t.real c₁) := by
                rw [roundCell_spec]
                exact (envelope_refine h.base (thicken (eps r) I)).symm
      let h₂ : g.real.envelope (thicken (eps r) (view t.real c₁)) =
          g.real.envelope (view g.real c₂) := by
        have hdouble : thicken (eps r) (thicken (eps r) I) =
            thicken (eps (doubleRadius r)) I := by
          calc
            thicken (eps r) (thicken (eps r) I) =
                thicken (eps r + eps r) I := thicken_thicken' _ _ _
            _ = thicken (eps (doubleRadius r)) I := by rw [← eps_doubleRadius]
        have htarget : g.real.envelope (thicken (eps r) (view t.real c₁)) =
            g.real.envelope (thicken (eps r) (thicken (eps r) I)) := by
          rw [roundCell_spec]
          exact envelope_shift h.shift (thicken (eps r) I)
        calc
          g.real.envelope (thicken (eps r) (view t.real c₁)) =
              g.real.envelope (thicken (eps r) (thicken (eps r) I)) := htarget
          _ = g.real.envelope (view g.real c₂) := by
                rw [roundCell_spec]
                rw [hdouble]
                rw [g.real.envelope_envelope]
                rfl
      let x₀ : Active g.real L (view t.real c₀) :=
        ⟨x.val, x.property.trans h₀.le⟩
      let y₀ := selectA c₀ x₀
      let y₁ : Active g.real N (view t.real c₁) :=
        ⟨y₀.val, y₀.property.trans h₁.le⟩
      let z₀ := selectB c₁ y₁
      let z₁ : Active g.real L (view g.real c₂) :=
        ⟨z₀.val, z₀.property.trans h₂.le⟩
      let hI₂ : view u.real c ≤ thicken (eps r) (thicken (eps r) (view u.real c)) :=
        (le_thicken (eps r) (view u.real c)).trans
          (le_thicken (eps r) (thicken (eps r) (view u.real c)))
      let hF : view u.real c ≤ view g.real c₂ := by
        have hdouble : thicken (eps r) (thicken (eps r) I) =
            thicken (eps (doubleRadius r)) I := by
          calc
            thicken (eps r) (thicken (eps r) I) =
                thicken (eps r + eps r) I := thicken_thicken' _ _ _
            _ = thicken (eps (doubleRadius r)) I := by rw [← eps_doubleRadius]
        calc
          I ≤ thicken (eps r) (thicken (eps r) I) := hI₂
          _ ≤ g.real.envelope (thicken (eps r) (thicken (eps r) I)) :=
            g.real.le_envelope _
          _ = view g.real c₂ := by
            rw [roundCell_spec, hdouble]
            rfl
      let x₂ : Active g.real L (view g.real c₂) :=
        ⟨x.val, x.property.trans (g.real.envelope_mono hF)⟩
      Quot.mk link z₁ = Quot.mk link x₂ := by
        let I := view u.real c
        let c₀ := roundCell t u ⟨0, le_rfl⟩ c
        let c₁ := roundCell t u r c
        let c₂ := roundCell g u ⟨r.val + r.val, add_nonneg r.property r.property⟩ c
        let h₀ : g.real.envelope I = g.real.envelope (view t.real c₀) := by
          rw [roundCell_spec, eps_zero_radius, thicken_zero]
          exact (envelope_refine h.base I).symm
        let h₁ : g.real.envelope (thicken (eps r) (view t.real c₀)) =
            g.real.envelope (view t.real c₁) := by
          calc
            g.real.envelope (thicken (eps r) (view t.real c₀)) =
                g.real.envelope (thicken (eps r) I) := by
                  rw [roundCell_spec, eps_zero_radius, thicken_zero]
                  exact envelope_shift h.shift I
            _ = g.real.envelope (view t.real c₁) := by
                  rw [roundCell_spec]
                  exact (envelope_refine h.base (thicken (eps r) I)).symm
        let h₂ : g.real.envelope (thicken (eps r) (view t.real c₁)) =
            g.real.envelope (view g.real c₂) := by
          have hdouble : thicken (eps r) (thicken (eps r) I) =
              thicken (eps (doubleRadius r)) I := by
            calc
              thicken (eps r) (thicken (eps r) I) =
                  thicken (eps r + eps r) I := thicken_thicken' _ _ _
              _ = thicken (eps (doubleRadius r)) I := by rw [← eps_doubleRadius]
          have htarget : g.real.envelope (thicken (eps r) (view t.real c₁)) =
              g.real.envelope (thicken (eps r) (thicken (eps r) I)) := by
            rw [roundCell_spec]
            exact envelope_shift h.shift (thicken (eps r) I)
          calc
            g.real.envelope (thicken (eps r) (view t.real c₁)) =
                g.real.envelope (thicken (eps r) (thicken (eps r) I)) := htarget
            _ = g.real.envelope (view g.real c₂) := by
                  rw [roundCell_spec, hdouble, g.real.envelope_envelope]
                  rfl
        let x₀ : Active g.real L (view t.real c₀) :=
          ⟨x.val, x.property.trans h₀.le⟩
        let y₀ := selectA c₀ x₀
        let y₁ : Active g.real N (view t.real c₁) :=
          ⟨y₀.val, y₀.property.trans h₁.le⟩
        let z₀ := selectB c₁ y₁
        let z₁ : Active g.real L (view g.real c₂) :=
          ⟨z₀.val, z₀.property.trans h₂.le⟩
        let hI₂ : view u.real c ≤ thicken (eps r) (thicken (eps r) (view u.real c)) :=
          (le_thicken (eps r) (view u.real c)).trans
            (le_thicken (eps r) (thicken (eps r) (view u.real c)))
        let hF : view u.real c ≤ view g.real c₂ := by
          have hdouble : thicken (eps r) (thicken (eps r) I) =
              thicken (eps (doubleRadius r)) I := by
            calc
              thicken (eps r) (thicken (eps r) I) =
                  thicken (eps r + eps r) I := thicken_thicken' _ _ _
              _ = thicken (eps (doubleRadius r)) I := by rw [← eps_doubleRadius]
          calc
            I ≤ thicken (eps r) (thicken (eps r) I) := hI₂
            _ ≤ g.real.envelope (thicken (eps r) (thicken (eps r) I)) :=
              g.real.le_envelope _
            _ = view g.real c₂ := by rw [roundCell_spec, hdouble]; rfl
        let x₂ : Active g.real L (view g.real c₂) :=
          ⟨x.val, x.property.trans (g.real.envelope_mono hF)⟩
        change (applyAt h b (thicken (eps r) I) (applyAt h a I (Quot.mk link x)) =
            push g.real L ((le_thicken (eps r) I).trans
              (le_thicken (eps r) (thicken (eps r) I))) (Quot.mk link x)) ↔
          Quot.mk link z₁ = Quot.mk link x₂
        have hc₀ : view t.real c₀ = t.real.envelope I := by
          rw [roundCell_spec, eps_zero_radius, thicken_zero]
        have hc₁ : view t.real c₁ = t.real.envelope (thicken (eps r) I) :=
          roundCell_spec _ _ _ _
        have htgtA : g.real.envelope (thicken (eps r) I) =
            g.real.envelope (thicken (eps r) (view t.real c₀)) := by
          rw [hc₀]
          exact (envelope_shift h.shift I).symm
        have htgtB : g.real.envelope (thicken (eps r) (thicken (eps r) I)) =
            g.real.envelope (thicken (eps r) (view t.real c₁)) := by
          rw [hc₁]
          exact (envelope_shift h.shift (thicken (eps r) I)).symm
        let yA : Active g.real N (thicken (eps r) I) :=
          ⟨y₀.val, y₀.property.trans htgtA.ge⟩
        let zD : Active g.real L (thicken (eps r) (thicken (eps r) I)) :=
          ⟨z₀.val, z₀.property.trans htgtB.ge⟩
        have hA : applyAt h a I (Quot.mk link x) = Quot.mk link yA := by
          rw [applyAt_on_cell h a I c₀ hc₀ (Quot.mk link x)]
          rw [moveEq_mk, ha, moveEq_symm_mk]
        have hB : applyAt h b (thicken (eps r) I)
            (applyAt h a I (Quot.mk link x)) = Quot.mk link zD := by
          rw [applyAt_on_cell h b (thicken (eps r) I) c₁ hc₁
            (applyAt h a I (Quot.mk link x))]
          rw [hA, moveEq_mk, hb, moveEq_symm_mk]
        let hI₂ : view u.real c ≤ thicken (eps r) (thicken (eps r) I) :=
          (le_thicken (eps r) I).trans (le_thicken (eps r) (thicken (eps r) I))
        let xD : Active g.real L (thicken (eps r) (thicken (eps r) I)) :=
          ⟨x.val, x.property.trans (g.real.envelope_mono hI₂)⟩
        have hFD : g.real.envelope (thicken (eps r) (thicken (eps r) I)) =
            g.real.envelope (view g.real c₂) := by
          calc
            g.real.envelope (thicken (eps r) (thicken (eps r) I)) =
                g.real.envelope (thicken (eps (doubleRadius r)) I) := by
                  rw [eps_doubleRadius, ← thicken_thicken']
            _ = g.real.envelope (view g.real c₂) := by
                  rw [roundCell_spec]
                  exact (g.real.envelope_envelope _).symm
        have hOut : moveEq g.real L hFD (Quot.mk link zD) = Quot.mk link z₁ := by
          rw [moveEq_mk]
        have hIn : moveEq g.real L hFD (Quot.mk link xD) = Quot.mk link x₂ := by
          rw [moveEq_mk]
        constructor
        · intro hround
          have htest := congrArg (moveEq g.real L hFD) hround
          have hleft : moveEq g.real L hFD
              (applyAt h b (thicken (eps r) I) (applyAt h a I (Quot.mk link x))) =
              Quot.mk link z₁ := by
            rw [hB]
            exact hOut
          have hright : moveEq g.real L hFD
              (push g.real L ((le_thicken (eps r) I).trans
                (le_thicken (eps r) (thicken (eps r) I))) (Quot.mk link x)) =
              Quot.mk link x₂ := by
            rw [push_mk]
            exact hIn
          exact hleft.symm.trans (htest.trans hright)
        · intro htest
          apply (moveEq g.real L hFD).injective
          have hleft : moveEq g.real L hFD
              (applyAt h b (thicken (eps r) I) (applyAt h a I (Quot.mk link x))) =
              Quot.mk link z₁ := by
            rw [hB]
            exact hOut
          have hright : moveEq g.real L hFD
              (push g.real L ((le_thicken (eps r) I).trans
                (le_thicken (eps r) (thicken (eps r) I))) (Quot.mk link x)) =
              Quot.mk link x₂ := by
            rw [push_mk]
            exact hIn
          exact hleft.trans (htest.trans hright.symm)

/-- On the two rounded table rows, token selectors represent the table outputs. The composite
test is equality of their final component class with the starting token's class; changing either
selected representative leaves this class equality unchanged. -/
theorem round_iff_selectedRunTokens
    (g : Grid n) (t : Grid m) (u : Grid k) (r : Radius)
    (h : Adequate g.real t.real (eps r)) (q : Adequate t.real u.real (eps r))
    (a : Table g.real t.real L N (eps r)) (b : Table g.real t.real N L (eps r))
    (selectA : ∀ d : Cell m, Active g.real L (view t.real d) →
      Active g.real N (thicken (eps r) (view t.real d)))
    (selectB : ∀ d : Cell m, Active g.real N (view t.real d) →
      Active g.real L (thicken (eps r) (view t.real d)))
    (ha : ∀ (d : Cell m) (x : Active g.real L (view t.real d)),
      a.run d (Quot.mk link x) = Quot.mk link (selectA d x))
    (hb : ∀ (d : Cell m) (x : Active g.real N (view t.real d)),
      b.run d (Quot.mk link x) = Quot.mk link (selectB d x)) :
    Round h u.real a b ↔
      ∀ (c : Cell k) (x : Active g.real L (view u.real c)),
        let I := view u.real c
        let c₀ := roundCell t u ⟨0, le_rfl⟩ c
        let c₁ := roundCell t u r c
        let c₂ := roundCell g u ⟨r.val + r.val, add_nonneg r.property r.property⟩ c
        let h₀ : g.real.envelope I = g.real.envelope (view t.real c₀) := by
          rw [roundCell_spec, eps_zero_radius, thicken_zero]
          exact (envelope_refine h.base I).symm
        let h₁ : g.real.envelope (thicken (eps r) (view t.real c₀)) =
            g.real.envelope (view t.real c₁) := by
          calc
            g.real.envelope (thicken (eps r) (view t.real c₀)) =
                g.real.envelope (thicken (eps r) I) := by
                  rw [roundCell_spec, eps_zero_radius, thicken_zero]
                  exact envelope_shift h.shift I
            _ = g.real.envelope (view t.real c₁) := by
                  rw [roundCell_spec]
                  exact (envelope_refine h.base (thicken (eps r) I)).symm
        let h₂ : g.real.envelope (thicken (eps r) (view t.real c₁)) =
            g.real.envelope (view g.real c₂) := by
          have hdouble : thicken (eps r) (thicken (eps r) I) =
              thicken (eps (doubleRadius r)) I := by
            calc
              thicken (eps r) (thicken (eps r) I) =
                  thicken (eps r + eps r) I := thicken_thicken' _ _ _
              _ = thicken (eps (doubleRadius r)) I := by rw [← eps_doubleRadius]
          have htarget : g.real.envelope (thicken (eps r) (view t.real c₁)) =
              g.real.envelope (thicken (eps r) (thicken (eps r) I)) := by
            rw [roundCell_spec]
            exact envelope_shift h.shift (thicken (eps r) I)
          calc
            g.real.envelope (thicken (eps r) (view t.real c₁)) =
                g.real.envelope (thicken (eps r) (thicken (eps r) I)) := htarget
            _ = g.real.envelope (view g.real c₂) := by
                  rw [roundCell_spec]
                  rw [hdouble]
                  rw [g.real.envelope_envelope]
                  rfl
        let x₀ : Active g.real L (view t.real c₀) :=
          ⟨x.val, x.property.trans h₀.le⟩
        let y₀ := selectA c₀ x₀
        let y₁ : Active g.real N (view t.real c₁) :=
          ⟨y₀.val, y₀.property.trans h₁.le⟩
        let z₀ := selectB c₁ y₁
        let z₁ : Active g.real L (view g.real c₂) :=
          ⟨z₀.val, z₀.property.trans h₂.le⟩
        let hI₂ : view u.real c ≤ thicken (eps r) (thicken (eps r) (view u.real c)) :=
          (le_thicken (eps r) (view u.real c)).trans
            (le_thicken (eps r) (thicken (eps r) (view u.real c)))
        let hF : view u.real c ≤ view g.real c₂ := by
          have hdouble : thicken (eps r) (thicken (eps r) I) =
              thicken (eps (doubleRadius r)) I := by
            calc
              thicken (eps r) (thicken (eps r) I) =
                  thicken (eps r + eps r) I := thicken_thicken' _ _ _
              _ = thicken (eps (doubleRadius r)) I := by rw [← eps_doubleRadius]
          calc
            I ≤ thicken (eps r) (thicken (eps r) I) := hI₂
            _ ≤ g.real.envelope (thicken (eps r) (thicken (eps r) I)) :=
              g.real.le_envelope _
            _ = view g.real c₂ := by
              rw [roundCell_spec, hdouble]
              rfl
        let x₂ : Active g.real L (view g.real c₂) :=
          ⟨x.val, x.property.trans (g.real.envelope_mono hF)⟩
        Quot.mk link z₁ = Quot.mk link x₂ := by
          have _hq : Adequate t.real u.real (eps r) := q
          constructor
          · intro hround c x
            exact (selectedCell_iff g t u r h a b selectA selectB ha hb c x).1
              (hround c (Quot.mk link x))
          · intro htest c y
            induction y using Quot.ind with
            | mk x =>
              exact (selectedCell_iff g t u r h a b selectA selectB ha hb c x).2
                (htest c x)

end TDA.Reeb.Complexity
