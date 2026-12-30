import TDA.Reeb.Complexity.ShiftTable

open TDA.Reeb OpenInterval CategoryTheory
open scoped NNReal

namespace TDA.Reeb.Complexity

variable {n m k : ℕ}
variable {S : CriticalValues n} {T : CriticalValues m} {U : CriticalValues k}
variable {L N : Layers n}
variable {ε : ℝ≥0}

/-- Given `h : Adequate S T ε`, `Round h U a b` says that the ordered composite from `L` to
`N` by `a` and back to `L` by `b` agrees with the double-thickening map on every cell of `U`. -/
def Round (h : Adequate S T ε) (U : CriticalValues k)
    (a : Table S T L N ε) (b : Table S T N L ε) : Prop :=
  ∀ (c : Cell k) (x : Parts S L (view U c)),
    applyAt h b (thicken ε (view U c)) (applyAt h a (view U c) x) =
      push S L ((le_thicken ε (view U c)).trans (le_thicken ε _)) x

/-- If `Round h U a b` holds and `q : Adequate T U ε`, this ordered round trip holds on every
open interval. -/
theorem Round.applyAt_applyAt {h : Adequate S T ε} {a : Table S T L N ε} {b : Table S T N L ε}
    (hr : Round h U a b) (q : Adequate T U ε) (I : OpenInterval) (x : Parts S L I) :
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

/-- The tables of the two maps of an interleaving compose to the double-thickening maps. -/
private theorem round_of_interleaving (h : Adequate S T ε)
    (i : Interleaving ε (L.data.toCosheaf S) (N.data.toCosheaf S)) :
    Round h U ((tableEquiv h).symm i.φ) ((tableEquiv h).symm i.ψ) := by
  intro c x
  apply (partsEquiv S L _).injective
  rw [applyAt_tableEquiv_symm, applyAt_tableEquiv_symm, partsEquiv_natural]
  exact types_congr_hom (i.φ_ψ_app (view U c)) (partsEquiv S L _ x)

private theorem triangle_of_round (h : Adequate S T ε) (q : Adequate T U ε)
    {a : Table S T L N ε} {b : Table S T N L ε} (hr : Round h U a b) (I : OpenInterval) :
    (tableEquiv h a).app I ≫ (tableEquiv h b).app (thicken ε I) =
      (L.data.toCosheaf S).map (homOfLE ((le_thicken ε I).trans (le_thicken ε _))) := by
  ext z
  change (tableEquiv h b).app (thicken ε I) ((tableEquiv h a).app I z) = _
  obtain ⟨x, rfl⟩ := (partsEquiv S L I).surjective z
  rw [tableEquiv_app, tableEquiv_app]
  exact (congrArg (partsEquiv S L (thicken ε (thicken ε I)))
    (hr.applyAt_applyAt q I x)).trans (partsEquiv_natural S L _ x)

/-- Given `h : Adequate S T ε` and `q : Adequate T U ε`, interleavings of two component cosheaves
at radius `ε` correspond to pairs of natural tables whose composites agree with the
double-thickening maps on the second grid `U`. -/
noncomputable def tablesEquiv (h : Adequate S T ε) (q : Adequate T U ε) :
    Interleaving ε (L.data.toCosheaf S) (N.data.toCosheaf S) ≃
      {p : Table S T L N ε × Table S T N L ε // Round h U p.1 p.2 ∧ Round h U p.2 p.1} where
  toFun i := ⟨((tableEquiv h).symm i.φ, (tableEquiv h).symm i.ψ),
    round_of_interleaving h i, round_of_interleaving h i.symm⟩
  invFun p := Interleaving.ofApp (tableEquiv h p.1.1) (tableEquiv h p.1.2)
    (triangle_of_round h q p.2.1) (triangle_of_round h q p.2.2)
  left_inv _ := Interleaving.ext (Equiv.apply_symm_apply _ _) (Equiv.apply_symm_apply _ _)
  right_inv _ := Subtype.ext
    (Prod.ext (Equiv.symm_apply_apply _ _) (Equiv.symm_apply_apply _ _))

/-- The tables of an interleaving are the tables of its two maps. -/
theorem tablesEquiv_apply (h : Adequate S T ε) (q : Adequate T U ε)
    (i : Interleaving ε (L.data.toCosheaf S) (N.data.toCosheaf S)) :
    (tablesEquiv h q i).1 = ((tableEquiv h).symm i.φ, (tableEquiv h).symm i.ψ) :=
  rfl

/-- The first map of the interleaving given by two tables is the map of the first table. -/
theorem tablesEquiv_symm_φ (h : Adequate S T ε) (q : Adequate T U ε)
    (p : {p : Table S T L N ε × Table S T N L ε // Round h U p.1 p.2 ∧ Round h U p.2 p.1}) :
    ((tablesEquiv h q).symm p).φ = tableEquiv h p.1.1 :=
  rfl

/-- The second map of the interleaving given by two tables is the map of the second table. -/
theorem tablesEquiv_symm_ψ (h : Adequate S T ε) (q : Adequate T U ε)
    (p : {p : Table S T L N ε × Table S T N L ε // Round h U p.1 p.2 ∧ Round h U p.2 p.1}) :
    ((tablesEquiv h q).symm p).ψ = tableEquiv h p.1.2 :=
  rfl

/-- Given `h : Adequate S T ε` and `q : Adequate T U ε`, an ε-interleaving of the component
cosheaves of `L` and `N` is equivalent to a pair of natural tables satisfying `Round` in both
orders on the second finite grid. -/
theorem tables_iff (h : Adequate S T ε) (q : Adequate T U ε) :
    Nonempty (Interleaving ε (L.data.toCosheaf S) (N.data.toCosheaf S)) ↔
      ∃ a : Table S T L N ε, ∃ b : Table S T N L ε,
        Round h U a b ∧ Round h U b a :=
  ⟨fun ⟨i⟩ => ⟨_, _, (tablesEquiv h q i).2⟩,
    fun ⟨a, b, hr⟩ => ⟨(tablesEquiv h q).symm ⟨(a, b), hr⟩⟩⟩

private theorem applyAt_on_cell {S : CriticalValues n} {T : CriticalValues m}
    {L N : Layers n} {ε : ℝ≥0} (h : Adequate S T ε) (a : Table S T L N ε)
    {I : OpenInterval} {c : Cell m} (hI : I ≤ view T c)
    (ht : S.envelope (thicken ε I) = S.envelope (thicken ε (view T c))) (x : Parts S L I) :
    moveEq S N ht (applyAt h a I x) = a.run c (push S L hI x) := by
  rw [moveEq_eq_push S N ht (thicken_mono hI), applyAt_natural h a hI x, applyAt_view]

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
        rw [roundCell_spec, eps_zero, thicken_zero]
        exact (envelope_refine h.base I).symm
      let h₁ : g.real.envelope (thicken (eps r) (view t.real c₀)) =
          g.real.envelope (view t.real c₁) := by
        calc
          g.real.envelope (thicken (eps r) (view t.real c₀)) =
              g.real.envelope (thicken (eps r) I) := by
                rw [roundCell_spec, eps_zero, thicken_zero]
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
          rw [roundCell_spec, eps_zero, thicken_zero]
          exact (envelope_refine h.base I).symm
        let h₁ : g.real.envelope (thicken (eps r) (view t.real c₀)) =
            g.real.envelope (view t.real c₁) := by
          calc
            g.real.envelope (thicken (eps r) (view t.real c₀)) =
                g.real.envelope (thicken (eps r) I) := by
                  rw [roundCell_spec, eps_zero, thicken_zero]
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
          rw [roundCell_spec, eps_zero, thicken_zero]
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
          have hI : I ≤ view t.real c₀ := hc₀ ▸ t.real.le_envelope I
          apply (moveEq g.real N htgtA).injective
          rw [applyAt_on_cell h a hI htgtA, push_mk, ha, moveEq_mk]
        have hB : applyAt h b (thicken (eps r) I)
            (applyAt h a I (Quot.mk link x)) = Quot.mk link zD := by
          have hI : thicken (eps r) I ≤ view t.real c₁ := hc₁ ▸ t.real.le_envelope _
          apply (moveEq g.real L htgtB).injective
          rw [applyAt_on_cell h b hI htgtB, hA, push_mk, hb, moveEq_mk]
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
    (h : Adequate g.real t.real (eps r))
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
          rw [roundCell_spec, eps_zero, thicken_zero]
          exact (envelope_refine h.base I).symm
        let h₁ : g.real.envelope (thicken (eps r) (view t.real c₀)) =
            g.real.envelope (view t.real c₁) := by
          calc
            g.real.envelope (thicken (eps r) (view t.real c₀)) =
                g.real.envelope (thicken (eps r) I) := by
                  rw [roundCell_spec, eps_zero, thicken_zero]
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
