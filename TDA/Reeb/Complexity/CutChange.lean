import TDA.Reeb.Complexity.Merge

/-!
# Changing the cut of finite merge trees

For a rational grid `g`, the closed stage at `u` equals the strict stage slightly to the right of
`u`, and the strict stage at `u` equals the closed stage slightly to the left of `u`; for finitely
many times one window of perturbations works for all of them (`stage_window`). Moving an
interleaving of strict trees, respectively closed trees, along such perturbations gives an
interleaving of the other cut at the same radius (`treeAt_cut_iff`).
-/

open CategoryTheory
open scoped NNReal

namespace TDA.Reeb.Complexity

variable {n : ℕ}

/-- For finitely many times there is a positive radius below every nonzero distance from these
times to the grid heights. -/
private theorem exists_window (g : Grid n) (S : Finset ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ S, ∀ i, (g.q i : ℝ) ≠ u → δ < |(g.q i : ℝ) - u| := by
  classical
  let T : Finset ℝ := insert 1 (((S ×ˢ (Finset.univ : Finset (Fin (n + 1)))).filter
    fun p => (g.q p.2 : ℝ) ≠ p.1).image fun p => |(g.q p.2 : ℝ) - p.1|)
  have hT : T.Nonempty := Finset.insert_nonempty _ _
  have hpos : ∀ x ∈ T, 0 < x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact one_pos
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hp).2)
  refine ⟨T.min' hT / 2, half_pos (hpos _ (Finset.min'_mem T hT)), fun u hu i hi => ?_⟩
  have hmem : |(g.q i : ℝ) - u| ∈ T :=
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(u, i), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hu, Finset.mem_univ _⟩, hi⟩, rfl⟩)
  have hle := Finset.min'_le T _ hmem
  have hp := hpos _ hmem
  linarith

/-- One window of perturbations for finitely many times. -/
private theorem stage_window_finset (g : Grid n) (S : Finset ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d : ℝ, 0 < d → d ≤ δ → ∀ u ∈ S,
      stage g .closed u = stage g .strict (u + d) ∧
        stage g .strict u = stage g .closed (u - d) := by
  obtain ⟨δ, hδ, hS⟩ := exists_window g S
  refine ⟨δ, hδ, fun d hd hdδ u hu => ⟨Fin.ext ?_, Fin.ext ?_⟩⟩
  · rw [stage_closed_val, stage_strict_val]
    refine congrArg Finset.card (Finset.filter_congr fun i _ => ⟨fun h => by linarith, ?_⟩)
    intro h
    by_contra h'
    push Not at h'
    have := hS u hu i (ne_of_gt h')
    rw [abs_of_pos (by linarith)] at this
    linarith
  · rw [stage_strict_val, stage_closed_val]
    refine congrArg Finset.card (Finset.filter_congr fun i _ => ⟨?_, fun h => by linarith⟩)
    intro h
    have := hS u hu i (ne_of_lt h)
    rw [abs_of_neg (by linarith)] at this
    linarith

/-- For the times `t`, `t + ε` and `t + ε + ε`, every small enough positive perturbation `d`
turns closed stages into strict stages at `u + d` and strict stages into closed stages at
`u - d`. -/
theorem stage_window (g : Grid n) (t : ℝ) (ε : ℝ≥0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d : ℝ, 0 < d → d ≤ δ →
      ∀ u ∈ ({t, t + (ε : ℝ), t + ε + ε} : Finset ℝ),
        stage g .closed u = stage g .strict (u + d) ∧
          stage g .strict u = stage g .closed (u - d) :=
  stage_window_finset g _

/-! ### Transport of interleavings between cuts -/

private theorem advance_val_congr (X : Merge n) {i j i' j' : Fin (n + 2)} (h : i ≤ j)
    (h' : i' ≤ j') (hi : i = i') (hj : j = j') (x : Fin (width X i)) (x' : Fin (width X i'))
    (hx : x.val = x'.val) : (advance X h x).val = (advance X h' x').val := by
  subst hi hj
  obtain rfl : x = x' := Fin.ext hx
  rfl

private theorem tree_map_val (g : Grid n) (X : Merge n) (b b' : Cut) {s t s' t' : ℝ}
    (h : s ≤ t) (h' : s' ≤ t') (hs : stage g b s = stage g b' s')
    (ht : stage g b t = stage g b' t') (x : (tree g X b).obj s) (x' : (tree g X b').obj s')
    (hx : Fin.val x = Fin.val x') :
    Fin.val ((tree g X b).map (homOfLE h) x) = Fin.val ((tree g X b').map (homOfLE h') x') :=
  advance_val_congr X (stage_mono g b h) (stage_mono g b' h') hs ht x x' hx

private theorem toFun_val_congr {g : Grid n} {X Y : Merge n} {b : Cut} {ε : ℝ≥0}
    (i : SetInterleaving ε (tree g X b) (tree g Y b)) {u u' : ℝ} (hu : u = u')
    (x : (tree g X b).obj u) (x' : (tree g X b).obj u') (hx : Fin.val x = Fin.val x') :
    Fin.val (i.toFun u x) = Fin.val (i.toFun u' x') := by
  subst hu
  obtain rfl : x = x' := Fin.ext hx
  rfl

private theorem tree_map_val_of_stage_eq (g : Grid n) (X : Merge n) (b : Cut) {s t : ℝ}
    (h : s ≤ t) (hst : stage g b s = stage g b t) (x : (tree g X b).obj s) :
    Fin.val ((tree g X b).map (homOfLE h) x) = Fin.val x :=
  congrArg Fin.val (advance_of_eq X hst x)

variable {g : Grid n} {X Y : Merge n} {b b' : Cut} {ε : ℝ≥0}

/-- `c` moves each time of `S` to a time where the stage for the cut `b` is the stage for `b'`. -/
private def Moves (g : Grid n) (b b' : Cut) (S : Finset ℝ) (c : ℝ) : Prop :=
  ∀ u ∈ S, stage g b' u = stage g b (u + c)

/-- The component at `t` of the transported first map, computed with the perturbation `c`. -/
private noncomputable def shiftFun (i : SetInterleaving ε (tree g X b) (tree g Y b)) (t c : ℝ)
    (h₀ : stage g b' t = stage g b (t + c))
    (h₁ : stage g b' (t + ε) = stage g b (t + ε + c)) (x : (tree g X b').obj t) :
    (tree g Y b').obj (t + ε) :=
  Fin.cast (congrArg (width Y)
      ((h₁.trans (congrArg (stage g b) (add_right_comm t (ε : ℝ) c))).symm))
    (i.toFun (t + c) (Fin.cast (congrArg (width X) h₀) x))

private theorem shiftFun_val (i : SetInterleaving ε (tree g X b) (tree g Y b)) (t c : ℝ)
    (h₀ : stage g b' t = stage g b (t + c))
    (h₁ : stage g b' (t + ε) = stage g b (t + ε + c)) (x : (tree g X b').obj t) :
    Fin.val (shiftFun i t c h₀ h₁ x) =
      Fin.val (i.toFun (t + c) (Fin.cast (congrArg (width X) h₀) x)) := rfl

private theorem shiftFun_indep_le (i : SetInterleaving ε (tree g X b) (tree g Y b)) (t : ℝ)
    {c c' : ℝ} (hc : c ≤ c') (h₀ : stage g b' t = stage g b (t + c))
    (h₁ : stage g b' (t + ε) = stage g b (t + ε + c))
    (h₀' : stage g b' t = stage g b (t + c'))
    (h₁' : stage g b' (t + ε) = stage g b (t + ε + c')) (x : (tree g X b').obj t) :
    Fin.val (shiftFun i t c h₀ h₁ x) = Fin.val (shiftFun i t c' h₀' h₁' x) := by
  have hle : t + c ≤ t + c' := by linarith
  have e₀ : Fin.val ((tree g X b).map (homOfLE hle) (Fin.cast (congrArg (width X) h₀) x)) =
      Fin.val (Fin.cast (congrArg (width X) h₀') x) :=
    tree_map_val_of_stage_eq g X b hle (h₀.symm.trans h₀') _
  have nat := congrArg Fin.val (i.toFun_naturality hle (Fin.cast (congrArg (width X) h₀) x))
  have hY : stage g b (t + c + ε) = stage g b (t + c' + ε) := by
    rw [add_right_comm t c, add_right_comm t c', ← h₁, ← h₁']
  rw [shiftFun_val, shiftFun_val]
  refine Eq.symm ((toFun_val_congr i rfl _ _ e₀).symm.trans (nat.trans ?_))
  exact tree_map_val_of_stage_eq g Y b _ hY _

private theorem shiftFun_indep (i : SetInterleaving ε (tree g X b) (tree g Y b)) (t : ℝ)
    {c c' : ℝ} (h₀ : stage g b' t = stage g b (t + c))
    (h₁ : stage g b' (t + ε) = stage g b (t + ε + c))
    (h₀' : stage g b' t = stage g b (t + c'))
    (h₁' : stage g b' (t + ε) = stage g b (t + ε + c')) (x : (tree g X b').obj t) :
    Fin.val (shiftFun i t c h₀ h₁ x) = Fin.val (shiftFun i t c' h₀' h₁' x) := by
  rcases le_total c c' with hc | hc
  · exact shiftFun_indep_le i t hc h₀ h₁ h₀' h₁' x
  · exact (shiftFun_indep_le i t hc h₀' h₁' h₀ h₁ x).symm

variable (H : ∀ S : Finset ℝ, ∃ c : ℝ, Moves g b b' S c)

/-- The transported first map, with the perturbation chosen for `t` and `t + ε`. -/
private noncomputable def moveFun (i : SetInterleaving ε (tree g X b) (tree g Y b)) (t : ℝ) :
    (tree g X b').obj t → (tree g Y b').obj (t + ε) :=
  shiftFun i t (H {t, t + ε}).choose
    ((H {t, t + ε}).choose_spec t (by simp))
    ((H {t, t + ε}).choose_spec (t + ε) (by simp))

private theorem moveFun_val (i : SetInterleaving ε (tree g X b) (tree g Y b)) (t c : ℝ)
    (h₀ : stage g b' t = stage g b (t + c))
    (h₁ : stage g b' (t + ε) = stage g b (t + ε + c)) (x : (tree g X b').obj t) :
    Fin.val (moveFun H i t x) =
      Fin.val (i.toFun (t + c) (Fin.cast (congrArg (width X) h₀) x)) :=
  shiftFun_indep i t _ _ h₀ h₁ x

private theorem moveFun_naturality (i : SetInterleaving ε (tree g X b) (tree g Y b))
    {s t : ℝ} (h : s ≤ t) (x : (tree g X b').obj s) :
    moveFun H i t ((tree g X b').map (homOfLE h) x) =
      (tree g Y b').map (homOfLE (add_le_add_left h _)) (moveFun H i s x) := by
  obtain ⟨c, hc⟩ := H {s, t, s + ε, t + ε}
  have hs := hc s (by simp)
  have ht := hc t (by simp)
  have hsε := hc (s + ε) (by simp)
  have htε := hc (t + ε) (by simp)
  have hle : s + c ≤ t + c := by linarith
  apply Fin.ext
  have e₀ : Fin.val (Fin.cast (congrArg (width X) ht) ((tree g X b').map (homOfLE h) x)) =
      Fin.val ((tree g X b).map (homOfLE hle) (Fin.cast (congrArg (width X) hs) x)) :=
    tree_map_val g X b' b h hle hs ht x _ rfl
  have nat := congrArg Fin.val (i.toFun_naturality hle (Fin.cast (congrArg (width X) hs) x))
  refine (moveFun_val H i t c ht htε _).trans ((toFun_val_congr i rfl _ _ e₀).trans
    (nat.trans ?_))
  refine tree_map_val g Y b b' _ _ ?_ ?_ _ _ (moveFun_val H i s c hs hsε x).symm
  · rw [hsε, add_right_comm]
  · rw [htε, add_right_comm]

private theorem moveFun_comp (i : SetInterleaving ε (tree g X b) (tree g Y b)) (t : ℝ)
    (x : (tree g X b').obj t) :
    moveFun H i.symm (t + ε) (moveFun H i t x) =
      (tree g X b').map (homOfLE (SetInterleaving.le_add_add t ε)) x := by
  obtain ⟨c, hc⟩ := H {t, t + ε, t + ε + ε}
  have h₀ := hc t (by simp)
  have h₁ := hc (t + ε) (by simp)
  have h₂ := hc (t + ε + ε) (by simp)
  apply Fin.ext
  have e₀ : Fin.val (Fin.cast (congrArg (width Y) h₁) (moveFun H i t x)) =
      Fin.val (i.toFun (t + c) (Fin.cast (congrArg (width X) h₀) x)) :=
    moveFun_val H i t c h₀ h₁ x
  have hu : t + ε + c = t + c + ε := add_right_comm _ _ _
  have inv := congrArg Fin.val (i.invFun_toFun (t + c) (Fin.cast (congrArg (width X) h₀) x))
  refine (moveFun_val H i.symm (t + ε) c h₁ h₂ _).trans ((toFun_val_congr i.symm hu _ _ e₀).trans
    (inv.trans ?_))
  refine tree_map_val g X b b' _ _ h₀.symm ?_ _ _ rfl
  rw [h₂]
  congr 1
  ring

/-- Transport of an interleaving of `b`-trees to `b'`-trees along perturbations of the times. -/
private noncomputable def transfer (i : SetInterleaving ε (tree g X b) (tree g Y b)) :
    SetInterleaving ε (tree g X b') (tree g Y b') :=
  SetInterleaving.ofPointwise (moveFun H i) (moveFun H i.symm)
    (moveFun_naturality H i) (moveFun_naturality H i.symm) (moveFun_comp H i)
    (moveFun_comp H i.symm)

omit H in
private theorem moves_closed_strict (g : Grid n) (S : Finset ℝ) :
    ∃ c : ℝ, Moves g .strict .closed S c := by
  obtain ⟨δ, hδ, hS⟩ := stage_window_finset g S
  exact ⟨δ, fun u hu => (hS δ hδ le_rfl u hu).1⟩

omit H in
private theorem moves_strict_closed (g : Grid n) (S : Finset ℝ) :
    ∃ c : ℝ, Moves g .closed .strict S c := by
  obtain ⟨δ, hδ, hS⟩ := stage_window_finset g S
  exact ⟨-δ, fun u hu => (hS δ hδ le_rfl u hu).2.trans (by rw [sub_eq_add_neg])⟩

omit H in
/-- At every radius, the strict trees of `X` and `Y` are interleaved exactly when the closed
trees are. -/
theorem treeAt_cut_iff (g : Grid n) (X Y : Merge n) (ε : ℝ≥0) :
    TreeAt g X Y .strict ε ↔ TreeAt g X Y .closed ε :=
  ⟨fun ⟨i⟩ => ⟨transfer (moves_closed_strict g) i⟩,
    fun ⟨i⟩ => ⟨transfer (moves_strict_closed g) i⟩⟩

end TDA.Reeb.Complexity
