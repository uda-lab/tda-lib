import TDA.Persistence.Morse.Optimal.Spokes
import TDA.Simplicial.Patch.Incidence
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Find

set_option autoImplicit false

open TDA.Simplicial

namespace TDA.Persistence.Morse.Optimal

variable {r c : ℕ}

private inductive PatchWalk (P : Patch.Ports r c) (j : Fin c)
    (a : Patch.PatchTri P j) : ℕ → Patch.PatchTri P j → Prop
  | nil : PatchWalk P j a 0 a
  | snoc {n : ℕ} {x y : Patch.PatchTri P j} :
      PatchWalk P j a n x → Patch.adjacent P j x y → PatchWalk P j a (n + 1) y

private theorem patchWalk_exists (P : Patch.Ports r c) (j : Fin c)
    (a t : Patch.PatchTri P j) : ∃ n, PatchWalk P j a n t := by
  induction Patch.connected P j a t with
  | refl => exact ⟨0, PatchWalk.nil⟩
  | tail hpath hstep ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, PatchWalk.snoc hn hstep⟩

private theorem patchWalk_snoc {P : Patch.Ports r c} {j : Fin c}
    {a t : Patch.PatchTri P j} {n : ℕ} (h : PatchWalk P j a (n + 1) t) :
    ∃ u, PatchWalk P j a n u ∧ Patch.adjacent P j u t := by
  cases h with
  | snoc hpath hstep => exact ⟨_, hpath, hstep⟩

private noncomputable def shortestDepth (P : Patch.Ports r c) (j : Fin c)
    (a t : Patch.PatchTri P j) : ℕ := by
  classical
  exact Nat.find (patchWalk_exists P j a t)

private theorem shortestDepth_zero_iff (P : Patch.Ports r c) (j : Fin c)
    (a t : Patch.PatchTri P j) : shortestDepth P j a t = 0 ↔ t = a := by
  classical
  constructor
  · intro hzero
    have hpath : PatchWalk P j a (shortestDepth P j a t) t :=
      Nat.find_spec (patchWalk_exists P j a t)
    rw [hzero] at hpath
    cases hpath with
    | nil => rfl
  · intro hta
    subst t
    have hle : shortestDepth P j a a ≤ 0 := by
      unfold shortestDepth
      exact Nat.find_min' (patchWalk_exists P j a a) PatchWalk.nil
    omega

private theorem private_other_coface_eq (P : Patch.Ports r c) (j : Fin c)
    (e : Patch.LocalEdge P j) {t u v : Patch.PatchTri P j}
    (ht : Patch.incident P (.inr (.inl ⟨j, e⟩)) (.inl ⟨j, t⟩))
    (hu : Patch.incident P (.inr (.inl ⟨j, e⟩)) (.inl ⟨j, u⟩))
    (hv : Patch.incident P (.inr (.inl ⟨j, e⟩)) (.inl ⟨j, v⟩))
    (hut : u ≠ t) (hvt : v ≠ t) : u = v := by
  obtain ⟨x, y, _, hstar⟩ := Patch.private_incident_iff P j e
  have hts := (hstar (.inl ⟨j, t⟩)).mp ht
  have hus := (hstar (.inl ⟨j, u⟩)).mp hu
  have hvs := (hstar (.inl ⟨j, v⟩)).mp hv
  rcases hts with htx | hty
  · have htx' : t = x := by simpa using htx
    rcases hus with hux | huy
    · have hux' : u = x := by simpa using hux
      have hbad : u = t := hux'.trans htx'.symm
      exact (hut hbad).elim
    · have huy' : u = y := by simpa using huy
      rcases hvs with hvx | hvy
      · have hvx' : v = x := by simpa using hvx
        have hbad : v = t := hvx'.trans htx'.symm
        exact (hvt hbad).elim
      · have hvy' : v = y := by simpa using hvy
        exact huy'.trans hvy'.symm
  · have hty' : t = y := by simpa using hty
    rcases hus with hux | huy
    · have hux' : u = x := by simpa using hux
      rcases hvs with hvx | hvy
      · have hvx' : v = x := by simpa using hvx
        exact hux'.trans hvx'.symm
      · have hvy' : v = y := by simpa using hvy
        have hbad : v = t := hvy'.trans hty'.symm
        exact (hvt hbad).elim
    · have huy' : u = y := by simpa using huy
      have hbad : u = t := huy'.trans hty'.symm
      exact (hut hbad).elim

/-- A depth from `a` in which every noninitial triangle has a private edge to a triangle
of strictly smaller depth. -/
structure Spread (P : Patch.Ports r c) (j : Fin c) (a : Patch.PatchTri P j) where
  depth : Patch.PatchTri P j → ℕ
  zero : ∀ t, depth t = 0 ↔ t = a
  parent : ∀ t, t ≠ a → ∃ e : Patch.LocalEdge P j,
    Patch.incident P (.inr (.inl ⟨j, e⟩)) (.inl ⟨j, t⟩) ∧
    ∀ u, Patch.incident P (.inr (.inl ⟨j, e⟩)) (.inl ⟨j, u⟩) →
      u ≠ t → depth u < depth t

private theorem private_coface_depth_lt (P : Patch.Ports r c) (j : Fin c)
    {a t : Patch.PatchTri P j} (s : Spread P j a) (e : Patch.LocalEdge P j)
    (hT : Patch.incident P (.inr (.inl ⟨j, e⟩)) (.inl ⟨j, t⟩))
    (hParent : ∀ u, Patch.incident P (.inr (.inl ⟨j, e⟩)) (.inl ⟨j, u⟩) →
      u ≠ t → s.depth u < s.depth t)
    (w : Patch.Tri P) (hw : Patch.incident P (.inr (.inl ⟨j, e⟩)) w)
    (hwne : w ≠ .inl ⟨j, t⟩) :
    ∃ u : Patch.PatchTri P j, w = .inl ⟨j, u⟩ ∧ s.depth u < s.depth t := by
  obtain ⟨x, y, hxy, hstar⟩ := Patch.private_incident_iff P j e
  have htStar := (hstar (.inl ⟨j, t⟩)).mp hT
  have hwStar := (hstar w).mp hw
  rcases htStar with htX | htY
  · have htX' : t = x := by simpa using htX
    rcases hwStar with hwX | hwY
    · have hwEq : w = .inl ⟨j, t⟩ := hwX.trans htX.symm
      exact False.elim (hwne hwEq)
    · have hyne : y ≠ t := by
        intro hy
        exact hxy (htX'.symm.trans hy.symm)
      have hyInc : Patch.incident P (.inr (.inl ⟨j, e⟩)) (.inl ⟨j, y⟩) :=
        (hstar (.inl ⟨j, y⟩)).2 (Or.inr rfl)
      exact ⟨y, hwY, hParent y hyInc hyne⟩
  · have htY' : t = y := by simpa using htY
    rcases hwStar with hwX | hwY
    · have hxne : x ≠ t := by
        intro hx
        exact hxy (hx.trans htY')
      have hxInc : Patch.incident P (.inr (.inl ⟨j, e⟩)) (.inl ⟨j, x⟩) :=
        (hstar (.inl ⟨j, x⟩)).2 (Or.inl rfl)
      exact ⟨x, hwX, hParent x hxInc hxne⟩
    · have hwEq : w = .inl ⟨j, t⟩ := hwY.trans htY.symm
      exact False.elim (hwne hwEq)

/-- Every triangle of a column patch is joined to `a` by a finite chain of shared private
edges, so shortest chain length gives a `Spread`. -/
theorem spread_exists (P : Patch.Ports r c) (j : Fin c) (a : Patch.PatchTri P j) :
    Nonempty (Spread P j a) := by
  classical
  let depth : Patch.PatchTri P j → ℕ := shortestDepth P j a
  refine ⟨{ depth := depth, zero := ?_, parent := ?_ }⟩
  · intro t
    exact shortestDepth_zero_iff P j a t
  · intro t hta
    cases hdepth : depth t with
    | zero =>
        exact False.elim (hta ((shortestDepth_zero_iff P j a t).1 hdepth))
    | succ k =>
        have hpath : PatchWalk P j a (k + 1) t := by
          have hspec : PatchWalk P j a (depth t) t :=
            Nat.find_spec (patchWalk_exists P j a t)
          simpa [hdepth] using hspec
        obtain ⟨u, hprefix, hadj⟩ := patchWalk_snoc hpath
        have huDepth : depth u ≤ k := by
          exact Nat.find_min' (patchWalk_exists P j a u) hprefix
        obtain ⟨hne, e, heU, heT⟩ := hadj
        refine ⟨e, heT, ?_⟩
        intro v hev hvne
        have hvEq : v = u :=
          (private_other_coface_eq (P := P) (j := j) (e := e) (t := t) (u := u) (v := v)
            heT heU hev hne hvne).symm
        rw [hvEq]
        omega

/-- Build a peeling order whose only unchosen triangles are the designated first triangles in
`skip`. A row edge starts each other column, and every other row hit is in an earlier phase. -/
theorem peel_of_phases (P : Patch.Ports r c) (phase : Fin c → ℕ)
    (first : (j : Fin c) → Patch.PatchTri P j) (skip : Finset (Fin c))
    (start : ∀ j, j ∉ skip → ∃ (i : Fin r) (h : Fin 3),
      Patch.incident P (.inl (i, h)) (.inl ⟨j, first j⟩) ∧
      ∀ u : Patch.Tri P, Patch.incident P (.inl (i, h)) u →
        u ≠ .inl ⟨j, first j⟩ →
        ∃ (k : Fin c) (t : Patch.PatchTri P k),
          u = .inl ⟨k, t⟩ ∧ phase k < phase j) :
    ∃ p : Peel (Patch.complex P), ∀ t : Patch.Tri P,
      p.chosen (Patch.triEquiv P t) = none ↔
        ∃ j ∈ skip, t = .inl ⟨j, first j⟩ := by
  classical
  let spreads : ∀ j : Fin c, Spread P j (first j) :=
    fun j => Classical.choice (spread_exists P j (first j))
  let startRow : ∀ j, j ∉ skip → Fin r := fun j hj => Classical.choose (start j hj)
  let startSide : ∀ j (hj : j ∉ skip), Fin 3 :=
    fun j hj => Classical.choose (Classical.choose_spec (start j hj))
  have startSpec (j : Fin c) (hj : j ∉ skip) :
      Patch.incident P (.inl (startRow j hj, startSide j hj)) (.inl ⟨j, first j⟩) ∧
      ∀ u : Patch.Tri P, Patch.incident P (.inl (startRow j hj, startSide j hj)) u →
        u ≠ .inl ⟨j, first j⟩ →
        ∃ (k : Fin c) (t : Patch.PatchTri P k),
          u = .inl ⟨k, t⟩ ∧ phase k < phase j :=
    Classical.choose_spec (Classical.choose_spec (start j hj))
  let parentEdge (j : Fin c) (t : Patch.PatchTri P j) (ht : t ≠ first j) :
      Patch.LocalEdge P j := Classical.choose ((spreads j).parent t ht)
  have parentSpec (j : Fin c) (t : Patch.PatchTri P j) (ht : t ≠ first j) :
      Patch.incident P (.inr (.inl ⟨j, parentEdge j t ht⟩)) (.inl ⟨j, t⟩) ∧
      ∀ u, Patch.incident P (.inr (.inl ⟨j, parentEdge j t ht⟩)) (.inl ⟨j, u⟩) →
        u ≠ t → (spreads j).depth u < (spreads j).depth t :=
    Classical.choose_spec ((spreads j).parent t ht)
  let depthTag : Patch.Tri P → ℕ
    | .inl ⟨j, t⟩ => (spreads j).depth t
    | .inr _ => 0
  let M : ℕ := Finset.univ.sup depthTag
  have depth_le (z : Patch.Tri P) : depthTag z ≤ M :=
    Finset.le_sup (Finset.mem_univ z)
  let timeTag : Patch.Tri P → ℕ
    | .inl ⟨j, t⟩ => phase j * (M + 1) + (spreads j).depth t
    | .inr _ => 0
  let chosenTag : Patch.Tri P → Option (Patch.Edge P)
    | .inr _ => some (.inr (.inr 0))
    | .inl ⟨j, t⟩ =>
        if ht : t = first j then
          if hj : j ∈ skip then none
          else some (.inl (startRow j hj, startSide j hj))
        else some (.inr (.inl ⟨j, parentEdge j t ht⟩))
  have tagInside (z : Patch.Tri P) (e : Patch.Edge P) (hz : chosenTag z = some e) :
      Patch.incident P e z := by
    cases z with
    | inr u =>
        cases u
        have he : e = .inr (.inr (0 : Fin 3)) := by simpa [chosenTag] using hz.symm
        subst e
        exact (Patch.pad_incident_iff P 0 (.inr ())).2 rfl
    | inl q =>
        rcases q with ⟨j, t⟩
        by_cases ht : t = first j
        · subst t
          by_cases hj : j ∈ skip
          · simp [chosenTag, hj] at hz
          · have he : e = .inl (startRow j hj, startSide j hj) := by
              simpa [chosenTag, hj] using hz.symm
            subst e
            exact (startSpec j hj).1
        · have he : e = .inr (.inl ⟨j, parentEdge j t ht⟩) := by
            simpa [chosenTag, ht] using hz.symm
          subst e
          exact (parentSpec j t ht).1
  have tagSkip (z : Patch.Tri P) :
      chosenTag z = none ↔ ∃ j ∈ skip, z = .inl ⟨j, first j⟩ := by
    cases z with
    | inr _ => simp [chosenTag]
    | inl q =>
        rcases q with ⟨j, t⟩
        by_cases ht : t = first j
        · subst t
          by_cases hj : j ∈ skip <;> simp [chosenTag, hj]
        · simp [chosenTag, ht]
  have phaseBlockLt {q q' d : ℕ} (hphase : q < q') (hd : d ≤ M) :
      q * (M + 1) + d < q' * (M + 1) := by
    have hstep : q * (M + 1) + d < (q + 1) * (M + 1) := by
      calc
        q * (M + 1) + d < q * (M + 1) + (M + 1) := by omega
        _ = (q + 1) * (M + 1) := by rw [Nat.add_mul, one_mul]
    exact Nat.lt_of_lt_of_le hstep
      (Nat.mul_le_mul_right (M + 1) (Nat.succ_le_of_lt hphase))
  have tagEarlier (z : Patch.Tri P) (e : Patch.Edge P) (hz : chosenTag z = some e)
      (w : Patch.Tri P) (hw : Patch.incident P e w) (hwz : w ≠ z) :
      timeTag w < timeTag z := by
    cases z with
    | inr u =>
        cases u
        have he : e = .inr (.inr (0 : Fin 3)) := by simpa [chosenTag] using hz.symm
        subst e
        have hwPad := (Patch.pad_incident_iff P 0 w).mp hw
        subst w
        exact False.elim (hwz rfl)
    | inl q =>
        rcases q with ⟨j, t⟩
        by_cases ht : t = first j
        · subst t
          by_cases hj : j ∈ skip
          · simp [chosenTag, hj] at hz
          · have he : e = .inl (startRow j hj, startSide j hj) := by
              simpa [chosenTag, hj] using hz.symm
            subst e
            obtain ⟨_, otherHits⟩ := startSpec j hj
            obtain ⟨k, u, hwu, hphase⟩ := otherHits w hw hwz
            have hblock : phase k * (M + 1) + (spreads k).depth u < phase j * (M + 1) :=
              phaseBlockLt hphase (depth_le (.inl ⟨k, u⟩))
            rw [hwu]
            change phase k * (M + 1) + (spreads k).depth u <
              phase j * (M + 1) + (spreads j).depth (first j)
            exact Nat.lt_of_lt_of_le hblock (Nat.le_add_right _ _)
        · have he : e = .inr (.inl ⟨j, parentEdge j t ht⟩) := by
            simpa [chosenTag, ht] using hz.symm
          subst e
          obtain ⟨u, hwu, hdepth⟩ :=
            private_coface_depth_lt P j (a := first j) (t := t) (spreads j)
              (parentEdge j t ht)
              (parentSpec j t ht).1 (parentSpec j t ht).2 w hw hwz
          rw [hwu]
          change phase j * (M + 1) + (spreads j).depth u <
            phase j * (M + 1) + (spreads j).depth t
          exact Nat.add_lt_add_left hdepth _
  let p : Peel (Patch.complex P) := {
    time f := timeTag ((Patch.triEquiv P).symm f)
    chosen f := Option.map (Patch.edgeEquiv P) (chosenTag ((Patch.triEquiv P).symm f))
    inside := by
      intro f e hf
      let z := (Patch.triEquiv P).symm f
      cases hz : chosenTag z with
      | none => simp [z, hz] at hf
      | some eTag =>
          have he : Patch.edgeEquiv P eTag = e := by simpa [z, hz] using hf
          have hinc := tagInside z eTag hz
          have hzEq : Patch.triEquiv P z = f := by
            dsimp [z]
            exact Equiv.apply_symm_apply _ f
          rw [← he, Patch.edgeEquiv_val, ← hzEq, Patch.triEquiv_val]
          exact hinc
    earlier := by
      intro f e hf g hinc hfg
      let z := (Patch.triEquiv P).symm f
      let w := (Patch.triEquiv P).symm g
      cases hz : chosenTag z with
      | none => simp [z, hz] at hf
      | some eTag =>
          have he : Patch.edgeEquiv P eTag = e := by simpa [z, hz] using hf
          have hzEq : Patch.triEquiv P z = f := by
            dsimp [z]
            exact Equiv.apply_symm_apply _ f
          have hwEq : Patch.triEquiv P w = g := by
            dsimp [w]
            exact Equiv.apply_symm_apply _ g
          have hincTag : Patch.incident P eTag w := by
            have hinc' := hinc
            rw [← he, ← hwEq, Patch.edgeEquiv_val, Patch.triEquiv_val] at hinc'
            exact hinc'
          have hwz : w ≠ z := by
            intro h
            apply hfg
            calc
              g = Patch.triEquiv P w := hwEq.symm
              _ = Patch.triEquiv P z := congrArg (Patch.triEquiv P) h
              _ = f := hzEq
          change timeTag w < timeTag z
          exact tagEarlier z eTag hz w hincTag hwz
  }
  refine ⟨p, ?_⟩
  intro t
  change Option.map (Patch.edgeEquiv P)
      (chosenTag ((Patch.triEquiv P).symm (Patch.triEquiv P t))) = none ↔
    ∃ j ∈ skip, t = .inl ⟨j, first j⟩
  rw [Equiv.symm_apply_apply]
  simpa using tagSkip t

end TDA.Persistence.Morse.Optimal
