import TDA.Persistence.ThresholdMatching.TreeGrowth

set_option autoImplicit false

namespace TDA.Persistence.ThresholdMatching

universe u v

private theorem updateBestAt_count_le {p q : ℕ} {κ : Type u}
    [LinearOrder κ] (C : CostTable p q κ) (reachedRight : Array Bool)
    (best : Array (Option (WithBot κ × (Fin p ⊕ Fin q))))
    (l : Fin p ⊕ Fin q) (r : Fin q ⊕ Fin p) :
    (updateBestAt C reachedRight best l r).2 ≤ 7 := by
  by_cases hseen : maskAt reachedRight (rightIndex r) = true
  · simp [updateBestAt, hseen]
  · cases hread : readEdgeCost C l r with
    | mk edgeCost edgeTicks =>
        have hreadle : edgeTicks ≤ 2 := by
          have h := readEdgeCost_count_le C l r
          simpa [hread] using h
        cases edgeCost with
        | none =>
            simp [updateBestAt, hseen, hread]
            omega
        | some cost =>
            cases hbest : bestArrayAt best r with
            | none =>
                simp [updateBestAt, hseen, hread, hbest]
                omega
            | some old =>
                rcases old with ⟨oldCost, oldLeft⟩
                by_cases hlt : cost < oldCost
                · simp [updateBestAt, hseen, hread, hbest, hlt]
                  omega
                · simp [updateBestAt, hseen, hread, hbest, hlt]
                  omega

private theorem updateBestForLeft_count_le {p q : ℕ} {κ : Type u}
    [LinearOrder κ] (C : CostTable p q κ) (reachedRight : Array Bool)
    (best : Array (Option (WithBot κ × (Fin p ⊕ Fin q))))
    (l : Fin p ⊕ Fin q) (rights : List (Fin q ⊕ Fin p)) :
    (updateBestForLeft C reachedRight best l rights).2 ≤ 7 * rights.length := by
  induction rights generalizing best with
  | nil => simp [updateBestForLeft]
  | cons r rs ih =>
      change (updateBestForLeft C reachedRight
        (updateBestAt C reachedRight best l r).1 l rs).2 +
          (updateBestAt C reachedRight best l r).2 ≤
        7 * (rs.length + 1)
      have htail := ih (best := (updateBestAt C reachedRight best l r).1)
      have hhead := updateBestAt_count_le C reachedRight best l r
      omega
private theorem initializeGrowthTree_count_le {p q : ℕ} {κ : Type u}
    [LinearOrder κ] (C : CostTable p q κ)
    (root : Fin p ⊕ Fin q) (matching : MatchingState p q) :
    (initializeGrowthTree C root matching).2 ≤ 11 * (p + q) + 1 := by
  have hbest := updateBestForLeft_count_le C
    (Array.replicate (p + q) false)
    (Array.replicate (p + q) none) root (rightVertices p q)
  have hroots : (rightVertices p q).length = p + q := rightVertices_length p q
  have hroot :
      (@writeBool κ (Array.replicate (p + q) false)
        (leftIndex root) true).2 = 1 := by rfl
  simp only [initializeGrowthTree]
  rw [hroot]
  omega
private theorem scanBest_count_le {p q : ℕ} {κ : Type u}
    [LinearOrder κ] (reachedRight : Array Bool)
    (best : Array (Option (WithBot κ × (Fin p ⊕ Fin q))))
    (rights : List (Fin q ⊕ Fin p)) :
    ∀ selected, (scanBest reachedRight best rights selected).2 ≤ 4 * rights.length := by
  induction rights with
  | nil => intro selected; simp [scanBest]
  | cons r rs ih =>
      intro selected
      by_cases hseen : maskAt reachedRight (rightIndex r) = true
      · have htail := ih selected
        simp [scanBest, hseen, List.length_cons]
        omega
      · cases hbest : bestArrayAt best r with
        | none =>
            have htail := ih selected
            simp [scanBest, hseen, hbest, List.length_cons]
            omega
        | some entry =>
            by_cases hselected : selected.isSome
            · have htail := ih (betterEntry selected (some (r, entry)))
              simp [scanBest, hseen, hbest, hselected, List.length_cons]
              omega
            · have htail := ih (betterEntry selected (some (r, entry)))
              simp [scanBest, hseen, hbest, hselected, List.length_cons]
              omega
private theorem reversePath_count {p q : ℕ} {κ : Type u}
    (path reversed : List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p))) :
    (@reversePath p q κ path reversed).2 = path.length := by
  induction path generalizing reversed with
  | nil => rfl
  | cons edge path ih =>
      simp only [reversePath, List.length_cons]
      rw [ih]
private theorem flipPath_count_le {p q : ℕ} {κ : Type u}
    (path : List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p))):
    ∀ matching, (@flipPath p q κ path matching).2 ≤ 4 * path.length := by
  induction path with
  | nil => intro matching; simp [flipPath]
  | cons edge rest ih =>
      intro matching
      cases rest with
      | nil => simp [flipPath]
      | cons nextEdge tail =>
          have htail := ih (transferPair matching edge.1 nextEdge.1 edge.2)
          change (@flipPath p q κ (nextEdge :: tail)
            (transferPair matching edge.1 nextEdge.1 edge.2)).2 + 4 ≤
            4 * (tail.length + 2)
          have htail' :
              (@flipPath p q κ (nextEdge :: tail)
                (transferPair matching edge.1 nextEdge.1 edge.2)).2 ≤
                4 * (tail.length + 1) := by
            simpa using htail
          omega
private theorem growSteps_count_le {p q : ℕ} {κ : Type u}
    [LinearOrder κ] (C : CostTable p q κ) (threshold : Option κ)
    (rights : List (Fin q ⊕ Fin p)) (hrights : rights.length = p + q) :
    ∀ fuel depth (tree : GrowthState p q κ),
      depth + fuel = p + q →
      tree.pathLeft.size = p + q →
      (∀ l, (pathAt tree l).length ≤ depth) →
      (growSteps C threshold rights fuel tree).2 ≤
        fuel * (12 * (p + q) + 10) := by
  intro fuel
  induction fuel with
  | zero =>
      intro depth tree hsum _ _
      simp [growSteps, tickM_snd_pure]
  | succ fuel ih =>
      intro depth tree hsum hsize hpaths
      have hscanBound := scanBest_count_le tree.reachedRight tree.best rights none
      cases hscan : (scanBest tree.reachedRight tree.best rights none).1 with
      | none =>
          simp [growSteps, hscan, tickM_snd_bind, tickM_snd_pure,
            tickM_fst_bind, tickM_fst_pure, tick]
          rw [hrights] at hscanBound
          rw [Nat.succ_mul]
          omega
      | some selected =>
          rcases selected with ⟨r, cost, l⟩
          cases threshold with
          | none =>
              cases hm : (tree.matching.right[rightIndex r]?).getD none with
              | none =>
                  let pathInput := (l, r) :: pathAt tree l
                  let pathForward := (@reversePath p q κ pathInput []).1.down
                  have hinput : pathInput.length ≤ depth + 1 := by
                    dsimp [pathInput]
                    simpa only [List.length_cons] using Nat.succ_le_succ (hpaths l)
                  have hforward : pathForward = pathInput.reverse := by
                    simpa [pathForward] using
                      (reversePath_value (p := p) (q := q) (κ := κ)
                        pathInput ([] : List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p))))
                  have hforwardLen : pathForward.length ≤ depth + 1 := by
                    rw [hforward]
                    simpa using hinput
                  have hflip :
                      (@flipPath p q κ pathForward tree.matching).2 ≤
                        4 * (depth + 1) := by
                    calc
                      _ ≤ 4 * pathForward.length :=
                        flipPath_count_le pathForward tree.matching
                      _ ≤ 4 * (depth + 1) := Nat.mul_le_mul_left 4 hforwardLen
                  have hflipExact :
                      (@flipPath p q κ
                        ((@reversePath p q κ pathInput []).1.down)
                        tree.matching).2 ≤ 4 * (depth + 1) := by
                    simpa [pathForward] using hflip
                  have hdepth : depth + 1 ≤ p + q := by omega
                  have hflipBound :
                      (@flipPath p q κ
                        ((@reversePath p q κ pathInput []).1.down)
                        tree.matching).2 ≤ 4 * (p + q) := by
                    exact le_trans hflipExact (Nat.mul_le_mul_left 4 hdepth)
                  have hpathBound : pathInput.length ≤ p + q :=
                    le_trans hinput hdepth
                  have hflipBound' :
                      (@flipPath p q κ
                        ((@reversePath p q κ
                          ((l, r) :: ((tree.pathLeft[leftIndex l]?).getD [])) []).1.down)
                        tree.matching).2 ≤ 4 * (p + q) := by
                    simpa [pathInput, pathAt] using hflipBound
                  have hpathBound' :
                      ((l, r) :: ((tree.pathLeft[leftIndex l]?).getD [])).length ≤ p + q := by
                    simpa [pathInput, pathAt] using hpathBound
                  have hcount : (growSteps C none rights (fuel + 1) tree).2 =
                      4 + (scanBest tree.reachedRight tree.best rights none).2 +
                        ((l, r) :: ((tree.pathLeft[leftIndex l]?).getD [])).length +
                          (@flipPath p q κ
                            ((@reversePath p q κ
                              ((l, r) :: ((tree.pathLeft[leftIndex l]?).getD [])) []).1.down)
                            tree.matching).2 := by
                    simp [growSteps, hscan, hm, tickM_snd_bind, tickM_snd_pure,
                      tickM_fst_bind, tickM_fst_pure, pathAt,
                      writeBool_count, readRightMate_count, readLeftPath_count,
                      writeBool_value, readRightMate_value, readLeftPath_value,
                      ULift.down_up, reversePath_count, tick] <;> omega
                  rw [hrights] at hscanBound
                  rw [hcount]
                  rw [Nat.succ_mul]
                  clear hflip hflipExact hflipBound hforward hforwardLen hpathBound hinput
                  omega
              | some l' =>
                  let tree' : GrowthState p q κ :=
                    { tree with
                      reachedLeft := tree.reachedLeft.set! (leftIndex l') true
                      reachedRight := tree.reachedRight.set! (rightIndex r) true
                      pathLeft := tree.pathLeft.set! (leftIndex l')
                        ((l, r) :: pathAt tree l)
                      best := (updateBestForLeft C
                        (tree.reachedRight.set! (rightIndex r) true)
                        tree.best l' rights).1 }
                  have hsize' : tree'.pathLeft.size = p + q := by
                    simp [tree', hsize]
                  have hpaths' : ∀ x, (pathAt tree' x).length ≤ depth + 1 := by
                    intro x
                    by_cases hx : x = l'
                    · subst x
                      have hsame :
                          pathAt tree' l' = (l, r) :: pathAt tree l := by
                        dsimp [tree']
                        exact pathAt_set_same tree l' hsize _
                      rw [hsame]
                      simpa only [List.length_cons] using Nat.succ_le_succ (hpaths l)
                    · have hsame : pathAt tree' x = pathAt tree x := by
                        dsimp [tree']
                        exact pathAt_set_ne tree l' x (Ne.symm hx) _
                      rw [hsame]
                      exact le_trans (hpaths x) (Nat.le_add_right depth 1)
                  have hsum' : (depth + 1) + fuel = p + q := by omega
                  have hrec := ih (depth + 1) tree' hsum' hsize' hpaths'
                  have hbestCount := updateBestForLeft_count_le C
                    ((writeBool (κ := κ) tree.reachedRight (rightIndex r) true).1.down)
                    tree.best l' rights
                  have hcount : (growSteps C none rights (fuel + 1) tree).2 =
                      6 + (scanBest tree.reachedRight tree.best rights none).2 +
                        (updateBestForLeft C
                          ((writeBool (κ := κ) tree.reachedRight (rightIndex r) true).1.down)
                          tree.best l' rights).2 +
                        (growSteps C none rights fuel tree').2 := by
                    simp [growSteps, hscan, hm, tickM_snd_bind, tickM_snd_pure,
                      tickM_fst_bind, tickM_fst_pure, pathAt,
                      readRightMate_count, readLeftPath_count, writeBool_count,
                      writeLeftPath_count, writeBool_value, readRightMate_value,
                      readLeftPath_value, writeLeftPath_value, ULift.down_up, tree', tick] <;> omega
                  rw [hrights] at hscanBound hbestCount
                  rw [hcount]
                  rw [Nat.succ_mul]
                  omega
          | some t =>
              cases hcmp : decide ((t : WithBot κ) < cost) with
              | true =>
                  simp [growSteps, hscan, hcmp, tickM_snd_bind, tickM_snd_pure,
                    tickM_fst_bind, tickM_fst_pure, tick]
                  rw [hrights] at hscanBound
                  rw [Nat.succ_mul]
                  omega
              | false =>
                  cases hm : (tree.matching.right[rightIndex r]?).getD none with
                  | none =>
                      let pathInput := (l, r) :: pathAt tree l
                      let pathForward := (@reversePath p q κ pathInput []).1.down
                      have hinput : pathInput.length ≤ depth + 1 := by
                        dsimp [pathInput]
                        simpa only [List.length_cons] using Nat.succ_le_succ (hpaths l)
                      have hforward : pathForward = pathInput.reverse := by
                        simpa [pathForward] using
                          (reversePath_value (p := p) (q := q) (κ := κ)
                            pathInput ([] : List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p))))
                      have hforwardLen : pathForward.length ≤ depth + 1 := by
                        rw [hforward]
                        simpa using hinput
                      have hflip :
                          (@flipPath p q κ pathForward tree.matching).2 ≤
                            4 * (depth + 1) := by
                        calc
                          _ ≤ 4 * pathForward.length :=
                            flipPath_count_le pathForward tree.matching
                          _ ≤ 4 * (depth + 1) := Nat.mul_le_mul_left 4 hforwardLen
                      have hflipExact :
                          (@flipPath p q κ
                            ((@reversePath p q κ pathInput []).1.down)
                            tree.matching).2 ≤ 4 * (depth + 1) := by
                        simpa [pathForward] using hflip
                      have hdepth : depth + 1 ≤ p + q := by omega
                      have hflipBound :
                          (@flipPath p q κ
                            ((@reversePath p q κ pathInput []).1.down)
                            tree.matching).2 ≤ 4 * (p + q) := by
                        exact le_trans hflipExact (Nat.mul_le_mul_left 4 hdepth)
                      have hpathBound : pathInput.length ≤ p + q :=
                        le_trans hinput hdepth
                      have hflipBound' :
                          (@flipPath p q κ
                            ((@reversePath p q κ
                              ((l, r) :: ((tree.pathLeft[leftIndex l]?).getD [])) []).1.down)
                            tree.matching).2 ≤ 4 * (p + q) := by
                        simpa [pathInput, pathAt] using hflipBound
                      have hpathBound' :
                          ((l, r) :: ((tree.pathLeft[leftIndex l]?).getD [])).length ≤ p + q := by
                        simpa [pathInput, pathAt] using hpathBound
                      have hcount : (growSteps C (some t) rights (fuel + 1) tree).2 =
                          5 + (scanBest tree.reachedRight tree.best rights none).2 +
                            ((l, r) :: ((tree.pathLeft[leftIndex l]?).getD [])).length +
                              (@flipPath p q κ
                                ((@reversePath p q κ
                                  ((l, r) :: ((tree.pathLeft[leftIndex l]?).getD [])) []).1.down)
                                tree.matching).2 := by
                        simp [growSteps, hscan, hcmp, hm, tickM_snd_bind, tickM_snd_pure,
                          tickM_fst_bind, tickM_fst_pure, pathAt,
                          readRightMate_count, readLeftPath_count, writeBool_count,
                          writeBool_value, readRightMate_value, readLeftPath_value,
                          ULift.down_up, reversePath_count, tick] <;> omega
                      rw [hrights] at hscanBound
                      rw [hcount]
                      rw [Nat.succ_mul]
                      clear hflip hflipExact hflipBound hforward hforwardLen hpathBound hinput
                      omega
                  | some l' =>
                      let tree' : GrowthState p q κ :=
                        { tree with
                          reachedLeft := tree.reachedLeft.set! (leftIndex l') true
                          reachedRight := tree.reachedRight.set! (rightIndex r) true
                          pathLeft := tree.pathLeft.set! (leftIndex l')
                            ((l, r) :: pathAt tree l)
                          best := (updateBestForLeft C
                            (tree.reachedRight.set! (rightIndex r) true)
                            tree.best l' rights).1 }
                      have hsize' : tree'.pathLeft.size = p + q := by
                        simp [tree', hsize]
                      have hpaths' : ∀ x, (pathAt tree' x).length ≤ depth + 1 := by
                        intro x
                        by_cases hx : x = l'
                        · subst x
                          have hsame :
                              pathAt tree' l' = (l, r) :: pathAt tree l := by
                            dsimp [tree']
                            exact pathAt_set_same tree l' hsize _
                          rw [hsame]
                          simpa only [List.length_cons] using Nat.succ_le_succ (hpaths l)
                        · have hsame : pathAt tree' x = pathAt tree x := by
                            dsimp [tree']
                            exact pathAt_set_ne tree l' x (Ne.symm hx) _
                          rw [hsame]
                          exact le_trans (hpaths x) (Nat.le_add_right depth 1)
                      have hsum' : (depth + 1) + fuel = p + q := by omega
                      have hrec := ih (depth + 1) tree' hsum' hsize' hpaths'
                      have hbestCount := updateBestForLeft_count_le C
                        ((writeBool (κ := κ) tree.reachedRight (rightIndex r) true).1.down)
                        tree.best l' rights
                      have hcount : (growSteps C (some t) rights (fuel + 1) tree).2 =
                          7 + (scanBest tree.reachedRight tree.best rights none).2 +
                            (updateBestForLeft C
                              ((writeBool (κ := κ) tree.reachedRight (rightIndex r) true).1.down)
                              tree.best l' rights).2 +
                            (growSteps C (some t) rights fuel tree').2 := by
                        simp [growSteps, hscan, hcmp, hm, tickM_snd_bind, tickM_snd_pure,
                          tickM_fst_bind, tickM_fst_pure, pathAt,
                          readRightMate_count, readLeftPath_count, writeBool_count,
                          writeLeftPath_count, writeBool_value, readRightMate_value,
                          readLeftPath_value, writeLeftPath_value, ULift.down_up, tree', tick]
                        <;> omega
                      rw [hrights] at hscanBound hbestCount
                      rw [hcount]
                      rw [Nat.succ_mul]
                      omega

private theorem tickN_count {κ : Type u} :
    ∀ n, (tickN (κ := κ) n).2 = n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp [tickN, tickM_snd_bind, tickM_snd_pure, tick, ih] <;> omega

private theorem matchingValueLoop_count_le {p q : ℕ} {κ : Type u}
    [LinearOrder κ] (C : CostTable p q κ) (matching : MatchingState p q) :
    ∀ vertices current,
      (matchingValueLoop C matching vertices current).2 ≤ 5 * vertices.length := by
  intro vertices
  induction vertices with
  | nil => intro current; simp [matchingValueLoop]
  | cons l rest ih =>
      intro current
      cases hpartner : (matching.left[leftIndex l]?).getD none with
      | none =>
          have htail := ih current
          simp [matchingValueLoop, hpartner]
          omega
      | some r =>
          cases hread : readEdgeCost C l r with
          | mk edgeCost edgeTicks =>
              have hreadle : edgeTicks ≤ 2 := by
                have h := readEdgeCost_count_le C l r
                simpa [hread] using h
              cases edgeCost with
              | none =>
                  have htail := ih current
                  simp [matchingValueLoop, hpartner, hread]
                  omega
              | some cost =>
                  cases cost with
                  | bot =>
                      have htail := ih current
                      simp [matchingValueLoop, hpartner, hread]
                      omega
                  | coe value =>
                      cases current with
                      | none =>
                          have htail := ih (mergeValue none (some value))
                          simp [matchingValueLoop, hpartner, hread, mergeValue] at htail ⊢
                          omega
                      | some old =>
                          have htail := ih (mergeValue (some old) (some value))
                          simp [matchingValueLoop, hpartner, hread, mergeValue] at htail ⊢
                          omega

private theorem matchingValue_count_le {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [Zero κ] (C : CostTable p q κ)
    (vertices : List (Fin p ⊕ Fin q)) (matching : MatchingState p q) :
    (matchingValue C vertices matching).2 ≤ 5 * vertices.length := by
  have hloop := matchingValueLoop_count_le C matching vertices none
  simpa [matchingValue, tickM_snd_bind, tickM_snd_pure] using hloop

private theorem growRoot_count_le {p q : ℕ} {κ : Type u}
    [LinearOrder κ] (C : CostTable p q κ) (threshold : Option κ)
    (rights : List (Fin q ⊕ Fin p)) (hrights : rights.length = p + q)
    (root : Fin p ⊕ Fin q) (matching : MatchingState p q) :
    (growRoot C threshold rights root matching).2 ≤
      12 * (p + q) ^ 2 + 21 * (p + q) + 1 := by
  have hinit := initializeGrowthTree_count_le C root matching
  have hpath := initializeGrowthTree_pathBound C root matching
  have hsteps := growSteps_count_le C threshold rights hrights (p + q) 0
    (initializeGrowthTree C root matching).1 (by omega) hpath.1
    (by intro l; have h := hpath.2 l; omega)
  have hcount : (growRoot C threshold rights root matching).2 =
      (initializeGrowthTree C root matching).2 +
        (growSteps C threshold rights (p + q)
          (initializeGrowthTree C root matching).1).2 := by
    simp [growRoot, tickM_snd_bind]
  have hprod : (p + q) * (12 * (p + q)) =
      12 * ((p + q) * (p + q)) := by
    calc
      (p + q) * (12 * (p + q)) = ((p + q) * 12) * (p + q) := by
        rw [← Nat.mul_assoc]
      _ = (12 * (p + q)) * (p + q) := by
        rw [Nat.mul_comm (p + q) 12]
      _ = 12 * ((p + q) * (p + q)) := Nat.mul_assoc 12 (p + q) (p + q)
  have hproduct :
      (p + q) * (12 * (p + q) + 10) =
        12 * (p + q) ^ 2 + 10 * (p + q) := by
    rw [Nat.mul_add]
    rw [hprod, Nat.mul_comm (p + q) 10, pow_two]
  rw [hcount]
  calc
    _ ≤ 11 * (p + q) + 1 + (p + q) * (12 * (p + q) + 10) :=
      Nat.add_le_add hinit hsteps
    _ = 12 * (p + q) ^ 2 + 21 * (p + q) + 1 := by rw [hproduct]; omega

private theorem augmentAll_count_le {p q : ℕ} {κ : Type u}
    [LinearOrder κ] (C : CostTable p q κ) (threshold : Option κ)
    (lefts : List (Fin p ⊕ Fin q)) (rights : List (Fin q ⊕ Fin p))
    (hrights : rights.length = p + q) :
    ∀ roots matching,
      (augmentAll C threshold lefts rights roots matching).2 ≤
        roots.length * (12 * (p + q) ^ 2 + 21 * (p + q) + 3) := by
  intro roots
  induction roots with
  | nil => intro matching; simp [augmentAll, tickM_snd_pure]
  | cons root roots ih =>
      intro matching
      cases hpartner : (matching.left[leftIndex root]?).getD none with
      | some r =>
          have htail := ih matching
          simp only [augmentAll, tickM_snd_bind, tickM_snd_pure, tick,
            readLeftPartner_count, readLeftPartner_value, hpartner,
            List.length_cons]
          rw [Nat.succ_mul]
          omega
      | none =>
          have hroot := growRoot_count_le C threshold rights hrights root matching
          have hbudget : 2 + (growRoot C threshold rights root matching).2 ≤
              12 * (p + q) ^ 2 + 21 * (p + q) + 3 := by omega
          cases htree : (growRoot C threshold rights root matching).1.down with
          | augmented matching' =>
              have htail := ih matching'
              simp only [augmentAll, tickM_snd_bind, tickM_snd_pure, tick,
                readLeftPartner_count, readLeftPartner_value, hpartner, htree,
                List.length_cons]
              rw [Nat.succ_mul]
              omega
          | hall certificate =>
              simp only [augmentAll, tickM_snd_bind, tickM_snd_pure, tick,
                readLeftPartner_count, readLeftPartner_value, hpartner, htree,
                List.length_cons]
              rw [Nat.succ_mul]
              omega
          | stalled matching' =>
              simp only [augmentAll, tickM_snd_bind, tickM_snd_pure, tick,
                readLeftPartner_count, readLeftPartner_value, hpartner, htree,
                List.length_cons]
              rw [Nat.succ_mul]
              omega

private theorem runTreeGrowthM_count_le {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [Zero κ] (C : CostTable p q κ)
    (threshold : Option κ) :
    (treeGrowthCounted C threshold).2 ≤ 64 * (p + q + 1) ^ 3 := by
  let size := p + q
  let lefts := leftVertices p q
  let rights := rightVertices p q
  let initial : MatchingState p q :=
    ⟨Array.replicate size none, Array.replicate size none⟩
  let completion :=
    (augmentAll C threshold lefts rights lefts initial).1.down
  let matching := match completion with
    | .finished m => m
    | .hall m _ => m
    | .stalled m => m
  have hleftLength : lefts.length = size := by
    simp [lefts, size, leftVertices]
  have hrightLength : rights.length = size := by
    simpa [rights, size] using rightVertices_length p q
  have hrunCount : (treeGrowthCounted C threshold).2 =
      4 * size + (augmentAll C threshold lefts rights lefts initial).2 +
        (matchingValue C lefts matching).2 := by
    simp only [treeGrowthCounted, tickN_count, tickM_snd_bind, tickM_snd_pure]
    dsimp only [size, lefts, rights, initial, completion, matching]
    have hfour : 4 * (p + q) = p + p + p + p + q + q + q + q := by omega
    rw [hfour]
    simp only [Nat.add_zero]
    ac_rfl
  have haugment := augmentAll_count_le C threshold lefts rights hrightLength
    lefts initial
  have haugment' :
      (augmentAll C threshold lefts rights lefts initial).2 ≤
        size * (12 * size ^ 2 + 21 * size + 3) := by
    change (augmentAll C threshold lefts rights lefts initial).2 ≤
      lefts.length * (12 * size ^ 2 + 21 * size + 3) at haugment
    rw [hleftLength] at haugment
    simpa [size] using haugment
  have hvalue := matchingValue_count_le C lefts matching
  have hn : 1 ≤ size + 1 := by omega
  have hsize : size ≤ size + 1 := by omega
  have hsizeSquare : size * size ≤ (size + 1) * (size + 1) :=
    Nat.mul_le_mul hsize hsize
  have hbaseSquare : 1 ≤ (size + 1) * (size + 1) :=
    Nat.mul_le_mul hn hn
  have hnextSquare : size + 1 ≤ (size + 1) * (size + 1) := by
    calc
      size + 1 = (size + 1) * 1 := by simp
      _ ≤ (size + 1) * (size + 1) := Nat.mul_le_mul_left (size + 1) hn
  have hterm₁ : 12 * size ^ 2 ≤ 12 * ((size + 1) * (size + 1)) := by
    simpa [pow_two] using Nat.mul_le_mul_left 12 hsizeSquare
  have hterm₂ : 21 * size ≤ 21 * ((size + 1) * (size + 1)) :=
    Nat.mul_le_mul_left 21 (hsize.trans hnextSquare)
  have hterm₃ : 3 ≤ 3 * ((size + 1) * (size + 1)) :=
    Nat.mul_le_mul_left 3 hbaseSquare
  have hperRoot : 12 * size ^ 2 + 21 * size + 3 ≤
      36 * ((size + 1) * (size + 1)) := by
    have hsum := Nat.add_le_add hterm₁ (Nat.add_le_add hterm₂ hterm₃)
    simp only [pow_two] at hsum ⊢
    omega
  have haugmentCubic :
      size * (12 * size ^ 2 + 21 * size + 3) ≤
        36 * ((size + 1) * ((size + 1) * (size + 1))) := by
    calc
      _ ≤ (size + 1) * (36 * ((size + 1) * (size + 1))) :=
        Nat.mul_le_mul hsize hperRoot
      _ = 36 * ((size + 1) * ((size + 1) * (size + 1))) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (size + 1) 36, Nat.mul_assoc]
  have hsizeCube : size ≤
      (size + 1) * ((size + 1) * (size + 1)) := by
    have hnextCube : (size + 1) * (size + 1) ≤
        (size + 1) * ((size + 1) * (size + 1)) :=
      Nat.mul_le_mul_left (size + 1) hnextSquare
    exact hsize.trans (hnextSquare.trans hnextCube)
  have hextra : 4 * size + (matchingValue C lefts matching).2 ≤
      9 * ((size + 1) * ((size + 1) * (size + 1))) := by
    have hfour := Nat.mul_le_mul_left 4 hsizeCube
    have hfive := Nat.mul_le_mul_left 5 hsizeCube
    omega
  have hsum :
      4 * size + (augmentAll C threshold lefts rights lefts initial).2 +
          (matchingValue C lefts matching).2 ≤
        36 * ((size + 1) * ((size + 1) * (size + 1))) +
          9 * ((size + 1) * ((size + 1) * (size + 1))) := by
    have hnonnegative : 0 ≤ (augmentAll C threshold lefts rights lefts initial).2 :=
      Nat.zero_le _
    omega
  have hbound :
      36 * ((size + 1) * ((size + 1) * (size + 1))) +
          9 * ((size + 1) * ((size + 1) * (size + 1))) ≤
        64 * ((size + 1) * ((size + 1) * (size + 1))) := by omega
  rw [hrunCount]
  have hfinal := hsum.trans hbound
  simpa [size, pow_succ, pow_two, Nat.mul_assoc] using hfinal

/-- The counter returned by tree growth is at most `64 * (p + q + 1)^3`. -/
theorem treeGrowthCounted_count_le {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [Zero κ] (C : CostTable p q κ) (threshold : Option κ) :
    (treeGrowthCounted C threshold).2 ≤ 64 * (p + q + 1) ^ 3 := by
  exact runTreeGrowthM_count_le C threshold

end TDA.Persistence.ThresholdMatching
