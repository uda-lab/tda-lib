import TDA.Persistence.IntegerBottleneckCorrectness
import TDA.Persistence.DiagramBottleneckScaling
import Mathlib.Data.Rat.Cast.Order

set_option autoImplicit false

/-! Exact bottleneck search for finite rational diagrams. -/

namespace TDA.Persistence.RationalBottleneck

open TDA.Persistence
open scoped ENNReal

/-- A rational persistence diagram, with repeated bars kept as separate list entries. -/
structure RationalDiagram where
  finiteBars : List (ℚ × ℚ)
  essentialBirths : List ℚ

/-- Finite bar occurrences after removing diagonal points. -/
def RationalDiagram.offDiagonalBars (D : RationalDiagram) : List (ℚ × ℚ) :=
  D.finiteBars.filter fun p => p.1 ≠ p.2

private def RationalDiagram.offDiagonalBarPositions (D : RationalDiagram) :
    List (Fin D.finiteBars.length) :=
  (List.finRange D.finiteBars.length).filter fun i =>
    decide ((D.finiteBars.get i).1 ≠ (D.finiteBars.get i).2)

private theorem RationalDiagram.offDiagonalBarPositions_map_get (D : RationalDiagram) :
    D.offDiagonalBarPositions.map D.finiteBars.get = D.offDiagonalBars := by
  have hbase : (List.finRange D.finiteBars.length).map D.finiteBars.get = D.finiteBars := by
    rw [← List.ofFn_eq_map]
    simp
  calc
    D.offDiagonalBarPositions.map D.finiteBars.get =
        ((List.finRange D.finiteBars.length).map D.finiteBars.get).filter
          (fun p => decide (p.1 ≠ p.2)) := by
      simpa only [RationalDiagram.offDiagonalBarPositions, Function.comp_def] using
        (List.filter_map (f := D.finiteBars.get)
          (p := fun p => decide (p.1 ≠ p.2))
          (l := List.finRange D.finiteBars.length)).symm
    _ = D.offDiagonalBars := by
      rw [hbase, RationalDiagram.offDiagonalBars]

private theorem RationalDiagram.offDiagonalBarPositions_length (D : RationalDiagram) :
    D.offDiagonalBarPositions.length = D.offDiagonalBars.length := by
  have h := congrArg List.length (D.offDiagonalBarPositions_map_get)
  simpa using h

/-- The position in the input `finiteBars` list of an off-diagonal occurrence. -/
def RationalDiagram.offDiagonalBarPosition (D : RationalDiagram)
    (i : Fin D.offDiagonalBars.length) : Fin D.finiteBars.length :=
  D.offDiagonalBarPositions.get
    ⟨i.val, by rw [D.offDiagonalBarPositions_length]; exact i.isLt⟩

/-- The accessor preserves the bar at each filtered occurrence position. -/
theorem RationalDiagram.offDiagonalBarPosition_get (D : RationalDiagram)
    (i : Fin D.offDiagonalBars.length) :
    D.finiteBars.get (D.offDiagonalBarPosition i) = D.offDiagonalBars.get i := by
  have hiPositions : i.val < D.offDiagonalBarPositions.length := by
    rw [D.offDiagonalBarPositions_length]
    exact i.isLt
  have h := congrArg (fun xs : List (ℚ × ℚ) => xs[i.val]?)
    D.offDiagonalBarPositions_map_get
  simpa [RationalDiagram.offDiagonalBarPosition, hiPositions, i.isLt] using h

/-- Distinct off-diagonal occurrence positions remain distinct in the input list. -/
theorem RationalDiagram.offDiagonalBarPosition_injective (D : RationalDiagram) :
    Function.Injective D.offDiagonalBarPosition := by
  intro i j hij
  let iPos : Fin D.offDiagonalBarPositions.length :=
    ⟨i.val, by rw [D.offDiagonalBarPositions_length]; exact i.isLt⟩
  let jPos : Fin D.offDiagonalBarPositions.length :=
    ⟨j.val, by rw [D.offDiagonalBarPositions_length]; exact j.isLt⟩
  have hpositions :
      D.offDiagonalBarPositions.get iPos = D.offDiagonalBarPositions.get jPos := by
    simpa [RationalDiagram.offDiagonalBarPosition] using hij
  have hnodup : D.offDiagonalBarPositions.Nodup := by
    unfold RationalDiagram.offDiagonalBarPositions
    exact (List.nodup_finRange _).filter _
  have hval : i.val = j.val := by
    have hposVal := congrArg
      (fun k : Fin D.offDiagonalBarPositions.length => k.val)
      (hnodup.get_inj_iff.mp hpositions)
    simpa [iPos, jPos] using hposVal
  exact Fin.ext hval

/-- Rational finite bars have their usual real coordinates and essential deaths. -/
noncomputable def RationalDiagram.toRealDiagram (D : RationalDiagram) : Diagram ℝ where
  points :=
    (D.offDiagonalBars : Multiset (ℚ × ℚ)).map
        (fun p => ((p.1 : ℝ), ((p.2 : ℝ) : WithTop ℝ))) +
      (D.essentialBirths : Multiset ℚ).map
        (fun (b : ℚ) => ((b : ℝ), (⊤ : WithTop ℝ)))
  offDiagonal := by
    intro p hp
    rcases Multiset.mem_add.mp hp with hfinite | hessential
    · rcases Multiset.mem_map.mp hfinite with ⟨q, hq, rfl⟩
      have hq := Multiset.mem_coe.mp hq
      have hne := of_decide_eq_true (List.mem_filter.mp hq).2
      intro heq
      exact hne (Rat.cast_injective (WithTop.coe_injective heq))
    · rcases Multiset.mem_map.mp hessential with ⟨b, _, rfl⟩
      simp

/-- Collect every denominator occurring in one rational input. -/
def RationalDiagram.denominators (D : RationalDiagram) : List ℕ :=
  D.finiteBars.map (fun p => p.1.den) ++
    (D.finiteBars.map (fun p => p.2.den) ++ D.essentialBirths.map Rat.den)

/-- Multiply a denominator list by structural recursion. -/
def denominatorProduct : List ℕ → ℕ
  | [] => 1
  | d :: ds => d * denominatorProduct ds

/-- The single positive denominator used for both rational diagrams. -/
def commonDenominator (D E : RationalDiagram) : ℕ :=
  denominatorProduct (D.denominators ++ E.denominators)

private theorem denominatorProduct_pos (ds : List ℕ)
    (h : ∀ d ∈ ds, 0 < d) : 0 < denominatorProduct ds := by
  induction ds with
  | nil => simp [denominatorProduct]
  | cons d ds ih =>
      have hd := h d (by simp)
      have hds : ∀ e ∈ ds, 0 < e := by
        intro e he
        exact h e (by simp [he])
      simpa [denominatorProduct] using Nat.mul_pos hd (ih hds)

private theorem denominators_pos (D : RationalDiagram) :
    ∀ d ∈ D.denominators, 0 < d := by
  intro d hd
  unfold RationalDiagram.denominators at hd
  rcases List.mem_append.mp hd with hnum | hright
  · rcases List.mem_map.mp hnum with ⟨p, hp, rfl⟩
    exact p.1.den_pos
  · rcases List.mem_append.mp hright with hden | hessential
    · rcases List.mem_map.mp hden with ⟨p, hp, rfl⟩
      exact p.2.den_pos
    · rcases List.mem_map.mp hessential with ⟨q, hq, rfl⟩
      exact q.den_pos

/-- The shared denominator is positive. -/
theorem commonDenominator_pos (D E : RationalDiagram) :
    0 < commonDenominator D E := by
  apply denominatorProduct_pos
  intro d hd
  rcases List.mem_append.mp hd with hD | hE
  · exact denominators_pos D d hD
  · exact denominators_pos E d hE

private theorem mem_denominatorProduct_dvd (d : ℕ) :
    ∀ ds : List ℕ, d ∈ ds → d ∣ denominatorProduct ds := by
  intro ds
  induction ds with
  | nil => simp
  | cons a ds ih =>
      intro hd
      rcases List.mem_cons.mp hd with h | h
      · subst a
        exact dvd_mul_right d (denominatorProduct ds)
      · simpa [denominatorProduct, Nat.mul_comm] using
          (dvd_mul_of_dvd_right (ih h) a)

private theorem finiteLeftDenominator_mem (D : RationalDiagram) (p : ℚ × ℚ)
    (hp : p ∈ D.finiteBars) : p.1.den ∈ D.denominators := by
  unfold RationalDiagram.denominators
  exact List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩)

private theorem finiteRightDenominator_mem (D : RationalDiagram) (p : ℚ × ℚ)
    (hp : p ∈ D.finiteBars) : p.2.den ∈ D.denominators := by
  unfold RationalDiagram.denominators
  exact List.mem_append_right _ <|
    List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩)

private theorem essentialDenominator_mem (D : RationalDiagram) (q : ℚ)
    (hq : q ∈ D.essentialBirths) : q.den ∈ D.denominators := by
  unfold RationalDiagram.denominators
  exact List.mem_append_right _ <| List.mem_append_right _ <|
    List.mem_map.mpr ⟨q, hq, rfl⟩

/-- Every denominator from `D` divides the common denominator of `D` and `E`. -/
theorem denominator_mem_common_dvd (D E : RationalDiagram)
    (d : ℕ) (hD : d ∈ D.denominators) : d ∣ commonDenominator D E := by
  unfold commonDenominator
  exact mem_denominatorProduct_dvd d _ (List.mem_append_left _ hD)

/-- Every denominator from `E` divides the common denominator of `D` and `E`. -/
theorem denominator_mem_common_dvd_right (D E : RationalDiagram)
    (d : ℕ) (hE : d ∈ E.denominators) : d ∣ commonDenominator D E := by
  unfold commonDenominator
  exact mem_denominatorProduct_dvd d _ (List.mem_append_right _ hE)

/-- An exact integer numerator at the chosen common denominator. -/
def scaledInteger (N : ℕ) (q : ℚ) : ℤ :=
  q.num * ((N / q.den : ℕ) : ℤ)

private theorem scaledInteger_cast (N : ℕ) (q : ℚ) (h : q.den ∣ N) :
    (scaledInteger N q : ℝ) = (N : ℝ) * (q : ℝ) := by
  have hdiv := Nat.mul_div_cancel' h
  have hdivReal : (q.den : ℝ) * ((N / q.den : ℕ) : ℝ) = (N : ℝ) := by
    exact_mod_cast hdiv
  unfold scaledInteger
  rw [Int.cast_mul, Int.cast_natCast, Rat.cast_def]
  calc
    (q.num : ℝ) * (N / q.den : ℕ) =
        ((q.num : ℝ) / q.den) * ((q.den : ℝ) * (N / q.den : ℕ)) := by
          field_simp [q.den_ne_zero]
    _ = (N : ℝ) * ((q.num : ℝ) / q.den) := by rw [hdivReal]; ring

/-- Every finite rational bar keeps its two occurrences and is scaled into integer points. -/
def integerPoints (N : ℕ) (D : RationalDiagram) : List (ℤ × WithTop ℤ) :=
  (D.offDiagonalBars.map fun p =>
    (scaledInteger N p.1, (scaledInteger N p.2 : WithTop ℤ))) ++
    (D.essentialBirths.map fun b => (scaledInteger N b, (⊤ : WithTop ℤ)))

/-- The integer search input obtained from all finite and essential occurrences. -/
def integerPresentation (N : ℕ) (D : RationalDiagram) : IntegerBottleneck.Presentation :=
  IntegerBottleneck.Presentation.ofPoints (integerPoints N D)

private theorem offDiagonal_integerPoints_at (N : ℕ) (D : RationalDiagram)
    (hN : 0 < N) (hden : ∀ d ∈ D.denominators, d ∣ N) :
    ∀ q ∈ integerPoints N D,
      (q.1 : WithTop ℤ) ≠ q.2 := by
  intro q hq
  unfold integerPoints at hq
  rcases List.mem_append.mp hq with hfinite | hessential
  · rcases List.mem_map.mp hfinite with ⟨p, hp, hpq⟩
    subst q
    have hp' := (List.mem_filter.mp hp).2
    have hpbar := (List.mem_filter.mp hp).1
    have hden₁ := hden p.1.den (finiteLeftDenominator_mem D p hpbar)
    have hden₂ := hden p.2.den (finiteRightDenominator_mem D p hpbar)
    have h₁ := scaledInteger_cast N p.1 hden₁
    have h₂ := scaledInteger_cast N p.2 hden₂
    intro heq
    have hint : scaledInteger N p.1 = scaledInteger N p.2 := WithTop.coe_injective heq
    have hcast : (scaledInteger N p.1 : ℝ) = (scaledInteger N p.2 : ℝ) := congrArg Int.cast hint
    have heq' : (N : ℝ) * (p.1 : ℝ) = (N : ℝ) * (p.2 : ℝ) := by
      rw [← h₁, ← h₂]
      exact hcast
    have hrat : p.1 = p.2 := Rat.cast_injective
      (mul_left_cancel₀ (ne_of_gt (by exact_mod_cast hN)) heq')
    exact (of_decide_eq_true hp') hrat
  · rcases List.mem_map.mp hessential with ⟨b, hb, hq⟩
    subst q
    simp

private theorem integerPoints_cast_points_at (N : ℕ) (D : RationalDiagram)
    (hN : 0 < N) (hden : ∀ d ∈ D.denominators, d ∣ N) :
    (D.toRealDiagram.scale (N : ℝ) (by exact_mod_cast hN)).points =
      (integerPoints N D : Multiset (ℤ × WithTop ℤ)).map
        (fun q => ((q.1 : ℝ), WithTop.map (Int.cast : ℤ → ℝ) q.2)) := by
  rw [Diagram.scale, Diagram.map_points]
  simp only [RationalDiagram.toRealDiagram, integerPoints, Multiset.map_add,
    Multiset.map_coe, List.map_append, List.map_map]
  rw [← Multiset.coe_add]
  apply congrArg₂ (· + ·)
  · apply Multiset.coe_eq_coe.mpr
    apply List.Perm.of_eq
    apply List.map_congr_left
    intro p hp
    have hpbar : p ∈ D.finiteBars := (List.mem_filter.mp hp).1
    have hden₁ := hden p.1.den (finiteLeftDenominator_mem D p hpbar)
    have hden₂ := hden p.2.den (finiteRightDenominator_mem D p hpbar)
    simp only [Function.comp_apply, WithTop.map_coe]
    change ((N : ℝ) * (p.1 : ℝ), (((N : ℝ) * (p.2 : ℝ) : ℝ) : WithTop ℝ)) =
      (((scaledInteger N p.1 : ℤ) : ℝ),
        (((scaledInteger N p.2 : ℤ) : ℝ) : WithTop ℝ))
    rw [scaledInteger_cast N p.1 hden₁, scaledInteger_cast N p.2 hden₂]
  · apply Multiset.coe_eq_coe.mpr
    apply List.Perm.of_eq
    apply List.map_congr_left
    intro b hb
    have hden := hden b.den (essentialDenominator_mem D b hb)
    simp only [Function.comp_apply, WithTop.map_top]
    change ((N : ℝ) * (b : ℝ), (⊤ : WithTop ℝ)) =
      (((scaledInteger N b : ℤ) : ℝ), (⊤ : WithTop ℝ))
    rw [scaledInteger_cast N b hden]

/-- Integer search diagrams are common positive rescalings of their rational inputs. -/
private theorem integerPresentation_diagram_eq_scale_at (N : ℕ) (D : RationalDiagram)
    (hN : 0 < N) (hden : ∀ d ∈ D.denominators, d ∣ N) :
    IntegerBottleneck.diagram (integerPresentation N D) =
      D.toRealDiagram.scale (N : ℝ) (by exact_mod_cast hN) := by
  apply Diagram.ext
  change (IntegerBottleneck.diagram
    (IntegerBottleneck.Presentation.ofPoints
      (integerPoints N D))).points = _
  rw [IntegerBottleneck.diagram_ofPoints_points]
  · exact (integerPoints_cast_points_at N D hN hden).symm
  · exact offDiagonal_integerPoints_at N D hN hden

/-- The integer search diagram is the common positive rescaling of the rational input. -/
theorem integerPresentation_diagram_eq_scale (D E : RationalDiagram) :
    IntegerBottleneck.diagram (integerPresentation (commonDenominator D E) D) =
      D.toRealDiagram.scale (commonDenominator D E : ℝ)
        (by exact_mod_cast commonDenominator_pos D E) := by
  apply integerPresentation_diagram_eq_scale_at
  · exact commonDenominator_pos D E
  · intro d hd
    exact denominator_mem_common_dvd D E d hd

private theorem ofPoints_essential_length (l : List (ℤ × WithTop ℤ)) :
    (IntegerBottleneck.Presentation.ofPoints l).essential.length =
      (l.filter fun q => q.2 = ⊤).length := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    obtain ⟨b, d⟩ := q
    cases d using WithTop.recTopCoe with
    | top =>
      rw [IntegerBottleneck.Presentation.ofPoints_cons_top]
      simp [ih]
    | coe d =>
      rw [IntegerBottleneck.Presentation.ofPoints_cons_coe]
      simp [ih]

/-- Integer conversion preserves the number of essential occurrences. -/
theorem integerPresentation_essential_length (N : ℕ) (D : RationalDiagram) :
    (integerPresentation N D).essential.length = D.essentialBirths.length := by
  rw [integerPresentation, ofPoints_essential_length]
  rw [integerPoints, List.filter_append]
  have hfinite :
      (D.offDiagonalBars.map (fun p =>
        (scaledInteger N p.1, (scaledInteger N p.2 : WithTop ℤ)))).filter
        (fun q => q.2 = (⊤ : WithTop ℤ)) = [] := by
    induction D.offDiagonalBars with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.map_cons, List.filter_cons]
      have hne : (scaledInteger N p.2 : WithTop ℤ) ≠ ⊤ := WithTop.coe_ne_top
      simp [hne, ih]
  have hessential :
      (D.essentialBirths.map (fun b =>
        (scaledInteger N b, (⊤ : WithTop ℤ)))).filter
        (fun q => q.2 = (⊤ : WithTop ℤ)) =
          D.essentialBirths.map (fun b =>
            (scaledInteger N b, (⊤ : WithTop ℤ))) := by
    induction D.essentialBirths with
    | nil => rfl
    | cons b bs ih => simp [ih]
  rw [hfinite, hessential]
  simp

private theorem ofPoints_finiteEssential (xs : List (ℤ × ℤ)) (ys : List ℤ) :
    IntegerBottleneck.Presentation.ofPoints
        ((xs.map fun p => (p.1, (p.2 : WithTop ℤ))) ++
          ys.map fun b => (b, (⊤ : WithTop ℤ))) =
      ⟨xs, ys⟩ := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.map_nil, List.map_cons, List.nil_append]
      rw [IntegerBottleneck.Presentation.ofPoints_cons_top]
      have ih' := ih
      simp only [List.map_nil, List.nil_append] at ih'
      rw [ih']
  | cons p ps ih =>
    obtain ⟨b, d⟩ := p
    simp only [List.map_cons, List.cons_append]
    rw [IntegerBottleneck.Presentation.ofPoints_cons_coe, ih]

private theorem integerPresentation_finite_eq_scaled (N : ℕ) (D : RationalDiagram) :
    (integerPresentation N D).finite = D.offDiagonalBars.map fun p =>
      (scaledInteger N p.1, scaledInteger N p.2) := by
  have h := ofPoints_finiteEssential
    (D.offDiagonalBars.map fun p => (scaledInteger N p.1, scaledInteger N p.2))
    (D.essentialBirths.map (scaledInteger N))
  have hfin := congrArg IntegerBottleneck.Presentation.finite h
  simpa [integerPresentation, integerPoints, List.map_map, Function.comp_def] using hfin

/-- Integer conversion preserves the number of finite bar occurrences. -/
theorem integerPresentation_finite_length (N : ℕ) (D : RationalDiagram) :
    (integerPresentation N D).finite.length = D.offDiagonalBars.length := by
  rw [integerPresentation_finite_eq_scaled]
  simp

private theorem get_eq_of_list_eq {α : Type} {l₁ l₂ : List α}
    (h : l₁ = l₂) (hlen : l₁.length = l₂.length) (i : Fin l₂.length) :
    l₁.get (Fin.cast hlen.symm i) = l₂.get i := by
  cases h
  rfl

private theorem integerPresentation_essential_eq_scaled (N : ℕ) (D : RationalDiagram) :
    (integerPresentation N D).essential = D.essentialBirths.map (scaledInteger N) := by
  have h := ofPoints_finiteEssential
    (D.offDiagonalBars.map fun p => (scaledInteger N p.1, scaledInteger N p.2))
    (D.essentialBirths.map (scaledInteger N))
  have hess := congrArg IntegerBottleneck.Presentation.essential h
  simpa [integerPresentation, integerPoints, List.map_map, Function.comp_def] using hess

private theorem integerPresentation_finite_get (N : ℕ) (D : RationalDiagram)
    (i : Fin D.offDiagonalBars.length) :
    (integerPresentation N D).finite.get
        (Fin.cast (integerPresentation_finite_length N D).symm i) =
      (scaledInteger N (D.offDiagonalBars.get i).1,
        scaledInteger N (D.offDiagonalBars.get i).2) := by
  let bars := D.offDiagonalBars.map fun p => (scaledInteger N p.1, scaledInteger N p.2)
  have hbars : (integerPresentation N D).finite = bars := integerPresentation_finite_eq_scaled N D
  have hlen : (integerPresentation N D).finite.length = bars.length := by
    rw [hbars]
  let j : Fin bars.length := Fin.cast (by simp [bars]) i
  have hget := get_eq_of_list_eq hbars hlen j
  have hidx : Fin.cast hlen.symm j = Fin.cast (integerPresentation_finite_length N D).symm i := by
    apply Fin.ext
    rfl
  rw [hidx] at hget
  simpa [bars, j, List.get_eq_getElem, List.getElem_map] using hget

private theorem integerPresentation_essential_get (N : ℕ) (D : RationalDiagram)
    (i : Fin D.essentialBirths.length) :
    (integerPresentation N D).essential.get
        (Fin.cast (integerPresentation_essential_length N D).symm i) =
      scaledInteger N (D.essentialBirths.get i) := by
  let births := D.essentialBirths.map (scaledInteger N)
  have hbirths : (integerPresentation N D).essential = births :=
    integerPresentation_essential_eq_scaled N D
  have hlen : (integerPresentation N D).essential.length = births.length := by
    rw [hbirths]
  let j : Fin births.length := Fin.cast (by simp [births]) i
  have hget := get_eq_of_list_eq hbirths hlen j
  have hidx : Fin.cast hlen.symm j =
      Fin.cast (integerPresentation_essential_length N D).symm i := by
    apply Fin.ext
    rfl
  rw [hidx] at hget
  simpa [births, j, List.get_eq_getElem, List.getElem_map] using hget

/-- The integer occurrence assigned to a finite input bar, read back in rational scale. -/
noncomputable def rationalFiniteAt (N : ℕ) (D : RationalDiagram)
    (i : IntegerBottleneck.FiniteIndex (integerPresentation N D)) : ℝ × ℝ :=
  let n := (N : ℝ)
  (((((integerPresentation N D).finite.get i.1).1 : ℤ) : ℝ) / n,
    ((((integerPresentation N D).finite.get i.1).2 : ℤ) : ℝ) / n)

/-- The integer essential occurrence assigned by the search, read back in rational scale. -/
noncomputable def rationalEssentialAt (N : ℕ) (D : RationalDiagram)
    (i : IntegerBottleneck.EssentialIndex (integerPresentation N D)) : ℝ :=
  ((((integerPresentation N D).essential.get i : ℤ) : ℝ) / (N : ℝ))

private theorem scaledInteger_div (N : ℕ) (q : ℚ) (hN : 0 < N)
    (hden : q.den ∣ N) :
    ((scaledInteger N q : ℤ) : ℝ) / (N : ℝ) = (q : ℝ) := by
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
  rw [scaledInteger_cast N q hden]
  field_simp [hNne]

/-- The rational coordinates of an integer finite occurrence identify its original bar. -/
theorem rationalFiniteAt_eq_offDiagonalBars_get (N : ℕ) (D : RationalDiagram)
    (hN : 0 < N) (hden : ∀ d ∈ D.denominators, d ∣ N)
    (i : IntegerBottleneck.FiniteIndex (integerPresentation N D)) :
    rationalFiniteAt N D i =
      (((D.offDiagonalBars.get
          (Fin.cast (integerPresentation_finite_length N D) i.1)).1 : ℝ),
        ((D.offDiagonalBars.get
          (Fin.cast (integerPresentation_finite_length N D) i.1)).2 : ℝ)) := by
  rcases i with ⟨i, hi⟩
  let j := Fin.cast (integerPresentation_finite_length N D) i
  have hj : D.offDiagonalBars.get j ∈ D.offDiagonalBars := List.get_mem _ _
  have hbar := (List.mem_filter.mp hj).1
  have hleft := hden (D.offDiagonalBars.get j).1.den
    (finiteLeftDenominator_mem D _ hbar)
  have hright := hden (D.offDiagonalBars.get j).2.den
    (finiteRightDenominator_mem D _ hbar)
  have hindex : Fin.cast (integerPresentation_finite_length N D).symm j = i := by
    apply Fin.ext
    simp [j]
  have hget := integerPresentation_finite_get N D j
  dsimp only [rationalFiniteAt]
  rw [← hindex, hget]
  apply Prod.ext
  · exact scaledInteger_div N _ hN hleft
  · exact scaledInteger_div N _ hN hright

/-- The rational birth of an integer essential occurrence identifies its original occurrence. -/
theorem rationalEssentialAt_eq_essentialBirths_get (N : ℕ) (D : RationalDiagram)
    (hN : 0 < N) (hden : ∀ d ∈ D.denominators, d ∣ N)
    (i : IntegerBottleneck.EssentialIndex (integerPresentation N D)) :
    rationalEssentialAt N D i =
      (D.essentialBirths.get
        (Fin.cast (integerPresentation_essential_length N D) i) : ℝ) := by
  let j : Fin D.essentialBirths.length :=
    Fin.cast (integerPresentation_essential_length N D) i
  have hj : D.essentialBirths.get j ∈ D.essentialBirths := List.get_mem _ _
  have hden' := hden (D.essentialBirths.get j).den
    (essentialDenominator_mem D _ hj)
  have hindex : Fin.cast (integerPresentation_essential_length N D).symm j = i := by
    apply Fin.ext
    simp [j]
  have hget := integerPresentation_essential_get N D j
  unfold rationalEssentialAt
  rw [← hindex, hget]
  exact scaledInteger_div N _ hN hden'

/-- A witness returned by the integer search on the shared-denominator presentations. -/
abbrev Candidate (D E : RationalDiagram) :=
  IntegerBottleneck.Candidate
    (integerPresentation (commonDenominator D E) D)
    (integerPresentation (commonDenominator D E) E)

/-- Run the exact integer occurrence search on both rational diagrams. -/
def run (D E : RationalDiagram) :
    IntegerBottleneck.Result
      (integerPresentation (commonDenominator D E) D)
      (integerPresentation (commonDenominator D E) E) :=
  IntegerBottleneck.run _ _

/-- The exact rational bottleneck output: `twice / (2 * N)`, or `⊤`. -/
def exactBottleneck (D E : RationalDiagram) : WithTop ℚ :=
  (run D E).twiceDistance.map (fun (twice : ℕ) =>
    (twice : ℚ) / (2 * (commonDenominator D E : ℚ))
  )

/-- Interpret a rational extended value as a nonnegative extended real. -/
def embedValue (q : WithTop ℚ) : ℝ≥0∞ :=
  q.recTopCoe ⊤ fun x => ENNReal.ofReal (x : ℝ)

/-- For rational diagrams `D` and `E`, the exact bottleneck is `⊤` exactly when their essential
birth lists have different lengths. -/
theorem exactBottleneck_top_iff (D E : RationalDiagram) :
    exactBottleneck D E = ⊤ ↔
      D.essentialBirths.length ≠ E.essentialBirths.length := by
  unfold exactBottleneck
  simp only [WithTop.map_eq_top_iff]
  change (IntegerBottleneck.run
      (integerPresentation (commonDenominator D E) D)
      (integerPresentation (commonDenominator D E) E)).twiceDistance = ⊤ ↔ _
  rw [IntegerBottleneck.run_twiceDistance,
    IntegerBottleneck.twiceDistance_eq_top_iff]
  have hess (F : RationalDiagram) :
      (integerPresentation (commonDenominator D E) F).essential.length =
        F.essentialBirths.length := by
    exact integerPresentation_essential_length (commonDenominator D E) F
  rw [hess D, hess E]

private theorem integerDiagram_bottleneck_scale (D E : RationalDiagram) :
    bottleneck
        (IntegerBottleneck.diagram (integerPresentation (commonDenominator D E) D))
        (IntegerBottleneck.diagram (integerPresentation (commonDenominator D E) E)) =
      ENNReal.ofReal (commonDenominator D E : ℝ) *
        bottleneck D.toRealDiagram E.toRealDiagram := by
  have hN : 0 < commonDenominator D E := commonDenominator_pos D E
  have hD : ∀ d ∈ D.denominators, d ∣ commonDenominator D E := by
    intro d hd
    exact denominator_mem_common_dvd D E d hd
  have hE : ∀ d ∈ E.denominators, d ∣ commonDenominator D E := by
    intro d hd
    exact denominator_mem_common_dvd_right D E d hd
  rw [integerPresentation_diagram_eq_scale_at _ D hN hD,
    integerPresentation_diagram_eq_scale_at _ E hN hE]
  exact bottleneck_scale _ _ (by exact_mod_cast commonDenominator_pos D E)

private theorem ofReal_nat_div (q N : ℕ) (hN : 0 < N) :
    ENNReal.ofReal ((q : ℝ) / (2 * (N : ℝ))) =
      ((q : ℝ≥0∞) / 2) / ENNReal.ofReal (N : ℝ) := by
  rw [ENNReal.ofReal_div_of_pos (by positivity : 0 < 2 * (N : ℝ))]
  simp [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_natCast, div_eq_mul_inv, mul_assoc]
  rw [ENNReal.mul_inv (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ 0))
    (Or.inl (by simp : (2 : ℝ≥0∞) ≠ ⊤))]

private theorem rationalFiniteAt_scale (N : ℕ) (D : RationalDiagram)
    (hN : 0 < N)
    (i : IntegerBottleneck.FiniteIndex (integerPresentation N D)) :
    scaleFinitePair (N : ℝ) (rationalFiniteAt N D i) =
      IntegerBottleneck.realFinite (integerPresentation N D) i.1 := by
  have hNr : (N : ℝ) ≠ 0 := by
    exact ne_of_gt (by exact_mod_cast hN)
  unfold scaleFinitePair rationalFiniteAt IntegerBottleneck.realFinite
  apply Prod.ext <;> field_simp [hNr]

private theorem rationalEssentialAt_scale (N : ℕ) (D : RationalDiagram)
    (hN : 0 < N)
    (i : IntegerBottleneck.EssentialIndex (integerPresentation N D)) :
    (N : ℝ) * rationalEssentialAt N D i =
      IntegerBottleneck.realEssential (integerPresentation N D) i := by
  have hNr : (N : ℝ) ≠ 0 := by
    exact ne_of_gt (by exact_mod_cast hN)
  simp [rationalEssentialAt, IntegerBottleneck.realEssential]
  field_simp [hNr]

/-- The exact rational output, including its factor two and shared denominator, equals
the existing real-diagram bottleneck. -/
theorem exactBottleneck_correct (D E : RationalDiagram) :
    embedValue (exactBottleneck D E) =
      bottleneck D.toRealDiagram E.toRealDiagram := by
  let N := commonDenominator D E
  have hN : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast commonDenominator_pos D E
  cases hdist : IntegerBottleneck.twiceDistance
      (integerPresentation N D) (integerPresentation N E) using WithTop.recTopCoe with
  | top =>
    have hrun : (run D E).twiceDistance = (⊤ : WithTop ℕ) := by
      change (IntegerBottleneck.run (integerPresentation N D)
        (integerPresentation N E)).twiceDistance = ⊤
      rw [IntegerBottleneck.run_twiceDistance]
      exact hdist
    have hInt : bottleneck
        (IntegerBottleneck.diagram (integerPresentation N D))
        (IntegerBottleneck.diagram (integerPresentation N E)) = ⊤ :=
      IntegerBottleneck.bottleneck_eq_top_of_twiceDistance _ _ hdist
    have hscaled : ENNReal.ofReal (N : ℝ) *
        bottleneck D.toRealDiagram E.toRealDiagram = ⊤ := by
      rw [← integerDiagram_bottleneck_scale D E]
      simpa [N] using hInt
    have hreal : bottleneck D.toRealDiagram E.toRealDiagram = ⊤ := by
      rcases ENNReal.mul_eq_top.mp hscaled with ⟨_, hb⟩ | ⟨ha, _⟩
      · exact hb
      · exact False.elim ((ENNReal.ofReal_ne_top) ha)
    simp [exactBottleneck, embedValue, hrun, hreal]
  | coe twice =>
    have hrun : (run D E).twiceDistance = (twice : WithTop ℕ) := by
      change (IntegerBottleneck.run (integerPresentation N D)
        (integerPresentation N E)).twiceDistance = _
      rw [IntegerBottleneck.run_twiceDistance]
      exact hdist
    have hInt : bottleneck
        (IntegerBottleneck.diagram (integerPresentation N D))
        (IntegerBottleneck.diagram (integerPresentation N E)) =
          (twice : ℝ≥0∞) / 2 :=
      IntegerBottleneck.bottleneck_eq_of_twiceDistance _ _ twice hdist
    have hproduct : ENNReal.ofReal (N : ℝ) *
        bottleneck D.toRealDiagram E.toRealDiagram =
          (twice : ℝ≥0∞) / 2 := by
      rw [← integerDiagram_bottleneck_scale D E]
      simpa [N] using hInt
    have hreal : bottleneck D.toRealDiagram E.toRealDiagram =
        ((twice : ℝ≥0∞) / 2) / ENNReal.ofReal (N : ℝ) := by
      apply (ENNReal.eq_div_iff (by positivity) ENNReal.ofReal_ne_top).mpr
      exact hproduct
    have hout : embedValue (exactBottleneck D E) =
        ENNReal.ofReal (((twice : ℝ) / (2 * (N : ℝ)))) := by
      unfold embedValue exactBottleneck
      rw [hrun]
      simp [N]
    have hquotient : ENNReal.ofReal (((twice : ℝ) / (2 * (N : ℝ)))) =
        ((twice : ℝ≥0∞) / 2) / ENNReal.ofReal (N : ℝ) := by
      exact ofReal_nat_div twice N (by exact_mod_cast commonDenominator_pos D E)
    exact hout.trans (hquotient.trans hreal.symm)

/-- A returned integer candidate, read back in rational coordinates, has the cost represented
by its doubled integer cost and the shared denominator. -/
theorem run_witness_cost (D E : RationalDiagram) (a : Candidate D E)
    (h : (run D E).matching = some a) :
    a.toMatching.cost
        (fun i => rationalFiniteAt (commonDenominator D E) D i)
        (fun j => rationalFiniteAt (commonDenominator D E) E j)
        (rationalEssentialAt (commonDenominator D E) D)
        (rationalEssentialAt (commonDenominator D E) E) =
      embedValue (exactBottleneck D E) := by
  let N := commonDenominator D E
  have hN : 0 < N := commonDenominator_pos D E
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsolve : IntegerBottleneck.solve (integerPresentation N D)
      (integerPresentation N E) = some a := by
    change (IntegerBottleneck.run (integerPresentation N D)
      (integerPresentation N E)).matching = some a at h
    rw [IntegerBottleneck.run_matching] at h
    exact h
  have htwice : (run D E).twiceDistance =
      (IntegerBottleneck.twiceCost a : WithTop ℕ) := by
    change (IntegerBottleneck.run (integerPresentation N D)
      (integerPresentation N E)).twiceDistance = _
    exact IntegerBottleneck.run_finite_cost _ _ hsolve
  have hsource :
      scaleFinitePair (N : ℝ) ∘
        (fun i : IntegerBottleneck.FiniteIndex (integerPresentation N D) =>
          rationalFiniteAt N D i) =
        (fun i => IntegerBottleneck.realFinite (integerPresentation N D) i.1) := by
    funext i
    exact rationalFiniteAt_scale N D hN i
  have htarget :
      scaleFinitePair (N : ℝ) ∘
        (fun i : IntegerBottleneck.FiniteIndex (integerPresentation N E) =>
          rationalFiniteAt N E i) =
        (fun i => IntegerBottleneck.realFinite (integerPresentation N E) i.1) := by
    funext i
    exact rationalFiniteAt_scale N E hN i
  have hessentialSource (i : IntegerBottleneck.EssentialIndex (integerPresentation N D)) :
      (N : ℝ) * rationalEssentialAt N D i =
        IntegerBottleneck.realEssential (integerPresentation N D) i :=
    rationalEssentialAt_scale N D hN i
  have hessentialTarget (i : IntegerBottleneck.EssentialIndex (integerPresentation N E)) :
      (N : ℝ) * rationalEssentialAt N E i =
        IntegerBottleneck.realEssential (integerPresentation N E) i :=
    rationalEssentialAt_scale N E hN i
  have hcost := a.toMatching.cost_scale
      (fun i : IntegerBottleneck.FiniteIndex (integerPresentation N D) =>
        rationalFiniteAt N D i)
      (fun j : IntegerBottleneck.FiniteIndex (integerPresentation N E) =>
        rationalFiniteAt N E j)
      (rationalEssentialAt N D) (rationalEssentialAt N E) hNr
  rw [hsource, htarget] at hcost
  simp only [hessentialSource, hessentialTarget] at hcost
  have hhalf := IntegerBottleneck.Candidate.cost_eq_half a
  have hproduct : ENNReal.ofReal (N : ℝ) *
      a.toMatching.cost
        (fun i => rationalFiniteAt N D i)
        (fun j => rationalFiniteAt N E j)
        (rationalEssentialAt N D) (rationalEssentialAt N E) =
        (IntegerBottleneck.twiceCost a : ℝ≥0∞) / 2 := by
    exact hcost.symm.trans hhalf
  have hdivide :
      a.toMatching.cost
        (fun i => rationalFiniteAt N D i)
        (fun j => rationalFiniteAt N E j)
        (rationalEssentialAt N D) (rationalEssentialAt N E) =
        ((IntegerBottleneck.twiceCost a : ℝ≥0∞) / 2) /
          ENNReal.ofReal (N : ℝ) := by
    apply (ENNReal.eq_div_iff (by positivity) ENNReal.ofReal_ne_top).mpr
    exact hproduct
  rw [hdivide]
  calc
    ((IntegerBottleneck.twiceCost a : ℝ≥0∞) / 2) / ENNReal.ofReal (N : ℝ) =
        ENNReal.ofReal
          (((IntegerBottleneck.twiceCost a : ℕ) : ℝ) / (2 * (N : ℝ))) :=
      (ofReal_nat_div (IntegerBottleneck.twiceCost a) N hN).symm
    _ = embedValue (exactBottleneck D E) := by
      simp [exactBottleneck, embedValue, htwice, N]

end TDA.Persistence.RationalBottleneck
