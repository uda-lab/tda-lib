import TDA.Reeb.Complexity.Layers
import TDA.Stability.FlowInterleaving
import TDA.Stability.FlowRealTranslation

/-!
# Finite merge trees on a rational grid

A merge tree over `n + 1` levels (`Merge n`) is a no-split diagram of finite label sets: level
`i` has `size i` labels, every label at a level below the last has exactly one label above it
(`step`), and the last level has exactly one label. `Merge.layers` reads the same data as
`Layers n` with one arc for each label below the last level, whose left endpoint is that label
and whose right endpoint is its image under `step`.

`width X` prepends the empty level, so that `width X i` is the number of labels present once
the first `i` levels have been passed, and `advance X h` composes the adjacent maps `hop X`.
For a rational grid `g` and a cut `b`, `stage g b t` counts the grid heights strictly below
`t` (`Cut.strict`) or at most `t` (`Cut.closed`), and `tree g X b : ℝ ⥤ Type` is the
set-valued functor with fibre `Fin (width X (stage g b t))` at `t`.

`SetInterleaving ε F G` is the interleaving of `F G : ℝ ⥤ Type` over the strong flow `setFlow`
of the real translation `t ↦ t + ε`; its symmetry, composition, enlargement and zero-radius
laws are those of `TDA.Stability.Flow.Interleaving`. `toFun`, `invFun`, their four pointwise
equations and `ofPointwise` describe a witness by maps of fibres. `TreeAt g X Y b ε` states
that the trees of `X` and `Y` admit an interleaving at radius `ε`.
-/

open CategoryTheory
open scoped NNReal

namespace TDA.Reeb.Complexity

variable {n : ℕ}

/-- A finite merge tree over `n + 1` levels: `size i` labels at level `i`, the label `step e x`
at level `e + 1` above each label `x` at level `e`, and one label at the last level. -/
structure Merge (n : ℕ) where
  /-- The number of labels at each level. -/
  size : Fin (n + 1) → ℕ
  /-- The label one level up from each label below the last level. -/
  step : ∀ e : Fin n, Fin (size e.castSucc) → Fin (size e.succ)
  /-- The last level has exactly one label. -/
  root : size (Fin.last n) = 1

/-- The layer data of a merge tree: one arc for each label below the last level, with that
label as left endpoint and its `step` image as right endpoint. -/
def Merge.layers (X : Merge n) : Layers n :=
  ⟨X.size, fun e => X.size e.castSucc, fun _ => id, X.step⟩

/-- The number of labels after passing `i` levels: `0` before the first level and `size k`
after level `k`. -/
def width (X : Merge n) : Fin (n + 2) → ℕ :=
  Fin.cases 0 X.size

@[simp]
theorem width_zero (X : Merge n) : width X 0 = 0 := rfl

@[simp]
theorem width_succ (X : Merge n) (k : Fin (n + 1)) : width X k.succ = X.size k := rfl

/-- The map of labels from `e` to `e + 1` passed levels: empty from the empty level and `step`
afterwards. -/
def hop (X : Merge n) (e : Fin (n + 1)) : Fin (width X e.castSucc) → Fin (width X e.succ) :=
  Fin.cases (motive := fun e : Fin (n + 1) => Fin (width X e.castSucc) → Fin (width X e.succ))
    (fun x => Fin.elim0 x) (fun k => X.step k) e

@[simp]
theorem hop_succ (X : Merge n) (k : Fin n) (x : Fin (width X k.succ.castSucc)) :
    hop X k.succ x = X.step k x := rfl

/-- `d` adjacent hops upward from `i` passed levels. -/
private def advanceN (X : Merge n) (i : Fin (n + 2)) :
    (d : ℕ) → (hd : i.val + d < n + 2) → Fin (width X i) → Fin (width X ⟨i.val + d, hd⟩)
  | 0, _, x => x
  | d + 1, hd, x => hop X ⟨i.val + d, by omega⟩ (advanceN X i d (by omega) x)

/-- The map of labels from `i` to `j` passed levels, composed of adjacent hops. -/
def advance (X : Merge n) {i j : Fin (n + 2)} (h : i ≤ j) (x : Fin (width X i)) :
    Fin (width X j) :=
  Fin.cast (congrArg (width X) (Fin.ext (by
      have h' : i.val ≤ j.val := h
      show i.val + (j.val - i.val) = j.val
      omega)))
    (advanceN X i (j.val - i.val) (by have := j.isLt; omega) x)

private theorem hop_val_congr (X : Merge n) {e e' : Fin (n + 1)} (he : e = e')
    (x : Fin (width X e.castSucc)) (y : Fin (width X e'.castSucc)) (hxy : x.val = y.val) :
    (hop X e x).val = (hop X e' y).val := by
  subst he
  obtain rfl : x = y := Fin.ext hxy
  rfl

private theorem advanceN_val_congr (X : Merge n) {i i' : Fin (n + 2)} (hi : i = i') (d : ℕ)
    (hd : i.val + d < n + 2) (hd' : i'.val + d < n + 2) (x : Fin (width X i))
    (y : Fin (width X i')) (hxy : x.val = y.val) :
    (advanceN X i d hd x).val = (advanceN X i' d hd' y).val := by
  subst hi
  obtain rfl : x = y := Fin.ext hxy
  rfl

private theorem advance_val_eq (X : Merge n) {i j : Fin (n + 2)} (h : i ≤ j) (d : ℕ)
    (hd : i.val + d < n + 2) (hij : i.val + d = j.val) (x : Fin (width X i)) :
    (advance X h x).val = (advanceN X i d hd x).val := by
  obtain rfl : d = j.val - i.val := by omega
  rfl

private theorem advanceN_add_val (X : Merge n) (i : Fin (n + 2)) (d : ℕ)
    (hd : i.val + d < n + 2) (x : Fin (width X i)) :
    ∀ (e : ℕ) (hde : i.val + (d + e) < n + 2)
      (he : (⟨i.val + d, hd⟩ : Fin (n + 2)).val + e < n + 2),
      (advanceN X i (d + e) hde x).val =
        (advanceN X ⟨i.val + d, hd⟩ e he (advanceN X i d hd x)).val
  | 0, _, _ => rfl
  | e + 1, hde, he => by
    show (hop X ⟨i.val + (d + e), by omega⟩ (advanceN X i (d + e) (by omega) x)).val =
      (hop X ⟨i.val + d + e, by omega⟩
        (advanceN X ⟨i.val + d, hd⟩ e (by simp only; omega) (advanceN X i d hd x))).val
    exact hop_val_congr X (Fin.ext (by simp only; omega)) _ _
      (advanceN_add_val X i d hd x e (by omega) (by simp only; omega))

/-- `advance` from a level to itself is the identity. -/
@[simp]
theorem advance_refl (X : Merge n) {i : Fin (n + 2)} (x : Fin (width X i)) :
    advance X (le_refl i) x = x :=
  Fin.ext (advance_val_eq X (le_refl i) 0 (by omega) (by omega) x)

/-- `advance` between equal levels is the cast along the equality. -/
theorem advance_of_eq (X : Merge n) {i j : Fin (n + 2)} (h : i = j) (x : Fin (width X i)) :
    advance X h.le x = Fin.cast (congrArg (width X) h) x := by
  subst h
  exact advance_refl X x

/-- `advance` across one level is the adjacent hop. -/
theorem advance_hop (X : Merge n) (e : Fin (n + 1)) (x : Fin (width X e.castSucc)) :
    advance X (Fin.castSucc_le_succ e) x = hop X e x := by
  refine Fin.ext ((advance_val_eq X _ 1 (by simp only [Fin.val_castSucc]; omega)
    (by simp only [Fin.val_castSucc, Fin.val_succ]) x).trans ?_)
  exact hop_val_congr X (Fin.ext (by simp only [Fin.val_castSucc]; omega)) _ _ rfl

/-- `advance` along consecutive intervals of levels is the composite. -/
theorem advance_trans (X : Merge n) {i j k : Fin (n + 2)} (hij : i ≤ j) (hjk : j ≤ k)
    (x : Fin (width X i)) :
    advance X hjk (advance X hij x) = advance X (hij.trans hjk) x := by
  have hij' : i.val ≤ j.val := hij
  have hjk' : j.val ≤ k.val := hjk
  have hk := k.isLt
  apply Fin.ext
  rw [advance_val_eq X hjk (k.val - j.val) (by omega) (by omega),
    advance_val_eq X (hij.trans hjk) ((j.val - i.val) + (k.val - j.val)) (by omega) (by omega),
    advanceN_add_val X i (j.val - i.val) (by omega) x (k.val - j.val) (by omega)
      (by simp only; omega)]
  exact advanceN_val_congr X (Fin.ext (by simp only; omega)) _ _ _ _ _
    (advance_val_eq X hij (j.val - i.val) (by omega) (by omega) x).symm

/-- `advance` up to `e + 1` passed levels is the hop after `advance` up to `e`. -/
theorem advance_succ (X : Merge n) {i : Fin (n + 2)} (e : Fin (n + 1)) (h : i ≤ e.castSucc)
    (x : Fin (width X i)) :
    advance X (h.trans (Fin.castSucc_le_succ e)) x = hop X e (advance X h x) := by
  rw [← advance_trans X h (Fin.castSucc_le_succ e), advance_hop]

/-- The two ways a level counts at a real time: its height lies strictly below the time, or at
most the time. -/
inductive Cut
  | strict
  | closed

/-- `b.Below x t`: a level at height `x` counts at time `t` for the cut `b`. -/
def Cut.Below : Cut → ℝ → ℝ → Prop
  | .strict, x, t => x < t
  | .closed, x, t => x ≤ t

@[simp]
theorem Cut.below_strict (x t : ℝ) : Cut.strict.Below x t ↔ x < t := Iff.rfl

@[simp]
theorem Cut.below_closed (x t : ℝ) : Cut.closed.Below x t ↔ x ≤ t := Iff.rfl

noncomputable instance Cut.decidableBelow (b : Cut) (x t : ℝ) : Decidable (b.Below x t) :=
  match b with
  | .strict => inferInstanceAs (Decidable (x < t))
  | .closed => inferInstanceAs (Decidable (x ≤ t))

theorem Cut.Below.mono {b : Cut} {x s t : ℝ} (hx : b.Below x s) (h : s ≤ t) : b.Below x t := by
  cases b
  · exact lt_of_lt_of_le hx h
  · exact hx.trans h

/-- The number of grid levels that count at time `t` for the cut `b`: those with height
strictly below `t` for `Cut.strict`, at most `t` for `Cut.closed`. -/
noncomputable def stage (g : Grid n) (b : Cut) (t : ℝ) : Fin (n + 2) :=
  ⟨(Finset.univ.filter fun i : Fin (n + 1) => b.Below (g.q i : ℝ) t).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (Finset.card_fin _).le)⟩

theorem stage_val (g : Grid n) (b : Cut) (t : ℝ) :
    (stage g b t).val = (Finset.univ.filter fun i : Fin (n + 1) => b.Below (g.q i : ℝ) t).card :=
  rfl

theorem stage_strict_val (g : Grid n) (t : ℝ) :
    (stage g .strict t).val = (Finset.univ.filter fun i : Fin (n + 1) => (g.q i : ℝ) < t).card :=
  rfl

theorem stage_closed_val (g : Grid n) (t : ℝ) :
    (stage g .closed t).val = (Finset.univ.filter fun i : Fin (n + 1) => (g.q i : ℝ) ≤ t).card :=
  rfl

/-- More than `i` levels count at time `t` exactly when the level `i` counts. -/
theorem succ_le_stage_iff (g : Grid n) (b : Cut) (t : ℝ) (i : Fin (n + 1)) :
    i.succ ≤ stage g b t ↔ b.Below (g.q i : ℝ) t := by
  have hdown {j k : Fin (n + 1)} (hjk : j ≤ k) (hk : b.Below (g.q k : ℝ) t) :
      b.Below (g.q j : ℝ) t := by
    have h : (g.q j : ℝ) ≤ g.q k := Rat.cast_le.2 (g.increasing.monotone hjk)
    cases b
    · exact h.trans_lt hk
    · exact h.trans hk
  rw [Fin.le_def, stage_val, Fin.val_succ, Nat.succ_le_iff]
  constructor
  · intro h
    by_contra hi
    refine h.not_ge ((Finset.card_le_card fun j hj => ?_).trans (Fin.card_Iio i).le)
    exact Finset.mem_Iio.2 (lt_of_not_ge fun hij => hi (hdown hij (Finset.mem_filter.1 hj).2))
  · intro hi
    refine lt_of_lt_of_le (Nat.lt_succ_self _) ((Fin.card_Iic i).ge.trans
      (Finset.card_le_card fun j hj => ?_))
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hdown (Finset.mem_Iic.1 hj) hi⟩

/-- More levels count at later times. -/
theorem stage_mono (g : Grid n) (b : Cut) : Monotone (stage g b) := by
  intro s t h
  show (stage g b s).val ≤ (stage g b t).val
  rw [stage_val, stage_val]
  apply Finset.card_le_card
  intro i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact fun hi => hi.mono h

/-- The set-valued functor of a merge tree on the real line: the labels present at the stage of
`t`, with `advance` as the maps. -/
noncomputable def tree (g : Grid n) (X : Merge n) (b : Cut) : ℝ ⥤ Type where
  obj t := Fin (width X (stage g b t))
  map {s t} f := TypeCat.ofHom (advance X (stage_mono g b f.le))
  map_id t := by
    ext x
    exact congrArg Fin.val (advance_refl X x)
  map_comp f f' := by
    ext x
    exact congrArg Fin.val (advance_trans X (stage_mono g b f.le) (stage_mono g b f'.le) x).symm

theorem tree_obj (g : Grid n) (X : Merge n) (b : Cut) (t : ℝ) :
    (tree g X b).obj t = Fin (width X (stage g b t)) := rfl

@[simp]
theorem tree_map (g : Grid n) (X : Merge n) (b : Cut) {s t : ℝ} (h : s ≤ t)
    (x : (tree g X b).obj s) :
    (tree g X b).map (homOfLE h) x = advance X (stage_mono g b h) x := rfl

/-- The maps of `tree` in the coordinates of given stage indices `i` and `j`. -/
theorem tree_map_cast (g : Grid n) (X : Merge n) (b : Cut) {s t : ℝ} (h : s ≤ t)
    {i j : Fin (n + 2)} (hs : stage g b s = i) (ht : stage g b t = j) (hij : i ≤ j)
    (x : (tree g X b).obj s) :
    Fin.cast (congrArg (width X) ht) ((tree g X b).map (homOfLE h) x) =
      advance X hij (Fin.cast (congrArg (width X) hs) x) := by
  subst hs ht
  rfl

/-- The strong flow of translation `t ↦ t + a` on set-valued functors on `ℝ`. -/
abbrev setFlow : TDA.Stability.Flow (ℝ ⥤ Type) :=
  TDA.Stability.Flow.ofTranslation TDA.Stability.realTranslation Type

/-- An `ε`-interleaving of set-valued functors: an interleaving over `setFlow`. -/
abbrev SetInterleaving (ε : ℝ≥0) (F G : ℝ ⥤ Type) := setFlow.Interleaving ε F G

namespace SetInterleaving

variable {ε : ℝ≥0} {F G : ℝ ⥤ Type}

/-- A time lies below its double translate. -/
theorem le_add_add (t : ℝ) (ε : ℝ≥0) : t ≤ t + ε + ε := by
  linarith [ε.coe_nonneg]

/-- The components of the first map, as maps of fibres. -/
def toFun (i : SetInterleaving ε F G) (t : ℝ) : F.obj t → G.obj (t + ε) :=
  fun x => i.φ.app t x

/-- The components of the second map, as maps of fibres. -/
def invFun (i : SetInterleaving ε F G) (t : ℝ) : G.obj t → F.obj (t + ε) :=
  fun x => i.ψ.app t x

private theorem eq_map_of_map_eq_map (F : ℝ ⥤ Type) {s a c : ℝ} (hac : a ≤ c) (hca : c ≤ a)
    (hsc : s ≤ c) (hsa : s ≤ a) {y : F.obj a} {x : F.obj s}
    (h : F.map (homOfLE hac) y = F.map (homOfLE hsc) x) : y = F.map (homOfLE hsa) x := by
  have h' := congrArg (fun z => F.map (homOfLE hca) z) h
  simp only [← types_comp_apply, ← F.map_comp] at h'
  rwa [Subsingleton.elim (homOfLE hac ≫ homOfLE hca) (𝟙 a),
    Subsingleton.elim (homOfLE hsc ≫ homOfLE hca) (homOfLE hsa), F.map_id,
    types_id_apply] at h'

theorem toFun_naturality (i : SetInterleaving ε F G) {s t : ℝ} (h : s ≤ t) (x : F.obj s) :
    i.toFun t (F.map (homOfLE h) x) = G.map (homOfLE (add_le_add_left h _)) (i.toFun s x) :=
  types_congr_hom (i.φ.naturality (homOfLE h)) x

theorem invFun_naturality (i : SetInterleaving ε F G) {s t : ℝ} (h : s ≤ t) (x : G.obj s) :
    i.invFun t (G.map (homOfLE h) x) = F.map (homOfLE (add_le_add_left h _)) (i.invFun s x) :=
  types_congr_hom (i.ψ.naturality (homOfLE h)) x

private theorem shift_shift_le (t : ℝ) (ε : ℝ≥0) :
    t + ε + ε ≤ t + ((ε + ε : ℝ≥0) : ℝ) := by
  push_cast
  linarith

private theorem le_shift_shift (t : ℝ) (ε : ℝ≥0) :
    t + ((ε + ε : ℝ≥0) : ℝ) ≤ t + ε + ε := by
  push_cast
  linarith

private theorem le_shift (t : ℝ) (ε : ℝ≥0) : t ≤ t + ((ε + ε : ℝ≥0) : ℝ) :=
  (le_add_add t ε).trans (shift_shift_le t ε)

theorem invFun_toFun (i : SetInterleaving ε F G) (t : ℝ) (x : F.obj t) :
    i.invFun (t + ε) (i.toFun t x) = F.map (homOfLE (le_add_add t ε)) x := by
  have e : F.map (homOfLE (shift_shift_le t ε)) (i.invFun (t + ε) (i.toFun t x)) =
      F.map (homOfLE (le_shift t ε)) x := by
    have := types_congr_hom (NatTrans.congr_app i.φ_ψ t) x
    rw [TDA.Stability.Flow.ofTranslation_unit_app_app] at this
    exact this
  exact eq_map_of_map_eq_map F _ (le_shift_shift t ε) _ _ e

theorem toFun_invFun (i : SetInterleaving ε F G) (t : ℝ) (x : G.obj t) :
    i.toFun (t + ε) (i.invFun t x) = G.map (homOfLE (le_add_add t ε)) x := by
  have e : G.map (homOfLE (shift_shift_le t ε)) (i.toFun (t + ε) (i.invFun t x)) =
      G.map (homOfLE (le_shift t ε)) x := by
    have := types_congr_hom (NatTrans.congr_app i.ψ_φ t) x
    rw [TDA.Stability.Flow.ofTranslation_unit_app_app] at this
    exact this
  exact eq_map_of_map_eq_map G _ (le_shift_shift t ε) _ _ e

/-- The natural transformation into a shifted functor given by a family of maps of fibres. -/
private def homOfFamily {F G : ℝ ⥤ Type} (φ : ∀ t : ℝ, F.obj t → G.obj (t + ε))
    (φ_nat : ∀ {s t : ℝ} (h : s ≤ t) (x : F.obj s),
      φ t (F.map (homOfLE h) x) = G.map (homOfLE (add_le_add_left h _)) (φ s x)) :
    F ⟶ (setFlow.obj ε).obj G where
  app t := TypeCat.ofHom (φ t)
  naturality s t f := by
    ext x
    exact φ_nat f.le x

private theorem homOfFamily_eq {F G : ℝ ⥤ Type} (φ : ∀ t : ℝ, F.obj t → G.obj (t + ε))
    (ψ : ∀ t : ℝ, G.obj t → F.obj (t + ε))
    (φ_nat : ∀ {s t : ℝ} (h : s ≤ t) (x : F.obj s),
      φ t (F.map (homOfLE h) x) = G.map (homOfLE (add_le_add_left h _)) (φ s x))
    (ψ_nat : ∀ {s t : ℝ} (h : s ≤ t) (x : G.obj s),
      ψ t (G.map (homOfLE h) x) = F.map (homOfLE (add_le_add_left h _)) (ψ s x))
    (φψ : ∀ (t : ℝ) (x : F.obj t), ψ (t + ε) (φ t x) = F.map (homOfLE (le_add_add t ε)) x) :
    homOfFamily φ φ_nat ≫ (setFlow.obj ε).map (homOfFamily ψ ψ_nat) ≫
        (setFlow.compIso ε ε).hom.app F = (setFlow.unit (ε + ε)).app F := by
  ext t x
  rw [TDA.Stability.Flow.ofTranslation_unit_app_app]
  change F.map (homOfLE (shift_shift_le t ε)) (ψ (t + ε) (φ t x)) =
    F.map (homOfLE (le_shift t ε)) x
  rw [φψ, ← types_comp_apply, ← F.map_comp]
  rfl

/-- Build an interleaving from pointwise data: two families of maps of fibres satisfying the
four pointwise equations above. `toFun`/`invFun` of the result are the given families. -/
def ofPointwise (φ : ∀ t : ℝ, F.obj t → G.obj (t + ε)) (ψ : ∀ t : ℝ, G.obj t → F.obj (t + ε))
    (φ_nat : ∀ {s t : ℝ} (h : s ≤ t) (x : F.obj s),
      φ t (F.map (homOfLE h) x) = G.map (homOfLE (add_le_add_left h _)) (φ s x))
    (ψ_nat : ∀ {s t : ℝ} (h : s ≤ t) (x : G.obj s),
      ψ t (G.map (homOfLE h) x) = F.map (homOfLE (add_le_add_left h _)) (ψ s x))
    (φψ : ∀ (t : ℝ) (x : F.obj t), ψ (t + ε) (φ t x) = F.map (homOfLE (le_add_add t ε)) x)
    (ψφ : ∀ (t : ℝ) (x : G.obj t), φ (t + ε) (ψ t x) = G.map (homOfLE (le_add_add t ε)) x) :
    SetInterleaving ε F G where
  φ := homOfFamily φ φ_nat
  ψ := homOfFamily ψ ψ_nat
  φ_ψ := homOfFamily_eq φ ψ φ_nat ψ_nat φψ
  ψ_φ := homOfFamily_eq ψ φ ψ_nat φ_nat ψφ

@[simp]
theorem ofPointwise_toFun (φ : ∀ t : ℝ, F.obj t → G.obj (t + ε))
    (ψ : ∀ t : ℝ, G.obj t → F.obj (t + ε))
    (φ_nat : ∀ {s t : ℝ} (h : s ≤ t) (x : F.obj s),
      φ t (F.map (homOfLE h) x) = G.map (homOfLE (add_le_add_left h _)) (φ s x))
    (ψ_nat : ∀ {s t : ℝ} (h : s ≤ t) (x : G.obj s),
      ψ t (G.map (homOfLE h) x) = F.map (homOfLE (add_le_add_left h _)) (ψ s x))
    (φψ : ∀ (t : ℝ) (x : F.obj t), ψ (t + ε) (φ t x) = F.map (homOfLE (le_add_add t ε)) x)
    (ψφ : ∀ (t : ℝ) (x : G.obj t), φ (t + ε) (ψ t x) = G.map (homOfLE (le_add_add t ε)) x) :
    (ofPointwise φ ψ φ_nat ψ_nat φψ ψφ).toFun = φ := rfl

@[simp]
theorem ofPointwise_invFun (φ : ∀ t : ℝ, F.obj t → G.obj (t + ε))
    (ψ : ∀ t : ℝ, G.obj t → F.obj (t + ε))
    (φ_nat : ∀ {s t : ℝ} (h : s ≤ t) (x : F.obj s),
      φ t (F.map (homOfLE h) x) = G.map (homOfLE (add_le_add_left h _)) (φ s x))
    (ψ_nat : ∀ {s t : ℝ} (h : s ≤ t) (x : G.obj s),
      ψ t (G.map (homOfLE h) x) = F.map (homOfLE (add_le_add_left h _)) (ψ s x))
    (φψ : ∀ (t : ℝ) (x : F.obj t), ψ (t + ε) (φ t x) = F.map (homOfLE (le_add_add t ε)) x)
    (ψφ : ∀ (t : ℝ) (x : G.obj t), φ (t + ε) (ψ t x) = G.map (homOfLE (le_add_add t ε)) x) :
    (ofPointwise φ ψ φ_nat ψ_nat φψ ψφ).invFun = ψ := rfl

end SetInterleaving

/-- The trees of `X` and `Y` for the cut `b` over the grid `g` admit an interleaving at the
radius `ε`. -/
def TreeAt (g : Grid n) (X Y : Merge n) (b : Cut) (ε : ℝ≥0) : Prop :=
  Nonempty (SetInterleaving ε (tree g X b) (tree g Y b))

end TDA.Reeb.Complexity
