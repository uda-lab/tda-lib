import TDA.Reeb.ComponentFollowing
import TDA.Reeb.ComponentsCover
import TDA.Reeb.ConstructibleSpace
import TDA.Reeb.IntervalPathGluing

open CategoryTheory Set unitInterval
open scoped NNReal

universe u

namespace TDA.Reeb

open CylinderPresentation OpenInterval

noncomputable section

private abbrev FiniteRealization {n : ℕ} (S : CriticalValues n)
    (D : FiniteReebData.{u} n) := (ofFiniteData D).Realization S

private def pointWindow (t δ : ℝ) : OpenInterval := ioo (t - δ) (t + δ)

private def pieceWindow (a b δ : ℝ) : OpenInterval := ioo (a - δ) (b + δ)

private theorem pointWindow_le_pieceWindow {a b δ : ℝ} (hab : a ≤ b) :
    pointWindow a δ ≤ pieceWindow a b δ := by
  apply OpenInterval.le_iff_subset.2
  intro x hx
  change a - δ < x ∧ x < a + δ at hx
  change a - δ < x ∧ x < b + δ
  exact ⟨hx.1, lt_of_lt_of_le hx.2 (add_le_add_left hab δ)⟩

private theorem pointWindow_right_le_pieceWindow {a b δ : ℝ} (hab : a ≤ b) :
    pointWindow b δ ≤ pieceWindow a b δ := by
  apply OpenInterval.le_iff_subset.2
  intro x hx
  change b - δ < x ∧ x < b + δ at hx
  change a - δ < x ∧ x < b + δ
  exact ⟨lt_of_le_of_lt (sub_le_sub_right hab δ) hx.1, hx.2⟩

private theorem mem_pointWindow {t δ : ℝ} (hδ : 0 < δ) : t ∈ pointWindow t δ := by
  change t - δ < t ∧ t < t + δ
  constructor <;> linarith

private theorem height_cylinder_point_mem_window
    {n : ℕ} (S : CriticalValues n) (D : FiniteReebData.{u} n)
    (e : Fin n) (y : D.E e) (t : Icc (S.value e.castSucc) (S.value e.succ))
    {δ : ℝ} (hδ : 0 < δ) :
    (ofFiniteData D).height S ((ofFiniteData D).ofCylinder S e (y, t)) ∈
      toOpens (pointWindow (t : ℝ) δ) := by
  change (t : ℝ) ∈ pointWindow (t : ℝ) δ
  exact mem_pointWindow hδ

private theorem height_vertex_point_mem_window
    {n : ℕ} (S : CriticalValues n) (D : FiniteReebData.{u} n)
    (i : Fin (n + 1)) (v : D.V i) {δ : ℝ} (hδ : 0 < δ) :
    (ofFiniteData D).height S ((ofFiniteData D).ofVertex S i v) ∈
      toOpens (pointWindow (S.value i) δ) := by
  change S.value i ∈ pointWindow (S.value i) δ
  exact mem_pointWindow hδ

private theorem mem_pieceWindow_of_mem_Icc {a b δ t : ℝ} (hδ : 0 < δ)
    (ht : t ∈ Icc a b) : t ∈ pieceWindow a b δ := by
  change a - δ < t ∧ t < b + δ
  constructor <;> linarith [ht.1, ht.2]

private theorem pieceWindow_radius {a b δ radius t s : ℝ} (hwidth : b - a ≤ δ)
    (ht : t ∈ Icc a b) (hs : s ∈ pieceWindow a b δ) (hdiam : 2 * δ ≤ radius) :
    |s - t| ≤ radius := by
  change a - δ < s ∧ s < b + δ at hs
  rw [abs_le]
  constructor <;> linarith [ht.1, ht.2]

private def uniformCutCoord (a b : ℝ) (m : ℕ) (i : Fin (m + 1)) : ℝ :=
  a + (i.val : ℝ) * ((b - a) / (m : ℝ))

private theorem uniformCutCoord_zero (a b : ℝ) (m : ℕ) :
    uniformCutCoord a b m 0 = a := by
  simp [uniformCutCoord]

private theorem uniformCutCoord_last {a b : ℝ} {m : ℕ} (hm : 0 < m) :
    uniformCutCoord a b m (Fin.last m) = b := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  simp only [uniformCutCoord, Fin.val_last]
  field_simp
  ring

private theorem uniformCutCoord_strictMono {a b : ℝ} {m : ℕ} (hab : a < b)
    (hm : 0 < m) : StrictMono (uniformCutCoord a b m) := by
  intro i j hij
  have hval : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
  have hstep : 0 < (b - a) / (m : ℝ) :=
    div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hm)
  simpa [uniformCutCoord] using add_lt_add_left (mul_lt_mul_of_pos_right hval hstep) a

private theorem uniformCutCoord_step {a b : ℝ} (m : ℕ) (i : Fin m) :
    uniformCutCoord a b m i.succ - uniformCutCoord a b m i.castSucc =
      (b - a) / (m : ℝ) := by
  simp only [uniformCutCoord, Fin.val_succ, Fin.val_castSucc, Nat.cast_succ]
  ring

private def uniformCuts {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 0 < m) :
    Fin (m + 1) → Icc a b := fun i =>
  ⟨uniformCutCoord a b m i, by
    have hstep : 0 < (b - a) / (m : ℝ) :=
      div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hm)
    have hi0 : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
    have him : (i.val : ℝ) ≤ (m : ℝ) := by exact_mod_cast Fin.le_last i
    constructor
    · dsimp [uniformCutCoord]
      exact le_add_of_nonneg_right (mul_nonneg hi0 hstep.le)
    · dsimp [uniformCutCoord]
      have hmul := mul_le_mul_of_nonneg_right him hstep.le
      have hcancel : (m : ℝ) * ((b - a) / (m : ℝ)) = b - a := by
        field_simp
      rw [hcancel] at hmul
      linarith⟩

private theorem uniformCuts_strictMono {a b : ℝ} {m : ℕ} (hab : a < b)
    (hm : 0 < m) : StrictMono (fun i : Fin (m + 1) =>
      (uniformCuts hab hm i : ℝ)) := by
  simpa [uniformCuts] using uniformCutCoord_strictMono hab hm

private theorem uniformCuts_first {a b : ℝ} {m : ℕ} (hab : a < b) (hm : 0 < m) :
    uniformCuts hab hm 0 = ⟨a, le_rfl, hab.le⟩ := by
  apply Subtype.ext
  exact uniformCutCoord_zero a b m

private theorem uniformCuts_last {a b : ℝ} {m : ℕ} (hab : a < b) (hm : 0 < m) :
    uniformCuts hab hm (Fin.last m) = ⟨b, hab.le, le_rfl⟩ := by
  apply Subtype.ext
  exact uniformCutCoord_last hm

private theorem uniformCuts_width {a b δ : ℝ} {m : ℕ} (hab : a < b) (hm : 0 < m)
    (hspan : b - a ≤ (m : ℝ) * δ) (i : Fin m) :
    (uniformCuts hab hm i.succ : ℝ) - (uniformCuts hab hm i.castSucc : ℝ) ≤ δ := by
  change uniformCutCoord a b m i.succ - uniformCutCoord a b m i.castSucc ≤ δ
  rw [uniformCutCoord_step]
  apply (div_le_iff₀ (Nat.cast_pos.mpr hm)).2
  nlinarith [hspan]

private theorem mem_toOpens_thicken_mono {Y : Type u} [TopologicalSpace Y]
    (g : C(Y, ℝ)) (ε : ℝ≥0) {window J : OpenInterval} (hIJ : window ≤ J) {y : Y}
    (hy : g y ∈ toOpens (thicken ε window)) : g y ∈ toOpens (thicken ε J) :=
  (toOpens_monotone (thicken_mono hIJ)) hy

private noncomputable def pathSubtype {X : Type u} [TopologicalSpace X] (f : C(X, ℝ))
    {window : OpenInterval} {x y : X} (γ : Path x y)
    (hγ : ∀ t, f (γ t) ∈ toOpens window) :
    Path (⟨x, by simpa [γ.source] using hγ 0⟩ : {x : X // f x ∈ toOpens window})
      (⟨y, by simpa [γ.target] using hγ 1⟩ : {x : X // f x ∈ toOpens window}) where
  toFun t := ⟨γ t, hγ t⟩
  continuous_toFun := γ.continuous.subtype_mk _
  source' := by apply Subtype.ext; exact γ.source
  target' := by apply Subtype.ext; exact γ.target

private theorem mk_eq_mk_of_path {X : Type u} [TopologicalSpace X]
    (f : C(X, ℝ)) (J : OpenInterval) {x y : X}
    (hx : f x ∈ toOpens J) (hy : f y ∈ toOpens J)
    (γ : Path x y) (hγ : ∀ t, f (γ t) ∈ toOpens J) :
    (ZerothHomotopy.mk (⟨x, hx⟩ : {x : X // f x ∈ toOpens J}) :
      ZerothHomotopy {x : X // f x ∈ toOpens J}) =
      ZerothHomotopy.mk (⟨y, hy⟩ : {x : X // f x ∈ toOpens J}) := by
  let p := pathSubtype f (window := J) γ hγ
  have p' : Path (⟨x, hx⟩ : {x : X // f x ∈ toOpens J})
      (⟨y, hy⟩ : {x : X // f x ∈ toOpens J}) :=
    p.cast (by apply Subtype.ext; rfl) (by apply Subtype.ext; rfl)
  exact ZerothHomotopy.sound p'

private theorem exists_path_of_mk_eq_mk {X : Type u} [TopologicalSpace X]
    (f : C(X, ℝ)) (J : OpenInterval) {x y : X}
    (hx : f x ∈ toOpens J) (hy : f y ∈ toOpens J)
    (h : (ZerothHomotopy.mk (⟨x, hx⟩ : {x : X // f x ∈ toOpens J}) :
      ZerothHomotopy {x : X // f x ∈ toOpens J}) =
      ZerothHomotopy.mk (⟨y, hy⟩ : {x : X // f x ∈ toOpens J})) :
    ∃ γ : Path x y, ∀ t, f (γ t) ∈ toOpens J := by
  let p : Path (⟨x, hx⟩ : {x : X // f x ∈ toOpens J})
      (⟨y, hy⟩ : {x : X // f x ∈ toOpens J}) := (Quotient.exact h).somePath
  refine ⟨p.map continuous_subtype_val, ?_⟩
  intro t
  exact (p t).property

private theorem alpha_naturality_at
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, ℝ)} {g : C(Y, ℝ)} {ε : ℝ≥0}
    (α : intervalComponents f ⟶ (smoothing ε).obj (intervalComponents g))
    {window J : OpenInterval} (hIJ : window ≤ J) (x : X) (hx : f x ∈ toOpens window) :
    (intervalComponents g).map (homOfLE (thicken_mono hIJ))
        (α.app window (ZerothHomotopy.mk ⟨x, hx⟩)) =
      α.app J (ZerothHomotopy.mk ⟨x, (toOpens_monotone hIJ) hx⟩) := by
  change ((smoothing ε).obj (intervalComponents g)).map (homOfLE hIJ)
      (α.app window (ZerothHomotopy.mk ⟨x, hx⟩)) = _
  exact (NatTrans.naturality_apply α (homOfLE hIJ) _).symm

private theorem exists_alpha_representative
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, ℝ)} {g : C(Y, ℝ)} {ε : ℝ≥0}
    (α : intervalComponents f ⟶ (smoothing ε).obj (intervalComponents g))
    (window : OpenInterval) (x : X) (hx : f x ∈ toOpens window) :
    ∃ y : Y, ∃ hy : g y ∈ toOpens (thicken ε window),
      ZerothHomotopy.mk (⟨y, hy⟩ : {y : Y // g y ∈ toOpens (thicken ε window)}) =
        α.app window (ZerothHomotopy.mk ⟨x, hx⟩) := by
  obtain ⟨z, hz⟩ := ZerothHomotopy.mk_surjective
    (α.app window (ZerothHomotopy.mk ⟨x, hx⟩))
  exact ⟨z.1, z.2, hz⟩

private theorem component_mk_congr {Z : Type u} [TopologicalSpace Z]
    {x y : Z} (hxy : x = y) : ZerothHomotopy.mk x = ZerothHomotopy.mk y :=
  congrArg ZerothHomotopy.mk hxy

private noncomputable def intervalSegmentPath {X : Type u} [TopologicalSpace X]
    {a b : ℝ} (f : C(Icc a b, X)) (s t : Icc a b) (hst : s ≤ t) :
    Path (f s) (f t) where
  toFun u := f (Icc.convexComb s t u)
  continuous_toFun := f.continuous.comp (Icc.continuous_convexComb s t)
  source' := by simp
  target' := by simp

private def cylinderLineMap {n : ℕ} (S : CriticalValues n)
    (D : FiniteReebData.{u} n) (e : Fin n) (y : D.E e) :
    C(Icc (S.value e.castSucc) (S.value e.succ), FiniteRealization S D) := by
  let P := ofFiniteData D
  exact ⟨fun t => P.ofCylinder S e (y, t), by
    exact (P.continuous_ofCylinder S e).comp
      (continuous_const.prodMk continuous_id)⟩

private structure EdgeFollowerChoice
    {n : ℕ} {Y : Type u} [TopologicalSpace Y]
    (S : CriticalValues n) (D : FiniteReebData.{u} n)
    (g : C(Y, ℝ)) (ε : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) (m : ℕ) (hm : 0 < m)
    (α : intervalComponents ((ofFiniteData D).height S) ⟶
      (smoothing ε).obj (intervalComponents g)) (vertex : ∀ i, D.V i → Y)
    (e : Fin n) (y : D.E e) where
  cut : Fin (m + 1) → Icc (S.value e.castSucc) (S.value e.succ)
  cut_strict : StrictMono (fun i => (cut i : ℝ))
  cut_first : cut 0 = ⟨S.value e.castSucc, le_rfl, (S.value_castSucc_lt_succ e).le⟩
  cut_last : cut (Fin.last m) = ⟨S.value e.succ, (S.value_castSucc_lt_succ e).le, le_rfl⟩
  width : ∀ i : Fin m, (cut i.succ : ℝ) - (cut i.castSucc : ℝ) ≤ δ
  point : Fin (m + 1) → Y
  point_first : point 0 = vertex e.castSucc (D.left e y)
  point_last : point (Fin.last m) = vertex e.succ (D.right e y)
  point_mem : ∀ i, g (point i) ∈ toOpens (thicken ε (pointWindow (cut i : ℝ) δ))
  point_class : ∀ i,
    ZerothHomotopy.mk (⟨point i, point_mem i⟩ :
      {z : Y // g z ∈ toOpens (thicken ε (pointWindow (cut i : ℝ) δ))}) =
      α.app (pointWindow (cut i : ℝ) δ)
        (ZerothHomotopy.mk ⟨(ofFiniteData D).ofCylinder S e (y, cut i),
          height_cylinder_point_mem_window S D e y (cut i) hδ⟩)
  path : ∀ i : Fin m, Path
    (⟨point i.castSucc,
      mem_toOpens_thicken_mono g ε
        (pointWindow_le_pieceWindow (cut_strict.monotone
          (Fin.castSucc_le_succ i))) (point_mem i.castSucc)⟩ :
      {z : Y // g z ∈ toOpens (thicken ε
        (pieceWindow (cut i.castSucc : ℝ) (cut i.succ : ℝ) δ))})
    (⟨point i.succ,
      mem_toOpens_thicken_mono g ε
        (pointWindow_right_le_pieceWindow (cut_strict.monotone
          (Fin.castSucc_le_succ i))) (point_mem i.succ)⟩ :
      {z : Y // g z ∈ toOpens (thicken ε
        (pieceWindow (cut i.castSucc : ℝ) (cut i.succ : ℝ) δ))})
  edgeMap : C(Icc (S.value e.castSucc) (S.value e.succ), Y)
  edgeMap_cut : ∀ i, edgeMap (cut i) = point i
  edgeMap_piece : ∀ t : Icc (S.value e.castSucc) (S.value e.succ),
    ∃ i : Fin m, (cut i.castSucc : ℝ) ≤ (t : ℝ) ∧
      (t : ℝ) ≤ (cut i.succ : ℝ) ∧
      ∃ u : unitInterval, (path i u).1 = edgeMap t

private structure FiniteFollowerChoices
    {n : ℕ} {Y : Type u} [TopologicalSpace Y]
    (S : CriticalValues n) (D : FiniteReebData.{u} n)
    (g : C(Y, ℝ)) (ε : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) (m : ℕ) (hm : 0 < m)
    (α : intervalComponents ((ofFiniteData D).height S) ⟶
      (smoothing ε).obj (intervalComponents g)) where
  vertex : ∀ i, D.V i → Y
  vertex_mem : ∀ i v, g (vertex i v) ∈ toOpens
    (thicken ε (pointWindow (S.value i) δ))
  vertex_class : ∀ i v,
    ZerothHomotopy.mk (⟨vertex i v, vertex_mem i v⟩ :
      {z : Y // g z ∈ toOpens (thicken ε (pointWindow (S.value i) δ))}) =
      α.app (pointWindow (S.value i) δ)
        (ZerothHomotopy.mk ⟨(ofFiniteData D).ofVertex S i v,
          height_vertex_point_mem_window S D i v hδ⟩)
  edge : ∀ e y, EdgeFollowerChoice S D g ε δ hδ m hm α vertex e y

private theorem exists_edgeFollowerChoice
    {n : ℕ} {Y : Type u} [TopologicalSpace Y]
    (S : CriticalValues n) (D : FiniteReebData.{u} n)
    (g : C(Y, ℝ)) (ε : ℝ≥0) (δ : ℝ) (hδ : 0 < δ)
    (m : ℕ) (hm : 0 < m) (hspan : S.value (Fin.last n) - S.value 0 ≤ (m : ℝ) * δ)
    (α : intervalComponents ((ofFiniteData D).height S) ⟶
      (smoothing ε).obj (intervalComponents g))
    (vertex : ∀ i, D.V i → Y)
    (hvertex_mem : ∀ i v, g (vertex i v) ∈ toOpens
      (thicken ε (pointWindow (S.value i) δ)))
    (hvertex_class : ∀ i v,
      ZerothHomotopy.mk (⟨vertex i v, hvertex_mem i v⟩ :
        {z : Y // g z ∈ toOpens (thicken ε (pointWindow (S.value i) δ))}) =
        α.app (pointWindow (S.value i) δ)
          (ZerothHomotopy.mk ⟨(ofFiniteData D).ofVertex S i v,
            height_vertex_point_mem_window S D i v hδ⟩))
    (e : Fin n) (y : D.E e) :
    ∃ c : EdgeFollowerChoice S D g ε δ hδ m hm α vertex e y, True := by
  let P := ofFiniteData D
  have hab : S.value e.castSucc < S.value e.succ := S.value_castSucc_lt_succ e
  have hleft : S.value 0 ≤ S.value e.castSucc :=
    S.strictMono.monotone (Fin.zero_le e.castSucc)
  have hright : S.value e.succ ≤ S.value (Fin.last n) :=
    S.strictMono.monotone (Fin.le_last e.succ)
  have hspan' : S.value e.succ - S.value e.castSucc ≤
      S.value (Fin.last n) - S.value 0 := by linarith
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm
  have hwidthSpan : S.value e.succ - S.value e.castSucc ≤ (m : ℝ) * δ :=
    hspan'.trans hspan
  let linearCut := uniformCuts hab hm
  have hlastNe : (Fin.last m : Fin (m + 1)) ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  let cut : Fin (m + 1) → Icc (S.value e.castSucc) (S.value e.succ) := fun i =>
    if h0 : i.val = 0 then ⟨S.value e.castSucc, le_rfl, hab.le⟩
    else if hlast : i.val = m then ⟨S.value e.succ, hab.le, le_rfl⟩
    else linearCut i
  have hcutEq : ∀ i, cut i = linearCut i := by
    intro i
    by_cases h0 : i.val = 0
    · have hi : i = 0 := Fin.ext h0
      subst i
      simp [cut, linearCut, uniformCuts_first]
    · by_cases hlast : i.val = m
      · have hi : i = Fin.last m := Fin.ext hlast
        subst i
        simp [cut, linearCut, uniformCuts_last, hm0]
      · simp only [cut, dif_neg h0, dif_neg hlast]
  have hcut : StrictMono (fun i : Fin (m + 1) => (cut i : ℝ)) := by
    intro i j hij
    have h := uniformCuts_strictMono hab hm hij
    have hi := congrArg (fun q : Icc (S.value e.castSucc) (S.value e.succ) => (q : ℝ))
      (hcutEq i)
    have hj := congrArg (fun q : Icc (S.value e.castSucc) (S.value e.succ) => (q : ℝ))
      (hcutEq j)
    change (cut i : ℝ) < (cut j : ℝ)
    rw [hi, hj]
    exact h
  have hfirst : cut 0 = ⟨S.value e.castSucc, le_rfl, hab.le⟩ := by
    simp [cut]
  have hlast : cut (Fin.last m) = ⟨S.value e.succ, hab.le, le_rfl⟩ := by
    simp [cut, hm0]
  have hwidth : ∀ i : Fin m, (cut i.succ : ℝ) - (cut i.castSucc : ℝ) ≤ δ := by
    intro i
    have h := uniformCuts_width hab hm hwidthSpan i
    have hleft := congrArg (fun q : Icc (S.value e.castSucc) (S.value e.succ) => (q : ℝ))
      (hcutEq i.castSucc)
    have hright := congrArg (fun q : Icc (S.value e.castSucc) (S.value e.succ) => (q : ℝ))
      (hcutEq i.succ)
    rw [hleft, hright]
    exact h
  let src : Fin (m + 1) → FiniteRealization S D := fun i =>
    P.ofCylinder S e (y, cut i)
  have hsrcmem : ∀ i, (S.value e.castSucc ≤ (cut i : ℝ)) ∧
      (cut i : ℝ) ≤ S.value e.succ := fun i => (cut i).2
  have hrep : ∀ i : Fin (m + 1), ∃ z : Y,
      ∃ hz : g z ∈ toOpens (thicken ε (pointWindow (cut i : ℝ) δ)),
      ZerothHomotopy.mk (⟨z, hz⟩ :
        {z : Y // g z ∈ toOpens (thicken ε (pointWindow (cut i : ℝ) δ))}) =
      α.app (pointWindow (cut i : ℝ) δ)
        (ZerothHomotopy.mk ⟨src i, height_cylinder_point_mem_window S D e y (cut i) hδ⟩) := by
    intro i
    exact exists_alpha_representative α (pointWindow (cut i : ℝ) δ) (src i) (by
      exact height_cylinder_point_mem_window S D e y (cut i) hδ)
  choose arbitraryPoint arbitraryPoint_mem arbitraryPoint_class using hrep
  let point : Fin (m + 1) → Y := fun i =>
    if h0 : i = 0 then vertex e.castSucc (D.left e y)
    else if hlast : i = Fin.last m then vertex e.succ (D.right e y)
    else arbitraryPoint i
  have hpoint_first : point 0 = vertex e.castSucc (D.left e y) := by simp [point]
  have hpoint_last : point (Fin.last m) = vertex e.succ (D.right e y) := by
    simp [point, hlastNe]
  have hpoint_mem : ∀ i, g (point i) ∈
      toOpens (thicken ε (pointWindow (cut i : ℝ) δ)) := by
    intro i
    by_cases h0 : i = 0
    · subst i
      simpa [point, cut, hfirst, Ne.symm hlastNe, hm0] using
        hvertex_mem e.castSucc (D.left e y)
    · by_cases hlasti : i = Fin.last m
      · subst i
        simpa [point, cut, hlast, hm0] using hvertex_mem e.succ (D.right e y)
      · simpa [point, cut, h0, hlasti, hm0] using arbitraryPoint_mem i
  have hpoint_class : ∀ i,
      ZerothHomotopy.mk (⟨point i, hpoint_mem i⟩ :
        {z : Y // g z ∈ toOpens (thicken ε (pointWindow (cut i : ℝ) δ))}) =
      α.app (pointWindow (cut i : ℝ) δ)
        (ZerothHomotopy.mk ⟨src i, height_cylinder_point_mem_window S D e y (cut i) hδ⟩) := by
    intro i
    by_cases h0 : i = 0
    · subst i
      have hcut : cut 0 = segBot S e := by
        apply Subtype.ext
        simpa [segBot] using congrArg Subtype.val hfirst
      have hsrc : src 0 = (ofFiniteData D).ofVertex S e.castSucc (D.left e y) := by
        change (ofFiniteData D).ofCylinder S e (y, cut 0) =
          (ofFiniteData D).ofVertex S e.castSucc (D.left e y)
        rw [hcut]
        calc
          _ = (ofFiniteData D).ofVertex S e.castSucc
              ((ofFiniteData D).left e y) := (ofFiniteData D).ofCylinder_segBot S e y
          _ = _ := by rw [ofFiniteData_left_apply]
      have hsrcMem : P.height S (src 0) ∈
          toOpens (pointWindow (S.value e.castSucc) δ) := by
        simpa only [src, hfirst] using
          height_cylinder_point_mem_window S D e y (cut 0) hδ
      have hsrcClass :
          ZerothHomotopy.mk (⟨(ofFiniteData D).ofVertex S e.castSucc (D.left e y),
            height_vertex_point_mem_window S D e.castSucc (D.left e y) hδ⟩ :
            {x : FiniteRealization S D // P.height S x ∈
              toOpens (pointWindow (S.value e.castSucc) δ)}) =
          ZerothHomotopy.mk (⟨src 0, hsrcMem⟩ :
            {x : FiniteRealization S D // P.height S x ∈
              toOpens (pointWindow (S.value e.castSucc) δ)}) := by
        apply component_mk_congr
        apply Subtype.ext
        exact hsrc.symm
      have hclass := (hvertex_class e.castSucc (D.left e y)).trans
        (congrArg (α.app (pointWindow (S.value e.castSucc) δ))
          hsrcClass)
      have hwindow : pointWindow (cut 0 : ℝ) δ =
          pointWindow (S.value e.castSucc) δ :=
        congrArg (fun r : ℝ => pointWindow r δ) (congrArg Subtype.val hfirst)
      cases hwindow
      exact hclass
    · by_cases hlasti : i = Fin.last m
      · subst i
        have hcut : cut (Fin.last m) = segTop S e := by
          apply Subtype.ext
          simpa [segTop] using congrArg Subtype.val hlast
        have hsrc : src (Fin.last m) =
            (ofFiniteData D).ofVertex S e.succ (D.right e y) := by
          change (ofFiniteData D).ofCylinder S e (y, cut (Fin.last m)) =
            (ofFiniteData D).ofVertex S e.succ (D.right e y)
          rw [hcut]
          calc
            _ = (ofFiniteData D).ofVertex S e.succ
                ((ofFiniteData D).right e y) := (ofFiniteData D).ofCylinder_segTop S e y
            _ = _ := by rw [ofFiniteData_right_apply]
        have hsrcMem : P.height S (src (Fin.last m)) ∈
            toOpens (pointWindow (S.value e.succ) δ) := by
          simpa only [src, hlast] using
            height_cylinder_point_mem_window S D e y (cut (Fin.last m)) hδ
        have hsrcClass :
          ZerothHomotopy.mk (⟨(ofFiniteData D).ofVertex S e.succ (D.right e y),
              height_vertex_point_mem_window S D e.succ (D.right e y) hδ⟩ :
              {x : FiniteRealization S D // P.height S x ∈
                toOpens (pointWindow (S.value e.succ) δ)}) =
            ZerothHomotopy.mk (⟨src (Fin.last m), hsrcMem⟩ :
              {x : FiniteRealization S D // P.height S x ∈
                toOpens (pointWindow (S.value e.succ) δ)}) := by
          apply component_mk_congr
          apply Subtype.ext
          exact hsrc.symm
        have hclass := (hvertex_class e.succ (D.right e y)).trans
          (congrArg (α.app (pointWindow (S.value e.succ) δ))
            hsrcClass)
        let cutWindow := pointWindow (cut (Fin.last m) : ℝ) δ
        let vertexWindow := pointWindow (S.value e.succ) δ
        have hcenter : (cut (Fin.last m) : ℝ) = S.value e.succ :=
          congrArg Subtype.val hlast
        have hJI : vertexWindow ≤ cutWindow := by
          apply OpenInterval.le_iff_subset.2
          intro z hz
          change S.value e.succ - δ < z ∧ z < S.value e.succ + δ at hz
          change (cut (Fin.last m) : ℝ) - δ < z ∧
            z < (cut (Fin.last m) : ℝ) + δ
          rw [hcenter]
          exact hz
        have hvertexMemI : g (vertex e.succ (D.right e y)) ∈
            toOpens (thicken ε cutWindow) :=
          mem_toOpens_thicken_mono g ε hJI (hvertex_mem e.succ (D.right e y))
        have hmapVertex :
            (intervalComponents g).map (homOfLE (thicken_mono hJI))
              (ZerothHomotopy.mk ⟨vertex e.succ (D.right e y),
                hvertex_mem e.succ (D.right e y)⟩) =
            ZerothHomotopy.mk (⟨point (Fin.last m), hpoint_mem (Fin.last m)⟩ :
              {z : Y // g z ∈ toOpens (thicken ε cutWindow)}) := by
          calc
            _ = ZerothHomotopy.mk ⟨vertex e.succ (D.right e y), hvertexMemI⟩ :=
              intervalComponents_map_mk g (homOfLE (thicken_mono hJI))
                ⟨vertex e.succ (D.right e y), hvertex_mem e.succ (D.right e y)⟩
            _ = _ := component_mk_congr (Subtype.ext hpoint_last.symm)
        have hsrcMappedMem : P.height S (src (Fin.last m)) ∈ toOpens cutWindow :=
          (toOpens_monotone hJI) hsrcMem
        have hsrcCutMem : P.height S (src (Fin.last m)) ∈ toOpens cutWindow := by
          exact height_cylinder_point_mem_window S D e y (cut (Fin.last m)) hδ
        have hsrcEq :
            ZerothHomotopy.mk (⟨src (Fin.last m), hsrcMappedMem⟩ :
              {x : FiniteRealization S D // P.height S x ∈ toOpens cutWindow}) =
            ZerothHomotopy.mk (⟨src (Fin.last m), hsrcCutMem⟩ :
              {x : FiniteRealization S D // P.height S x ∈ toOpens cutWindow}) := by
          exact component_mk_congr (Subtype.ext rfl)
        have hnat := alpha_naturality_at α hJI (src (Fin.last m)) hsrcMem
        have hclassMap :
            (intervalComponents g).map (homOfLE (thicken_mono hJI))
              (ZerothHomotopy.mk ⟨vertex e.succ (D.right e y),
                hvertex_mem e.succ (D.right e y)⟩) =
            (intervalComponents g).map (homOfLE (thicken_mono hJI))
              (α.app vertexWindow
                (ZerothHomotopy.mk ⟨src (Fin.last m), hsrcMem⟩)) := by
          change ((smoothing ε).obj (intervalComponents g)).map (homOfLE hJI)
            (ZerothHomotopy.mk ⟨vertex e.succ (D.right e y),
              hvertex_mem e.succ (D.right e y)⟩) =
            ((smoothing ε).obj (intervalComponents g)).map (homOfLE hJI)
              (α.app vertexWindow (ZerothHomotopy.mk ⟨src (Fin.last m), hsrcMem⟩))
          exact congrArg
            (fun q => ((smoothing ε).obj (intervalComponents g)).map (homOfLE hJI) q)
            hclass
        exact ((hmapVertex.symm.trans hclassMap).trans hnat).trans
          (congrArg (α.app cutWindow) hsrcEq)
      · simpa [point, cut, h0, hlasti, hm0] using arbitraryPoint_class i
  have hpath : ∀ i : Fin m,
      ∃ γ : Path
        (⟨point i.castSucc,
          mem_toOpens_thicken_mono g ε
            (pointWindow_le_pieceWindow (hcut.monotone (Fin.castSucc_le_succ i)))
            (hpoint_mem i.castSucc)⟩ :
          {z : Y // g z ∈ toOpens (thicken ε
            (pieceWindow (cut i.castSucc : ℝ) (cut i.succ : ℝ) δ))})
        (⟨point i.succ,
          mem_toOpens_thicken_mono g ε
            (pointWindow_right_le_pieceWindow (hcut.monotone (Fin.castSucc_le_succ i)))
            (hpoint_mem i.succ)⟩ :
          {z : Y // g z ∈ toOpens (thicken ε
            (pieceWindow (cut i.castSucc : ℝ) (cut i.succ : ℝ) δ))}), True := by
    intro i
    let J := pieceWindow (cut i.castSucc : ℝ) (cut i.succ : ℝ) δ
    have hN0 : pointWindow (cut i.castSucc : ℝ) δ ≤ J :=
      pointWindow_le_pieceWindow (hcut.monotone (Fin.castSucc_le_succ i))
    have hN1 : pointWindow (cut i.succ : ℝ) δ ≤ J :=
      pointWindow_right_le_pieceWindow (hcut.monotone (Fin.castSucc_le_succ i))
    have hstep : i.castSucc < i.succ := Fin.castSucc_lt_succ
    let hsrcpath := intervalSegmentPath (cylinderLineMap S D e y)
      (cut i.castSucc) (cut i.succ) (le_of_lt (hcut hstep))
    have hsrcpath_mem : ∀ t, P.height S (hsrcpath t) ∈ toOpens J := by
      intro t
      have hlow := Icc.le_convexComb (le_of_lt (hcut hstep)) t
      have hhigh := Icc.convexComb_le (le_of_lt (hcut hstep)) t
      change (cut i.castSucc : ℝ) - δ <
          P.height S (hsrcpath t) ∧ P.height S (hsrcpath t) <
            (cut i.succ : ℝ) + δ
      have hheight : P.height S (hsrcpath t) =
          (Icc.convexComb (cut i.castSucc) (cut i.succ) t : ℝ) := by
        change P.height S (P.ofCylinder S e
          (y, Icc.convexComb (cut i.castSucc) (cut i.succ) t)) = _
        rw [P.height_ofCylinder]
      have hlowReal : (cut i.castSucc : ℝ) ≤
          (Icc.convexComb (cut i.castSucc) (cut i.succ) t : ℝ) := by
        exact_mod_cast hlow
      have hhighReal : (Icc.convexComb (cut i.castSucc) (cut i.succ) t : ℝ) ≤
          (cut i.succ : ℝ) := by
        exact_mod_cast hhigh
      rw [hheight]
      constructor <;> linarith [hlowReal, hhighReal, hδ]
    have hsrcStartCast : src i.castSucc = cylinderLineMap S D e y (cut i.castSucc) := by
      rfl
    have hsrcFinishCast : src i.succ = cylinderLineMap S D e y (cut i.succ) := by
      rfl
    let hsrcpath' : Path (src i.castSucc) (src i.succ) :=
      hsrcpath.cast hsrcStartCast hsrcFinishCast
    have hsrcpath_mem' : ∀ t, P.height S (hsrcpath' t) ∈ toOpens J := by
      intro t
      change P.height S (hsrcpath t) ∈ toOpens J
      exact hsrcpath_mem t
    have hsrcStartMem : P.height S (src i.castSucc) ∈ toOpens J := by
      simpa using hsrcpath_mem' 0
    have hsrcFinishMem : P.height S (src i.succ) ∈ toOpens J := by
      simpa using hsrcpath_mem' 1
    have hsrcEq :
        ZerothHomotopy.mk (⟨src i.castSucc, hsrcStartMem⟩ :
          {x : FiniteRealization S D // P.height S x ∈ toOpens J}) =
        ZerothHomotopy.mk (⟨src i.succ, hsrcFinishMem⟩ :
          {x : FiniteRealization S D // P.height S x ∈ toOpens J}) := by
      exact mk_eq_mk_of_path (P.height S) J hsrcStartMem hsrcFinishMem
        hsrcpath' hsrcpath_mem'
    have hnat0 := alpha_naturality_at α hN0 (src i.castSucc)
      (height_cylinder_point_mem_window S D e y (cut i.castSucc) hδ)
    have hnat1 := alpha_naturality_at α hN1 (src i.succ)
      (height_cylinder_point_mem_window S D e y (cut i.succ) hδ)
    have hrep0 := hpoint_class i.castSucc
    have hrep1 := hpoint_class i.succ
    have hclass :
        ZerothHomotopy.mk (⟨point i.castSucc,
          mem_toOpens_thicken_mono g ε hN0 (hpoint_mem i.castSucc)⟩ :
          {z : Y // g z ∈ toOpens (thicken ε J)}) =
        ZerothHomotopy.mk (⟨point i.succ,
          mem_toOpens_thicken_mono g ε hN1 (hpoint_mem i.succ)⟩ :
          {z : Y // g z ∈ toOpens (thicken ε J)}) := by
      have hleft : α.app J
          (ZerothHomotopy.mk ⟨src i.castSucc,
            (toOpens_monotone hN0)
              (height_cylinder_point_mem_window S D e y (cut i.castSucc) hδ)⟩) =
          ZerothHomotopy.mk (⟨point i.castSucc,
            mem_toOpens_thicken_mono g ε hN0 (hpoint_mem i.castSucc)⟩ :
            {z : Y // g z ∈ toOpens (thicken ε J)}) := by
        calc
          _ = (intervalComponents g).map (homOfLE (thicken_mono hN0))
              (α.app (pointWindow (cut i.castSucc : ℝ) δ)
                (ZerothHomotopy.mk ⟨src i.castSucc,
                  height_cylinder_point_mem_window S D e y (cut i.castSucc) hδ⟩)) := hnat0.symm
          _ = (intervalComponents g).map (homOfLE (thicken_mono hN0))
              (ZerothHomotopy.mk ⟨point i.castSucc, hpoint_mem i.castSucc⟩) :=
                congrArg _ hrep0.symm
          _ = _ := by
            change (intervalComponents g).map (homOfLE (thicken_mono hN0))
              (ZerothHomotopy.mk ⟨point i.castSucc, hpoint_mem i.castSucc⟩) = _
            exact intervalComponents_map_mk g (homOfLE (thicken_mono hN0))
              ⟨point i.castSucc, hpoint_mem i.castSucc⟩
      have hright : α.app J
          (ZerothHomotopy.mk ⟨src i.succ,
            (toOpens_monotone hN1)
              (height_cylinder_point_mem_window S D e y (cut i.succ) hδ)⟩) =
          ZerothHomotopy.mk (⟨point i.succ,
            mem_toOpens_thicken_mono g ε hN1 (hpoint_mem i.succ)⟩ :
            {z : Y // g z ∈ toOpens (thicken ε J)}) := by
        calc
          _ = (intervalComponents g).map (homOfLE (thicken_mono hN1))
              (α.app (pointWindow (cut i.succ : ℝ) δ)
                (ZerothHomotopy.mk ⟨src i.succ,
                  height_cylinder_point_mem_window S D e y (cut i.succ) hδ⟩)) := hnat1.symm
          _ = (intervalComponents g).map (homOfLE (thicken_mono hN1))
              (ZerothHomotopy.mk ⟨point i.succ, hpoint_mem i.succ⟩) :=
                congrArg _ hrep1.symm
          _ = _ := by
            change (intervalComponents g).map (homOfLE (thicken_mono hN1))
              (ZerothHomotopy.mk ⟨point i.succ, hpoint_mem i.succ⟩) = _
            exact intervalComponents_map_mk g (homOfLE (thicken_mono hN1))
              ⟨point i.succ, hpoint_mem i.succ⟩
      exact hleft.symm.trans
        ((congrArg (α.app J) hsrcEq).trans hright)
    obtain ⟨pathY, hpathY⟩ := exists_path_of_mk_eq_mk g (thicken ε J)
      (mem_toOpens_thicken_mono g ε hN0 (hpoint_mem i.castSucc))
      (mem_toOpens_thicken_mono g ε hN1 (hpoint_mem i.succ)) hclass
    let pathI := pathSubtype g (window := thicken ε J) pathY hpathY
    have pathI' : Path
        (⟨point i.castSucc,
          mem_toOpens_thicken_mono g ε hN0 (hpoint_mem i.castSucc)⟩ :
          {z : Y // g z ∈ toOpens (thicken ε J)})
        (⟨point i.succ,
          mem_toOpens_thicken_mono g ε hN1 (hpoint_mem i.succ)⟩ :
          {z : Y // g z ∈ toOpens (thicken ε J)}) :=
      pathI.cast (by apply Subtype.ext; rfl) (by apply Subtype.ext; rfl)
    exact ⟨pathI', True.intro⟩
  choose path hpath_spec using hpath
  let pathsY : ∀ i : Fin m, Path (point i.castSucc) (point i.succ) := fun i =>
    { toFun := fun t => (path i t).1
      continuous_toFun := continuous_subtype_val.comp (path i).continuous
      source' := by simpa using congrArg Subtype.val (path i).source
      target' := by simpa using congrArg Subtype.val (path i).target }
  obtain ⟨edgeMap, hmapCut, hmapPiece⟩ :=
    _root_.TDA.Reeb.exists_continuousMap_of_paths
      (le_of_lt hab) hm cut hcut hfirst hlast point pathsY
  refine ⟨⟨cut, hcut, hfirst, hlast, hwidth, point, hpoint_first, hpoint_last,
      hpoint_mem, hpoint_class,
      path, edgeMap, hmapCut, hmapPiece⟩, trivial⟩

private theorem exists_finiteFollowerChoices
    {n : ℕ} {Y : Type u} [TopologicalSpace Y]
    (S : CriticalValues n) (D : FiniteReebData.{u} n)
    (g : C(Y, ℝ)) (ε : ℝ≥0) (δ : ℝ) (hδ : 0 < δ)
    (m : ℕ) (hm : 0 < m) (hspan : S.value (Fin.last n) - S.value 0 ≤ (m : ℝ) * δ)
    (α : intervalComponents ((ofFiniteData D).height S) ⟶
      (smoothing ε).obj (intervalComponents g)) :
    ∃ c : FiniteFollowerChoices S D g ε δ hδ m hm α, True := by
  let P := ofFiniteData D
  have hvertexRep : ∀ i v, ∃ z : Y,
      ∃ hz : g z ∈ toOpens (thicken ε (pointWindow (S.value i) δ)),
      ZerothHomotopy.mk (⟨z, hz⟩ :
        {z : Y // g z ∈ toOpens (thicken ε (pointWindow (S.value i) δ))}) =
      α.app (pointWindow (S.value i) δ)
        (ZerothHomotopy.mk ⟨P.ofVertex S i v,
          height_vertex_point_mem_window S D i v hδ⟩) := by
    intro i v
    exact exists_alpha_representative α (pointWindow (S.value i) δ)
      (P.ofVertex S i v) (height_vertex_point_mem_window S D i v hδ)
  choose vertex vertex_mem vertex_class using hvertexRep
  have hvertex_mem : ∀ i v, g (vertex i v) ∈
      toOpens (thicken ε (pointWindow (S.value i) δ)) := vertex_mem
  have hvertex_class : ∀ i v,
      ZerothHomotopy.mk (⟨vertex i v, hvertex_mem i v⟩ :
        {z : Y // g z ∈ toOpens (thicken ε (pointWindow (S.value i) δ))}) =
      α.app (pointWindow (S.value i) δ)
        (ZerothHomotopy.mk ⟨P.ofVertex S i v,
          height_vertex_point_mem_window S D i v hδ⟩) := vertex_class
  choose edge hedge using fun e y => exists_edgeFollowerChoice S D g ε δ hδ m hm hspan α
    vertex hvertex_mem hvertex_class e y
  refine ⟨⟨vertex, hvertex_mem, hvertex_class, edge⟩, trivial⟩

private theorem continuous_intervalFollower
    {n : ℕ} {Y : Type u} [TopologicalSpace Y]
    (S : CriticalValues n) (D : FiniteReebData.{u} n)
    (g : C(Y, ℝ)) (ε sigma : ℝ≥0) (hσ : 0 < sigma)
    (α : intervalComponents ((ofFiniteData D).height S) ⟶
      (smoothing ε).obj (intervalComponents g)) :
    ∃ Φ : C(FiniteRealization S D, Y), followsWithin α Φ sigma := by
  obtain ⟨δ, hδeq⟩ : ∃ δ : ℝ, δ = (sigma : ℝ) / 2 := ⟨_, rfl⟩
  have hσreal : 0 < (sigma : ℝ) := by exact_mod_cast hσ
  have hδ : 0 < δ := by rw [hδeq]; exact half_pos hσreal
  have h2δ : 2 * δ = (sigma : ℝ) := by rw [hδeq]; ring
  have hdiam : 2 * δ ≤ (sigma : ℝ) := h2δ.le
  let span := S.value (Fin.last n) - S.value 0
  let m : ℕ := ⌊span / δ⌋₊ + 1
  have hm : 0 < m := Nat.succ_pos _
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm
  have hmRatio : span / δ < (m : ℝ) := by
    dsimp [m]
    exact_mod_cast Nat.lt_floor_add_one (span / δ)
  have hspan : span ≤ (m : ℝ) * δ := by
    exact ((div_lt_iff₀ hδ).mp hmRatio).le
  obtain ⟨choices, -⟩ := exists_finiteFollowerChoices S D g ε δ hδ m hm hspan α
  let P := ofFiniteData D
  let toFiniteEdge : ∀ e, P.E e → D.E e := fun e y => by
    change D.E e
    exact y
  let maps : P.CompatibleMaps S Y :=
    { vertex := fun i => ⟨choices.vertex i, continuous_bot⟩
      cylinder := fun e =>
        ⟨fun z => (choices.edge e (toFiniteEdge e z.1)).edgeMap z.2,
          continuous_prod_of_discrete_left.2 fun y =>
            (choices.edge e (toFiniteEdge e y)).edgeMap.continuous⟩
      segBot_eq := fun e y => by
        let c := choices.edge e (toFiniteEdge e y)
        have hcut : c.cut 0 = segBot S e := by
          apply Subtype.ext
          simpa [segBot] using congrArg Subtype.val c.cut_first
        calc
          c.edgeMap (segBot S e) = c.edgeMap (c.cut 0) := by rw [hcut]
          _ = c.point 0 := c.edgeMap_cut 0
          _ = choices.vertex e.castSucc (P.left e y) := by
            change c.point 0 = choices.vertex e.castSucc (D.left e (toFiniteEdge e y))
            exact c.point_first
      segTop_eq := fun e y => by
        let c := choices.edge e (toFiniteEdge e y)
        have hcut : c.cut (Fin.last m) = segTop S e := by
          apply Subtype.ext
          simpa [segTop] using congrArg Subtype.val c.cut_last
        calc
          c.edgeMap (segTop S e) = c.edgeMap (c.cut (Fin.last m)) := by rw [hcut]
          _ = c.point (Fin.last m) := c.edgeMap_cut (Fin.last m)
          _ = choices.vertex e.succ (P.right e y) := by
            change c.point (Fin.last m) = choices.vertex e.succ (D.right e (toFiniteEdge e y))
            exact c.point_last }
  let Φ := P.lift maps
  refine ⟨Φ, ?_⟩
  intro x
  obtain ⟨raw, rfl⟩ := P.quotMk_surjective S x
  rcases raw with ⟨i, v⟩ | ⟨e, y, t⟩
  · let window := pointWindow (S.value i) δ
    have hΦ : Φ (P.quotMk S (.inl ⟨i, v⟩)) = choices.vertex i v := by
      change (P.lift maps) (P.ofVertex S i v) = choices.vertex i v
      exact P.lift_ofVertex maps i v
    have hbound : ∀ s, s ∈ window →
        |s - P.height S (P.ofVertex S i v)| ≤ (sigma : ℝ) := by
      intro s hs
      have hs' : S.value i - δ < s ∧ s < S.value i + δ := by
        change S.value i - δ < s ∧ s < S.value i + δ at hs
        exact hs
      change |s - P.height S (P.ofVertex S i v)| ≤ (sigma : ℝ)
      rw [P.height_ofVertex, abs_le]
      constructor <;> linarith [hs'.1, hs'.2, h2δ]
    have htargetLift : g (Φ (P.quotMk S (.inl ⟨i, v⟩))) ∈
        toOpens (thicken ε window) := by
      rw [hΦ]
      exact choices.vertex_mem i v
    have htargetEq :
        (⟨Φ (P.quotMk S (.inl ⟨i, v⟩)), htargetLift⟩ :
          {z : Y // g z ∈ toOpens (thicken ε window)}) =
        ⟨choices.vertex i v, choices.vertex_mem i v⟩ := by
      apply Subtype.ext
      exact hΦ
    have htargetClass :
        ZerothHomotopy.mk (⟨Φ (P.quotMk S (.inl ⟨i, v⟩)), htargetLift⟩ :
          {z : Y // g z ∈ toOpens (thicken ε window)}) =
        ZerothHomotopy.mk (⟨choices.vertex i v, choices.vertex_mem i v⟩ :
          {z : Y // g z ∈ toOpens (thicken ε window)}) :=
      congrArg (fun z : {z : Y // g z ∈ toOpens (thicken ε window)} =>
        (ZerothHomotopy.mk z :
          ZerothHomotopy {z : Y // g z ∈ toOpens (thicken ε window)})) htargetEq
    have hvertexClass :
        ZerothHomotopy.mk (⟨choices.vertex i v, choices.vertex_mem i v⟩ :
          {z : Y // g z ∈ toOpens (thicken ε window)}) =
        α.app window (ZerothHomotopy.mk ⟨P.quotMk S (.inl ⟨i, v⟩),
          height_vertex_point_mem_window S D i v hδ⟩) := by
      simpa [window, P, CylinderPresentation.ofVertex] using choices.vertex_class i v
    refine ⟨window, height_vertex_point_mem_window S D i v hδ, hbound, htargetLift, ?_⟩
    exact htargetClass.trans hvertexClass
  · let yD : D.E e := toFiniteEdge e y
    let c := choices.edge e yD
    obtain ⟨i, hi0, hi1, hpathRange⟩ := c.edgeMap_piece t
    let window := pieceWindow (c.cut i.castSucc : ℝ) (c.cut i.succ : ℝ) δ
    obtain ⟨u, hu⟩ := hpathRange
    have htarget : g (c.edgeMap t) ∈ toOpens (thicken ε window) := by
      rw [← hu]
      exact (c.path i u).property
    have hsourceMem : P.height S (P.ofCylinder S e (y, t)) ∈ toOpens window := by
      change (t : ℝ) ∈ pieceWindow (c.cut i.castSucc : ℝ) (c.cut i.succ : ℝ) δ
      exact mem_pieceWindow_of_mem_Icc hδ ⟨hi0, hi1⟩
    have hbound : ∀ s, s ∈ window →
        |s - P.height S (P.ofCylinder S e (y, t))| ≤ (sigma : ℝ) := by
      intro s hs
      apply pieceWindow_radius (c.width i)
      · exact ⟨hi0, hi1⟩
      · simpa [window] using hs
      · exact hdiam
    let hsourcePath := intervalSegmentPath (cylinderLineMap S D e yD)
      (c.cut i.castSucc) t hi0
    have hsourcePathMem : ∀ r, P.height S (hsourcePath r) ∈ toOpens window := by
      intro r
      have hlow := Icc.le_convexComb hi0 r
      have hhigh := Icc.convexComb_le hi0 r
      change (c.cut i.castSucc : ℝ) - δ <
          P.height S (hsourcePath r) ∧ P.height S (hsourcePath r) <
            (c.cut i.succ : ℝ) + δ
      have hrt : Icc.convexComb (c.cut i.castSucc) t r ≤ c.cut i.succ :=
        hhigh.trans hi1
      change (c.cut i.castSucc : ℝ) ≤
        (Icc.convexComb (c.cut i.castSucc) t r : ℝ) at hlow
      change (Icc.convexComb (c.cut i.castSucc) t r : ℝ) ≤ (c.cut i.succ : ℝ) at hrt
      have hheight : P.height S (hsourcePath r) =
          (Icc.convexComb (c.cut i.castSucc) t r : ℝ) := by
        change P.height S (P.ofCylinder S e
          (yD, Icc.convexComb (c.cut i.castSucc) t r)) = _
        rw [P.height_ofCylinder]
      rw [hheight]
      constructor <;> linarith [hlow, hrt, hδ]
    have hsourceStartCast : P.ofCylinder S e (y, c.cut i.castSucc) =
        cylinderLineMap S D e yD (c.cut i.castSucc) := by
      rfl
    have hsourceFinishCast : P.ofCylinder S e (y, t) =
        cylinderLineMap S D e yD t := by
      rfl
    let hsourcePath' : Path (P.ofCylinder S e (y, c.cut i.castSucc))
        (P.ofCylinder S e (y, t)) :=
      hsourcePath.cast hsourceStartCast hsourceFinishCast
    have hsourcePathMem' : ∀ r, P.height S (hsourcePath' r) ∈ toOpens window := by
      intro r
      change P.height S (hsourcePath r) ∈ toOpens window
      exact hsourcePathMem r
    have hsourceCutMem :
        P.height S (P.ofCylinder S e (y, c.cut i.castSucc)) ∈ toOpens window := by
      simpa using hsourcePathMem' 0
    have hsourceClass :
        α.app window (ZerothHomotopy.mk ⟨P.ofCylinder S e (y, c.cut i.castSucc),
          hsourceCutMem⟩) =
        α.app window (ZerothHomotopy.mk ⟨P.ofCylinder S e (y, t), hsourceMem⟩) := by
      exact congrArg (α.app window)
        (mk_eq_mk_of_path (P.height S) window hsourceCutMem hsourceMem
          hsourcePath' hsourcePathMem')
    have hN : pointWindow (c.cut i.castSucc : ℝ) δ ≤ window :=
      pointWindow_le_pieceWindow (le_of_lt (c.cut_strict Fin.castSucc_lt_succ))
    have hnat := alpha_naturality_at α hN
          (P.ofCylinder S e (y, c.cut i.castSucc)) (by
        exact height_cylinder_point_mem_window S D e yD (c.cut i.castSucc) hδ)
    have hclassAtCut :
        α.app window (ZerothHomotopy.mk ⟨P.ofCylinder S e (y, c.cut i.castSucc),
          (toOpens_monotone hN) (by
            exact height_cylinder_point_mem_window S D e yD (c.cut i.castSucc) hδ)⟩) =
        ZerothHomotopy.mk (⟨c.point i.castSucc,
          mem_toOpens_thicken_mono g ε hN (c.point_mem i.castSucc)⟩ :
          {z : Y // g z ∈ toOpens (thicken ε window)}) := by
      calc
        _ = (intervalComponents g).map (homOfLE (thicken_mono hN))
            (α.app (pointWindow (c.cut i.castSucc : ℝ) δ)
              (ZerothHomotopy.mk ⟨P.ofCylinder S e (y, c.cut i.castSucc),
                height_cylinder_point_mem_window S D e yD (c.cut i.castSucc) hδ⟩)) := hnat.symm
        _ = (intervalComponents g).map (homOfLE (thicken_mono hN))
            (ZerothHomotopy.mk ⟨c.point i.castSucc, c.point_mem i.castSucc⟩) :=
              congrArg _ (c.point_class i.castSucc).symm
        _ = _ := by
          change (intervalComponents g).map (homOfLE (thicken_mono hN))
            (ZerothHomotopy.mk ⟨c.point i.castSucc, c.point_mem i.castSucc⟩) = _
          exact intervalComponents_map_mk g (homOfLE (thicken_mono hN))
            ⟨c.point i.castSucc, c.point_mem i.castSucc⟩
    have htargetPath :
        ZerothHomotopy.mk (⟨c.point i.castSucc,
          mem_toOpens_thicken_mono g ε hN (c.point_mem i.castSucc)⟩ :
          {z : Y // g z ∈ toOpens (thicken ε window)}) =
        ZerothHomotopy.mk (⟨c.edgeMap t, htarget⟩ :
          {z : Y // g z ∈ toOpens (thicken ε window)}) := by
      have hγ := ZerothHomotopy.sound ((c.path i).subpath 0 u)
      have hu' : (c.path i u).1 = c.edgeMap t := hu
      have hstart : (c.path i 0) =
          ⟨c.point i.castSucc,
            mem_toOpens_thicken_mono g ε hN (c.point_mem i.castSucc)⟩ :=
        (c.path i).source
      have hend : c.path i u = ⟨c.edgeMap t, htarget⟩ := Subtype.ext hu'
      simpa [hstart, hend] using hγ
    have hfinal : α.app window (ZerothHomotopy.mk ⟨P.ofCylinder S e (y, t), hsourceMem⟩) =
        ZerothHomotopy.mk (⟨c.edgeMap t, htarget⟩ :
          {z : Y // g z ∈ toOpens (thicken ε window)}) :=
      hsourceClass.symm.trans (hclassAtCut.trans htargetPath)
    have hΦ : Φ (P.quotMk S (.inr ⟨e, (y, t)⟩)) = c.edgeMap t := by
      change (P.lift maps) (P.ofCylinder S e (y, t)) = c.edgeMap t
      rw [P.lift_ofCylinder]
      change (choices.edge e (toFiniteEdge e y)).edgeMap t = c.edgeMap t
      simp [c, yD, toFiniteEdge]
    have htargetLift : g (Φ (P.quotMk S (.inr ⟨e, (y, t)⟩))) ∈
        toOpens (thicken ε window) := by
      rw [hΦ]
      exact htarget
    have htargetEq :
        (⟨Φ (P.quotMk S (.inr ⟨e, (y, t)⟩)), htargetLift⟩ :
          {z : Y // g z ∈ toOpens (thicken ε window)}) =
        ⟨c.edgeMap t, htarget⟩ := by
      apply Subtype.ext
      exact hΦ
    have htargetClass :
        ZerothHomotopy.mk
            (⟨Φ (P.quotMk S (.inr ⟨e, (y, t)⟩)), htargetLift⟩ :
              {z : Y // g z ∈ toOpens (thicken ε window)}) =
          ZerothHomotopy.mk (⟨c.edgeMap t, htarget⟩ :
            {z : Y // g z ∈ toOpens (thicken ε window)}) :=
      congrArg (fun z : {z : Y // g z ∈ toOpens (thicken ε window)} =>
        (ZerothHomotopy.mk z :
          ZerothHomotopy {z : Y // g z ∈ toOpens (thicken ε window)})) htargetEq
    refine ⟨window, hsourceMem, hbound, htargetLift, ?_⟩
    exact htargetClass.trans hfinal.symm

/-- Every natural transformation from a finite Reeb realization's interval components to a
smoothed target component functor is followed by a continuous map within any positive radius. -/
theorem exists_continuous_follower_of_finiteReebData
    {n : ℕ} {Y : Type u} [TopologicalSpace Y]
    (S : CriticalValues n) (D : FiniteReebData.{u} n)
    (g : C(Y, ℝ)) (ε sigma : ℝ≥0) (hσ : 0 < sigma)
    (α : intervalComponents ((ofFiniteData D).height S) ⟶
      (smoothing ε).obj (intervalComponents g)) :
    ∃ Φ : C((ofFiniteData D).Realization S, Y), followsWithin α Φ sigma :=
  continuous_intervalFollower S D g ε sigma hσ α

end

end TDA.Reeb
