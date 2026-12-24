import TDA.Reeb.Complexity.Flags
import TDA.Reeb.Complexity.LeafEnumeration

namespace TDA.Reeb.Complexity

variable {n : ℕ} {L N : Layers n}

private def AtMostOneNeighbor (L : Layers n) (x : Node L) : Prop :=
  ∀ y z, plain L x y = true → plain L x z = true → y = z

private theorem leaf_atMostOne (x : Σ t : Token L, Fin (color L t + 2)) :
    AtMostOneNeighbor L (.inr x) := by
  intro y z hy hz
  cases y <;> cases z <;> simp [plain] at hy hz
  exact congrArg Sum.inl (hy.trans hz.symm)

private theorem center_not_atMostOne (x : Token L) : ¬ AtMostOneNeighbor L (.inl x) := by
  intro h
  let a : Fin (color L x + 2) := ⟨0, by omega⟩
  let b : Fin (color L x + 2) := ⟨1, by omega⟩
  have hab := h (.inr ⟨x, a⟩) (.inr ⟨x, b⟩) (by simp [plain]) (by simp [plain])
  have hval := congrArg (fun y : Σ t : Token L, Fin (color L t + 2) => y.2.val)
    (Sum.inr.inj hab)
  exact Nat.zero_ne_one hval

private theorem atMostOne_congr (p : Node L ≃ Node N)
    (hp : ∀ x y, plain N (p x) (p y) = plain L x y) (x : Node L) :
    AtMostOneNeighbor L x ↔ AtMostOneNeighbor N (p x) := by
  constructor
  · intro h y z hy hz
    obtain ⟨y, rfl⟩ := p.surjective y
    obtain ⟨z, rfl⟩ := p.surjective z
    rw [hp] at hy hz
    exact congrArg p (h y z hy hz)
  · intro h y z hy hz
    apply p.injective
    apply h (p y) (p z) <;> rwa [hp]

private noncomputable def centerSubtype (L : Layers n) :
    Token L ≃ {x : Node L // ¬ AtMostOneNeighbor L x} :=
  Equiv.ofBijective (fun x => ⟨.inl x, center_not_atMostOne x⟩) (by
    constructor
    · intro x y h
      exact Sum.inl.inj (congrArg Subtype.val h)
    · rintro ⟨x | x, hx⟩
      · exact ⟨x, rfl⟩
      · exact (hx (leaf_atMostOne x)).elim)

private noncomputable def centerEquiv (p : Node L ≃ Node N)
    (hp : ∀ x y, plain N (p x) (p y) = plain L x y) : Token L ≃ Token N :=
  (centerSubtype L).trans ((p.subtypeEquiv (fun x => not_congr (atMostOne_congr p hp x))).trans
    (centerSubtype N).symm)

private theorem centerEquiv_apply (p : Node L ≃ Node N)
    (hp : ∀ x y, plain N (p x) (p y) = plain L x y) (x : Token L) :
    Sum.inl (centerEquiv p hp x) = p (.inl x) := by
  exact congrArg Subtype.val ((centerSubtype N).apply_symm_apply
    ((p.subtypeEquiv (fun x => not_congr (atMostOne_congr p hp x))) (centerSubtype L x)))

private noncomputable def leafNeighborEquiv (L : Layers n) (x : Token L) :
    Fin (color L x + 2) ≃
      {y : Node L // AtMostOneNeighbor L y ∧ plain L (.inl x) y = true} :=
  Equiv.ofBijective (fun j => ⟨.inr ⟨x, j⟩, leaf_atMostOne _, by simp [plain]⟩) (by
    constructor
    · intro i j h
      have hh : (Sum.inr ⟨x, i⟩ : Node L) = .inr ⟨x, j⟩ := congrArg Subtype.val h
      exact sigma_mk_injective (β := fun t : Token L => Fin (color L t + 2)) (Sum.inr.inj hh)
    · rintro ⟨y | ⟨y, j⟩, h, hadj⟩
      · exact (center_not_atMostOne y h).elim
      · have hxy : x = y := by simpa [plain] using hadj
        subst y
        exact ⟨j, rfl⟩)

private theorem centerEquiv_color (p : Node L ≃ Node N)
    (hp : ∀ x y, plain N (p x) (p y) = plain L x y) (x : Token L) :
    color L x = color N (centerEquiv p hp x) := by
  let y := centerEquiv p hp x
  have hcy : Sum.inl y = p (.inl x) := centerEquiv_apply p hp x
  let q := p.subtypeEquiv (p := fun z => AtMostOneNeighbor L z ∧ plain L (.inl x) z = true)
    (q := fun z => AtMostOneNeighbor N z ∧ plain N (.inl y) z = true) (fun z => by
      rw [hcy, hp (.inl x) z, ← atMostOne_congr p hp z])
  have h := Nat.card_congr ((leafNeighborEquiv L x).trans (q.trans (leafNeighborEquiv N y).symm))
  exact Nat.add_right_cancel (by simpa only [Nat.card_fin] using h)

private noncomputable def vertexColorEquiv (L : Layers n) (i : Fin (n + 1)) :
    Fin (L.verts i) ≃ {x : Token L // color L x = 2 * i.val} :=
  Equiv.ofBijective (fun v => ⟨.inl ⟨i, v⟩, rfl⟩) (by
    constructor
    · intro v w h
      have hh : (Sum.inl ⟨i, v⟩ : Token L) = .inl ⟨i, w⟩ := congrArg Subtype.val h
      exact sigma_mk_injective (β := fun j => Fin (L.verts j)) (Sum.inl.inj hh)
    · rintro ⟨⟨j, v⟩ | ⟨e, z⟩, h⟩
      · have hj : j = i := Fin.ext (by dsimp [color] at h; omega)
        subst j
        exact ⟨v, rfl⟩
      · dsimp [color] at h
        omega)

private noncomputable def arcColorEquiv (L : Layers n) (e : Fin n) :
    Fin (L.arcs e) ≃ {x : Token L // color L x = 2 * e.val + 1} :=
  Equiv.ofBijective (fun z => ⟨.inr ⟨e, z⟩, rfl⟩) (by
    constructor
    · intro z w h
      have hh : (Sum.inr ⟨e, z⟩ : Token L) = .inr ⟨e, w⟩ := congrArg Subtype.val h
      exact sigma_mk_injective (β := fun d => Fin (L.arcs d)) (Sum.inr.inj hh)
    · rintro ⟨⟨i, v⟩ | ⟨d, z⟩, h⟩
      · dsimp [color] at h
        omega
      · have hd : d = e := Fin.ext (by dsimp [color] at h; omega)
        subst d
        exact ⟨z, rfl⟩)

private theorem left_incident (L : Layers n) (e : Fin n) (z : Fin (L.arcs e))
    (v : Fin (L.verts e.castSucc)) :
    incident L (.inl ⟨e.castSucc, v⟩) (.inr ⟨e, z⟩) = true ↔ v = L.left e z := by
  have hne : e.castSucc ≠ e.succ := by
    intro h
    have hval := congrArg Fin.val h
    simp at hval
  simp [incident, hne]

private theorem right_incident (L : Layers n) (e : Fin n) (z : Fin (L.arcs e))
    (v : Fin (L.verts e.succ)) :
    incident L (.inl ⟨e.succ, v⟩) (.inr ⟨e, z⟩) = true ↔ v = L.right e z := by
  have hne : e.succ ≠ e.castSucc := by
    intro h
    have hval := congrArg Fin.val h
    simp at hval
  simp [incident, hne]

private theorem isoYes_of_plain (g : Grid n) (p : Node L ≃ Node N)
    (hp : ∀ x y, plain N (p x) (p y) = plain L x y) : IsoYes g L N := by
  let c := centerEquiv p hp
  let onColor (k : ℕ) := c.subtypeEquiv
    (p := fun t => color L t = k) (q := fun t => color N t = k) (fun t => by
      rw [← centerEquiv_color p hp t])
  let v (i : Fin (n + 1)) := (vertexColorEquiv L i).trans
    ((onColor (2 * i.val)).trans (vertexColorEquiv N i).symm)
  let a (e : Fin n) := (arcColorEquiv L e).trans
    ((onColor (2 * e.val + 1)).trans (arcColorEquiv N e).symm)
  have hv (i : Fin (n + 1)) (x : Fin (L.verts i)) :
      (Sum.inl ⟨i, v i x⟩ : Token N) = c (.inl ⟨i, x⟩) := by
    exact congrArg Subtype.val ((vertexColorEquiv N i).apply_symm_apply
      (onColor (2 * i.val) (vertexColorEquiv L i x)))
  have ha (e : Fin n) (z : Fin (L.arcs e)) :
      (Sum.inr ⟨e, a e z⟩ : Token N) = c (.inr ⟨e, z⟩) := by
    exact congrArg Subtype.val ((arcColorEquiv N e).apply_symm_apply
      (onColor (2 * e.val + 1) (arcColorEquiv L e z)))
  have hc (x y : Token L) : incident N (c x) (c y) = incident L x y := by
    change plain N (.inl (c x)) (.inl (c y)) = plain L (.inl x) (.inl y)
    rw [centerEquiv_apply p hp x, centerEquiv_apply p hp y, hp]
  let f : L.data.Hom N.data := {
    v := fun i => v i
    e := fun e => a e
    left_comm := by
      intro e z
      change N.left e (a e z) = v e.castSucc (L.left e z)
      symm
      apply (left_incident N e (a e z) _).1
      rw [hv, ha, hc]
      exact (left_incident L e z _).2 rfl
    right_comm := by
      intro e z
      change N.right e (a e z) = v e.succ (L.right e z)
      symm
      apply (right_incident N e (a e z) _).1
      rw [hv, ha, hc]
      exact (right_incident L e z _).2 rfl }
  exact (isoYes_iff_bijective g L N).2 ⟨f, fun i => (v i).bijective, fun e => (a e).bijective⟩

private theorem incident_transport (f : L.data.Hom N.data)
    (hv : ∀ i, Function.Bijective (f.v i)) (he : ∀ e, Function.Bijective (f.e e)) :
    let v := Equiv.sigmaCongrRight (fun i => Equiv.ofBijective (f.v i) (hv i))
    let a := Equiv.sigmaCongrRight (fun e => Equiv.ofBijective (f.e e) (he e))
    ∀ x y, incident N (Equiv.sumCongr v a x) (Equiv.sumCongr v a y) = incident L x y := by
  dsimp only
  have mixed (x : Σ i, Fin (L.verts i)) (e : Fin n) (z : Fin (L.arcs e)) :
      incident N (.inl ((Equiv.sigmaCongrRight
        (fun i => Equiv.ofBijective (f.v i) (hv i))) x)) (.inr ⟨e, f.e e z⟩) =
        incident L (.inl x) (.inr ⟨e, z⟩) := by
    let v : (Σ i, Fin (L.verts i)) ≃ (Σ i, Fin (N.verts i)) :=
      Equiv.sigmaCongrRight (fun i => Equiv.ofBijective (f.v i) (hv i))
    have hleft : (⟨e.castSucc, N.left e (f.e e z)⟩ : Σ i, Fin (N.verts i)) =
        v ⟨e.castSucc, L.left e z⟩ := by
      exact congrArg (Sigma.mk e.castSucc) (f.left_comm e z)
    have hright : (⟨e.succ, N.right e (f.e e z)⟩ : Σ i, Fin (N.verts i)) =
        v ⟨e.succ, L.right e z⟩ := by
      exact congrArg (Sigma.mk e.succ) (f.right_comm e z)
    change (decide (v x = _) || decide (v x = _)) = _
    rw [hleft, hright]
    simp [incident]
  rintro (x | ⟨e, z⟩) (y | ⟨d, w⟩)
  · rfl
  · exact mixed x d w
  · exact mixed y e z
  · rfl

/-- The uncolored pendant-leaf graphs are isomorphic exactly when the Reeb realizations over
the same rational grid are isomorphic. -/
theorem plain_iff (g : Grid n) (L N : Layers n) :
    SameAdj (plain L) (plain N) ↔ IsoYes g L N := by
  constructor
  · rintro ⟨p, hp⟩
    exact isoYes_of_plain g p hp
  · intro h
    obtain ⟨f, hv, he⟩ := (isoYes_iff_bijective g L N).1 h
    let v := Equiv.sigmaCongrRight (fun i => Equiv.ofBijective (f.v i) (hv i))
    let a := Equiv.sigmaCongrRight (fun e => Equiv.ofBijective (f.e e) (he e))
    let p : Token L ≃ Token N := Equiv.sumCongr v a
    have hc (x : Token L) : color L x = color N (p x) := by cases x <;> rfl
    let q : (Σ x : Token L, Fin (color L x + 2)) ≃ (Σ x : Token N, Fin (color N x + 2)) :=
      Equiv.sigmaCongr p (fun x => finCongr (congrArg (fun c : ℕ => c + 2) (hc x)))
    refine ⟨Equiv.sumCongr p q, ?_⟩
    rintro (x | ⟨x, s⟩) (y | ⟨y, t⟩)
    · exact incident_transport f hv he x y
    · change decide (p x = p y) = decide (x = y)
      simp
    · change decide (p y = p x) = decide (y = x)
      simp
    · rfl

end TDA.Reeb.Complexity
