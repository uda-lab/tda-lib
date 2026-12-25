import TDA.Reeb.IntervalMayerVietoris

/-!
# The graded Mayer–Vietoris interleaving distance

An `IntervalMVInterleaving` uses one radius in all degrees. Its maps commute with the
signed connecting maps of every ordered two-piece interval cover `IntervalMVSquare`.
These covers allow empty pieces, rays, and the full line. Two nonempty open pieces of an
interval cover must overlap. This ensures that thickening preserves their intersection as
well as their union.

The infimum of the witness radii is `intervalMVDistance`. It compares heights even on
different spaces and bounds the ordinary interleaving distance in each degree.
-/

open CategoryTheory AlgebraicTopology
open scoped NNReal ENNReal

universe u

namespace TDA.Reeb

open OpenInterval

noncomputable section

namespace IntervalMVSquare

private theorem thicken_inter (Q : IntervalMVSquare) (ε : ℝ≥0) :
    (thicken ε Q.left : Set ℝ) ∩ thicken ε Q.right = thicken ε Q.sw := by
  apply Set.Subset.antisymm _ (Set.subset_inter (thicken_mono Q.sw_le_left)
    (thicken_mono Q.sw_le_right))
  intro x hx
  obtain ⟨a, ha, hxa⟩ := mem_thicken.1 hx.1
  obtain ⟨b, hb, hxb⟩ := mem_thicken.1 hx.2
  have hcover : IsPreconnected ((Q.left : Set ℝ) ∪ Q.right) :=
    Q.union_eq ▸ Q.ne.ordConnected.isPreconnected
  obtain ⟨c, hc, hac, hbc⟩ :=
    hcover Q.left Q.right Q.left.isOpen Q.right.isOpen (fun _ h => h)
      ⟨a, Or.inl ha, ha⟩ ⟨b, Or.inr hb, hb⟩
  rw [abs_sub_le_iff] at hxa hxb
  have memSW (y : ℝ) (hl : y ∈ Q.left) (hr : y ∈ Q.right) : y ∈ Q.sw := by
    rw [← SetLike.mem_coe, ← Q.inter_eq]
    exact ⟨hl, hr⟩
  -- Clamp an overlap point to the closed radius interval about x.
  by_cases hlo : c < x - (ε : ℝ)
  · exact mem_thicken.2 ⟨x - ε, memSW _ (Q.left.ordConnected.out hac ha
      ⟨hlo.le, by linarith⟩) (Q.right.ordConnected.out hbc hb ⟨hlo.le, by linarith⟩), by simp⟩
  by_cases hhi : x + (ε : ℝ) < c
  · exact mem_thicken.2 ⟨x + ε, memSW _ (Q.left.ordConnected.out ha hac
      ⟨by linarith, hhi.le⟩) (Q.right.ordConnected.out hb hbc ⟨by linarith, hhi.le⟩), by simp⟩
  exact mem_thicken.2 ⟨c, memSW _ hac hbc, abs_sub_le_iff.2
    ⟨by linarith [le_of_not_gt hlo], by linarith [le_of_not_gt hhi]⟩⟩

/-- Thicken every corner of an ordered two-piece cover by the same radius. -/
@[simps sw left right ne]
def thicken (Q : IntervalMVSquare) (ε : ℝ≥0) : IntervalMVSquare where
  sw := OpenInterval.thicken ε Q.sw
  left := OpenInterval.thicken ε Q.left
  right := OpenInterval.thicken ε Q.right
  ne := OpenInterval.thicken ε Q.ne
  inter_eq := thicken_inter Q ε
  union_eq := by
    simp only [coe_thicken, ← Set.union_add, Q.union_eq]

/-- Increasing the radius gives a morphism of thickened squares. -/
theorem thickenHom (Q : IntervalMVSquare) {ε ε' : ℝ≥0} (h : ε ≤ ε') :
    Hom (Q.thicken ε) (Q.thicken ε') :=
  ⟨thicken_le_thicken_of_le h _, thicken_le_thicken_of_le h _,
    thicken_le_thicken_of_le h _, thicken_le_thicken_of_le h _⟩

private theorem toThicken (Q : IntervalMVSquare) (ε : ℝ≥0) : Hom Q (Q.thicken ε) :=
  ⟨le_thicken ε _, le_thicken ε _, le_thicken ε _, le_thicken ε _⟩

private theorem compThicken (Q : IntervalMVSquare) (ε δ : ℝ≥0) :
    Hom ((Q.thicken ε).thicken δ) (Q.thicken (ε + δ)) :=
  ⟨(thicken_thicken' ε δ _).le, (thicken_thicken' ε δ _).le,
    (thicken_thicken' ε δ _).le, (thicken_thicken' ε δ _).le⟩

private theorem compThickenRev (Q : IntervalMVSquare) (ε δ : ℝ≥0) :
    Hom ((Q.thicken δ).thicken ε) (Q.thicken (ε + δ)) :=
  ⟨(thicken_thicken ε δ _).le, (thicken_thicken ε δ _).le,
    (thicken_thicken ε δ _).le, (thicken_thicken ε δ _).le⟩

end IntervalMVSquare

section Witness

variable (k : Type u) [Ring k]
variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- An interleaving in each homological degree at a common radius, commuting in both directions
with the signed Mayer–Vietoris connecting maps for all interval squares. -/
structure IntervalMVInterleaving (ε : ℝ≥0) (f : C(X, ℝ)) (g : C(Y, ℝ)) where
  /-- The interleaving in degree `n`. -/
  degree (n : ℕ) : Interleaving ε (intervalSingularHomology k n f) (intervalSingularHomology k n g)
  /-- The forward maps commute with the connecting maps. -/
  comm_φ (Q : IntervalMVSquare) (n : ℕ) :
    intervalMVδ f Q k n ≫ (degree n).φ.app Q.sw =
      (degree (n + 1)).φ.app Q.ne ≫ intervalMVδ g (Q.thicken ε) k n
  /-- The backward maps commute with the connecting maps. -/
  comm_ψ (Q : IntervalMVSquare) (n : ℕ) :
    intervalMVδ g Q k n ≫ (degree n).ψ.app Q.sw =
      (degree (n + 1)).ψ.app Q.ne ≫ intervalMVδ f (Q.thicken ε) k n

variable {k}

namespace IntervalMVInterleaving

variable {f : C(X, ℝ)} {g : C(Y, ℝ)} {h : C(Z, ℝ)} {ε δ : ℝ≥0}

@[ext]
theorem ext {i j : IntervalMVInterleaving k ε f g} (he : ∀ n, i.degree n = j.degree n) :
    i = j := by
  cases i
  cases j
  cases funext he
  rfl

/-- Exchange the two heights and their interleaving maps. -/
def symm (i : IntervalMVInterleaving k ε f g) : IntervalMVInterleaving k ε g f where
  degree n := (i.degree n).symm
  comm_φ := i.comm_ψ
  comm_ψ := i.comm_φ

/-- The inclusion of each window into its thickening gives a self-interleaving. -/
def refl (k : Type u) [Ring k] (ε : ℝ≥0) (f : C(X, ℝ)) :
    IntervalMVInterleaving k ε f f where
  degree n := Interleaving.refl ε (intervalSingularHomology k n f)
  comm_φ Q n := intervalMVδ_naturality k n f (Q.toThicken ε)
  comm_ψ Q n := intervalMVδ_naturality k n f (Q.toThicken ε)

set_option backward.isDefEq.respectTransparency false in
/-- Increase the common radius of an interleaving. -/
def mono (i : IntervalMVInterleaving k ε f g) (hle : ε ≤ δ) :
    IntervalMVInterleaving k δ f g where
  degree n := (i.degree n).mono hle
  comm_φ Q n := by
    change _ ≫ ((i.degree n).φ ≫ (smoothingMap hle).app _).app Q.sw =
      ((i.degree (n + 1)).φ ≫ (smoothingMap hle).app _).app Q.ne ≫ _
    simp only [NatTrans.comp_app, smoothingMap_app_app, Category.assoc]
    rw [reassoc_of% (i.comm_φ Q n)]
    erw [intervalMVδ_naturality k n g (Q.thickenHom hle)]
    rfl
  comm_ψ Q n := by
    change _ ≫ ((i.degree n).ψ ≫ (smoothingMap hle).app _).app Q.sw =
      ((i.degree (n + 1)).ψ ≫ (smoothingMap hle).app _).app Q.ne ≫ _
    simp only [NatTrans.comp_app, smoothingMap_app_app, Category.assoc]
    rw [reassoc_of% (i.comm_ψ Q n)]
    erw [intervalMVδ_naturality k n f (Q.thickenHom hle)]
    rfl

private theorem reverseComp_app {C : Type*} [Category C] {F G H : OpenInterval ⥤ C}
    (a : F ⟶ (smoothing δ).obj G) (b : G ⟶ (smoothing ε).obj H) (I : OpenInterval) :
    (a ≫ (smoothing δ).map b ≫ (smoothingCompIso δ ε).hom.app H ≫
        (smoothingMap (add_comm δ ε).le).app H).app I =
      (a.app I ≫ b.app (thicken δ I)) ≫ H.map (homOfLE (thicken_thicken ε δ I).le) := by
  simp only [NatTrans.comp_app, smoothingCompIso_hom_app_app,
    smoothingMap_app_app, Category.assoc]
  exact congrArg (fun m => a.app I ≫ b.app (thicken δ I) ≫ m)
    (map_comp_map_of_interval H _ _ _)

set_option backward.isDefEq.respectTransparency false in
/-- Compose witnesses by adding their common radii. -/
def trans (i : IntervalMVInterleaving k ε f g) (j : IntervalMVInterleaving k δ g h) :
    IntervalMVInterleaving k (ε + δ) f h where
  degree n := (i.degree n).trans (j.degree n)
  comm_φ Q n := by
    change _ ≫ ((i.degree n).φ ≫ (smoothing ε).map (j.degree n).φ ≫
        (smoothingCompIso ε δ).hom.app _).app Q.sw =
      ((i.degree (n + 1)).φ ≫ (smoothing ε).map (j.degree (n + 1)).φ ≫
        (smoothingCompIso ε δ).hom.app _).app Q.ne ≫ _
    simp only [NatTrans.comp_app, smoothingCompIso_hom_app_app, Category.assoc]
    erw [reassoc_of% (i.comm_φ Q n), reassoc_of% (j.comm_φ (Q.thicken ε) n)]
    erw [intervalMVδ_naturality k n h (Q.compThicken ε δ)]
    rfl
  comm_ψ Q n := by
    change _ ≫ ((j.degree n).ψ ≫ (smoothing δ).map (i.degree n).ψ ≫
        (smoothingCompIso δ ε).hom.app _ ≫ (smoothingMap (add_comm δ ε).le).app _).app Q.sw =
      ((j.degree (n + 1)).ψ ≫ (smoothing δ).map (i.degree (n + 1)).ψ ≫
        (smoothingCompIso δ ε).hom.app _ ≫ (smoothingMap (add_comm δ ε).le).app _).app Q.ne ≫ _
    rw [reverseComp_app, reverseComp_app]
    exact (((CommSq.mk (j.comm_ψ Q n)).vert_comp
      (CommSq.mk (i.comm_ψ (Q.thicken δ) n))).vert_comp
      (CommSq.mk (intervalMVδ_naturality k n f (Q.compThickenRev ε δ)))).w

end IntervalMVInterleaving

end Witness

section Distance

variable (k : Type u) [Ring k]
variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The extended infimum of the radii of graded Mayer–Vietoris interleavings. -/
def intervalMVDistance (f : C(X, ℝ)) (g : C(Y, ℝ)) : ℝ≥0∞ :=
  ⨅ (ε : ℝ≥0) (_ : Nonempty (IntervalMVInterleaving k ε f g)), (ε : ℝ≥0∞)

variable {k} {f : C(X, ℝ)} {g : C(Y, ℝ)}

/-- An explicit witness bounds the distance by its radius. -/
theorem IntervalMVInterleaving.distance_le {ε : ℝ≥0} (i : IntervalMVInterleaving k ε f g) :
    intervalMVDistance k f g ≤ ε :=
  iInf₂_le ε ⟨i⟩

/-- A lower bound for every witness radius is a lower bound for the distance. -/
theorem le_intervalMVDistance_iff {r : ℝ≥0∞} :
    r ≤ intervalMVDistance k f g ↔
      ∀ ε : ℝ≥0, Nonempty (IntervalMVInterleaving k ε f g) → r ≤ ε :=
  le_iInf₂_iff

/-- The distance is infinite exactly when no finite radius admits a witness. -/
theorem intervalMVDistance_eq_top_iff :
    intervalMVDistance k f g = ⊤ ↔ ∀ ε : ℝ≥0, IsEmpty (IntervalMVInterleaving k ε f g) := by
  simp only [intervalMVDistance, iInf_eq_top, ENNReal.coe_ne_top, imp_false, not_nonempty_iff]

/-- Each single-degree interleaving distance is bounded by the graded distance. -/
theorem interleavingDistance_le_intervalMVDistance (n : ℕ) :
    interleavingDistance (intervalSingularHomology k n f) (intervalSingularHomology k n g) ≤
      intervalMVDistance k f g :=
  le_intervalMVDistance_iff.2 fun _ ⟨i⟩ => (i.degree n).interleavingDistance_le

variable (k)

/-- The graded distance from a height to itself is zero. -/
@[simp]
theorem intervalMVDistance_self (f : C(X, ℝ)) : intervalMVDistance k f f = 0 :=
  nonpos_iff_eq_zero.1 (by simpa using (IntervalMVInterleaving.refl k 0 f).distance_le)

/-- Symmetry of the graded distance. -/
theorem intervalMVDistance_comm (f : C(X, ℝ)) (g : C(Y, ℝ)) :
    intervalMVDistance k f g = intervalMVDistance k g f :=
  le_antisymm (le_intervalMVDistance_iff.2 fun _ ⟨i⟩ => i.symm.distance_le)
    (le_intervalMVDistance_iff.2 fun _ ⟨i⟩ => i.symm.distance_le)

/-- The extended triangle inequality for the graded distance. -/
theorem intervalMVDistance_triangle (f : C(X, ℝ)) (g : C(Y, ℝ)) (h : C(Z, ℝ)) :
    intervalMVDistance k f h ≤ intervalMVDistance k f g + intervalMVDistance k g h := by
  calc intervalMVDistance k f h
      ≤ ⨅ (ε : ℝ≥0) (_ : Nonempty (IntervalMVInterleaving k ε f g)) (δ : ℝ≥0)
          (_ : Nonempty (IntervalMVInterleaving k δ g h)), ((ε : ℝ≥0∞) + δ) :=
        le_iInf₂ fun _ ⟨i⟩ => le_iInf₂ fun _ ⟨j⟩ => by
          simpa only [ENNReal.coe_add] using (i.trans j).distance_le
    _ = intervalMVDistance k f g + intervalMVDistance k g h := by
        rw [intervalMVDistance, intervalMVDistance, ENNReal.iInf_add]
        refine iInf_congr fun ε => ?_
        rw [ENNReal.iInf_add]
        refine iInf_congr fun _ => ?_
        rw [ENNReal.add_iInf]
        refine iInf_congr fun δ => ?_
        rw [ENNReal.add_iInf]

end Distance

section Stability

variable (k : Type u) [Ring k]
variable {X : Type u} [TopologicalSpace X] {f g : C(X, ℝ)} {ε : ℝ≥0}

private theorem intervalMVδ_comp_perturbation (h : ∀ x, |f x - g x| ≤ ε)
    (Q : IntervalMVSquare) (n : ℕ) :
    intervalMVδ f Q k n ≫ (intervalSingularHomologyPerturbation k n h).app Q.sw =
      (intervalSingularHomologyPerturbation k (n + 1) h).app Q.ne ≫
        intervalMVδ g (Q.thicken ε) k n := by
  simp only [intervalSingularHomologyPerturbation_app, perturbationTopHom_eq]
  exact intervalMVδ_comp_map k n (f := f) (g := g) (Q := Q) (Q' := Q.thicken ε)
    (fun _ hx => preimage_subset_preimage_thicken h Q.left hx)
    (fun _ hx => preimage_subset_preimage_thicken h Q.right hx)

/-- A uniform displacement bound produces one witness for all degrees and every interval cover. -/
def intervalMVInterleavingOfPerturbation (h : ∀ x, |f x - g x| ≤ ε) :
    IntervalMVInterleaving k ε f g where
  degree n := intervalSingularHomologyInterleaving (k := k) (n := n) h
  comm_φ := intervalMVδ_comp_perturbation k h
  comm_ψ := intervalMVδ_comp_perturbation k (perturbationBound_symm h)

/-- Stability for a pointwise displacement bound. -/
theorem intervalMVDistance_le_of_abs_sub_le {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ x, |f x - g x| ≤ a) : intervalMVDistance k f g ≤ ENNReal.ofReal a := by
  rw [ENNReal.ofReal_eq_coe_nnreal ha]
  exact (intervalMVInterleavingOfPerturbation k (ε := ⟨a, ha⟩) h).distance_le

/-- Stability with the extended supremum of the pointwise displacements. -/
theorem intervalMVDistance_le_edist (f g : C(X, ℝ)) :
    intervalMVDistance k f g ≤ ⨆ x, edist (f x) (g x) := by
  let d := ⨆ x, edist (f x) (g x)
  change _ ≤ d
  by_cases ht : d = ⊤
  · rw [ht]
    exact le_top
  rw [← ENNReal.ofReal_toReal ht]
  apply intervalMVDistance_le_of_abs_sub_le k ENNReal.toReal_nonneg
  intro x
  have hx := ENNReal.toReal_mono ht (le_iSup (fun x => edist (f x) (g x)) x)
  simpa only [edist_dist, Real.dist_eq, ENNReal.toReal_ofReal (abs_nonneg _)] using hx

end Stability

section Homeomorphism

variable (k : Type u) [Ring k]
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
variable {f : C(X, ℝ)} {g : C(Y, ℝ)}

private def preimageHomeomorph (e : X ≃ₜ Y) (he : ∀ x, g (e x) = f x) (I : OpenInterval) :
    (intervalPreimageTopCat f).obj I ≃ₜ (intervalPreimageTopCat g).obj I :=
  e.subtype fun x => by rw [he x]

private def preimageHomeomorphIso (e : X ≃ₜ Y) (he : ∀ x, g (e x) = f x) :
    intervalPreimageTopCat f ≅ intervalPreimageTopCat g :=
  NatIso.ofComponents (fun I => TopCat.isoOfHomeo (preimageHomeomorph e he I))
    (fun _ => by ext; rfl)

private theorem heightPreserving_symm (e : X ≃ₜ Y) (he : ∀ x, g (e x) = f x) :
    ∀ y, f (e.symm y) = g y := fun y => by
  simpa using (he (e.symm y)).symm

private theorem intervalMVδ_comp_preimageHomeomorph (e : X ≃ₜ Y) (he : ∀ x, g (e x) = f x)
    (Q : IntervalMVSquare) (n : ℕ) :
    intervalMVδ f Q k n ≫
        ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).map
          ((preimageHomeomorphIso e he).hom.app Q.sw) =
      ((singularHomologyFunctor (ModuleCat.{u} k) (n + 1)).obj (ModuleCat.of k k)).map
          ((preimageHomeomorphIso e he).hom.app Q.ne) ≫ intervalMVδ g Q k n := by
  let E := preimageHomeomorphIso e he
  have hl : Set.MapsTo (E.hom.app Q.ne) (Q.coverSet f Q.left) (Q.coverSet g Q.left) :=
    fun y h => by change g (e y.1) ∈ Q.left; rw [he y.1]; exact h
  have hr : Set.MapsTo (E.hom.app Q.ne) (Q.coverSet f Q.right) (Q.coverSet g Q.right) :=
    fun y h => by change g (e y.1) ∈ Q.right; rw [he y.1]; exact h
  have hδ := TDA.Topology.mayerVietorisδ_naturality (ModuleCat.of k k) (E.hom.app Q.ne)
    hl hr (Q.interior_coverSet_union f) (Q.interior_coverSet_union g) n
  have hsw : (Q.swIso f).hom ≫ E.hom.app Q.sw =
      TDA.Topology.subsetRestrict _ (hl.inter_inter hr) ≫ (Q.swIso g).hom := by
    ext
    rfl
  change intervalMVδ f Q k n ≫ _ = _ ≫ intervalMVδ g Q k n
  rw [intervalMVδ, intervalMVδ, Category.assoc, ← Functor.map_comp, hsw, Functor.map_comp,
    ← Category.assoc, hδ, Category.assoc]

private theorem intervalMVδ_comp_homeomorphUnit (e : X ≃ₜ Y) (he : ∀ x, g (e x) = f x)
    (Q : IntervalMVSquare) (n : ℕ) :
    intervalMVδ f Q k n ≫
        ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).map
          ((preimageHomeomorphIso e he).hom.app Q.sw) ≫
        ((smoothingUnit 0).app (intervalSingularHomology k n g)).app Q.sw =
      (((singularHomologyFunctor (ModuleCat.{u} k) (n + 1)).obj (ModuleCat.of k k)).map
          ((preimageHomeomorphIso e he).hom.app Q.ne) ≫
        ((smoothingUnit 0).app (intervalSingularHomology k (n + 1) g)).app Q.ne) ≫
        intervalMVδ g (Q.thicken 0) k n := by
  exact ((CommSq.mk (intervalMVδ_comp_preimageHomeomorph k e he Q n)).vert_comp
    (CommSq.mk (intervalMVδ_naturality k n g (Q.toThicken 0)))).w

/-- Heights related by a homeomorphism over the real line have graded distance zero. -/
theorem intervalMVDistance_eq_zero_of_homeomorph (e : X ≃ₜ Y) (he : ∀ x, g (e x) = f x) :
    intervalMVDistance k f g = 0 := by
  let H (n : ℕ) := (singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)
  let w : IntervalMVInterleaving k 0 f g :=
    { degree := fun n =>
        Interleaving.ofIso (Functor.isoWhiskerRight (preimageHomeomorphIso e he) (H n))
      comm_φ := intervalMVδ_comp_homeomorphUnit k e he
      comm_ψ := intervalMVδ_comp_homeomorphUnit k e.symm (heightPreserving_symm e he) }
  exact nonpos_iff_eq_zero.1 (by simpa using w.distance_le)

/-- Replacing one height by a homeomorphic height over the line preserves distance. -/
theorem intervalMVDistance_congr_of_homeomorph (e : X ≃ₜ Y) (he : ∀ x, g (e x) = f x)
    {Z : Type u} [TopologicalSpace Z] (h : C(Z, ℝ)) :
    intervalMVDistance k f h = intervalMVDistance k g h := by
  have hz := intervalMVDistance_eq_zero_of_homeomorph k e he
  apply le_antisymm
  · simpa only [hz, zero_add] using intervalMVDistance_triangle k f g h
  · simpa only [intervalMVDistance_comm k g f, hz, zero_add] using
      intervalMVDistance_triangle k g f h

end Homeomorphism

end

end TDA.Reeb
