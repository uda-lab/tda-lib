import TDA.Persistence.MatrixPresentationBarcode
import TDA.Persistence.FinitePresentationComparison
import TDA.Persistence.FinitePresentationGrid
import TDA.Persistence.FinitePresentationFiniteDimensional
import TDA.Persistence.RealBarcodeRankUniqueness

set_option autoImplicit false

universe u v w

namespace TDA.Persistence

open CategoryTheory

namespace GradedFree.Presentation

variable {k : Type u} [Field k] {P : Type v} [Preorder P]
  (D : GradedFree.Presentation.{u,v,w} (R := k) (P := P))

private theorem structureMap_surjective_of_generator_birth_iff
    {a b : P} (hab : a ≤ b)
    (hG : ∀ g : D.generators.Carrier,
      D.generators.grade g ≤ a ↔ D.generators.grade g ≤ b) :
    Function.Surjective (structureMapLinear D.presented hab) := by
  let eG := GradedFree.structureIsoOfBirthIff (R := k) D.generators hab hG
  intro y
  obtain ⟨x, hx⟩ := D.cover_surjective b y
  refine ⟨(D.cover.app a).hom (eG.inv.hom x), ?_⟩
  have hnat := (D.cover.naturality (homOfLE hab)).symm
  have h := congrArg (fun f => f (eG.inv.hom x)) hnat
  have hcomp : (structureMapLinear D.presented hab)
      ((D.cover.app a).hom (eG.inv.hom x)) =
      (D.cover.app b).hom ((structureMapLinear
        (GradedFree.module (R := k) D.generators) hab) (eG.inv.hom x)) := by
    simpa only [structureMapLinear, structureMap, ModuleCat.hom_comp,
      LinearMap.comp_apply] using h
  have hinv : (structureMapLinear
      (GradedFree.module (R := k) D.generators) hab) (eG.inv.hom x) = x := by
    change eG.hom.hom (eG.inv.hom x) = x
    exact congrArg (fun f => f x) eG.inv_hom_id
  exact hcomp.trans ((congrArg (D.cover.app b).hom hinv).trans hx)

private theorem structureMap_injective_of_relation_birth_iff
    {a b : P} (hab : a ≤ b)
    (hY : ∀ y : D.relations.Carrier,
      D.relations.grade y ≤ a ↔ D.relations.grade y ≤ b) :
    Function.Injective (structureMapLinear D.presented hab) := by
  let eR := GradedFree.structureIsoOfBirthIff (R := k) D.relations hab hY
  intro x y hxy
  have hsub : (structureMapLinear D.presented hab) (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  obtain ⟨g, hgcover⟩ := D.cover_surjective a (x - y)
  have hcoverzero : (D.cover.app b).hom
      ((structureMapLinear (GradedFree.module (R := k) D.generators) hab) g) = 0 := by
    have hnat := (D.cover.naturality (homOfLE hab)).symm
    have h := congrArg (fun f => f g) hnat
    have hcomp : (structureMapLinear D.presented hab) ((D.cover.app a).hom g) =
        (D.cover.app b).hom ((structureMapLinear
          (GradedFree.module (R := k) D.generators) hab) g) := by
      simpa only [structureMapLinear, structureMap, ModuleCat.hom_comp,
        LinearMap.comp_apply] using h
    calc
      (D.cover.app b).hom ((structureMapLinear
          (GradedFree.module (R := k) D.generators) hab) g) =
          (structureMapLinear D.presented hab) ((D.cover.app a).hom g) := hcomp.symm
      _ = (structureMapLinear D.presented hab) (x - y) := by rw [hgcover]
      _ = 0 := hsub
  have hmem := (D.cover_eq_zero_iff_mem_relation_range b _).mp hcoverzero
  obtain ⟨yB, hyB⟩ := hmem
  let yA := eR.inv.hom yB
  have hrelNat := (D.relationMap.naturality (homOfLE hab)).symm
  have hrel := congrArg (fun f => f yA) hrelNat
  have hrel' : (structureMapLinear (GradedFree.module (R := k) D.generators) hab)
        ((D.relationMap.app a).hom yA) =
      (D.relationMap.app b).hom
        ((structureMapLinear (GradedFree.module (R := k) D.relations) hab) yA) := by
    simpa only [structureMapLinear, structureMap, ModuleCat.hom_comp,
      LinearMap.comp_apply] using hrel
  have hyA : (structureMapLinear (GradedFree.module (R := k) D.relations) hab) yA = yB := by
    change eR.hom.hom (eR.inv.hom yB) = yB
    exact congrArg (fun f => f yB) eR.inv_hom_id
  have hfree : (structureMapLinear (GradedFree.module (R := k) D.generators) hab) g =
      (structureMapLinear (GradedFree.module (R := k) D.generators) hab)
        ((D.relationMap.app a).hom yA) := by
    calc
      (structureMapLinear (GradedFree.module (R := k) D.generators) hab) g =
          (D.relationMap.app b).hom yB := hyB.symm
      _ = (D.relationMap.app b).hom
          ((structureMapLinear (GradedFree.module (R := k) D.relations) hab) yA) := by
            rw [hyA]
      _ = (structureMapLinear (GradedFree.module (R := k) D.generators) hab)
          ((D.relationMap.app a).hom yA) := hrel'.symm
  have hg : g = (D.relationMap.app a).hom yA := by
    apply Subtype.ext
    calc
      g.val = (structureMapLinear
          (GradedFree.module (R := k) D.generators) hab g).val :=
        (GradedFree.structureMap_apply (R := k) D.generators hab g).symm
      _ = (structureMapLinear (GradedFree.module (R := k) D.generators) hab
          ((D.relationMap.app a).hom yA)).val := congrArg Subtype.val hfree
      _ = ((D.relationMap.app a).hom yA).val :=
        GradedFree.structureMap_apply (R := k) D.generators hab _
  have hvan : (D.cover.app a).hom ((D.relationMap.app a).hom yA) = 0 := by
    have hz : D.relationMap.app a ≫ D.cover.app a = 0 :=
      congrArg (fun η => η.app a) D.relations_vanish
    have hzLin := congrArg (fun f => f.hom) hz
    have hz' := congrArg (fun f => f yA) hzLin
    simpa only [ModuleCat.hom_comp, ModuleCat.hom_zero, LinearMap.comp_apply,
      LinearMap.zero_apply] using hz'
  have hzero : x - y = 0 := by
    calc
      x - y = (D.cover.app a).hom g := hgcover.symm
      _ = 0 := by rw [hg, hvan]
  exact sub_eq_zero.mp hzero

end GradedFree.Presentation

private noncomputable def finiteCutBelow (s : Finset ℝ) (anchor b : ℝ) : ℝ :=
  (insert anchor (s.filter fun x => x < b)).max' (by simp)

private theorem finiteCutBelow_lt (s : Finset ℝ) {anchor b : ℝ} (ha : anchor < b) :
    finiteCutBelow s anchor b < b := by
  have hm := Finset.max'_mem
    (insert anchor (s.filter fun x => x < b)) (by simp)
  rcases Finset.mem_insert.mp hm with h | h
  · simpa [finiteCutBelow, h] using ha
  · exact (Finset.mem_filter.mp h).2

private theorem le_finiteCutBelow (s : Finset ℝ) {anchor b : ℝ} (x : ℝ)
    (hx : x ∈ s) (hxb : x < b) : x ≤ finiteCutBelow s anchor b := by
  exact Finset.le_max' _ _ (Finset.mem_insert_of_mem
    (Finset.mem_filter.mpr ⟨hx, hxb⟩))

private theorem anchor_le_finiteCutBelow (s : Finset ℝ) (anchor b : ℝ) :
    anchor ≤ finiteCutBelow s anchor b := by
  exact Finset.le_max' _ _ (Finset.mem_insert_self anchor _)

private theorem finiteCutBelow_le_iff (s : Finset ℝ) {anchor b x : ℝ}
    (hx : x ∈ s) (hne : x ≠ b) (ha : anchor < b) :
    x ≤ finiteCutBelow s anchor b ↔ x ≤ b := by
  constructor
  · exact fun h => h.trans (finiteCutBelow_lt s ha).le
  · intro h
    rcases lt_or_eq_of_le h with hlt | heq
    · exact le_finiteCutBelow s x hx hlt
    · exact (hne heq).elim

private theorem rankOfStructureMap_eq_of_injective_post
    {k : Type u} [Field k] {M : PModule.{u,0,u} k ℝ}
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hinj : Function.Injective (structureMapLinear M hbc))
    [FiniteDimensional k (M.obj a)] :
    rankOfStructureMap M (hab.trans hbc) = rankOfStructureMap M hab := by
  have hker : LinearMap.ker ((structureMapLinear M hbc).comp
      (structureMapLinear M hab)) = LinearMap.ker (structureMapLinear M hab) :=
    LinearMap.ker_comp_of_ker_eq_bot (structureMapLinear M hab)
      (LinearMap.ker_eq_bot.mpr hinj)
  have hmap : structureMapLinear M (hab.trans hbc) =
      (structureMapLinear M hbc).comp (structureMapLinear M hab) :=
    structureMapLinear_comp M hab hbc
  unfold rankOfStructureMap
  rw [hmap]
  have hcomp := ((structureMapLinear M hbc).comp
    (structureMapLinear M hab)).finrank_range_add_finrank_ker
  have hf := (structureMapLinear M hab).finrank_range_add_finrank_ker
  rw [hker] at hcomp
  omega

namespace MatrixPresentation

variable {k : Type u} [Field k] {g r : ℕ}

/-- Every birth and finite death in a matrix presentation's actual one-dimensional
barcode is supported on a presentation grade. -/
theorem ordinaryBarcode_endpoint_labels (X : MatrixPresentation k ℝ g r)
    (z : ℝ × WithTop ℝ) (hz : z ∈ X.ordinaryBarcode.points) :
    (∃ j : Fin g, z.1 = X.generatorGrade j) ∧
      (z.2 = ⊤ ∨ ∃ i : Fin r, z.2 = (X.relationGrade i : WithTop ℝ)) := by
  classical
  let B := X.ordinaryBarcode
  have hB : B.IsPositive :=
    finitelyPresentedOneDimensionalBarcodeDiagram_isPositive _ _
  constructor
  · by_contra hnot
    have hng : ∀ j : Fin g, X.generatorGrade j ≠ z.1 := by
      intro j heq
      exact hnot ⟨j, heq.symm⟩
    let s : Finset ℝ := Finset.univ.image X.generatorGrade
    have hne : ∀ x ∈ s, x ≠ z.1 := by
      intro x hx heq
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
      exact hng j heq
    let a := finiteCutBelow s (z.1 - 1) z.1
    have ha : a < z.1 := by
      dsimp [a]
      exact finiteCutBelow_lt s (by linarith)
    have hG : ∀ j : Fin g, X.generatorGrade j ≤ a ↔ X.generatorGrade j ≤ z.1 := by
      intro j
      apply finiteCutBelow_le_iff
      · exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
      · exact hng j
      · linarith
    let D := X.toPresentation
    have hsurj := D.structureMap_surjective_of_generator_birth_iff (le_of_lt ha) hG
    have hrankD : rankOfStructureMap D.presented (le_of_lt ha) =
        rankOfStructureMap D.presented (le_rfl : z.1 ≤ z.1) := by
      unfold rankOfStructureMap
      rw [LinearMap.range_eq_top.mpr hsurj, structureMapLinear_self]
      rw [LinearMap.range_id, finrank_top]
    have hreal : rankOfStructureMap (RealBarcode.realize (k := k) B)
        (le_of_lt ha) = rankOfStructureMap (RealBarcode.realize (k := k) B)
          (le_rfl : z.1 ≤ z.1) := by
      calc
        _ = rankOfStructureMap D.presented (le_of_lt ha) :=
          (rankOfStructureMap_iso (le_of_lt ha) X.ordinaryBarcode_realizationIso).symm
        _ = rankOfStructureMap D.presented (le_rfl : z.1 ≤ z.1) := hrankD
        _ = _ := rankOfStructureMap_iso (le_rfl : z.1 ≤ z.1)
          X.ordinaryBarcode_realizationIso
    let good : ℝ × WithTop ℝ → Prop :=
      fun p => p.1 ≤ z.1 ∧ (z.1 : WithTop ℝ) < p.2
    let early : ℝ × WithTop ℝ → Prop :=
      fun p => p.1 ≤ a ∧ (z.1 : WithTop ℝ) < p.2
    let before : ℝ × WithTop ℝ → Prop := fun p => p.1 ≤ a
    have hcounts : B.points.countP good = B.points.countP early := by
      calc
        B.points.countP good = rankOfStructureMap
            (RealBarcode.realize (k := k) B) (le_rfl : z.1 ≤ z.1) := by
              symm
              exact RealBarcode.rank_realize (k := k) B z.1 z.1 le_rfl
        _ = rankOfStructureMap (RealBarcode.realize (k := k) B) (le_of_lt ha) := hreal.symm
        _ = B.points.countP early :=
          RealBarcode.rank_realize (k := k) B a z.1 (le_of_lt ha)
    have hsplit := Multiset.countP_eq_countP_filter_add B.points good before
    have hfirst : (B.points.filter before).countP good = B.points.countP early := by
      rw [Multiset.countP_filter]
      apply Multiset.countP_congr rfl
      intro p hp
      apply propext
      simp only [good, before, early]
      constructor
      · rintro ⟨⟨_, hd⟩, h⟩
        exact ⟨h, hd⟩
      · rintro ⟨h, hd⟩
        exact ⟨⟨h.trans (le_of_lt ha), hd⟩, h⟩
    have hmore : 0 < (B.points.filter (fun p => ¬ before p)).countP good := by
      apply Multiset.countP_pos.mpr
      refine ⟨z, Multiset.mem_filter.mpr ⟨hz, ?_⟩, ?_⟩
      · exact not_le.mpr ha
      · exact ⟨le_rfl, hB z hz⟩
    have hsum : B.points.countP early = B.points.countP early +
        (B.points.filter (fun p => ¬ before p)).countP good := by
      calc
        B.points.countP early = B.points.countP good := hcounts.symm
        _ = (B.points.filter before).countP good +
            (B.points.filter (fun p => ¬ before p)).countP good := hsplit
        _ = B.points.countP early +
            (B.points.filter (fun p => ¬ before p)).countP good := by rw [hfirst]
    omega
  · by_cases htop : z.2 = ⊤
    · exact Or.inl htop
    · right
      by_contra hnot
      obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp htop
      have hnr : ∀ i : Fin r, X.relationGrade i ≠ d := by
        intro i heq
        apply hnot
        exact ⟨i, hd.symm.trans
          (congrArg (fun x : ℝ => (x : WithTop ℝ)) heq.symm)⟩
      have hbd : z.1 < d := by
        have hp := hB z hz
        rw [← hd] at hp
        exact WithTop.coe_lt_coe.mp hp
      let s : Finset ℝ := Finset.univ.image X.relationGrade
      have hne : ∀ x ∈ s, x ≠ d := by
        intro x hx heq
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
        exact hnr i heq
      let a := finiteCutBelow s z.1 d
      have had : a < d := by
        dsimp [a]
        exact finiteCutBelow_lt s hbd
      have hba : z.1 ≤ a := by
        dsimp [a]
        exact anchor_le_finiteCutBelow s z.1 d
      have hY : ∀ i : Fin r, X.relationGrade i ≤ a ↔ X.relationGrade i ≤ d := by
        intro i
        apply finiteCutBelow_le_iff
        · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
        · exact hnr i
        · exact hbd
      let D := X.toPresentation
      have hinj := D.structureMap_injective_of_relation_birth_iff (le_of_lt had) hY
      haveI : FiniteDimensional k (D.presented.obj z.1) :=
        D.finiteDimensional_of_finite_generators X.toPresentation_finite.1 z.1
      have hrankD : rankOfStructureMap D.presented
          (hba.trans (le_of_lt had)) = rankOfStructureMap D.presented hba :=
        rankOfStructureMap_eq_of_injective_post hba (le_of_lt had) hinj
      have hreal : rankOfStructureMap (RealBarcode.realize (k := k) B)
          (hba.trans (le_of_lt had)) = rankOfStructureMap (RealBarcode.realize (k := k) B) hba := by
        calc
          _ = rankOfStructureMap D.presented (hba.trans (le_of_lt had)) :=
            (rankOfStructureMap_iso _ X.ordinaryBarcode_realizationIso).symm
          _ = rankOfStructureMap D.presented hba := hrankD
          _ = _ := rankOfStructureMap_iso _ X.ordinaryBarcode_realizationIso
      let good : ℝ × WithTop ℝ → Prop :=
        fun p => p.1 ≤ z.1 ∧ (a : WithTop ℝ) < p.2
      let later : ℝ × WithTop ℝ → Prop :=
        fun p => p.1 ≤ z.1 ∧ (d : WithTop ℝ) < p.2
      let after : ℝ × WithTop ℝ → Prop := fun p => (d : WithTop ℝ) < p.2
      have hcounts : B.points.countP good = B.points.countP later := by
        calc
          B.points.countP good = rankOfStructureMap
              (RealBarcode.realize (k := k) B) hba := by
                symm
                exact RealBarcode.rank_realize (k := k) B z.1 a hba
          _ = rankOfStructureMap (RealBarcode.realize (k := k) B)
                (hba.trans (le_of_lt had)) := hreal.symm
          _ = B.points.countP later :=
            RealBarcode.rank_realize (k := k) B z.1 d (hba.trans (le_of_lt had))
      have hsplit := Multiset.countP_eq_countP_filter_add B.points good after
      have hfirst : (B.points.filter after).countP good = B.points.countP later := by
        rw [Multiset.countP_filter]
        apply Multiset.countP_congr rfl
        intro p hp
        apply propext
        simp only [good, after, later]
        constructor
        · rintro ⟨⟨h₁, _⟩, h₂⟩
          exact ⟨h₁, h₂⟩
        · rintro ⟨h₁, h₂⟩
          exact ⟨⟨h₁, lt_of_le_of_lt (WithTop.coe_le_coe.mpr (le_of_lt had)) h₂⟩, h₂⟩
      have hmore : 0 < (B.points.filter (fun p => ¬ after p)).countP good := by
        apply Multiset.countP_pos.mpr
        refine ⟨z, Multiset.mem_filter.mpr ⟨hz, ?_⟩, ?_⟩
        · simp [after, hd]
        · exact ⟨le_rfl, lt_of_lt_of_eq (WithTop.coe_lt_coe.mpr had) hd⟩
      have hsum : B.points.countP later = B.points.countP later +
          (B.points.filter (fun p => ¬ after p)).countP good := by
        calc
          B.points.countP later = B.points.countP good := hcounts.symm
          _ = (B.points.filter after).countP good +
              (B.points.filter (fun p => ¬ after p)).countP good := hsplit
          _ = B.points.countP later +
              (B.points.filter (fun p => ¬ after p)).countP good := by rw [hfirst]
      omega

end MatrixPresentation

end TDA.Persistence
