import TDA.Sheaf.InverseImageSpecialization
import TDA.Sheaf.CorrespondenceRestrictionSquare

/-! # Restriction to sections of a sheaf correspondence -/

noncomputable section

open DerivedCategory

namespace TDA.Sheaf

open CategoryTheory TopCat

variable (k : Type) [Ring k]
  {A A' A'' B X : TopCat.{0}}
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) A)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) A')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) A'')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) B)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)]

/-- Specialize the input of a correspondence with fixed output. -/
def specializeInput {p p' : A ⟶ X} (h : ∀ x, p' x ⤳ p x) (q : A ⟶ B) :
    pullbackPlus k p ⋙ pushforwardPlus k q ⟶ pullbackPlus k p' ⋙ pushforwardPlus k q :=
  Functor.whiskerRight (pullbackSpecializesPlus k h) (pushforwardPlus k q)

private theorem specializeInput_refl (p : A ⟶ X) (q : A ⟶ B) :
    specializeInput k (p := p) (p' := p) (fun _ => specializes_rfl) q = 𝟙 _ := by
  simp only [specializeInput, pullbackSpecializesPlus_refl, Functor.whiskerRight_id']

private theorem restrict_specialize (j : A' ⟶ A) {p p' : A ⟶ X} (h : ∀ x, p' x ⤳ p x)
    (q : A ⟶ B) :
    corrRestr k j p q ≫ specializeInput k (p := j ≫ p) (p' := j ≫ p') (fun x => h (j x))
        (j ≫ q) = specializeInput k h q ≫ corrRestr k j p' q := by
  apply NatTrans.ext
  funext F
  exact corrRestr_app_comp_map k j p p' q F F ((pullbackSpecializesPlus k h).app F)
    ((pullbackSpecializesPlus k (f := j ≫ p) (g := j ≫ p') (fun x => h (j x))).app F)
    (NatTrans.congr_app (pullbackSpecializesPlus_comp k j h) F)

private theorem restrict_specialize_with_legs (j : A' ⟶ A) {p p' : A ⟶ X} (h : ∀ x, p' x ⤳ p x)
    (q : A ⟶ B) {r r' : A' ⟶ X} {t : A' ⟶ B}
    (a : j ≫ p = r) (a' : j ≫ p' = r') (b : j ≫ q = t) :
    corrRestrAlong k j p q a b ≫ specializeInput k (p := r) (p' := r')
        (by subst r r'; exact fun x => h (j x)) t =
      specializeInput k h q ≫ corrRestrAlong k j p' q a' b := by
  subst r r' t
  simp only [corrRestrAlong, corrCast, congrIsoOfEq₂_hom, eqToHom_refl, Category.comp_id]
  exact restrict_specialize k j h q

private theorem restrictAlong_id {i : A ⟶ A} (e : i = 𝟙 A) (p : A ⟶ X) (q : A ⟶ B)
    (a : i ≫ p = p) (b : i ≫ q = q) : corrRestrAlong k i p q a b = 𝟙 _ := by
  subst i
  change corrRestr k (𝟙 A) p q ≫ 𝟙 _ = _
  rw [Category.comp_id, corrRestr_id]

/-- Restriction along an invertible derived unit remains invertible
after identifying the legs. -/
theorem isIso_restrictAlong (i : A' ⟶ A) [IsIso (derivedUnit k i)] (p : A ⟶ X) (q : A ⟶ B)
    {p' : A' ⟶ X} {q' : A' ⟶ B} (a : i ≫ p = p') (b : i ≫ q = q') :
    IsIso (corrRestrAlong k i p q a b) := by
  subst p' q'
  change IsIso (corrRestr k i p q ≫ 𝟙 _)
  rw [Category.comp_id]
  exact isIso_corrRestr_of_isIso_derivedUnit k i p q

end TDA.Sheaf

namespace TDA.Sheaf

open CategoryTheory TopCat

variable (k : Type) [Ring k] {A B D X : TopCat.{0}}
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) A)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) B)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) D)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)]

private theorem restrict_sections_eq (π : D ⟶ A) [IsIso (derivedUnit k π)]
    (i j : A ⟶ D) (hi : i ≫ π = 𝟙 A) (hj : j ≫ π = 𝟙 A) (p : A ⟶ X) (q : A ⟶ B) :
    corrRestrAlong k i (π ≫ p) (π ≫ q) (by rw [← Category.assoc, hi, Category.id_comp])
        (by rw [← Category.assoc, hi, Category.id_comp]) =
      corrRestrAlong k j (π ≫ p) (π ≫ q) (by rw [← Category.assoc, hj, Category.id_comp])
        (by rw [← Category.assoc, hj, Category.id_comp]) := by
  let e := corrRestrAlong k π p q rfl rfl
  have he : IsIso e := isIso_restrictAlong k π p q rfl rfl
  apply (cancel_epi e).1
  change corrRestrAlong k π p q rfl rfl ≫ _ = corrRestrAlong k π p q rfl rfl ≫ _
  rw [BandConvolution.corrRestrAlong_comp, BandConvolution.corrRestrAlong_comp]
  exact BandConvolution.corrRestrAlong_congr k (hi.trans hj.symm) p q _ _
    _ _ _ _

private theorem at_section (π H : D ⟶ A) (j : A ⟶ D) (hj : j ≫ π = 𝟙 A)
    (p : A ⟶ X) (q : A ⟶ B) (hq : H ≫ q = π ≫ q)
    (h : ∀ u, (π ≫ p) u ⤳ (H ≫ p) u)
    (c : A ⟶ A) (hc : j ≫ H = c) {g : A ⟶ X} (hp : c ≫ p = g)
    (cq : c ≫ q = q) :
    corrRestrAlong k H p q rfl hq ≫ specializeInput k h (π ≫ q) ≫
        corrRestrAlong k j (π ≫ p) (π ≫ q) (by rw [← Category.assoc, hj, Category.id_comp])
          (by rw [← Category.assoc, hj, Category.id_comp]) =
      corrRestrAlong k c p q hp cq ≫ specializeInput k (p := g) (p' := p)
        (by
          intro x
          have hπ : π (j x) = x := ConcreteCategory.congr_hom hj x
          have hH : p (H (j x)) = g x := ConcreteCategory.congr_hom
            (show (j ≫ H) ≫ p = g by rw [hc, hp]) x
          have h' : p (π (j x)) ⤳ p (H (j x)) := h (j x)
          rwa [hπ, hH] at h') q := by
  have jp : j ≫ H ≫ p = g := by rw [← Category.assoc, hc, hp]
  have jq : j ≫ π ≫ q = q := by rw [← Category.assoc, hj, Category.id_comp]
  have jl : j ≫ π ≫ p = p := by rw [← Category.assoc, hj, Category.id_comp]
  rw [← restrict_specialize_with_legs k j h (π ≫ q) jp jl jq, ← Category.assoc,
    BandConvolution.corrRestrAlong_comp]
  exact congrArg (· ≫ _) (BandConvolution.corrRestrAlong_congr k hc p q _ _
    _ _ hp cq)

/-- Restriction to a section is invertible when a deformation over the output joins the section
to the identity and its input moves by specialization. The parameter projection has invertible
derived unit. -/
theorem isIso_restrict_section (c : B ⟶ A) (q : A ⟶ B) (hc : c ≫ q = 𝟙 B)
    (p : A ⟶ X) (π H : D ⟶ A) [IsIso (derivedUnit k π)]
    (i₀ i₁ : A ⟶ D) (h₀ : i₀ ≫ π = 𝟙 A) (h₁ : i₁ ≫ π = 𝟙 A)
    (e₀ : i₀ ≫ H = q ≫ c) (e₁ : i₁ ≫ H = 𝟙 A) (hq : H ≫ q = π ≫ q)
    (h : ∀ u, (π ≫ p) u ⤳ (H ≫ p) u) :
    IsIso (corrRestrAlong k c p q rfl hc) := by
  have qr : (q ≫ c) ≫ q = q := by rw [Category.assoc, hc, Category.comp_id]
  let v := corrRestrAlong k q (c ≫ p) (𝟙 B) rfl (Category.comp_id q)
  have leq : ∀ x, p x ⤳ (q ≫ c ≫ p) x := by
    intro x
    have H₁ : π (i₀ x) = x := ConcreteCategory.congr_hom h₀ x
    have H₂ : H (i₀ x) = c (q x) := ConcreteCategory.congr_hom e₀ x
    have h' : p (π (i₀ x)) ⤳ p (H (i₀ x)) := h (i₀ x)
    rwa [H₁, H₂] at h'
  let m := specializeInput k leq q
  refine ⟨⟨v ≫ m, ?_, ?_⟩⟩
  · have e := restrict_sections_eq k π i₀ i₁ h₀ h₁ p q
    let f := corrRestrAlong k H p q rfl hq
    let s := specializeInput k h (π ≫ q)
    have eq := congrArg (fun a => f ≫ s ≫ a) e
    have a₀ := at_section k π H i₀ h₀ p q hq h (q ≫ c) e₀ (Category.assoc q c p) qr
    have a₁ := at_section k π H i₁ h₁ p q hq h (𝟙 A) e₁ (Category.id_comp p) (Category.id_comp q)
    have H' := a₀.symm.trans (eq.trans a₁)
    rw [specializeInput_refl, Category.comp_id, restrictAlong_id k rfl] at H'
    change corrRestrAlong k c p q rfl hc ≫ corrRestrAlong k q _ _ rfl _ ≫ _ = _
    rw [← Category.assoc, BandConvolution.corrRestrAlong_comp]
    exact H'
  · change (v ≫ specializeInput k leq q) ≫ corrRestrAlong k c p q rfl hc = _
    have ca : c ≫ q ≫ c ≫ p = c ≫ p := by rw [← Category.assoc, hc, Category.id_comp]
    rw [Category.assoc, ← restrict_specialize_with_legs k c leq q ca rfl hc,
      specializeInput_refl, Category.comp_id]
    change corrRestrAlong k q (c ≫ p) (𝟙 B) rfl _ ≫ _ = _
    rw [BandConvolution.corrRestrAlong_comp, restrictAlong_id k hc]

end TDA.Sheaf

namespace TDA.Sheaf

open CategoryTheory TopCat

variable (k : Type) [Ring k] {A B X : TopCat.{0}}
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) A)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) B)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)]

/-- Extend a section over a lower graph to the full correspondence by input specialization. -/
private def extendGraph {g : B ⟶ X} (q : A ⟶ B) {p : A ⟶ X} (leq : ∀ x, p x ⤳ (q ≫ g) x) :
    pullbackPlus k g ⋙ pushforwardPlus k (𝟙 B) ⟶ pullbackPlus k p ⋙ pushforwardPlus k q :=
  corrRestrAlong k q g (𝟙 B) rfl (Category.comp_id q) ≫ specializeInput k leq q

private theorem extendGraph_restrict {g : B ⟶ X} (q : A ⟶ B) {p : A ⟶ X}
    (leq : ∀ x, p x ⤳ (q ≫ g) x) (d : B ⟶ A) (hq : d ≫ q = 𝟙 B)
    {t : B ⟶ X} (ht : d ≫ p = t) :
    extendGraph k q leq ≫ corrRestrAlong k d p q ht hq =
      specializeInput k (p := g) (p' := t) (by
        intro x
        have e : q (d x) = x := ConcreteCategory.congr_hom hq x
        have e' : p (d x) = t x := ConcreteCategory.congr_hom ht x
        have v : p (d x) ⤳ g (q (d x)) := leq (d x)
        rwa [e, e'] at v) (𝟙 B) := by
  have gg : d ≫ q ≫ g = g := by rw [← Category.assoc, hq, Category.id_comp]
  unfold extendGraph
  rw [Category.assoc, ← restrict_specialize_with_legs k d leq q gg ht hq, ← Category.assoc,
    BandConvolution.corrRestrAlong_comp, restrictAlong_id k hq, Category.id_comp]

/-- If restriction to a lower section is invertible, restriction to any other section factors
through it by input specialization. -/
theorem restrict_section_factors {g : B ⟶ X} (q : A ⟶ B) {p : A ⟶ X}
    (leq : ∀ x, p x ⤳ (q ≫ g) x) (c : B ⟶ A) (hc : c ≫ q = 𝟙 B) (hp : c ≫ p = g)
    [IsIso (corrRestrAlong k c p q hp hc)] (d : B ⟶ A) (hd : d ≫ q = 𝟙 B)
    {t : B ⟶ X} (ht : d ≫ p = t) :
    corrRestrAlong k c p q hp hc ≫ specializeInput k (p := g) (p' := t) (by
        intro x
        have e : q (d x) = x := ConcreteCategory.congr_hom hd x
        have e' : p (d x) = t x := ConcreteCategory.congr_hom ht x
        have v : p (d x) ⤳ g (q (d x)) := leq (d x)
        rwa [e, e'] at v) (𝟙 B) =
      corrRestrAlong k d p q ht hd := by
  let f := corrRestrAlong k c p q hp hc
  let u := extendGraph k q leq
  have a : u ≫ f = 𝟙 _ :=
    (extendGraph_restrict k q leq c hc hp).trans (specializeInput_refl k g _)
  have b : f ≫ u = 𝟙 _ := by
    apply (cancel_mono f).1
    rw [Category.assoc, a, Category.comp_id, Category.id_comp]
  rw [← extendGraph_restrict k q leq d hd ht, ← Category.assoc]
  exact (congrArg (· ≫ _) b).trans (Category.id_comp _)

end TDA.Sheaf

namespace TDA.Sheaf

open CategoryTheory TopCat

variable (k : Type) [Ring k] {A B C X Y : TopCat.{0}}
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) A)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) B)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) C)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Y)]

/-- Precomposing the input functor of a correspondence with inverse image composes its input leg. -/
def corrPullbackInputIso (p : B ⟶ C) (φ : C ⟶ X) (q : B ⟶ Y) :
    pullbackPlus k φ ⋙ pullbackPlus k p ⋙ pushforwardPlus k q ≅
      pullbackPlus k (p ≫ φ) ⋙ pushforwardPlus k q :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (pullbackPlusCompIso k p φ) _

private theorem corrPullbackInputIso_hom_app (p : B ⟶ C) (φ : C ⟶ X) (q : B ⟶ Y)
    (F : Plus (TopologicalSheaf (ModuleCat.{0} k) X)) :
    (corrPullbackInputIso k p φ q).hom.app F =
      (pushforwardPlus k q).map ((pullbackPlusCompIso k p φ).hom.app F) := by
  exact Category.id_comp _

/-- Restriction of a correspondence commutes with composing its input leg with a further map. -/
theorem corrRestr_pullbackInput_app (j : A ⟶ B) (p : B ⟶ C) (q : B ⟶ Y) (φ : C ⟶ X)
    (F : Plus (TopologicalSheaf (ModuleCat.{0} k) X)) :
    (corrRestr k j p q).app ((pullbackPlus k φ).obj F) ≫
        (corrPullbackInputIso k (j ≫ p) φ (j ≫ q)).hom.app F =
      (corrPullbackInputIso k p φ q).hom.app F ≫ (corrRestr k j (p ≫ φ) q).app F := by
  rw [corrPullbackInputIso_hom_app, corrPullbackInputIso_hom_app]
  exact corrRestr_app_comp_map k j p (p ≫ φ) q ((pullbackPlus k φ).obj F) F
    ((pullbackPlusCompIso k p φ).hom.app F) ((pullbackPlusCompIso k (j ≫ p) φ).hom.app F)
    ((pullbackPlusCompIso_hom_assoc_app k j p φ F).symm)

/-- Restriction with identified legs commutes with composing the input with a further map. -/
theorem corrRestrAlong_pullbackInput_app (j : A ⟶ B) (p : B ⟶ C) (q : B ⟶ Y) (φ : C ⟶ X)
    {p' : A ⟶ C} {q' : A ⟶ Y} (hp : j ≫ p = p') (hq : j ≫ q = q')
    (F : Plus (TopologicalSheaf (ModuleCat.{0} k) X)) :
    (corrRestrAlong k j p q hp hq).app ((pullbackPlus k φ).obj F) ≫
        (corrPullbackInputIso k p' φ q').hom.app F =
      (corrPullbackInputIso k p φ q).hom.app F ≫
        (corrRestrAlong k j (p ≫ φ) q ((Category.assoc j p φ).symm.trans
          (congrArg (· ≫ φ) hp)) hq).app F := by
  subst p' q'
  change (corrRestr k j p q ≫ 𝟙 _).app _ ≫ _ = _ ≫ (corrRestr k j (p ≫ φ) q ≫ 𝟙 _).app _
  rw [Category.comp_id, Category.comp_id]
  exact corrRestr_pullbackInput_app k j p q φ F

end TDA.Sheaf
