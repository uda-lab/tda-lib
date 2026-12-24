import TDA.Stability.FlowInterleavingDistance
import TDA.Stability.FlowTranslation

/-!
# Contraction by compatible functors

A compatible functor carries natural transformations from the source flow followed by the
functor to the functor followed by the target flow. These comparisons need not be invertible.
Compatibility with order, unit and composition transports each interleaving at its parameter,
so the extended interleaving distance cannot increase. Parameter rescaling by
`TDA.Persistence.scaleFunctor` changes the parameter and is not an instance of this module.
-/

open CategoryTheory
open scoped NNReal

universe v u v' u' v'' u'' w

namespace TDA.Stability

variable {C : Type u} [Category.{v} C]
variable {D : Type u'} [Category.{v'} D]
variable {E : Type u''} [Category.{v''} E]
variable {P : Type w} [Preorder P]

namespace Flow

/-- Same-parameter natural comparisons between two flows, compatible with order, unit and
composition. The comparisons are not required to be isomorphisms. -/
structure Compatible (T : Flow C) (T' : Flow D) (Φ : C ⥤ D) where
  /-- The comparison from applying the source flow and then Φ to applying Φ and then the
  target flow. -/
  comm (a : ℝ≥0) : T.obj a ⋙ Φ ⟶ Φ ⋙ T'.obj a
  /-- The comparisons commute with the order maps. -/
  comm_le {a b : ℝ≥0} (h : a ≤ b) (X : C) :
    Φ.map ((T.le h).app X) ≫ (comm b).app X =
      (comm a).app X ≫ (T'.le h).app (Φ.obj X)
  /-- The comparison at zero agrees with the two flow zero isomorphisms. -/
  comm_zero (X : C) :
    (comm 0).app X ≫ T'.zeroIso.hom.app (Φ.obj X) =
      Φ.map (T.zeroIso.hom.app X)
  /-- The comparisons commute with the flow composition isomorphisms. -/
  comm_comp (a b : ℝ≥0) (X : C) :
    (comm a).app ((T.obj b).obj X) ≫ (T'.obj a).map ((comm b).app X) ≫
        (T'.compIso a b).hom.app (Φ.obj X) =
      Φ.map ((T.compIso a b).hom.app X) ≫ (comm (a + b)).app X

namespace Compatible

variable {T : Flow C} {T' : Flow D} {Φ : C ⥤ D} (hΦ : T.Compatible T' Φ)

private theorem comm_naturality (a : ℝ≥0) {X Y : C} (f : X ⟶ Y) :
    Φ.map ((T.obj a).map f) ≫ (hΦ.comm a).app Y =
      (hΦ.comm a).app X ≫ (T'.obj a).map (Φ.map f) := by
  simpa only [Functor.comp_map] using (hΦ.comm a).naturality f

/-- A compatible functor carries the unit map at each parameter to the target unit map. -/
@[reassoc]
theorem map_unit_app_comp_comm_app (a : ℝ≥0) (X : C) :
    Φ.map ((T.unit a).app X) ≫ (hΦ.comm a).app X =
      (T'.unit a).app (Φ.obj X) := by
  have hzero : Φ.map (T.zeroIso.inv.app X) ≫ (hΦ.comm 0).app X =
      T'.zeroIso.inv.app (Φ.obj X) := by
    apply (cancel_mono (T'.zeroIso.hom.app (Φ.obj X))).mp
    calc
      (Φ.map (T.zeroIso.inv.app X) ≫ (hΦ.comm 0).app X) ≫
          T'.zeroIso.hom.app (Φ.obj X) =
        Φ.map (T.zeroIso.inv.app X) ≫ Φ.map (T.zeroIso.hom.app X) := by
          rw [Category.assoc, hΦ.comm_zero]
      _ = 𝟙 (Φ.obj X) := by
          rw [← Φ.map_comp, Iso.inv_hom_id_app]
          simp only [Functor.id_obj, CategoryTheory.Functor.map_id]
      _ = T'.zeroIso.inv.app (Φ.obj X) ≫ T'.zeroIso.hom.app (Φ.obj X) := by
          simp only [Iso.inv_hom_id_app, Functor.id_obj]
  rw [T.unit_app, T'.unit_app, Functor.map_comp]
  simp only [Category.assoc]
  calc
    Φ.map (T.zeroIso.inv.app X) ≫
        (Φ.map ((T.le (zero_le : 0 ≤ a)).app X) ≫ (hΦ.comm a).app X) =
      Φ.map (T.zeroIso.inv.app X) ≫
        ((hΦ.comm 0).app X ≫ (T'.le (zero_le : 0 ≤ a)).app (Φ.obj X)) := by
          rw [hΦ.comm_le (zero_le : 0 ≤ a) X]
    _ = T'.zeroIso.inv.app (Φ.obj X) ≫
        (T'.le (zero_le : 0 ≤ a)).app (Φ.obj X) := by
          rw [← Category.assoc, hzero]

/-- Transport an interleaving through a compatible functor at the same parameter. -/
def mapInterleaving {ε : ℝ≥0} {X Y : C} (i : T.Interleaving ε X Y) :
    T'.Interleaving ε (Φ.obj X) (Φ.obj Y) where
  φ := Φ.map i.φ ≫ (hΦ.comm ε).app Y
  ψ := Φ.map i.ψ ≫ (hΦ.comm ε).app X
  φ_ψ := by
    calc
      (Φ.map i.φ ≫ (hΦ.comm ε).app Y) ≫
          (T'.obj ε).map (Φ.map i.ψ ≫ (hΦ.comm ε).app X) ≫
          (T'.compIso ε ε).hom.app (Φ.obj X) =
        Φ.map i.φ ≫ Φ.map ((T.obj ε).map i.ψ) ≫
          Φ.map ((T.compIso ε ε).hom.app X) ≫ (hΦ.comm (ε + ε)).app X := by
            calc
              _ = Φ.map i.φ ≫
                    ((hΦ.comm ε).app Y ≫ (T'.obj ε).map (Φ.map i.ψ)) ≫
                      (T'.obj ε).map ((hΦ.comm ε).app X) ≫
                        (T'.compIso ε ε).hom.app (Φ.obj X) := by
                      simp only [Functor.map_comp, Category.assoc]
              _ = Φ.map i.φ ≫
                    (Φ.map ((T.obj ε).map i.ψ) ≫
                      (hΦ.comm ε).app ((T.obj ε).obj X)) ≫
                      (T'.obj ε).map ((hΦ.comm ε).app X) ≫
                        (T'.compIso ε ε).hom.app (Φ.obj X) := by
                      rw [← hΦ.comm_naturality ε i.ψ]
              _ = Φ.map i.φ ≫ Φ.map ((T.obj ε).map i.ψ) ≫
                    Φ.map ((T.compIso ε ε).hom.app X) ≫ (hΦ.comm (ε + ε)).app X := by
                      simp only [Category.assoc]
                      rw [hΦ.comm_comp ε ε X]
      _ = Φ.map ((T.unit (ε + ε)).app X) ≫ (hΦ.comm (ε + ε)).app X := by
            rw [← Category.assoc, ← Φ.map_comp, ← Category.assoc, ← Φ.map_comp]
            rw [(Category.assoc i.φ ((T.obj ε).map i.ψ)
              ((T.compIso ε ε).hom.app X)).trans i.φ_ψ]
      _ = (T'.unit (ε + ε)).app (Φ.obj X) :=
            hΦ.map_unit_app_comp_comm_app (ε + ε) X
  ψ_φ := by
    calc
      (Φ.map i.ψ ≫ (hΦ.comm ε).app X) ≫
          (T'.obj ε).map (Φ.map i.φ ≫ (hΦ.comm ε).app Y) ≫
          (T'.compIso ε ε).hom.app (Φ.obj Y) =
        Φ.map i.ψ ≫ Φ.map ((T.obj ε).map i.φ) ≫
          Φ.map ((T.compIso ε ε).hom.app Y) ≫ (hΦ.comm (ε + ε)).app Y := by
            calc
              _ = Φ.map i.ψ ≫
                    ((hΦ.comm ε).app X ≫ (T'.obj ε).map (Φ.map i.φ)) ≫
                      (T'.obj ε).map ((hΦ.comm ε).app Y) ≫
                        (T'.compIso ε ε).hom.app (Φ.obj Y) := by
                      simp only [Functor.map_comp, Category.assoc]
              _ = Φ.map i.ψ ≫
                    (Φ.map ((T.obj ε).map i.φ) ≫
                      (hΦ.comm ε).app ((T.obj ε).obj Y)) ≫
                      (T'.obj ε).map ((hΦ.comm ε).app Y) ≫
                        (T'.compIso ε ε).hom.app (Φ.obj Y) := by
                      rw [← hΦ.comm_naturality ε i.φ]
              _ = Φ.map i.ψ ≫ Φ.map ((T.obj ε).map i.φ) ≫
                    Φ.map ((T.compIso ε ε).hom.app Y) ≫ (hΦ.comm (ε + ε)).app Y := by
                      simp only [Category.assoc]
                      rw [hΦ.comm_comp ε ε Y]
      _ = Φ.map ((T.unit (ε + ε)).app Y) ≫ (hΦ.comm (ε + ε)).app Y := by
            rw [← Category.assoc, ← Φ.map_comp, ← Category.assoc, ← Φ.map_comp]
            rw [(Category.assoc i.ψ ((T.obj ε).map i.φ)
              ((T.compIso ε ε).hom.app Y)).trans i.ψ_φ]
      _ = (T'.unit (ε + ε)).app (Φ.obj Y) :=
            hΦ.map_unit_app_comp_comm_app (ε + ε) Y

theorem mapInterleaving_φ {ε : ℝ≥0} {X Y : C} (i : T.Interleaving ε X Y) :
    (hΦ.mapInterleaving i).φ = Φ.map i.φ ≫ (hΦ.comm ε).app Y := rfl

theorem mapInterleaving_ψ {ε : ℝ≥0} {X Y : C} (i : T.Interleaving ε X Y) :
    (hΦ.mapInterleaving i).ψ = Φ.map i.ψ ≫ (hΦ.comm ε).app X := rfl

/-- A compatible functor cannot increase the extended interleaving distance. -/
theorem interleavingDist_le (hΦ : T.Compatible T' Φ) (X Y : C) :
    T'.interleavingDist (Φ.obj X) (Φ.obj Y) ≤ T.interleavingDist X Y := by
  refine le_iInf₂ fun ε ⟨i⟩ => ?_
  exact (Compatible.mapInterleaving hΦ i).interleavingDist_le

end Compatible

/-- Identity comparison data for a flow. -/
def Compatible.id (T : Flow C) : T.Compatible T (𝟭 C) where
  comm a := 𝟙 (T.obj a)
  comm_le := by
    intro a b h X
    simp
  comm_zero X := by
    simp
  comm_comp a b X := by
    simp

/-- Composable compatible functors have compatible composite comparisons. -/
def Compatible.comp {T : Flow C} {T' : Flow D} {T'' : Flow E}
    {Φ : C ⥤ D} {Ψ : D ⥤ E} (hΦ : T.Compatible T' Φ)
    (hΨ : T'.Compatible T'' Ψ) : T.Compatible T'' (Φ ⋙ Ψ) where
  comm a :=
    { app := fun X => Ψ.map ((hΦ.comm a).app X) ≫ (hΨ.comm a).app (Φ.obj X)
      naturality := by
        intro X Y f
        change Ψ.map (Φ.map ((T.obj a).map f)) ≫
            (Ψ.map ((hΦ.comm a).app Y) ≫ (hΨ.comm a).app (Φ.obj Y)) =
          (Ψ.map ((hΦ.comm a).app X) ≫ (hΨ.comm a).app (Φ.obj X)) ≫
            (T''.obj a).map (Ψ.map (Φ.map f))
        calc
          _ = (Ψ.map (Φ.map ((T.obj a).map f)) ≫ Ψ.map ((hΦ.comm a).app Y)) ≫
              (hΨ.comm a).app (Φ.obj Y) := (Category.assoc _ _ _).symm
          _ = Ψ.map (Φ.map ((T.obj a).map f) ≫ (hΦ.comm a).app Y) ≫
              (hΨ.comm a).app (Φ.obj Y) := by rw [Ψ.map_comp]
          _ = Ψ.map ((hΦ.comm a).app X ≫ (T'.obj a).map (Φ.map f)) ≫
              (hΨ.comm a).app (Φ.obj Y) := by rw [hΦ.comm_naturality a f]
          _ = (Ψ.map ((hΦ.comm a).app X) ≫ Ψ.map ((T'.obj a).map (Φ.map f))) ≫
              (hΨ.comm a).app (Φ.obj Y) := by rw [Ψ.map_comp]
          _ = Ψ.map ((hΦ.comm a).app X) ≫
              (Ψ.map ((T'.obj a).map (Φ.map f)) ≫ (hΨ.comm a).app (Φ.obj Y)) :=
                Category.assoc _ _ _
          _ = Ψ.map ((hΦ.comm a).app X) ≫
              ((hΨ.comm a).app (Φ.obj X) ≫ (T''.obj a).map (Ψ.map (Φ.map f))) := by
                rw [hΨ.comm_naturality a (Φ.map f)]
          _ = _ := (Category.assoc _ _ _).symm }
  comm_le := by
    intro a b h X
    simp only [Functor.comp_map, Functor.comp_obj]
    change Ψ.map (Φ.map ((T.le h).app X)) ≫ Ψ.map ((hΦ.comm b).app X) ≫
        (hΨ.comm b).app (Φ.obj X) =
      (Ψ.map ((hΦ.comm a).app X) ≫ (hΨ.comm a).app (Φ.obj X)) ≫
        (T''.le h).app (Ψ.obj (Φ.obj X))
    calc
      _ = (Ψ.map (Φ.map ((T.le h).app X)) ≫ Ψ.map ((hΦ.comm b).app X)) ≫
          (hΨ.comm b).app (Φ.obj X) := (Category.assoc _ _ _).symm
      _ = Ψ.map (Φ.map ((T.le h).app X) ≫ (hΦ.comm b).app X) ≫
          (hΨ.comm b).app (Φ.obj X) := by rw [Ψ.map_comp]
      _ = Ψ.map ((hΦ.comm a).app X ≫ (T'.le h).app (Φ.obj X)) ≫
          (hΨ.comm b).app (Φ.obj X) := by rw [hΦ.comm_le h X]
      _ = (Ψ.map ((hΦ.comm a).app X) ≫ Ψ.map ((T'.le h).app (Φ.obj X))) ≫
          (hΨ.comm b).app (Φ.obj X) := by rw [Ψ.map_comp]
      _ = Ψ.map ((hΦ.comm a).app X) ≫
          (Ψ.map ((T'.le h).app (Φ.obj X)) ≫ (hΨ.comm b).app (Φ.obj X)) :=
            Category.assoc _ _ _
      _ = Ψ.map ((hΦ.comm a).app X) ≫
          ((hΨ.comm a).app (Φ.obj X) ≫ (T''.le h).app (Ψ.obj (Φ.obj X))) := by
            rw [hΨ.comm_le h (Φ.obj X)]
      _ = _ := (Category.assoc _ _ _).symm
  comm_zero X := by
    simp only [Functor.comp_map, Functor.comp_obj]
    change (Ψ.map ((hΦ.comm 0).app X) ≫ (hΨ.comm 0).app (Φ.obj X)) ≫
        T''.zeroIso.hom.app (Ψ.obj (Φ.obj X)) =
      Ψ.map (Φ.map (T.zeroIso.hom.app X))
    calc
      _ = Ψ.map ((hΦ.comm 0).app X) ≫
          ((hΨ.comm 0).app (Φ.obj X) ≫ T''.zeroIso.hom.app (Ψ.obj (Φ.obj X))) :=
            Category.assoc _ _ _
      _ = Ψ.map ((hΦ.comm 0).app X) ≫ Ψ.map (T'.zeroIso.hom.app (Φ.obj X)) := by
            rw [hΨ.comm_zero]
      _ = Ψ.map ((hΦ.comm 0).app X ≫ T'.zeroIso.hom.app (Φ.obj X)) := by
            rw [← Ψ.map_comp]
      _ = Ψ.map (Φ.map (T.zeroIso.hom.app X)) := by rw [hΦ.comm_zero]
      _ = _ := rfl
  comm_comp a b X := by
    simp only [Functor.comp_map, Functor.comp_obj]
    change (Ψ.map ((hΦ.comm a).app ((T.obj b).obj X)) ≫
        (hΨ.comm a).app (Φ.obj ((T.obj b).obj X))) ≫
        (T''.obj a).map (Ψ.map ((hΦ.comm b).app X) ≫
          (hΨ.comm b).app (Φ.obj X)) ≫
        (T''.compIso a b).hom.app (Ψ.obj (Φ.obj X)) =
      Ψ.map (Φ.map ((T.compIso a b).hom.app X)) ≫
        Ψ.map ((hΦ.comm (a + b)).app X) ≫
        (hΨ.comm (a + b)).app (Φ.obj X)
    rw [Functor.map_comp]
    have hnat :
        (hΨ.comm a).app (Φ.obj ((T.obj b).obj X)) ≫
            (T''.obj a).map (Ψ.map ((hΦ.comm b).app X)) =
          Ψ.map ((T'.obj a).map ((hΦ.comm b).app X)) ≫
            (hΨ.comm a).app ((T'.obj b).obj (Φ.obj X)) := by
      simpa only [Functor.comp_map, Functor.comp_obj] using
        ((hΨ.comm a).naturality ((hΦ.comm b).app X)).symm
    calc
      _ = Ψ.map ((hΦ.comm a).app ((T.obj b).obj X)) ≫
          (Ψ.map ((T'.obj a).map ((hΦ.comm b).app X)) ≫
            ((hΨ.comm a).app ((T'.obj b).obj (Φ.obj X)) ≫
              ((T''.obj a).map ((hΨ.comm b).app (Φ.obj X)) ≫
                (T''.compIso a b).hom.app (Ψ.obj (Φ.obj X))))) := by
            simp only [Category.assoc]
            apply congrArg (fun g =>
              Ψ.map ((hΦ.comm a).app ((T.obj b).obj X)) ≫ g)
            calc
              _ = ((hΨ.comm a).app (Φ.obj ((T.obj b).obj X)) ≫
                    (T''.obj a).map (Ψ.map ((hΦ.comm b).app X))) ≫
                    ((T''.obj a).map ((hΨ.comm b).app (Φ.obj X)) ≫
                      (T''.compIso a b).hom.app (Ψ.obj (Φ.obj X))) :=
                      (Category.assoc _ _ _).symm
              _ = (Ψ.map ((T'.obj a).map ((hΦ.comm b).app X)) ≫
                    (hΨ.comm a).app ((T'.obj b).obj (Φ.obj X))) ≫
                    ((T''.obj a).map ((hΨ.comm b).app (Φ.obj X)) ≫
                      (T''.compIso a b).hom.app (Ψ.obj (Φ.obj X))) := by rw [hnat]
              _ = Ψ.map ((T'.obj a).map ((hΦ.comm b).app X)) ≫
                    ((hΨ.comm a).app ((T'.obj b).obj (Φ.obj X)) ≫
                      ((T''.obj a).map ((hΨ.comm b).app (Φ.obj X)) ≫
                        (T''.compIso a b).hom.app (Ψ.obj (Φ.obj X)))) :=
                      Category.assoc _ _ _
      _ = Ψ.map ((hΦ.comm a).app ((T.obj b).obj X) ≫
            (T'.obj a).map ((hΦ.comm b).app X)) ≫
          ((hΨ.comm a).app ((T'.obj b).obj (Φ.obj X)) ≫
            ((T''.obj a).map ((hΨ.comm b).app (Φ.obj X)) ≫
              (T''.compIso a b).hom.app (Ψ.obj (Φ.obj X)))) := by
            rw [← Category.assoc, ← Ψ.map_comp]
      _ = Ψ.map ((hΦ.comm a).app ((T.obj b).obj X) ≫
            (T'.obj a).map ((hΦ.comm b).app X)) ≫
          (Ψ.map ((T'.compIso a b).hom.app (Φ.obj X)) ≫
            (hΨ.comm (a + b)).app (Φ.obj X)) := by
            rw [hΨ.comm_comp a b (Φ.obj X)]
      _ = Ψ.map (((hΦ.comm a).app ((T.obj b).obj X) ≫
            (T'.obj a).map ((hΦ.comm b).app X)) ≫
            (T'.compIso a b).hom.app (Φ.obj X)) ≫
          (hΨ.comm (a + b)).app (Φ.obj X) := by
            rw [← Category.assoc, ← Ψ.map_comp]
      _ = Ψ.map (Φ.map ((T.compIso a b).hom.app X) ≫
            (hΦ.comm (a + b)).app X) ≫
          (hΨ.comm (a + b)).app (Φ.obj X) := by
            rw [Category.assoc, hΦ.comm_comp a b X]
      _ = (Ψ.map (Φ.map ((T.compIso a b).hom.app X)) ≫
            Ψ.map ((hΦ.comm (a + b)).app X)) ≫
          (hΨ.comm (a + b)).app (Φ.obj X) := by
            rw [Ψ.map_comp]
      _ = _ := by simp only [Category.assoc]

end Flow

namespace Translation

/-- Postcomposition by a functor is compatible with every translation flow. -/
def compatibleWhiskeringRight (τ : Translation P) {D : Type u} [Category.{v} D]
    {E : Type u'} [Category.{v'} E] (G : D ⥤ E) :
    (Flow.ofTranslation τ D).Compatible (Flow.ofTranslation τ E)
      ((Functor.whiskeringRight P D E).obj G) where
  comm a :=
    { app := fun F => (Functor.associator (τ.toFun a).toFunctor F G).hom
      naturality := by
        intro F F' α
        ext p
        simp [Flow.ofTranslation, Functor.whiskeringRight, Functor.whiskeringLeft,
          Functor.associator] }
  comm_le := by
    intro a b h F
    dsimp only [Functor.whiskeringRight]
    ext p
    change
      G.map (F.map (homOfLE (τ.apply_le_apply h p))) ≫
        𝟙 (G.obj (F.obj (τ.toFun b p))) =
      𝟙 (G.obj (F.obj (τ.toFun a p))) ≫
        (F ⋙ G).map (homOfLE (τ.apply_le_apply h p))
    simp only [Functor.comp_map, Category.id_comp, Category.comp_id]
  comm_zero F := by
    dsimp only [Functor.whiskeringRight]
    ext p
    change
      𝟙 ((F ⋙ G).obj (τ.toFun 0 p)) ≫
        (F ⋙ G).map (homOfLE (τ.apply_zero_le p)) =
      G.map (F.map (homOfLE (τ.apply_zero_le p)))
    simp only [Functor.comp_map, Category.id_comp]
  comm_comp a b F := by
    ext p
    change
      𝟙 (G.obj (F.obj (τ.toFun b (τ.toFun a p)))) ≫
        𝟙 (G.obj (F.obj (τ.toFun b (τ.toFun a p)))) ≫
        (F ⋙ G).map (homOfLE (τ.apply_apply_le a b p)) =
      G.map (F.map (homOfLE (τ.apply_apply_le a b p))) ≫
        𝟙 (G.obj (F.obj (τ.toFun (a + b) p)))
    simp only [Functor.comp_map, Category.id_comp, Category.comp_id]

end Translation

end TDA.Stability
