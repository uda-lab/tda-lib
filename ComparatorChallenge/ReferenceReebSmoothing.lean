import ComparatorChallenge.ReferenceReebInterval

open Set CategoryTheory
open scoped NNReal

universe v u

namespace TDA.Reeb

open OpenInterval

section Smoothing

variable {C : Type u} [Category.{v} C]

theorem map_eq_map_of_interval (F : OpenInterval ⥤ C) {I J : OpenInterval} (f g : I ⟶ J) :
    F.map f = F.map g :=
  congrArg F.map (Subsingleton.elim f g)

theorem map_comp_map_of_interval (F : OpenInterval ⥤ C) {I J K : OpenInterval} (f : I ⟶ J)
    (g : J ⟶ K) (h : I ⟶ K) : F.map f ≫ F.map g = F.map h :=
  (F.map_comp f g).symm.trans (map_eq_map_of_interval F _ _)

@[reducible] def smoothing (ε : ℝ≥0) : (OpenInterval ⥤ C) ⥤ (OpenInterval ⥤ C) where
  obj F :=
    { obj := fun I => F.obj (thicken ε I)
      map := fun f => F.map ((thickenFunctor ε).map f)
      map_id := fun _ => (map_eq_map_of_interval F _ (𝟙 _)).trans (F.map_id _)
      map_comp := fun _ _ => (map_comp_map_of_interval F _ _ _).symm }
  map α :=
    { app := fun I => α.app (thicken ε I)
      naturality := fun _ _ f => α.naturality ((thickenFunctor ε).map f) }

def smoothingUnit (ε : ℝ≥0) : 𝟭 (OpenInterval ⥤ C) ⟶ smoothing ε where
  app F := Functor.whiskerRight (thickenUnit ε) F
  naturality F G α := by
    ext I
    exact (α.naturality _).symm

def smoothingCompIso (ε δ : ℝ≥0) :
    smoothing δ ⋙ smoothing ε ≅ (smoothing (ε + δ) : (OpenInterval ⥤ C) ⥤ _) :=
  NatIso.ofComponents (fun F => Functor.isoWhiskerRight (thickenCompIso ε δ) F)
    (fun α => by
      ext I
      exact (α.naturality _).symm)

structure Interleaving (ε : ℝ≥0) (F G : OpenInterval ⥤ C) where
  φ : F ⟶ (smoothing ε).obj G
  ψ : G ⟶ (smoothing ε).obj F
  φ_ψ : φ ≫ (smoothing ε).map ψ ≫ (smoothingCompIso ε ε).hom.app F =
    (smoothingUnit (ε + ε)).app F
  ψ_φ : ψ ≫ (smoothing ε).map φ ≫ (smoothingCompIso ε ε).hom.app G =
    (smoothingUnit (ε + ε)).app G

end Smoothing

end TDA.Reeb
