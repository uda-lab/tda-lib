import ComparatorChallenge.ReferenceReebCriticalValues
import Mathlib.Data.Fin.SuccPred
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.ContinuousMap.Basic

open Set Topology Filter

universe u

namespace TDA.Reeb.CriticalValues

variable {n : ℕ} (S : CriticalValues n)

theorem value_castSucc_lt_succ (e : Fin n) : S.value e.castSucc < S.value e.succ :=
  S.strictMono Fin.castSucc_lt_succ

end TDA.Reeb.CriticalValues

namespace TDA.Reeb

noncomputable section

structure CylinderPresentation (n : ℕ) : Type (u + 1) where
  V : Fin (n + 1) → Type u
  E : Fin n → Type u
  [topV : ∀ i, TopologicalSpace (V i)]
  [topE : ∀ e, TopologicalSpace (E e)]
  left : ∀ e, C(E e, V e.castSucc)
  right : ∀ e, C(E e, V e.succ)

attribute [instance] CylinderPresentation.topV CylinderPresentation.topE

namespace CylinderPresentation

variable {n : ℕ} (S : CriticalValues n) (P : CylinderPresentation.{u} n)

abbrev Seg (e : Fin n) : Set ℝ := Icc (S.value e.castSucc) (S.value e.succ)

def segBot (e : Fin n) : Seg S e := ⟨_, left_mem_Icc.2 (S.value_castSucc_lt_succ e).le⟩

def segTop (e : Fin n) : Seg S e := ⟨_, right_mem_Icc.2 (S.value_castSucc_lt_succ e).le⟩

abbrev VertexPiece := Σ i, P.V i

abbrev Cylinder (e : Fin n) := P.E e × Seg S e

abbrev CylinderPiece := Σ e, P.Cylinder S e

abbrev Raw := P.VertexPiece ⊕ P.CylinderPiece S

inductive EndpointRel : P.Raw S → P.Raw S → Prop
  | left (e : Fin n) (y : P.E e) :
      EndpointRel (.inr ⟨e, y, segBot S e⟩) (.inl ⟨e.castSucc, P.left e y⟩)
  | right (e : Fin n) (y : P.E e) :
      EndpointRel (.inr ⟨e, y, segTop S e⟩) (.inl ⟨e.succ, P.right e y⟩)

def setoid : Setoid (P.Raw S) := Relation.EqvGen.setoid (P.EndpointRel S)

def Realization : Type u := Quotient (P.setoid S)

instance : TopologicalSpace (P.Realization S) :=
  inferInstanceAs (TopologicalSpace (Quotient (P.setoid S)))

def nfCyl (c : P.CylinderPiece S) : P.Raw S :=
  if (c.2.2 : ℝ) = S.value c.1.castSucc then .inl ⟨c.1.castSucc, P.left c.1 c.2.1⟩
  else if (c.2.2 : ℝ) = S.value c.1.succ then .inl ⟨c.1.succ, P.right c.1 c.2.1⟩
  else .inr c

def nf : P.Raw S → P.Raw S := Sum.elim Sum.inl (P.nfCyl S)

theorem nf_segBot (e : Fin n) (y : P.E e) :
    P.nf S (.inr ⟨e, y, segBot S e⟩) = .inl ⟨e.castSucc, P.left e y⟩ := by
  simp [nf, nfCyl, segBot]

theorem nf_segTop (e : Fin n) (y : P.E e) :
    P.nf S (.inr ⟨e, y, segTop S e⟩) = .inl ⟨e.succ, P.right e y⟩ := by
  simp [nf, nfCyl, segTop, (S.value_castSucc_lt_succ e).ne']

theorem eqvGen_nf (x : P.Raw S) : Relation.EqvGen (P.EndpointRel S) x (P.nf S x) := by
  rcases x with p | ⟨e, y, t⟩
  · exact .refl _
  · simp only [nf, Sum.elim_inr, nfCyl]
    split_ifs with h₁ h₂
    · obtain rfl : t = segBot S e := Subtype.ext h₁
      exact .rel _ _ (.left e y)
    · obtain rfl : t = segTop S e := Subtype.ext h₂
      exact .rel _ _ (.right e y)
    · exact .refl _

theorem nf_eq_of_eqvGen {x y : P.Raw S} (h : Relation.EqvGen (P.EndpointRel S) x y) :
    P.nf S x = P.nf S y := by
  induction h with
  | rel x y h =>
    cases h with
    | left e y => rw [nf_segBot]; rfl
    | right e y => rw [nf_segTop]; rfl
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem eqvGen_iff {x y : P.Raw S} :
    Relation.EqvGen (P.EndpointRel S) x y ↔ P.nf S x = P.nf S y := by
  refine ⟨P.nf_eq_of_eqvGen S, fun h => ?_⟩
  have h₂ := Relation.EqvGen.symm _ _ (P.eqvGen_nf S y)
  rw [← h] at h₂
  exact .trans _ _ _ (P.eqvGen_nf S x) h₂

def rawHeight : P.Raw S → ℝ := Sum.elim (fun p => S.value p.1) fun c => (c.2.2 : ℝ)

theorem continuous_rawHeight : Continuous (P.rawHeight S) :=
  Continuous.sumElim
    (continuous_sigma fun i => (continuous_const : Continuous fun _ : P.V i => S.value i))
    (continuous_sigma fun _ => continuous_subtype_val.comp continuous_snd)

theorem rawHeight_nf (x : P.Raw S) : P.rawHeight S (P.nf S x) = P.rawHeight S x := by
  rcases x with p | ⟨e, y, t⟩
  · rfl
  · simp only [nf, Sum.elim_inr, nfCyl]
    split_ifs with h₁ h₂
    · exact h₁.symm
    · exact h₂.symm
    · rfl

def height : C(P.Realization S, ℝ) :=
  ⟨Quotient.lift (P.rawHeight S) fun x y h => by
      rw [← P.rawHeight_nf S x, ← P.rawHeight_nf S y, (P.eqvGen_iff S).1 h],
    (P.continuous_rawHeight S).quotient_lift _⟩

end CylinderPresentation

end

end TDA.Reeb
