module

public import DifferentialGeometry.Topology.Homotopy.LoopModel.Defs
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Tactic.CategoryTheory.Map
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

public section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

variable {P Q R : Type*} [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R]

@[simp] theorem loopEvaluation_constantLoops (q : Q) :
    loopEvaluation (constantLoops q) = q := rfl

@[simp] theorem loopPostcompose_apply (f : C(P, Q)) (γ : ContinuousFreeLoop P)
    (z : Topology.Circle) : loopPostcompose f γ z = f (γ z) := rfl

@[simp] theorem loopPostcompose_constantLoops (f : C(P, Q)) (p : P) :
    loopPostcompose f (constantLoops p) = constantLoops (f p) := rfl

@[simp] theorem loopPostcompose_id :
    loopPostcompose (ContinuousMap.id Q) = ContinuousMap.id (ContinuousFreeLoop Q) := rfl

@[simp] theorem loopPostcompose_comp (f : C(P, Q)) (g : C(Q, R)) :
    loopPostcompose (g.comp f) = (loopPostcompose g).comp (loopPostcompose f) := rfl

theorem isContractibleLoop_constant (q : Q) : IsContractibleLoop (constantLoops q) :=
  ⟨q, ContinuousMap.Homotopic.refl _⟩

namespace FreeHomotopyClass

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem mk_eq_mk_iff (f g : C(X, Y)) : mk f = mk g ↔ ContinuousMap.Homotopic f g :=
  Quotient.eq

@[simp] theorem map_mk (f : C(Y, Z)) (g : C(X, Y)) : map f (mk g) = mk (f.comp g) := rfl

@[simp] theorem map_id (ξ : FreeHomotopyClass X Y) : map (ContinuousMap.id Y) ξ = ξ := by
  induction ξ using Quotient.inductionOn with
  | h f => rfl

@[simp] theorem map_comp {W : Type*} [TopologicalSpace W]
    (f : C(Y, Z)) (g : C(Z, W)) (ξ : FreeHomotopyClass X Y) :
    map (g.comp f) ξ = map g (map f ξ) := by
  induction ξ using Quotient.inductionOn with
  | h h => rfl

end FreeHomotopyClass

@[simp] theorem sphereFamilyUncurry_apply (Γ : SphereFamily Q) (p : Sphere 2) (z : Topology.Circle) :
    sphereFamilyUncurry Γ (p, z) = Γ p z := rfl

theorem continuousFreeLoop_spacetimeMap_injOn {Q : Type*} [TopologicalSpace Q]
    (γ : ℝ → ContinuousFreeLoop Q) {J : Set ℝ}
    (hemb : ∀ t ∈ J, _root_.Topology.IsEmbedding (γ t)) :
    Set.InjOn (fun p : ℝ × _ => (p.1, γ p.1 p.2)) (J ×ˢ Set.univ) := by
  intro p hp p' hp' h
  obtain ⟨t, z⟩ := p
  obtain ⟨t', z'⟩ := p'
  have htt : t = t' := congrArg Prod.fst h
  have hz : γ t z = γ t' z' := congrArg Prod.snd h
  have hz' : γ t z = γ t z' := by rw [← htt] at hz; exact hz
  exact Prod.ext htt ((hemb t (Set.mem_prod.mp hp).1).injective hz')


end DifferentialGeometry.RicciFlow.Surgery.Topology
