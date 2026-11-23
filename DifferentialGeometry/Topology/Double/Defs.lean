module

public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Instances.Real.Lemmas
public import DifferentialGeometry.Topology.Attachment.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Topology
namespace DifferentialGeometry.Topology

variable {X : Type*} [TopologicalSpace X]

abbrev Double (B : Set X) :=
  DifferentialGeometry.Topology.AdjunctionSpace (Subtype.val : B → X) (Subtype.val : B → X)

def doublePositive (B : Set X) : C(X, Double B) :=
  ⟨DifferentialGeometry.Topology.adjunctionCell _ _,
    DifferentialGeometry.Topology.continuous_adjunctionCell _ _⟩

def doubleNegative (B : Set X) : C(X, Double B) :=
  ⟨DifferentialGeometry.Topology.adjunctionLower _,
    DifferentialGeometry.Topology.continuous_adjunctionLower _ _⟩

def doubleDesc {Y : Type*} [TopologicalSpace Y] (B : Set X)
    (f g : C(X, Y)) (h : ∀ b : B, f b.val = g b.val) : C(Double B, Y) := by
  let r : X ⊕ X → Y := Sum.elim f g
  have hr : ∀ a b, DifferentialGeometry.Topology.adjunctionRel
      (Subtype.val : B → X) (Subtype.val : B → X) a b → r a = r b := by
    rintro a b ⟨p, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · exact h p
    · exact (h p).symm
  exact ⟨Quot.lift r hr, DifferentialGeometry.Topology.continuous_adjunction_lift _ _ hr
    (Continuous.sumElim f.continuous g.continuous)⟩

def doubleFold (B : Set X) : C(Double B, X) :=
  doubleDesc B (ContinuousMap.id X) (ContinuousMap.id X) (fun _ => rfl)

def doubleHeight (B : Set X) (r : C(X, ℝ)) (hr : ∀ b : B, r b.val = 0) : C(Double B, ℝ) :=
  doubleDesc B r ⟨fun x => -r x, r.continuous.neg⟩ (fun b => by simp [hr b])

def doubleRealization (B : Set X) (r : C(X, ℝ)) (hr : ∀ b : B, r b.val = 0) :
    C(Double B, X × ℝ) := (doubleFold B).prodMk (doubleHeight B r hr)

end DifferentialGeometry.Topology
