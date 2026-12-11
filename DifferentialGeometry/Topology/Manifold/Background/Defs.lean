module

public import Mathlib.LinearAlgebra.Orientation
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import DifferentialGeometry.Topology.Homotopy.LoopModel.Defs
public import DifferentialGeometry.Topology.Manifold.Orientation

@[expose] public section

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold.Background

abbrev ThreeModel := 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)

variable (M : Type*) [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold ThreeModel ∞ M]

def tangentChartEquiv (p x : M)
    (hx : x ∈ (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace ThreeModel) p).baseSet) :
    TangentSpace ThreeModel x ≃ₗ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace :=
  (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace ThreeModel) p).linearEquivAt ℝ x hx

structure TangentOrientationSection where
  orientation : (x : M) → Orientation ℝ (TangentSpace ThreeModel x) (Fin 3)
  locally_constant : ∀ p x : M,
    ∀ hx : x ∈ (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace ThreeModel) p).baseSet,
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∃ hU : U ⊆ (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace ThreeModel) p).baseSet,
      ∀ y : M, ∀ hy : y ∈ U,
        Orientation.map (Fin 3) (tangentChartEquiv M p y (hU hy)) (orientation y) =
          Orientation.map (Fin 3) (tangentChartEquiv M p x hx) (orientation x)

variable {M}

def TangentOrientationSection.restrictOpen
    (o : TangentOrientationSection M) (U : TopologicalSpace.Opens M) :
    TangentOrientationSection U where
  orientation x := o.orientation x.1
  locally_constant := by
    let O : DifferentialGeometry.ManifoldOrientation ThreeModel M 3 :=
      { dimension_eq := by simp
        orientation := o.orientation
        locally_constant := o.locally_constant }
    exact (O.restrictOpen U).locally_constant

def TangentOrientationSection.inChart (o : TangentOrientationSection M) (p x : M)
    (hx : x ∈ (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace ThreeModel) p).baseSet) :
    Orientation ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (Fin 3) :=
  Orientation.map (Fin 3) (tangentChartEquiv M p x hx) (o.orientation x)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N]
    [IsManifold ThreeModel ∞ N]

def PreservesTangentOrientationAt (oM : TangentOrientationSection M)
    (oN : TangentOrientationSection N) (f : M → N) (x : M)
    (hf : Function.Bijective (mfderiv ThreeModel ThreeModel f x)) : Prop :=
  Orientation.map (Fin 3)
      (LinearEquiv.ofBijective (mfderiv ThreeModel ThreeModel f x).toLinearMap hf)
      (oM.orientation x) = oN.orientation (f x)

def PreservesTangentOrientation (oM : TangentOrientationSection M)
    (oN : TangentOrientationSection N) (f : M → N) : Prop :=
  ContMDiff ThreeModel ThreeModel ∞ f ∧
    ∀ x : M, ∃ hf : Function.Bijective (mfderiv ThreeModel ThreeModel f x),
      PreservesTangentOrientationAt oM oN f x hf

end DifferentialGeometry.Topology.Manifold.Background
