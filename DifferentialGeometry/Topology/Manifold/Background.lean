module

public import Mathlib.LinearAlgebra.Orientation
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import DifferentialGeometry.Topology.Homotopy.LoopModel
public import DifferentialGeometry.Topology.Manifold.Orientation
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationCompatible
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Composition

@[expose] public section

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

abbrev ThreeModel := 𝓘(ℝ, ThreeSpace)

variable (M : Type*) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M]

def tangentChartEquiv (p x : M)
    (hx : x ∈ (trivializationAt ThreeSpace (TangentSpace ThreeModel) p).baseSet) :
    TangentSpace ThreeModel x ≃ₗ[ℝ] ThreeSpace :=
  (trivializationAt ThreeSpace (TangentSpace ThreeModel) p).linearEquivAt ℝ x hx

structure TangentOrientationSection where
  orientation : (x : M) → Orientation ℝ (TangentSpace ThreeModel x) (Fin 3)
  locally_constant : ∀ p x : M,
    ∀ hx : x ∈ (trivializationAt ThreeSpace (TangentSpace ThreeModel) p).baseSet,
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∃ hU : U ⊆ (trivializationAt ThreeSpace (TangentSpace ThreeModel) p).baseSet,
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

@[simp]
theorem TangentOrientationSection.restrictOpen_orientation
    (o : TangentOrientationSection M) (U : TopologicalSpace.Opens M) (x : U) :
    (o.restrictOpen U).orientation x = o.orientation x.1 := rfl

def TangentOrientationSection.inChart (o : TangentOrientationSection M) (p x : M)
    (hx : x ∈ (trivializationAt ThreeSpace (TangentSpace ThreeModel) p).baseSet) :
    Orientation ℝ ThreeSpace (Fin 3) :=
  Orientation.map (Fin 3) (tangentChartEquiv M p x hx) (o.orientation x)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace ThreeSpace N]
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

theorem preservesTangentOrientationAt_refl (o : TangentOrientationSection M) (y : M)
    (hf : Function.Bijective (mfderiv ThreeModel ThreeModel
      (DifferentialGeometry.PartialDiffeomorph.refl (I := ThreeModel) M : M → M) y)) :
    PreservesTangentOrientationAt o o (DifferentialGeometry.PartialDiffeomorph.refl (I := ThreeModel) M : M → M) y hf := by
  unfold PreservesTangentOrientationAt
  have hd : mfderiv ThreeModel ThreeModel (DifferentialGeometry.PartialDiffeomorph.refl (I := ThreeModel) M : M → M) y =
      ContinuousLinearMap.id ℝ (TangentSpace ThreeModel y) := mfderiv_id
  have he : LinearEquiv.ofBijective
      (mfderiv ThreeModel ThreeModel (DifferentialGeometry.PartialDiffeomorph.refl (I := ThreeModel) M : M → M) y).toLinearMap hf =
      LinearEquiv.refl ℝ (TangentSpace ThreeModel y) := by
    ext v
    change mfderiv ThreeModel ThreeModel (DifferentialGeometry.PartialDiffeomorph.refl (I := ThreeModel) M : M → M) y v = v
    rw [hd]
    rfl
  have hm := congrArg (fun e : TangentSpace ThreeModel y ≃ₗ[ℝ] TangentSpace ThreeModel y =>
    Orientation.map (Fin 3) e (o.orientation y)) he
  have hr := congrArg (fun e : Orientation ℝ (TangentSpace ThreeModel y) (Fin 3) ≃
    Orientation ℝ (TangentSpace ThreeModel y) (Fin 3) => e (o.orientation y))
    (Orientation.map_refl (R := ℝ) (M := TangentSpace ThreeModel y) (Fin 3))
  exact hm.trans hr

theorem nonempty_euclidean_tangentOrientation :
    Nonempty (TangentOrientationSection ThreeSpace) := by
  let e := (finCongr (by simp : Module.finrank ℝ ThreeSpace = 3)).symm
  let o := DifferentialGeometry.Topology.Manifold.euclideanSmoothOrientation ThreeSpace
    (Orientation.reindex ℝ ThreeSpace e
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation))
  obtain ⟨O, _⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_manifoldOrientation_eq_of_smoothOrientation
      (𝓡 3) o
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp
  let O₃ : DifferentialGeometry.ManifoldOrientation (𝓡 3) ThreeSpace 3 :=
    cast (congrArg (fun n =>
      DifferentialGeometry.ManifoldOrientation (𝓡 3) ThreeSpace n) hdim) O
  exact ⟨{ orientation := O₃.orientation, locally_constant := O₃.locally_constant }⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology
