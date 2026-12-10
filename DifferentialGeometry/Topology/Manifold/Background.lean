module

public import Mathlib.LinearAlgebra.Orientation
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import DifferentialGeometry.Topology.Homotopy.LoopModel
public import DifferentialGeometry.Topology.Manifold.Orientation
public import DifferentialGeometry.Topology.Manifold.Background.Defs
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationCompatible
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Composition

public section

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

variable (M : Type*) [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold Background.ThreeModel ∞ M]

variable {M}

@[simp]
theorem Background.TangentOrientationSection.restrictOpen_orientation
    (o : TangentOrientationSection M) (U : TopologicalSpace.Opens M) (x : U) :
    (o.restrictOpen U).orientation x = o.orientation x.1 := rfl

theorem preservesTangentOrientationAt_refl (o : Background.TangentOrientationSection M) (y : M)
    (hf : Function.Bijective (mfderiv Background.ThreeModel Background.ThreeModel
      (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.refl (I := Background.ThreeModel) M : M → M) y)) :
    Background.PreservesTangentOrientationAt o o (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.refl (I := Background.ThreeModel) M : M → M) y hf := by
  unfold Background.PreservesTangentOrientationAt
  have hd : mfderiv Background.ThreeModel Background.ThreeModel (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.refl (I := Background.ThreeModel) M : M → M) y =
      ContinuousLinearMap.id ℝ (TangentSpace Background.ThreeModel y) := mfderiv_id
  have he : LinearEquiv.ofBijective
      (mfderiv Background.ThreeModel Background.ThreeModel (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.refl (I := Background.ThreeModel) M : M → M) y).toLinearMap hf =
      LinearEquiv.refl ℝ (TangentSpace Background.ThreeModel y) := by
    ext v
    change mfderiv Background.ThreeModel Background.ThreeModel (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.refl (I := Background.ThreeModel) M : M → M) y v = v
    rw [hd]
    rfl
  have hm := congrArg (fun e : TangentSpace Background.ThreeModel y ≃ₗ[ℝ] TangentSpace Background.ThreeModel y =>
    Orientation.map (Fin 3) e (o.orientation y)) he
  have hr := congrArg (fun e : Orientation ℝ (TangentSpace Background.ThreeModel y) (Fin 3) ≃
    Orientation ℝ (TangentSpace Background.ThreeModel y) (Fin 3) => e (o.orientation y))
    (Orientation.map_refl (R := ℝ) (M := TangentSpace Background.ThreeModel y) (Fin 3))
  exact hm.trans hr

theorem nonempty_euclidean_tangentOrientation :
    Nonempty (Background.TangentOrientationSection DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) := by
  let e := (finCongr (by simp : Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3)).symm
  let o := DifferentialGeometry.Topology.Manifold.euclideanSmoothOrientation DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace
    (Orientation.reindex ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace e
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation))
  obtain ⟨O, _⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_manifoldOrientation_eq_of_smoothOrientation
      (𝓡 3) o
  have hdim : Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3 := by simp
  let O₃ : DifferentialGeometry.ManifoldOrientation (𝓡 3) DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace 3 :=
    cast (congrArg (fun n =>
      DifferentialGeometry.ManifoldOrientation (𝓡 3) DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace n) hdim) O
  exact ⟨{ orientation := O₃.orientation, locally_constant := O₃.locally_constant }⟩

end DifferentialGeometry.Topology.Manifold
