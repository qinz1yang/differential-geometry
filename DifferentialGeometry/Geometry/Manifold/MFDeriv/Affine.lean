module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import DifferentialGeometry.Topology.Manifold.Background

public section

set_option autoImplicit false
noncomputable section
open Set Manifold Filter
open DifferentialGeometry.Topology.Manifold.Background
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry

variable {M : Type*} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]

theorem mfderiv_affine_height (Z : M → ℝ) (a b : ℝ) {x : M}
    (hZ : MDifferentiableAt ThreeModel 𝓘(ℝ, ℝ) Z x) (v : TangentSpace ThreeModel x) :
    (show ℝ from mfderiv ThreeModel 𝓘(ℝ, ℝ) (fun y => a * Z y - b) x v) =
      a * (show ℝ from mfderiv ThreeModel 𝓘(ℝ, ℝ) Z x v) := by
  have h := (hZ.hasMFDerivAt.const_smul a).sub
    (hasMFDerivAt_const (I := ThreeModel) (I' := 𝓘(ℝ, ℝ)) b x)
  have h' := h.mfderiv
  have e : (fun y => a * Z y - b) = a • Z - fun _ => b := by
    ext y
    simp
  rw [e, h']
  change a * (show ℝ from mfderiv ThreeModel 𝓘(ℝ, ℝ) Z x v) - 0 =
    a * (show ℝ from mfderiv ThreeModel 𝓘(ℝ, ℝ) Z x v)
  exact sub_zero _

theorem contMDiffOn_affine_height {Z : M → ℝ} {S : Set M}
    (hZ : ContMDiffOn ThreeModel 𝓘(ℝ, ℝ) ∞ Z S) (a b : ℝ) :
    ContMDiffOn ThreeModel 𝓘(ℝ, ℝ) ∞ (fun y => a * Z y - b) S :=
  (contMDiffOn_const.mul hZ).sub contMDiffOn_const

end DifferentialGeometry.Geometry
