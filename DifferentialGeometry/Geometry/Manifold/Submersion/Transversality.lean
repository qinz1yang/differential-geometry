module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Geometry.Manifold.Instances.Real
public import DifferentialGeometry.Geometry.Measure.Area.EuclideanDisk

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Manifold
open DifferentialGeometry.Geometry DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

theorem noTransverse_of_injective {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {q : C(closedDisk, M)} (hq : Function.Injective q) :
    ∀ x ∈ Metric.ball (0 : ℂ) 1, ∀ y ∈ Metric.ball (0 : ℂ) 1,
      x ≠ y → diskExtension q x = diskExtension q y →
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (diskExtension q) x) →
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (diskExtension q) y) →
      ¬ Function.Surjective
        ((show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
            mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (diskExtension q) x).coprod
          (-(show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
            mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (diskExtension q) y))) := by
  intro x hx y hy hxy hext
  exfalso
  refine hxy ?_
  have hx' := diskExtension_coe q ⟨x, Metric.ball_subset_closedBall hx⟩
  have hy' := diskExtension_coe q ⟨y, Metric.ball_subset_closedBall hy⟩
  exact congrArg Subtype.val (hq ((hx'.symm.trans hext).trans hy'))

end DifferentialGeometry.Geometry
