module

public import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn (ThreeSpaceModel)

universe u v

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel ∞ M]
  [T2Space M]
  {N : Type v} [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel ∞ N]
  [T2Space N]

theorem abs_mfderiv_metricScalarAt_localPullMetric_scaleMetric_le
    (g : SmoothRiemannianMetric Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel M) (f : N → M) (hf : IsLocalDiffeomorph Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel ∞ f)
    {q C : ℝ} (hq : 0 < q) (z : N)
    (h : ∀ w : TangentSpace Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel (f z),
      |(show ℝ from mfderiv Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel 𝓘(ℝ, ℝ) (metricScalarAt g) (f z) w)| ≤
        C * metricScalarAt g (f z) * Real.sqrt (metricScalarAt g (f z)) *
          Real.sqrt (g.inner (f z) w w)) :
    ∀ v : TangentSpace Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel z,
      |(show ℝ from mfderiv Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel 𝓘(ℝ, ℝ)
          (metricScalarAt (localPullMetric (scaleMetric q hq g) f hf)) z v)| ≤
        C * metricScalarAt (localPullMetric (scaleMetric q hq g) f hf) z *
          Real.sqrt (metricScalarAt (localPullMetric (scaleMetric q hq g) f hf) z) *
          Real.sqrt ((localPullMetric (scaleMetric q hq g) f hf).inner z v v) := by
  intro v
  have hR (y : N) : metricScalarAt (localPullMetric (scaleMetric q hq g) f hf) y =
      q⁻¹ * metricScalarAt g (f y) := by
    rw [metricScalarAt_localPull, metricScalarAt_scaleMetric]
  have hfun : metricScalarAt (localPullMetric (scaleMetric q hq g) f hf) =
      (fun r : ℝ => q⁻¹ * r) ∘ fun y => metricScalarAt g (f y) := by
    funext y
    rw [hR y, Function.comp_apply]
  have hg : MDifferentiableAt Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel 𝓘(ℝ, ℝ) (metricScalarAt g) (f z) :=
    (metricScalar_smooth g).mdifferentiableAt (by simp)
  have hfd : MDifferentiableAt Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel f z := hf.mdifferentiable (by decide) z
  have hcomp : MDifferentiableAt Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel 𝓘(ℝ, ℝ) (fun y => metricScalarAt g (f y)) z :=
    hg.comp z hfd
  have hlin (a w : ℝ) :
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => q⁻¹ * r) a w : ℝ) = q⁻¹ * w := by
    have hL := congrArg (fun L : ℝ →L[ℝ] ℝ => L w)
      ((mfderiv_eq_fderiv (f := fun r : ℝ => q⁻¹ * r) (x := a)).trans
        ((hasFDerivAt_id a).const_mul q⁻¹).fderiv)
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] at hL
    exact hL
  have hlinD (a : ℝ) : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => q⁻¹ * r) a :=
    ((differentiableAt_id).const_mul q⁻¹).mdifferentiableAt
  have hd : (show ℝ from mfderiv Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel 𝓘(ℝ, ℝ)
        (metricScalarAt (localPullMetric (scaleMetric q hq g) f hf)) z v) =
      q⁻¹ * (show ℝ from mfderiv Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel 𝓘(ℝ, ℝ) (metricScalarAt g) (f z) (mfderiv Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel f z v)) := by
    have e1 : (mfderiv Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel 𝓘(ℝ, ℝ)
          (metricScalarAt (localPullMetric (scaleMetric q hq g) f hf)) z v : ℝ) =
        (mfderiv Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel 𝓘(ℝ, ℝ) ((fun r : ℝ => q⁻¹ * r) ∘ fun y => metricScalarAt g (f y)) z v :
          ℝ) :=
      congrArg (fun F : N → ℝ => (mfderiv Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel 𝓘(ℝ, ℝ) F z v : ℝ)) hfun
    have e2 : (mfderiv Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel 𝓘(ℝ, ℝ) ((fun r : ℝ => q⁻¹ * r) ∘ fun y => metricScalarAt g (f y)) z v :
          ℝ) = (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => q⁻¹ * r) (metricScalarAt g (f z))
            (mfderiv Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel 𝓘(ℝ, ℝ) (fun y => metricScalarAt g (f y)) z v) : ℝ) :=
      mfderiv_comp_apply z (hlinD _) hcomp v
    have e3 : (mfderiv Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel 𝓘(ℝ, ℝ) (fun y => metricScalarAt g (f y)) z v : ℝ) =
        (mfderiv Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel 𝓘(ℝ, ℝ) (metricScalarAt g) (f z) (mfderiv Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel f z v) : ℝ) :=
      mfderiv_comp_apply (g := metricScalarAt g) z hg hfd v
    exact e1.trans (e2.trans ((hlin _ _).trans (congrArg (fun r : ℝ => q⁻¹ * r) e3)))
  have hinner : (localPullMetric (scaleMetric q hq g) f hf).inner z v v =
      q * g.inner (f z) (mfderiv Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel f z v) (mfderiv Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel f z v) := by
    rw [localPullMetric_inner, scaleMetric_inner]
  have hw := h (mfderiv Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel f z v)
  have hq' : 0 < q⁻¹ := inv_pos.mpr hq
  have hsq : Real.sqrt q⁻¹ * Real.sqrt q = 1 := by
    rw [← Real.sqrt_mul hq'.le, inv_mul_cancel₀ hq.ne', Real.sqrt_one]
  rw [hd, hR z, hinner, abs_mul, abs_of_pos hq', Real.sqrt_mul hq'.le,
    Real.sqrt_mul hq.le]
  calc q⁻¹ * |(show ℝ from mfderiv Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel 𝓘(ℝ, ℝ) (metricScalarAt g) (f z) (mfderiv Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel f z v))|
      ≤ q⁻¹ * (C * metricScalarAt g (f z) * Real.sqrt (metricScalarAt g (f z)) *
          Real.sqrt (g.inner (f z) (mfderiv Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel f z v) (mfderiv Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel f z v))) :=
        mul_le_mul_of_nonneg_left hw hq'.le
    _ = C * (q⁻¹ * metricScalarAt g (f z)) *
          (Real.sqrt q⁻¹ * Real.sqrt (metricScalarAt g (f z))) *
          (Real.sqrt q *
            Real.sqrt (g.inner (f z) (mfderiv Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel f z v) (mfderiv Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel f z v))) := by
        linear_combination (-(C * metricScalarAt g (f z) * Real.sqrt (metricScalarAt g (f z)) *
          Real.sqrt (g.inner (f z) (mfderiv Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel f z v) (mfderiv Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel f z v))) * q⁻¹) * hsq

end DifferentialGeometry.RicciFlow.Surgery.Topology
