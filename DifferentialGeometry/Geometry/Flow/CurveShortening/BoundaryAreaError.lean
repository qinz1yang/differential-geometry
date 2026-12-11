module

public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.BoundaryAreaError
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.Defs
public import DifferentialGeometry.Geometry.Flow.CurveShortening.Connection
public import DifferentialGeometry.Geometry.Flow.CurveShortening.DiskArea.DiskVariationBoundaryFlux
public import DifferentialGeometry.Analysis.InnerProductSpace.Projection
public import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
public import DifferentialGeometry.Geometry.Metric.UnitTangent.Projection

@[expose] public section

noncomputable section
open DifferentialGeometry.Geometry.Measure

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk

open DifferentialGeometry.Geometry.Flow.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

def boundaryUnitTangent (u : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q))
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q) (x : ℝ) :
    TangentSpace 𝓘(ℝ, E) (u.map (diskBoundary (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))) :=
  (u.boundarySpeed g x)⁻¹ • u.boundaryTangent (diskBoundary (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))


def boundaryNormalVelocityErrorDensity (u : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q))
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q) (gamma : DifferentialGeometry.Topology.LoopSpace.RegularLoop 𝓘(ℝ, E) Q)
    (sigma : SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = gamma.toContinuousLoop (sigma.map theta))
    (V : ∀ z : Disk, TangentSpace 𝓘(ℝ, E) (u.map z)) (x : ℝ) : ℝ :=
  Real.sqrt (g.inner (u.map (diskBoundary (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)))
      (u.boundaryNormalVelocityError g gamma sigma htrace V x)
      (u.boundaryNormalVelocityError g gamma sigma htrace V x)) * u.boundarySpeed g x

theorem boundaryNormalVelocityErrorDensity_eq_unitTangentProjection
    (u : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q)) (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    (gamma : DifferentialGeometry.Topology.LoopSpace.RegularLoop 𝓘(ℝ, E) Q) (sigma : SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = gamma.toContinuousLoop (sigma.map theta))
    (V : ∀ z : Disk, TangentSpace 𝓘(ℝ, E) (u.map z)) (x : ℝ) :
    u.boundaryNormalVelocityErrorDensity g gamma sigma htrace V x =
      Real.sqrt (g.inner (u.map (diskBoundary (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)))
        (u.boundaryNormalVelocity g gamma sigma htrace V x -
          g.inner (u.map (diskBoundary (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)))
            (u.boundaryNormalVelocity g gamma sigma htrace V x) (u.boundaryUnitTangent g x) •
            u.boundaryUnitTangent g x)
        (u.boundaryNormalVelocity g gamma sigma htrace V x -
          g.inner (u.map (diskBoundary (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)))
            (u.boundaryNormalVelocity g gamma sigma htrace V x) (u.boundaryUnitTangent g x) •
            u.boundaryUnitTangent g x)) * u.boundarySpeed g x := by
  simp only [SmoothDisk.boundaryNormalVelocityErrorDensity, SmoothDisk.boundaryUnitTangent,
    SmoothDisk.boundarySpeed, SmoothDisk.boundaryTangent,
    SmoothDisk.boundaryNormalVelocityError]
  rw [DifferentialGeometry.Geometry.Metric.orthogonalProjection_eq_unitTangentProjection]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] in
theorem curveOfLoopFamily_lift_eq_map_diskBoundary
    (u : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q)) (gamma : DifferentialGeometry.Topology.LoopSpace.RegularLoop 𝓘(ℝ, E) Q)
    (sigma : SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = gamma.toContinuousLoop (sigma.map theta))
    (γ : ℝ → DifferentialGeometry.Topology.Homotopy.LoopModel.ContinuousFreeLoop Q) (t : ℝ)
    (hslice : ∀ θ : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle, γ t θ = gamma θ) (x : ℝ) :
    (curveOfLoopFamily γ).lift (sigma.lift x) t =
      u.map (diskBoundary (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) := by
  rw [CurveMap.lift, curveOfLoopFamily, htrace (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle), sigma.lift_eq x]
  exact hslice (sigma.lift x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)

theorem boundaryNormalVelocityErrorDensity_eq_curve
    (u : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q))
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) Q) (gamma : DifferentialGeometry.Topology.LoopSpace.RegularLoop 𝓘(ℝ, E) Q)
    (sigma : SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = gamma.toContinuousLoop (sigma.map theta))
    (V : ∀ z : Disk, TangentSpace 𝓘(ℝ, E) (u.map z))
    (γ : ℝ → DifferentialGeometry.Topology.Homotopy.LoopModel.ContinuousFreeLoop Q)
    (J : Set ℝ) (t : ℝ)
    (hpoint : ∀ x : ℝ, (curveOfLoopFamily γ).lift (sigma.lift x) t =
      u.map (diskBoundary (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)))
    (hvelocity : ∀ x : ℝ, V (diskBoundary (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) =
      (curveOfLoopFamily γ).velocity (I := 𝓘(ℝ, E)) J (sigma.lift x) t)
    (hcurvature : ∀ x : ℝ, u.boundaryCurvatureVelocity (G t) gamma sigma htrace x =
      (curveOfLoopFamily γ).curvatureVector G (sigma.lift x) t)
    (htangent : ∀ x : ℝ, u.boundaryTangent (diskBoundary (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) =
      deriv (sigma.lift) x • (curveOfLoopFamily γ).X (I := 𝓘(ℝ, E)) (sigma.lift x) t)
    (x : ℝ) :
    u.boundaryNormalVelocityErrorDensity (G t) gamma sigma htrace V x =
      (Real.sqrt ((curveOfLoopFamily γ).normSq G ((curveOfLoopFamily γ).normalVelocityError G J)
          (sigma.lift x) t) * (curveOfLoopFamily γ).speed G (sigma.lift x) t) *
        deriv (sigma.lift) x := by
  set c : CurveMap Q := curveOfLoopFamily γ with hc
  set a : ℝ := deriv (sigma.lift) x with ha
  set z : Disk := diskBoundary (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) with hz
  have hpointx : c.lift (sigma.lift x) t = u.map z := by rw [hpoint x, hz]
  have hW : u.boundaryNormalVelocity (G t) gamma sigma htrace V x =
      c.velocity J (sigma.lift x) t - c.curvatureVector G (sigma.lift x) t := by
    rw [SmoothDisk.boundaryNormalVelocity, hvelocity x, hcurvature x]
    rfl
  have hT : u.boundaryTangent z = a • c.X (I := 𝓘(ℝ, E)) (sigma.lift x) t := by
    rw [hz, ha, hc, htangent x]
  have ha_nonneg : 0 ≤ a := by rw [ha]; exact sigma.monotone_lift.deriv_nonneg
  have hsp : u.boundarySpeed (G t) x = a * c.speed G (sigma.lift x) t := by
    have h1 : u.boundarySpeed (G t) x = Real.sqrt ((G t).inner (u.map z)
        (u.boundaryTangent z) (u.boundaryTangent z)) := rfl
    have hs2 : (c.speed G (sigma.lift x) t) ^ 2 =
        (G t).inner (c.lift (sigma.lift x) t) (c.X (sigma.lift x) t) (c.X (sigma.lift x) t) :=
      Real.sq_sqrt
        (DifferentialGeometry.metric_inner_self_nonneg (G t) (c.lift (sigma.lift x) t) (c.X (sigma.lift x) t))
    rw [h1, ← hpointx, hT, SmoothRiemannianMetric.metric_inner_smul_self, ← hs2, Real.sqrt_mul (sq_nonneg a),
      Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_of_nonneg ha_nonneg,
      abs_of_nonneg (c.speed_nonneg G (sigma.lift x) t)]
  by_cases ha0 : a = 0
  · have hz0 : u.boundarySpeed (G t) x = 0 := by rw [hsp, ha0, zero_mul]
    simp only [SmoothDisk.boundaryNormalVelocityErrorDensity]
    rw [hz0, mul_zero, ha0, mul_zero]
  · have hproj : u.boundaryNormalVelocityError (G t) gamma sigma htrace V x =
        c.normalVelocityError G J (sigma.lift x) t := by
      simp only [SmoothDisk.boundaryNormalVelocityError, CurveMap.normalVelocityError,
        CurveMap.unitTangent, CurveMap.speed]
      rw [← hpointx, hW, hT]
      exact DifferentialGeometry.Geometry.Metric.orthogonalProjection_smul_eq_unitTangentProjection
        (G t) (c.lift (sigma.lift x) t)
        (c.velocity J (sigma.lift x) t - c.curvatureVector G (sigma.lift x) t)
        (c.X (sigma.lift x) t) a ha0
    have hsqrt : Real.sqrt ((G t).inner (u.map z)
          (u.boundaryNormalVelocityError (G t) gamma sigma htrace V x)
          (u.boundaryNormalVelocityError (G t) gamma sigma htrace V x)) =
        Real.sqrt ((G t).inner (c.lift (sigma.lift x) t)
          (c.normalVelocityError G J (sigma.lift x) t)
          (c.normalVelocityError G J (sigma.lift x) t)) := by
      rw [hproj, ← hpointx]
    simp only [SmoothDisk.boundaryNormalVelocityErrorDensity, CurveMap.normSq]
    rw [hsqrt, hsp, ha, hc]
    ring

theorem integral_boundaryNormalVelocityErrorDensity_eq_areaError
    (u : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q))
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) Q) (gamma : DifferentialGeometry.Topology.LoopSpace.RegularLoop 𝓘(ℝ, E) Q)
    (sigma : SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = gamma.toContinuousLoop (sigma.map theta))
    (V : ∀ z : Disk, TangentSpace 𝓘(ℝ, E) (u.map z))
    (γ : ℝ → DifferentialGeometry.Topology.Homotopy.LoopModel.ContinuousFreeLoop Q)
    (J : Set ℝ) (t : ℝ)
    (hpoint : ∀ x : ℝ, (curveOfLoopFamily γ).lift (sigma.lift x) t =
      u.map (diskBoundary (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)))
    (hvelocity : ∀ x : ℝ, V (diskBoundary (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) =
      (curveOfLoopFamily γ).velocity (I := 𝓘(ℝ, E)) J (sigma.lift x) t)
    (hcurvature : ∀ x : ℝ, u.boundaryCurvatureVelocity (G t) gamma sigma htrace x =
      (curveOfLoopFamily γ).curvatureVector G (sigma.lift x) t)
    (htangent : ∀ x : ℝ, u.boundaryTangent (diskBoundary (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) =
      deriv (sigma.lift) x • (curveOfLoopFamily γ).X (I := 𝓘(ℝ, E)) (sigma.lift x) t)
    (hcontinuous : Continuous (fun y : ℝ => Real.sqrt ((curveOfLoopFamily γ).normSq G
        ((curveOfLoopFamily γ).normalVelocityError G J) y t) * (curveOfLoopFamily γ).speed G y t))
    (hperiodic : Function.Periodic (fun y : ℝ => Real.sqrt ((curveOfLoopFamily γ).normSq G
        ((curveOfLoopFamily γ).normalVelocityError G J) y t) *
        (curveOfLoopFamily γ).speed G y t) 1) :
    (∫ x in (0 : ℝ)..1, u.boundaryNormalVelocityErrorDensity (G t) gamma sigma htrace V x) =
      (curveOfLoopFamily γ).areaError G J t := by
  have hρ : ∀ x ∈ uIcc (0 : ℝ) 1,
      u.boundaryNormalVelocityErrorDensity (G t) gamma sigma htrace V x =
        (fun y : ℝ => Real.sqrt ((curveOfLoopFamily γ).normSq G
          ((curveOfLoopFamily γ).normalVelocityError G J) y t) *
          (curveOfLoopFamily γ).speed G y t) (sigma.lift x) * deriv (sigma.lift) x := by
    intro x _
    exact u.boundaryNormalVelocityErrorDensity_eq_curve G gamma sigma htrace V γ J t
      hpoint hvelocity hcurvature htangent x
  rw [intervalIntegral.integral_congr hρ,
    intervalIntegral_comp_lift_mul_deriv_eq sigma _ hcontinuous hperiodic]
  simp only [CurveMap.areaError, CurveMap.integral]

end DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk
