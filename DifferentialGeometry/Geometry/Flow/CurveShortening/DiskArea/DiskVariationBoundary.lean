module

public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.DiskVariationBoundary
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import DifferentialGeometry.Geometry.Curvature.DiskTraceDensity
public import DifferentialGeometry.Geometry.Flow.CurveShortening.DiskArea.DiskVariation
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.PlateauDiskSmoothness
public import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

public section

noncomputable section
open DifferentialGeometry.Geometry.Measure

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Geometry.Flow.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

theorem Flow.CurveShortening.DiskArea.curvatureVector_loop_eq_riemannianCurveCurvature
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q) (γ : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle → Q) (x t : ℝ) :
    CurveMap.curvatureVector (fun θ _ => γ θ) (fun _ => g) x t =
      riemannianCurveCurvature g (fun y => γ (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) x := rfl

omit [FiniteDimensional ℝ E] in
theorem MinimalSurface.Plateau.SmoothDisk.boundarySpeed_eq_diskMapConformalCoefficient
    (u : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q)) (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    {U : ℂ → Q} (hU : SmoothDiskExtension (E := E) u.map U) (x : ℝ)
    (hconf : DiskMapConformalAt g U (circleMap 0 1 (2 * Real.pi * x))) :
    u.boundarySpeed g x = 2 * Real.pi *
      Real.sqrt (diskMapConformalCoefficient g U (circleMap 0 1 (2 * Real.pi * x))) := by
  simp only [SmoothDisk.boundarySpeed]
  set z : Disk := diskBoundary (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) with hzdef
  have hz : (z : ℂ) = circleMap 0 1 (2 * Real.pi * x) := by
    have h := diskBoundary_angle (2 * Real.pi * x)
    have hθ : 2 * Real.pi * x / (2 * Real.pi) = x := by field_simp
    rw [hθ] at h
    exact h
  have hnorm : ‖(z : ℂ)‖ = 1 := by
    rw [hz, circleMap]
    simp [Complex.norm_exp]
  have hd (w : ℂ) : (u.differential z w : E) = (diskMapPartial (M := Q) U z w : E) :=
    SmoothDisk.differential_eq_diskMapPartial u hU z w
  have hpoint : u.map z = U z := (hU.1 z).symm
  have hconfz : DiskMapConformalAt g U (z : ℂ) := by rw [hz]; exact hconf
  have hinner : g.inner (U z) (diskMapPartial (M := Q) U z (Complex.I * (z : ℂ)))
      (diskMapPartial (M := Q) U z (Complex.I * (z : ℂ))) =
      diskMapConformalCoefficient g U (z : ℂ) := by
    rw [hconfz.inner_partials, diskMapConformalCoefficient]
    have h1 : inner ℝ (Complex.I * (z : ℂ)) (Complex.I * (z : ℂ)) = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_mul, Complex.norm_I, one_mul, hnorm, one_pow]
    rw [h1, mul_one]
  have hsmul : diskMapPartial (E := E) (M := Q) U z ((2 * Real.pi : ℝ) • (Complex.I * (z : ℂ))) =
      (2 * Real.pi : ℝ) • diskMapPartial (E := E) (M := Q) U z (Complex.I * (z : ℂ)) := by
    rw [diskMapPartial, diskMapPartial]
    exact map_smul (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z) _ _
  rw [hpoint, hd ((2 * Real.pi : ℝ) • (Complex.I * (z : ℂ))), hsmul,
    SmoothRiemannianMetric.metric_inner_smul_self g (U z) (2 * Real.pi)
      (diskMapPartial (M := Q) U z (Complex.I * (z : ℂ))),
    hinner, hz]
  rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 * Real.pi) ^ 2),
    Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]

omit [FiniteDimensional ℝ E] in
theorem MinimalSurface.Plateau.SmoothDisk.inwardConormal_eq_diskMapInwardConormal
    (u : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q)) (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    {U : ℂ → Q} (hU : SmoothDiskExtension (E := E) u.map U) (z : Disk) :
    (u.inwardConormal g z : E) = (diskMapInwardConormal g U (z : ℂ) : E) := by
  have hpt : U (z : ℂ) = u.map z := hU.1 z
  have hd (v : ℂ) : (u.differential z v : E) = (diskMapPartial (M := Q) U z v : E) :=
    SmoothDisk.differential_eq_diskMapPartial u hU z v
  have hcoeff' : diskMapConformalCoefficient g U (z : ℂ) = u.conformalFactor g z := by
    rw [diskMapConformalCoefficient, SmoothDisk.conformalFactor, hpt, ← hd 1]
  have hcoeff : u.conformalFactor g z = diskMapConformalCoefficient g U (z : ℂ) := hcoeff'.symm
  rw [SmoothDisk.inwardConormal, diskMapInwardConormal, hcoeff]
  by_cases h : 0 < diskMapConformalCoefficient g U (z : ℂ)
  · rw [ite_eq_left h, ← hd (z : ℂ)]
    rfl
  · rw [ite_eq_right h]
    have hnn := diskMapConformalCoefficient_nonneg g U (z : ℂ)
    have hzero : diskMapConformalCoefficient g U (z : ℂ) = 0 := le_antisymm (not_lt.mp h) hnn
    rw [hzero, Real.sqrt_zero, inv_zero, neg_zero, zero_smul]
    rfl

theorem MinimalSurface.Plateau.SmoothDisk.boundaryCurvatureDensity_eq_diskMapTraceBoundaryDensity
    (u : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q)) (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    {U : ℂ → Q} (hU : SmoothDiskExtension (E := E) u.map U)
    (γ : DifferentialGeometry.Topology.LoopSpace.RegularLoop 𝓘(ℝ, E) Q) (sigma : SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = γ (sigma.map theta))
    (hconf : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, DiskMapConformalAt g U z) (x : ℝ) :
    u.boundaryCurvatureDensity g γ sigma htrace x =
      2 * Real.pi * diskMapTraceBoundaryDensity g U
        (fun t : ℝ => γ (t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))
        (fun θ => sigma.lift (θ / (2 * Real.pi))) (2 * Real.pi * x) := by
  have hbc : u.boundaryCurvatureDensity g γ sigma htrace x =
      g.inner (u.map (diskBoundary (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)))
        (CurveMap.curvatureVector (fun theta _ => γ.toContinuousLoop theta) (fun _ => g)
          (sigma.lift x) 0)
        (u.inwardConormal g (diskBoundary (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))) *
        u.boundarySpeed g x := rfl
  rw [hbc]
  set z : Disk := diskBoundary (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) with hzdef
  have hz : (z : ℂ) = circleMap 0 1 (2 * Real.pi * x) := by
    have h := diskBoundary_angle (2 * Real.pi * x)
    have hθ : 2 * Real.pi * x / (2 * Real.pi) = x := by field_simp
    rw [hθ] at h
    exact h
  have hzmem : (z : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [hz]
    simp [circleMap, Metric.mem_closedBall, Complex.norm_exp, Complex.mul_re]
  have hφ : (2 * Real.pi * x) / (2 * Real.pi) = x :=
    mul_div_cancel_left₀ _ (by positivity : (2 * Real.pi) ≠ 0)
  have hpoint : U (z : ℂ) = u.map z := hU.1 z
  have hcurve : CurveMap.curvatureVector (fun theta _ => γ.toContinuousLoop theta) (fun _ => g)
      (sigma.lift x) 0 =
      riemannianCurveCurvature g (fun t : ℝ => γ (t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))
        (sigma.lift x) := rfl
  have hinward : (u.inwardConormal g z : E) = (diskMapInwardConormal g U (z : ℂ) : E) :=
    SmoothDisk.inwardConormal_eq_diskMapInwardConormal u g hU z
  have hspeed : u.boundarySpeed g x =
      2 * Real.pi * Real.sqrt (diskMapConformalCoefficient g U (z : ℂ)) := by
    rw [SmoothDisk.boundarySpeed_eq_diskMapConformalCoefficient u g hU x
      (by rw [← hz]; exact hconf (z : ℂ) hzmem), hz]
  rw [diskMapTraceBoundaryDensity, ← hz, hpoint, hcurve, hφ, hspeed, ← hinward]
  ring

end DifferentialGeometry.Geometry
