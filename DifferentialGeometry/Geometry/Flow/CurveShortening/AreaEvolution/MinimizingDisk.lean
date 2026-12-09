module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.AreaError.Boundary
public import DifferentialGeometry.Geometry.Flow.CurveShortening.AreaError.Congruence
public import DifferentialGeometry.Geometry.Flow.CurveShortening.AreaError.Diffeomorphism
public import DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Diffeomorphism
public import DifferentialGeometry.Geometry.Flow.CurveShortening.ConformalAreaDensity
public import DifferentialGeometry.Geometry.Flow.CurveShortening.DiskArea.PlateauUpperComparison
public import DifferentialGeometry.Topology.LoopSpace.WeaklyMonotone.Fibers
public import DifferentialGeometry.Topology.Manifold.ModelChange.StandardModel
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.DiskTransport

public section

section

noncomputable section

open DifferentialGeometry.Geometry.Measure

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.Extinction.Width

open CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  [T2Space Q] [CompactSpace Q]

theorem SmoothDisk.integrableOn_scalar_mul_conformalFactor
    (u : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q)) (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q) :
    IntegrableOn (DifferentialGeometry.Geometry.Measure.diskExtension (fun z : Disk =>
      metricScalarAt (I := 𝓘(ℝ, E)) g (u.map z) * u.conformalFactor g z))
      (Metric.closedBall (0 : ℂ) 1) := by
  obtain ⟨U, hU⟩ := SmoothDisk.exists_smoothDiskExtension u
  obtain ⟨hUeq, N, hN, hDN, hUN⟩ := hU
  have hcont : ContinuousOn (fun z : ℂ => metricScalarAt (I := 𝓘(ℝ, E)) g (U z) *
      diskMapConformalCoefficient g U z) (Metric.closedBall (0 : ℂ) 1) :=
    ((metricScalar_smooth g).continuous.comp_continuousOn (hUN.continuousOn.mono hDN)).mul
      ((contDiffOn_diskMapConformalCoefficient g hN hUN).continuousOn.mono hDN)
  refine (hcont.integrableOn_compact (isCompact_closedBall (0 : ℂ) 1)).congr_fun_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
  rw [show DifferentialGeometry.Geometry.Measure.diskExtension (fun w : Disk => metricScalarAt (I := 𝓘(ℝ, E)) g (u.map w) *
      u.conformalFactor g w) z = metricScalarAt (I := 𝓘(ℝ, E)) g (u.map ⟨z, hz⟩) *
      u.conformalFactor g ⟨z, hz⟩ from dite_eq_left hz]
  rw [SmoothDisk.conformalFactor_eq_diskMapConformalCoefficient u g ⟨hUeq, N, hN, hDN, hUN⟩,
    hUeq ⟨z, hz⟩]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] [CompactSpace Q] in
theorem SmoothDisk.nonconstant_of_embedded_trace
    (u : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q))
    (gamma : RegularLoop 𝓘(ℝ, E) Q) (sigma : SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = gamma (sigma.map theta))
    (hemb : Topology.IsEmbedding (gamma : Surgery.Topology.Circle → Q)) :
    ¬ ∃ q : Q, ∀ z : Disk, u.map z = q := by
  have hσ : DifferentialGeometry.Geometry.IsWeaklyMonotoneOnce sigma.map :=
    ⟨sigma.lift, sigma.smooth_lift.continuous,
      fun t => (sigma.lift_eq t).symm, Or.inl ⟨sigma.monotone_lift, sigma.increment⟩⟩
  rintro ⟨q, hq⟩
  have hconst (theta : Surgery.Topology.Circle) : gamma theta = q := by
    obtain ⟨x, hx⟩ := hσ.surjective theta
    rw [← hx, ← htrace x]
    exact hq _
  have heq : (((1 / 2 : ℝ) : Surgery.Topology.Circle)) = 0 :=
    hemb.injective ((hconst _).trans (hconst _).symm)
  have hreal := (AddCircle.coe_eq_zero_iff_of_mem_Ico
    (p := (1 : ℝ)) (a := (1 / 2 : ℝ)) (by norm_num)).mp heq
  norm_num at hreal

theorem SmoothDisk.intervalIntegrable_boundaryNormalVelocityError_isotopy
    {D : RealTimeInterval} (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    (hG : MetricFamilySmoothOn D G) {J : Set ℝ} (hJ : J ⊆ D.regular)
    (hJuniq : UniqueDiffOn ℝ J)
    (γ : ℝ → Surgery.Topology.ContinuousFreeLoop Q)
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := 𝓘(ℝ, E)) J)
    (hi : (curveOfLoopFamily γ).ImmersedOn (I := 𝓘(ℝ, E)) J)
    {t : ℝ} (ht : t ∈ J)
    (u : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q))
    (gamma : RegularLoop 𝓘(ℝ, E) Q) (hslice : γ t = gamma.toContinuousLoop)
    (sigma : SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = gamma (sigma.map theta))
    (Phi : ℝ → Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) Q Q ∞)
    (hid : ∀ q, Phi t q = q)
    (hboundary : ∀ s ∈ J, ∀ theta, Phi s (γ t theta) = γ s theta) :
    IntervalIntegrable (u.boundaryNormalVelocityErrorDensity (G t) gamma sigma htrace
      (u.isotopyVelocity Phi J t hid)) volume (0 : ℝ) 1 := by
  obtain ⟨U, hU⟩ := SmoothDisk.exists_smoothDiskExtension u
  have htraceγ : ∀ theta, u.map (diskBoundary theta) = γ t (sigma.map theta) := by
    rw [hslice]
    exact htrace
  have hpoint := SmoothDisk.curveOfLoopFamily_lift_eq_map_diskBoundary u gamma sigma htrace γ t
    (fun theta => congrArg (fun f : Surgery.Topology.ContinuousFreeLoop Q => f theta) hslice)
  have hvelocity := SmoothDisk.isotopyVelocity_boundary_eq_curve_velocity u γ sigma ht
    htraceγ Phi hid hboundary
  have hcurvature := SmoothDisk.boundaryCurvatureVelocity_eq_curve_curvatureVector
    u G gamma sigma htrace γ t hslice
  have htangent (x : ℝ) : u.boundaryTangent (diskBoundary (x : Surgery.Topology.Circle)) =
      deriv sigma.lift x • (curveOfLoopFamily γ).X (I := 𝓘(ℝ, E)) (sigma.lift x) t := by
    have htan := SmoothDisk.boundaryTangent_eq_deriv_lift_smul_loopVelocity u gamma sigma htrace hU
      x
    have hX : (curveOfLoopFamily γ).X (I := 𝓘(ℝ, E)) (sigma.lift x) t =
        loopVelocity (I := 𝓘(ℝ, E)) gamma.toContinuousLoop (sigma.lift x) := by
      change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun y : ℝ => γ t (y : Surgery.Topology.Circle))
          (sigma.lift x) 1 = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
            (fun y : ℝ => gamma.toContinuousLoop (y : Surgery.Topology.Circle)) (sigma.lift x) 1
      rw [hslice]
    rw [hX]
    exact htan
  have hcont : Continuous (fun y : ℝ => Real.sqrt ((curveOfLoopFamily γ).normSq G
      ((curveOfLoopFamily γ).normalVelocityError G J) y t) * (curveOfLoopFamily γ).speed G y t) :=
        by
    have hdensity := CurveMap.continuousOn_normalVelocityError_density G hG hJ hJuniq
      (curveOfLoopFamily γ) hγ hi
    exact continuousOn_univ.mp (hdensity.comp
      (continuous_id.prodMk continuous_const).continuousOn
      (show MapsTo (fun y : ℝ => (y, t)) univ (univ ×ˢ J) from fun y _ => ⟨mem_univ y, ht⟩))
  have heq : (u.boundaryNormalVelocityErrorDensity (G t) gamma sigma htrace
      (u.isotopyVelocity Phi J t hid)) = fun x : ℝ =>
      (Real.sqrt ((curveOfLoopFamily γ).normSq G ((curveOfLoopFamily γ).normalVelocityError G J)
        (sigma.lift x) t) * (curveOfLoopFamily γ).speed G (sigma.lift x) t) * deriv sigma.lift x :=
          by
    funext x
    exact SmoothDisk.boundaryNormalVelocityErrorDensity_eq_curve u G gamma sigma htrace
      (u.isotopyVelocity Phi J t hid) γ J t hpoint hvelocity hcurvature htangent x
  rw [heq]
  exact ((hcont.comp sigma.smooth_lift.continuous).mul
    (sigma.smooth_lift.continuous_deriv (by simp))).intervalIntegrable 0 1

variable [SigmaCompactSpace Q]

end DifferentialGeometry.RicciFlow.Extinction.Width

end

end

section

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening
open DifferentialGeometry.Geometry.Measure

open Surgery.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M] [SigmaCompactSpace M]

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening

end

end

section

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening
open DifferentialGeometry.Geometry.Measure

open Surgery.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [SigmaCompactSpace M]
  {A : Type*} [TopologicalSpace A] [ChartedSpace E A] [IsManifold 𝓘(ℝ, E) ∞ A]
  [T2Space A] [CompactSpace A] [SigmaCompactSpace A]

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening

end

end
