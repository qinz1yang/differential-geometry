import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspBoundaryBD.TransportedTopWA
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspBoundaryBD.BoundaryIntegral
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspBoundaryBD.CurvatureKernel
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspP1.MeridianTop

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology MeasureTheory
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Topology.ThreeManifold Set
open scoped Manifold ContDiff Real
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
  {cores : PersistentHyperbolicCores F K}

theorem PrescribedCuspMeridianTop_CPQ.boundary_integral_le_TBD
    (M : PrescribedCuspMeridianTop_CPQ cores) :
    ∃ L : ℝ, 0 < L ∧ L < 1 ∧ ∀ (t : ℝ) (ht : M.exterior.start ≤ t), cores.accuracy t < 1 →
      ∀ (U : ℂ → (postStage F.observation t).Carrier) {s : Set ℂ}, IsOpen s →
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ U s → Metric.closedBall (0 : ℂ) 1 ⊆ s →
      (∀ q ∈ Metric.closedBall (0 : ℂ) 1, DiskMapConformalAt (postMetric F.observation t) U q) →
      ∀ {φ : ℝ → ℝ}, ContDiff ℝ ∞ φ → Monotone φ → φ π = φ (-π) + 1 →
      U ∘ circleMap 0 1 = loopLift (M.transported t ht) ∘ φ → ∀ {Kc : ℝ},
      (∀ x, Real.sqrt ((postMetric F.observation t).inner (loopLift (M.transported t ht) x)
        (riemannianCurveCurvature (postMetric F.observation t) (loopLift (M.transported t ht)) x)
        (riemannianCurveCurvature (postMetric F.observation t) (loopLift (M.transported t ht)) x))
        ≤ Kc) →
      |∫ θ in -π..π, diskMapTraceBoundaryDensity (postMetric F.observation t) U
        (loopLift (M.transported t ht)) φ θ| ≤
        Kc * (Real.sqrt (t * (1 + cores.accuracy t)) * L) := by
  obtain ⟨L, hL0, hL1, hsp⟩ := M.speed_transported_le_TBD
  refine ⟨L, hL0, hL1, fun t ht hacc U s hs hU hDs hconf φ hφ hmono hdeg htrace Kc hK => ?_⟩
  have hγ := M.transported_contMDiff_TBD t ht
  have hi := M.transported_velocity_ne_zero_TBD t ht hacc
  have h1 := abs_integral_diskMapTraceBoundaryDensity_le_BD (postMetric F.observation t) hs hU
    hDs hconf hγ hi (M.transported_periodic_TBD t ht) hφ hmono hdeg htrace hK
  have hKc : 0 ≤ Kc := (Real.sqrt_nonneg _).trans (hK 0)
  have hcont : Continuous (riemannianCurveSpeed (postMetric F.observation t)
      (loopLift (M.transported t ht))) := (contDiff_riemannianCurveSpeed _ hγ hi).continuous
  have h2 : ∫ x in (0 : ℝ)..1, riemannianCurveSpeed (postMetric F.observation t)
      (loopLift (M.transported t ht)) x ≤ Real.sqrt (t * (1 + cores.accuracy t)) * L := by
    have := intervalIntegral.integral_mono_on (μ := volume) (zero_le_one' ℝ)
      (hcont.intervalIntegrable (μ := volume) 0 1)
      (intervalIntegrable_const (μ := volume) (c := Real.sqrt (t * (1 + cores.accuracy t)) * L))
      (fun x _ => hsp t ht x)
    simpa using this
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hKc)

end DifferentialGeometry.RicciFlow.LongTime
