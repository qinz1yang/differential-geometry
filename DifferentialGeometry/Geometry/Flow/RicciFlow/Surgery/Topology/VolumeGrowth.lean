import Mathlib.Analysis.Calculus.Deriv.MeanValue
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.VolumeContinuity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.VolumeGrowth
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventData
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Analysis.Integration.Measure.Family.NormalizedVolume

noncomputable section

open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.RicciFlow

universe u

variable {P : OrientedThreeStage.{u}} {a b : ℝ}

private local instance : MeasurableSpace P.Carrier := borel P.Carrier
private local instance : BorelSpace P.Carrier := ⟨rfl⟩

theorem OrientedThreeStage.ClosedSlab.antitoneOn_exp_mul_volume
    (G : P.ClosedSlab a b) (K : ℝ)
    (hscalar : ∀ t ∈ Icc a b, ∀ x : P.Carrier,
      -K ≤ metricScalarAt (G.flow.base.metric t) x) :
    AntitoneOn
      (fun t : ℝ => Real.exp (-K * t) *
        (riemannianVolumeMeasure (𝓡 3) P.Carrier (G.flow.base.metric t) univ).toReal)
      (Icc a b) := by
  have hcontV := SolutionOn.continuousOn_volume G.flow G.equation
  apply DifferentialGeometry.Integral.Measure.antitoneOn_exp_mul_volume_of_scalar_lower_bound
    (mu := fun t =>
      riemannianVolumeMeasure (𝓡 3) P.Carrier (G.flow.base.metric t))
    (V := fun t =>
      (riemannianVolumeMeasure (𝓡 3) P.Carrier
        (G.flow.base.metric t) univ).toReal)
    (s := fun t x => metricScalarAt (G.flow.base.metric t) x)
    (convex_Icc a b) hcontV
  · intro t ht
    exact riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (G.flow.base.metric t)
  · intro t ht
    simp only [integral_const, smul_eq_mul, mul_one, Measure.real_def]
  · intro t ht
    have hti : t ∈ Ioo a b := by simpa only [interior_Icc] using ht
    have hreg : t ∈ (RealTimeInterval.closed a b G.lt.le).regular :=
      ⟨hti.1, hti.2⟩
    exact G.flow.hasDerivAt_volume G.equation hreg
  · intro t ht
    have hti : t ∈ Ioo a b := by simpa only [interior_Icc] using ht
    exact hscalar t ⟨hti.1.le, hti.2.le⟩
  · intro t ht
    let : IsFiniteMeasure
        (riemannianVolumeMeasure (𝓡 3) P.Carrier
          (G.flow.base.metric t)) :=
      riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
        (G.flow.base.metric t)
    exact (metricScalar_smooth (G.flow.base.metric t)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem OrientedThreeStage.ClosedSlab.exp_mul_volume_le_endpoint
    (G : P.ClosedSlab a b) (K : ℝ)
    (hscalar : ∀ t ∈ Icc a b, ∀ x : P.Carrier,
      -K ≤ metricScalarAt (G.flow.base.metric t) x) :
    ∀ t ∈ Icc a b,
      Real.exp (-K * t) *
          (riemannianVolumeMeasure (𝓡 3) P.Carrier (G.flow.base.metric t) univ).toReal ≤
        Real.exp (-K * a) *
          (riemannianVolumeMeasure (𝓡 3) P.Carrier (G.flow.base.metric a) univ).toReal := by
  intro t ht
  exact G.antitoneOn_exp_mul_volume K hscalar ⟨le_rfl, G.lt.le⟩ ⟨ht.1, ht.2⟩ ht.1

end DifferentialGeometry.RicciFlow.Surgery.Topology
