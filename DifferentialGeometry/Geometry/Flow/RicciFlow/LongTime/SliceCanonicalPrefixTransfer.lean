module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CanonicalNeighborhoodSlice
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SliceCurvatureNormFromScalarBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SliceSeeds

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : OrientedThreeStage.{u}} {g : P.Metric}

theorem canonical_prefix_core {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ}
    (Hp : AnalyticSurgeryProfile F δ) (s : RegularSlice F.observation)
    (v : Icc (0 : ℝ) s.history.horizon) :
    ∀ x : ((sliceTowerHistory s).stage ((sliceTowerHistory s).activeStage
        (restrictTime (sliceTowerHistory s) (sliceTowerTime s) v))).Carrier,
      (Hp.parameters.neckRadius v ^ 2)⁻¹ <
        metricScalarAt ((sliceTowerHistory s).stageMetric ((sliceTowerHistory s).activeStage
          (restrictTime (sliceTowerHistory s) (sliceTowerTime s) v))
          (restrictTime (sliceTowerHistory s) (sliceTowerTime s) v)) x →
      Nonempty (Geometry.Neck.SpatialCanonicalWitness ((sliceTowerHistory s).stageMetric
        ((sliceTowerHistory s).activeStage
          (restrictTime (sliceTowerHistory s) (sliceTowerTime s) v))
        (restrictTime (sliceTowerHistory s) (sliceTowerTime s) v))
        Hp.epsilon Hp.C1 Hp.C2 x) := by
  set N := sliceTowerHistory s
  set cut := sliceTowerTime s
  have hst : s.history.stage (s.history.activeStage v) =
      N.stage (N.activeStage (restrictTime N cut v)) := N.restrict_stageAt cut v
  have hm : HEq (s.history.stageMetric (s.history.activeStage v) v)
      (N.stageMetric (N.activeStage (restrictTime N cut v)) (restrictTime N cut v)) :=
    N.restrict_sliceMetric cut v
  exact stageMetric_transport hst hm
    (fun Q m => ∀ x : Q.Carrier, (Hp.parameters.neckRadius v ^ 2)⁻¹ < metricScalarAt m x →
      Nonempty (Geometry.Neck.SpatialCanonicalWitness m Hp.epsilon Hp.C1 Hp.C2 x))
    (slice_canonical Hp s v)

theorem canonical_prefix {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ}
    (Hp : AnalyticSurgeryProfile F δ) (s : RegularSlice F.observation)
    (v : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (hvs : (v : ℝ) ≤ s.time) :
    ∀ x : ((sliceTowerHistory s).stage ((sliceTowerHistory s).activeStage v)).Carrier,
      (Hp.parameters.neckRadius v ^ 2)⁻¹ <
        metricScalarAt ((sliceTowerHistory s).stageMetric
          ((sliceTowerHistory s).activeStage v) v) x →
      Nonempty (Geometry.Neck.SpatialCanonicalWitness ((sliceTowerHistory s).stageMetric
        ((sliceTowerHistory s).activeStage v) v) Hp.epsilon Hp.C1 Hp.C2 x) := by
  obtain ⟨v1, h0, h1⟩ := v
  exact canonical_prefix_core Hp s ⟨v1, h0, hvs⟩

theorem rm_bound_prefix {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ}
    (Hp : AnalyticSurgeryProfile F δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : RegularSlice F.observation)
      (v : Icc (0 : ℝ) (sliceTowerHistory s).horizon), (v : ℝ) ≤ s.time →
      ∀ (x : ((sliceTowerHistory s).stage ((sliceTowerHistory s).activeStage v)).Carrier)
        (Mb : ℝ), 1 ≤ Mb →
      metricScalarAt ((sliceTowerHistory s).stageMetric
        ((sliceTowerHistory s).activeStage v) v) x ≤ Mb →
      Real.sqrt (normSq0S ((sliceTowerHistory s).stageMetric
        ((sliceTowerHistory s).activeStage v) v) x 4
        (metricRm04At ((sliceTowerHistory s).stageMetric
          ((sliceTowerHistory s).activeStage v) v) x)) ≤ C * Mb := by
  obtain ⟨C, hC, hb⟩ := slice_rm_bound_of_scalar Hp
  refine ⟨C, hC, fun s v hvs => ?_⟩
  obtain ⟨v1, h0, h1⟩ := v
  set N := sliceTowerHistory s
  set cut := sliceTowerTime s
  let v' : Icc (0 : ℝ) s.history.horizon := ⟨v1, h0, hvs⟩
  have hst : s.history.stage (s.history.activeStage v') =
      N.stage (N.activeStage (restrictTime N cut v')) := N.restrict_stageAt cut v'
  have hm : HEq (s.history.stageMetric (s.history.activeStage v') v')
      (N.stageMetric (N.activeStage (restrictTime N cut v')) (restrictTime N cut v')) :=
    N.restrict_sliceMetric cut v'
  exact stageMetric_transport hst hm
    (fun Q m => ∀ (x : Q.Carrier) (Mb : ℝ), 1 ≤ Mb → metricScalarAt m x ≤ Mb →
      Real.sqrt (normSq0S m x 4 (metricRm04At m x)) ≤ C * Mb)
    (hb s v' hvs)

end DifferentialGeometry.RicciFlow.LongTime
