import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MicroGlueSliceTransfer
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CanonicalNeighborhoodScalarSpread
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EventRightFamily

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

theorem slice_canonical {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ}
    (Hp : AnalyticSurgeryProfile F δ) (s : RegularSlice F.observation)
    (v : Icc (0 : ℝ) s.history.horizon) :
    ∀ x, (Hp.parameters.neckRadius v ^ 2)⁻¹ <
        metricScalarAt (s.history.stageMetric (s.history.activeStage v) v) x →
      Nonempty (SpatialCanonicalWitness (s.history.stageMetric (s.history.activeStage v) v)
        Hp.epsilon Hp.C1 Hp.C2 x) := by
  have hv0 : (0 : ℝ) ≤ v := v.2.1
  have hvs : (v : ℝ) ≤ s.time := v.2.2
  let t : Icc (0 : ℝ) (v : ℝ) := ⟨v, hv0, le_rfl⟩
  have hst := F.observation.observe_slice_stage v s.time hv0 s.positive.le hvs t
  have hmet := F.observation.observe_slice_metric v s.time hv0 s.positive.le hvs t
  obtain ⟨hs0, hm0⟩ := postStage_eq_observe F.observation v hv0
  have hlast : (F.observation.observe v hv0).activeStage t =
      Fin.last (F.observation.observe v hv0).eventCount :=
    (F.observation.observe v hv0).activeStage_at_horizon
  have hst' : postStage F.observation v = s.history.stageAt v := by
    refine hs0.trans ?_
    have h1 : (F.observation.observe v hv0).stageAt t =
        (F.observation.observe v hv0).stage (Fin.last _) := by
      change (F.observation.observe v hv0).stage ((F.observation.observe v hv0).activeStage t) = _
      rw [hlast]
    exact h1.symm.trans hst
  have hm' : HEq (postMetric F.observation v)
      (s.history.stageMetric (s.history.activeStage v) v) := by
    refine hm0.trans ?_
    refine (stageMetric_heq_of_index_eq _ hlast.symm (v : ℝ)).trans ?_
    exact hmet
  exact stageMetric_transport hst' hm'
    (fun Q m => ∀ x : Q.Carrier, (Hp.parameters.neckRadius v ^ 2)⁻¹ < metricScalarAt m x →
      Nonempty (SpatialCanonicalWitness m Hp.epsilon Hp.C1 Hp.C2 x))
    (fun x hx => by
      obtain ⟨W, -⟩ := Hp.canonical v hv0 x hx
      exact ⟨W⟩)

theorem slice_scalar_spread {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ}
    (Hp : AnalyticSurgeryProfile F δ) (s : RegularSlice F.observation)
    (v : Icc (0 : ℝ) s.history.horizon)
    (x : (s.history.stage (s.history.activeStage v)).Carrier) {Mb : ℝ} (hMb : 0 < Mb)
    (hNM : (Hp.parameters.neckRadius v ^ 2)⁻¹ ≤ Mb)
    (hx : metricScalarAt (s.history.stageMetric (s.history.activeStage v) v) x ≤ Mb) :
    ∀ y ∈ riemannianBallOf (s.history.stageMetric (s.history.activeStage v) v) x
        (Real.sqrt (2 * Hp.C2 * Mb))⁻¹,
      metricScalarAt (s.history.stageMetric (s.history.activeStage v) v) y < 2 * Hp.C2 * Mb :=
  cn_scalar_spread _ Hp.C2_ge_one (slice_canonical Hp s v) x hMb hNM hx

end DifferentialGeometry.RicciFlow.LongTime
