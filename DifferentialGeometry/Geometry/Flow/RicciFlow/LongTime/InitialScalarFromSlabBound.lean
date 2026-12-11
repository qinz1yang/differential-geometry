module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MicroGlueSliceTransfer

public section

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ}

theorem initial_scalar_le_of_slab_scalar_bound (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ)
    (s : RegularSlice F.observation) (Ctime : ℝ≥0) (hP2 : hasUniformScalarTimeDerivativeBound Hp Ctime) {M t₁ : ℝ}
    (hM : 0 < M) (hq : (Hp.parameters.neckRadius s.time ^ 2)⁻¹ ≤ M)
    (hlt : (sliceHistory F s).time (Fin.last (sliceHistory F s).eventCount) ≤ t₁)
    (ht₁ : t₁ < s.time) (first : Fin ((sliceHistory F s).eventCount + 1))
    (hle : first ≤ Fin.last (sliceHistory F s).eventCount)
    (y : ((sliceHistory F s).stage (Fin.last (sliceHistory F s).eventCount)).Carrier)
    (A : BackwardPointTrace (sliceHistory F s).toHistory first
      (Fin.last (sliceHistory F s).eventCount) hle y)
    (hy : metricScalarAt ((sliceSlab F s).flow.metric t₁) y ≤ M)
    (htime : 4 * Ctime * M * (t₁ - (sliceHistory F s).time first) ≤ 1) :
    metricScalarAt ((sliceHistory F s).initialMetric first) (A.point first le_rfl hle) ≤ 4 * M := by
  have hpast : (sliceHistory F s).time first ≤
      (sliceHistory F s).time (Fin.last (sliceHistory F s).eventCount) :=
    (sliceHistory F s).time_strictMono.monotone hle
  have hC : (0 : ℝ) ≤ Ctime * M := mul_nonneg Ctime.coe_nonneg hM.le
  have hslab : ((sliceSlab F s).restrictIncoming le_rfl (sliceSlab F s).lt le_rfl).flow.scalar
      ((sliceHistory F s).time (Fin.last (sliceHistory F s).eventCount)) y ≤ 2 * M := by
    refine DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.scalar_le_two_mul_of_derivativeBoundBefore
      ((sliceSlab F s).restrictIncoming le_rfl (sliceSlab F s).lt le_rfl) (Ctime := Ctime)
      (qcan := M) (M := M) (t := t₁) (u := (sliceHistory F s).time (Fin.last (sliceHistory F s).eventCount))
      (v := (sliceHistory F s).time (Fin.last (sliceHistory F s).eventCount)) y
      (fun z τ hτ hqz => sliceSlab_derivative Hp s Ctime M hP2 hq z τ ⟨hτ.1, lt_trans hτ.2 ht₁⟩ hqz)
      ht₁ le_rfl le_rfl hlt hM le_rfl hy ?_
    nlinarith
  have hinit : ((sliceSlab F s).restrictIncoming le_rfl (sliceSlab F s).lt le_rfl).flow.scalar
      ((sliceHistory F s).time (Fin.last (sliceHistory F s).eventCount)) y =
      metricScalarAt ((sliceHistory F s).initialMetric (Fin.last (sliceHistory F s).eventCount)) y := by
    change metricScalarAt ((sliceSlab F s).flow.metric _) y = _
    rw [sliceSlab_initial]
  rw [hinit] at hslab
  have hder := sliceHistory_eventSlabsDerivative Hp s Ctime M hP2 hq
  have h := BackwardPointTrace.scalar_le_two_mul_of_time_sub_le (H := (sliceHistory F s).toHistory)
    _ first hle y A (q := M) (Q := 2 * M) (C := Ctime) hM (by linarith)
    (fun i hf hl τ hτ hqτ => hder i (lt_of_lt_of_le i.castSucc_lt_succ hl) _ _ hτ hqτ) hslab
    (by nlinarith)
  linarith

end DifferentialGeometry.RicciFlow.LongTime
