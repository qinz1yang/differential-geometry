module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.AdapterAgeObject.Defs
public import DifferentialGeometry.Geometry.Metric.CurveVariation.Comparison
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.ENNReal.Operations
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapWitness
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

section Witness

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]

def rescale {h : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M} {δ : ℝ} {k : ℕ}
    {neck : NormalizedNeck h δ k} {fixed : StaticCapScaffold} {D : ℝ} {m : ℕ} {ε : ℝ}
    (W : StaticCapWitness neck fixed D m ε) (μ : ℝ) (hμ : 0 < μ) :
    StaticCapWitness (neck.rescale μ hμ) fixed D m ε :=
  { W with
    metric := scaleMetric μ⁻¹ (inv_pos.mpr hμ) W.metric
    retainedMetric := by
      letI := W.retainedCharts
      letI := W.retainedSmooth
      exact scaleMetric μ⁻¹ (inv_pos.mpr hμ) W.retainedMetric
    retained_metric_output := by
      let _ := W.retainedCharts
      let _ := W.retainedSmooth
      intro x V U
      rw [scaleMetric_inner, W.retained_metric_output x V U]
      rfl
    retained_metric_input := by
      let _ := W.retainedCharts
      let _ := W.retainedSmooth
      intro x V U
      rw [scaleMetric_inner, W.retained_metric_input x V U]
      rfl
    window_inner := by
      intro x V U
      rw [W.window_inner x V U, scaleMetric_inner]
      change neck.scale * _ = μ * neck.scale * (μ⁻¹ * _)
      rw [mul_assoc, mul_left_comm neck.scale μ⁻¹, mul_inv_cancel_left₀ (ne_of_gt hμ)]
    collapse_locallyLipschitz := by
      intro x
      obtain ⟨U, hU, L, hL⟩ := W.collapse_locallyLipschitz x
      refine ⟨U, hU, L, fun y hy z hz => ?_⟩
      rw [edistOf_scale, edistOf_scale]
      calc ENNReal.ofReal (Real.sqrt μ⁻¹) *
            riemannianEDistOf W.metric (W.collapse y) (W.collapse z)
          ≤ ENNReal.ofReal (Real.sqrt μ⁻¹) *
            (L * riemannianEDistOf h (neck.chart y.1) (neck.chart z.1)) :=
            mul_le_mul' le_rfl (hL y hy z hz)
        _ = L * (ENNReal.ofReal (Real.sqrt μ⁻¹) *
            riemannianEDistOf h (neck.chart y.1) (neck.chart z.1)) := by ring
    collapse_length := by
      intro γ a b hab hγ hfin
      have hscale : ∀ {N : Type u} [TopologicalSpace N] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N]
          [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ N] (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel N)
          (hc : 0 < μ⁻¹) (γ : ℝ → N) (a b : ℝ),
          Geometry.Metric.CurveVariation.riemannianCurveLength
            (scaleMetric (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) μ⁻¹ hc g) γ a b =
          ENNReal.ofReal (Real.sqrt μ⁻¹) *
            Geometry.Metric.CurveVariation.riemannianCurveLength g γ a b := by
        intro N _ _ _ g hc γ a b
        exact DifferentialGeometry.Geometry.riemannianCurveVariation_scaleMetric μ⁻¹
          hc g γ a b
      rw [hscale] at hfin ⊢
      rw [hscale]
      have hfin' : ENNReal.ofReal (Real.sqrt μ⁻¹) *
          Geometry.Metric.CurveVariation.riemannianCurveLength h (fun t => neck.chart (γ t).1) a b ≠ ⊤ := hfin
      have hne : Geometry.Metric.CurveVariation.riemannianCurveLength h (fun t => neck.chart (γ t).1) a b ≠ ⊤ := by
        intro htop
        apply hfin'
        rw [htop]
        exact ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (inv_pos.mpr hμ))).ne'
      exact mul_le_mul' le_rfl (W.collapse_length γ a b hab hγ hne) }

end Witness

end DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapWitness
