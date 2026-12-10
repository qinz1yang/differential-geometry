module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Derivatives.TerminalBall
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorCurvature
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorFootprint
public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Metric.ClosedIntervalNormBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BackwardTrace.Scalar
public import DifferentialGeometry.Geometry.Neck.NormalizedFootprint
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Metric.QuadraticForm
public import DifferentialGeometry.Analysis.Pinching.Admissible
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.LocalPullDistanceComparison
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result

public section

section

noncomputable section
open Set Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount}

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

private theorem abs_metric_deriv_le_riemannNorm
    (j : Fin H.eventCount) {t : ℝ} (ht : t ∈ Ioo (H.time j.castSucc) (H.time j.succ))
    (x : (H.stage j.castSucc).Carrier) (v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) :
    |deriv (fun u => ((H.event j).incoming.flow.metric u).inner x v v) t| ≤
      18 * (H.event j).incoming.riemannNorm t x *
        ((H.event j).incoming.flow.metric t).inner x v v := by
  let S := (H.event j).incoming.flow
  have h := DifferentialGeometry.RicciFlow.abs_deriv_metric_inner_le_riemannNorm
    S (H.event j).incoming.equation ht x v
  have hdim : (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace : ℝ) = 3 := by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]
  unfold DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.riemannNorm
  rw [show (18 : ℝ) = 2 * (3 : ℝ) ^ 2 by norm_num]
  simpa only [hdim] using h

private theorem abs_extendedMetric_derivWithin_le_riemannNorm
    (j : Fin H.eventCount) {t : ℝ} (ht : t ∈ Icc (H.time j.castSucc) (H.time j.succ))
    (y : (H.event j).incoming.terminalRegularOpen)
    (v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y) :
    |derivWithin (fun u => ((H.event j).terminal.extendedMetric u).inner y v v)
      (Icc (H.time j.castSucc) (H.time j.succ)) t| ≤
      18 * Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S ((H.event j).terminal.extendedMetric t) y 4
        (metricRm04At ((H.event j).terminal.extendedMetric t) y)) *
        ((H.event j).terminal.extendedMetric t).inner y v v := by
  let W : TopologicalSpace.Opens (H.event j).incoming.terminalRegularOpen := ⊤
  let z : W := ⟨y, mem_univ y⟩
  have hh := abs_metric_inner_derivWithin_le_riemannNorm
    ((H.event j).terminal.closedSolution W)
    ((H.event j).terminal.closedSolution_isSolutionOn W le_rfl (H.event j).incoming.lt)
    (H.event j).incoming.lt Subset.rfl Subset.rfl
    ht z v
  simp only [DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.TerminalLimitMetric.closedSolution_metric,
    DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, metricRm04_apply] at hh
  rw [Geometry.Neck.rmNormSq_restrictOpen] at hh
  have hd : (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace : ℝ) = 3 := by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]
  rw [hd] at hh
  change |derivWithin (fun u => ((H.event j).terminal.extendedMetric u).inner y v v)
    (Icc (H.time j.castSucc) (H.time j.succ)) t| ≤
    2 * (3 : ℝ)^2 * Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S ((H.event j).terminal.extendedMetric t) y 4
      (metricRm04At ((H.event j).terminal.extendedMetric t) y)) *
      ((H.event j).terminal.extendedMetric t).inner y v v at hh
  exact hh.trans_eq (by ring)

theorem _root_.DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck.exists_compact_footprint_historical_curvature_bound
    {δ₀ δ eps : ℝ} {k : ℕ} (N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck (H.event i).terminal.metric δ₀ k)
    (hδ : δ₀ ≤ δ) (hδ1 : δ < 1) (hprecision : δ₀ ≤ eps)
    (hsmall : eps ≤ 1 / 8646) (hk : ⌈eps⁻¹⌉₊ ≤ k)
    (a : ℝ) (ha : 24 < a) (hpublic : δ⁻¹ + 1 ≤ a) (hfit : 4 * a < eps⁻¹)
    {q : ℝ} {C : ℝ≥0} (hq : 0 < q) (hqQ : q ≤ N.scale)
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (first : Fin (H.eventCount + 1)) (hle : first ≤ i.castSucc)
    (hbound : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.castSucc ≤ i.castSucc →
      ∀ x : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      q < (H.event j).incoming.flow.scalar t x →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t x ^ 2)
    (hpinch : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.castSucc ≤ i.castSucc →
      PhiAlmostNonnegative (H.event j).incoming.flow
        (Ico (H.time j.castSucc) (H.time j.succ)) Phi) :
    ∃ K : Set (H.event i).incoming.terminalRegularOpen,
      K = N.chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ₀ | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a} ∧
      IsCompact K ∧ IsConnected K ∧ N.center ∈ K ∧
      range (N.monoDelta hδ hδ1).chart ⊆ interior K ∧
      IsCompact (riemannianClosedBallOf (H.event i).terminal.metric N.center
        (2*a / Real.sqrt N.scale)) ∧
      riemannianClosedBallOf (H.event i).terminal.metric N.center
        (2*a / Real.sqrt N.scale) ⊆ interior K ∧
      (∀ x ∈ K, metricScalarAt (H.event i).terminal.metric x ≤ (3 / 2 : ℝ) * N.scale) ∧
      (∀ x ∈ K, ∀ A : BackwardPointTrace H first i.castSucc hle x.val,
        ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.castSucc ≤ i.castSucc,
        ∀ t ∈ Ico (H.time j.castSucc) (H.time j.succ),
        6 * C * (H.time i.succ - t) * N.scale ≤ 1 →
          (H.event j).incoming.flow.scalar t (A.point j.castSucc hf hl) ≤ 2 * N.scale ∧
          (H.event j).incoming.riemannNorm t (A.point j.castSucc hf hl) ≤
            4 * Real.sqrt 3 * (N.scale + Phi (4*N.scale) + Phi 0) ∧
          ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel (A.point j.castSucc hf hl),
            H.time j.castSucc < t →
            |deriv (fun u => ((H.event j).incoming.flow.metric u).inner
              (A.point j.castSucc hf hl) v v) t| ≤
                72 * Real.sqrt 3 * (N.scale + Phi (4*N.scale) + Phi 0) *
                  ((H.event j).incoming.flow.metric t).inner
                    (A.point j.castSucc hf hl) v v) ∧
      ∀ x ∈ K, ∀ A : BackwardPointTrace H first i.castSucc hle x.val,
        ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.castSucc ≤ i.castSucc,
        ∀ y : (H.event j).incoming.terminalRegularOpen,
          y.val = A.point j.castSucc hf hl →
          ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
          6 * C * (H.time i.succ - t) * N.scale ≤ 1 →
            metricScalarAt ((H.event j).terminal.extendedMetric t) y ≤ 2 * N.scale ∧
            Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S ((H.event j).terminal.extendedMetric t) y 4
              (metricRm04At ((H.event j).terminal.extendedMetric t) y)) ≤
                4 * Real.sqrt 3 * (N.scale + Phi (4*N.scale) + Phi 0) ∧
            ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
              |derivWithin (fun u => ((H.event j).terminal.extendedMetric u).inner y v v)
                (Icc (H.time j.castSucc) (H.time j.succ)) t| ≤
                72 * Real.sqrt 3 * (N.scale + Phi (4*N.scale) + Phi 0) *
                  ((H.event j).terminal.extendedMetric t).inner y v v := by
  obtain ⟨K,hK,hcompact,hconnected,hcenter,hchart,hball,hballsub,_,_⟩ :=
    N.exists_compact_long_neck_footprint hδ hδ1 hprecision hsmall hk a ha hpublic hfit
  have heps : 0 < eps := N.delta_pos.trans_le hprecision
  have hinv : eps⁻¹ ≤ δ₀⁻¹ := inv_anti₀ N.delta_pos hprecision
  have hk2 : 2 ≤ k := by
    have hi : (2 : ℝ) ≤ eps⁻¹ := by
      rw [inv_eq_one_div]
      apply (le_div_iff₀ heps).mpr
      linarith only [hsmall]
    have hh : (2 : ℝ) ≤ ⌈eps⁻¹⌉₊ := hi.trans (Nat.le_ceil _)
    exact (by exact_mod_cast hh : 2 ≤ ⌈eps⁻¹⌉₊).trans hk
  have hsc (x : (H.event i).incoming.terminalRegularOpen) (hx : x ∈ K) :
      metricScalarAt (H.event i).terminal.metric x ≤ (3 / 2 : ℝ) * N.scale := by
    rw [hK] at hx
    obtain ⟨z,hz,rfl⟩ := hx
    have hztest : z ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckClosedTest δ₀ := by
      constructor <;> linarith only [hz.1, hz.2, hfit, hinv, ha]
    have hratio := (abs_le.mp (N.abs_scalar_ratio_sub_one_le hk2
      (by linarith only [hprecision, hsmall]) z hztest)).2
    have hratio' : metricScalarAt (H.event i).terminal.metric (N.chart z) / N.scale ≤ 3 / 2 := by
      linarith only [hratio, hprecision, hsmall]
    exact (div_le_iff₀ N.scale_pos).mp hratio'
  refine ⟨K,hK,hcompact,hconnected,hcenter,hchart,hball,hballsub,hsc,?_,?_⟩
  · intro x hx A j hf hl t ht htime
    have htpos : 0 ≤ H.time i.succ - t := by
      have hji : j.val ≤ i.val := hl
      have htimeji : H.time j.succ ≤ H.time i.succ := H.time_strictMono.monotone (by
        change j.val + 1 ≤ i.val + 1
        omega)
      linarith only [ht.2, htimeji]
    have hA := fun j hf hl => hbound j hf hl (A.point j.castSucc hf hl)
    have hscalar := A.scalar_le_two_mul_of_terminal_scalar_le_three_halves x hq hqQ
      hA (hsc x hx) j hf hl ht htime
    have hrm := A.riemannNorm_le_of_terminal_scalar_le x hq hqQ hA
      ((hsc x hx).trans (mul_le_mul_of_nonneg_right
        (by norm_num : (3 / 2 : ℝ) ≤ 2) N.scale_pos.le)) hPhi hpinch j hf hl ht
      (by nlinarith only [htime])
    refine ⟨hscalar, hrm, ?_⟩
    intro v htlo
    have hd := abs_metric_deriv_le_riemannNorm j ⟨htlo, ht.2⟩
      (A.point j.castSucc hf hl) v
    apply hd.trans
    have hv := DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.HasCurvDerivBound.inner_self_nonneg ((H.event j).incoming.flow.metric t)
      (A.point j.castSucc hf hl) v
    nlinarith only [hrm, hv]
  · intro x hx A j hf hl y hy t ht htime
    have hA := fun j hf hl => hbound j hf hl (A.point j.castSucc hf hl)
    have hboth : metricScalarAt ((H.event j).terminal.extendedMetric t) y ≤ 2 * N.scale ∧
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S ((H.event j).terminal.extendedMetric t) y 4
          (metricRm04At ((H.event j).terminal.extendedMetric t) y)) ≤
          4 * Real.sqrt 3 * (N.scale + Phi (4*N.scale) + Phi 0) := by
      rcases lt_or_eq_of_le ht.2 with hts | rfl
      · have hstage : (H.event j).incoming.flow.scalar t (A.point j.castSucc hf hl) ≤ 2 * N.scale :=
          A.scalar_le_two_mul_of_terminal_scalar_le_three_halves x hq hqQ hA (hsc x hx)
            j hf hl ⟨ht.1, hts⟩ htime
        have hrm := A.riemannNorm_le_of_terminal_scalar_le x hq hqQ hA
          ((hsc x hx).trans (mul_le_mul_of_nonneg_right
            (by norm_num : (3 / 2 : ℝ) ≤ 2) N.scale_pos.le)) hPhi hpinch j hf hl ⟨ht.1,hts⟩
          (by nlinarith only [htime])
        rw [(H.event j).terminal.extendedMetric_before hts,
          DifferentialGeometry.Geometry.Curvature.RicciRestriction.metricScalarAt_restrictOpen,
          Geometry.Neck.rmNormSq_restrictOpen, hy]
        exact ⟨hstage, hrm⟩
      · rw [DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.TerminalLimitMetric.extendedMetric_terminal]
        exact ⟨A.terminal_scalar_le_two_mul_of_time_sub_le x hq hqQ hA (hsc x hx)
          j hf hl y hy htime,
          A.riemannNorm_terminal_le_of_terminal_scalar_le x hq hqQ hA
            ((hsc x hx).trans (mul_le_mul_of_nonneg_right
              (by norm_num : (3 / 2 : ℝ) ≤ 2) N.scale_pos.le)) hPhi hpinch j hf hl y hy htime⟩
    refine ⟨hboth.1,hboth.2,?_⟩
    intro v
    apply (abs_extendedMetric_derivWithin_le_riemannNorm j ht y v).trans
    have hv := DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.HasCurvDerivBound.inner_self_nonneg ((H.event j).terminal.extendedMetric t) y v
    nlinarith only [hboth.2, hv]

end DifferentialGeometry.RicciFlow.Surgery.Topology

end
end

section

set_option autoImplicit false
noncomputable section
open Set Manifold
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable (H : ObservedHistory.{u}) (first : Fin (H.eventCount + 1))
  (i : Fin H.eventCount) (hle : first ≤ i.castSucc)

theorem isCompact_intrinsic_closedBall_backwardSurvivorFootprint
    (K : Set (H.event i).incoming.terminalRegularOpen)
    (htrace : ∀ x ∈ K, Nonempty (Surgery.Topology.BackwardPointTrace H first i.castSucc hle x.val))
    (p : (H.event i).incoming.terminalRegularOpen) (hp : p ∈ interior K)
    {c : ℝ} (hcs : c ≤ H.time i.succ)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
      (M := H.backwardSurvivorFootprintInterior first i hle K))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed c (H.time i.succ) hcs))
    (hterminal : S.metric (H.time i.succ) = localPullMetric (H.event i).terminal.metric
      (H.backwardSurvivorFootprintMap first i hle K)
      (H.backwardSurvivorFootprintMap_isLocalDiffeomorph first i hle K))
    {C t : ℝ}
    (hRm : ∀ u ∈ Icc c (H.time i.succ),
      ∀ x : H.backwardSurvivorFootprintInterior first i hle K,
        normSq0S (S.metric u) x 4 (S.rm04 u x) ≤ C)
    (ht : t ∈ Icc c (H.time i.succ)) {r R : ℝ≥0}
    (hcompact : IsCompact {x | riemannianEDistOf (H.event i).terminal.metric p x ≤ R})
    (hball : {x | riemannianEDistOf (H.event i).terminal.metric p x ≤ R} ⊆ interior K)
    (hfit : ENNReal.ofReal (Real.exp (9 * Real.sqrt C * |t - H.time i.succ|)) *
      (r : ℝ≥0∞) ≤ R) :
    IsCompact {x : H.backwardSurvivorFootprintInterior first i hle K |
      riemannianEDistOf (S.metric t)
        (H.backwardSurvivorFootprintPoint first i hle K htrace p hp) x ≤ r} := by
  apply isCompact_intrinsic_closedBall_of_localPullMetric_terminal
    (H.event i).terminal.metric (H.backwardSurvivorFootprintMap first i hle K)
    (H.backwardSurvivorFootprintMap_isLocalDiffeomorph first i hle K)
    (H.backwardSurvivorFootprintMap_injective first i hle K) S hS
    Subset.rfl Subset.rfl hRm ht hterminal
  · simpa only [H.backwardSurvivorFootprintMap_point] using hcompact
  · simpa only [H.backwardSurvivorFootprintMap_point,
      H.range_backwardSurvivorFootprintMap first i hle K htrace] using hball
  · simpa [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace, show (3 : ℝ) ^ 2 = 9 by norm_num] using hfit

theorem riemannianEDistOf_exp_bounds_backwardSurvivorFootprint
    (K : Set (H.event i).incoming.terminalRegularOpen)
    (htrace : ∀ x ∈ K, Nonempty (Surgery.Topology.BackwardPointTrace H first i.castSucc hle x.val))
    (p : (H.event i).incoming.terminalRegularOpen) (hp : p ∈ interior K)
    {c : ℝ} (hcs : c ≤ H.time i.succ)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
      (M := H.backwardSurvivorFootprintInterior first i hle K))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed c (H.time i.succ) hcs))
    (hterminal : S.metric (H.time i.succ) = localPullMetric (H.event i).terminal.metric
      (H.backwardSurvivorFootprintMap first i hle K)
      (H.backwardSurvivorFootprintMap_isLocalDiffeomorph first i hle K))
    {C t : ℝ}
    (hRm : ∀ u ∈ Icc c (H.time i.succ),
      ∀ x : H.backwardSurvivorFootprintInterior first i hle K,
        normSq0S (S.metric u) x 4 (S.rm04 u x) ≤ C)
    (ht : t ∈ Icc c (H.time i.succ)) {R : ℝ≥0} (hR : 0 < R)
    (hball : {x | riemannianEDistOf (H.event i).terminal.metric p x < R} ⊆ interior K)
    (x : H.backwardSurvivorFootprintInterior first i hle K)
    (hx : riemannianEDistOf (H.event i).terminal.metric p
      (H.backwardSurvivorFootprintMap first i hle K x) < (R / 3 : ℝ≥0)) :
    ENNReal.ofReal (Real.exp (-(9 * Real.sqrt C * |t - H.time i.succ|))) *
        riemannianEDistOf (H.event i).terminal.metric p
          (H.backwardSurvivorFootprintMap first i hle K x) ≤
      riemannianEDistOf (S.metric t)
        (H.backwardSurvivorFootprintPoint first i hle K htrace p hp) x ∧
    riemannianEDistOf (S.metric t)
        (H.backwardSurvivorFootprintPoint first i hle K htrace p hp) x ≤
      ENNReal.ofReal (Real.exp (9 * Real.sqrt C * |t - H.time i.succ|)) *
        riemannianEDistOf (H.event i).terminal.metric p
          (H.backwardSurvivorFootprintMap first i hle K x) := by
  have hb : {x | riemannianEDistOf (H.event i).terminal.metric
      (H.backwardSurvivorFootprintMap first i hle K
        (H.backwardSurvivorFootprintPoint first i hle K htrace p hp)) x < R} ⊆
        range (H.backwardSurvivorFootprintMap first i hle K) := by
    simpa only [H.backwardSurvivorFootprintMap_point,
      H.range_backwardSurvivorFootprintMap first i hle K htrace] using hball
  have hd := riemannianEDistOf_exp_bounds_on_localPullMetric_terminal_ball
    (H.event i).terminal.metric (H.backwardSurvivorFootprintMap first i hle K)
    (H.backwardSurvivorFootprintMap_isLocalDiffeomorph first i hle K)
    (H.backwardSurvivorFootprintMap_injective first i hle K) S hS
    Subset.rfl Subset.rfl hRm ht hterminal
    (H.backwardSurvivorFootprintPoint first i hle K htrace p hp) hR hb x
    (by simpa only [H.backwardSurvivorFootprintMap_point] using hx)
  simpa [H.backwardSurvivorFootprintMap_point, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace,
    show (3 : ℝ) ^ 2 = 9 by norm_num] using hd

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end
end


noncomputable section
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open Set Bundle Manifold
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount}
  {first : Fin (H.eventCount + 1)} {hle : first ≤ i.castSucc}

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem _root_.DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck.exists_historical_footprint_isSolutionOn_curvature_bound
    {δ₀ δ eps : ℝ} {k : ℕ} (N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck (H.event i).terminal.metric δ₀ k)
    (hδ : δ₀ ≤ δ) (hδ1 : δ < 1) (hprecision : δ₀ ≤ eps)
    (hsmall : eps ≤ 1 / 8646) (hk : ⌈eps⁻¹⌉₊ ≤ k)
    (a : ℝ) (ha : 24 < a) (hpublic : δ⁻¹ + 1 ≤ a) (hfit : 4 * a < eps⁻¹)
    {q : ℝ} {C : ℝ≥0} (hq : 0 < q) (hqQ : q ≤ N.scale)
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hbound : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.castSucc ≤ i.castSucc →
      ∀ x : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      q < (H.event j).incoming.flow.scalar t x →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t x ^ 2)
    (hpinch : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.castSucc ≤ i.castSucc →
      Perelman.PhiAlmostNonnegative (H.event j).incoming.flow
        (Ico (H.time j.castSucc) (H.time j.succ)) Phi)
    (htrace : ∀ x ∈ N.chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ₀ | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a},
      Nonempty (BackwardPointTrace H first i.castSucc hle x.val))
    {c : ℝ} (hc : H.time first ≤ c) (hcs : c ≤ H.time i.succ)
    (htime : 6 * C * (H.time i.succ - c) * N.scale ≤ 1) :
    ∃ K : Set (H.event i).incoming.terminalRegularOpen,
      K = N.chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ₀ | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a} ∧
      IsCompact K ∧ IsConnected K ∧ N.center ∈ K ∧
      range (N.monoDelta hδ hδ1).chart ⊆ interior K ∧
      IsCompact (riemannianClosedBallOf (H.event i).terminal.metric N.center
        (2*a / Real.sqrt N.scale)) ∧
      riemannianClosedBallOf (H.event i).terminal.metric N.center
        (2*a / Real.sqrt N.scale) ⊆ interior K ∧
      range (H.backwardSurvivorFootprintMap first i hle K) = interior K ∧
      ∃ G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        (H.backwardSurvivorFootprintInterior first i hle K),
        (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ i.castSucc),
          ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
          G t = ((H.backwardSurvivorSlabMetric first i.castSucc hle j hf hl t).restrictOpen
            (H.backwardSurvivorTerminalFace first i hle)).restrictOpen
              (H.backwardSurvivorFootprintInterior first i hle K)) ∧
        (∀ t ∈ Icc (H.time i.castSucc) (H.time i.succ),
          G t = (H.backwardSurvivorTerminalFaceMetric first i hle t).restrictOpen
            (H.backwardSurvivorFootprintInterior first i hle K)) ∧
        G (H.time i.succ) = localPullMetric (H.event i).terminal.metric
          (H.backwardSurvivorFootprintMap first i hle K)
          (H.backwardSurvivorFootprintMap_isLocalDiffeomorph first i hle K) ∧
        IsSolutionOn ({ metric := G } :
          DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := H.backwardSurvivorFootprintInterior first i hle K)) (Analysis.TimeInterval.RealTimeInterval.closed c (H.time i.succ) hcs) ∧
        ∀ t ∈ Icc c (H.time i.succ), ∀ x : H.backwardSurvivorFootprintInterior first i hle K,
          normSq0S (G t) x 4 (metricRm04At (G t) x) ≤
            (4 * Real.sqrt 3 * (N.scale + Phi (4*N.scale) + Phi 0)) ^ 2 := by
  obtain ⟨K,hK,hcompact,hconn,hcenter,hchart,hball,hballsub,hscalar,_,_⟩ :=
    N.exists_compact_footprint_historical_curvature_bound hδ hδ1 hprecision hsmall hk
      a ha hpublic hfit hq hqQ hPhi first hle hbound hpinch
  have htraceK : ∀ x ∈ K, Nonempty (BackwardPointTrace H first i.castSucc hle x.val) := by
    intro x hx
    exact htrace x (hK ▸ hx)
  obtain ⟨hrange,G,hslabs,hlast,hterminal,hsol,hRm⟩ :=
    H.exists_backwardSurvivorFootprint_curvature_bound first i hle K hq hqQ hPhi hbound hpinch
      (fun x hx => (hscalar x hx).trans (by linarith only [N.scale_pos])) htraceK hc hcs htime
  exact ⟨K,hK,hcompact,hconn,hcenter,hchart,hball,hballsub,hrange,G,hslabs,hlast,hterminal,hsol,hRm⟩

theorem _root_.DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck.exists_historical_footprint_distance_bounds
    {δ₀ δ eps : ℝ} {k : ℕ} (N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck (H.event i).terminal.metric δ₀ k)
    (hδ : δ₀ ≤ δ) (hδ1 : δ < 1) (hprecision : δ₀ ≤ eps)
    (hsmall : eps ≤ 1 / 8646) (hk : ⌈eps⁻¹⌉₊ ≤ k)
    (a : ℝ) (ha : 24 < a) (hpublic : δ⁻¹ + 1 ≤ a) (hfit : 4 * a < eps⁻¹)
    {q : ℝ} {C : ℝ≥0} (hq : 0 < q) (hqQ : q ≤ N.scale)
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hbound : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.castSucc ≤ i.castSucc →
      ∀ x : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      q < (H.event j).incoming.flow.scalar t x →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t x ^ 2)
    (hpinch : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.castSucc ≤ i.castSucc →
      Perelman.PhiAlmostNonnegative (H.event j).incoming.flow
        (Ico (H.time j.castSucc) (H.time j.succ)) Phi)
    (htrace : ∀ x ∈ N.chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ₀ | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a},
      Nonempty (BackwardPointTrace H first i.castSucc hle x.val))
    {c : ℝ} (hc : H.time first ≤ c) (hcs : c ≤ H.time i.succ)
    (htime : 6 * C * (H.time i.succ - c) * N.scale ≤ 1) :
    let K := N.chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ₀ | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a}
    let B := 4 * Real.sqrt 3 * (N.scale + Phi (4*N.scale) + Phi 0)
    ∃ (p : H.backwardSurvivorFootprintInterior first i hle K)
      (G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        (H.backwardSurvivorFootprintInterior first i hle K)),
      H.backwardSurvivorFootprintMap first i hle K p = N.center ∧
      (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ i.castSucc),
        ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
          G t = ((H.backwardSurvivorSlabMetric first i.castSucc hle j hf hl t).restrictOpen
            (H.backwardSurvivorTerminalFace first i hle)).restrictOpen
              (H.backwardSurvivorFootprintInterior first i hle K)) ∧
      (∀ t ∈ Icc (H.time i.castSucc) (H.time i.succ),
        G t = (H.backwardSurvivorTerminalFaceMetric first i hle t).restrictOpen
          (H.backwardSurvivorFootprintInterior first i hle K)) ∧
      G (H.time i.succ) = localPullMetric (H.event i).terminal.metric
        (H.backwardSurvivorFootprintMap first i hle K)
        (H.backwardSurvivorFootprintMap_isLocalDiffeomorph first i hle K) ∧
      IsSolutionOn ({ metric := G } :
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := H.backwardSurvivorFootprintInterior first i hle K)) (Analysis.TimeInterval.RealTimeInterval.closed c (H.time i.succ) hcs) ∧
      (∀ t ∈ Icc c (H.time i.succ), ∀ x : H.backwardSurvivorFootprintInterior first i hle K,
        normSq0S (G t) x 4 (metricRm04At (G t) x) ≤ B ^ 2) ∧
      (∀ t ∈ Icc c (H.time i.succ), ∀ r : ℝ≥0,
        ENNReal.ofReal (Real.exp (9 * Real.sqrt (B ^ 2) * |t - H.time i.succ|)) * r ≤
            ENNReal.ofReal (2*a / Real.sqrt N.scale) →
          IsCompact {x | riemannianEDistOf (G t) p x ≤ r}) ∧
      ∀ t ∈ Icc c (H.time i.succ), ∀ x : H.backwardSurvivorFootprintInterior first i hle K,
        riemannianEDistOf (H.event i).terminal.metric N.center
            (H.backwardSurvivorFootprintMap first i hle K x) <
          ENNReal.ofReal (2*a / Real.sqrt N.scale / 3) →
        ENNReal.ofReal (Real.exp (-(9 * Real.sqrt (B ^ 2) * |t - H.time i.succ|))) *
            riemannianEDistOf (H.event i).terminal.metric N.center
              (H.backwardSurvivorFootprintMap first i hle K x) ≤
            riemannianEDistOf (G t) p x ∧
          riemannianEDistOf (G t) p x ≤
            ENNReal.ofReal (Real.exp (9 * Real.sqrt (B ^ 2) * |t - H.time i.succ|)) *
              riemannianEDistOf (H.event i).terminal.metric N.center
                (H.backwardSurvivorFootprintMap first i hle K x) := by
  obtain ⟨K,hK,hcompact,hconn,hcenter,hchart,hball,hballsub,hrange,
    G,hslabs,hlast,hterminal,hsol,hRm⟩ :=
    N.exists_historical_footprint_isSolutionOn_curvature_bound hδ hδ1 hprecision hsmall hk
      a ha hpublic hfit hq hqQ hPhi hbound hpinch htrace hc hcs htime
  subst K
  dsimp only
  let K := N.chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ₀ | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a}
  have hp : N.center ∈ interior K := by
    apply hballsub
    simp only [riemannianClosedBallOf, mem_ofPred_eq, riemannianEDistOf_self, zero_le]
  let p := H.backwardSurvivorFootprintPoint first i hle K htrace N.center hp
  let S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := H.backwardSurvivorFootprintInterior first i hle K) := { metric := G }
  let R : ℝ≥0 := ⟨2*a / Real.sqrt N.scale, by
    have := Real.sqrt_pos.mpr N.scale_pos
    positivity⟩
  have hR : 0 < R := by
    change 0 < 2*a / Real.sqrt N.scale
    exact div_pos (by linarith) (Real.sqrt_pos.mpr N.scale_pos)
  have hRcoe : (R : ℝ≥0∞) = ENNReal.ofReal (2*a / Real.sqrt N.scale) := by
    exact (ENNReal.ofReal_coe_nnreal (p := R)).symm
  have hcompactR :
      IsCompact {x | riemannianEDistOf (H.event i).terminal.metric N.center x ≤ R} := by
    simpa only [riemannianClosedBallOf, hRcoe] using hball
  have hballR : {x | riemannianEDistOf (H.event i).terminal.metric N.center x ≤ R} ⊆
      interior K := by
    simpa only [riemannianClosedBallOf, hRcoe] using hballsub
  refine ⟨p,G,rfl,hslabs,hlast,hterminal,hsol,hRm,?_,?_⟩
  · intro t ht r hfitR
    apply H.isCompact_intrinsic_closedBall_backwardSurvivorFootprint first i hle K htrace
      N.center hp hcs S hsol hterminal hRm ht hcompactR hballR
    simpa only [hRcoe] using hfitR
  · intro t ht x hx
    apply H.riemannianEDistOf_exp_bounds_backwardSurvivorFootprint first i hle K htrace
      N.center hp hcs S hsol hterminal hRm ht hR
      (fun y hy => hballR (show riemannianEDistOf (H.event i).terminal.metric N.center y ≤ R
        from le_of_lt hy)) x
    have hd : ((R / 3 : ℝ≥0) : ℝ≥0∞) =
        ENNReal.ofReal (2*a / Real.sqrt N.scale / 3) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      rfl
    simpa only [hd] using hx

theorem _root_.DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck.exists_historical_footprint_curvature_derivative_bounds
    {δ₀ δ eps : ℝ} {k : ℕ} (N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck (H.event i).terminal.metric δ₀ k)
    (hδ : δ₀ ≤ δ) (hδ1 : δ < 1) (hprecision : δ₀ ≤ eps)
    (hsmall : eps ≤ 1 / 8646) (hk : ⌈eps⁻¹⌉₊ ≤ k)
    (a : ℝ) (ha : 24 < a) (hpublic : δ⁻¹ + 1 ≤ a) (hfit : 4 * a < eps⁻¹)
    {q : ℝ} {C : ℝ≥0} (hq : 0 < q) (hqQ : q ≤ N.scale)
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hbound : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.castSucc ≤ i.castSucc →
      ∀ x : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      q < (H.event j).incoming.flow.scalar t x →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t x ^ 2)
    (hpinch : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.castSucc ≤ i.castSucc →
      Perelman.PhiAlmostNonnegative (H.event j).incoming.flow
        (Ico (H.time j.castSucc) (H.time j.succ)) Phi)
    (htrace : ∀ x ∈ N.chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ₀ | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a},
      Nonempty (BackwardPointTrace H first i.castSucc hle x.val))
    {c : ℝ} (hc : H.time first ≤ c) (hcs : c < H.time i.succ)
    (htime : 6 * C * (H.time i.succ - c) * N.scale ≤ 1) :
    let K := N.chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ₀ | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a}
    let B := 4 * Real.sqrt 3 * (N.scale + Phi (4*N.scale) + Phi 0)
    ∃ (p : H.backwardSurvivorFootprintInterior first i hle K)
      (G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        (H.backwardSurvivorFootprintInterior first i hle K)),
      H.backwardSurvivorFootprintMap first i hle K p = N.center ∧
      (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ i.castSucc),
        ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
          G t = ((H.backwardSurvivorSlabMetric first i.castSucc hle j hf hl t).restrictOpen
            (H.backwardSurvivorTerminalFace first i hle)).restrictOpen
              (H.backwardSurvivorFootprintInterior first i hle K)) ∧
      (∀ t ∈ Icc (H.time i.castSucc) (H.time i.succ),
        G t = (H.backwardSurvivorTerminalFaceMetric first i hle t).restrictOpen
          (H.backwardSurvivorFootprintInterior first i hle K)) ∧
      G (H.time i.succ) = localPullMetric (H.event i).terminal.metric
        (H.backwardSurvivorFootprintMap first i hle K)
        (H.backwardSurvivorFootprintMap_isLocalDiffeomorph first i hle K) ∧
      IsSolutionOn ({ metric := G } :
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := H.backwardSurvivorFootprintInterior first i hle K)) (Analysis.TimeInterval.RealTimeInterval.closed c (H.time i.succ) hcs.le) ∧
      (∀ t ∈ Icc c (H.time i.succ), ∀ x : H.backwardSurvivorFootprintInterior first i hle K,
        normSq0S (G t) x 4 (metricRm04At (G t) x) ≤ B ^ 2) ∧
      IsCompact (riemannianClosedBallOf (G (H.time i.succ)) p
        (2*a / Real.sqrt N.scale)) ∧
      ∀ m : ℕ, ∀ t ∈ Icc ((c + H.time i.succ) / 2) (H.time i.succ),
        ∀ x ∈ riemannianClosedBallOf (G (H.time i.succ)) p
            ((2*a / Real.sqrt N.scale) / 4),
          curvDerivNorm m (G t) x ≤
            shiLocalUniformBound 3 m (B * ((H.time i.succ - c) / 4))
              (((2*a / Real.sqrt N.scale) /
                (4 * Real.exp (9 * B * (H.time i.succ - c)))) * Real.sqrt B /
                  (4 * Real.exp (9 * B * ((H.time i.succ - c) / 4)))) *
              B / Real.sqrt ((H.time i.succ - c) / 4) ^ m := by
  obtain ⟨p,G,hp,hslabs,hlast,hterminal,hsol,hRm,hcompact,hdistance⟩ :=
    N.exists_historical_footprint_distance_bounds hδ hδ1 hprecision hsmall hk
      a ha hpublic hfit hq hqQ hPhi hbound hpinch htrace hc hcs.le htime
  dsimp only
  let K := N.chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ₀ | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a}
  let B := 4 * Real.sqrt 3 * (N.scale + Phi (4*N.scale) + Phi 0)
  let R := 2*a / Real.sqrt N.scale
  have hB : 0 < B := by
    have hp4 := hPhi.pos (4*N.scale)
    have hp0 := hPhi.pos 0
    dsimp only [B]
    exact mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num)))
      (by linarith [N.scale_pos])
  have hR : 0 < R := div_pos (by linarith) (Real.sqrt_pos.mpr N.scale_pos)
  let r : ℝ≥0 := ⟨R, hR.le⟩
  have hcpt : IsCompact (riemannianClosedBallOf (G (H.time i.succ)) p R) := by
    have hh := hcompact (H.time i.succ) ⟨hcs.le,le_rfl⟩ r
    have heq : (r : ℝ≥0∞) = ENNReal.ofReal R := (ENNReal.ofReal_coe_nnreal (p := r)).symm
    rw [heq] at hh
    apply hh
    simp only [sub_self, abs_zero, mul_zero, Real.exp_zero, _root_.ENNReal.ofReal_one, one_mul]
    exact le_rfl
  refine ⟨p,G,hp,hslabs,hlast,hterminal,hsol,hRm,hcpt,?_⟩
  let S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := H.backwardSurvivorFootprintInterior first i hle K) := { metric := G }
  have hshi := shi_curvDerivNorm_on_terminal_ball S hsol hcs hB hR
    Subset.rfl Subset.rfl p hcpt (fun t ht x _ => hRm t ht x)
  have hdim : Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3 := by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]
  simpa only [hdim, Nat.cast_ofNat, show (3 : ℝ)^2 = 9 by norm_num] using hshi

end DifferentialGeometry.RicciFlow.Surgery.Topology
