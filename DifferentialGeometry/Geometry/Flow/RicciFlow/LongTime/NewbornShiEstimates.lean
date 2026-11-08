module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.InitialLocalCurvatureDerivativeBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.IteratedCovariantDerivativeBridge
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabJointSmoothness
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankFacts
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionAncientLimitData

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Bundle
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u


theorem exists_newborn_reset_shi (N : ℕ) (T R K : ℝ) (hR : 0 < R) (A : ℕ → ℝ)
    (hA : ∀ k, 1 ≤ k → k ≤ N → 0 ≤ A k) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {P : OrientedThreeStage.{u}} {D : RealTimeInterval}
      (G : SolutionOn (I := ThreeModel) (M := P.Carrier) D), IsSolutionOn G →
      ∀ {J : Set ℝ}, P.MetricSmoothUpTo G.base.metric J →
      ∀ (s t : ℝ), s < t → t - s ≤ T → Icc s t ⊆ D.carrier → Ioo s t ⊆ D.regular →
      Icc s t ⊆ J → ∀ p : P.Carrier,
      (∀ v ∈ Icc s t, ∀ x : P.Carrier,
        riemannianEDistOf (G.base.metric s) p x ≤ ENNReal.ofReal R →
          curvDerivNormSq 0 (G.base.metric v) x ≤ K) →
      (∀ k, 1 ≤ k → k ≤ N → ∀ x : P.Carrier,
        riemannianEDistOf (G.base.metric s) p x ≤ ENNReal.ofReal R →
          curvDerivNormSq k (G.base.metric s) x ≤ A k) →
      ∀ k ≤ N, ∀ v ∈ Icc s t, ∀ x : P.Carrier,
        riemannianEDistOf (G.base.metric s) p x ≤ ENNReal.ofReal (R / 2) →
          curvDerivNormSq k (G.base.metric v) x ≤ B := by
  obtain ⟨B, hB, hb⟩ :=
    exists_uniform_initial_curvature_derivative_bound_on_compact_ball_of_open_regular_interval
      (I := ThreeModel) N T R K hR A hA
  refine ⟨B, hB, ?_⟩
  intro P D G hG J hsm s t hst htT hcar hreg hJ p hK hinit k hk v hv x hx
  have h0 : (G.timeShift s).base.metric 0 = G.base.metric s := by
    rw [SolutionOn.timeShift_base_metric, zero_add]
  have hgram : ∀ (x₀ : P.Carrier) (i j : Fin (Module.finrank ℝ ThreeSpace)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × P.Carrier => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix
          ((G.timeShift s).base.metric q.1) x₀ q.2 i j)
        (Icc 0 (t - s) ×ˢ (trivializationAt ThreeSpace (TangentSpace ThreeModel) x₀).baseSet) := by
    intro x₀ i j
    have hJg := chartGramMatrix_joint_contMDiffOn G.base.metric J hsm.jointContMDiffOn x₀ i j
    have hφ : ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) (𝓘(ℝ, ℝ).prod ThreeModel) ∞
        (fun q : ℝ × P.Carrier => (q.1 + s, q.2)) :=
      (contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd
    refine (hJg.comp hφ.contMDiffOn ?_).congr ?_
    · intro q hq
      exact ⟨hJ ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2⟩
    · intro q _
      rfl
  have key := hb P.Carrier (D.timeShift s) (G.timeShift s) (t - s) (by linarith) htT
    (isSolutionOn_timeShift hG s)
    (fun r hr => hcar ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    (fun r hr => hreg ⟨by linarith [hr.1], by linarith [hr.2]⟩) hgram p
    (by rw [h0]; exact (Geometry.Metric.isClosed_riemannianClosedBallOf _ p R).isCompact)
    (fun r hr y hy => by
      rw [nablaKRm04NormSqIntrinsic_eq_curvDerivNormSq, SolutionOn.timeShift_base_metric]
      exact hK (r + s) ⟨by linarith [hr.1], by linarith [hr.2]⟩ y (h0 ▸ hy))
    (fun j hj1 hjN y hy => by
      rw [nablaKRm04NormSqIntrinsic_eq_curvDerivNormSq, h0]
      exact hinit j hj1 hjN y (h0 ▸ hy))
    k hk (v - s) ⟨by linarith [hv.1], by linarith [hv.2]⟩ x (h0 ▸ hx)
  rwa [nablaKRm04NormSqIntrinsic_eq_curvDerivNormSq, SolutionOn.timeShift_base_metric,
    sub_add_cancel] at key

theorem incoming_slab_newborn_reset_shi (N : ℕ) (T R K : ℝ) (hR : 0 < R) (A : ℕ → ℝ)
    (hA : ∀ k, 1 ≤ k → k ≤ N → 0 ≤ A k) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {P : OrientedThreeStage.{u}} {a b : ℝ} (G : P.IncomingSlab a b)
      (t : ℝ), a < t → t < b → t - a ≤ T → ∀ p : P.Carrier,
      (∀ v ∈ Icc a t, ∀ x : P.Carrier,
        riemannianEDistOf (G.flow.base.metric a) p x ≤ ENNReal.ofReal R →
          curvDerivNormSq 0 (G.flow.base.metric v) x ≤ K) →
      (∀ k, 1 ≤ k → k ≤ N → ∀ x : P.Carrier,
        riemannianEDistOf (G.flow.base.metric a) p x ≤ ENNReal.ofReal R →
          curvDerivNormSq k (G.flow.base.metric a) x ≤ A k) →
      ∀ k ≤ N, ∀ v ∈ Icc a t, ∀ x : P.Carrier,
        riemannianEDistOf (G.flow.base.metric a) p x ≤ ENNReal.ofReal (R / 2) →
          curvDerivNormSq k (G.flow.base.metric v) x ≤ B := by
  obtain ⟨B, hB, hb⟩ := exists_newborn_reset_shi.{u} N T R K hR A hA
  refine ⟨B, hB, ?_⟩
  intro P a b G t hat htb htT p hK hinit
  exact hb G.flow G.equation G.smoothUpTo a t hat htT
    (fun r hr => ⟨hr.1, hr.2.trans_lt htb⟩) (fun r hr => ⟨hr.1, hr.2.trans htb⟩)
    (fun r hr => ⟨hr.1, hr.2.trans_lt htb⟩) p hK hinit

end DifferentialGeometry.RicciFlow.LongTime
