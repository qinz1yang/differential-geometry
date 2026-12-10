module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.IteratedCovariantCurvature
public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.UniversalScalarDifferentialBounds
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionAncientLimitData
public import DifferentialGeometry.Topology.Manifold.WorldBridges

public section

set_option autoImplicit false

noncomputable section

open Set Bundle
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem abs_derivWithin_scalar_le_jets {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := P.Carrier)) (hS : IsSolutionOn S D)
    {t : ℝ} (ht : t ∈ D.regular) (x : P.Carrier) :
    |derivWithin (fun v => S.scalar v x) (Iic t) t| ≤
      3 ^ 6 * Real.sqrt (curvDerivNormSq 2 (S.metric t) x) +
        2 * 3 ^ 4 * curvDerivNormSq 0 (S.metric t) x := by
  have hd := (scalar_curvature_evolution S hS ⟨t, ht⟩ x).hasDerivAt (D.regular_mem_nhds ht)
  rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic t)]
  have hlap := RicciFlow.Estimates.abs_laplacian_scalar_le_second_curvature S t x
  have hric := ricciSq_le_riemannCurvature04At (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (S.metric t) (S.metric t) x
  have hric0 := DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_nonneg (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (S.metric t) x 2
    (S.ricci t x)
  simp only [Topology.Manifold.finrank_threeSpace_eq_three, Nat.cast_ofNat] at hlap hric
  rw [nablaKRm04NormSqIntrinsic_eq_curvDerivNormSq] at hlap
  have h0 : nablaKRm04NormSqIntrinsic (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) S 0 t x =
      curvDerivNormSq 0 (S.metric t) x :=
    nablaKRm04NormSqIntrinsic_eq_curvDerivNormSq S 0 t x
  have hric' : DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (S.metric t) x 2 (S.ricci t x) ≤
      3 ^ 4 * curvDerivNormSq 0 (S.metric t) x := by
    rw [← h0]
    exact hric
  calc
    _ ≤ |DifferentialGeometry.Geometry.Operator.Family.laplacianAt (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (DifferentialGeometry.Geometry.Metric.Family.flowG S) t (S.scalar t) x| +
        |2 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (S.metric t) x 2 (S.ricci t x)| :=
      abs_add_le _ _
    _ ≤ _ := by
      rw [abs_of_nonneg (mul_nonneg (by norm_num) hric0)]
      linarith

theorem localDt_of_curvature_window (c r : ℝ) (hc : 0 < c) (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {D : Analysis.TimeInterval.RealTimeInterval}
      (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := P.Carrier)), IsSolutionOn S D →
      ∀ (K lo hi t : ℝ), 0 < K → lo < t - c / K → t < hi →
      Ico lo hi ⊆ D.carrier → Ioo lo hi ⊆ D.regular → ∀ p : P.Carrier,
      (∀ s ∈ Icc (t - c / K) t, ∀ y : P.Carrier,
        riemannianEDistOf (S.metric (t - c / K)) p y ≤
            ENNReal.ofReal (r / Real.sqrt K) →
          curvDerivNormSq 0 (S.metric s) y ≤ K ^ 2) →
      ∀ x : P.Carrier,
        riemannianEDistOf (S.metric (t - c / K)) p x ≤
            ENNReal.ofReal (r / (2 * Real.sqrt K)) →
        |derivWithin (fun v => S.scalar v x) (Iic t) t| ≤ C * K ^ 2 := by
  set U := shiLocalUniformBound (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) 2 c r with hU
  have hU0 : 0 ≤ U := shiLocalUniformBound_nonneg _ _ _ _
  refine ⟨3 ^ 6 * U / c + 2 * 3 ^ 4, by positivity, ?_⟩
  intro P D S hS K lo hi t hK hlo hhi hcar hreg p hu x hx
  set t₀ := t - c / K with ht₀
  have hτ : 0 < c / K := div_pos hc hK
  have hlohi : lo - t₀ < hi - t₀ := by linarith
  let S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := P.Carrier) :=
    (S.timeShift t₀)
  have hS' : IsSolutionOn S' (Analysis.TimeInterval.RealTimeInterval.closedOpen (lo - t₀) (hi - t₀) hlohi) := by
    apply isSolutionOn_timeRestrict (isSolutionOn_timeShift hS t₀)
    · intro s hs
      change s ∈ Ico (lo - t₀) (hi - t₀) at hs
      change s + t₀ ∈ D.carrier
      exact hcar ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · intro s hs
      change s ∈ Ioo (lo - t₀) (hi - t₀) at hs
      change s + t₀ ∈ D.regular
      exact hreg ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hm : ∀ s, S'.metric s = S.metric (s + t₀) := fun s => rfl
  have hm0 : S'.metric 0 = S.metric t₀ := by rw [hm, zero_add]
  have h0mem : (0 : ℝ) ∈ (Analysis.TimeInterval.RealTimeInterval.closedOpen (lo - t₀) (hi - t₀) hlohi).carrier := by
    change (0 : ℝ) ∈ Ico (lo - t₀) (hi - t₀)
    exact ⟨by linarith, by linarith⟩
  have hball : IsCompact {y : P.Carrier |
      riemannianEDistOf (S'.metric 0) p y ≤ ENNReal.ofReal (r / Real.sqrt K)} :=
    (Geometry.Metric.isClosed_riemannianClosedBallOf (S'.metric 0) p
      (r / Real.sqrt K)).isCompact
  have hu' : ∀ s ∈ Icc (0 : ℝ) (c / K), ∀ y : P.Carrier,
      riemannianEDistOf (S'.metric 0) p y ≤ ENNReal.ofReal (r / Real.sqrt K) →
        nablaKRm04NormSqIntrinsic (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) S' 0 s y ≤ K ^ 2 := by
    intro s hs y hy
    rw [nablaKRm04NormSqIntrinsic_eq_curvDerivNormSq, hm]
    rw [hm0] at hy
    exact hu (s + t₀) ⟨by linarith [hs.1], by linarith [hs.2]⟩ y hy
  have hx' : riemannianEDistOf (S'.metric 0) p x ≤
      ENNReal.ofReal (r / (2 * Real.sqrt K)) := by
    rw [hm0]
    exact hx
  have hshi := (shi_local_all_orders_curvature_scale_of_solution_uniform (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) S' hS'
    p (T := c / K) (K := K) (R := r) (by linarith) hK hτ (by linarith) hr h0mem hball hu'
    2 (c / K) ⟨hτ, le_rfl⟩ x hx').2
  have hKc : K * (c / K) = c := by field_simp
  have htt : c / K + t₀ = t := by rw [ht₀]; ring
  rw [hKc, ← hU, nablaKRm04NormSqIntrinsic_eq_curvDerivNormSq, hm, htt,
    Real.sq_sqrt hτ.le] at hshi
  have h2 : Real.sqrt (curvDerivNormSq 2 (S.metric t) x) ≤ U / c * K ^ 2 := by
    have hrw : U * K / (c / K) = U / c * K ^ 2 := by field_simp
    rw [hrw] at hshi
    exact hshi
  have hrK : r / (2 * Real.sqrt K) ≤ r / Real.sqrt K := by
    have hsK : 0 < Real.sqrt K := Real.sqrt_pos.2 hK
    gcongr
    linarith
  have h0 : curvDerivNormSq 0 (S.metric t) x ≤ K ^ 2 :=
    hu t ⟨by linarith, le_rfl⟩ x (hx.trans (ENNReal.ofReal_le_ofReal hrK))
  have htreg : t ∈ D.regular := hreg ⟨by linarith, hhi⟩
  calc
    _ ≤ 3 ^ 6 * Real.sqrt (curvDerivNormSq 2 (S.metric t) x) +
        2 * 3 ^ 4 * curvDerivNormSq 0 (S.metric t) x :=
      abs_derivWithin_scalar_le_jets S hS htreg x
    _ ≤ 3 ^ 6 * (U / c * K ^ 2) + 2 * 3 ^ 4 * K ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left h2 (by norm_num))
        (mul_le_mul_of_nonneg_left h0 (by norm_num))
    _ = (3 ^ 6 * U / c + 2 * 3 ^ 4) * K ^ 2 := by ring

theorem localDt_of_scalar_window (c r : ℝ) (hc : 0 < c) (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {D : Analysis.TimeInterval.RealTimeInterval}
      (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := P.Carrier)), IsSolutionOn S D →
      ∀ (K lo hi t A : ℝ), 0 < K → lo < t - c / K → t < hi →
      Ico lo hi ⊆ D.carrier → Ioo lo hi ⊆ D.regular → ∀ p : P.Carrier,
      (∀ s ∈ Icc (t - c / K) t, ∀ y : P.Carrier,
        riemannianEDistOf (S.metric (t - c / K)) p y ≤
            ENNReal.ofReal (r / Real.sqrt K) →
          curvDerivNormSq 0 (S.metric s) y ≤ K ^ 2) →
      ∀ x : P.Carrier,
        riemannianEDistOf (S.metric (t - c / K)) p x ≤
            ENNReal.ofReal (r / (2 * Real.sqrt K)) →
        K ≤ A * S.scalar t x →
        |derivWithin (fun v => S.scalar v x) (Iic t) t| ≤ C * A ^ 2 * S.scalar t x ^ 2 := by
  obtain ⟨C, hC, hb⟩ := localDt_of_curvature_window.{u} c r hc hr
  refine ⟨C, hC, ?_⟩
  intro P D S hS K lo hi t A hK hlo hhi hcar hreg p hu x hx hKR
  have hsq : K ^ 2 ≤ (A * S.scalar t x) ^ 2 := pow_le_pow_left₀ hK.le hKR 2
  calc
    _ ≤ C * K ^ 2 := hb S hS K lo hi t hK hlo hhi hcar hreg p hu x hx
    _ ≤ C * (A * S.scalar t x) ^ 2 := mul_le_mul_of_nonneg_left hsq hC
    _ = C * A ^ 2 * S.scalar t x ^ 2 := by ring

theorem localDt (c r : ℝ) (hc : 0 < c) (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s)
      (K t : ℝ), 0 < K → a < t - c / K → t < s → ∀ p : P.Carrier,
      (∀ v ∈ Icc (t - c / K) t, ∀ y : P.Carrier,
        riemannianEDistOf (G.flow.metric (t - c / K)) p y ≤
            ENNReal.ofReal (r / Real.sqrt K) →
          curvDerivNormSq 0 (G.flow.metric v) y ≤ K ^ 2) →
      ∀ x : P.Carrier,
        riemannianEDistOf (G.flow.metric (t - c / K)) p x ≤
            ENNReal.ofReal (r / (2 * Real.sqrt K)) →
        |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| ≤ C * K ^ 2 := by
  obtain ⟨C, hC, hb⟩ := localDt_of_curvature_window.{u} c r hc hr
  refine ⟨C, hC, ?_⟩
  intro P a s G K t hK hat hts p hu x hx
  exact hb G.flow G.equation K a s t hK hat hts (fun _ h => h) (fun _ h => h) p hu x hx

end DifferentialGeometry.RicciFlow.LongTime
