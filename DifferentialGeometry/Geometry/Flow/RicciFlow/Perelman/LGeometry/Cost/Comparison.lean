module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.Continuity.CarrierBaseTime
public import DifferentialGeometry.Geometry.Metric.Comparison.ActionComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.Approximation

public section

section

set_option autoImplicit false

open Set Filter MeasureTheory
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.RicciFlow.Perelman

open DifferentialGeometry.Geometry.Metric

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {D D' : Analysis.TimeInterval.RealTimeInterval}

theorem lRegularizedAction_le_mul_of_metric_le_of_scalar_le
    (S : SolutionBasic.SolutionFamily (I := I) (M := M)) (U : SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S D) (hU : IsSolutionOn U D')
    {T R a A : ℝ} (ha : 0 ≤ a)
    (hT : ∀ s ∈ Icc 0 a, T - s ^ 2 ∈ D.carrier)
    (hR : ∀ s ∈ Icc 0 a, R - s ^ 2 ∈ D'.carrier)
    (alpha : ℝ → M) (halpha : ContMDiff 𝓘(ℝ, ℝ) I 1 alpha)
    (hmetric : ∀ s ∈ Icc 0 a,
      (S.metric (T - s ^ 2)).inner (alpha s) (Defs.lVelocity alpha s) (Defs.lVelocity alpha s) ≤
        A * (U.metric (R - s ^ 2)).inner (alpha s) (Defs.lVelocity alpha s) (Defs.lVelocity alpha s))
    (hscalar : ∀ s ∈ Icc 0 a, S.scalar (T - s ^ 2) (alpha s) ≤ A * U.scalar (R - s ^ 2) (alpha s)) :
    lRegularizedAction S T alpha 0 a ≤ A * lRegularizedAction U R alpha 0 a := by
  have hlam : ∀ t ∈ Icc 0 a, 0 ≤ 2 * t ^ 2 := by
    intro t ht
    positivity
  have hIntLam : IntervalIntegrable (fun t : ℝ => 2 * t ^ 2) volume 0 a := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hST : ContinuousOn (lRegularizedLagrangian S T alpha) (Icc 0 a) := by
    have hmap : ContinuousOn (fun s : ℝ => (T, s)) (Icc 0 a) :=
      (continuous_const.prodMk continuous_id).continuousOn
    have hmaps : MapsTo (fun s : ℝ => (T, s)) (Icc 0 a)
        {z : ℝ × ℝ | z.1 - z.2 ^ 2 ∈ D.carrier} := hT
    have hc := (lRegularizedLagrangian_continuousOn_carrier S hS alpha halpha).comp hmap hmaps
    exact hc
  have hUR : ContinuousOn (lRegularizedLagrangian U R alpha) (Icc 0 a) := by
    have hmap : ContinuousOn (fun s : ℝ => (R, s)) (Icc 0 a) :=
      (continuous_const.prodMk continuous_id).continuousOn
    have hmaps : MapsTo (fun s : ℝ => (R, s)) (Icc 0 a)
        {z : ℝ × ℝ | z.1 - z.2 ^ 2 ∈ D'.carrier} := hR
    have hc := (lRegularizedLagrangian_continuousOn_carrier U hU alpha halpha).comp hmap hmaps
    exact hc
  have hTint : IntervalIntegrable
      (fun t : ℝ => (1 / 2 : ℝ) *
          (S.metric (T - t ^ 2)).inner (alpha t)
            (Defs.lVelocity alpha t) (Defs.lVelocity alpha t) +
        2 * t ^ 2 * S.scalar (T - t ^ 2) (alpha t)) volume 0 a := by
    change IntervalIntegrable (lRegularizedLagrangian S T alpha) volume 0 a
    exact hST.intervalIntegrable_of_Icc ha
  have hRint : IntervalIntegrable
      (fun t : ℝ => (1 / 2 : ℝ) *
          (U.metric (R - t ^ 2)).inner (alpha t)
            (Defs.lVelocity alpha t) (Defs.lVelocity alpha t) +
        2 * t ^ 2 * U.scalar (R - t ^ 2) (alpha t)) volume 0 a := by
    change IntervalIntegrable (lRegularizedLagrangian U R alpha) volume 0 a
    exact hUR.intervalIntegrable_of_Icc ha
  have h := action_le_mul_add_of_metric_le_of_potential_le
    (g₁ := fun t : ℝ => S.metric (T - t ^ 2))
    (g₂ := fun t : ℝ => U.metric (R - t ^ 2))
    (V₁ := fun t : ℝ => S.scalar (T - t ^ 2))
    (V₂ := fun t : ℝ => U.scalar (R - t ^ 2))
    (γ := alpha) (v := fun t : ℝ => Defs.lVelocity (I := I) alpha t)
    (lam := fun t : ℝ => 2 * t ^ 2) (a := 0) (b := a) (A := A) (C := 0)
    ha hlam (fun t ht => hmetric t ht) (fun t ht => by simpa using hscalar t ht)
    hTint hRint hIntLam
  simpa [lRegularizedAction, lRegularizedLagrangian] using h

end DifferentialGeometry.RicciFlow.Perelman

end

set_option autoImplicit false

open Set Filter MeasureTheory
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.RicciFlow.Perelman


variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {D D' : Analysis.TimeInterval.RealTimeInterval}

theorem lCost_le_mul_of_metric_le_of_scalar_le [PreconnectedSpace M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (U : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S D) (hU : IsSolutionOn U D')
    {T R tau A : ℝ} (htau : 0 < tau) (hA : 0 ≤ A)
    (hT : Icc (T - tau) T ⊆ D.carrier) (hR : Icc (R - tau) R ⊆ D'.carrier)
    (hscalarS : ∀ s ∈ Icc 0 tau, ∀ y : M, 0 ≤ S.scalar (T - s) y)
    (hmetric : ∀ s ∈ Icc 0 tau, ∀ y : M, ∀ v : TangentSpace I y,
      (S.metric (T - s)).inner y v v ≤ A * (U.metric (R - s)).inner y v v)
    (hscalar : ∀ s ∈ Icc 0 tau, ∀ y : M, S.scalar (T - s) y ≤ A * U.scalar (R - s) y)
    (p q : M) : lCost S T p q tau ≤ A * lCost U R p q tau := by
  have happrox (B : ℝ) (hB : lCost U R p q tau < B) : lCost S T p q tau ≤ A * B := by
    obtain ⟨alpha, halpha, hstart, hend, hact⟩ :=
      exists_lRegularizedAction_lt_of_lCost_lt_of_preconnected U R p q tau htau B hB
    have hsquare (s : ℝ) (hs : s ∈ Icc 0 (Real.sqrt tau)) : s ^ 2 ∈ Icc 0 tau :=
      ⟨sq_nonneg _, (sq_le_sq₀ hs.1 (Real.sqrt_nonneg tau)).mpr hs.2 |>.trans_eq (Real.sq_sqrt htau.le)⟩
    have hleft := lCost_le_lRegularizedAction_of_scalar_nonneg S htau.le hscalarS alpha halpha
    rw [hstart, hend] at hleft
    have haction := lRegularizedAction_le_mul_of_metric_le_of_scalar_le S U hS hU
      (Real.sqrt_nonneg tau)
      (fun s hs => hT ⟨sub_le_sub_left (hsquare s hs).2 T, sub_le_self _ (hsquare s hs).1⟩)
      (fun s hs => hR ⟨sub_le_sub_left (hsquare s hs).2 R, sub_le_self _ (hsquare s hs).1⟩)
      alpha halpha (fun s hs => hmetric (s ^ 2) (hsquare s hs) _ _)
      (fun s hs => hscalar (s ^ 2) (hsquare s hs) _)
    exact hleft.trans (haction.trans (mul_le_mul_of_nonneg_left hact.le hA))
  have hlim : Tendsto (fun B : ℝ => A * B) (𝓝[>] lCost U R p q tau)
      (𝓝 (A * lCost U R p q tau)) :=
    (continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    ((show ∀ᶠ B in 𝓝[>] lCost U R p q tau, lCost U R p q tau < B from
      self_mem_nhdsWithin).mono fun B hB => happrox B hB)

end DifferentialGeometry.RicciFlow.Perelman
