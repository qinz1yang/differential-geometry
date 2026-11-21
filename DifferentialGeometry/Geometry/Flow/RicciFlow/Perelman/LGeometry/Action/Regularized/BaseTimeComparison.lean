module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.Continuity.CarrierBaseTime
public import DifferentialGeometry.Geometry.Metric.Comparison.ActionComparison

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open Filter Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric
open scoped ContDiff _root_.Manifold _root_.Topology

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {D : RealTimeInterval}

theorem lRegularizedAction_le_add_of_metric_antitone_of_scalar_time_lipschitz
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {b C R T a : ℝ} (hcarrier : D.carrier = Iic b) (hC : 0 ≤ C)
    (hmetric : ∀ x : M, ∀ v : TangentSpace I x,
      AntitoneOn (fun t => (S.base.metric t).inner x v v) (Iic b))
    (hscalarTime : ∀ s ≤ b, ∀ t ≤ b, ∀ x : M,
      |S.scalar s x - S.scalar t x| ≤ C * |s - t|)
    (hRT : R ≤ T) (hT : T ≤ b) (ha : 0 ≤ a)
    (alpha : ℝ → M) (halpha : ContMDiff 𝓘(ℝ, ℝ) I 1 alpha) :
    lRegularizedAction S T alpha 0 a ≤
      lRegularizedAction S R alpha 0 a + 2 * a ^ 3 * C * (T - R) := by
  have hlam : ∀ t ∈ Icc 0 a, 0 ≤ 2 * t ^ 2 := by
    intro t ht
    positivity
  have hIntLam : IntervalIntegrable (fun t : ℝ => 2 * t ^ 2) volume 0 a := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hTint : IntervalIntegrable
      (fun t : ℝ => (1 / 2 : ℝ) *
          (S.base.metric (T - t ^ 2)).inner (alpha t)
            (lVelocity alpha t) (lVelocity alpha t) +
        2 * t ^ 2 * S.scalar (T - t ^ 2) (alpha t)) volume 0 a := by
    have h := lRegularizedLagrangian_continuousOn_carrier S hS alpha halpha
    have hc := h.comp (s := Icc 0 a) (continuous_const.prodMk continuous_id).continuousOn
      (fun s _ => by rw [hcarrier]; exact (sub_le_self _ (sq_nonneg s)).trans hT)
    simpa only [lRegularizedLagrangian, Function.comp_def, id_eq] using
      hc.intervalIntegrable_of_Icc ha
  have hRint : IntervalIntegrable
      (fun t : ℝ => (1 / 2 : ℝ) *
          (S.base.metric (R - t ^ 2)).inner (alpha t)
            (lVelocity alpha t) (lVelocity alpha t) +
        2 * t ^ 2 * S.scalar (R - t ^ 2) (alpha t)) volume 0 a := by
    have h := lRegularizedLagrangian_continuousOn_carrier S hS alpha halpha
    have hc := h.comp (s := Icc 0 a) (continuous_const.prodMk continuous_id).continuousOn
      (fun s _ => by rw [hcarrier]; exact (sub_le_self _ (sq_nonneg s)).trans (hRT.trans hT))
    simpa only [lRegularizedLagrangian, Function.comp_def, id_eq] using
      hc.intervalIntegrable_of_Icc ha
  have hV : ∀ t ∈ Icc 0 a,
      S.scalar (T - t ^ 2) (alpha t) ≤
        S.scalar (R - t ^ 2) (alpha t) + C * (T - R) := by
    intro t ht
    have hTs : T - t ^ 2 ≤ b := (sub_le_self _ (sq_nonneg t)).trans hT
    have hRs : R - t ^ 2 ≤ b := (sub_le_sub_right hRT _).trans hTs
    have hscal := hscalarTime (T - t ^ 2) hTs (R - t ^ 2) hRs (alpha t)
    have hdiff : T - t ^ 2 - (R - t ^ 2) = T - R := by ring
    rw [hdiff, abs_of_nonneg (sub_nonneg.mpr hRT)] at hscal
    linarith [le_abs_self (S.scalar (T - t ^ 2) (alpha t) -
      S.scalar (R - t ^ 2) (alpha t))]
  have h := action_le_mul_add_of_metric_le_of_potential_le
    (g₁ := fun t : ℝ => S.base.metric (T - t ^ 2))
    (g₂ := fun t : ℝ => S.base.metric (R - t ^ 2))
    (V₁ := fun t : ℝ => S.scalar (T - t ^ 2))
    (V₂ := fun t : ℝ => S.scalar (R - t ^ 2))
    (γ := alpha) (v := fun t : ℝ => lVelocity (I := I) alpha t)
    (lam := fun t : ℝ => 2 * t ^ 2) (a := 0) (b := a) (A := 1) (C := C * (T - R))
    ha hlam (fun t ht => by
      have hTs : T - t ^ 2 ≤ b := (sub_le_self _ (sq_nonneg t)).trans hT
      have hRs : R - t ^ 2 ≤ b := (sub_le_sub_right hRT _).trans hTs
      simpa using hmetric (alpha t) (lVelocity alpha t) hRs hTs
        (sub_le_sub_right hRT (t ^ 2)))
    (fun t ht => by simpa using hV t ht) hTint hRint hIntLam
  have hIntLe : (∫ t in (0 : ℝ)..a, 2 * t ^ 2) ≤ 2 * a ^ 3 := by
    have hconst : IntervalIntegrable (fun _ : ℝ => 2 * a ^ 2) volume 0 a :=
      intervalIntegrable_const
    have hmono := intervalIntegral.integral_mono_on ha hIntLam hconst ?_
    · rw [intervalIntegral.integral_const] at hmono
      simp only [sub_zero, smul_eq_mul] at hmono
      nlinarith only [hmono]
    · intro t ht
      have ht2 : t ^ 2 ≤ a ^ 2 := (sq_le_sq₀ ht.1 ha).mpr ht.2
      nlinarith only [ht2]
  have hK : 0 ≤ C * (T - R) := mul_nonneg hC (sub_nonneg.mpr hRT)
  have hErr : (C * (T - R)) * (∫ t in (0 : ℝ)..a, 2 * t ^ 2) ≤
      2 * a ^ 3 * C * (T - R) := by
    calc
      (C * (T - R)) * (∫ t in (0 : ℝ)..a, 2 * t ^ 2) ≤
          (C * (T - R)) * (2 * a ^ 3) :=
        mul_le_mul_of_nonneg_left hIntLe hK
      _ = 2 * a ^ 3 * C * (T - R) := by ring
  calc
    lRegularizedAction S T alpha 0 a ≤
        1 * lRegularizedAction S R alpha 0 a +
          (C * (T - R)) * (∫ t in (0 : ℝ)..a, 2 * t ^ 2) := by
      simpa [lRegularizedAction, lRegularizedLagrangian] using h
    _ ≤ lRegularizedAction S R alpha 0 a + 2 * a ^ 3 * C * (T - R) := by
      nlinarith only [hErr]

end DifferentialGeometry.RicciFlow.Perelman
