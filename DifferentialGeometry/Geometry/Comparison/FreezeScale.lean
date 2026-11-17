module

public import DifferentialGeometry.Geometry.Comparison.AdaptedStabilityRiemannian
public import DifferentialGeometry.Geometry.Operator.Gradient.Comparison
public import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
public import DifferentialGeometry.Geometry.Metric.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry.Comparison

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompleteSpace M]
  [SigmaCompactSpace M]

theorem abs_div_scale_sub_one_le (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ a b : M, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
    {ρ : M → ℝ} (hρ : ∀ q, 0 < ρ q) (hsm : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hlip : LipschitzWith (Real.toNNReal Λ) ρ) {p x : M} {L : ℝ} (hx : x ∈ ball p (L * ρ p)) :
    |ρ x / ρ p - 1| ≤ L * Λ ∧
      (∀ v : TangentSpace I x, |mvfderiv I (fun y => ρ y / ρ p) x v| ≤
        Λ * Real.sqrt ((ρ p)⁻¹ ^ 2 * g.inner x v v)) ∧
      (L * Λ ≤ 1 / 2 → ρ x / ρ p ∈ Icc (1 / 2) (3 / 2)) := by
  have hrp := hρ p
  have hd : dist x p < L * ρ p := mem_ball.mp hx
  have hc : ((Real.toNNReal Λ : NNReal) : ℝ) = Λ := Real.coe_toNNReal _ hΛ
  have hlipd : |ρ x - ρ p| ≤ Λ * dist x p := by
    have h := hlip.dist_le_mul x p
    rw [hc, Real.dist_eq] at h
    exact h
  have hclose : |ρ x / ρ p - 1| ≤ L * Λ := by
    have heq : ρ x / ρ p - 1 = (ρ x - ρ p) / ρ p := by field_simp
    rw [heq, abs_div, abs_of_pos hrp, div_le_iff₀ hrp]
    calc |ρ x - ρ p| ≤ Λ * dist x p := hlipd
      _ ≤ Λ * (L * ρ p) := mul_le_mul_of_nonneg_left hd.le hΛ
      _ = L * Λ * ρ p := by ring
  refine ⟨hclose, fun v => ?_, fun hsmall => ?_⟩
  · have hρx : MDifferentiableAt I 𝓘(ℝ, ℝ) ρ x := (hsm x).mdifferentiableAt (by simp)
    have hdiv : mvfderiv I (fun y => ρ y / ρ p) x v = (ρ p)⁻¹ * mvfderiv I ρ x v := by
      simpa only [div_eq_inv_mul] using
        DifferentialGeometry.Geometry.Operator.mvfderiv_const_mul_apply (I := I) (ρ p)⁻¹ v hρx
    have hsqrt : Real.sqrt ((ρ p)⁻¹ ^ 2 * g.inner x v v) =
        (ρ p)⁻¹ * Real.sqrt (g.inner x v v) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.mpr hrp).le]
    rw [hdiv, hsqrt, abs_mul, abs_of_pos (inv_pos.mpr hrp)]
    have hb : |mvfderiv I ρ x v| ≤ Λ * Real.sqrt (g.inner x v v) := by
      let hRB : RiemannianBundle (fun y : M => TangentSpace I y) := ⟨g.toRiemannianMetric⟩
      have hRM : IsRiemannianManifold I M := ⟨fun a b => by
        change edist a b = riemannianEDistOf g a b
        rw [edist_dist, hmetric]⟩
      have hcont : IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y) :=
        ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
      have hEnorm : IsMetricNorm (I := I) g := isMetricNorm_of_riemannianBundle g
      have hunit : ∀ w : TangentSpace I x, g.inner x w w = 1 →
          |mvfderiv (I := I) ρ x w| ≤ Λ :=
        fun w hw => DifferentialGeometry.Geometry.Comparison.abs_mvfderiv_le_of_lipschitzOn
          g hEnorm isOpen_univ (mem_univ x) hρx
          (fun y _ z _ => by
            have h := hlip.dist_le_mul y z
            rw [hc, Real.dist_eq] at h
            exact h) w hw
      exact DifferentialGeometry.Geometry.Operator.abs_mvfderiv_le_mul_sqrt_of_unit
        g hEnorm hunit v
    calc (ρ p)⁻¹ * |mvfderiv I ρ x v| ≤ (ρ p)⁻¹ * (Λ * Real.sqrt (g.inner x v v)) :=
          mul_le_mul_of_nonneg_left hb (inv_pos.mpr hrp).le
      _ = Λ * ((ρ p)⁻¹ * Real.sqrt (g.inner x v v)) := by ring
  · have h := abs_le.mp hclose
    constructor <;> linarith [h.1, h.2]


end DifferentialGeometry.Geometry.Comparison
