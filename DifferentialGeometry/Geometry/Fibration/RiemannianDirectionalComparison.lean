module

public import DifferentialGeometry.Analysis.InnerProductSpace.Coisometry
public import DifferentialGeometry.Analysis.InnerProductSpace.BlockNormBounds
public import DifferentialGeometry.Analysis.InnerProductSpace.DirectionalComparison
public import DifferentialGeometry.Analysis.InnerProductSpace.DirectionalSaturation
public import DifferentialGeometry.Geometry.Comparison.RiemannianSegmentComparison

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Metric
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff InnerProductSpace
namespace DifferentialGeometry.Geometry.Fibration

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  [CompleteSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem centered_affine_c1_of_common_directions {k m : ℕ}
    (g : SmoothRiemannianMetric I M) (hmetric : IsMetricNorm g)
    (F : M → EuclideanSpace ℝ (Fin k)) (G : M → EuclideanSpace ℝ (Fin m))
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (hA : A.comp A.adjoint = ContinuousLinearMap.id ℝ _)
    (p : M) {L ε : ℝ} (hL : 0 < L) (hε : 0 ≤ ε)
    (hF : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 1 F (ball p L))
    (hG : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 1 G (ball p L))
    (hrows : ∀ x ∈ ball p L, ∀ a : Fin k,
      ‖(EuclideanSpace.proj a : StrongDual ℝ _).comp (mvfderiv I F x)‖ ≤ 1 + ε)
    (hDG : ∀ x ∈ ball p L, ‖mvfderiv I G x‖ ≤ 1 + ε)
    (htests : ∀ x ∈ ball p L, ∀ a : Fin k, ∃ w : TangentSpace I x,
      ‖w‖ = 1 ∧ 1 - ε ≤ mvfderiv I F x w a ∧
        1 - ε ≤ A (mvfderiv I G x w) a) :
    let b := F p - A (G p)
    ∀ x ∈ ball p L,
      max ‖F x - (A (G x) + b)‖ ‖mvfderiv I F x - A.comp (mvfderiv I G x)‖ ≤
        2 * max 1 L * Real.sqrt (k * (4 * ε + ε ^ 2)) := by
  have hc : 0 ≤ 2 * Real.sqrt (k * (4 * ε + ε ^ 2)) := by positivity
  have hh := Comparison.centered_affine_c1_of_mfderiv_bound g hmetric F G A p hL hc hF hG
    (fun x hx => DifferentialGeometry.Analysis.norm_sub_le_of_common_directions
      (mvfderiv I F x) (mvfderiv I G x) A hA hε (hrows x hx) (hDG x hx) (htests x hx))
  dsimp only at hh ⊢
  intro x hx
  convert (hh x hx).2 using 1
  ring

theorem directional_comparison_bound_lt_of_budget {k : ℕ} {L ε τ : ℝ}
    (hk : 0 < k) (hε : 0 ≤ ε) (hτ : 0 < τ)
    (hbudget : ε < min 1 (τ ^ 2 / (20 * k * max 1 L ^ 2))) :
    2 * max 1 L * Real.sqrt (k * (4 * ε + ε ^ 2)) < τ := by
  have hε1 : ε < 1 := (lt_min_iff.mp hbudget).1
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hm : 0 < max 1 L := zero_lt_one.trans_le (le_max_left 1 L)
  have hb : ε * (20 * k * max 1 L ^ 2) < τ ^ 2 :=
    (lt_div_iff₀ (by positivity)).mp (lt_min_iff.mp hbudget).2
  have he : 4 * ε + ε ^ 2 ≤ 5 * ε := by nlinarith
  have hs : (2 * max 1 L * Real.sqrt (k * (4 * ε + ε ^ 2))) ^ 2 < τ ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    calc
      _ ≤ 4 * max 1 L ^ 2 * (k * (5 * ε)) := by
        gcongr
        norm_num
      _ = ε * (20 * k * max 1 L ^ 2) := by ring
      _ < τ ^ 2 := hb
  nlinarith [mul_nonneg (by positivity : 0 ≤ 2 * max 1 L)
    (Real.sqrt_nonneg (k * (4 * ε + ε ^ 2)))]

theorem centered_affine_c1_lt_of_common_directions {k m : ℕ}
    (g : SmoothRiemannianMetric I M) (hmetric : IsMetricNorm g)
    (F : M → EuclideanSpace ℝ (Fin k)) (G : M → EuclideanSpace ℝ (Fin m))
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (hA : A.comp A.adjoint = ContinuousLinearMap.id ℝ _)
    (p : M) {L ε τ : ℝ} (hL : 0 < L) (hε : 0 ≤ ε)
    (hk : 0 < k) (hτ : 0 < τ)
    (hbudget : ε < min 1 (τ ^ 2 / (20 * k * max 1 L ^ 2)))
    (hF : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 1 F (ball p L))
    (hG : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 1 G (ball p L))
    (hrows : ∀ x ∈ ball p L, ∀ a : Fin k,
      ‖(EuclideanSpace.proj a : StrongDual ℝ _).comp (mvfderiv I F x)‖ ≤ 1 + ε)
    (hDG : ∀ x ∈ ball p L, ‖mvfderiv I G x‖ ≤ 1 + ε)
    (htests : ∀ x ∈ ball p L, ∀ a : Fin k, ∃ w : TangentSpace I x,
      ‖w‖ = 1 ∧ 1 - ε ≤ mvfderiv I F x w a ∧
        1 - ε ≤ A (mvfderiv I G x w) a) :
    let b := F p - A (G p)
    ∀ x ∈ ball p L,
      max ‖F x - (A (G x) + b)‖ ‖mvfderiv I F x - A.comp (mvfderiv I G x)‖ < τ := by
  have hh := centered_affine_c1_of_common_directions g hmetric F G A hA p hL hε
    hF hG hrows hDG htests
  exact fun x hx => (hh x hx).trans_lt (directional_comparison_bound_lt_of_budget hk hε hτ hbudget)

end DifferentialGeometry.Geometry.Fibration
