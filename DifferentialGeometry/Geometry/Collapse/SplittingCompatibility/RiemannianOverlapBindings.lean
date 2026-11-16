module

public import DifferentialGeometry.Geometry.Collapse.SplittingCompatibility.OverlapBindings
public import DifferentialGeometry.Geometry.Fibration.RiemannianOverlapComparison

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Metric
open scoped Manifold ContDiff InnerProductSpace
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential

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

theorem centered_affine_c1_of_splittingCompatible {j k : ℕ} {A B : Type*} [MetricSpace A]
    [MetricSpace B] (g : SmoothRiemannianMetric I M) (hmetric : IsMetricNorm g)
    (F : M → EuclideanSpace ℝ (Fin j)) (G : M → EuclideanSpace ℝ (Fin k))
    {p : M} {a₀ : A} {b₀ : B} {δ₁ ε τ a L T s H₀ α : ℝ}
    (φ : DifferentialGeometry.MetricGeometry.KleinerLottApprox p
      (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin j)), a₀)) δ₁)
    (ψ : DifferentialGeometry.MetricGeometry.KleinerLottApprox p
      (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin k)), b₀)) ε)
    (hcomp : DifferentialGeometry.MetricGeometry.SplittingCompatible φ ψ τ) (ha0 : 0 < a)
    (ha : 20 * (j : ℝ) * τ ≤ a) (ha2 : 2 * a ≤ τ⁻¹) (hHτ : H₀ ≤ τ⁻¹) (hHε : H₀ ≤ ε⁻¹)
    (hHa : H₀ + ε ≤ a) (hL : 0 < L) (hT : 0 ≤ T) (hα : 0 ≤ α) (hs : T + 2 * (3 * ε) < s)
    (hH : L + s + 3 * (3 * ε) < H₀)
    (hF : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin j)) 1 F (ball p L))
    (hG : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 1 G (ball p L))
    (hDF : ∀ x ∈ ball p L, ∀ i : Fin j,
      ‖(EuclideanSpace.proj i : StrongDual ℝ _).comp (mvfderiv I F x)‖ ≤ 1 + α)
    (hDG : ∀ x ∈ ball p L, ‖mvfderiv I G x‖ ≤ 1 + α)
    (htestF : ∀ x ∈ ball p L, ∀ y ∈ ball p H₀, T < dist x y →
      ∀ w ∈ minimizingInitialDirections g hmetric x y,
        ‖mvfderiv I F x w - (dist x y)⁻¹ • ((φ.toFun y).fst - (φ.toFun x).fst)‖ ≤ α)
    (htestG : ∀ x ∈ ball p L, ∀ y ∈ ball p H₀, T < dist x y →
      ∀ w ∈ minimizingInitialDirections g hmetric x y,
        ‖mvfderiv I G x w - (dist x y)⁻¹ • ((ψ.toFun y).fst - (ψ.toFun x).fst)‖ ≤ α) :
    ∃ Λ : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin j), ∃ b,
      Λ.comp (ContinuousLinearMap.adjoint Λ) = ContinuousLinearMap.id ℝ _ ∧
      (∀ x ∈ ball p H₀, ‖(φ.toFun x).fst - Λ (ψ.toFun x).fst - b‖ ≤ (1 + 24 * j) * τ) ∧
      ∀ x ∈ ball p L,
        max ‖F x - (Λ (G x) + (F p - Λ (G p)))‖ ‖mvfderiv I F x - Λ.comp (mvfderiv I G x)‖ ≤
          max 1 L * (2 * Real.sqrt (j * (4 * (α + (3 * (3 * ε) + 2 * ((1 + 24 * j) * τ)) /
            (s - 2 * (3 * ε))) + (α + (3 * (3 * ε) + 2 * ((1 + 24 * j) * τ)) /
              (s - 2 * (3 * ε))) ^ 2))) := by
  obtain ⟨Λ, b, hΛ, hval, hd⟩ :=
    DifferentialGeometry.MetricGeometry.norm_sub_comp_le_of_splittingCompatible_common_endpoints
      (TX := fun x : M => TangentSpace I x) φ ψ hcomp ha0 ha ha2 hHτ hHε hHa hT hα hs hH
      (minimizingInitialDirections g hmetric) (minimizingInitialDirections_nonempty g hmetric)
      (fun _x _y _w hw => hw.1) (mvfderiv I F) (mvfderiv I G) hDF hDG htestF htestG
  exact ⟨Λ, b, hΛ, hval, fun x hx =>
    ((Comparison.centered_affine_c1_of_mfderiv_bound g hmetric F G Λ p hL
      (c := 2 * Real.sqrt (j * (4 * (α + (3 * (3 * ε) + 2 * ((1 + 24 * j) * τ)) /
        (s - 2 * (3 * ε))) + (α + (3 * (3 * ε) + 2 * ((1 + 24 * j) * τ)) /
          (s - 2 * (3 * ε))) ^ 2)))
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg _)) hF hG hd) x hx).2⟩

end DifferentialGeometry.Geometry.Fibration
