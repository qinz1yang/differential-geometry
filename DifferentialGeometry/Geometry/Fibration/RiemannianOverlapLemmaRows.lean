import DifferentialGeometry.Geometry.Fibration.RiemannianOverlapConsumers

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

theorem fc22_row_RFC {k m : ℕ}
    (g : SmoothRiemannianMetric I M) (hmetric : IsMetricNorm g)
    (F : M → EuclideanSpace ℝ (Fin k)) (G : M → EuclideanSpace ℝ (Fin m))
    (u : M → EuclideanSpace ℝ (Fin m)) (Ψ : M → EuclideanSpace ℝ (Fin k))
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (hA : A.comp A.adjoint = ContinuousLinearMap.id ℝ _) (b₀ : EuclideanSpace ℝ (Fin k))
    (p : M) {L αF αG ℓ₀ t β δ E₀ : ℝ}
    (hL : 0 < L) (hαF : 0 ≤ αF) (ht : t ∈ Ioo 0 ℓ₀)
    (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hE : 0 ≤ E₀)
    (hF : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 1 F (ball p L))
    (hG : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 1 G (ball p L))
    (hDF : ∀ x ∈ ball p L, ∀ a : Fin k,
      ‖(EuclideanSpace.proj a : StrongDual ℝ _).comp (mvfderiv I F x)‖ ≤ 1 + αF)
    (hDG : ∀ x ∈ ball p L, ‖mvfderiv I G x‖ ≤ 1 + αG)
    (halign : ∀ x ∈ ball p L, ‖Ψ x - A (u x) - b₀‖ ≤ E₀)
    (htests : ∀ x ∈ ball p L, ∀ a : Fin k,
      ∃ (y z : M) (w : TangentSpace I x),
        w ∈ minimizingInitialDirections g hmetric x y ∧
        z = intrinsicGeodesic g hmetric x w t ∧ ℓ₀ ≤ dist x y ∧
        ‖Ψ z - A (u z) - b₀‖ ≤ E₀ ∧
        dist x y - β ≤ Ψ y a - Ψ x a ∧
        Ψ y a - Ψ z a ≤ dist x y - t + δ ∧
        |mvfderiv I F x w a - (Ψ y a - Ψ x a) / dist x y| ≤ αF ∧
        ‖mvfderiv I G x w - t⁻¹ • (u z - u x)‖ ≤ αG) :
    let ε := max (αF + β / ℓ₀) (αG + (β + δ + 2 * E₀) / t)
    let b := F p - A (G p)
    ∀ x ∈ ball p L,
      max ‖F x - (A (G x) + b)‖ ‖mvfderiv I F x - A.comp (mvfderiv I G x)‖ ≤
        2 * max 1 L * Real.sqrt (k * (4 * ε + ε ^ 2)) :=
  centered_affine_c1_of_long_short_tests g hmetric F G u Ψ A hA b₀ p hL hαF ht hβ hδ hE hF hG
    hDF hDG halign htests

theorem fc22_row_le_RFC {k m : ℕ}
    (g : SmoothRiemannianMetric I M) (hmetric : IsMetricNorm g)
    (F : M → EuclideanSpace ℝ (Fin k)) (G : M → EuclideanSpace ℝ (Fin m))
    (u : M → EuclideanSpace ℝ (Fin m)) (Ψ : M → EuclideanSpace ℝ (Fin k))
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (hA : A.comp A.adjoint = ContinuousLinearMap.id ℝ _) (b₀ : EuclideanSpace ℝ (Fin k))
    (p : M) {L αF αG ℓ₀ t β δ E₀ : ℝ}
    (hL : 0 < L) (hαF : 0 ≤ αF) (ht : t ∈ Ioo 0 ℓ₀)
    (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hE : 0 ≤ E₀)
    (hF : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 1 F (ball p L))
    (hG : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 1 G (ball p L))
    (hDF : ∀ x ∈ ball p L, ∀ a : Fin k,
      ‖(EuclideanSpace.proj a : StrongDual ℝ _).comp (mvfderiv I F x)‖ ≤ 1 + αF)
    (hDG : ∀ x ∈ ball p L, ‖mvfderiv I G x‖ ≤ 1 + αG)
    (halign : ∀ x ∈ ball p L, ‖Ψ x - A (u x) - b₀‖ ≤ E₀)
    (htests : ∀ x ∈ ball p L, ∀ a : Fin k,
      ∃ (y z : M) (w : TangentSpace I x),
        w ∈ minimizingInitialDirections g hmetric x y ∧
        z = intrinsicGeodesic g hmetric x w t ∧ ℓ₀ ≤ dist x y ∧
        ‖Ψ z - A (u z) - b₀‖ ≤ E₀ ∧
        dist x y - β ≤ Ψ y a - Ψ x a ∧
        Ψ y a - Ψ z a ≤ dist x y - t + δ ∧
        |mvfderiv I F x w a - (Ψ y a - Ψ x a) / dist x y| ≤ αF ∧
        ‖mvfderiv I G x w - t⁻¹ • (u z - u x)‖ ≤ αG)
    (hε : max (αF + β / ℓ₀) (αG + (β + δ + 2 * E₀) / t) ≤ 1) :
    ∀ x ∈ ball p L,
      max ‖F x - (A (G x) + (F p - A (G p)))‖ ‖mvfderiv I F x - A.comp (mvfderiv I G x)‖ ≤
        2 * max 1 L * Real.sqrt (5 * k) := by
  intro x hx
  have h := fc22_row_RFC g hmetric F G u Ψ A hA b₀ p hL hαF ht hβ hδ hE hF hG hDF hDG halign
    htests x hx
  refine h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity))
  set ε := max (αF + β / ℓ₀) (αG + (β + δ + 2 * E₀) / t)
  have hε0 : 0 ≤ ε := by
    have h1 : 0 ≤ αF + β / ℓ₀ := add_nonneg hαF (div_nonneg hβ (ht.1.trans ht.2).le)
    exact h1.trans (le_max_left _ _)
  have hq : 4 * ε + ε ^ 2 ≤ 5 := by nlinarith only [hε0, hε]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith only [hq, hk]

theorem fc19_row_RFC {k m : ℕ} {Z : Type*} [PseudoMetricSpace Z]
    (g : SmoothRiemannianMetric I M) (hmetric : IsMetricNorm g)
    (F : M → EuclideanSpace ℝ (Fin k)) (G : M → EuclideanSpace ℝ (Fin m))
    (u : M → EuclideanSpace ℝ (Fin m)) (z : M → Z)
    (Ψ : M → EuclideanSpace ℝ (Fin k))
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (hA : A.comp A.adjoint = ContinuousLinearMap.id ℝ _) (b₀ : EuclideanSpace ℝ (Fin k))
    (p : M) (z₀ : Z) {L T s H₀ δ E₀ α : ℝ}
    (hL : 0 < L) (hT : 0 ≤ T) (hδ : 0 ≤ δ) (hE : 0 ≤ E₀) (hα : 0 ≤ α)
    (hs : T + 2 * δ < s) (hH : L + s + 3 * δ < H₀)
    (hup : u p = 0) (hzp : z p = z₀)
    (hdist : ∀ x ∈ ball p H₀, ∀ y ∈ ball p H₀,
      |dist (WithLp.toLp 2 (u x, z x)) (WithLp.toLp 2 (u y, z y)) - dist x y| ≤ δ)
    (hcover : ∀ q : WithLp 2 (EuclideanSpace ℝ (Fin m) × Z),
      dist q (WithLp.toLp 2 (0, z₀)) < H₀ - δ →
        ∃ y ∈ ball p H₀, dist (WithLp.toLp 2 (u y, z y)) q ≤ δ)
    (hΨ : ∀ x ∈ ball p H₀, ‖Ψ x - A (u x) - b₀‖ ≤ E₀)
    (hF : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 1 F (ball p L))
    (hG : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 1 G (ball p L))
    (hDF : ∀ x ∈ ball p L, ∀ a : Fin k,
      ‖(EuclideanSpace.proj a : StrongDual ℝ _).comp (mvfderiv I F x)‖ ≤ 1 + α)
    (hDG : ∀ x ∈ ball p L, ‖mvfderiv I G x‖ ≤ 1 + α)
    (htestF : ∀ x ∈ ball p L, ∀ y ∈ ball p H₀, T < dist x y →
      ∀ w ∈ minimizingInitialDirections g hmetric x y,
        ‖mvfderiv I F x w - (dist x y)⁻¹ • (Ψ y - Ψ x)‖ ≤ α)
    (htestG : ∀ x ∈ ball p L, ∀ y ∈ ball p H₀, T < dist x y →
      ∀ w ∈ minimizingInitialDirections g hmetric x y,
        ‖mvfderiv I G x w - (dist x y)⁻¹ • (u y - u x)‖ ≤ α) :
    let ε := α + (3 * δ + 2 * E₀) / (s - 2 * δ)
    let b := F p - A (G p)
    ∀ x ∈ ball p L,
      max ‖F x - (A (G x) + b)‖ ‖mvfderiv I F x - A.comp (mvfderiv I G x)‖ ≤
        2 * max 1 L * Real.sqrt (k * (4 * ε + ε ^ 2)) :=
  centered_affine_c1_of_common_endpoints (I := I) (k := k) (m := m) (Z := Z)
    g hmetric F G u z Ψ A hA b₀ p z₀ hL hT hδ hE hα hs hH
    hup hzp hdist hcover hΨ hF hG hDF hDG htestF htestG

theorem fc19_row_le_RFC {k m : ℕ} {Z : Type*} [PseudoMetricSpace Z]
    (g : SmoothRiemannianMetric I M) (hmetric : IsMetricNorm g)
    (F : M → EuclideanSpace ℝ (Fin k)) (G : M → EuclideanSpace ℝ (Fin m))
    (u : M → EuclideanSpace ℝ (Fin m)) (z : M → Z)
    (Ψ : M → EuclideanSpace ℝ (Fin k))
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (hA : A.comp A.adjoint = ContinuousLinearMap.id ℝ _) (b₀ : EuclideanSpace ℝ (Fin k))
    (p : M) (z₀ : Z) {L T s H₀ δ E₀ α : ℝ}
    (hL : 0 < L) (hT : 0 ≤ T) (hδ : 0 ≤ δ) (hE : 0 ≤ E₀) (hα : 0 ≤ α)
    (hs : T + 2 * δ < s) (hH : L + s + 3 * δ < H₀)
    (hup : u p = 0) (hzp : z p = z₀)
    (hdist : ∀ x ∈ ball p H₀, ∀ y ∈ ball p H₀,
      |dist (WithLp.toLp 2 (u x, z x)) (WithLp.toLp 2 (u y, z y)) - dist x y| ≤ δ)
    (hcover : ∀ q : WithLp 2 (EuclideanSpace ℝ (Fin m) × Z),
      dist q (WithLp.toLp 2 (0, z₀)) < H₀ - δ →
        ∃ y ∈ ball p H₀, dist (WithLp.toLp 2 (u y, z y)) q ≤ δ)
    (hΨ : ∀ x ∈ ball p H₀, ‖Ψ x - A (u x) - b₀‖ ≤ E₀)
    (hF : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 1 F (ball p L))
    (hG : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 1 G (ball p L))
    (hDF : ∀ x ∈ ball p L, ∀ a : Fin k,
      ‖(EuclideanSpace.proj a : StrongDual ℝ _).comp (mvfderiv I F x)‖ ≤ 1 + α)
    (hDG : ∀ x ∈ ball p L, ‖mvfderiv I G x‖ ≤ 1 + α)
    (htestF : ∀ x ∈ ball p L, ∀ y ∈ ball p H₀, T < dist x y →
      ∀ w ∈ minimizingInitialDirections g hmetric x y,
        ‖mvfderiv I F x w - (dist x y)⁻¹ • (Ψ y - Ψ x)‖ ≤ α)
    (htestG : ∀ x ∈ ball p L, ∀ y ∈ ball p H₀, T < dist x y →
      ∀ w ∈ minimizingInitialDirections g hmetric x y,
        ‖mvfderiv I G x w - (dist x y)⁻¹ • (u y - u x)‖ ≤ α)
    (hε : α + (3 * δ + 2 * E₀) / (s - 2 * δ) ≤ 1) :
    ∀ x ∈ ball p L,
      max ‖F x - (A (G x) + (F p - A (G p)))‖ ‖mvfderiv I F x - A.comp (mvfderiv I G x)‖ ≤
        2 * max 1 L * Real.sqrt (5 * k) := by
  intro x hx
  have h := fc19_row_RFC g hmetric F G u z Ψ A hA b₀ p z₀ hL hT hδ hE hα hs hH hup hzp hdist
    hcover hΨ hF hG hDF hDG htestF htestG x hx
  refine h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity))
  set ε := α + (3 * δ + 2 * E₀) / (s - 2 * δ)
  have hε0 : 0 ≤ ε := add_nonneg hα (div_nonneg (by positivity) (by linarith only [hs, hT]))
  have hq : 4 * ε + ε ^ 2 ≤ 5 := by nlinarith only [hε0, hε]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith only [hq, hk]

end DifferentialGeometry.Geometry.Fibration
