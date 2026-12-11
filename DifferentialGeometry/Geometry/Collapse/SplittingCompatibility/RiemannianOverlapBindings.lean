module

public import DifferentialGeometry.Geometry.Collapse.SimultaneousAnnularProduction
public import DifferentialGeometry.Geometry.Metric.Approximation.SplittingOverlapComparison
public import DifferentialGeometry.Analysis.InnerProductSpace.OverlapComparisonChain
public import DifferentialGeometry.Geometry.Metric.Approximation.CommonLongChordEstimates
public import DifferentialGeometry.Geometry.Metric.Approximation.UniformSplittingCompatibility
public import DifferentialGeometry.Geometry.Metric.Approximation.OverlapComparison

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Metric
open scoped Manifold ContDiff InnerProductSpace
open DifferentialGeometry.Geometry.Comparison

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

universe u v uE uH

section FC23

namespace DifferentialGeometry.Geometry.Collapse.SplittingCompatibility

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [CompleteSpace M]
  {T : M → Type v} [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)]
  [∀ x, CompleteSpace (T x)]

theorem exists_overlap_comparison_parameter_riemannian (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ a b, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)) {j k : ℕ}
    (hj : 1 ≤ j) (hjk : j ≤ k) (hkn : k ≤ Module.finrank ℝ E)
    {τ ν a : ℝ} (hτ : 0 < τ) (hτone : τ < 1) (hν : 0 < ν) (hνone : ν < 1)
    (ha0 : 0 < a) (ha : 20 * (j : ℝ) * τ ≤ a) (ha2 : 2 * a ≤ τ⁻¹) :
    ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ ∀ p : M,
      (∀ y ∈ ball p σ⁻¹, SectionalBoundedBelowAt g y (-σ)) →
      (¬ ∃ (W : Type u) (m : MetricSpace W), letI := m
        ∃ w : W, Nonempty (DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox p
          (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (k + 1))), w)) ν)) →
      ∀ (A B : Type u) [MetricSpace A] [MetricSpace B] (a₀ : A) (b₀ : B)
        (φ : DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin j)), a₀)) σ)
        (ψ : DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin k)), b₀)) σ)
        (S D : Set M), S ⊆ ball p τ⁻¹ → (∀ x ∈ S, ‖(ψ.toFun x).fst‖ ≤ a) →
      ∀ (dF : ∀ x, T x →L[ℝ] EuclideanSpace ℝ (Fin j))
        (dG : ∀ x, T x →L[ℝ] EuclideanSpace ℝ (Fin k)) {αF αG ℓ₀ t β δ : ℝ},
        0 ≤ αF → 0 < ℓ₀ → 0 < t → 0 ≤ β → 0 ≤ δ →
        (∀ x ∈ D, ∀ i, ‖(EuclideanSpace.proj i : StrongDual ℝ _).comp (dF x)‖ ≤ 1 + αF) →
        (∀ x ∈ D, ‖dG x‖ ≤ 1 + αG) → D ⊆ S →
        (∀ x ∈ D, ∀ i : Fin j, ∃ w : T x, ‖w‖ = 1 ∧ ∃ y z : M, ∃ ℓ : ℝ, ℓ₀ ≤ ℓ ∧ z ∈ S ∧
          ℓ - β ≤ (φ.toFun y).fst i - (φ.toFun x).fst i ∧
          (φ.toFun y).fst i - (φ.toFun z).fst i ≤ ℓ - t + δ ∧
          |dF x w i - ((φ.toFun y).fst i - (φ.toFun x).fst i) / ℓ| ≤ αF ∧
          ‖dG x w - t⁻¹ • ((ψ.toFun z).fst - (ψ.toFun x).fst)‖ ≤ αG) →
        ∃ Λ : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin j), ∃ b,
          Λ.comp (ContinuousLinearMap.adjoint Λ) = ContinuousLinearMap.id ℝ _ ∧
          (∀ x ∈ S, ‖(φ.toFun x).fst - Λ (ψ.toFun x).fst - b‖ ≤ τ + 24 * j * τ) ∧
          ∀ x ∈ D, ‖dF x - Λ.comp (dG x)‖ ≤ 2 * Real.sqrt (j * (4 * max (αF + β / ℓ₀)
            (αG + (β + δ + 2 * (τ + 24 * j * τ)) / t) +
              max (αF + β / ℓ₀) (αG + (β + δ + 2 * (τ + 24 * j * τ)) / t) ^ 2)) := by
  obtain ⟨σ, hσ, hσone, hprop⟩ :=
    DifferentialGeometry.Geometry.Metric.Approximation.exists_splitting_compatibility_parameter_riemannian.{u} (I := I) hj hjk hkn hτ hτone hν hνone
  exact ⟨σ, hσ, hσone, fun p hsec hno A B _ _ a₀ b₀ φ ψ S D hS hSa dF dG αF αG ℓ₀ t β δ
    hαF hℓ₀ ht hβ hδ hF hG hDS htests =>
    DifferentialGeometry.Geometry.Metric.Approximation.exists_coisometry_overlap_comparison_of_splittingCompatible φ ψ
      (hprop M g hmetric p hsec hno A B a₀ b₀ φ ψ) S D ha0 ha ha2 hS hSa dF dG hαF hℓ₀ ht hβ hδ
      hF hG hDS htests⟩

end DifferentialGeometry.Geometry.Collapse.SplittingCompatibility

end FC23
