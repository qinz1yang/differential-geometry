module

public import Mathlib.Analysis.Normed.Module.Convex
public import DifferentialGeometry.Analysis.Spectral.CurvatureActionBounds

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace RicciFlow

open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

noncomputable def convexSecondOrderConstant (K : CurvatureActionParameters) : ℝ :=
  h2CovsumC K.rankTwo

noncomputable def convexThirdOrderConstant (K : CurvatureActionParameters) : ℝ :=
  h3CovsumC K.rankTwo K.rankThree

structure ConvexJetConstants where
  secondOrder : ℝ
  thirdOrder : ℝ

noncomputable def convexJetConstants (K : CurvatureActionParameters) : ConvexJetConstants where
  secondOrder := convexSecondOrderConstant K
  thirdOrder := convexThirdOrderConstant K

structure HasUniformConvexPerturbationJetBounds
    (gBase : SmoothRiemannianMetric I M) (Λ : ℝ) (C : ConvexJetConstants) : Prop where
  secondOrder_nonneg : 0 ≤ C.secondOrder
  thirdOrder_nonneg : 0 ≤ C.thirdOrder
  bounds : ∀ (g : SmoothRiemannianMetric I M),
    MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
    (∀ a : ℕ, a ≤ 3 →
      MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
    (∀ (T T' : SmoothCcTensor g 0 2) (R : ℝ), 0 ≤ R →
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ R →
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T'‖ ≤ R →
      ∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 →
        (∑ j ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j
            (convexPerturbation (I := I) g T T' s)‖ ^ 2) ≤
          (C.secondOrder * R) ^ 2) ∧
    (∀ (T T' : SmoothCcTensor g 0 2) (R : ℝ), 0 ≤ R →
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ≤ R →
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T'‖ ≤ R →
      ∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 →
        (∑ j ∈ Finset.range 4,
          ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j
            (convexPerturbation (I := I) g T T' s)‖ ^ 2) ≤
          (C.thirdOrder * R) ^ 2)

omit [BoundarylessManifold I M] in
private theorem convex_hs_norm_le
    (g : SmoothRiemannianMetric I M) (q : ℝ)
    (T T' : SmoothCcTensor g 0 2) {R s : ℝ}
    (hT : ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 q T‖ ≤ R)
    (hT' : ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 q T'‖ ≤ R)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 q
      (convexPerturbation (I := I) g T T' s)‖ ≤ R := by
  have hs0 : (0 : ℝ) ≤ s := hs.1
  have h1ms : (0 : ℝ) ≤ 1 - s := by linarith [hs.2]
  have hconv :
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 q
        (convexPerturbation (I := I) g T T' s)‖ ≤
        (1 - s) * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 q T'‖ +
          s * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 q T‖ := by
    rw [show convexPerturbation (I := I) g T T' s =
        (1 - s) • T' + s • T from rfl,
      TensorHilbert.CovariantJet.ccTensorToHs_add, TensorHilbert.CovariantJet.ccTensorToHs_smul, TensorHilbert.CovariantJet.ccTensorToHs_smul]
    simpa only [smul_eq_mul] using
      (convexOn_norm (convex_closedBall
        (0 : _root_.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.TensorHs
          (I := I) (M := M) g 0 2 q) R)).2
        (by simpa using hT') (by simpa using hT) h1ms hs0 (by ring)
  calc
    ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 q
        (convexPerturbation (I := I) g T T' s)‖ ≤
        (1 - s) * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 q T'‖ +
          s * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 q T‖ := hconv
    _ ≤ (1 - s) * R + s * R := by
      gcongr
    _ = R := by ring

omit [BoundarylessManifold I M] in
theorem convex_h23_of_act
    (gBase : SmoothRiemannianMetric I M) (Λ : ℝ) (K : CurvatureActionParameters)
    (hK : HasUniformCurvatureActionBounds (I := I) (M := M) gBase Λ K) :
    HasUniformConvexPerturbationJetBounds (I := I) (M := M) gBase Λ (convexJetConstants K) := by
  refine ⟨h2CovsumC_nonneg K.rankTwo,
    h3CovsumC_nonneg K.rankTwo K.rankThree, ?_⟩
  intro g hEq hjet
  obtain ⟨hact₂, hact₃⟩ := hK.bounds g hEq hjet
  constructor
  · intro T T' R hR hT hT' s hs
    have hpath := convex_hs_norm_le (I := I) (M := M) g 2 T T' hT hT' hs
    have hsum := covsum_hs_two (I := I) (M := M) g 2 hact₂
      (convexPerturbation (I := I) g T T' s)
    have hsum' : (∑ j ∈ Finset.range 3,
        ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j
          (convexPerturbation (I := I) g T T' s)‖) ≤
        h2CovsumC K.rankTwo * R := by
      exact hsum.trans
        (mul_le_mul_of_nonneg_left hpath (h2CovsumC_nonneg K.rankTwo))
    exact (Finset.sum_sq_le_sq_sum_of_nonneg
      (fun j _ => norm_nonneg
        (CovariantGradient.iteratedCovGrad (I := I) g 0 2 j
          (convexPerturbation (I := I) g T T' s)))).trans
      (pow_le_pow_left₀
        (Finset.sum_nonneg fun j _ => norm_nonneg
          (CovariantGradient.iteratedCovGrad (I := I) g 0 2 j
            (convexPerturbation (I := I) g T T' s))) hsum' 2)
  · intro T T' R hR hT hT' s hs
    have hpath := convex_hs_norm_le (I := I) (M := M) g 3 T T' hT hT' hs
    have hsum := covsum_hs_three (I := I) (M := M) g 2 hact₂ hact₃
      (convexPerturbation (I := I) g T T' s)
    have hsum' : (∑ j ∈ Finset.range 4,
        ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j
          (convexPerturbation (I := I) g T T' s)‖) ≤
        h3CovsumC K.rankTwo K.rankThree * R := by
      exact hsum.trans
        (mul_le_mul_of_nonneg_left hpath
          (h3CovsumC_nonneg K.rankTwo K.rankThree))
    exact (Finset.sum_sq_le_sq_sum_of_nonneg
      (fun j _ => norm_nonneg
        (CovariantGradient.iteratedCovGrad (I := I) g 0 2 j
          (convexPerturbation (I := I) g T T' s)))).trans
      (pow_le_pow_left₀
        (Finset.sum_nonneg fun j _ => norm_nonneg
          (CovariantGradient.iteratedCovGrad (I := I) g 0 2 j
            (convexPerturbation (I := I) g T T' s))) hsum' 2)

omit [BoundarylessManifold I M] in
theorem convex_jets_of_act
    (gBase : SmoothRiemannianMetric I M) (Λ : ℝ) (K : CurvatureActionParameters)
    (hK : HasUniformCurvatureActionBounds (I := I) (M := M) gBase Λ K) :
    ∃ C : ConvexJetConstants, HasUniformConvexPerturbationJetBounds (I := I) (M := M) gBase Λ C :=
  ⟨convexJetConstants K, convex_h23_of_act (I := I) (M := M) gBase Λ K hK⟩

theorem uniform_convex_perturbation_sobolev_two_three_bounds
    (gBase : SmoothRiemannianMetric I M) {Λ Kb₀ Kb₁ : ℝ}
    (hΛ : 1 ≤ Λ)
    (hKb₀_nonneg : 0 ≤ Kb₀)
    (hKb₀ : ∀ (x : M) (v w u : TangentSpace I x),
      gBase.inner x (riemannOp (leviCivitaConnection (I := I) gBase) x v w u)
          (riemannOp (leviCivitaConnection (I := I) gBase) x v w u) ≤
        Kb₀ * gBase.inner x v v * gBase.inner x w w * gBase.inner x u u)
    (hKb₁_nonneg : 0 ≤ Kb₁)
    (hKb₁ : ∀ x : M,
      Real.sqrt (normSq0S (I := I) gBase x 5
        (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (I := I) gBase 4
          (metricRm04 (I := I) (M := M) gBase) 1 x)) ≤ Kb₁) :
    HasUniformConvexPerturbationJetBounds (I := I) (M := M) gBase Λ
      (convexJetConstants
        (curvatureActionParameters (Module.finrank ℝ E) Λ Kb₀ Kb₁)) := by
  exact convex_h23_of_act (I := I) (M := M) gBase Λ
    (curvatureActionParameters (Module.finrank ℝ E) Λ Kb₀ Kb₁)
    (has_uniform_curvature_action_bounds (I := I) (M := M) gBase hΛ
      hKb₀_nonneg hKb₀ hKb₁_nonneg hKb₁)

theorem exists_convex_jets
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ C : ConvexJetConstants, HasUniformConvexPerturbationJetBounds (I := I) (M := M) gBase Λ C := by
  obtain ⟨K, hK⟩ := exists_uniform_curvature_action_parameters (I := I) (M := M) gBase hΛ
  exact convex_jets_of_act (I := I) (M := M) gBase Λ K hK

end RicciFlow
end DifferentialGeometry

end
