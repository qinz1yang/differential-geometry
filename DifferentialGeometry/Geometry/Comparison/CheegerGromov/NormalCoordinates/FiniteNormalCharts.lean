import DifferentialGeometry.Analysis.Calculus.Inverse.FiniteFamilyBounds
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.FiniteJetBounds
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.InjectivityRadius
import DifferentialGeometry.Geometry.Exponential.NormalCoordinates.LocalJacobi
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.FiniteNormalCharts

set_option autoImplicit false

noncomputable section

open Bundle Set Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

namespace DifferentialGeometry.CheegerGromovCompactness

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

universe u

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private local instance normalChartFormNormedAdd : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance normalChartFormNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

private def rotateForm (Q : E ≃ₗᵢ[ℝ] E) :
    (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) (E →L[ℝ] ℝ)
    (ContinuousLinearMap.precomp ℝ Q.toContinuousLinearEquiv.toContinuousLinearMap)).comp
      ((ContinuousLinearMap.compL ℝ E E (E →L[ℝ] ℝ)).flip
        Q.toContinuousLinearEquiv.toContinuousLinearMap)

private theorem rotateForm_apply (Q : E ≃ₗᵢ[ℝ] E)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (v w : E) :
    rotateForm Q B v w = B (Q v) (Q w) := rfl

private theorem rotateForm_norm_le (Q : E ≃ₗᵢ[ℝ] E) : ‖rotateForm Q‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro B
  rw [one_mul]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg B) (norm_nonneg v))
  intro w
  simpa only [rotateForm_apply, Q.norm_map] using B.le_opNorm₂ (Q v) (Q w)

variable [CompleteSpace E]

private theorem gramCLM_norm_le : ‖(IsCoercive.gramCLM :
    (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro B
  rw [one_mul]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B)
  intro v
  change ‖(InnerProductSpace.toDual ℝ E).symm (B v)‖ ≤ ‖B‖ * ‖v‖
  rw [LinearIsometryEquiv.norm_map]
  exact B.le_opNorm v

omit [CompleteSpace E] in
private theorem rotated_metric_derivative_le
    (Q : E ≃ₗᵢ[ℝ] E) (B : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ContDiff ℝ ∞ B) (x : E) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun y => rotateForm Q (B (Q y))) x‖ ≤
      ‖iteratedFDeriv ℝ k B (Q x)‖ := by
  have h := (rotateForm Q).norm_iteratedFDeriv_comp_left (x := x)
    (hB.comp Q.contDiff).contDiffAt (show (k : ℕ∞ω) ≤ ∞ from by simp)
  refine h.trans ?_
  calc
    ‖rotateForm Q‖ * ‖iteratedFDeriv ℝ k (B ∘ Q) x‖ ≤
        1 * ‖iteratedFDeriv ℝ k (B ∘ Q) x‖ :=
      mul_le_mul_of_nonneg_right (rotateForm_norm_le Q) (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ k B (Q x)‖ := by
      rw [one_mul, Q.norm_iteratedFDeriv_comp_right]

private theorem inverse_metric_derivative_le
    (K : ℕ) (D : ℝ) (B : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ContDiff ℝ ∞ B) (U : Set E) (hU : IsOpen U)
    (hlower : ∀ x ∈ U, ∀ v : E, (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ B x v v)
    (hderiv : ∀ k, k ≤ K → ∀ x ∈ U, ‖iteratedFDeriv ℝ k B x‖ ≤ D) :
    ContDiffOn ℝ K (fun x => Ring.inverse (IsCoercive.gramCLM (B x))) U ∧
      ∀ k, k ≤ K → ∀ x ∈ U,
        ‖iteratedFDeriv ℝ k (fun y => Ring.inverse (IsCoercive.gramCLM (B y))) x‖ ≤
          (K.factorial : ℝ) * ((K.factorial : ℝ) * 2 ^ (K + 1)) * max D 1 ^ K := by
  let G : E → E →L[ℝ] E := fun x => IsCoercive.gramCLM (B x)
  have hG : ContDiff ℝ ∞ G := (IsCoercive.gramCLM (F := E)).contDiff.comp hB
  have hGderiv : ∀ k, 1 ≤ k → k ≤ K → ∀ x ∈ U,
      ‖iteratedFDeriv ℝ k G x‖ ≤ D := by
    intro k _ hk x hx
    have hb := IsCoercive.gramCLM.norm_iteratedFDeriv_comp_left
      (x := x) hB.contDiffAt (show (k : ℕ∞ω) ≤ ∞ from by simp)
    refine hb.trans ((mul_le_mul_of_nonneg_right gramCLM_norm_le (norm_nonneg _)).trans ?_)
    simpa only [one_mul] using hderiv k hk x hx
  have h := Analysis.uniform_iteratedFDeriv_ringInverse_bound K 2 D
    (fun _ : Unit => G) U hU
    (fun _ => hG.contDiffOn.of_le (by simp))
    (fun _ x hx => (inverse_gram_norm_le_of_coercive (hlower x hx)).1)
    (fun _ x hx => (inverse_gram_norm_le_of_coercive (hlower x hx)).2)
    (fun _ => hGderiv)
  refine ⟨h.1 (), ?_⟩
  intro k hk x hx
  simpa only [max_eq_left (by norm_num : (1 : ℝ) ≤ 2)] using h.2 () k hk x hx

end

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem pullbackMetricCoefficients_rotate
    (g : SmoothRiemannianMetric I M) (F : E → M)
    (hF : ContMDiff 𝓘(ℝ, E) I ∞ F) (Q : E ≃ₗᵢ[ℝ] E) (x : E) :
    pullbackMetricCoefficients g (F ∘ Q) x =
      rotateForm Q (pullbackMetricCoefficients g F (Q x)) := by
  have hQ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) Q x :=
    Q.toContinuousLinearEquiv.toContinuousLinearMap.mdifferentiableAt
  have hd := mfderiv_comp x (hF.contMDiffAt.mdifferentiableAt (by simp)) hQ
  have hdQ : fderiv ℝ (fun y => Q y) x = Q.toContinuousLinearEquiv.toContinuousLinearMap :=
    Q.toContinuousLinearEquiv.hasFDerivAt.fderiv
  rw [mfderiv_eq_fderiv, hdQ] at hd
  ext v w
  simp only [pullbackMetricCoefficients_apply, rotateForm_apply, hd,
    Function.comp_apply]
  rfl

end

end DifferentialGeometry.CheegerGromovCompactness
