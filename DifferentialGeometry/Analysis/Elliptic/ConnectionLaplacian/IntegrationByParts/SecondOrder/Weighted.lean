module

public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.SecondOrder.Basic
public import DifferentialGeometry.Analysis.Integration.Measure.Chart.Localization
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Divergence.Leibniz

@[expose] public section

open DifferentialGeometry.Geometry.Metric.PointwiseInner (covariantTensorInnerPointwise)
open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
    CovariantDerivative
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Operator.DirectionalDerivative

section PouGradientCancellation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
theorem pou_tangentSectionAction_finset_sum_eq_zero
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (ρ : SmoothPartitionOfUnity M I M Set.univ) (S : Finset M)
    (hsum_one : ∀ y : M, ∑ α ∈ S, (ρ α : M → ℝ) y = 1) (x : M) :
    ∑ α ∈ S, tangentSectionAction (I := I) X ((ρ α : M → ℝ)) x = 0 := by
  exact DifferentialGeometry.Geometry.Operator.sum_tangentSectionAction_eq_zero_of_sum_eq_const (I := I) X
    (s := S) (f := fun α => ((ρ α : M → ℝ))) (c := 1)
    (fun α _ => (ρ α).contMDiff.contMDiffAt)
    (Filter.Eventually.of_forall hsum_one)

theorem chartAtlasPOU_tangentSectionAction_finset_sum_eq_zero
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    ∑ α ∈ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M),
        tangentSectionAction (I := I) X
          ((chartAtlasPOU I M α : M → ℝ)) x = 0 := by
  exact DifferentialGeometry.Geometry.Operator.sum_tangentSectionAction_eq_zero_of_sum_eq_const (I := I) X
    (s := Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M))
    (f := fun α => ((chartAtlasPOU I M α : M → ℝ))) (c := 1)
    (fun α _ => (chartAtlasPOU I M α).contMDiff.contMDiffAt)
    (Filter.Eventually.of_forall
      (Integration.Measure.Chart.chartAtlasPOU_finset_sum_eq_one (I := I) (M := M)))

end PouGradientCancellation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma tangentSectionAction_smoothSmul
    (ρ : M → ℝ) (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ)
    (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (f : M → ℝ) (x : M) :
    tangentSectionAction (I := I) (Geometry.Connection.sectionSmul (I := I) ρ hρ B) f x =
      ρ x * tangentSectionAction (I := I) B f x := by
  rw [DifferentialGeometry.Geometry.Operator.tangentSectionAction_def, DifferentialGeometry.Geometry.Operator.tangentSectionAction_def]
  rw [sectionSmul_apply]
  change tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, ℝ)) (f x)
      ((mfderiv I 𝓘(ℝ) f x) (ρ x • B x)) =
    ρ x * tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, ℝ)) (f x)
      ((mfderiv I 𝓘(ℝ) f x) (B x))
  rw [(mfderiv I 𝓘(ℝ) f x).map_smul, map_smul, smul_eq_mul]

omit [BoundarylessManifold I M] in
theorem integral_weighted_secondOrder_combined_eq_neg_weightDeriv
    (g : SmoothRiemannianMetric I M)
    (T v : Cₛ^∞⟮I; TensorRSModel 0 2 ℝ E, (fun x : M => TensorRSSpace 0 2 I x)⟯)
    (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (ρ : M → ℝ) (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) :
    ∫ x, ρ x * (covariantTensorInnerPointwise (I := I) (M := M) (0 + 2) g x
            (Tensor0SSpace.toModel
              (loweredCovDerivAlongVF (I := I) (M := M) g 0 2
                (covDerivAlongVFSection (I := I) (M := M) g T B) B x))
            (Tensor0SSpace.toModel
              (liftedTensorSection (I := I) (M := M) g 0 2 v x))
          + covariantTensorInnerPointwise (I := I) (M := M) (0 + 2) g x
            (Tensor0SSpace.toModel
              (liftedTensorSection (I := I) (M := M) g 0 2
                (covDerivAlongVFSection (I := I) (M := M) g T B) x))
            (Tensor0SSpace.toModel
              (loweredCovDerivAlongVF (I := I) (M := M) g 0 2 v B x))
          + tensorInnerScalar (I := I) (M := M) g 0 2
              (covDerivAlongVFSection (I := I) (M := M) g T B) v x
            * Integration.DivergenceTheorem.Local.Formula.divergenceG (I := I) g B x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      -∫ x, tensorInnerScalar (I := I) (M := M) g 0 2
              (covDerivAlongVFSection (I := I) (M := M) g T B) v x
            * tangentSectionAction (I := I) B ρ x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  classical
  set W : Cₛ^∞⟮I; TensorRSModel 0 2 ℝ E, (fun x : M => TensorRSSpace 0 2 I x)⟯ :=
    covDerivAlongVFSection (I := I) (M := M) g T B with hW_def
  set f : M → ℝ := tensorInnerScalar (I := I) (M := M) g 0 2 W v with hf_def
  have hf_smooth : ContMDiff I 𝓘(ℝ) ∞ f :=
    tensorInnerScalar_contMDiff (I := I) (M := M) g 0 2 W v
  set Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    Geometry.Connection.sectionSmul (I := I) ρ hρ B with hY_def
  have hY_cs : HasCompactSupport (Y : ∀ x, TangentSpace I x) :=
    HasCompactSupport.of_compactSpace _
  have hIBP := Integration.DivergenceTheorem.Global.integral_tangentSectionAction_eq_neg_integral_smul_divergence
    (I := I) g hf_smooth Y hY_cs
  have hLHS_pt : ∀ x : M,
      tangentSectionAction (I := I) Y f x =
        ρ x * (covariantTensorInnerPointwise (I := I) (M := M) (0 + 2) g x
              (Tensor0SSpace.toModel
                (loweredCovDerivAlongVF (I := I) (M := M) g 0 2 W B x))
              (Tensor0SSpace.toModel
                (liftedTensorSection (I := I) (M := M) g 0 2 v x))
            + covariantTensorInnerPointwise (I := I) (M := M) (0 + 2) g x
              (Tensor0SSpace.toModel
                (liftedTensorSection (I := I) (M := M) g 0 2 W x))
              (Tensor0SSpace.toModel
                (loweredCovDerivAlongVF (I := I) (M := M) g 0 2 v B x))) := by
    intro x
    rw [hY_def, tangentSectionAction_smoothSmul (I := I) ρ hρ B f x]
    exact congrArg (fun z : ℝ => ρ x * z)
      (tangentSectionAction_tensorInnerScalar
        (I := I) (M := M) g 0 2 W v B x)
  have hRHS_pt : ∀ x : M,
      f x * Integration.DivergenceTheorem.Local.Formula.divergenceG (I := I) g Y x =
        ρ x * (f x * Integration.DivergenceTheorem.Local.Formula.divergenceG (I := I) g B x) +
          f x * tangentSectionAction (I := I) B ρ x := by
    intro x
    rw [hY_def, Integration.DivergenceTheorem.Global.divergence_g_smoothSmul (I := I) g ρ hρ B x]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hRHS_pt)] at hIBP
  have hf_cont : Continuous f := hf_smooth.continuous
  have hρ_cont : Continuous ρ := hρ.continuous
  have hdivB_cont : Continuous (Integration.DivergenceTheorem.Local.Formula.divergenceG (I := I) g B) :=
    (Integration.DivergenceTheorem.Local.divergence_g_contMDiff (I := I) g B).continuous
  have hBρ_cont : Continuous (tangentSectionAction (I := I) B ρ) :=
    (DifferentialGeometry.Geometry.Operator.tangentSectionAction_contMDiff (I := I) B hρ).continuous
  have h_int_a : Integrable
      (fun x : M => ρ x * (f x * Integration.DivergenceTheorem.Local.Formula.divergenceG (I := I) g B x))
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
    DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure
      (I := I) g (hρ_cont.mul (hf_cont.mul hdivB_cont))
      (HasCompactSupport.of_compactSpace _)
  have h_int_b : Integrable
      (fun x : M => f x * tangentSectionAction (I := I) B ρ x)
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
    DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure
      (I := I) g (hf_cont.mul hBρ_cont)
      (HasCompactSupport.of_compactSpace _)
  rw [integral_add h_int_a h_int_b, neg_add] at hIBP
  have hgoal_pt : ∀ x : M,
      ρ x * (covariantTensorInnerPointwise (I := I) (M := M) (0 + 2) g x
              (Tensor0SSpace.toModel
                (loweredCovDerivAlongVF (I := I) (M := M) g 0 2 W B x))
              (Tensor0SSpace.toModel
                (liftedTensorSection (I := I) (M := M) g 0 2 v x))
            + covariantTensorInnerPointwise (I := I) (M := M) (0 + 2) g x
              (Tensor0SSpace.toModel
                (liftedTensorSection (I := I) (M := M) g 0 2 W x))
              (Tensor0SSpace.toModel
                (loweredCovDerivAlongVF (I := I) (M := M) g 0 2 v B x))
            + f x * Integration.DivergenceTheorem.Local.Formula.divergenceG (I := I) g B x) =
        tangentSectionAction (I := I) Y f x +
          ρ x * (f x * Integration.DivergenceTheorem.Local.Formula.divergenceG (I := I) g B x) := by
    intro x
    rw [hLHS_pt x]
    exact mul_add _ _ _
  have h_int_act : Integrable (tangentSectionAction (I := I) Y f)
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
    DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure
      (I := I) g (DifferentialGeometry.Geometry.Operator.tangentSectionAction_contMDiff (I := I) Y hf_smooth).continuous
      (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ x, tangentSectionAction (I := I) Y f x +
          ρ x * (f x * Integration.DivergenceTheorem.Local.Formula.divergenceG (I := I) g B x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) :=
      integral_congr_ae (Filter.Eventually.of_forall hgoal_pt)
    _ = -∫ x, f x * tangentSectionAction (I := I) B ρ x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
      rw [integral_add h_int_act h_int_a, hIBP,
        add_right_comm, neg_add_cancel, zero_add]

end Elliptic
end Analysis
end DifferentialGeometry

end
