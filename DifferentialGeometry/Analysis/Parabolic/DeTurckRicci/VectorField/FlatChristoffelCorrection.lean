module

public import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.SmoothInSpace.FlowRealisation.LocalChart
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.Semigroup.BoundedC0Semigroup
public import DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.Semigroup.Basic
public import DifferentialGeometry.Geometry.Metric.Perturbation.Pointwise

@[expose] public section

open DifferentialGeometry.RicciFlow.Pullback

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.RicciFlow.DeTurck

open Bundle
open scoped _root_.Manifold ContDiff NNReal ENNReal _root_.Topology BigOperators
open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.RicciFlow.DeTurck
open DifferentialGeometry.Analysis.Spectral.MetricRealization

open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
      [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem flat_christoffel_correction_equation
    (g_DT : ℝ → SmoothRiemannianMetric I M) (g_bg : SmoothRiemannianMetric I M)
    (T : ℝ) (Φ_fam : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (T' P' : ℝ → ∀ x : M, TangentSpace I x → (E →L[ℝ] E))
    (hjet : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M, ∀ v : TangentSpace I x,
      (T' t x v) (mfderiv I I (Φ_fam t : M → M) x v) + (P' t x v) v
        = -(fderiv ℝ (chartRawRepr (I := I) (Φ_fam t x)
                ((deTurckVF (I := I) (g_DT t) g_bg :
                    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
                  ∀ y : M, TangentSpace I y))
              (extChartAt I (Φ_fam t x) (Φ_fam t x))
              (mfderiv I I (Φ_fam t : M → M) x v)
            + movingTrivCorrection (I := I) (Φ_fam t x)
                ((deTurckVF (I := I) (g_DT t) g_bg :
                    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
                  ∀ y : M, TangentSpace I y)
                (mfderiv I I (Φ_fam t : M → M) x v)))
    (hα : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M,
      (Φ_fam t x) ∈ chartLeviCivitaGoodSet (I := I) (Φ_fam t x))
    (hRdiff : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M,
      DifferentiableAt ℝ
        (chartRawRepr (I := I) (Φ_fam t x)
          ((deTurckVF (I := I) (g_DT t) g_bg :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
            ∀ y : M, TangentSpace I y))
        (extChartAt I (Φ_fam t x) (Φ_fam t x)))
    (hCdiff : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M,
      DifferentiableAt ℝ
        (fun z => chartMovingTriv (I := I) (Φ_fam t x) z)
        (extChartAt I (Φ_fam t x) (Φ_fam t x))) :
    ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M, ∀ v : TangentSpace I x,
      (T' t x v) (mfderiv I I (Φ_fam t : M → M) x v) + (P' t x v) v
        = negCovariantSlotValue (I := I) (g_DT t)
            (deTurckVF (I := I) (g_DT t) g_bg) Φ_fam t x v
          + christoffelCorrection (I := I) (g_DT t) (Φ_fam t x) (Φ_fam t x)
              (chartESectionRepr (I := I) (Φ_fam t x)
                (deTurckVF (I := I) (g_DT t) g_bg) (Φ_fam t x))
              (mfderiv I I (Φ_fam t : M → M) x v) := by
  intro t ht x v
  have hbridge :=
    leviCivita_basepoint_eq_rawFderiv_add_corrections (I := I) (g_DT t) (Φ_fam t x)
      ((deTurckVF (I := I) (g_DT t) g_bg :
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : ∀ y : M, TangentSpace I y)
      (mfderiv I I (Φ_fam t : M → M) x v)
      (hα t ht x)
      ((deTurckVF (I := I) (g_DT t) g_bg).mdifferentiableAt)
      (hRdiff t ht x) (hCdiff t ht x)
  have hcenterSymm (w : E) :
      (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv (I := I) (Φ_fam t x)).symm w = w := by
    apply (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv (I := I) (Φ_fam t x)).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    have hmodel : tangentSpaceModelContinuousLinearEquiv (I := I) (Φ_fam t x)
        (show TangentSpace I (Φ_fam t x) from w) = w := rfl
    exact hmodel.symm.trans
      (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv_apply (I := I) (Φ_fam t x)
        (show TangentSpace I (Φ_fam t x) from w)).symm
  have hbridge' := hbridge
  simp only [hcenterSymm, DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv_apply,
    tangentSpaceModelContinuousLinearEquiv_apply] at hbridge'
  rw [hjet t ht x v, negCovariantSlotValue, hbridge']
  abel

end DifferentialGeometry.RicciFlow.DeTurck
