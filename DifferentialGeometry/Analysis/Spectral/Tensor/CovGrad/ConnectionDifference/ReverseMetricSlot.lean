module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalOperator.SmoothCoreIdentification
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.MetricComparisonEndomorphismDifference

@[expose] public section

open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq)

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.RicciFlow.IntrinsicSpectral

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E :=
  FiniteDimensional.complete ℝ E

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [I.Boundaryless] [SigmaCompactSpace M] in
theorem reverseMetricSlot_sub
    (g gT gU : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2)
    (hTtie : ∀ (x : M) (u v : TangentSpace I x),
      gT.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
    (hUtie : ∀ (x : M) (u v : TangentSpace I x),
      gU.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g U x u v) :
    metricComparisonEndomorphismField (I := I) (M := M) gT g -
        metricComparisonEndomorphismField (I := I) (M := M) gU g =
      symmRaiseEndo (I := I) (M := M) g (T - U) := by
  have hsub :
      symmRaiseEndo (I := I) (M := M) g (T - U) =
        symmRaiseEndo (I := I) (M := M) g T -
          symmRaiseEndo (I := I) (M := M) g U := by
    calc
      symmRaiseEndo (I := I) (M := M) g (T - U) =
          symmRaiseEndo (I := I) (M := M) g
            (T + (-1 : ℝ) • U) := by
              rw [neg_one_smul, sub_eq_add_neg]
      _ = symmRaiseEndo (I := I) (M := M) g T +
            symmRaiseEndo (I := I) (M := M) g
              ((-1 : ℝ) • U) := by
                rw [symmRaiseEndo_add]
      _ = symmRaiseEndo (I := I) (M := M) g T +
            (-1 : ℝ) •
              symmRaiseEndo (I := I) (M := M) g U := by
                rw [symmRaiseEndo_smul]
      _ = symmRaiseEndo (I := I) (M := M) g T -
            symmRaiseEndo (I := I) (M := M) g U := by
              module
  have hdec (gm : SmoothRiemannianMetric I M) :
      metricComparisonEndomorphismField (I := I) (M := M) gm g =
        metricComparisonDifferenceEndomorphismField (I := I) gm g +
          metricComparisonEndomorphismField (I := I) (M := M) g g := by
    apply ContMDiffSection.ext
    intro x
    rw [show ((metricComparisonDifferenceEndomorphismField (I := I) gm g +
          metricComparisonEndomorphismField (I := I) (M := M) g g) x) =
        metricComparisonDifferenceEndomorphismField (I := I) gm g x +
          metricComparisonEndomorphismField (I := I) (M := M) g g x from by
      rw [ContMDiffSection.coe_add]
      rfl]
    apply ContinuousLinearMap.ext
    intro v
    rw [metricComparisonEndomorphismField_apply, add_apply]
    rw [show metricComparisonDifferenceEndomorphismField (I := I) gm g x =
        metricComparisonDifferenceEndomorphism (I := I) gm g x from rfl]
    have hself :
        metricComparisonEndomorphism (I := I) g g x =
          ContinuousLinearMap.id ℝ (TangentSpace I x) := by
      apply ContinuousLinearMap.ext
      intro w
      rw [metricComparisonEndomorphism_apply, inverseMetricSharpFib_g0FlatCLM,
        ContinuousLinearMap.id_apply]
    rw [metricComparisonEndomorphismField_apply]
    change metricComparisonEndomorphism (I := I) gm g x v =
      metricComparisonDifferenceEndomorphism (I := I) gm g x v +
        metricComparisonEndomorphism (I := I) g g x v
    rw [hself, ContinuousLinearMap.id_apply]
    exact metricComparisonEndomorphism_eq_diff_add_id (I := I) gm g x v
  rw [hdec gT, hdec gU,
    ← symmRaiseEndo_eq_metricComparisonDifferenceEndomorphismField (I := I) (M := M) g gT T hTtie,
    ← symmRaiseEndo_eq_metricComparisonDifferenceEndomorphismField (I := I) (M := M) g gU U hUtie, hsub]
  module

end DifferentialGeometry.Analysis.Spectral

end
