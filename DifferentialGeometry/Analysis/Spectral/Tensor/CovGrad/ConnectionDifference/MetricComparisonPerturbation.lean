module

public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.MetricComparisonEndomorphismJetBounds
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalOperator.SmoothCoreIdentification
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.InverseCometricMultiplier
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.ComparisonEndomorphismCovariantDerivative
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath.Basic
public import DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism.TensorRaise
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.SlotInsertion

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators Matrix InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.RicciFlow.DeTurck.RicciLinearization
open DifferentialGeometry.RicciFlow.IntrinsicSpectral

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem metricComparisonSlotInsertion_metricPerturbationPath_eq
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ)
    {t : ℝ} (ht : t ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ)) :
    slotInsertEndoCc (I := I) (M := M) g 2
        (metricComparisonEndomorphismField (I := I) (M := M)
          (metricPerturbationPath (I := I) g T 0 hδ hδZ t) g) =
      slotInsertEndoCc (I := I) (M := M) g 2
          (metricComparisonEndomorphismField (I := I) (M := M) g g) +
        t • slotInsertEndoCc (I := I) (M := M) g 2
          (symmRaiseEndo (I := I) (M := M) g T) := by
  have htie : ∀ (x : M) (u v : TangentSpace I x),
      (metricPerturbationPath (I := I) g T 0 hδ hδZ t).inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g (t • T) x u v := by
    intro x u v
    rw [metricPerturbationPath_inner_of_mem (I := I) g T 0 hδ hδZ ht]
    simp only [convexPerturbation, smul_zero, zero_add]
  have hzero : ∀ (x : M) (u v : TangentSpace I x),
      g.inner x u v = g.inner x u v +
        ccTensorBilinSymm (I := I) g
          (0 : SmoothCcTensor g 0 2) x u v := by
    intro x u v
    rw [ccTensorBilinSymm_apply, ccTensorBilin_zero, ccTensorBilin_zero]
    simp
  have hrev : metricComparisonEndomorphismField (I := I) (M := M)
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t) g -
        metricComparisonEndomorphismField (I := I) (M := M) g g =
      symmRaiseEndo (I := I) (M := M) g (t • T - 0) := by
    have hzeroEndo : symmRaiseEndo (I := I) (M := M) g (0 : SmoothCcTensor g 0 2) = 0 := by
      simpa using symmRaiseEndo_smul (I := I) (M := M) g (0 : ℝ) (0 : SmoothCcTensor g 0 2)
    have hsub : symmRaiseEndo (I := I) (M := M) g (t • T - 0) =
        symmRaiseEndo (I := I) (M := M) g (t • T) -
          symmRaiseEndo (I := I) (M := M) g 0 := by
      calc
        symmRaiseEndo (I := I) (M := M) g (t • T - 0) =
            symmRaiseEndo (I := I) (M := M) g (t • T + (-1 : ℝ) • 0) := by
              rw [neg_one_smul, sub_eq_add_neg]
        _ = symmRaiseEndo (I := I) (M := M) g (t • T) +
              symmRaiseEndo (I := I) (M := M) g ((-1 : ℝ) • 0) := by
                rw [symmRaiseEndo_add]
        _ = symmRaiseEndo (I := I) (M := M) g (t • T) -
              symmRaiseEndo (I := I) (M := M) g 0 := by
                rw [symmRaiseEndo_smul]
                simp [hzeroEndo]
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
    rw [hdec (metricPerturbationPath (I := I) g T 0 hδ hδZ t), hdec g,
      ← symmRaiseEndo_eq_metricComparisonDifferenceEndomorphismField
        (I := I) (M := M) g (metricPerturbationPath (I := I) g T 0 hδ hδZ t) (t • T) htie,
      ← symmRaiseEndo_eq_metricComparisonDifferenceEndomorphismField
        (I := I) (M := M) g g (0 : SmoothCcTensor g 0 2) hzero, hsub]
    simp only [hzeroEndo, sub_zero]
    module
  rw [sub_zero, symmRaiseEndo_smul] at hrev
  have hfull :
      metricComparisonEndomorphismField (I := I) (M := M)
          (metricPerturbationPath (I := I) g T 0 hδ hδZ t) g =
        metricComparisonEndomorphismField (I := I) (M := M) g g +
          t • symmRaiseEndo (I := I) (M := M) g T := by
    calc
      _ = t • symmRaiseEndo (I := I) (M := M) g T +
          metricComparisonEndomorphismField (I := I) (M := M) g g :=
        (sub_eq_iff_eq_add.mp hrev)
      _ = _ := add_comm _ _
  rw [hfull, slotInsertEndoCc_add, slotInsertEndoCc_smul]

end DifferentialGeometry.Analysis.Spectral

end
