module

public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.VariationalIdentity.ChartTestDecoupling

@[expose] public section

open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.CovariantDerivative




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Geometry.Connection.TensorNabla.TensorRS
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovDeriv

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma tensorChartComponentRaw_covGrad_at_chart
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α b : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin (s + 1) → Fin (Module.finrank ℝ E))
    (hb_chart : b ∈ (chartAt H α).source) :
    DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r (s + 1)
        (CovariantGradient.covGrad (I := I) (M := M) g r s S) α Idx Jdx b =
      DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentProjection (E := E) r s Idx (Matrix.vecTail Jdx)
        ((trivializationAt (TensorRSModel r s ℝ E)
            (fun z : M => TensorRSSpace r s I z) α).continuousLinearMapAt ℝ b
          (CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S b
            (tangentSpaceModelContinuousLinearEquiv (I := I) b
              (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber
                (I := I) α (Jdx 0) b)))) := by
  classical
  let topologyR := tensor0SBundleTopology (I := I) (M := M) r
  let topologyS1 := tensor0SBundleTopology (I := I) (M := M) (s + 1)
  let topologyRS1 := tensorRSBundleTopology (I := I) (M := M) r (s + 1)
  let fiberRS1 := tensorRSBundleFiber (I := I) (M := M) r (s + 1)
  set Φ : TangentSpace I b →L[ℝ] TensorRSSpace r s I b :=
    tensorRSCovariantDerivative I M r s (leviCivitaConnection (I := I) g)
      (fun z : M => S.toSection z) b with hΦ_def
  rw [DifferentialGeometry.Geometry.Coordinates.Tensor.tensorChartComponentRaw_def]
  unfold DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorTrivProj
  rw [CovariantGradient.covGrad_toSection_apply (I := I) (M := M) g r s S b]
  rw [show (tensorRSCovariantDerivative I M r s (leviCivitaConnection (I := I) g)
        (fun z : M => S.toSection z) b) = Φ from rfl]
  rw [Bundle.Trivialization.continuousLinearMapAt_apply,
    (trivializationAt (TensorRSModel r (s + 1) ℝ E)
        (fun z : M => TensorRSSpace r (s + 1) I z) α).coe_linearMapAt_of_mem
      (R := ℝ) ⟨hb_chart, hb_chart⟩]
  beta_reduce
  rw [Reindexing.covGradBundleEquiv_trivializationAt_eq (I := I) (M := M) r s α hb_chart Φ]
  rw [DifferentialGeometry.Geometry.Coordinates.Tensor.tensorChartComponentProjection_apply,
    Reindexing.covGradModelEquiv_apply (E := E) r s]
  rw [hom_trivializationAt,
    Bundle.Trivialization.continuousLinearMap_apply]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have hsymmL : (trivializationAt E (TangentSpace I) α).symmL ℝ b
      ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (Jdx 0)) =
      DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α (Jdx 0) b := rfl
  rw [hsymmL]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
theorem tensorChartComponentRaw_covGrad
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin (s + 1) → Fin (Module.finrank ℝ E))
    {y : EuclN} (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r (s + 1)
        (CovariantGradient.covGrad (I := I) (M := M) g r s S) α Idx Jdx
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) =
      DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) (Jdx 0)
          (Integration.Measure.Chart.chartPushedRaw I α (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s S α Idx
            (Matrix.vecTail Jdx))) y
        + covDerivLowerOrderTerm (I := I) (M := M) g r s S α (Jdx 0) Idx
            (Matrix.vecTail Jdx) y := by
  classical
  set b : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y) with hb_def
  have hb_chart : b ∈ (chartAt H α).source :=
    Integration.Measure.Chart.symm_toEuclidean_symm_mem_chartAtSource (I := I) (M := M) α hy
  have hy_pre : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
    rw [Integration.Measure.Chart.chartTargetEuclid_eq_preimage_symm (I := I) (M := M)] at hy
    exact hy
  have hphi_b : extChartAt I α b = (toEuclidean (E := E)).symm y := by
    rw [hb_def]; exact (extChartAt I α).right_inv hy_pre
  have hb_int :
      extChartAt I α b ∈ interior ((extChartAt I α).target : Set E) := by
    rw [hphi_b, (isOpen_extChartAt_target (I := I) α).interior_eq]
    exact hy_pre
  have hb_good : b ∈ chartLeviCivitaGoodSet (I := I) α := by
    refine ⟨⟨?_, ?_⟩, hb_int⟩
    · rw [extChartAt_source]; exact hb_chart
    · rw [TangentBundle.trivializationAt_baseSet]; exact hb_chart
  rw [tensorChartComponentRaw_covGrad_at_chart (I := I) (M := M)
    g r s S α b Idx Jdx hb_chart]
  rw [tensorCovDerivAt_eq_chartTensorRSCovariantDerivative (I := I) (M := M)
    g r s S α (Jdx 0) hb_good]
  exact DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovDeriv.covDerivComponent_eq_euclidPartial_add_lowerOrder
    (I := I) (M := M) g r s S α (Jdx 0) Idx (Matrix.vecTail Jdx) hy




end DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.CovariantDerivative

end
