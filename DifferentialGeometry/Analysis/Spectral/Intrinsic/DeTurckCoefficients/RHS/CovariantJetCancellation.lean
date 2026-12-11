module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.TameLipschitz.LieTermChartValue
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.RHS.PathOrderSplitting

@[expose] public section

section


noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Bundle Manifold DifferentialGeometry.Geometry.TensorField ContinuousLinearMap
open scoped Topology Manifold BigOperators ContDiff

namespace DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.RHS.CovariantJetCancellation

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
open DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates
open DifferentialGeometry.Geometry.Metric.Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless]
  [BoundarylessManifold I M]

omit [SigmaCompactSpace M] in
theorem lieSlope_eq_terms
    (g₀ g_bg : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T') δ')
    (s : ℝ) (x : M) (i j : Fin (Module.finrank ℝ E)) :
    lieDeTurckChartSlope (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' g_bg x i j s
        (extChartAt I x x) =
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2
              (deTurckLieCoeffField (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg +
                lieCorrectionZeroField (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)
              (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0
                (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) +
            DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 3 2
              (Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderCoeff (I := I) (M := M) g₀
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)
              (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1
                (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) +
            DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
              (Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieSecondOrderPrincipalCoeff (I := I) g₀
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))
              (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2
                (ccTensor02Symm (I := I) (M := M) g₀ (T - T')))) x
          ![(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i, (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j] := by
  classical
  have hy : extChartAt I x x ∈ interior ((extChartAt I x).target : Set E) :=
    extChartAt_target_subset_interior_of_boundaryless
      (I := I) x (mem_extChartAt_target x)
  have hsplit := lieDeTurckChartSlope_eq_orderSplit (I := I) g₀ T T'
    hδ_lt hδ hδ'_lt hδ' g_bg x i j s hy
  have h0 := lie0_order0_eq (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' g_bg s x i j
  have h1 := lieTerm_firstOrder_value_eq_order1Raw_add_tail (I := I) g₀ g_bg T T'
    hδ_lt hδ hδ'_lt hδ' s x i j
  have h2 := LieCorrection.lieTop_cov_eq_principalSymbolExprRaw_add_tail (I := I) g₀ T T'
    hδ_lt hδ hδ'_lt hδ' (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x i j
  rw [LieCorrection.lieTopTail] at h2
  refine hsplit.trans ?_
  rw [DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.unitModel_add (I := I) g₀ 2, DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.unitModel_add (I := I) g₀ 2,
    add_apply, add_apply]
  linear_combination -h0 - h1 - h2

end DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.RHS.CovariantJetCancellation
end

end

open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Bundle Manifold DifferentialGeometry.Geometry.TensorField ContinuousLinearMap
open scoped Topology Manifold BigOperators ContDiff

namespace DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.RHS.CovariantJetCancellation

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
open DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates
open DifferentialGeometry.Geometry.Metric.Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless]
  [BoundarylessManifold I M]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M]
    [CompactSpace M] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless]
    [BoundarylessManifold I M] in
private theorem tangent_model_pair_eq (x : M) (v w : TangentSpace I x) :
    (fun j => tangentSpaceModelContinuousLinearEquiv (I := I) x (![v, w] j)) =
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x v,
        tangentSpaceModelContinuousLinearEquiv (I := I) x w] := by
  funext j
  fin_cases j <;> rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M]
    [T2Space M] [I.Boundaryless] [BoundarylessManifold I M] in
theorem unitModel_smul_apply
    (g : SmoothRiemannianMetric I M) (c : ℝ) (A : SmoothCcTensor g 0 2)
    (x : M) (v : Fin 2 → E) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g 2 (c • A) x v =
      c * Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g 2 A x v := by
  have hfun : Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g 2 (c • A) x =
      c • Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g 2 A x := by
    simp only [Tensor.CovGrad.UnitModel.unitModel]
    rw [SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul, Pi.smul_apply,
      smul_apply, Tensor0SSpace.toModel_smul]
  rw [hfun, smul_apply, smul_eq_mul]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M]
    [T2Space M] [I.Boundaryless] [BoundarylessManifold I M] in
private theorem jointRS_smul {r q : ℕ} {S : Set ℝ} (c : ℝ)
    (A : ∀ p : M × ℝ, TensorRSSpace r q I p.1)
    (hA : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel r q ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel r q ℝ E)
        (E := fun z : M => TensorRSSpace r q I z) p.1 (A p)) ((Set.univ : Set M) ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel r q ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel r q ℝ E)
        (E := fun z : M => TensorRSSpace r q I z) p.1 (c • A p))
      ((Set.univ : Set M) ×ˢ S) := by
  let _ := tensorRSBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) r q
  intro p₀ hp₀
  rw [Bundle.contMDiffWithinAt_totalSpace_iff]
  refine ⟨contMDiffWithinAt_fst, ?_⟩
  set x₀ := p₀.1 with hx₀
  set e := trivializationAt (TensorRSModel r q ℝ E)
    (fun z : M => TensorRSSpace r q I z) x₀ with he
  have hA' := (Bundle.contMDiffWithinAt_totalSpace_iff (F := TensorRSModel r q ℝ E)
    (E := fun z : M => TensorRSSpace r q I z)).mp (hA p₀ hp₀)
  refine ((contMDiffWithinAt_const (I := I.prod 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ))
    (c := c)).smul hA'.2).congr_of_eventuallyEq ?_ ?_
  · have hbase : ∀ᶠ p : M × ℝ in nhdsWithin p₀ ((Set.univ : Set M) ×ˢ S),
        p.1 ∈ e.baseSet :=
      (continuousWithinAt_fst (s := (Set.univ : Set M) ×ˢ S) (p := p₀))
        (e.open_baseSet.mem_nhds (by rw [he]; exact mem_baseSet_trivializationAt _ _ x₀))
    filter_upwards [hbase] with p hx
    exact (e.linear ℝ hx).map_smul c (A p)
  · exact (e.linear ℝ (by rw [he, ← hx₀]; exact mem_baseSet_trivializationAt _ _ x₀)).map_smul
      c (A p₀)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M]
    [T2Space M] [I.Boundaryless] [BoundarylessManifold I M] in
private theorem hjoint_smul
    (g : SmoothRiemannianMetric I M) (r : ℕ)
    (Φ : ℝ → SmoothCcTensor g r 2) {δ δ' : ℝ} (c : ℝ)
    (hΦ : Parabolic.RicciLinearization.CovariantJetDecomposition.linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g r Φ
      (δ := δ) (δ' := δ')) :
    Parabolic.RicciLinearization.CovariantJetDecomposition.linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g r
      (fun s => c • Φ s) (δ := δ) (δ' := δ') := by
  rw [Parabolic.RicciLinearization.CovariantJetDecomposition.linearizedRicciCovariantJetJointSmoothness] at hΦ ⊢
  have h := jointRS_smul (I := I) (M := M) c
    (fun p : M × ℝ => (Φ p.2).toSection p.1) hΦ
  refine h.congr (fun p _ => ?_)
  refine congrArg (fun t => TotalSpace.mk' (TensorRSModel r 2 ℝ E)
    (E := fun z : M => TensorRSSpace r 2 I z) p.1 t) ?_
  rw [SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul, Pi.smul_apply]

omit [CompactSpace M] [SigmaCompactSpace M]
    [T2Space M] [I.Boundaryless] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem chartLie_symm
    (g g_bg : SmoothRiemannianMetric I M) (x : M)
    (i j : Fin (Module.finrank ℝ E)) (y : E) :
    LieCorrection.chartLieDeTurckComp (I := I) g g_bg x i j y =
      LieCorrection.chartLieDeTurckComp (I := I) g g_bg x j i y := by
  have hA : (∑ k : Fin (Module.finrank ℝ E),
        chartDeTurckVFComp (I := I) g g_bg x k y *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g x i j) y) =
      ∑ k : Fin (Module.finrank ℝ E),
        chartDeTurckVFComp (I := I) g g_bg x k y *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g x j i) y := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    congr 1
    apply congrArg (fun f : E → ℝ => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k f y)
    funext z
    exact DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_symm (I := I) g x i j z
  have hB : (∑ k : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g x k j y *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g g_bg x k) y) =
      ∑ k : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g x j k y *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g g_bg x k) y := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_symm (I := I) g x k j y]
  have hC : (∑ k : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g x i k y *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g g_bg x k) y) =
      ∑ k : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g x k i y *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g g_bg x k) y := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_symm (I := I) g x i k y]
  rw [LieCorrection.chartLieDeTurckComp_def, LieCorrection.chartLieDeTurckComp_def, hA, hB, hC]
  ring

omit [CompactSpace M] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [CompactSpace M] in
private theorem lieSlope_symm
    (g₀ g_bg : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T') δ')
    (x : M) (i j : Fin (Module.finrank ℝ E)) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    lieDeTurckChartSlope (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ'
        g_bg x i j s (extChartAt I x x) =
      lieDeTurckChartSlope (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ'
        g_bg x j i s (extChartAt I x x) := by
  rw [← deriv_metricPerturbationPath_chartLieDeTurckComp_eq_chartSlope (I := I)
      g₀ T T' hδ_lt hδ hδ'_lt hδ' g_bg x i j hs,
    ← deriv_metricPerturbationPath_chartLieDeTurckComp_eq_chartSlope (I := I)
      g₀ T T' hδ_lt hδ hδ'_lt hδ' g_bg x j i hs]
  congr 1
  funext t
  exact chartLie_symm (I := I)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' t) g_bg x i j (extChartAt I x x)

omit [SigmaCompactSpace M] in
theorem lieSum_eq_terms
    (g₀ g_bg : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T') δ')
    (x : M) (v w : TangentSpace I x) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    lieSumSlope (I := I) g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ' x v w s =
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2
              (deTurckLieCoeffField (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg +
                lieCorrectionZeroField (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)
              (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0
                (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) +
            OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 3 2
              (Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderCoeff (I := I) (M := M) g₀
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)
              (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1
                (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) +
            OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
              (Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieSecondOrderPrincipalCoeff (I := I) g₀
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))
              (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2
                (ccTensor02Symm (I := I) (M := M) g₀ (T - T')))) x
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x v,
            tangentSpaceModelContinuousLinearEquiv (I := I) x w] := by
  classical
  let W : SmoothCcTensor g₀ 0 2 :=
    OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2
          (deTurckLieCoeffField (I := I) (M := M) g₀
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg +
            lieCorrectionZeroField (I := I) (M := M) g₀
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0
            (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) +
        OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 3 2
          (Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderCoeff (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1
            (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) +
        OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
          (Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieSecondOrderPrincipalCoeff (I := I) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2
            (ccTensor02Symm (I := I) (M := M) g₀ (T - T')))
  unfold lieSumSlope
  simp only [DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis_repr, DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv_apply]
  change (∑ i : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ E),
      ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr (tangentSpaceModelContinuousLinearEquiv (I := I) x v)) k *
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr (tangentSpaceModelContinuousLinearEquiv (I := I) x w)) i *
        lieDeTurckChartSlope (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ'
          g_bg x i k s (extChartAt I x x)) =
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2 W x
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x v,
        tangentSpaceModelContinuousLinearEquiv (I := I) x w]
  calc
    _ = ∑ i : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr (tangentSpaceModelContinuousLinearEquiv (I := I) x v)) k *
            ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr (tangentSpaceModelContinuousLinearEquiv (I := I) x w)) i *
          lieDeTurckChartSlope (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ'
            g_bg x k i s (extChartAt I x x) := by
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
      rw [lieSlope_symm (I := I) g₀ g_bg T T'
        hδ_lt hδ hδ'_lt hδ' x i k hs]
    _ = ∑ i : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr (tangentSpaceModelContinuousLinearEquiv (I := I) x v)) k *
            ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr (tangentSpaceModelContinuousLinearEquiv (I := I) x w)) i *
          Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2 W x
            ![(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k, (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i] := by
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
      rw [lieSlope_eq_terms (I := I) g₀ g_bg T T'
        hδ_lt hδ hδ'_lt hδ' s x k i]
    _ = _ := Parabolic.RicciLinearization.CovariantJetDecomposition.OperatorField.unitModel_basis_expand_two (I := I) (M := M) g₀ W x
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x v,
        tangentSpaceModelContinuousLinearEquiv (I := I) x w]

def ricciDeTurckRemainderZeroOrderCoefficient
    (g₀ g_bg : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ}
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ}
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T') δ')
    (s : ℝ) : SmoothCcTensor g₀ 2 2 :=
  (-2 : ℝ) • Parabolic.RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder0Coeff (I := I) g₀ T T' hδ hδ' s +
    (deTurckLieCoeffField (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg +
      lieCorrectionZeroField (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)

def ricciDeTurckRemainderFirstOrderCoefficient
    (g₀ g_bg : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ}
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ}
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T') δ')
    (s : ℝ) : SmoothCcTensor g₀ 3 2 :=
  (-2 : ℝ) • Parabolic.RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder1Coeff (I := I) g₀ T T' hδ hδ' s +
    Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderCoeff (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg

omit [SigmaCompactSpace M] in
theorem ricciDeTurckRemainderZeroOrderCoefficient_path_joint
    (g₀ g_bg : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ}
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ}
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T') δ') :
    Parabolic.RicciLinearization.CovariantJetDecomposition.linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ 2
      (fun s => ricciDeTurckRemainderZeroOrderCoefficient (I := I) (M := M) g₀ g_bg T T' hδ hδ' s)
      (δ := δ) (δ' := δ') := by
  have hR := Parabolic.RicciLinearization.ConnectionDifference.Bounds.linearizedRicciConnectionDifferenceOrder0Coeff_jointContMDiffOn_smallPerturbationSet
    (I := I) g₀ T T' hδ hδ'
  have hL := Tensor.CovGrad.RicciDeTurck.deTurckLieCoeffField_metricPerturbationPath_jointSmooth
    (I := I) g₀ T T' hδ hδ' g_bg
  have hC := lieCorrectionZero_path_joint (I := I) g₀ T T' hδ hδ' g_bg
  have hLC := Parabolic.RicciLinearization.CovariantJetDecomposition.linearizedRicciCovariantJetJointSmoothness_add (I := I) (M := M) g₀ 2 _ _ hL hC
  have hR' := hjoint_smul (I := I) (M := M) g₀ 2 _ (-2 : ℝ) hR
  simpa only [ricciDeTurckRemainderZeroOrderCoefficient] using Parabolic.RicciLinearization.CovariantJetDecomposition.linearizedRicciCovariantJetJointSmoothness_add (I := I) (M := M) g₀ 2 _ _ hR' hLC

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem ricciDeTurckRemainderFirstOrderCoefficient_path_joint
    (g₀ g_bg : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ}
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ}
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T') δ') :
    Parabolic.RicciLinearization.CovariantJetDecomposition.linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ 3
      (fun s => ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g₀ g_bg T T' hδ hδ' s)
      (δ := δ) (δ' := δ') := by
  have hR := Parabolic.RicciLinearization.ConnectionDifference.Bounds.linearizedRicciConnectionDifferenceOrder1Coeff_jointContMDiffOn_smallPerturbationSet
    (I := I) g₀ T T' hδ hδ'
  have hL := Tensor.CovGrad.RicciDeTurck.deTurckLieFirstOrderCoeff_metricPerturbationPath_jointSmooth
    (I := I) g₀ T T' hδ hδ' g_bg
  have hR' := hjoint_smul (I := I) (M := M) g₀ 3 _ (-2 : ℝ) hR
  simpa only [ricciDeTurckRemainderFirstOrderCoefficient] using Parabolic.RicciLinearization.CovariantJetDecomposition.linearizedRicciCovariantJetJointSmoothness_add (I := I) (M := M) g₀ 3 _ _ hR' hL

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
theorem ricciDeTurckRemainderFirstOrderCoefficient_sub_eq
    (g : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδT : gFibreOpBound (I := I) (M := M) g
      (MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g T) δ)
    (hδU : gFibreOpBound (I := I) (M := M) g
      (MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g U) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ)
    (s : ℝ) :
    ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g g T 0 hδT hδZ s -
        ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g g U 0 hδU hδZ s =
      (-2 : ℝ) •
          (Parabolic.RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder1Coeff
              (I := I) g T 0 hδT hδZ s -
            Parabolic.RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder1Coeff
              (I := I) g U 0 hδU hδZ s) +
        (Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderCoeff (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hδT hδZ s) g -
          Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderCoeff (I := I) (M := M) g
            (metricPerturbationPath (I := I) g U 0 hδU hδZ s) g) := by
  simp only [ricciDeTurckRemainderFirstOrderCoefficient, smul_sub]
  abel

omit [SigmaCompactSpace M] in
theorem ricciDeTurckRemainderLowOrder_eq_terms
    (g₀ g_bg : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    (hTsymm : ∀ (x : M) (v w : TangentSpace I x),
      MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ T x v w = MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ T x w v)
    (hT'symm : ∀ (x : M) (v w : TangentSpace I x),
      MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ T' x v w = MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ T' x w v)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T') δ')
    (x : M) (v w : TangentSpace I x) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    rhsLowTerm (I := I) g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ' x v w s =
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2
            (ricciDeTurckRemainderZeroOrderCoefficient (I := I) (M := M) g₀ g_bg T T' hδ hδ' s)
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0 (T - T')) +
          OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 3 2
            (ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g₀ g_bg T T' hδ hδ' s)
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 (T - T'))) x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x v,
          tangentSpaceModelContinuousLinearEquiv (I := I) x w] := by
  classical
  have hsubsymm : ∀ (y : M) (u z : TangentSpace I y),
      MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ (T - T') y u z =
        MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ (T - T') y z u := by
    intro y u z
    rw [MetricRealization.Perturbation.ccTensorBilin_sub, MetricRealization.Perturbation.ccTensorBilin_sub, hTsymm y u z, hT'symm y u z]
  have hccTensor02Symm : ccTensor02Symm (I := I) (M := M) g₀ (T - T') = T - T' :=
    DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm_eq_self (I := I) (M := M) g₀ (T - T') hsubsymm
  have hLie := lieSum_eq_terms (I := I) g₀ g_bg T T'
    hδ_lt hδ hδ'_lt hδ' x v w hs
  have hLieSplit := lieSum_eq_split (I := I) g₀ g_bg T T'
    hδ_lt hδ hδ'_lt hδ' x v w s
  have hTop := lieTop_add_swap (I := I) g₀ T T'
    hδ_lt hδ hδ'_lt hδ' x v w s
  rw [hccTensor02Symm] at hLie hTop
  rw [tangent_model_pair_eq] at hTop
  have hLower :
      lieOneSum (I := I) g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ' x v w s +
          lieZeroSum (I := I) g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ' x v w s -
          lieTopTailSwap (I := I) g₀ T T' hδ hδ' x v w s =
        Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2
          (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2
              (deTurckLieCoeffField (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg +
                lieCorrectionZeroField (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)
              (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0 (T - T')) +
            OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 3 2
              (Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderCoeff (I := I) (M := M) g₀
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)
              (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 (T - T'))) x
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x v,
            tangentSpaceModelContinuousLinearEquiv (I := I) x w] := by
    simp only [Parabolic.RicciLinearization.CovariantJetDecomposition.OperatorField.unitModel_add2_apply] at hLie ⊢
    linear_combination hLie - hLieSplit - hTop
  have hR0 :
      Parabolic.RicciLinearization.CovariantJetDecomposition.linearizedRicciOrderZeroBaseCoeff (I := I) g₀ T T' hδ hδ' s +
          (Parabolic.RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder0Coeff (I := I) g₀ T T' hδ hδ' s -
            Parabolic.RicciLinearization.CovariantJetDecomposition.linearizedRicciOrderZeroBaseCoeff (I := I) g₀ T T' hδ hδ' s) =
        Parabolic.RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder0Coeff (I := I) g₀ T T' hδ hδ' s := by
    abel
  have hR1 :
      Parabolic.RicciLinearization.CovariantJetDecomposition.linearizedRicciFirstOrderBaseCoeff (I := I) g₀ T T' hδ hδ' s +
          (Parabolic.RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder1Coeff (I := I) g₀ T T' hδ hδ' s -
            Parabolic.RicciLinearization.CovariantJetDecomposition.linearizedRicciFirstOrderBaseCoeff (I := I) g₀ T T' hδ hδ' s) =
        Parabolic.RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder1Coeff (I := I) g₀ T T' hδ hδ' s := by
    abel
  unfold rhsLowTerm ricciDeTurckRemainderZeroOrderCoefficient ricciDeTurckRemainderFirstOrderCoefficient
  rw [hR0, hR1]
  simp only [OperatorField.Basic.Spectral.operatorFieldApplication_add_left, Parabolic.RicciLinearization.CovariantJetDecomposition.OperatorField.unitModel_add2_apply] at hLower
  simp only [OperatorField.Basic.Spectral.operatorFieldApplication_add_left, OperatorField.Basic.Spectral.operatorFieldApplication_smul_left, Parabolic.RicciLinearization.CovariantJetDecomposition.OperatorField.unitModel_add2_apply,
    unitModel_smul_apply, tangent_model_pair_eq]
  linear_combination hLower

omit [SigmaCompactSpace M] in
theorem ricciDeTurckRemainderSlope_eq_terms
    (g₀ g_bg : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    (hTsymm : ∀ (x : M) (v w : TangentSpace I x),
      MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ T x v w = MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ T x w v)
    (hT'symm : ∀ (x : M) (v w : TangentSpace I x),
      MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ T' x v w = MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ T' x w v)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T') δ')
    (x : M) (v w : TangentSpace I x) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    rhsSumSlope (I := I) g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ' x v w s =
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2
            (ricciDeTurckRemainderZeroOrderCoefficient (I := I) (M := M) g₀ g_bg T T' hδ hδ' s)
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0 (T - T')) +
          OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 3 2
            (ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g₀ g_bg T T' hδ hδ' s)
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 (T - T')) +
          OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
            (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (T - T'))) x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x v,
          tangentSpaceModelContinuousLinearEquiv (I := I) x w] := by
  rw [rhsSlope_eq_split (I := I) g₀ g_bg T T' hTsymm hT'symm
    hδ_lt hδ hδ'_lt hδ' x v w hs]
  rw [ricciDeTurckRemainderLowOrder_eq_terms (I := I) g₀ g_bg T T' hTsymm hT'symm
    hδ_lt hδ hδ'_lt hδ' x v w hs]
  unfold rhsTopTerm
  simp only [Parabolic.RicciLinearization.CovariantJetDecomposition.OperatorField.unitModel_add2_apply, tangent_model_pair_eq]
  ring

end DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.RHS.CovariantJetCancellation
