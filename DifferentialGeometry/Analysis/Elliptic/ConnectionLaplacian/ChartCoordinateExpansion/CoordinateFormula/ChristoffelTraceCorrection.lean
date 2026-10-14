import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.ChartCoordinateExpansion.CoordinateFormula.Decomposition
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.ChartCoordinateExpansion.CoordinateFormula.FrameTraceCorrection
import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovDeriv.SlotCorrectionComponent
import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.ChartPullbackSmoothness.ChartInvGramMatrixPullback
import DifferentialGeometry.Geometry.Curvature.SecondOrderDefect.MetricTraceFrame
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Identities.TensorCommutator
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator


noncomputable section

open Bundle Manifold Set IsManifold ContinuousLinearMap Filter
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Tensor
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
theorem rawConnLap_chartα_minus_invGramPrincipalSum_eq_christoffelTrace
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T₀ : SmoothCcTensor g r s)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α) :
    tensorChartComponentRaw (I := I) (M := M) g r s
        (rawTensorConnLapSmooth (I := I) g r s T₀) α Idx Jdx b -
      chartInvGramPrincipalSum (I := I) (M := M) g r s α T₀ Idx Jdx b =
      - ∑ k : Fin (Module.finrank ℝ E),
          ∑ l : Fin (Module.finrank ℝ E),
            chartInvGramMatrix (I := I) g α b k l *
              tensorChartComponentProjection (E := E) r s Idx Jdx
                ((trivializationAt (TensorRSModel r s ℝ E)
                    (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
                  ((TensorRSNabla.tensorRSCovariantDerivative I M r s
                      (LeviCivita (I := I) g)).toFun
                    (fun z : M => T₀.toSection z) b
                    ((LeviCivita (I := I) g).toFun
                      (fun z : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k z) b
                      (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b)))) := by
  classical
  have hT_total : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun z : M => TensorRSSpace r s I z) y
        ((fun z : M => T₀.toSection z) y)) := T₀.toSection.contMDiff
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hb
  set proj : TensorRSSpace r s I b →L[ℝ] ℝ :=
    (tensorChartComponentProjection (E := E) r s Idx Jdx).comp
      ((trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b)
    with hproj_def
  have hproj_apply : ∀ D : TensorRSSpace r s I b,
      proj D =
        tensorChartComponentProjection (E := E) r s Idx Jdx
          ((trivializationAt (TensorRSModel r s ℝ E)
              (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b D) := by
    intro D; rw [hproj_def, ContinuousLinearMap.comp_apply]
  set Ψ : TangentSpace I b →L[ℝ] TangentSpace I b →L[ℝ] TensorRSSpace r s I b :=
    tensorHessianBilinAt (I := I) g r s (fun z : M => T₀.toSection z) hT_total b
    with hΨ_def
  set B : Fin (Module.finrank ℝ E) → TangentSpace I b :=
    fun i => smoothOrthoFrame (I := I) g b i b with hB_def
  have hB_orthonormal : ∀ i j : Fin (Module.finrank ℝ E),
      g.inner b (B i) (B j) = if i = j then (1 : ℝ) else 0 :=
    fun i j => smoothOrthoFrame_orthonormal_at_center (I := I) g b i j
  have hChartBasis_mdiff : ∀ k : Fin (Module.finrank ℝ E),
      MDifferentiableAt I (I.prod 𝓘(ℝ, E))
        (fun z : M => TotalSpace.mk' E (E := fun w : M => TangentSpace I w) z
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k z)) b :=
    fun k => ((DifferentialGeometry.Tensor.Coordinates.chartBasisVec_contMDiffOn (I := I) α k).contMDiffAt
      ((trivializationAt E (TangentSpace I) α).open_baseSet.mem_nhds
        hb_base)).mdifferentiableAt (by simp)
  have hLHS_trace :
      tensorChartComponentRaw (I := I) (M := M) g r s
          (rawTensorConnLapSmooth (I := I) g r s T₀) α Idx Jdx b =
        proj (∑ i : Fin (Module.finrank ℝ E), Ψ (B i) (B i)) := by
    rw [tensorChartComponentRaw_def, tensorTrivProj, rawTensorConnLapSmooth_toSection_apply]
    rw [rawTensorConnLap_eq_frame_trace (I := I) g r s
      (fun z : M => T₀.toSection z) hT_total b B hB_orthonormal]
    rw [← hΨ_def, hproj_apply]
  have hTrace_fibre :
      (∑ i : Fin (Module.finrank ℝ E), Ψ (B i) (B i)) =
        ∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramMatrix (I := I) g α b k l •
            Ψ (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k b)
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b) :=
    orthonormal_basis_bilin_trace_chartα (I := I) (A := TensorRSSpace r s I b)
      g α hb_base Ψ B hB_orthonormal
  have hTrace_chartα :
      proj (∑ i : Fin (Module.finrank ℝ E), Ψ (B i) (B i)) =
        ∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramMatrix (I := I) g α b k l *
            proj (Ψ (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k b)
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b)) := by
    rw [hTrace_fibre, map_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [map_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [map_smul, smul_eq_mul]
  have hProjΨ_chartBasis : ∀ k l : Fin (Module.finrank ℝ E),
      proj (Ψ (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k b) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b)) =
          tensorChartComponentProjection (E := E) r s Idx Jdx
            ((trivializationAt (TensorRSModel r s ℝ E)
                (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
              ((TensorRSNabla.tensorRSCovariantDerivative I M r s
                  (LeviCivita (I := I) g)).toFun
                (covApply (TensorRSNabla.tensorRSCovariantDerivative I M r s
                  (LeviCivita (I := I) g)) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k)
                  (fun z : M => T₀.toSection z)) b
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b))) -
        tensorChartComponentProjection (E := E) r s Idx Jdx
          ((trivializationAt (TensorRSModel r s ℝ E)
              (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
            ((TensorRSNabla.tensorRSCovariantDerivative I M r s
                (LeviCivita (I := I) g)).toFun
              (fun z : M => T₀.toSection z) b
              ((LeviCivita (I := I) g).toFun
                (fun z : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k z) b
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b)))) := by
    intro k l
    rw [hΨ_def, tensorHessianBilinAt_apply (I := I) g r s
      (fun z : M => T₀.toSection z) hT_total (hChartBasis_mdiff k) (hChartBasis_mdiff l)]
    rw [hproj_apply, ContinuousLinearMap.map_sub, ContinuousLinearMap.map_sub]
  set A : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun k l =>
      chartInvGramMatrix (I := I) g α b k l *
        tensorChartComponentProjection (E := E) r s Idx Jdx
          ((trivializationAt (TensorRSModel r s ℝ E)
              (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
            ((TensorRSNabla.tensorRSCovariantDerivative I M r s
                (LeviCivita (I := I) g)).toFun
              (covApply (TensorRSNabla.tensorRSCovariantDerivative I M r s
                (LeviCivita (I := I) g)) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k)
                (fun z : M => T₀.toSection z)) b
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b)))
    with hA_def
  set C : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun k l =>
      chartInvGramMatrix (I := I) g α b k l *
        tensorChartComponentProjection (E := E) r s Idx Jdx
          ((trivializationAt (TensorRSModel r s ℝ E)
              (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
            ((TensorRSNabla.tensorRSCovariantDerivative I M r s
                (LeviCivita (I := I) g)).toFun
              (fun z : M => T₀.toSection z) b
              ((LeviCivita (I := I) g).toFun
                (fun z : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k z) b
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b))))
    with hC_def
  have hProjΨ_split : ∀ k l : Fin (Module.finrank ℝ E),
      chartInvGramMatrix (I := I) g α b k l *
          proj (Ψ (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k b)
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b)) =
        A k l - C k l := by
    intro k l
    rw [hProjΨ_chartBasis k l, hA_def, hC_def, mul_sub]
  rw [hLHS_trace, hTrace_chartα]
  rw [Finset.sum_congr rfl (fun k (_ : k ∈ Finset.univ) =>
    Finset.sum_congr rfl (fun l (_ : l ∈ Finset.univ) => hProjΨ_split k l))]
  have hPrincipal :
      (∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E), A k l) =
        chartInvGramPrincipalSum (I := I) (M := M) g r s α T₀ Idx Jdx b := by
    rw [chartInvGramPrincipalSum, hA_def]
  have hSplit :
      (∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E), (A k l - C k l)) =
        (∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E), A k l) -
          ∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E), C k l := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.sum_sub_distrib]
  rw [hSplit, hPrincipal]
  rw [sub_right_comm, sub_self, zero_sub]

private noncomputable def wTraceCoordPullback
    (g : SmoothRiemannianMetric I M) (α : M) (m : Fin (Module.finrank ℝ E)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  fun y =>
    ∑ k : Fin (Module.finrank ℝ E),
      ∑ l : Fin (Module.finrank ℝ E),
        chartInvGramEuclid (I := I) g α k l y *
          chartChristoffelEuclid (I := I) g α l k m y

omit [CompactSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma wTraceCoordPullback_contDiffOn
    (g : SmoothRiemannianMetric I M) (α : M) (m : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (wTraceCoordPullback (I := I) (M := M) g α m)
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  classical
  refine ContDiffOn.sum (fun k _ => ?_)
  refine ContDiffOn.sum (fun l _ => ?_)
  exact (chartInvGramEuclid_contDiffOn (I := I) g α k l).mul
    (chartChristoffelEuclid_contDiffOn (I := I) g α l k m)

private lemma christoffelTrace_regroup_weighted_sum
    {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    (G : ι → κ → ℝ) (C : ι → κ → μ → ℝ) (U : μ → ℝ) :
    (∑ k, ∑ l, G k l * ∑ m, C k l m * U m) =
      ∑ m, (∑ k, ∑ l, G k l * C k l m) * U m := by
  have hExpand : (∑ k, ∑ l, G k l * ∑ m, C k l m * U m) =
      ∑ k, ∑ l, ∑ m, G k l * C k l m * U m := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun m _ => (mul_assoc _ _ _).symm)
  have hReorder : (∑ k, ∑ l, ∑ m, G k l * C k l m * U m) =
      ∑ m, (∑ k, ∑ l, G k l * C k l m) * U m := by
    rw [Finset.sum_congr rfl (fun k (_ : k ∈ Finset.univ) =>
      Finset.sum_comm (f := fun l m => G k l * C k l m * U m))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.sum_mul]
  exact hExpand.trans hReorder

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma christoffelTrace_proj_eq_wCoord_sum
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T₀ : SmoothCcTensor g r s)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α) :
    (∑ k : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramMatrix (I := I) g α b k l *
            tensorChartComponentProjection (E := E) r s Idx Jdx
              ((trivializationAt (TensorRSModel r s ℝ E)
                  (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
                ((TensorRSNabla.tensorRSCovariantDerivative I M r s
                    (LeviCivita (I := I) g)).toFun
                  (fun z : M => T₀.toSection z) b
                  ((LeviCivita (I := I) g).toFun
                    (fun z : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k z) b
                    (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b))))) =
      ∑ m : Fin (Module.finrank ℝ E),
        wTraceCoordPullback (I := I) (M := M) g α m
            ((toEuclidean (E := E)) ((extChartAt I α) b)) *
          tensorChartComponentProjection (E := E) r s Idx Jdx
            ((trivializationAt (TensorRSModel r s ℝ E)
                (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
              ((TensorRSNabla.tensorRSCovariantDerivative I M r s
                  (LeviCivita (I := I) g)).toFun
                (fun z : M => T₀.toSection z) b
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m b))) := by
  classical
  let y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (toEuclidean (E := E)) ((extChartAt I α) b)
  have hb_source : b ∈ (extChartAt I α).source :=
    chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hb
  have hsymm_te : (toEuclidean (E := E)).symm y = (extChartAt I α) b :=
    (toEuclidean (E := E)).symm_apply_apply _
  have hleft_inv : (extChartAt I α).symm ((extChartAt I α) b) = b :=
    (extChartAt I α).left_inv hb_source
  let L : TensorRSSpace r s I b →L[ℝ] ℝ :=
    (tensorChartComponentProjection (E := E) r s Idx Jdx).comp
      ((trivializationAt (TensorRSModel r s ℝ E)
          (fun z : M => TensorRSSpace r s I z) α).continuousLinearMapAt ℝ b)
  let Lcov : TangentSpace I b →L[ℝ] TensorRSSpace r s I b :=
    (TensorRSNabla.tensorRSCovariantDerivative I M r s
        (LeviCivita (I := I) g)).toFun
      (fun z : M => T₀.toSection z) b
  let G : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun k l => chartInvGramMatrix (I := I) g α b k l
  let C : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
      Fin (Module.finrank ℝ E) → ℝ :=
    fun k l m => chartChristoffel (I := I) g α l k m ((extChartAt I α) b)
  let U : Fin (Module.finrank ℝ E) → ℝ :=
    fun m => L (Lcov (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m b))
  have hChristEval : ∀ k l m : Fin (Module.finrank ℝ E),
      chartChristoffelEuclid (I := I) g α l k m y = C k l m := by
    intro k l m
    rw [chartChristoffelEuclid_def, hsymm_te]
  have hInvGramEval : ∀ k l : Fin (Module.finrank ℝ E),
      chartInvGramEuclid (I := I) g α k l y = G k l := by
    intro k l
    rw [chartInvGramEuclid_def, chartInvGramOnE_def, hsymm_te, hleft_inv]
  have hSummand : ∀ k l : Fin (Module.finrank ℝ E),
      L (Lcov ((LeviCivita (I := I) g).toFun
            (fun z : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k z) b
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b))) =
        ∑ m : Fin (Module.finrank ℝ E), C k l m * U m := by
    intro k l
    rw [LeviCivita_chartBasisVec_alpha_basis_apply (I := I) (M := M) g α l k hb]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Lcov.map_smul, L.map_smul, smul_eq_mul]
  have hExpand :
      (∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        G k l * L (Lcov ((LeviCivita (I := I) g).toFun
          (fun z : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k z) b
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b)))) =
      ∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        G k l * ∑ m : Fin (Module.finrank ℝ E), C k l m * U m :=
    Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ =>
      congrArg (fun z : ℝ => G k l * z) (hSummand k l)))
  have hCoeff : ∀ m : Fin (Module.finrank ℝ E),
      (∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        G k l * C k l m) = wTraceCoordPullback (I := I) (M := M) g α m y := by
    intro m
    unfold wTraceCoordPullback
    refine Finset.sum_congr rfl (fun k _ => ?_)
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [hInvGramEval k l, hChristEval k l m]
  have hCollect :
      (∑ m : Fin (Module.finrank ℝ E),
        (∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
          G k l * C k l m) * U m) =
      ∑ m : Fin (Module.finrank ℝ E),
        wTraceCoordPullback (I := I) (M := M) g α m y * U m :=
    Finset.sum_congr rfl (fun m _ => congrArg (fun z : ℝ => z * U m) (hCoeff m))
  exact hExpand.trans ((christoffelTrace_regroup_weighted_sum G C U).trans hCollect)

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma chartα_proj_covRS_chartBasis_eq_euclidPartial_plus_lower
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T₀ : SmoothCcTensor g r s)
    (m : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α) :
    tensorChartComponentProjection (E := E) r s Idx Jdx
        ((trivializationAt (TensorRSModel r s ℝ E)
            (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
          ((TensorRSNabla.tensorRSCovariantDerivative I M r s
              (LeviCivita (I := I) g)).toFun
            (fun z : M => T₀.toSection z) b
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m b))) =
      euclidPartial (E := E) m
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α
            (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α Idx Jdx))
          ((toEuclidean (E := E)) ((extChartAt I α) b)) +
        covDerivLowerOrderTerm (I := I) (M := M) g r s T₀ α m Idx Jdx
          ((toEuclidean (E := E)) ((extChartAt I α) b)) := by
  classical
  set y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (toEuclidean (E := E)) ((extChartAt I α) b) with hy_def
  have hb_source : b ∈ (extChartAt I α).source :=
    chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hb
  have hb_target : (extChartAt I α) b ∈ (extChartAt I α).target :=
    (extChartAt I α).map_source hb_source
  have hy_mem : y ∈ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M)
    α :=
    ⟨(extChartAt I α) b, hb_target, rfl⟩
  have hsymm_te : (toEuclidean (E := E)).symm y = (extChartAt I α) b := by
    rw [hy_def]; exact (toEuclidean (E := E)).symm_apply_apply _
  have hleft_inv : (extChartAt I α).symm ((extChartAt I α) b) = b :=
    (extChartAt I α).left_inv hb_source
  have hb_eq : (extChartAt I α).symm ((toEuclidean (E := E)).symm y) = b := by
    rw [hsymm_te, hleft_inv]
  have hLHS_eq :
      (TensorRSNabla.tensorRSCovariantDerivative I M r s
          (LeviCivita (I := I) g)).toFun
        (fun z : M => T₀.toSection z) b
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m b) =
      chartTensorRSCovariantDerivative (I := I) r s g α T₀.toSection
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m) b := by
    have htdef := tensorCovDerivAt_def (I := I) (M := M) g r s T₀ b
      (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m b)
    have hagree := tensorCovDerivAt_eq_chartTensorRSCovariantDerivative
      (I := I) (M := M) g r s T₀ α m hb
    exact htdef.symm.trans hagree
  rw [hLHS_eq]
  have hB1 := covDerivComponent_eq_euclidPartial_add_lowerOrder
    (I := I) (M := M) g r s T₀ α m Idx Jdx hy_mem
  rw [hb_eq] at hB1
  rw [hB1]

private noncomputable def christoffelTracePrincipalCoeff
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (I' : Fin r → Fin (Module.finrank ℝ E))
    (J' : Fin s → Fin (Module.finrank ℝ E))
    (m : Fin (Module.finrank ℝ E)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  fun y =>
    (if I' = Idx ∧ J' = Jdx then (1 : ℝ) else 0) *
      (- wTraceCoordPullback (I := I) (M := M) g α m y)

omit [BoundarylessManifold I M] in
omit [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma christoffelTracePrincipalCoeff_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (I' : Fin r → Fin (Module.finrank ℝ E))
    (J' : Fin s → Fin (Module.finrank ℝ E))
    (m : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (christoffelTracePrincipalCoeff (I := I) (M := M) g r s α Idx Jdx I' J' m)
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  classical
  unfold christoffelTracePrincipalCoeff
  exact contDiffOn_const.mul (wTraceCoordPullback_contDiffOn (I := I) (M := M) g α m).neg

private noncomputable def christoffelTraceZerothCoeff
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (I' : Fin r → Fin (Module.finrank ℝ E))
    (J' : Fin s → Fin (Module.finrank ℝ E)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  fun y =>
    ∑ m : Fin (Module.finrank ℝ E),
      (- wTraceCoordPullback (I := I) (M := M) g α m y) *
        covDerivLowerOrderCoeff (I := I) (M := M) g r s α m Idx I' Jdx J' y

omit [BoundarylessManifold I M] in
omit [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma christoffelTraceZerothCoeff_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (I' : Fin r → Fin (Module.finrank ℝ E))
    (J' : Fin s → Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (christoffelTraceZerothCoeff (I := I) (M := M) g r s α Idx Jdx I' J')
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  classical
  unfold christoffelTraceZerothCoeff
  refine ContDiffOn.sum (fun m _ => ?_)
  exact (wTraceCoordPullback_contDiffOn (I := I) (M := M) g α m).neg.mul
    (covDerivLowerOrderCoeff_contDiffOn (I := I) (M := M) g r s α m Idx I' Jdx J')

private lemma christoffelTrace_neg_weighted_sum_add
    {κ : Type*} [Fintype κ] (w p q : κ → ℝ) :
    (- ∑ m, w m * (p m + q m)) =
      (∑ m, (- w m) * p m) + ∑ m, (- w m) * q m := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [← neg_mul, mul_add]

private lemma christoffelTrace_diagonal_weighted_sum
    {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq ι] [DecidableEq κ]
    (i₀ : ι) (j₀ : κ) (w : μ → ℝ) (p : ι → κ → μ → ℝ) :
    (∑ m, w m * p i₀ j₀ m) =
      ∑ i, ∑ j, ∑ m,
        ((if i = i₀ ∧ j = j₀ then (1 : ℝ) else 0) * w m) * p i j m := by
  classical
  rw [Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_single j₀]
    · refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [ite_eq_left (show i₀ = i₀ ∧ j₀ = j₀ from ⟨rfl, rfl⟩), one_mul]
    · intro j _ hj
      refine Finset.sum_eq_zero (fun m _ => ?_)
      rw [ite_eq_right (show ¬ (i₀ = i₀ ∧ j = j₀) from fun h => hj h.2),
        zero_mul, zero_mul]
    · intro hj
      exact absurd (Finset.mem_univ _) hj
  · intro i _ hi
    refine Finset.sum_eq_zero (fun j _ => ?_)
    refine Finset.sum_eq_zero (fun m _ => ?_)
    rw [ite_eq_right (show ¬ (i = i₀ ∧ j = j₀) from fun h => hi h.1),
      zero_mul, zero_mul]
  · intro hi
    exact absurd (Finset.mem_univ _) hi

private lemma christoffelTrace_weighted_component_sum
    {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    (w : μ → ℝ) (c : μ → ι → κ → ℝ) (u : ι → κ → ℝ) :
    (∑ m, w m * ∑ i, ∑ j, c m i j * u i j) =
      ∑ i, ∑ j, (∑ m, w m * c m i j) * u i j := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun m _ => (mul_assoc _ _ _).symm)

private lemma christoffelTrace_linear_correction
    {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq ι] [DecidableEq κ]
    (i₀ : ι) (j₀ : κ) (w v q : μ → ℝ)
    (p : ι → κ → μ → ℝ) (c : μ → ι → κ → ℝ) (u : ι → κ → ℝ)
    (hv : ∀ m, v m = p i₀ j₀ m + q m)
    (hq : ∀ m, q m = ∑ i, ∑ j, c m i j * u i j) :
    (- ∑ m, w m * v m) =
      (∑ i, ∑ j, ∑ m,
        ((if i = i₀ ∧ j = j₀ then (1 : ℝ) else 0) * (- w m)) * p i j m) +
      ∑ i, ∑ j, (∑ m, (- w m) * c m i j) * u i j := by
  have hV : (∑ m, w m * v m) = ∑ m, w m * (p i₀ j₀ m + q m) :=
    Finset.sum_congr rfl (fun m _ => congrArg (fun z : ℝ => w m * z) (hv m))
  have hQ : (∑ m, (- w m) * q m) =
      ∑ i, ∑ j, (∑ m, (- w m) * c m i j) * u i j :=
    (Finset.sum_congr rfl (fun m _ =>
      congrArg (fun z : ℝ => (- w m) * z) (hq m))).trans
        (christoffelTrace_weighted_component_sum (fun m => - w m) c u)
  exact (congrArg Neg.neg hV).trans
    ((christoffelTrace_neg_weighted_sum_add w (p i₀ j₀) q).trans
      (congrArg₂ (fun x z : ℝ => x + z)
        (christoffelTrace_diagonal_weighted_sum i₀ j₀ (fun m => - w m) p) hQ))

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem christoffelTrace_correction_eq_T₀_linear
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    ∃ (B_1 : (Fin r → Fin (Module.finrank ℝ E)) →
              (Fin s → Fin (Module.finrank ℝ E)) →
              Fin (Module.finrank ℝ E) →
              EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ),
    ∃ (B_0 : (Fin r → Fin (Module.finrank ℝ E)) →
              (Fin s → Fin (Module.finrank ℝ E)) →
              EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ),
      (∀ I' J' m, ContDiffOn ℝ ∞ (B_1 I' J' m)
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)) ∧
      (∀ I' J', ContDiffOn ℝ ∞ (B_0 I' J')
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)) ∧
      ∀ (T₀ : SmoothCcTensor g r s),
        ∀ {b : M}, b ∈ chartLeviCivitaGoodSet (I := I) α →
          (- ∑ k : Fin (Module.finrank ℝ E),
              ∑ l : Fin (Module.finrank ℝ E),
                chartInvGramMatrix (I := I) g α b k l *
                  tensorChartComponentProjection (E := E) r s Idx Jdx
                    ((trivializationAt (TensorRSModel r s ℝ E)
                        (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
                      ((TensorRSNabla.tensorRSCovariantDerivative I M r s
                          (LeviCivita (I := I) g)).toFun
                        (fun z : M => T₀.toSection z) b
                        ((LeviCivita (I := I) g).toFun
                          (fun z : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k z) b
                          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b))))) =
            (∑ I' : Fin r → Fin (Module.finrank ℝ E),
              ∑ J' : Fin s → Fin (Module.finrank ℝ E),
              ∑ m,
              B_1 I' J' m ((toEuclidean (E := E)) ((extChartAt I α) b)) *
                euclidPartial (E := E) m
                  (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α
                    (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J'))
                  ((toEuclidean (E := E)) ((extChartAt I α) b))) +
            (∑ I' : Fin r → Fin (Module.finrank ℝ E),
              ∑ J' : Fin s → Fin (Module.finrank ℝ E),
              B_0 I' J' ((toEuclidean (E := E)) ((extChartAt I α) b)) *
                DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')
                  ((toEuclidean (E := E)) ((extChartAt I α) b))) := by
  classical
  refine ⟨christoffelTracePrincipalCoeff (I := I) (M := M) g r s α Idx Jdx,
          christoffelTraceZerothCoeff (I := I) (M := M) g r s α Idx Jdx,
          ?_, ?_, ?_⟩
  · intro I' J' m
    exact christoffelTracePrincipalCoeff_contDiffOn (I := I) (M := M) g r s α Idx Jdx I' J' m
  · intro I' J'
    exact christoffelTraceZerothCoeff_contDiffOn (I := I) (M := M) g r s α Idx Jdx I' J'
  · intro T₀ b hb
    let y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
      (toEuclidean (E := E)) ((extChartAt I α) b)
    have hb_source : b ∈ (extChartAt I α).source :=
      chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hb
    have hb_target : (extChartAt I α) b ∈ (extChartAt I α).target :=
      (extChartAt I α).map_source hb_source
    have hy_mem : y ∈ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α := ⟨(extChartAt I α) b, hb_target, rfl⟩
    let w : Fin (Module.finrank ℝ E) → ℝ :=
      fun m => wTraceCoordPullback (I := I) (M := M) g α m y
    let u : (Fin r → Fin (Module.finrank ℝ E)) →
        (Fin s → Fin (Module.finrank ℝ E)) → ℝ :=
      fun I' J' => DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α
        (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J') y
    let p : (Fin r → Fin (Module.finrank ℝ E)) →
        (Fin s → Fin (Module.finrank ℝ E)) → Fin (Module.finrank ℝ E) → ℝ :=
      fun I' J' m => euclidPartial (E := E) m
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α
          (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')) y
    let c : Fin (Module.finrank ℝ E) →
        (Fin r → Fin (Module.finrank ℝ E)) →
        (Fin s → Fin (Module.finrank ℝ E)) → ℝ :=
      fun m I' J' => covDerivLowerOrderCoeff (I := I) (M := M)
        g r s α m Idx I' Jdx J' y
    let v : Fin (Module.finrank ℝ E) → ℝ :=
      fun m => tensorChartComponentProjection (E := E) r s Idx Jdx
        ((trivializationAt (TensorRSModel r s ℝ E)
            (fun z : M => TensorRSSpace r s I z) α).continuousLinearMapAt ℝ b
          ((TensorRSNabla.tensorRSCovariantDerivative I M r s
              (LeviCivita (I := I) g)).toFun
            (fun z : M => T₀.toSection z) b
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m b)))
    let q : Fin (Module.finrank ℝ E) → ℝ :=
      fun m => covDerivLowerOrderTerm (I := I) (M := M) g r s T₀ α m Idx Jdx y
    have hCov : ∀ m, v m = p Idx Jdx m + q m :=
      fun m => chartα_proj_covRS_chartBasis_eq_euclidPartial_plus_lower
        (I := I) (M := M) g r s α T₀ m Idx Jdx hb
    have hLower : ∀ m,
        q m = ∑ I' : Fin r → Fin (Module.finrank ℝ E),
          ∑ J' : Fin s → Fin (Module.finrank ℝ E), c m I' J' * u I' J' := by
      intro m
      dsimp only [q]
      rw [covDerivComponent_lowerOrder_eq_linearCombination
        (I := I) (M := M) g r s T₀ α m Idx Jdx y]
      rw [← Finset.sum_product']
      refine Finset.sum_congr rfl (fun a _ => ?_)
      exact congrArg (fun z : ℝ => c m a.1 a.2 * z)
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw_apply_of_mem
          (I := I) (M := M) α
          (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α a.1 a.2) hy_mem).symm
    exact (congrArg Neg.neg
      (christoffelTrace_proj_eq_wCoord_sum (I := I) (M := M) g r s α T₀ Idx Jdx hb)).trans
        (christoffelTrace_linear_correction Idx Jdx w v q p c u hCov hLower)

end Elliptic
end Analysis
end DifferentialGeometry

end
