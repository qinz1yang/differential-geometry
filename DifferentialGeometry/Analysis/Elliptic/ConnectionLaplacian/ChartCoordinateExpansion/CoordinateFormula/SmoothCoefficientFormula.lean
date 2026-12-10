module

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative
public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.ChartCoordinateExpansion.CoordinateFormula.FrameTraceCorrection
public import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.ChartPullbackSmoothness.ChartFrameCoordMatrixPullback
public import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.ChartPullbackSmoothness.ChartInvGramMatrixPullback
public import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.SecondCovDerivExpansion.SecondCovDerivChartProjEuclidGlobal
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Bounds.CovariantTwoTensor.FrameExpansion
public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.ChartCoordinateExpansion.CoordinateFormula.Decomposition
public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.ChartCoordinateExpansion.LocalizedFrame.CovariantDerivative
public import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovDeriv.ComponentSecondFormula

@[expose] public section

section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold Set IsManifold ContinuousLinearMap Filter NormedSpace
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Coordinates.Tensor.Components

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

private theorem chartLeibnizRemainder_sum_cancel
    {n : ℕ}
    (A : Fin n → Fin n → ℝ)
    (B : Fin n → Fin n → Fin n → ℝ)
    (C : Fin n → Fin n → ℝ)
    (D : Fin n → ℝ)
    (F : Fin n → Fin n → ℝ)
    (G : Fin n → Fin n → ℝ)
    (hF : ∀ i l, F i l = (∑ k, A i k * C k l) + ∑ k, B i l k * D k)
    (hG : ∀ k l, ∑ i, A i l * A i k = G k l) :
    (∑ i, ∑ l, A i l * F i l) - (∑ k, ∑ l, G k l * C k l) =
      ∑ i, ∑ l, ∑ k, A i l * B i l k * D k := by
  have hPrincipal :
      (∑ i, ∑ l, ∑ k, A i l * A i k * C k l) =
        ∑ k, ∑ l, G k l * C k l := by
    calc
      _ = ∑ i, ∑ k, ∑ l, A i l * A i k * C k l := by
        refine Finset.sum_congr rfl ?_
        intro i _
        exact Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ l, A i l * A i k * C k l := Finset.sum_comm
      _ = ∑ k, ∑ l, ∑ i, A i l * A i k * C k l := by
        refine Finset.sum_congr rfl ?_
        intro k _
        exact Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl ?_
        intro k _
        refine Finset.sum_congr rfl ?_
        intro l _
        rw [← Finset.sum_mul, hG k l]
  have hFrame :
      (∑ i, ∑ l, A i l * F i l) =
        (∑ i, ∑ l, ∑ k, A i l * A i k * C k l) +
          ∑ i, ∑ l, ∑ k, A i l * B i l k * D k := by
    simp_rw [hF, mul_add, Finset.mul_sum, ← mul_assoc, Finset.sum_add_distrib]
  rw [hFrame, hPrincipal]
  exact add_sub_cancel_left _ _

omit [I.Boundaryless] in
omit [BoundarylessManifold I M] in
theorem chartLeibnizRemainder_eq_firstDerivOnly
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T₀ : SmoothCcTensor g r s)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {b : M}
    (hb : b ∈ tsupport (fun x : M =>
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
      chartLeviCivitaGoodSet (I := I) α) :
    chartLeibnizRemainder (I := I) (M := M) g r s α T₀ Idx Jdx b =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Geometry.Coordinates.chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i l b *
              (mvfderiv (I := I) (fun z : M =>
                  DifferentialGeometry.Geometry.Coordinates.chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M)
                    g α i k z) b
                  (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α l b)) *
              tensorChartComponentProjection (E := E) r s Idx Jdx
                ((trivializationAt (TensorRSModel r s ℝ E)
                    (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt
                  ℝ b
                  (covApply (TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
                    (leviCivitaConnection (I := I) g))
                    (fun z : M => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k z)
                    (fun z : M => T₀.toSection z) b)) := by
  classical
  let cov_RS := TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
    (leviCivitaConnection (I := I) g)
  let triv := trivializationAt (TensorRSModel r s ℝ E)
    (fun y : M => TensorRSSpace r s I y) α
  let proj : TensorRSSpace r s I b →L[ℝ] ℝ :=
    (tensorChartComponentProjection (E := E) r s Idx Jdx).comp
      (triv.continuousLinearMapAt ℝ b)
  let W := fun (k : Fin (Module.finrank ℝ E)) (z : M) =>
    DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k z
  let U := fun k => covApply cov_RS (W k) (fun z : M => T₀.toSection z)
  let A := fun (i k : Fin (Module.finrank ℝ E)) =>
    DifferentialGeometry.Geometry.Coordinates.chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i k b
  let B := fun (i l k : Fin (Module.finrank ℝ E)) =>
    mvfderiv (I := I) (fun z : M =>
      DifferentialGeometry.Geometry.Coordinates.chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i k z)
      b (W l b)
  let C := fun (k l : Fin (Module.finrank ℝ E)) =>
    proj (cov_RS.toFun (U k) b (W l b))
  let D := fun (k : Fin (Module.finrank ℝ E)) => proj (U k b)
  let F := fun (i l : Fin (Module.finrank ℝ E)) =>
    proj (cov_RS.toFun
      (covApply cov_RS
        (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun
        (fun z : M => T₀.toSection z)) b (W l b))
  let G := fun (k l : Fin (Module.finrank ℝ E)) =>
    chartInvGramMatrix (I := I) g α b k l
  have hproj_smul (c : ℝ) (v : TensorRSSpace r s I b) :
      proj (c • v) = c * proj v := by
    simpa only [smul_eq_mul] using proj.map_smul c v
  have hF (i l : Fin (Module.finrank ℝ E)) :
      F i l = (∑ k, A i k * C k l) + ∑ k, B i l k * D k := by
    dsimp only [F, A, B, C, D, U, W]
    have h := congrArg proj (cov_RS_covApply_frameVec_eq_coord_expansion
      (I := I) (M := M) g r s α T₀ (i := i) (b := b) hb.2 l)
    simpa only [map_add, map_sum, hproj_smul] using h
  have hG (k l : Fin (Module.finrank ℝ E)) :
      ∑ i, A i l * A i k = G k l := by
    dsimp only [A, G]
    have h := DifferentialGeometry.Geometry.Coordinates.chartFrameNormGlobalSmoothCoordMatrix_orthonormality
      (I := I) (M := M) g α (b := b) hb.1 hb.2 k l
    rw [← h]
    refine Finset.sum_congr rfl ?_
    intro i _
    exact mul_comm _ _
  unfold chartLeibnizRemainder chartFrameCoordMatrixWeightedDoubleSum
    chartInvGramPrincipalSum
  change (∑ i, ∑ l, A i l * F i l) - (∑ k, ∑ l, G k l * C k l) =
    ∑ i, ∑ l, ∑ k, A i l * B i l k * D k
  exact chartLeibnizRemainder_sum_cancel A B C D F G hF hG

end Elliptic
end Analysis
end DifferentialGeometry

end
end

section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set IsManifold ContinuousLinearMap Filter NormedSpace
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Coordinates.Tensor.Components
open DifferentialGeometry.Geometry.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] [I.Boundaryless] in
private lemma tensorChartComponentProjection_covApply_eq_covDerivComponentEuclid
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T₀ : SmoothCcTensor g r s) (k : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {b : M} (hb_good : b ∈ chartLeviCivitaGoodSet (I := I) α) :
    tensorChartComponentProjection (E := E) r s Idx Jdx
        ((trivializationAt (TensorRSModel r s ℝ E)
            (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
          (covApply (TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
              (leviCivitaConnection (I := I) g))
            (fun z : M => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k z)
            (fun z : M => T₀.toSection z) b)) =
      TensorRegularity.CovDeriv.covDerivComponentEuclid (I := I) (M := M) g r s α T₀ k Idx Jdx
        ((toEuclidean (E := E)) ((extChartAt I α) b)) := by
  let : CovariantDerivative.ContMDiffCovariantDerivative
      (leviCivitaConnection (I := I) g) ∞ := leviCivitaConnection_contMDiffCovariantDerivative (I := I) g
  classical
  have hb_source : b ∈ (extChartAt I α).source :=
    chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hb_good
  have hb_inv : (extChartAt I α).symm ((extChartAt I α) b) = b :=
    (extChartAt I α).left_inv hb_source
  have hsymm_te : (toEuclidean (E := E)).symm
      ((toEuclidean (E := E)) ((extChartAt I α) b)) =
      (extChartAt I α) b :=
    (toEuclidean (E := E)).symm_apply_apply _
  have hpullback :
      (extChartAt I α).symm
          ((toEuclidean (E := E)).symm
              ((toEuclidean (E := E)) ((extChartAt I α) b))) = b := by
    rw [hsymm_te]; exact hb_inv
  rw [TensorRegularity.CovDeriv.covDerivComponentEuclid_def]
  rw [hpullback]
  congr 1
  congr 1
  rw [covApply_apply]
  have hCovDerivAt : (TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
        (leviCivitaConnection (I := I) g)).toFun (fun z : M => T₀.toSection z) b
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k b) =
      CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s T₀ b
        (tangentSpaceModelContinuousLinearEquiv (I := I) b
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k b)) := by
    rw [CovariantGradient.tensorCovDerivAt_def]
    simp only [ContinuousLinearEquiv.symm_apply_apply]
  rw [hCovDerivAt]
  exact TensorRegularity.CovDeriv.tensorCovDerivAt_eq_chartTensorRSCovariantDerivative
    (I := I) (M := M) g r s T₀ α k (b := b) hb_good

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
private lemma tensorChartComponentProjection_covApply_eq_T₀_expansion
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T₀ : SmoothCcTensor g r s) (k : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {b : M} (hb_good : b ∈ chartLeviCivitaGoodSet (I := I) α) :
    tensorChartComponentProjection (E := E) r s Idx Jdx
        ((trivializationAt (TensorRSModel r s ℝ E)
            (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
          (covApply (TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
              (leviCivitaConnection (I := I) g))
            (fun z : M => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k z)
            (fun z : M => T₀.toSection z) b)) =
      euclidPartial (E := E) k
          (Integration.Measure.Chart.chartPushedRaw I α
            (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α Idx Jdx))
          ((toEuclidean (E := E)) ((extChartAt I α) b)) +
        ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
                (Fin s → Fin (Module.finrank ℝ E)),
          TensorRegularity.CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M) g r s α k Idx p.1 Jdx p.2
              ((toEuclidean (E := E)) ((extChartAt I α) b)) *
            Integration.Measure.Chart.chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α p.1 p.2)
              ((toEuclidean (E := E)) ((extChartAt I α) b)) := by
  classical
  rw [tensorChartComponentProjection_covApply_eq_covDerivComponentEuclid
    (I := I) (M := M) g r s α T₀ k Idx Jdx hb_good]
  have hb_source : b ∈ (extChartAt I α).source :=
    chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hb_good
  have hb_target : (extChartAt I α) b ∈ (extChartAt I α).target :=
    (extChartAt I α).map_source hb_source
  have hy_target :
      (toEuclidean (E := E)) ((extChartAt I α) b) ∈
        Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α :=
    ⟨(extChartAt I α) b, hb_target, rfl⟩
  have hEqOn := TensorRegularity.CovDeriv.covDerivComponentEuclid_eqOn (I := I) (M := M) g r s α T₀ k Idx
    Jdx hy_target
  simp only at hEqOn
  rw [hEqOn]
  rw [TensorRegularity.CovDeriv.covDerivLowerOrderTerm_def]
  congr 1
  refine Finset.sum_congr rfl (fun p _ => ?_)
  congr 1
  exact (Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) α
    (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α p.1 p.2)
    hy_target).symm

omit [BoundarylessManifold I M] in
theorem chartLeibnizRemainder_eq_T₀_linear
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T₀ : SmoothCcTensor g r s)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {b : M}
    (hb : b ∈ tsupport (fun x : M =>
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
      chartLeviCivitaGoodSet (I := I) α) :
    chartLeibnizRemainder (I := I) (M := M) g r s α T₀ Idx Jdx b =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i l b *
              (mvfderiv (I := I) (fun z : M =>
                  chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M)
                    g α i k z) b
                  (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α l b)) *
              (euclidPartial (E := E) k
                  (Integration.Measure.Chart.chartPushedRaw I α
                    (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α Idx
                      Jdx))
                  ((toEuclidean (E := E)) ((extChartAt I α) b)) +
                ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
                        (Fin s → Fin (Module.finrank ℝ E)),
                  TensorRegularity.CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M) g r s α k Idx p.1
                      Jdx p.2
                      ((toEuclidean (E := E)) ((extChartAt I α) b)) *
                    Integration.Measure.Chart.chartPushedRaw I α
                      (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α
                        p.1 p.2)
                      ((toEuclidean (E := E)) ((extChartAt I α) b))) := by
  classical
  have hb_good : b ∈ chartLeviCivitaGoodSet (I := I) α := hb.2
  rw [chartLeibnizRemainder_eq_firstDerivOnly
    (I := I) (M := M) g r s α T₀ Idx Jdx hb]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine Finset.sum_congr rfl (fun l _ => ?_)
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [tensorChartComponentProjection_covApply_eq_T₀_expansion
    (I := I) (M := M) g r s α T₀ k Idx Jdx hb_good]

end Elliptic
end Analysis
end DifferentialGeometry

end
end

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold Set IsManifold ContinuousLinearMap Filter
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Coordinates.Tensor.Components
open DifferentialGeometry.Geometry.Coordinates


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

private noncomputable def secondCovDeriv_GlobalCorrection
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (k l : Fin (Module.finrank ℝ E))
    (I' : Fin r → Fin (Module.finrank ℝ E))
    (J' : Fin s → Fin (Module.finrank ℝ E))
    (m : Fin (Module.finrank ℝ E)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  Classical.choose
    (TensorRegularity.SecondCovDerivExpansion.secondCovDeriv_chartα_proj_eq_iteratedFDeriv_T₀_eqOn
      (I := I) (M := M) g r s α Idx Jdx k l) I' J' m

private noncomputable def secondCovDeriv_GlobalCorrection0
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (k l : Fin (Module.finrank ℝ E))
    (I' : Fin r → Fin (Module.finrank ℝ E))
    (J' : Fin s → Fin (Module.finrank ℝ E)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  Classical.choose
    (Classical.choose_spec
      (TensorRegularity.SecondCovDerivExpansion.secondCovDeriv_chartα_proj_eq_iteratedFDeriv_T₀_eqOn
        (I := I) (M := M) g r s α Idx Jdx k l)) I' J'

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma secondCovDeriv_GlobalCorrection_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (k l : Fin (Module.finrank ℝ E))
    (I' : Fin r → Fin (Module.finrank ℝ E))
    (J' : Fin s → Fin (Module.finrank ℝ E))
    (m : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (secondCovDeriv_GlobalCorrection (I := I) (M := M) g r s α Idx Jdx k l I' J' m)
      (chartTargetEuclid (I := I) (M := M) α) :=
  (Classical.choose_spec
      (Classical.choose_spec
        (TensorRegularity.SecondCovDerivExpansion.secondCovDeriv_chartα_proj_eq_iteratedFDeriv_T₀_eqOn
          (I := I) (M := M) g r s α Idx Jdx k l))).1 I' J' m

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma secondCovDeriv_GlobalCorrection0_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (k l : Fin (Module.finrank ℝ E))
    (I' : Fin r → Fin (Module.finrank ℝ E))
    (J' : Fin s → Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (secondCovDeriv_GlobalCorrection0 (I := I) (M := M) g r s α Idx Jdx k l I' J')
      (chartTargetEuclid (I := I) (M := M) α) :=
  (Classical.choose_spec
      (Classical.choose_spec
        (TensorRegularity.SecondCovDerivExpansion.secondCovDeriv_chartα_proj_eq_iteratedFDeriv_T₀_eqOn
          (I := I) (M := M) g r s α Idx Jdx k l))).2.1 I' J'

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
private lemma secondCovDeriv_GlobalCorrection_pointwise
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (k l : Fin (Module.finrank ℝ E))
    (T₀ : SmoothCcTensor g r s)
    {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α) :
    tensorChartComponentProjection (E := E) r s Idx Jdx
        ((trivializationAt (TensorRSModel r s ℝ E)
            (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
          ((TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
              (leviCivitaConnection (I := I) g)).toFun
            (covApply (TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
              (leviCivitaConnection (I := I) g))
              (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k) T₀.toSection) b
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α l b))) =
      euclidPartial (E := E) l
        (euclidPartial (E := E) k
          (Integration.Measure.Chart.chartPushedRaw I α
            (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α Idx Jdx)))
        ((toEuclidean (E := E)) ((extChartAt I α) b)) +
      (∑ I' : Fin r → Fin (Module.finrank ℝ E),
        ∑ J' : Fin s → Fin (Module.finrank ℝ E),
        ∑ m : Fin (Module.finrank ℝ E),
        secondCovDeriv_GlobalCorrection (I := I) (M := M) g r s α Idx Jdx k l I' J' m
            ((toEuclidean (E := E)) ((extChartAt I α) b)) *
          euclidPartial (E := E) m
            (Integration.Measure.Chart.chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J'))
            ((toEuclidean (E := E)) ((extChartAt I α) b))) +
      (∑ I' : Fin r → Fin (Module.finrank ℝ E),
        ∑ J' : Fin s → Fin (Module.finrank ℝ E),
        secondCovDeriv_GlobalCorrection0 (I := I) (M := M) g r s α Idx Jdx k l I' J'
            ((toEuclidean (E := E)) ((extChartAt I α) b)) *
          Integration.Measure.Chart.chartPushedRaw I α
            (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')
            ((toEuclidean (E := E)) ((extChartAt I α) b))) :=
  let : CovariantDerivative.ContMDiffCovariantDerivative
      (leviCivitaConnection (I := I) g) ∞ := leviCivitaConnection_contMDiffCovariantDerivative (I := I) g
  (Classical.choose_spec
      (Classical.choose_spec
        (TensorRegularity.SecondCovDerivExpansion.secondCovDeriv_chartα_proj_eq_iteratedFDeriv_T₀_eqOn
          (I := I) (M := M) g r s α Idx Jdx k l))).2.2 T₀ hb

private noncomputable def chartFrameTraceΓ_Coeff_1
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (I' : Fin r → Fin (Module.finrank ℝ E))
    (J' : Fin s → Fin (Module.finrank ℝ E))
    (m : Fin (Module.finrank ℝ E)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  Classical.choose
    (chartFrameTraceΓCorrection_eq_T₀_linear
      (I := I) (M := M) g r s α Idx Jdx) I' J' m

private noncomputable def chartFrameTraceΓ_Coeff_0
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (I' : Fin r → Fin (Module.finrank ℝ E))
    (J' : Fin s → Fin (Module.finrank ℝ E)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  Classical.choose
    (Classical.choose_spec
      (chartFrameTraceΓCorrection_eq_T₀_linear
        (I := I) (M := M) g r s α Idx Jdx)) I' J'

omit [BoundarylessManifold I M] in
private lemma chartFrameTraceΓ_Coeff_1_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (I' : Fin r → Fin (Module.finrank ℝ E))
    (J' : Fin s → Fin (Module.finrank ℝ E))
    (m : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (chartFrameTraceΓ_Coeff_1 (I := I) (M := M) g r s α Idx Jdx I' J' m)
      (chartTargetEuclid (I := I) (M := M) α) :=
  (Classical.choose_spec
      (Classical.choose_spec
        (chartFrameTraceΓCorrection_eq_T₀_linear
          (I := I) (M := M) g r s α Idx Jdx))).1 I' J' m

omit [BoundarylessManifold I M] in
private lemma chartFrameTraceΓ_Coeff_0_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (I' : Fin r → Fin (Module.finrank ℝ E))
    (J' : Fin s → Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (chartFrameTraceΓ_Coeff_0 (I := I) (M := M) g r s α Idx Jdx I' J')
      (chartTargetEuclid (I := I) (M := M) α) :=
  (Classical.choose_spec
      (Classical.choose_spec
        (chartFrameTraceΓCorrection_eq_T₀_linear
          (I := I) (M := M) g r s α Idx Jdx))).2.1 I' J'

omit [BoundarylessManifold I M] in
private lemma chartFrameTraceΓCorrection_pointwise
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (T₀ : SmoothCcTensor g r s)
    {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α) :
    chartFrameTraceΓCorrection (I := I) (M := M) g r s α T₀ Idx Jdx b =
      (∑ I' : Fin r → Fin (Module.finrank ℝ E),
        ∑ J' : Fin s → Fin (Module.finrank ℝ E),
        ∑ m : Fin (Module.finrank ℝ E),
        chartFrameTraceΓ_Coeff_1 (I := I) (M := M) g r s α Idx Jdx I' J' m
            ((toEuclidean (E := E)) ((extChartAt I α) b)) *
          euclidPartial (E := E) m
            (Integration.Measure.Chart.chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J'))
            ((toEuclidean (E := E)) ((extChartAt I α) b))) +
      (∑ I' : Fin r → Fin (Module.finrank ℝ E),
        ∑ J' : Fin s → Fin (Module.finrank ℝ E),
        chartFrameTraceΓ_Coeff_0 (I := I) (M := M) g r s α Idx Jdx I' J'
            ((toEuclidean (E := E)) ((extChartAt I α) b)) *
          Integration.Measure.Chart.chartPushedRaw I α
            (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')
            ((toEuclidean (E := E)) ((extChartAt I α) b))) :=
  (Classical.choose_spec
      (Classical.choose_spec
        (chartFrameTraceΓCorrection_eq_T₀_linear
          (I := I) (M := M) g r s α Idx Jdx))).2.2 T₀ hb

private noncomputable def invGramPull
    (g : SmoothRiemannianMetric I M) (α : M)
    (k l : Fin (Module.finrank ℝ E)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  fun y => chartInvGramMatrix (I := I) g α
    ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) k l

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma invGramPull_contDiffOn
    (g : SmoothRiemannianMetric I M) (α : M)
    (k l : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (invGramPull (I := I) (M := M) g α k l)
      (chartTargetEuclid (I := I) (M := M) α) :=
  TensorRegularity.ChartPullbackSmoothness.chartInvGramMatrix_pullback_contDiffOn_chartTarget
    (I := I) (M := M) g α k l

private noncomputable def chartFrameCoordPull
    (g : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  fun y => chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i k
    ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))

omit [BoundarylessManifold I M] [I.Boundaryless] in
private lemma chartFrameCoordPull_contDiffOn
    (g : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (chartFrameCoordPull (I := I) (M := M) g α i k)
      (chartTargetEuclid (I := I) (M := M) α) :=
  TensorRegularity.ChartPullbackSmoothness.chartFrameNormGlobalSmoothCoordMatrix_pullback_contDiffOn_chartTarget
    (I := I) (M := M) g α i k

private noncomputable def chartFrameCoordDirDerivPull
    (g : SmoothRiemannianMetric I M) (α : M)
    (i k l : Fin (Module.finrank ℝ E)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  fun y => mvfderiv (I := I)
    (chartFrameNormGlobalSmoothCoordMatrix (I := I) g α i k)
    ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
    (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α l
      ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))

omit [BoundarylessManifold I M] in
private lemma chartFrameCoordDirDerivPull_contDiffOn
    (g : SmoothRiemannianMetric I M) (α : M)
    (i k l : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (chartFrameCoordDirDerivPull (I := I) (M := M) g α i k l)
      (chartTargetEuclid (I := I) (M := M) α) :=
  TensorRegularity.ChartPullbackSmoothness.chartFrameNormGlobalSmoothCoordMatrix_dirDeriv_pullback_contDiffOn_chartTarget
    (I := I) (M := M) g α i k l

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma invGramPull_at_b_eq
    (g : SmoothRiemannianMetric I M) (α : M)
    (k l : Fin (Module.finrank ℝ E))
    {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α) :
    invGramPull (I := I) (M := M) g α k l
        ((toEuclidean (E := E)) ((extChartAt I α) b)) =
      chartInvGramMatrix (I := I) g α b k l := by
  have hb_source : b ∈ (extChartAt I α).source :=
    chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hb
  have hsymm : (toEuclidean (E := E)).symm
      ((toEuclidean (E := E)) ((extChartAt I α) b)) =
      (extChartAt I α) b :=
    (toEuclidean (E := E)).symm_apply_apply _
  have hleft_inv : (extChartAt I α).symm ((extChartAt I α) b) = b :=
    (extChartAt I α).left_inv hb_source
  unfold invGramPull
  rw [hsymm, hleft_inv]

omit [I.Boundaryless] [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] in
private lemma chartFrameCoordPull_at_b_eq
    (g : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E))
    {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α) :
    chartFrameCoordPull (I := I) (M := M) g α i k
        ((toEuclidean (E := E)) ((extChartAt I α) b)) =
      chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i k b := by
  have hb_source : b ∈ (extChartAt I α).source :=
    chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hb
  have hsymm : (toEuclidean (E := E)).symm
      ((toEuclidean (E := E)) ((extChartAt I α) b)) =
      (extChartAt I α) b :=
    (toEuclidean (E := E)).symm_apply_apply _
  have hleft_inv : (extChartAt I α).symm ((extChartAt I α) b) = b :=
    (extChartAt I α).left_inv hb_source
  unfold chartFrameCoordPull
  rw [hsymm, hleft_inv]

omit [I.Boundaryless] [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] in
private lemma chartFrameCoordDirDerivPull_at_b_eq
    (g : SmoothRiemannianMetric I M) (α : M)
    (i k l : Fin (Module.finrank ℝ E))
    {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α) :
    chartFrameCoordDirDerivPull (I := I) (M := M) g α i k l
        ((toEuclidean (E := E)) ((extChartAt I α) b)) =
      mvfderiv (I := I)
        (chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i k) b
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α l b) := by
  have hb_source : b ∈ (extChartAt I α).source :=
    chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hb
  have hsymm : (toEuclidean (E := E)).symm
      ((toEuclidean (E := E)) ((extChartAt I α) b)) =
      (extChartAt I α) b :=
    (toEuclidean (E := E)).symm_apply_apply _
  have hleft_inv : (extChartAt I α).symm ((extChartAt I α) b) = b :=
    (extChartAt I α).left_inv hb_source
  unfold chartFrameCoordDirDerivPull
  rw [hsymm, hleft_inv]

private noncomputable def C_2_principal
    (g : SmoothRiemannianMetric I M) (α : M)
    (k l : Fin (Module.finrank ℝ E)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  invGramPull (I := I) (M := M) g α k l

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma C_2_principal_contDiffOn
    (g : SmoothRiemannianMetric I M) (α : M)
    (k l : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (C_2_principal (I := I) (M := M) g α k l)
      (chartTargetEuclid (I := I) (M := M) α) :=
  invGramPull_contDiffOn (I := I) (M := M) g α k l

private noncomputable def C_1_firstDeriv
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (I' : Fin r → Fin (Module.finrank ℝ E))
    (J' : Fin s → Fin (Module.finrank ℝ E))
    (m : Fin (Module.finrank ℝ E)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  fun y =>
    (∑ k : Fin (Module.finrank ℝ E),
      ∑ l : Fin (Module.finrank ℝ E),
        invGramPull (I := I) (M := M) g α k l y *
          secondCovDeriv_GlobalCorrection (I := I) (M := M) g r s α Idx Jdx k l I' J' m y) +
    (if I' = Idx ∧ J' = Jdx then
       ∑ i : Fin (Module.finrank ℝ E),
         ∑ l : Fin (Module.finrank ℝ E),
           chartFrameCoordPull (I := I) (M := M) g α i l y *
             chartFrameCoordDirDerivPull (I := I) (M := M) g α i m l y
     else 0) -
    chartFrameTraceΓ_Coeff_1 (I := I) (M := M) g r s α Idx Jdx I' J' m y

omit [BoundarylessManifold I M] in
private lemma C_1_firstDeriv_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (I' : Fin r → Fin (Module.finrank ℝ E))
    (J' : Fin s → Fin (Module.finrank ℝ E))
    (m : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (C_1_firstDeriv (I := I) (M := M) g r s α Idx Jdx I' J' m)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  unfold C_1_firstDeriv
  refine ContDiffOn.sub ?_ ?_
  · refine ContDiffOn.add ?_ ?_
    · refine ContDiffOn.sum (fun k _ => ?_)
      refine ContDiffOn.sum (fun l _ => ?_)
      exact (invGramPull_contDiffOn (I := I) (M := M) g α k l).mul
        (secondCovDeriv_GlobalCorrection_contDiffOn
          (I := I) (M := M) g r s α Idx Jdx k l I' J' m)
    · by_cases h : I' = Idx ∧ J' = Jdx
      · simp only [ite_eq_left h]
        refine ContDiffOn.sum (fun i _ => ?_)
        refine ContDiffOn.sum (fun l _ => ?_)
        exact (chartFrameCoordPull_contDiffOn (I := I) (M := M) g α i l).mul
          (chartFrameCoordDirDerivPull_contDiffOn (I := I) (M := M) g α i m l)
      · simp only [ite_eq_right h]
        exact contDiffOn_const
  · exact chartFrameTraceΓ_Coeff_1_contDiffOn
      (I := I) (M := M) g r s α Idx Jdx I' J' m

private noncomputable def C_0_zeroth
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (I' : Fin r → Fin (Module.finrank ℝ E))
    (J' : Fin s → Fin (Module.finrank ℝ E)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  fun y =>
    (∑ k : Fin (Module.finrank ℝ E),
      ∑ l : Fin (Module.finrank ℝ E),
        invGramPull (I := I) (M := M) g α k l y *
          secondCovDeriv_GlobalCorrection0 (I := I) (M := M) g r s α Idx Jdx k l I' J' y) +
    (∑ i : Fin (Module.finrank ℝ E),
      ∑ l : Fin (Module.finrank ℝ E),
        ∑ k : Fin (Module.finrank ℝ E),
          chartFrameCoordPull (I := I) (M := M) g α i l y *
            chartFrameCoordDirDerivPull (I := I) (M := M) g α i k l y *
            TensorRegularity.CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M) g r s α k Idx I' Jdx J' y) -
    chartFrameTraceΓ_Coeff_0 (I := I) (M := M) g r s α Idx Jdx I' J' y

omit [BoundarylessManifold I M] in
private lemma C_0_zeroth_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (I' : Fin r → Fin (Module.finrank ℝ E))
    (J' : Fin s → Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (C_0_zeroth (I := I) (M := M) g r s α Idx Jdx I' J')
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  unfold C_0_zeroth
  refine ContDiffOn.sub ?_ ?_
  · refine ContDiffOn.add ?_ ?_
    · refine ContDiffOn.sum (fun k _ => ?_)
      refine ContDiffOn.sum (fun l _ => ?_)
      exact (invGramPull_contDiffOn (I := I) (M := M) g α k l).mul
        (secondCovDeriv_GlobalCorrection0_contDiffOn
          (I := I) (M := M) g r s α Idx Jdx k l I' J')
    · refine ContDiffOn.sum (fun i _ => ?_)
      refine ContDiffOn.sum (fun l _ => ?_)
      refine ContDiffOn.sum (fun k _ => ?_)
      refine ((chartFrameCoordPull_contDiffOn (I := I) (M := M) g α i l).mul
        (chartFrameCoordDirDerivPull_contDiffOn
          (I := I) (M := M) g α i k l)).mul ?_
      exact TensorRegularity.CovDeriv.covDerivLowerOrderCoeff_contDiffOn
        (I := I) (M := M) g r s α k Idx I' Jdx J'
  · exact chartFrameTraceΓ_Coeff_0_contDiffOn
      (I := I) (M := M) g r s α Idx Jdx I' J'

private noncomputable def rawTensorConnLapLinearFormulaRHS
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (T₀ : SmoothCcTensor g r s) (b : M) : ℝ :=
  (∑ k, ∑ l,
    C_2_principal (I := I) (M := M) g α k l
        ((toEuclidean (E := E)) ((extChartAt I α) b)) *
      euclidPartial (E := E) l
        (euclidPartial (E := E) k
          (Integration.Measure.Chart.chartPushedRaw I α
            (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α Idx Jdx)))
        ((toEuclidean (E := E)) ((extChartAt I α) b))) +
  (∑ I' : Fin r → Fin (Module.finrank ℝ E),
    ∑ J' : Fin s → Fin (Module.finrank ℝ E),
    ∑ m,
    C_1_firstDeriv (I := I) (M := M) g r s α Idx Jdx I' J' m
        ((toEuclidean (E := E)) ((extChartAt I α) b)) *
      euclidPartial (E := E) m
        (Integration.Measure.Chart.chartPushedRaw I α
          (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J'))
        ((toEuclidean (E := E)) ((extChartAt I α) b))) +
  (∑ I' : Fin r → Fin (Module.finrank ℝ E),
    ∑ J' : Fin s → Fin (Module.finrank ℝ E),
    C_0_zeroth (I := I) (M := M) g r s α Idx Jdx I' J'
        ((toEuclidean (E := E)) ((extChartAt I α) b)) *
      Integration.Measure.Chart.chartPushedRaw I α
        (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')
        ((toEuclidean (E := E)) ((extChartAt I α) b)))

private lemma linearFormula_sum_two_one_comm
    {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (f : A → B → C → ℝ) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ a, ∑ b, f a b c := by
  calc
    _ = ∑ a, ∑ c, ∑ b, f a b c :=
      Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

private lemma linearFormula_sum_three_two_comm
    {A B C D F : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F]
    (f : A → B → C → D → F → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e) =
      ∑ d, ∑ e, ∑ a, ∑ b, ∑ c, f a b c d e := by
  calc
    _ = ∑ a, ∑ b, ∑ d, ∑ e, ∑ c, f a b c d e :=
      Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
        (linearFormula_sum_two_one_comm (fun d e c => f a b c d e)).symm))
    _ = _ := CurvatureOperator.Bounds.CovariantTwoTensor.sum_sum_sum_sum_comm (fun a b d e => ∑ c, f a b c d e)

private lemma linearFormula_reassemble (a b c d e f h : ℝ) :
    (a + b + c) + (d + e) - (f + h) = a + (b + d - f) + (c + e - h) := by
  ring

private lemma linearFormula_algebra
    {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y]
    (Idx : X) (Jdx : Y)
    (P : X → Y → Z → ℝ) (R : X → Y → ℝ)
    (PP IG : Z → Z → ℝ)
    (GC : Z → Z → X → Y → Z → ℝ) (GC0 : Z → Z → X → Y → ℝ)
    (CF : Z → Z → ℝ) (DCF : Z → Z → Z → ℝ) (LC : Z → X → Y → ℝ)
    (Γ1 : X → Y → Z → ℝ) (Γ0 : X → Y → ℝ) :
    (∑ k, ∑ l,
      IG k l * (PP k l + (∑ I', ∑ J', ∑ m, GC k l I' J' m * P I' J' m) +
        (∑ I', ∑ J', GC0 k l I' J' * R I' J'))) +
    (∑ i, ∑ l, ∑ k, CF i l * DCF i k l *
      (P Idx Jdx k + ∑ I', ∑ J', LC k I' J' * R I' J')) -
    ((∑ I', ∑ J', ∑ m, Γ1 I' J' m * P I' J' m) +
      (∑ I', ∑ J', Γ0 I' J' * R I' J')) =
    (∑ k, ∑ l, IG k l * PP k l) +
    (∑ I', ∑ J', ∑ m,
      ((∑ k, ∑ l, IG k l * GC k l I' J' m) +
        (if I' = Idx ∧ J' = Jdx then ∑ i, ∑ l, CF i l * DCF i m l else 0) -
        Γ1 I' J' m) * P I' J' m) +
    (∑ I', ∑ J',
      ((∑ k, ∑ l, IG k l * GC0 k l I' J') +
        (∑ i, ∑ l, ∑ k, CF i l * DCF i k l * LC k I' J') - Γ0 I' J') * R I' J') := by
  classical
  have hC1_RHS :
      (∑ I' : X,
        ∑ J' : Y,
        ∑ m,
          ((∑ k, ∑ l, IG k l * GC k l I' J' m) +
            (if I' = Idx ∧ J' = Jdx then ∑ i, ∑ l, CF i l * DCF i m l else 0) -
            Γ1 I' J' m) *
            P I' J' m) =
      (∑ I' : X,
        ∑ J' : Y,
        ∑ m,
          (∑ k, ∑ l, IG k l * GC k l I' J' m) * P I' J' m) +
      (∑ I' : X,
        ∑ J' : Y,
        ∑ m,
          (if I' = Idx ∧ J' = Jdx then
            ∑ i, ∑ l, CF i l * DCF i m l
           else 0) * P I' J' m) -
      (∑ I' : X,
        ∑ J' : Y,
        ∑ m, Γ1 I' J' m * P I' J' m) := by
    have hStep1 :
        (∑ I' : X,
          ∑ J' : Y,
          ∑ m,
            ((∑ k, ∑ l, IG k l * GC k l I' J' m) +
            (if I' = Idx ∧ J' = Jdx then ∑ i, ∑ l, CF i l * DCF i m l else 0) -
            Γ1 I' J' m) *
              P I' J' m) =
        ∑ I' : X,
          ∑ J' : Y,
          ∑ m,
            ((∑ k, ∑ l, IG k l * GC k l I' J' m) * P I' J' m +
            (if I' = Idx ∧ J' = Jdx then
              ∑ i, ∑ l, CF i l * DCF i m l
             else 0) * P I' J' m -
            Γ1 I' J' m * P I' J' m) := by
      refine Finset.sum_congr rfl (fun I' _ => ?_)
      refine Finset.sum_congr rfl (fun J' _ => ?_)
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [sub_mul, add_mul]
    rw [hStep1]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hC0_RHS :
      (∑ I' : X,
        ∑ J' : Y,
          ((∑ k, ∑ l, IG k l * GC0 k l I' J') +
            (∑ i, ∑ l, ∑ k, CF i l * DCF i k l * LC k I' J') - Γ0 I' J') * R I' J') =
      (∑ I' : X,
        ∑ J' : Y,
          (∑ k, ∑ l, IG k l * GC0 k l I' J') * R I' J') +
      (∑ I' : X,
        ∑ J' : Y,
          (∑ i, ∑ l, ∑ k, CF i l * DCF i k l * LC k I' J') * R I' J') -
      (∑ I' : X,
        ∑ J' : Y, Γ0 I' J' * R I' J') := by
    have hStep1 :
        (∑ I' : X,
          ∑ J' : Y,
            ((∑ k, ∑ l, IG k l * GC0 k l I' J') +
            (∑ i, ∑ l, ∑ k, CF i l * DCF i k l * LC k I' J') - Γ0 I' J') * R I' J') =
        ∑ I' : X,
          ∑ J' : Y,
            ((∑ k, ∑ l, IG k l * GC0 k l I' J') * R I' J' +
            (∑ i, ∑ l, ∑ k, CF i l * DCF i k l * LC k I' J') * R I' J' -
            Γ0 I' J' * R I' J') := by
      refine Finset.sum_congr rfl (fun I' _ => ?_)
      refine Finset.sum_congr rfl (fun J' _ => ?_)
      rw [sub_mul, add_mul]
    rw [hStep1]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hC1_RHS, hC0_RHS]
  have hSwap_GC :
      (∑ k, ∑ l,
          IG k l *
            ∑ I' : X,
              ∑ J' : Y,
              ∑ m, GC k l I' J' m * P I' J' m) =
        ∑ I' : X,
          ∑ J' : Y,
          ∑ m, (∑ k, ∑ l, IG k l * GC k l I' J' m) * P I' J' m := by
    simp_rw [Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
    calc
      _ = ∑ I', ∑ J', ∑ k, ∑ l, ∑ m, IG k l * GC k l I' J' m * P I' J' m :=
        CurvatureOperator.Bounds.CovariantTwoTensor.sum_sum_sum_sum_comm
          (fun k l I' J' => ∑ m, IG k l * GC k l I' J' m * P I' J' m)
      _ = _ := Finset.sum_congr rfl (fun I' _ => Finset.sum_congr rfl (fun J' _ =>
        linearFormula_sum_two_one_comm (fun k l m => IG k l * GC k l I' J' m * P I' J' m)))
  have hSwap_GC0 :
      (∑ k, ∑ l,
          IG k l *
            ∑ I' : X,
              ∑ J' : Y,
                GC0 k l I' J' * R I' J') =
        ∑ I' : X,
          ∑ J' : Y,
            (∑ k, ∑ l, IG k l * GC0 k l I' J') * R I' J' := by
    simp_rw [Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
    exact CurvatureOperator.Bounds.CovariantTwoTensor.sum_sum_sum_sum_comm (fun k l I' J' => IG k l * GC0 k l I' J' * R I' J')
  have hLeib_split :
      (∑ i, ∑ l, ∑ k,
          CF i l * DCF i k l *
            (P Idx Jdx k +
              ∑ I' : X,
                ∑ J' : Y,
                  LC k I' J' * R I' J')) =
      (∑ i, ∑ l, ∑ k, CF i l * DCF i k l * P Idx Jdx k) +
      (∑ i, ∑ l, ∑ k, CF i l * DCF i k l *
          ∑ I' : X,
            ∑ J' : Y,
              LC k I' J' * R I' J') := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [mul_add]
  rw [hLeib_split]
  have hLeib_partial_collapse :
      (∑ I' : X,
        ∑ J' : Y,
        ∑ m,
          (if I' = Idx ∧ J' = Jdx then
            ∑ i, ∑ l, CF i l * DCF i m l
           else 0) * P I' J' m) =
        ∑ m, (∑ i, ∑ l, CF i l * DCF i m l) * P Idx Jdx m := by
    rw [Finset.sum_eq_single Idx]
    · rw [Finset.sum_eq_single Jdx]
      · refine Finset.sum_congr rfl (fun m _ => ?_)
        simp [and_self]
      · intro J' _ hJne
        refine Finset.sum_eq_zero (fun m _ => ?_)
        simp [hJne]
      · intro hJ; exact absurd (Finset.mem_univ _) hJ
    · intro I' _ hIne
      refine Finset.sum_eq_zero (fun J' _ => ?_)
      refine Finset.sum_eq_zero (fun m _ => ?_)
      simp [hIne]
    · intro hI; exact absurd (Finset.mem_univ _) hI
  have hLeib_partial_factor :
      (∑ i, ∑ l, ∑ k, CF i l * DCF i k l * P Idx Jdx k) =
      ∑ k, (∑ i, ∑ l, CF i l * DCF i k l) * P Idx Jdx k := by
    have hcomm1 :
        (∑ i, ∑ l, ∑ k, CF i l * DCF i k l * P Idx Jdx k) =
        ∑ i, ∑ k, ∑ l, CF i l * DCF i k l * P Idx Jdx k := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_comm]
    rw [hcomm1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_mul]
  have hLeib_zeroth_match :
      (∑ i, ∑ l, ∑ k, CF i l * DCF i k l *
          ∑ I' : X,
            ∑ J' : Y,
              LC k I' J' * R I' J') =
      ∑ I' : X,
        ∑ J' : Y,
          (∑ i, ∑ l, ∑ k, CF i l * DCF i k l * LC k I' J') * R I' J' := by
    simp_rw [Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
    exact linearFormula_sum_three_two_comm
      (fun i l k I' J' => CF i l * DCF i k l * LC k I' J' * R I' J')
  have hPrincipal_distrib :
      (∑ k, ∑ l,
          IG k l * (PP k l + (∑ I', ∑ J', ∑ m, GC k l I' J' m * P I' J' m)
                          + (∑ I', ∑ J', GC0 k l I' J' * R I' J'))) =
      (∑ k, ∑ l, IG k l * PP k l) +
      (∑ k, ∑ l, IG k l *
          (∑ I' : X,
            ∑ J' : Y, ∑ m,
              GC k l I' J' m * P I' J' m)) +
      (∑ k, ∑ l, IG k l *
          (∑ I' : X,
            ∑ J' : Y, GC0 k l I' J' * R I' J')) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [mul_add, mul_add]
  rw [hPrincipal_distrib]
  rw [hSwap_GC, hSwap_GC0]
  rw [hLeib_partial_collapse, hLeib_partial_factor.symm, hLeib_zeroth_match]
  exact linearFormula_reassemble _ _ _ _ _ _ _

omit [BoundarylessManifold I M] in
private theorem rawTensorConnLap_chartα_raw_eq_T₀_linear_formula_pointwise
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (T₀ : SmoothCcTensor g r s) {b : M}
    (hb : b ∈ tsupport (fun x : M =>
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
      chartLeviCivitaGoodSet (I := I) α) :
    tensorChartComponentRaw (I := I) (M := M) g r s
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s T₀) α Idx Jdx b =
      rawTensorConnLapLinearFormulaRHS (I := I) (M := M) g r s α Idx Jdx T₀ b := by
  classical
  unfold rawTensorConnLapLinearFormulaRHS
  set y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (toEuclidean (E := E)) ((extChartAt I α) b) with hy_def
  have hb_good : b ∈ chartLeviCivitaGoodSet (I := I) α := hb.2
  set P : (Fin r → Fin (Module.finrank ℝ E)) →
          (Fin s → Fin (Module.finrank ℝ E)) →
          Fin (Module.finrank ℝ E) → ℝ :=
    fun I' J' m =>
      euclidPartial (E := E) m
        (Integration.Measure.Chart.chartPushedRaw I α
          (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')) y
    with hP_def
  set R : (Fin r → Fin (Module.finrank ℝ E)) →
          (Fin s → Fin (Module.finrank ℝ E)) → ℝ :=
    fun I' J' =>
      Integration.Measure.Chart.chartPushedRaw I α
        (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J') y
    with hR_def
  set PP : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun k l =>
      euclidPartial (E := E) l
        (euclidPartial (E := E) k
          (Integration.Measure.Chart.chartPushedRaw I α
            (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α Idx Jdx))) y
    with hPP_def
  set IG : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun k l => invGramPull (I := I) (M := M) g α k l y
    with hIG_def
  set GC : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
           (Fin r → Fin (Module.finrank ℝ E)) →
           (Fin s → Fin (Module.finrank ℝ E)) →
           Fin (Module.finrank ℝ E) → ℝ :=
    fun k l I' J' m =>
      secondCovDeriv_GlobalCorrection (I := I) (M := M) g r s α Idx Jdx k l I' J' m y
    with hGC_def
  set GC0 : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
            (Fin r → Fin (Module.finrank ℝ E)) →
            (Fin s → Fin (Module.finrank ℝ E)) → ℝ :=
    fun k l I' J' =>
      secondCovDeriv_GlobalCorrection0 (I := I) (M := M) g r s α Idx Jdx k l I' J' y
    with hGC0_def
  set CF : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun i l => chartFrameCoordPull (I := I) (M := M) g α i l y
    with hCF_def
  set DCF : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
            Fin (Module.finrank ℝ E) → ℝ :=
    fun i k l => chartFrameCoordDirDerivPull (I := I) (M := M) g α i k l y
    with hDCF_def
  set LC : Fin (Module.finrank ℝ E) →
           (Fin r → Fin (Module.finrank ℝ E)) →
           (Fin s → Fin (Module.finrank ℝ E)) → ℝ :=
    fun k I' J' =>
      TensorRegularity.CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M) g r s α k Idx I' Jdx J' y
    with hLC_def
  set Γ1 : (Fin r → Fin (Module.finrank ℝ E)) →
           (Fin s → Fin (Module.finrank ℝ E)) →
           Fin (Module.finrank ℝ E) → ℝ :=
    fun I' J' m =>
      chartFrameTraceΓ_Coeff_1 (I := I) (M := M) g r s α Idx Jdx I' J' m y
    with hΓ1_def
  set Γ0 : (Fin r → Fin (Module.finrank ℝ E)) →
           (Fin s → Fin (Module.finrank ℝ E)) → ℝ :=
    fun I' J' =>
      chartFrameTraceΓ_Coeff_0 (I := I) (M := M) g r s α Idx Jdx I' J' y
    with hΓ0_def
  rw [chartPushed_rawConnLap_chart_α_proj_eq_chartInvGram_secondCovDeriv_plus_corrections
    (I := I) (M := M) g r s α T₀ Idx Jdx (b := b) hb]
  rw [chartFrameTraceΓCorrection_pointwise
    (I := I) (M := M) g r s α Idx Jdx T₀ hb_good]
  have hPrincipal_unfold :
      chartInvGramPrincipalSum (I := I) (M := M) g r s α T₀ Idx Jdx b =
        ∑ k, ∑ l,
          IG k l * (PP k l + (∑ I', ∑ J', ∑ m, GC k l I' J' m * P I' J' m)
                          + (∑ I', ∑ J', GC0 k l I' J' * R I' J')) := by
    unfold chartInvGramPrincipalSum
    refine Finset.sum_congr rfl (fun k _ => ?_)
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [secondCovDeriv_GlobalCorrection_pointwise
      (I := I) (M := M) g r s α Idx Jdx k l T₀ hb_good]
    rw [← invGramPull_at_b_eq (I := I) (M := M) g α k l hb_good]
  rw [hPrincipal_unfold]
  rw [chartLeibnizRemainder_eq_T₀_linear
    (I := I) (M := M) g r s α T₀ Idx Jdx hb]
  have hLeibnizUnfold :
      (∑ i, ∑ l, ∑ k,
          chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i l b *
            mvfderiv (I := I)
                (fun z : M =>
                  chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i k z) b
                (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α l b) *
            (euclidPartial (E := E) k
                (Integration.Measure.Chart.chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α Idx Jdx)) y +
              ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
                      (Fin s → Fin (Module.finrank ℝ E)),
                TensorRegularity.CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M) g r s α k Idx p.1 Jdx p.2 y *
                  Integration.Measure.Chart.chartPushedRaw I α
                    (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α p.1 p.2) y)) =
      ∑ i, ∑ l, ∑ k,
        CF i l * DCF i k l *
          (euclidPartial (E := E) k
              (Integration.Measure.Chart.chartPushedRaw I α
                (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α Idx Jdx)) y +
            ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
                    (Fin s → Fin (Module.finrank ℝ E)),
              TensorRegularity.CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M) g r s α k Idx p.1 Jdx p.2 y *
                Integration.Measure.Chart.chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α p.1 p.2) y) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    refine Finset.sum_congr rfl (fun l _ => ?_)
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [show chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i l b =
        CF i l from
      (chartFrameCoordPull_at_b_eq (I := I) (M := M) g α i l hb_good).symm]
    rw [show mvfderiv (I := I)
          (fun z : M =>
            chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i k z) b
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α l b) =
        DCF i k l from
      (chartFrameCoordDirDerivPull_at_b_eq (I := I) (M := M) g α i k l hb_good).symm]
  rw [hLeibnizUnfold]
  have hPair : ∀ (k : Fin (Module.finrank ℝ E)),
      (∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
        TensorRegularity.CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M) g r s α k Idx p.1 Jdx p.2 y *
          Integration.Measure.Chart.chartPushedRaw I α
            (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α p.1 p.2) y) =
      ∑ I' : Fin r → Fin (Module.finrank ℝ E),
        ∑ J' : Fin s → Fin (Module.finrank ℝ E),
          LC k I' J' * R I' J' := by
    intro k
    rw [← Finset.sum_product']
    rfl
  have hLeibniz_pair' :
      (∑ i, ∑ l, ∑ k,
          CF i l * DCF i k l *
            (euclidPartial (E := E) k
                (Integration.Measure.Chart.chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α Idx Jdx)) y +
              ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
                      (Fin s → Fin (Module.finrank ℝ E)),
                TensorRegularity.CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M) g r s α k Idx p.1 Jdx p.2 y *
                  Integration.Measure.Chart.chartPushedRaw I α
                    (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α p.1 p.2) y)) =
      ∑ i, ∑ l, ∑ k,
        CF i l * DCF i k l *
          (P Idx Jdx k +
            ∑ I' : Fin r → Fin (Module.finrank ℝ E),
              ∑ J' : Fin s → Fin (Module.finrank ℝ E),
                LC k I' J' * R I' J') := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    refine Finset.sum_congr rfl (fun l _ => ?_)
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hPair k]
  rw [hLeibniz_pair']
  exact linearFormula_algebra Idx Jdx P R PP IG GC GC0 CF DCF LC Γ1 Γ0

omit [BoundarylessManifold I M] in
theorem rawTensorConnLap_chartα_raw_eq_T₀_linear_formula
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    ∃ (C_2 : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
              EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ),
    ∃ (C_1 : (Fin r → Fin (Module.finrank ℝ E)) →
              (Fin s → Fin (Module.finrank ℝ E)) →
              Fin (Module.finrank ℝ E) →
              EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ),
    ∃ (C_0 : (Fin r → Fin (Module.finrank ℝ E)) →
              (Fin s → Fin (Module.finrank ℝ E)) →
              EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ),
      (∀ k l, ContDiffOn ℝ ∞ (C_2 k l) (chartTargetEuclid (I := I) (M := M) α)) ∧
      (∀ I' J' m, ContDiffOn ℝ ∞ (C_1 I' J' m) (chartTargetEuclid (I := I) (M := M) α)) ∧
      (∀ I' J', ContDiffOn ℝ ∞ (C_0 I' J') (chartTargetEuclid (I := I) (M := M) α)) ∧
      ∀ (T₀ : SmoothCcTensor g r s),
        ∀ {b : M},
          b ∈ tsupport (fun x : M =>
              ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
            chartLeviCivitaGoodSet (I := I) α →
          tensorChartComponentRaw (I := I) (M := M) g r s
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s T₀) α Idx Jdx b =
            (∑ k, ∑ l,
              C_2 k l ((toEuclidean (E := E)) ((extChartAt I α) b)) *
                euclidPartial (E := E) l
                  (euclidPartial (E := E) k
                    (Integration.Measure.Chart.chartPushedRaw I α (tensorChartComponentRaw g r s T₀ α Idx Jdx)))
                  ((toEuclidean (E := E)) ((extChartAt I α) b))) +
            (∑ I' : Fin r → Fin (Module.finrank ℝ E),
              ∑ J' : Fin s → Fin (Module.finrank ℝ E),
              ∑ m,
              C_1 I' J' m ((toEuclidean (E := E)) ((extChartAt I α) b)) *
                euclidPartial (E := E) m
                  (Integration.Measure.Chart.chartPushedRaw I α (tensorChartComponentRaw g r s T₀ α I' J'))
                  ((toEuclidean (E := E)) ((extChartAt I α) b))) +
            (∑ I' : Fin r → Fin (Module.finrank ℝ E),
              ∑ J' : Fin s → Fin (Module.finrank ℝ E),
              C_0 I' J' ((toEuclidean (E := E)) ((extChartAt I α) b)) *
                Integration.Measure.Chart.chartPushedRaw I α (tensorChartComponentRaw g r s T₀ α I' J')
                  ((toEuclidean (E := E)) ((extChartAt I α) b))) := by
  refine ⟨C_2_principal (I := I) (M := M) g α,
    C_1_firstDeriv (I := I) (M := M) g r s α Idx Jdx,
    C_0_zeroth (I := I) (M := M) g r s α Idx Jdx,
    fun k l => C_2_principal_contDiffOn (I := I) (M := M) g α k l,
    fun I' J' m => C_1_firstDeriv_contDiffOn
      (I := I) (M := M) g r s α Idx Jdx I' J' m,
    fun I' J' => C_0_zeroth_contDiffOn (I := I) (M := M) g r s α Idx Jdx I' J', ?_⟩
  intro T₀ b hb
  exact rawTensorConnLap_chartα_raw_eq_T₀_linear_formula_pointwise
    (I := I) (M := M) g r s α Idx Jdx T₀ hb

end Elliptic
end Analysis
end DifferentialGeometry

end
