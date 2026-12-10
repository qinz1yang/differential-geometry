module

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative
public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.ChartCoordinateExpansion.ChartComponentFrameTrace
public import DifferentialGeometry.Geometry.Coordinates.ChartFrameCoordinates
public import DifferentialGeometry.Geometry.Connection.Laplacian.Iterates

public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [I.Boundaryless] in
omit [BoundarylessManifold I M] in
private lemma covRS_covApply_B_i_T₀_at_B_i_eq_coord_sum_outer
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T₀ : SmoothCcTensor g r s)
    (i : Fin (Module.finrank ℝ E))
    {b : M}
    (hb : b ∈ chartLeviCivitaGoodSet (I := I) α) :
    (TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
        (leviCivitaConnection (I := I) g)).toFun
        (covApply (TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
          (leviCivitaConnection (I := I) g))
          (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun
          (fun z : M => T₀.toSection z)) b
        ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b) =
      ∑ l : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.Coordinates.chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i l b •
          (TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
            (leviCivitaConnection (I := I) g)).toFun
            (covApply (TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
              (leviCivitaConnection (I := I) g))
              (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun
              (fun z : M => T₀.toSection z)) b
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α l b) := by
  classical
  let : CovariantDerivative.ContMDiffCovariantDerivative
      (leviCivitaConnection (I := I) g) ∞ := leviCivitaConnection_contMDiffCovariantDerivative (I := I) g
  have hExpand :
      (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b =
        ∑ l : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Geometry.Coordinates.chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i l b •
            DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α l b := by
    have h := DifferentialGeometry.Geometry.Coordinates.chartFrameNormGlobalSmooth_eq_coordMatrix_sum
      (I := I) (M := M) g α i (b := b) hb
    have hcoerce : ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i :
          Π b : M, TangentSpace I b) b)
        = (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b := rfl
    rw [hcoerce] at h
    exact h
  rw [hExpand]
  set Lcov : TangentSpace I b →L[ℝ] TensorRSSpace r s I b :=
    (TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
        (leviCivitaConnection (I := I) g)).toFun
      (covApply (TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
        (leviCivitaConnection (I := I) g))
        (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun
        (fun z : M => T₀.toSection z)) b
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro l _
  rw [Lcov.map_smul]

omit [I.Boundaryless] in
omit [BoundarylessManifold I M] in
private lemma chart_α_proj_covRS_covApply_B_i_T₀_at_B_i_eq_coord_sum_outer
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T₀ : SmoothCcTensor g r s)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (i : Fin (Module.finrank ℝ E))
    {b : M}
    (hb : b ∈ chartLeviCivitaGoodSet (I := I) α) :
    tensorChartComponentProjection (E := E) r s Idx Jdx
        ((trivializationAt (TensorRSModel r s ℝ E)
            (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
          ((TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
              (leviCivitaConnection (I := I) g)).toFun
              (covApply (TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
                (leviCivitaConnection (I := I) g))
                (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun
                (fun z : M => T₀.toSection z)) b
              ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b))) =
      ∑ l : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.Coordinates.chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i l b *
          tensorChartComponentProjection (E := E) r s Idx Jdx
            ((trivializationAt (TensorRSModel r s ℝ E)
                (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
              ((TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
                  (leviCivitaConnection (I := I) g)).toFun
                  (covApply (TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
                    (leviCivitaConnection (I := I) g))
                    (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun
                    (fun z : M => T₀.toSection z)) b
                  (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α l b))) := by
  classical
  let L : TensorRSSpace r s I b →L[ℝ] ℝ :=
    (tensorChartComponentProjection (E := E) r s Idx Jdx).comp
      ((trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b)
  have hApply := congrArg L (covRS_covApply_B_i_T₀_at_B_i_eq_coord_sum_outer
    (I := I) (M := M) g r s α T₀ i (b := b) hb)
  simp only [map_sum, map_smul, smul_eq_mul] at hApply
  exact hApply

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem chartPushed_rawConnLap_chart_α_proj_eq_weighted_secondCovDeriv_minus_frameTraceΓ
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T₀ : SmoothCcTensor g r s)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {b : M}
    (hb : b ∈ tsupport (fun x : M =>
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
      chartLeviCivitaGoodSet (I := I) α) :
    tensorChartComponentRaw (I := I) (M := M) g r s
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s T₀) α Idx Jdx b =
      (∑ i : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Geometry.Coordinates.chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i l b *
            tensorChartComponentProjection (E := E) r s Idx Jdx
              ((trivializationAt (TensorRSModel r s ℝ E)
                  (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
                ((TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
                    (leviCivitaConnection (I := I) g)).toFun
                  (covApply (TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
                    (leviCivitaConnection (I := I) g))
                    (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun
                    (fun z : M => T₀.toSection z)) b
                  (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α l b)))) -
      (∑ i : Fin (Module.finrank ℝ E),
        tensorChartComponentProjection (E := E) r s Idx Jdx
          ((trivializationAt (TensorRSModel r s ℝ E)
              (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
            ((TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
                (leviCivitaConnection (I := I) g)).toFun
              (fun z : M => T₀.toSection z) b
              ((leviCivitaConnection (I := I) g).toFun
                (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b
                ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b))))) := by
  classical
  have hLHS_eq :
      tensorChartComponentRaw (I := I) (M := M) g r s
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s T₀) α Idx Jdx b =
        tensorChartComponentProjection (E := E) r s Idx Jdx
          ((trivializationAt (TensorRSModel r s ℝ E)
              (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
            (rawTensorConnLap (I := I) g r s
              (fun z : M => T₀.toSection z) b)) := by
    unfold tensorChartComponentRaw tensorTrivProj
    rw [DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth_toSection_apply (I := I) g r s T₀ b]
  rw [hLHS_eq]
  have hStep2 :=
    tensorChartComponentRaw_rawTensorConnLap_eq_chart_frame_trace_sum
      (I := I) (M := M) g r s α T₀ Idx Jdx (b := b) hb
  rw [hStep2]
  have hperI := fun i : Fin (Module.finrank ℝ E) =>
    chart_α_proj_covRS_covApply_B_i_T₀_at_B_i_eq_coord_sum_outer
      (I := I) (M := M) g r s α T₀ Idx Jdx i (b := b) hb.2
  simp_rw [ContinuousLinearMap.map_sub, hperI]
  rw [Finset.sum_sub_distrib]

end Elliptic
end Analysis
end DifferentialGeometry

end
