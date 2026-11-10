module

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative
public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.ChartCoordinateExpansion.CoordinateFormula.Decomposition
public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.ChartCoordinateExpansion.LocalizedFrame.CovariantDerivative

@[expose] public section

attribute [local instance]
  DifferentialGeometry.Geometry.Connection.leviCivitaConnection_contMDiffCovariantDerivative

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold Set IsManifold ContinuousLinearMap Filter NormedSpace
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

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
            chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i l b *
              (mvfderiv (I := I) (fun z : M =>
                  chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M)
                    g α i k z) b
                  (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b)) *
              tensorChartComponentProjection (E := E) r s Idx Jdx
                ((trivializationAt (TensorRSModel r s ℝ E)
                    (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt
                  ℝ b
                  (covApply (TensorRSNabla.tensorRSCovariantDerivative I M r s
                    (leviCivitaConnection (I := I) g))
                    (fun z : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k z)
                    (fun z : M => T₀.toSection z) b)) := by
  classical
  let cov_RS := TensorRSNabla.tensorRSCovariantDerivative I M r s
    (leviCivitaConnection (I := I) g)
  let triv := trivializationAt (TensorRSModel r s ℝ E)
    (fun y : M => TensorRSSpace r s I y) α
  let proj : TensorRSSpace r s I b →L[ℝ] ℝ :=
    (tensorChartComponentProjection (E := E) r s Idx Jdx).comp
      (triv.continuousLinearMapAt ℝ b)
  let W := fun (k : Fin (Module.finrank ℝ E)) (z : M) =>
    DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k z
  let U := fun k => covApply cov_RS (W k) (fun z : M => T₀.toSection z)
  let A := fun (i k : Fin (Module.finrank ℝ E)) =>
    chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i k b
  let B := fun (i l k : Fin (Module.finrank ℝ E)) =>
    mvfderiv (I := I) (fun z : M =>
      chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i k z)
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
    have h := chartFrameNormGlobalSmoothCoordMatrix_orthonormality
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
