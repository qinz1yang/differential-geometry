import Mathlib
import DifferentialGeometry.Analysis.Calculus.AnalyticTransfer
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.ChartCoordinateExpansion.FrameTrace
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.Garding.SecondDerivativeBound
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.Family
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.CoefficientPullback
import DifferentialGeometry.Analysis.Integration.L2.Basic
import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.PreHilbert
import DifferentialGeometry.Analysis.Integration.Measure.Family.VolumeVariation
import DifferentialGeometry.Analysis.Sobolev.Tools.Mollification.Kernel
import DifferentialGeometry.Analysis.Sobolev.Tools.Translation
import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.ChartGeometry.GoodSetMeasure
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Product.Scalar
import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ChristoffelCorrection.ChristoffelBound
import DifferentialGeometry.Analysis.Spectral.Tensor.Variational.PreHilbert
import DifferentialGeometry.External.DeGiorgi.SobolevSpace.Approximation
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.HessianNorm
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian
import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.TensorRS.ChartTensorRSCovariantDerivativeAgreement
import DifferentialGeometry.Geometry.Connection.LeviCivita.Characterization.Uniqueness
import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Commutation.ParallelNaturality
import DifferentialGeometry.Geometry.Connection.Realization.Basic
import DifferentialGeometry.Geometry.Connection.Realization.TensorNabla
import DifferentialGeometry.Geometry.Connection.RicciIdentity.MixedComponents
import DifferentialGeometry.Geometry.Connection.RicciIdentity.Tensor0S.Formula
import DifferentialGeometry.Geometry.Connection.TensorNabla.FiberNorm.FrameSum
import DifferentialGeometry.Geometry.Connection.TensorNabla.Regularity.TensorRS
import DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.ConnectionDifference
import DifferentialGeometry.Geometry.Coordinates.NablaComponents.TensorRS.RankOneTwo
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Identities.TensorThirdOrder
import DifferentialGeometry.Geometry.Curvature.Riemann.Ricci
import DifferentialGeometry.Geometry.Metric.Comparison.BallMonotonicity
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame.TensorRS
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Calculus.CovariantDerivative
import DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.RiemannianBundle
import DifferentialGeometry.Geometry.Operator.Family.Basic
import DifferentialGeometry.Analysis.Multilinear.Curry.Basic
import DifferentialGeometry.Analysis.Multilinear.Smoothness.LinearIsometry
import DifferentialGeometry.Geometry.TensorField.Product.Basis
import DifferentialGeometry.Geometry.TensorField.PositiveSemidefinite
import DifferentialGeometry.Geometry.TensorField.Reindexing.CovariantSlot

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold Set FiberBundle NormedSpace Filter CovariantDerivative
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.TensorMetric (fiberNormSqComponent riemannianFiberNormSq
  riemannianFiberNormSq_eq_sum_component_sq_of_basis)
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor0SNabla

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma fiberNormSqComponent_covGradBundleEquivSymm_slice_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (T : TensorRSSpace r (s + 1) I x)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (K : Fin r → Fin n) (J : Fin s → Fin n) (a : Fin n) :
    fiberNormSqComponent (I := I) (M := M) g x r s
        ((covGradBundleEquiv (I := I) (M := M) r s x).symm T (e a)) n e K J =
      fiberNormSqComponent (I := I) (M := M) g x r (s + 1) T n e K (Fin.cons a J) := by
  unfold fiberNormSqComponent
  set ωK : ContinuousMultilinearMap ℝ (fun _ : Fin r => TangentSpace I x) ℝ :=
    (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin r) ℝ).compContinuousLinearMap
      (fun k => g.inner x (e (K k))) with hωK
  change Tensor0SSpace.eval
      ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
        ((covGradBundleEquiv (I := I) (M := M) r s x).symm T) (e a))
          ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) r x).symm ωK))
        (fun k => e (J k)) =
    Tensor0SSpace.eval
      ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace (s + 1) I x from T)
        ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) r x).symm ωK))
      (fun k => e ((Fin.cons a J : Fin (s + 1) → Fin n) k))
  rw [covGradBundleEquiv_symm_apply_eval (I := I) (M := M) r s x T (e a)
    ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) r x).symm ωK) (fun k => e (J k))]
  congr 1
  exact (Fin.comp_cons e a J).symm

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_covGradBundleEquiv_symm_slice_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (T : TensorRSSpace r (s + 1) I x)
    (B : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b)
    (hBorth : ∀ i j : Fin (Module.finrank ℝ E),
      g.inner x (B i x) (B j x) = if i = j then (1 : ℝ) else 0)
    (i : Fin (Module.finrank ℝ E)) :
    riemannianFiberNormSq (I := I) (M := M) g r s x
        ((covGradBundleEquiv (I := I) (M := M) r s x).symm T (B i x)) ≤
      riemannianFiberNormSq (I := I) (M := M) g r (s + 1) x T := by
  classical
  set eC : Fin (Module.finrank ℝ E) → TangentSpace I x := fun j => B j x with heC_def
  have horthC : ∀ a b : Fin (Module.finrank ℝ E),
      g.inner x (eC a) (eC b) = if a = b then (1 : ℝ) else 0 := fun a b => hBorth a b
  have : Nonempty (Fin (Module.finrank ℝ E)) :=
    ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E))⟩⟩
  have he_li : LinearIndependent ℝ eC := by
    rw [linearIndependent_iff']
    intro fs c hsum k hk_mem
    have h_zero : g.inner x (eC k) (∑ j ∈ fs, c j • eC j) = 0 := by rw [hsum]; simp
    rw [map_sum] at h_zero
    have h_pull : ∀ j ∈ fs,
        g.inner x (eC k) (c j • eC j) = c j * (if k = j then (1 : ℝ) else 0) := by
      intro j _
      rw [map_smul, horthC k j, smul_eq_mul]
    rw [Finset.sum_congr rfl h_pull] at h_zero
    rw [Finset.sum_eq_single k (fun j _ hj => by rw [ite_eq_right (Ne.symm hj), mul_zero])
      (fun hk => absurd hk_mem hk)] at h_zero
    rwa [ite_eq_left rfl, mul_one] at h_zero
  have hcard : Fintype.card (Fin (Module.finrank ℝ E)) = Module.finrank ℝ (TangentSpace I x) := by
    rw [Fintype.card_fin]; rfl
  set bse : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
    basisOfLinearIndependentOfCardEqFinrank he_li hcard with hbse_def
  have hbse : ∀ i : Fin (Module.finrank ℝ E), bse i = eC i := fun i => by
    rw [hbse_def, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hnd : Module.finrank ℝ E = Module.finrank ℝ E := rfl
  rw [riemannianFiberNormSq_eq_sum_component_sq_of_basis (I := I) (M := M) g r s x _ eC
    bse hnd hbse
    horthC]
  rw [riemannianFiberNormSq_eq_sum_component_sq_of_basis (I := I) (M := M) g r (s + 1) x
    T eC bse hnd
    hbse horthC]
  have hBix : B i x = eC i := rfl
  rw [hBix]
  have hcomp : ∀ K : Fin r → Fin (Module.finrank ℝ E), ∀ J : Fin s → Fin (Module.finrank ℝ E),
      (fiberNormSqComponent (I := I) (M := M) g x r s
          ((covGradBundleEquiv (I := I) (M := M) r s x).symm T (eC i))
          (Module.finrank ℝ E) eC K J) ^ 2 =
        (fiberNormSqComponent (I := I) (M := M) g x r (s + 1) T
          (Module.finrank ℝ E) eC K (Fin.cons i J)) ^ 2 := by
    intro K J
    rw [fiberNormSqComponent_covGradBundleEquivSymm_slice_eq (I := I) (M := M) g r s x T eC K J i]
  rw [Finset.sum_congr rfl (fun K _ => Finset.sum_congr rfl (fun J _ => hcomp K J))]
  refine Finset.sum_le_sum (fun K _ => ?_)
  let consi : (Fin s → Fin (Module.finrank ℝ E)) → (Fin (s + 1) → Fin (Module.finrank ℝ E)) :=
    fun J => Fin.cons i J
  let fJ : (Fin (s + 1) → Fin (Module.finrank ℝ E)) → ℝ :=
    fun J' => (fiberNormSqComponent (I := I) (M := M) g x r (s + 1) T
      (Module.finrank ℝ E) eC K J') ^ 2
  have hinj : Function.Injective consi := Fin.cons_right_injective (α := fun _ => _) i
  have hsumeq : (∑ J : Fin s → Fin (Module.finrank ℝ E),
        (fiberNormSqComponent (I := I) (M := M) g x r (s + 1) T (Module.finrank ℝ E)
          eC K (Fin.cons i J)) ^ 2) =
      ∑ J' ∈ (Finset.univ.image consi), fJ J' :=
    (Finset.sum_image (s := (Finset.univ : Finset (Fin s → Fin (Module.finrank ℝ E))))
      (g := consi) (f := fJ) (fun J1 _ J2 _ hJ => hinj hJ)).symm
  rw [hsumeq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun J' _ _ => sq_nonneg _)

end Elliptic
end Analysis
end DifferentialGeometry
