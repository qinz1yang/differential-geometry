import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.ChartCoordinateExpansion.FrameTrace
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.Garding.SecondDerivativeBound
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.Family
import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.PreHilbert
import DifferentialGeometry.Analysis.Integration.Measure.Family.VolumeVariation
import DifferentialGeometry.Analysis.Sobolev.Tools.Mollification.Kernel
import DifferentialGeometry.Analysis.Sobolev.Tools.Translation
import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.ChartGeometry.GoodSetMeasure
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Product.Scalar
import DifferentialGeometry.Analysis.Spectral.Tensor.Variational.PreHilbert
import DifferentialGeometry.External.DeGiorgi.SobolevSpace.Approximation
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.HessianNorm
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian
import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.TensorRS.ChartTensorRSCovariantDerivativeAgreement
import DifferentialGeometry.Geometry.Connection.LeviCivita.Characterization.Uniqueness
import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Commutation.ParallelNaturality
import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.Lowering
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Identities.TensorThirdOrder
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.Inner
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.SlotCurry.Bound
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.SlotCurry.Parseval
import DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.RiemannianBundle
import DifferentialGeometry.Geometry.TensorField.Reindexing.CovariantSlot
import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Commutation.FirstOrder

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set FiberBundle NormedSpace Filter CovariantDerivative
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.TensorMetric (covariantTensorInnerPointwise tensorInnerPointwise
  lowerAllUpperIndices lowerAllUpperIndices_apply fiberNormSqComponent
  fiberNormSqSummand_eq_component_sq fiberNormSqSummand riemannianFiberNormSq
  tensorInnerPointwise_0s_eq_diag_sum_orthoFrame riemannianFiberNormSq_eq_tensorInnerPointwise
  tensor00Scalar tensor00Scalar_apply coframeS coframeS_apply
  riemannianFiberNormSq_eq_sum_componentS_sq riemannianFiberNormSq_succ_eq_sum_slot0Curry_of_frame
  riemannianFiberNormSq_slot0Curry_le_of_frame slot0Curry tensor0SToTensorRS tensor0SAsRS_apply
  riemannianFiberNormSq_eq_sum_fiberNormSqSummand_of_orthoFrame riemannianFiberNormSq_eq_sum_sliceNormSq
  riemannianFiberNormSq_nonneg
  coframeS_zero_eq_unitZeroSec slot0Curry_eq_tensor0SToTensorRS_curry_unitZeroSec)
open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma riemannianFiberNormSq_eq_sum_fiberNormSqSummand_of_orthoFrame
    (g : SmoothRiemannianMetric I M) (s : ℕ) (x : M) (S : TensorRSSpace 0 s I x)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (hn : n = Module.finrank ℝ (TangentSpace I x))
    (horth : ∀ i j : Fin n, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0) :
    riemannianFiberNormSq (I := I) (M := M) g 0 s x S =
      ∑ K : Fin 0 → Fin n, ∑ J : Fin s → Fin n,
        fiberNormSqSummand (I := I) (M := M) g x 0 s S n e K J := by
  exact DifferentialGeometry.TensorMetric.riemannianFiberNormSq_eq_sum_fiberNormSqSummand_of_orthoFrame
    (I := I) (M := M) g s x S e hn horth

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma curry_covGradBundleEquiv_unit
    (s : ℕ) (x : M) (Φ : TangentSpace I x →L[ℝ] TensorRSSpace 0 s I x)
    (v : TangentSpace I x) :
    tensor0SCurry (I := I) (M := M) s x
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          covGradBundleEquiv (I := I) (M := M) 0 s x Φ)
          (unitZeroSec (I := I) (M := M) x)) v =
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from Φ v)
        (unitZeroSec (I := I) (M := M) x) := by
  classical
  apply Tensor0SSpace.toModel_injective
  refine ContinuousMultilinearMap.ext (fun m => ?_)
  rw [show Tensor0SSpace.toModel
      (tensor0SCurry (I := I) (M := M) s x
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          covGradBundleEquiv (I := I) (M := M) 0 s x Φ)
          (unitZeroSec (I := I) (M := M) x)) v) m =
      Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          covGradBundleEquiv (I := I) (M := M) 0 s x Φ)
          (unitZeroSec (I := I) (M := M) x))
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x v) m) by
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using
      TensorMultilinear.tensor0S_curry_toModel_apply (I := I) (M := M)
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          covGradBundleEquiv (I := I) (M := M) 0 s x Φ)
          (unitZeroSec (I := I) (M := M) x))
        (tangentSpaceModelContinuousLinearEquiv (I := I) x v) m]
  rw [covGradBundleEquiv_apply_toModel (I := I) (M := M) 0 s x Φ
    (unitZeroSec (I := I) (M := M) x)
    (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x v) m)]
  simp only [Fin.cons_zero, Matrix.vecTail, ContinuousLinearEquiv.symm_apply_apply]
  rw [show (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x v) m ∘
      Fin.succ) = m from funext (fun j => by simp [Fin.cons_succ])]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma riemannianFiberNormSq_slot0Curry_covGradBundleEquiv_eq
    (g : SmoothRiemannianMetric I M) (s : ℕ) (x : M)
    (Φ : TangentSpace I x →L[ℝ] TensorRSSpace 0 s I x)
    {n : ℕ} (e : Fin n → TangentSpace I x) (K₀ : Fin 0 → Fin n)
    (hreprS : ∀ S : TensorRSSpace 0 s I x,
      riemannianFiberNormSq (I := I) (M := M) g 0 s x S =
        ∑ K : Fin 0 → Fin n, ∑ J : Fin s → Fin n,
          fiberNormSqSummand (I := I) (M := M) g x 0 s S n e K J)
    (a : Fin n) :
    riemannianFiberNormSq (I := I) (M := M) g 0 s x
        (slot0Curry (I := I) (M := M) g x s e K₀
          (covGradBundleEquiv (I := I) (M := M) 0 s x Φ) a) =
      riemannianFiberNormSq (I := I) (M := M) g 0 s x (Φ (e a)) := by
  classical
  rw [riemannianFiberNormSq_eq_sum_componentS_sq (I := I) (M := M) g x s e hreprS _ K₀,
    riemannianFiberNormSq_eq_sum_componentS_sq (I := I) (M := M) g x s e hreprS _ K₀]
  refine Finset.sum_congr rfl (fun J _ => ?_)
  congr 1
  unfold fiberNormSqComponent
  change Tensor0SSpace.eval
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
        slot0Curry (I := I) (M := M) g x s e K₀
          (covGradBundleEquiv (I := I) (M := M) 0 s x Φ) a)
        (coframeS (I := I) (M := M) g x 0 e K₀))
      (fun k => e (J k)) =
    Tensor0SSpace.eval
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from Φ (e a))
        (coframeS (I := I) (M := M) g x 0 e K₀))
      (fun k => e (J k))
  rw [slot0Curry_eq_tensor0SToTensorRS_curry_unitZeroSec (I := I) (M := M),
    tensor0SAsRS_apply (I := I) (M := M)]
  have hscalar : tensor00Scalar (I := I) (M := M) x
      (coframeS (I := I) (M := M) g x 0 e K₀) = 1 := by
    rw [tensor00Scalar_apply (I := I) (M := M) x _ (fun k : Fin 0 => k.elim0),
      coframeS_apply (I := I) (M := M) g x 0 e K₀]
    simp
  rw [hscalar, one_smul, coframeS_zero_eq_unitZeroSec (I := I) (M := M),
    curry_covGradBundleEquiv_unit (I := I) (M := M)]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma riemannianFiberNormSq_covGradBundleEquiv_eq_sum_frame
    (g : SmoothRiemannianMetric I M) (s : ℕ) (x : M)
    (Φ : TangentSpace I x →L[ℝ] TensorRSSpace 0 s I x)
    {n : ℕ} (e : Fin n → TangentSpace I x) (K₀ : Fin 0 → Fin n)
    (hreprS : ∀ S : TensorRSSpace 0 s I x,
      riemannianFiberNormSq (I := I) (M := M) g 0 s x S =
        ∑ K : Fin 0 → Fin n, ∑ J : Fin s → Fin n,
          fiberNormSqSummand (I := I) (M := M) g x 0 s S n e K J)
    (hreprSucc : ∀ S : TensorRSSpace 0 (s + 1) I x,
      riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x S =
        ∑ K : Fin 0 → Fin n, ∑ J : Fin (s + 1) → Fin n,
          fiberNormSqSummand (I := I) (M := M) g x 0 (s + 1) S n e K J) :
    riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
        (covGradBundleEquiv (I := I) (M := M) 0 s x Φ) =
      ∑ a : Fin n, riemannianFiberNormSq (I := I) (M := M) g 0 s x (Φ (e a)) := by
  classical
  rw [riemannianFiberNormSq_succ_eq_sum_slot0Curry_of_frame (I := I) (M := M) g s x e K₀
    hreprS hreprSucc (covGradBundleEquiv (I := I) (M := M) 0 s x Φ)]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  exact riemannianFiberNormSq_slot0Curry_covGradBundleEquiv_eq (I := I) (M := M) g s x Φ e K₀
    hreprS a

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma riemannianFiberNormSq_covGradBundleEquiv_le_card_mul
    (g : SmoothRiemannianMetric I M) (s : ℕ) (x : M)
    (Φ : TangentSpace I x →L[ℝ] TensorRSSpace 0 s I x) (b : ℝ)
    (hbound : ∀ v : TangentSpace I x, g.inner x v v = 1 →
      riemannianFiberNormSq (I := I) (M := M) g 0 s x (Φ v) ≤ b) :
    riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
        (covGradBundleEquiv (I := I) (M := M) 0 s x Φ) ≤
      (Module.finrank ℝ E : ℝ) * b := by
  classical
  let cd : InnerProductSpace.Core ℝ (TangentSpace I x) := g.toRiemannianMetric.toCore x
  have hc : ContinuousAt (fun v : TangentSpace I x => cd.inner v v) 0 :=
    g.toRiemannianMetric.continuousAt x
  have hbnd : Bornology.IsVonNBounded ℝ {v : TangentSpace I x |
      RCLike.re (cd.inner v v) < 1} :=
    g.toRiemannianMetric.isVonNBounded x
  let nag : NormedAddCommGroup (TangentSpace I x) :=
    cd.toNormedAddCommGroupOfTopology hc hbnd
  let ips : InnerProductSpace ℝ (TangentSpace I x) :=
    InnerProductSpace.ofCoreOfTopology cd hc hbnd
  set n : ℕ := Module.finrank ℝ (TangentSpace I x) with hn_def
  set eob : OrthonormalBasis (Fin n) ℝ (TangentSpace I x) := stdOrthonormalBasis ℝ _
    with heob_def
  set e : Fin n → TangentSpace I x := fun i => eob i with he_def
  have hinner_eq : ∀ u v : TangentSpace I x, (inner ℝ u v : ℝ) = g.inner x u v :=
    fun u v => rfl
  have horth : ∀ i j : Fin n, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    have horthb : Orthonormal ℝ (fun i : Fin n => eob i) := eob.orthonormal
    have hite := (orthonormal_iff_ite (𝕜 := ℝ) (E := TangentSpace I x)).mp horthb i j
    rw [he_def, ← hinner_eq (eob i) (eob j)]
    exact hite
  set K₀ : Fin 0 → Fin n := fun k => k.elim0 with hK₀
  have hreprS : ∀ S : TensorRSSpace 0 s I x,
      riemannianFiberNormSq (I := I) (M := M) g 0 s x S =
        ∑ K : Fin 0 → Fin n, ∑ J : Fin s → Fin n,
          fiberNormSqSummand (I := I) (M := M) g x 0 s S n e K J := by
    intro S; rfl
  have hreprSucc : ∀ S : TensorRSSpace 0 (s + 1) I x,
      riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x S =
        ∑ K : Fin 0 → Fin n, ∑ J : Fin (s + 1) → Fin n,
          fiberNormSqSummand (I := I) (M := M) g x 0 (s + 1) S n e K J := by
    intro S; rfl
  rw [riemannianFiberNormSq_covGradBundleEquiv_eq_sum_frame (I := I) (M := M) g s x Φ e K₀
    hreprS hreprSucc]
  have hper : ∀ a : Fin n,
      riemannianFiberNormSq (I := I) (M := M) g 0 s x (Φ (e a)) ≤ b := by
    intro a
    refine hbound (e a) ?_
    have := horth a a; rwa [ite_eq_left rfl] at this
  refine le_trans (Finset.sum_le_sum (fun a _ => hper a)) ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hfr : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl
  rw [hn_def, hfr]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma riemannianFiberNormSq_covGradBundleEquiv_symm_reading_eq_slot0Curry
    (g : SmoothRiemannianMetric I M) (s : ℕ) (x : M)
    (T : TensorRSSpace 0 (s + 1) I x)
    {n : ℕ} (e : Fin n → TangentSpace I x) (K₀ : Fin 0 → Fin n)
    (hreprS : ∀ S : TensorRSSpace 0 s I x,
      riemannianFiberNormSq (I := I) (M := M) g 0 s x S =
        ∑ K : Fin 0 → Fin n, ∑ J : Fin s → Fin n,
          fiberNormSqSummand (I := I) (M := M) g x 0 s S n e K J)
    (a : Fin n) :
    riemannianFiberNormSq (I := I) (M := M) g 0 s x
        ((covGradBundleEquiv (I := I) (M := M) 0 s x).symm T (e a)) =
      riemannianFiberNormSq (I := I) (M := M) g 0 s x
        (slot0Curry (I := I) (M := M) g x s e K₀ T a) := by
  have h := riemannianFiberNormSq_slot0Curry_covGradBundleEquiv_eq (I := I) (M := M)
    g s x ((covGradBundleEquiv (I := I) (M := M) 0 s x).symm T) e K₀ hreprS a
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  exact h.symm

omit [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma riemannianFiberNormSq_covGradBundleEquiv_symm_reading_le
    (g : SmoothRiemannianMetric I M) (s : ℕ) (x : M)
    (T : TensorRSSpace 0 (s + 1) I x)
    (B : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b)
    (hBorth : ∀ i j : Fin (Module.finrank ℝ E),
      g.inner x (B i x) (B j x) = if i = j then (1 : ℝ) else 0)
    (i : Fin (Module.finrank ℝ E)) :
    riemannianFiberNormSq (I := I) (M := M) g 0 s x
        ((covGradBundleEquiv (I := I) (M := M) 0 s x).symm T (B i x)) ≤
      riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x T := by
  classical
  set eC : Fin (Module.finrank ℝ E) → TangentSpace I x := fun j => B j x with heC_def
  have hnC : Module.finrank ℝ E = Module.finrank ℝ (TangentSpace I x) := rfl
  have horthC : ∀ a b : Fin (Module.finrank ℝ E),
      g.inner x (eC a) (eC b) = if a = b then (1 : ℝ) else 0 := fun a b => hBorth a b
  have hreprS : ∀ S : TensorRSSpace 0 s I x,
      riemannianFiberNormSq (I := I) (M := M) g 0 s x S =
        ∑ K : Fin 0 → Fin (Module.finrank ℝ E), ∑ J : Fin s → Fin (Module.finrank ℝ E),
          fiberNormSqSummand (I := I) (M := M) g x 0 s S
            (Module.finrank ℝ E) eC K J :=
    fun S => riemannianFiberNormSq_eq_sum_fiberNormSqSummand_of_orthoFrame
      (I := I) (M := M) g s x S eC hnC horthC
  rw [riemannianFiberNormSq_covGradBundleEquiv_symm_reading_eq_slot0Curry
    (I := I) (M := M) g s x T eC (fun k => k.elim0) hreprS i]
  rw [riemannianFiberNormSq_eq_sum_sliceNormSq (I := I) (M := M) g s x T eC hnC horthC]
  rw [slot0Curry_eq_tensor0SToTensorRS_curry_unitZeroSec (I := I) (M := M)]
  exact Finset.single_le_sum
    (f := fun a => riemannianFiberNormSq (I := I) (M := M) g 0 s x
      (tensor0SToTensorRS (I := I) (M := M) x
        (tensor0SCurry (I := I) (M := M) s x
          ((T : Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x)
            (unitZeroSec (I := I) (M := M) x)) (eC a))))
    (fun b _ => riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 s x _)
    (Finset.mem_univ i)

omit [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma riemannianFiberNormSq_succ_eq_sum_tensor0SCurry_of_orthoFrame
    (g : SmoothRiemannianMetric I M) (s : ℕ) (x : M)
    (T : TensorRSSpace 0 (s + 1) I x)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (hn : n = Module.finrank ℝ (TangentSpace I x))
    (horth : ∀ a b : Fin n, g.inner x (e a) (e b) = if a = b then (1 : ℝ) else 0) :
    riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x T =
      ∑ a : Fin n,
        riemannianFiberNormSq (I := I) (M := M) g 0 s x
          (tensor0SToTensorRS (I := I) (M := M) x
            (tensor0SCurry (I := I) (M := M) s x
              ((T : Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x)
                (unitZeroSec (I := I) (M := M) x)) (e a))) := by
  exact riemannianFiberNormSq_eq_sum_sliceNormSq (I := I) (M := M) g s x T e hn horth

end Elliptic
end Analysis
end DifferentialGeometry

end
