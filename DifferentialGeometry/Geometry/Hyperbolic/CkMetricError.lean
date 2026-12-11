module

public import Batteries.Data.BitVec.Lemmas
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.InnerProductSpace.ConformalLinearMap
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Nat.Nth
public import Mathlib.Order.Preorder.PairwiseChain
public import Mathlib.Dynamics.Ergodic.Action.Regular
public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.Geometry.Manifold.Submersion
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Schreier
public import Mathlib.LinearAlgebra.QuadraticForm.Real
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.MeasureTheory.Group.ModularCharacter
public import Mathlib.MeasureTheory.Measure.ContinuousPreimage
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
public import Mathlib.Topology.MetricSpace.Cover
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.UniformSpace.Uniformizable
public import DifferentialGeometry.Geometry.Curvature.Metric.SectionalIdentity
public import DifferentialGeometry.Geometry.Hyperbolic.IsometryDiffeomorph
public import DifferentialGeometry.Geometry.Hyperbolic.TruncationEnds
public import DifferentialGeometry.Geometry.Metric.Approximation.Maps
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.RawRestriction
public import DifferentialGeometry.Topology.Manifold.OpenEmbeddingPartialDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set TopologicalSpace
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Hyperbolic

universe u v

theorem truncation_count_eq_endCount {H : FiniteVolumeHyperbolicModel.{u}}
    (Tr : HyperbolicTruncation H) :
    ((Tr.count : ℕ) : ℕ∞) = DifferentialGeometry.Topology.Ends.endCount H.Carrier :=
  Tr.endCount_eq_count.symm

theorem truncation_count_le_iff_endCount_le
    {H : FiniteVolumeHyperbolicModel.{u}} {H' : FiniteVolumeHyperbolicModel.{v}}
    (Tr : HyperbolicTruncation H) (Tr' : HyperbolicTruncation H') :
    Tr.count ≤ Tr'.count ↔
      DifferentialGeometry.Topology.Ends.endCount H.Carrier ≤ DifferentialGeometry.Topology.Ends.endCount H'.Carrier := by
  rw [Tr.endCount_eq_count, Tr'.endCount_eq_count]
  exact ENat.natCast_le_natCast.symm

def ckErr (H : FiniteVolumeHyperbolicModel.{u}) {N : Type v} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (g' : SmoothRiemannianMetric (𝓡 3) N) (c : ℝ) (f : H.Carrier → N) (k : ℕ)
    (p : H.Carrier) : ℝ :=
  DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SFiberNorm H.metric p (2 + k)
    (iteratedMetricCovariantDerivative H.metric 2
      (fun q : H.Carrier =>
        ((continuousMultilinearCurryFin1 ℝ (TangentSpace (𝓡 3) q) ℝ).symm.toContinuousLinearMap.comp
          (c • localPullInner g' f q - H.metric.inner q)).uncurryLeft) k p)

theorem curvature_identity (H : FiniteVolumeHyperbolicModel.{u})
    (x : H.Carrier) (v w : TangentSpace (𝓡 3) x) :
    Curvature.metricRm04StandardAt H.metric x v w w v =
      (-1 / 4 : ℝ) * (H.metric.inner x v v * H.metric.inner x w w -
        H.metric.inner x v w * H.metric.inner x v w) := by
  simpa only [neg_div] using
    Curvature.metricRm04StandardAt_eq_of_sectionalCurvature_eq
      H.metric (-(1 / 4 : ℝ)) x (H.curvature x) v w

private theorem metricDerivNorm_pullbackMetricOn_eq_ckErr
    (H : FiniteVolumeHyperbolicModel.{u}) (H' : FiniteVolumeHyperbolicModel.{v})
    (Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) H.Carrier H'.Carrier ∞)
    (f : H.Carrier → H'.Carrier) (hΦf : (Φ : H.Carrier → H'.Carrier) = f) (a : ℕ)
    (x : (⟨Φ.source, Φ.open_source⟩ : Opens H.Carrier)) :
    DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm a
      (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn Φ
        ⟨Φ.source, Φ.open_source⟩ Set.Subset.rfl H'.metric)
      (H.metric.restrictOpen ⟨Φ.source, Φ.open_source⟩)
      (H.metric.restrictOpen ⟨Φ.source, Φ.open_source⟩) x =
    ckErr H H'.metric 1 f a (x : H.Carrier) := by
  let A : (p : H.Carrier) → TensorField.Tensor0SSpace 2 (𝓡 3) p := fun p =>
    ((continuousMultilinearCurryFin1 ℝ (TangentSpace (𝓡 3) p) ℝ).symm.toContinuousLinearMap.comp
      ((1 : ℝ) • localPullInner H'.metric f p - H.metric.inner p)).uncurryLeft
  have hA : ∀ (y : (⟨Φ.source, Φ.open_source⟩ : Opens H.Carrier))
      (v : Fin 2 → TangentSpace (𝓡 3) y),
      (metricTensorField (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn Φ
          ⟨Φ.source, Φ.open_source⟩ Set.Subset.rfl H'.metric) -
        metricTensorField (H.metric.restrictOpen ⟨Φ.source, Φ.open_source⟩)) y v =
        A (y : H.Carrier) v := by
    intro y v
    simp only [ContMDiffSection.coe_sub, Pi.sub_apply, TensorField.Tensor0SSpace.sub_apply,
      metricTensorField_apply, DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn_inner,
      SmoothRiemannianMetric.restrictOpen_inner]
    change _ = (((1 : ℝ) • localPullInner H'.metric f (y : H.Carrier) -
      H.metric.inner (y : H.Carrier) : TangentSpace (𝓡 3) (y : H.Carrier) →L[ℝ]
        TangentSpace (𝓡 3) (y : H.Carrier) →L[ℝ] ℝ) (v 0)) (v 1)
    rw [← hΦf]
    simp only [one_smul]
    rfl
  exact DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.metricDerivNorm_eq_raw_on_open H.metric
    ⟨Φ.source, Φ.open_source⟩ _ A hA a x

theorem isMetricApproximationOnBall_of_ckErr
    (H : FiniteVolumeHyperbolicModel.{u}) (H' : FiniteVolumeHyperbolicModel.{v}) (o : H.Carrier)
    {ξ c : ℝ} (hξ : 0 < ξ) (hc0 : 0 ≤ c) (N : ℕ)
    (hc : (∑ a ∈ Finset.range (N + 1), ((a.factorial : ℝ))⁻¹) * c < ξ)
    (U : Opens H.Carrier) (f : H.Carrier → H'.Carrier)
    (hball : riemannianClosedBallOf H.metric o ξ⁻¹ ⊆ U)
    (hcm : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U)
    (hemb : _root_.Manifold.IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => f x))
    (herr : ∀ a : ℕ, a ≤ N → ∀ p ∈ riemannianClosedBallOf H.metric o ξ⁻¹,
      ckErr H H'.metric 1 f a p ≤ c) :
    isMetricApproximationOnBall (fun y : (U : Set H.Carrier) => f y) H.metric H'.metric o
      ξ⁻¹ N ξ := by
  have : Nonempty H.Carrier := ⟨o⟩
  obtain ⟨Φ, hsrc, -, hΦf⟩ :=
    DifferentialGeometry.Topology.Manifold.partialDiffeomorph_of_open_smooth_embedding
      U f hcm hemb
  have hKsrc : riemannianClosedBallOf H.metric o ξ⁻¹ ⊆ Φ.source := hsrc ▸ hball
  refine ⟨inv_pos.mpr hξ, hball, Φ, ?_, fun y _ => congrFun hΦf y⟩
  refine DifferentialGeometry.Geometry.Metric.Approximation.PartialDiffeomorph.isMetricApproximationOn_of_metricCkErrorOn_le
    (Φ := Φ) (K := riemannianClosedBallOf H.metric o ξ⁻¹) (k := N) (ε := fun _ => c)
    (ξ := ξ) (g := H.metric) (h := H'.metric) hKsrc (fun _ _ => hc0) ?_ ?_
  · simpa only [Finset.sum_mul] using hc
  · intro a ha
    dsimp only [DifferentialGeometry.Geometry.Metric.Approximation.PartialDiffeomorph.metricDerivErrorOn]
    refine iSup₂_le fun x hx => ?_
    rw [metricDerivNorm_pullbackMetricOn_eq_ckErr H H' Φ f hΦf a x]
    exact ENNReal.ofReal_le_ofReal (herr a ha (x : H.Carrier) hx)

theorem sum_inv_factorial_lt_three (N : ℕ) :
    ∑ a ∈ Finset.range (N + 1), ((a.factorial : ℝ))⁻¹ < 3 := by
  have h := Real.sum_le_exp_of_nonneg (x := 1) zero_le_one (N + 1)
  have h1 : ∑ a ∈ Finset.range (N + 1), ((a.factorial : ℝ))⁻¹ =
      ∑ i ∈ Finset.range (N + 1), (1 : ℝ) ^ i / (i.factorial : ℝ) := by
    simp
  rw [h1]
  exact h.trans_lt (Real.exp_one_lt_d9.trans (by norm_num))

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem riemannian_isometry_of_dist_isometry
    (H : FiniteVolumeHyperbolicModel.{u}) (H' : FiniteVolumeHyperbolicModel.{v}) :
    letI : TopologicalSpace.MetrizableSpace H.Carrier := Manifold.metrizableSpace (𝓡 3) H.Carrier
    letI : PseudoMetricSpace H.Carrier := H.metric.toPseudoMetricSpace
    letI : MetricSpace H.Carrier := MetricSpace.ofT0PseudoMetricSpace H.Carrier
    letI : TopologicalSpace.MetrizableSpace H'.Carrier :=
      Manifold.metrizableSpace (𝓡 3) H'.Carrier
    letI : PseudoMetricSpace H'.Carrier := H'.metric.toPseudoMetricSpace
    letI : MetricSpace H'.Carrier := MetricSpace.ofT0PseudoMetricSpace H'.Carrier
    ∀ a : H.Carrier ≃ᵢ H'.Carrier, ∃ e : H.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ H'.Carrier,
      (∀ x, e x = a x) ∧ ∀ p, localPullInner H'.metric e p = H.metric.inner p := by
  let _ : TopologicalSpace.MetrizableSpace H.Carrier := Manifold.metrizableSpace (𝓡 3) H.Carrier
  let _ : PseudoMetricSpace H.Carrier := H.metric.toPseudoMetricSpace
  let _ : MetricSpace H.Carrier := MetricSpace.ofT0PseudoMetricSpace H.Carrier
  let _ : TopologicalSpace.MetrizableSpace H'.Carrier := Manifold.metrizableSpace (𝓡 3) H'.Carrier
  let _ : PseudoMetricSpace H'.Carrier := H'.metric.toPseudoMetricSpace
  let _ : MetricSpace H'.Carrier := MetricSpace.ofT0PseudoMetricSpace H'.Carrier
  intro a
  obtain ⟨e, hea, hinner⟩ :=
    exists_diffeomorph_eq_isometryEquiv_of_constant_negative_curvature H.metric H'.metric
      (-1 / 4 : ℝ) (by norm_num) H.complete H'.complete (curvature_identity H)
      (curvature_identity H') a
  refine ⟨e, hea, fun p => ?_⟩
  ext v w
  rw [localPullInner_apply]
  exact hinner p v w

end DifferentialGeometry.Geometry.Hyperbolic
