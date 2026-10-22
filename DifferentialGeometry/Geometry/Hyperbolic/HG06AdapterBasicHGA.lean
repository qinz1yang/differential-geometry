import Batteries.Data.BitVec.Lemmas
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.InnerProductSpace.ConformalLinearMap
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Set.Pairwise.Chain
import Mathlib.Dynamics.Ergodic.Action.Regular
import Mathlib.Dynamics.Ergodic.Conservative
import Mathlib.Geometry.Manifold.Submersion
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Schreier
import Mathlib.LinearAlgebra.QuadraticForm.Real
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.MeasureTheory.Measure.ContinuousPreimage
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Topology.MetricSpace.Cover
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.Uniformizable
import DifferentialGeometry.Geometry.Curvature.Metric.SectionalIdentity
import DifferentialGeometry.Geometry.Hyperbolic.IsometryDiffeomorph
import DifferentialGeometry.Geometry.Hyperbolic.TruncationEnds
import DifferentialGeometry.Geometry.Metric.Approximation.Maps
import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.RawRestriction
import DifferentialGeometry.Topology.Manifold.OpenEmbeddingPartialDiffeomorphHGA

set_option autoImplicit false

noncomputable section

open Set TopologicalSpace
open DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Hyperbolic

universe u v

theorem truncation_count_eq_endCount_HGA {H : FiniteVolumeHyperbolicModel.{u}}
    (Tr : HyperbolicTruncation H) :
    ((Tr.count : ℕ) : ℕ∞) = Geometry.Topology.endCount H.Carrier :=
  Tr.endCount_eq_count.symm

theorem truncation_count_le_iff_endCount_le_HGA
    {H : FiniteVolumeHyperbolicModel.{u}} {H' : FiniteVolumeHyperbolicModel.{v}}
    (Tr : HyperbolicTruncation H) (Tr' : HyperbolicTruncation H') :
    Tr.count ≤ Tr'.count ↔
      Geometry.Topology.endCount H.Carrier ≤ Geometry.Topology.endCount H'.Carrier := by
  rw [Tr.endCount_eq_count, Tr'.endCount_eq_count]
  exact ENat.natCast_le_natCast.symm

def ckErr_HGA (H : FiniteVolumeHyperbolicModel.{u}) {N : Type v} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (g' : SmoothRiemannianMetric (𝓡 3) N) (c : ℝ) (f : H.Carrier → N) (k : ℕ)
    (p : H.Carrier) : ℝ :=
  tensor0SFiberNorm H.metric p (2 + k)
    (iteratedMetricCovariantDerivative H.metric 2
      (fun q : H.Carrier =>
        ((continuousMultilinearCurryFin1 ℝ (TangentSpace (𝓡 3) q) ℝ).symm.toContinuousLinearMap.comp
          (c • localPullInner g' f q - H.metric.inner q)).uncurryLeft) k p)

theorem curvature_identity_HGA (H : FiniteVolumeHyperbolicModel.{u})
    (x : H.Carrier) (v w : TangentSpace (𝓡 3) x) :
    Curvature.metricRm04StandardAt H.metric x v w w v =
      (-1 / 4 : ℝ) * (H.metric.inner x v v * H.metric.inner x w w -
        H.metric.inner x v w * H.metric.inner x v w) := by
  simpa only [neg_div] using
    Curvature.metricRm04StandardAt_eq_of_sectionalCurvature_eq
      H.metric (-(1 / 4 : ℝ)) x (H.curvature x) v w

private theorem metricDerivNorm_pullbackMetricOn_eq_ckErr_HGA
    (H : FiniteVolumeHyperbolicModel.{u}) (H' : FiniteVolumeHyperbolicModel.{v})
    (Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) H.Carrier H'.Carrier ∞)
    (f : H.Carrier → H'.Carrier) (hΦf : (Φ : H.Carrier → H'.Carrier) = f) (a : ℕ)
    (x : (⟨Φ.source, Φ.open_source⟩ : Opens H.Carrier)) :
    CheegerGromovCompactness.metricDerivNorm a
      (DifferentialGeometry.PartialDiffeomorph.pullbackMetricOn Φ
        ⟨Φ.source, Φ.open_source⟩ Set.Subset.rfl H'.metric)
      (H.metric.restrictOpen ⟨Φ.source, Φ.open_source⟩)
      (H.metric.restrictOpen ⟨Φ.source, Φ.open_source⟩) x =
    ckErr_HGA H H'.metric 1 f a (x : H.Carrier) := by
  let A : (p : H.Carrier) → Tensor0SSpace 2 (𝓡 3) p := fun p =>
    ((continuousMultilinearCurryFin1 ℝ (TangentSpace (𝓡 3) p) ℝ).symm.toContinuousLinearMap.comp
      ((1 : ℝ) • localPullInner H'.metric f p - H.metric.inner p)).uncurryLeft
  have hA : ∀ (y : (⟨Φ.source, Φ.open_source⟩ : Opens H.Carrier))
      (v : Fin 2 → TangentSpace (𝓡 3) y),
      (metricTensorField (DifferentialGeometry.PartialDiffeomorph.pullbackMetricOn Φ
          ⟨Φ.source, Φ.open_source⟩ Set.Subset.rfl H'.metric) -
        metricTensorField (H.metric.restrictOpen ⟨Φ.source, Φ.open_source⟩)) y v =
        A (y : H.Carrier) v := by
    intro y v
    simp only [ContMDiffSection.coe_sub, Pi.sub_apply, Tensor0SSpace.sub_apply,
      metricTensorField_apply, DifferentialGeometry.PartialDiffeomorph.pullbackMetricOn_inner,
      SmoothRiemannianMetric.restrictOpen_inner]
    change _ = (((1 : ℝ) • localPullInner H'.metric f (y : H.Carrier) -
      H.metric.inner (y : H.Carrier) : TangentSpace (𝓡 3) (y : H.Carrier) →L[ℝ]
        TangentSpace (𝓡 3) (y : H.Carrier) →L[ℝ] ℝ) (v 0)) (v 1)
    rw [← hΦf]
    simp only [one_smul]
    rfl
  exact CheegerGromovCompactness.metricDerivNorm_eq_raw_on_open H.metric
    ⟨Φ.source, Φ.open_source⟩ _ A hA a x

theorem isMetricApproximationOnBall_of_ckErr_HGA
    (H : FiniteVolumeHyperbolicModel.{u}) (H' : FiniteVolumeHyperbolicModel.{v}) (o : H.Carrier)
    {ξ c : ℝ} (hξ : 0 < ξ) (hc0 : 0 ≤ c) (N : ℕ)
    (hc : (∑ a ∈ Finset.range (N + 1), ((a.factorial : ℝ))⁻¹) * c < ξ)
    (U : Opens H.Carrier) (f : H.Carrier → H'.Carrier)
    (hball : riemannianClosedBallOf H.metric o ξ⁻¹ ⊆ U)
    (hcm : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U)
    (hemb : _root_.Manifold.IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => f x))
    (herr : ∀ a : ℕ, a ≤ N → ∀ p ∈ riemannianClosedBallOf H.metric o ξ⁻¹,
      ckErr_HGA H H'.metric 1 f a p ≤ c) :
    isMetricApproximationOnBall (fun y : (U : Set H.Carrier) => f y) H.metric H'.metric o
      ξ⁻¹ N ξ := by
  have : Nonempty H.Carrier := ⟨o⟩
  obtain ⟨Φ, hsrc, -, hΦf⟩ :=
    DifferentialGeometry.Topology.Manifold.partialDiffeomorph_of_open_smooth_embedding_HGA
      U f hcm hemb
  have hKsrc : riemannianClosedBallOf H.metric o ξ⁻¹ ⊆ Φ.source := hsrc ▸ hball
  refine ⟨inv_pos.mpr hξ, hball, Φ, ⟨hKsrc, ?_⟩, fun y _ => congrFun hΦf y⟩
  have hsum : DifferentialGeometry.PartialDiffeomorph.metricCkErrorOn Φ
      (riemannianClosedBallOf H.metric o ξ⁻¹) N H.metric H'.metric ≤
      ∑ a ∈ Finset.range (N + 1), ((a.factorial : ℝ≥0∞))⁻¹ * ENNReal.ofReal c := by
    unfold DifferentialGeometry.PartialDiffeomorph.metricCkErrorOn
      CheegerGromovCompactness.metricCkENormOn
    apply Finset.sum_le_sum
    intro a ha
    gcongr
    refine iSup₂_le fun x hx => ?_
    rw [metricDerivNorm_pullbackMetricOn_eq_ckErr_HGA H H' Φ f hΦf a x]
    exact ENNReal.ofReal_le_ofReal
      (herr a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)) (x : H.Carrier) hx)
  refine hsum.trans_lt ?_
  have h1 : ∀ a ∈ Finset.range (N + 1), ((a.factorial : ℝ≥0∞))⁻¹ * ENNReal.ofReal c =
      ENNReal.ofReal (((a.factorial : ℝ))⁻¹ * c) := by
    intro a _
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_natCast]
  rw [Finset.sum_congr rfl h1, ← ENNReal.ofReal_sum_of_nonneg (fun a _ => by positivity),
    ← Finset.sum_mul]
  exact (ENNReal.ofReal_lt_ofReal_iff hξ).2 hc

theorem sum_inv_factorial_lt_three_HGA (N : ℕ) :
    ∑ a ∈ Finset.range (N + 1), ((a.factorial : ℝ))⁻¹ < 3 := by
  have h := Real.sum_le_exp_of_nonneg (x := 1) zero_le_one (N + 1)
  have h1 : ∑ a ∈ Finset.range (N + 1), ((a.factorial : ℝ))⁻¹ =
      ∑ i ∈ Finset.range (N + 1), (1 : ℝ) ^ i / (i.factorial : ℝ) := by
    simp
  rw [h1]
  exact h.trans_lt (Real.exp_one_lt_d9.trans (by norm_num))

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem riemannian_isometry_of_dist_isometry_HGA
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
      (-1 / 4 : ℝ) (by norm_num) H.complete H'.complete (curvature_identity_HGA H)
      (curvature_identity_HGA H') a
  refine ⟨e, hea, fun p => ?_⟩
  ext v w
  rw [localPullInner_apply]
  exact hinner p v w

end DifferentialGeometry.Geometry.Hyperbolic
