import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspCurvatureCV.ConnectionErrorBall
import DifferentialGeometry.Geometry.Curvature.FiniteNumeratorTransfer
import DifferentialGeometry.Geometry.Curvature.ScalarPerturbation
import DifferentialGeometry.Geometry.Curvature.Metric.ConstantRicci
import DifferentialGeometry.Geometry.Curvature.RicciRestriction
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
import DifferentialGeometry.Geometry.Thurston.ConstantCurvatureAtlas

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

section ConstantCurvature

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M]

theorem ricciSharp_eq_of_constSec_HN {g : SmoothRiemannianMetric (𝓡 3) M} {κ : ℝ}
    (hg : DifferentialGeometry.Geometry.HasConstantSectionalCurvature g κ) (x : M) (v : TangentSpace (𝓡 3) x) :
    ricciSharp g x v = (2 * κ) • v := by
  apply SmoothRiemannianMetric.eq_of_inner_eq g
  intro w
  rw [inner_ricciSharp, ricci_of_op g x κ
    (DifferentialGeometry.Geometry.riemannOp_eq_smul_of_hasConstantSectionalCurvature hg x) v w,
    map_smul, smul_apply, smul_eq_mul, finrank_euclideanSpace_fin]
  norm_num

theorem ricciSharp_restrictOpen_eq_of_constSec_HN {g : SmoothRiemannianMetric (𝓡 3) M} {κ : ℝ}
    (hg : DifferentialGeometry.Geometry.HasConstantSectionalCurvature g κ) (U : TopologicalSpace.Opens M) (x : U)
    (v : TangentSpace (𝓡 3) x) :
    ricciSharp (g.restrictOpen U) x v = (2 * κ) • v := by
  have h := ricciSharp_restrictOpen g U x v
  rw [mfderiv_subtype_val_apply, mfderiv_subtype_val_apply] at h
  exact h.trans (ricciSharp_eq_of_constSec_HN hg (x : M) v)

theorem metricScalarAt_restrictOpen_of_constSec_HN {g : SmoothRiemannianMetric (𝓡 3) M} {κ : ℝ}
    (hg : DifferentialGeometry.Geometry.HasConstantSectionalCurvature g κ) (U : TopologicalSpace.Opens M)
    (x : U) : metricScalarAt (g.restrictOpen U) x = 6 * κ := by
  have hlin : (ricciSharp (g.restrictOpen U) x).toLinearMap =
      (2 * κ) • (LinearMap.id : TangentSpace (𝓡 3) x →ₗ[ℝ] TangentSpace (𝓡 3) x) := by
    ext v
    exact ricciSharp_restrictOpen_eq_of_constSec_HN hg U x v
  rw [metricScalar_eq_trace_ricciSharp, hlin, map_smul, LinearMap.trace_id]
  change 2 * κ * (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) = 6 * κ
  rw [finrank_euclideanSpace_fin]
  ring

theorem sqrt_ricciSharp_restrictOpen_le_of_constSec_HN {g : SmoothRiemannianMetric (𝓡 3) M}
    {κ : ℝ} (hg : DifferentialGeometry.Geometry.HasConstantSectionalCurvature g κ) (U : TopologicalSpace.Opens M)
    (x : U) (v : TangentSpace (𝓡 3) x) :
    Real.sqrt ((g.restrictOpen U).inner x (ricciSharp (g.restrictOpen U) x v)
        (ricciSharp (g.restrictOpen U) x v)) ≤
      |2 * κ| * Real.sqrt ((g.restrictOpen U).inner x v v) := by
  have hq : (g.restrictOpen U).inner x ((2 * κ) • v) ((2 * κ) • v) =
      (2 * κ) * (2 * κ) * (g.restrictOpen U).inner x v v := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  rw [ricciSharp_restrictOpen_eq_of_constSec_HN hg U x v, hq,
    Real.sqrt_mul' _ (metric_inner_self_nonneg _ _ _), Real.sqrt_mul_self_eq_abs]

end ConstantCurvature

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}

theorem PersistentHyperbolicCores.metricDerivNorm_ball_le_HN
    (cores : PersistentHyperbolicCores F K) (i : Fin cores.count) (t : ℝ) (ht : cores.start ≤ t)
    (hacc : cores.accuracy t < 1) (x : ↥(cores.ballOpen_BD i t)) (k : ℕ) (hk : k ≤ 2) :
    metricDerivNorm k (cores.pulledMetric_BD i t ht hacc) (cores.refMetric_BD i t)
      (cores.refMetric_BD i t) x ≤ cores.accuracy t := by
  have hpos : 0 < cores.accuracy t := cores.accuracy_pos t ht
  have h2 : 2 ≤ ⌈(cores.accuracy t)⁻¹⌉₊ := by
    have h1 : ((1 : ℕ) : ℝ) < (cores.accuracy t)⁻¹ := by
      rw [Nat.cast_one]
      exact one_lt_inv₀ hpos |>.mpr hacc
    exact Nat.lt_ceil.mpr h1
  have hme := cores.metric_error i t ht k (le_max_of_le_right (hk.trans h2)) x.1 x.2
  have hrestr := tensor0SFiberNorm_iteratedMetricCovariantDerivative_restrictOpen
    (cores.model i).metric (cores.ballOpen_BD i t) (s := 2)
    (fun p : (cores.model i).Carrier =>
      ((continuousMultilinearCurryFin1 ℝ (TangentSpace (𝓡 3) p) ℝ).symm.toContinuousLinearMap.comp
        ((t⁻¹ : ℝ) • localPullInner (I := 𝓡 3) (J := 𝓡 3) (postMetric F.observation t)
          (cores.map i t ht) p - (cores.model i).metric.inner p)).uncurryLeft) k x
  rw [← hrestr] at hme
  have hdiff : finiteMetricDifference (cores.pulledMetric_BD i t ht hacc)
      (cores.refMetric_BD i t) = fun z : ↥(cores.ballOpen_BD i t) =>
        Tensor0SSpace.ofModel (I := 𝓡 3) (x := z)
          (Tensor0SSpace.toModel
            (((continuousMultilinearCurryFin1 ℝ
              (TangentSpace (𝓡 3) (z : (cores.model i).Carrier)) ℝ).symm.toContinuousLinearMap.comp
                ((t⁻¹ : ℝ) • localPullInner (postMetric F.observation t)
                  (cores.map i t ht) (z : (cores.model i).Carrier) -
                (cores.model i).metric.inner (z : (cores.model i).Carrier))).uncurryLeft)) :=
    cores.ballError_eq_CV i t ht hacc
  rw [← finiteMetricDifference_norm_eq, hdiff]
  exact hme.le

theorem PersistentHyperbolicCores.metricScalarAt_pulled_HN
    (cores : PersistentHyperbolicCores F K) (i : Fin cores.count) (t : ℝ) (ht : cores.start ≤ t)
    (hacc : cores.accuracy t < 1) (x : ↥(cores.ballOpen_BD i t)) :
    metricScalarAt (cores.pulledMetric_BD i t ht hacc) x =
      t * metricScalarAt (postMetric F.observation t) (cores.map i t ht x.1) := by
  unfold PersistentHyperbolicCores.pulledMetric_BD
  rw [metricScalarAt_scaleMetric, metricScalarAt_localPull, inv_inv]
  rfl

theorem scalar_perturbation_constant_lt_HN {a : ℝ} (ha : a ≤ 1 / 2000) :
    3 * ((240 * 3 * a + a * (1 / 2)) / (1 - a)) < 3 / 2 := by
  have hden : 0 < 1 - a := by linarith
  have h : (240 * 3 * a + a * (1 / 2)) / (1 - a) < 1 / 2 := by
    rw [div_lt_iff₀ hden]
    linarith
  linarith

theorem PersistentHyperbolicCores.scalar_pulled_neg_HN
    (cores : PersistentHyperbolicCores F K) (i : Fin cores.count) (t : ℝ) (ht : cores.start ≤ t)
    (hacc : cores.accuracy t < 1) (h2000 : cores.accuracy t ≤ 1 / 2000)
    (x : ↥(cores.ballOpen_BD i t)) :
    metricScalarAt (cores.pulledMetric_BD i t ht hacc) x < 0 := by
  have hpos : 0 < cores.accuracy t := cores.accuracy_pos t ht
  have hsec : DifferentialGeometry.Geometry.HasConstantSectionalCurvature (cores.model i).metric (-(1 / 4 : ℝ)) :=
    (cores.model i).curvature
  have hbound := abs_scalar_curvature_sub_le_of_small_metric_derivatives
    (cores.pulledMetric_BD i t ht hacc) (cores.refMetric_BD i t) x (cores.accuracy t)
    (by linarith) (cores.metricDerivNorm_ball_le_HN i t ht hacc x) (1 / 2)
    (fun v => by
      have h := sqrt_ricciSharp_restrictOpen_le_of_constSec_HN hsec (cores.ballOpen_BD i t) x v
      norm_num at h ⊢
      exact h)
  have href : metricScalarAt (cores.refMetric_BD i t) x = -(3 / 2) := by
    rw [metricScalarAt_restrictOpen_of_constSec_HN hsec]
    norm_num
  rw [href, finrank_euclideanSpace_fin] at hbound
  have hc := scalar_perturbation_constant_lt_HN h2000
  push_cast at hbound
  linarith [(abs_le.mp hbound).2]

theorem PersistentHyperbolicCores.scalar_neg_on_collar_of_accuracy_HN
    (cores : PersistentHyperbolicCores F K) (i : Fin cores.count) {s : ℝ}
    (hs : cores.start ≤ s) (hacc : cores.accuracy s ≤ 1 / 2000) :
    ∀ p ∈ cores.map i s hs '' riemannianBallOf (cores.model i).metric (cores.model i).basepoint
      (cores.accuracy s)⁻¹, metricScalarAt (postMetric F.observation s) p < 0 := by
  rintro p ⟨x, hx, rfl⟩
  have hacc1 : cores.accuracy s < 1 := by linarith
  have h := cores.scalar_pulled_neg_HN i s hs hacc1 hacc ⟨x, hx⟩
  rw [cores.metricScalarAt_pulled_HN i s hs hacc1] at h
  exact neg_of_mul_neg_right h (cores.start_pos.trans_le hs).le

end DifferentialGeometry.RicciFlow.LongTime
