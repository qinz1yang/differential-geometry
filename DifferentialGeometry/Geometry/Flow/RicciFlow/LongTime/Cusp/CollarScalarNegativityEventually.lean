module

public import DifferentialGeometry.Geometry.Curvature.Dimension.ConstantSectional
public import DifferentialGeometry.Geometry.Curvature.FiniteNumeratorTransfer
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspCurvature.ConnectionErrorBall
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.MeridianTop

public section

section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

section ConstantCurvature

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M]

theorem ricciSharp_eq_of_constSec {g : SmoothRiemannianMetric (𝓡 3) M} {κ : ℝ}
    (hg : DifferentialGeometry.Geometry.HasConstantSectionalCurvature g κ) (x : M) (v : TangentSpace (𝓡 3) x) :
    ricciSharp g x v = (2 * κ) • v := by
  have h := ricciSharp_eq_smul_of_hasConstantSectionalCurvature (I := 𝓡 3) (M := M) hg x v
  rw [finrank_euclideanSpace_fin] at h
  norm_num at h
  exact h

theorem ricciSharp_restrictOpen_eq_of_constSec {g : SmoothRiemannianMetric (𝓡 3) M} {κ : ℝ}
    (hg : DifferentialGeometry.Geometry.HasConstantSectionalCurvature g κ) (U : TopologicalSpace.Opens M) (x : U)
    (v : TangentSpace (𝓡 3) x) :
    ricciSharp (g.restrictOpen U) x v = (2 * κ) • v := by
  have h := ricciSharp_restrictOpen g U x v
  rw [mfderiv_subtype_val_apply, mfderiv_subtype_val_apply] at h
  exact h.trans (ricciSharp_eq_of_constSec hg (x : M) v)

theorem metricScalarAt_restrictOpen_of_constSec {g : SmoothRiemannianMetric (𝓡 3) M} {κ : ℝ}
    (hg : DifferentialGeometry.Geometry.HasConstantSectionalCurvature g κ) (U : TopologicalSpace.Opens M)
    (x : U) : metricScalarAt (g.restrictOpen U) x = 6 * κ := by
  have hlin : (ricciSharp (g.restrictOpen U) x).toLinearMap =
      (2 * κ) • (LinearMap.id : TangentSpace (𝓡 3) x →ₗ[ℝ] TangentSpace (𝓡 3) x) := by
    ext v
    exact ricciSharp_restrictOpen_eq_of_constSec hg U x v
  rw [metricScalar_eq_trace_ricciSharp, hlin, map_smul, LinearMap.trace_id]
  change 2 * κ * (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) = 6 * κ
  rw [finrank_euclideanSpace_fin]
  ring

theorem sqrt_ricciSharp_restrictOpen_le_of_constSec {g : SmoothRiemannianMetric (𝓡 3) M}
    {κ : ℝ} (hg : DifferentialGeometry.Geometry.HasConstantSectionalCurvature g κ) (U : TopologicalSpace.Opens M)
    (x : U) (v : TangentSpace (𝓡 3) x) :
    Real.sqrt ((g.restrictOpen U).inner x (ricciSharp (g.restrictOpen U) x v)
        (ricciSharp (g.restrictOpen U) x v)) ≤
      |2 * κ| * Real.sqrt ((g.restrictOpen U).inner x v v) := by
  have hq : (g.restrictOpen U).inner x ((2 * κ) • v) ((2 * κ) • v) =
      (2 * κ) * (2 * κ) * (g.restrictOpen U).inner x v v := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  rw [ricciSharp_restrictOpen_eq_of_constSec hg U x v, hq,
    Real.sqrt_mul' _ (metric_inner_self_nonneg _ _ _), Real.sqrt_mul_self_eq_abs]

end ConstantCurvature

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}

theorem PersistentHyperbolicCores.metricDerivNorm_ball_le
    (cores : PersistentHyperbolicCores F K) (i : Fin cores.count) (t : ℝ) (ht : cores.start ≤ t)
    (hacc : cores.accuracy t < 1) (x : ↥(cores.ballOpen i t)) (k : ℕ) (hk : k ≤ 2) :
    metricDerivNorm k (cores.pulledMetric i t ht hacc) (cores.refMetric i t)
      (cores.refMetric i t) x ≤ cores.accuracy t := by
  have hpos : 0 < cores.accuracy t := cores.accuracy_pos t ht
  have h2 : 2 ≤ ⌈(cores.accuracy t)⁻¹⌉₊ := by
    have h1 : ((1 : ℕ) : ℝ) < (cores.accuracy t)⁻¹ := by
      rw [Nat.cast_one]
      exact one_lt_inv₀ hpos |>.mpr hacc
    exact Nat.lt_ceil.mpr h1
  have hme := cores.metric_error i t ht k (le_max_of_le_right (hk.trans h2)) x.1 x.2
  have hrestr := tensor0SFiberNorm_iteratedMetricCovariantDerivative_restrictOpen
    (cores.model i).metric (cores.ballOpen i t) (s := 2)
    (fun p : (cores.model i).Carrier =>
      ((continuousMultilinearCurryFin1 ℝ (TangentSpace (𝓡 3) p) ℝ).symm.toContinuousLinearMap.comp
        ((t⁻¹ : ℝ) • localPullInner (I := 𝓡 3) (J := 𝓡 3) (postMetric F.observation t)
          (cores.map i t ht) p - (cores.model i).metric.inner p)).uncurryLeft) k x
  rw [← hrestr] at hme
  have hdiff : finiteMetricDifference (cores.pulledMetric i t ht hacc)
      (cores.refMetric i t) = fun z : ↥(cores.ballOpen i t) =>
        Tensor0SSpace.ofModel (I := 𝓡 3) (x := z)
          (Tensor0SSpace.toModel
            (((continuousMultilinearCurryFin1 ℝ
              (TangentSpace (𝓡 3) (z : (cores.model i).Carrier)) ℝ).symm.toContinuousLinearMap.comp
                ((t⁻¹ : ℝ) • localPullInner (postMetric F.observation t)
                  (cores.map i t ht) (z : (cores.model i).Carrier) -
                (cores.model i).metric.inner (z : (cores.model i).Carrier))).uncurryLeft)) :=
    cores.ballError_eq i t ht hacc
  rw [← finiteMetricDifference_norm_eq, hdiff]
  exact hme.le

theorem PersistentHyperbolicCores.metricScalarAt_pulled
    (cores : PersistentHyperbolicCores F K) (i : Fin cores.count) (t : ℝ) (ht : cores.start ≤ t)
    (hacc : cores.accuracy t < 1) (x : ↥(cores.ballOpen i t)) :
    metricScalarAt (cores.pulledMetric i t ht hacc) x =
      t * metricScalarAt (postMetric F.observation t) (cores.map i t ht x.1) := by
  unfold LongTime.PersistentHyperbolicCores.pulledMetric
  rw [metricScalarAt_scaleMetric, metricScalarAt_localPull, inv_inv]
  rfl

theorem scalar_perturbation_constant_lt {a : ℝ} (ha : a ≤ 1 / 2000) :
    3 * ((240 * 3 * a + a * (1 / 2)) / (1 - a)) < 3 / 2 := by
  have hden : 0 < 1 - a := by linarith
  have h : (240 * 3 * a + a * (1 / 2)) / (1 - a) < 1 / 2 := by
    rw [div_lt_iff₀ hden]
    linarith
  linarith

theorem PersistentHyperbolicCores.scalar_pulled_neg
    (cores : PersistentHyperbolicCores F K) (i : Fin cores.count) (t : ℝ) (ht : cores.start ≤ t)
    (hacc : cores.accuracy t < 1) (h2000 : cores.accuracy t ≤ 1 / 2000)
    (x : ↥(cores.ballOpen i t)) :
    metricScalarAt (cores.pulledMetric i t ht hacc) x < 0 := by
  have hpos : 0 < cores.accuracy t := cores.accuracy_pos t ht
  have hsec : DifferentialGeometry.Geometry.HasConstantSectionalCurvature (cores.model i).metric (-(1 / 4 : ℝ)) :=
    (cores.model i).curvature
  have hbound := abs_scalar_curvature_sub_le_of_small_metric_derivatives
    (cores.pulledMetric i t ht hacc) (cores.refMetric i t) x (cores.accuracy t)
    (by linarith) (cores.metricDerivNorm_ball_le i t ht hacc x) (1 / 2)
    (fun v => by
      have h := sqrt_ricciSharp_restrictOpen_le_of_constSec hsec (cores.ballOpen i t) x v
      norm_num at h ⊢
      exact h)
  have href : metricScalarAt (cores.refMetric i t) x = -(3 / 2) := by
    rw [metricScalarAt_restrictOpen_of_constSec hsec]
    norm_num
  rw [href, finrank_euclideanSpace_fin] at hbound
  have hc := scalar_perturbation_constant_lt h2000
  push_cast at hbound
  linarith [(abs_le.mp hbound).2]

theorem PersistentHyperbolicCores.scalar_neg_on_collar_of_accuracy
    (cores : PersistentHyperbolicCores F K) (i : Fin cores.count) {s : ℝ}
    (hs : cores.start ≤ s) (hacc : cores.accuracy s ≤ 1 / 2000) :
    ∀ p ∈ cores.map i s hs '' riemannianBallOf (cores.model i).metric (cores.model i).basepoint
      (cores.accuracy s)⁻¹, metricScalarAt (postMetric F.observation s) p < 0 := by
  rintro p ⟨x, hx, rfl⟩
  have hacc1 : cores.accuracy s < 1 := by linarith
  have h := cores.scalar_pulled_neg i s hs hacc1 hacc ⟨x, hx⟩
  rw [cores.metricScalarAt_pulled i s hs hacc1] at h
  exact neg_of_mul_neg_right h (cores.start_pos.trans_le hs).le

end DifferentialGeometry.RicciFlow.LongTime

end

end

set_option autoImplicit false
noncomputable section
open Set Function Filter Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.RicciFlow.LongTime

variable {P : EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}

theorem PersistentHyperbolicCores.eventually_scalar_neg_on_collar
    (cores : PersistentHyperbolicCores F K) :
    ∃ T₁ : ℝ, ∀ (i : Fin cores.count) (s : ℝ) (hs : cores.start ≤ s), T₁ ≤ s →
      ∀ p ∈ cores.map i s hs '' riemannianBallOf (cores.model i).metric
        (cores.model i).basepoint (cores.accuracy s)⁻¹,
        metricScalarAt (postMetric F.observation s) p < 0 := by
  obtain ⟨T, hT⟩ := cores.accuracy_decay (1 / 2000) (by norm_num)
  exact ⟨T, fun i s hs hTs => cores.scalar_neg_on_collar_of_accuracy i hs (hT s hTs).le⟩

end DifferentialGeometry.RicciFlow.LongTime

namespace DifferentialGeometry.RicciFlow.LongTime

variable {P : EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
  {cores : PersistentHyperbolicCores F K}

theorem PrescribedCuspMeridianTop.eventually_scalar_neg_on_collar
    (M : PrescribedCuspMeridianTop cores) :
    ∃ T₁ : ℝ, ∀ (s : ℝ) (hs : M.exterior.start ≤ s), T₁ ≤ s →
      ∀ p ∈ cores.map M.model s (M.exterior.after_cores.trans hs) ''
        riemannianBallOf (cores.model M.model).metric (cores.model M.model).basepoint
          (cores.accuracy s)⁻¹, metricScalarAt (postMetric F.observation s) p < 0 := by
  obtain ⟨T₁, hT⟩ := cores.eventually_scalar_neg_on_collar
  exact ⟨T₁, fun s hs hTs => hT M.model s (M.exterior.after_cores.trans hs) hTs⟩

end DifferentialGeometry.RicciFlow.LongTime
