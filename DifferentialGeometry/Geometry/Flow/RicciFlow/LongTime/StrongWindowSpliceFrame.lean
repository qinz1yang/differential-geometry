module

public import DifferentialGeometry.Geometry.Curvature.ScalarPerturbation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.StrongWindowDeep
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.ShrinkingCylinderGauge
public import DifferentialGeometry.Geometry.Neck.StaticCap
public import DifferentialGeometry.Geometry.Neck.BufferedRotation
public import DifferentialGeometry.Geometry.Neck.Orientation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BackwardTraceScalar
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.LocalDiffeomorphPullback
public import DifferentialGeometry.Geometry.Metric.Convergence.Metric.TensorError
public import DifferentialGeometry.Geometry.Metric.Convergence.Scaling

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature

universe u

section Deep

variable {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {δ : ℝ} {k : ℕ}
  {neck : Neck.StaticCap.NormalizedNeck (H.event i).terminal.metric δ k} {r θ : ℝ}

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.IncomingBackwardNeckDeep.derivNorm_le
    (D : Surgery.Topology.IncomingBackwardNeckDeep H i neck r θ) :
    ∃ η : ℝ, η < δ ∧ ∀ v : ℝ, v ∈ Icc (-θ) 0 → ∀ x ∈ Neck.StaticCap.neckClosedTest δ, ∀ m : ℕ, m ≤ k →
      metricDerivNorm m (D.metric v)
        ((DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) v).restrictOpen
          (Neck.StaticCap.neckBuffer δ))
        ((DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) v).restrictOpen
          (Neck.StaticCap.neckBuffer δ)) x ≤ η := by
  obtain ⟨η, hη, hbound⟩ := D.deep_closeness
  refine ⟨η, hη, fun v hv x hx m hm => ?_⟩
  have h := hbound m 0 (by omega) ⟨v, hv⟩ x hx
  have hv1 : v < 1 := hv.2.trans_lt zero_lt_one
  have hgc : Neck.StaticCap.shrinkingCylinderMetric ⟨v, hv1⟩ =
      DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) v :=
    Surgery.Topology.shrinkingCylinderMetric_eq_flow ⟨v, hv1⟩
  have hJ : D.deepJet 0 ⟨v, hv⟩ = metricTensorField (D.metric v) -
      metricTensorField ((DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) v).restrictOpen
        (Neck.StaticCap.neckBuffer δ)) := by
    ext y w
    rw [D.deepJet_eq]
    simp only [iteratedDerivWithin_zero, min_eq_left hv.2, hgc]
    rfl
  simp only at h
  rw [Surgery.Topology.cylinderTensorCovDeriv_eq_tensor02CovDeriv, hJ] at h
  rw [hgc] at h
  have h2 := tensor02CovDerivNormWith_metricTensorField_sub_eq_metricDerivNorm (D.metric v)
    ((DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) v).restrictOpen (Neck.StaticCap.neckBuffer δ))
    ((DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) v).restrictOpen (Neck.StaticCap.neckBuffer δ))
    m x
  rw [← h2]
  exact h

end Deep

private theorem s16h_real_aux (a b W U p c : ℝ) (hc : 0 < c) (hb : 0 ≤ b) (hW : c * a ≤ W)
    (hU : c * b ≤ U) (hcs : p ^ 2 ≤ a * b) (hp : U = p) (hU0 : 0 ≤ U) (hW0 : 0 ≤ W) :
    U ≤ W / c ^ 2 := by
  subst hp
  have h1 : (c * a) * (c * b) ≤ W * U := mul_le_mul hW hU (mul_nonneg hc.le hb) hW0
  have h4 : c ^ 2 * U ^ 2 ≤ W * U := calc
    c ^ 2 * U ^ 2 ≤ c ^ 2 * (a * b) := mul_le_mul_of_nonneg_left hcs (sq_nonneg c)
    _ = (c * a) * (c * b) := by ring
    _ ≤ W * U := h1
  rw [le_div_iff₀ (sq_pos_of_pos hc)]
  rcases hU0.eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]
    exact hW0
  · apply (mul_le_mul_iff_right₀ hpos).mp
    calc
      U * (U * c ^ 2) = c ^ 2 * U ^ 2 := by ring
      _ ≤ W * U := h4
      _ = U * W := mul_comm _ _

theorem ricciSharp_cylFam_norm_le {v : ℝ} (hv : v < 1)
    (W : TopologicalSpace.Opens Neck.StaticCap.NeckCylinder) (x : W) (w : TangentSpace Neck.StaticCap.NeckCylinderModel x) :
    let gRef := (DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) v).restrictOpen W
    Real.sqrt (gRef.inner x (ricciSharp gRef x w) (ricciSharp gRef x w)) ≤
      (2 * (1 - v))⁻¹ * Real.sqrt (gRef.inner x w w) := by
  intro gRef
  have hc : 0 < 2 * (1 - v) := mul_pos zero_lt_two (sub_pos.mpr hv)
  set u := ricciSharp gRef x w with hu
  have hUdef : gRef.inner x u u =
      (Geometry.roundMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (n := 2)).inner x.1.1 w.1 u.1 := by
    rw [hu, inner_ricciSharp]
    have h1 := Curvature.ricciTensor_restrictOpen
      (DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) v) W x w (ricciSharp gRef x w)
    rw [mfderiv_subtype_val_apply, mfderiv_subtype_val_apply] at h1
    exact h1.trans (DifferentialGeometry.RicciFlow.ricciTensor_shrinkingCylinderMetric v x.1 w _)
  have hinner : ∀ y : TangentSpace Neck.StaticCap.NeckCylinderModel x, gRef.inner x y y =
      2 * (1 - v) * (Geometry.roundMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (n := 2)).inner x.1.1 y.1 y.1 +
        y.2 * y.2 := fun y => DifferentialGeometry.RicciFlow.shrinkingCylinderMetric_inner hv x.1 y y
  have hcs := SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq
    (Geometry.roundMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (n := 2)) x.1.1 w.1 u.1
  have hb := metric_inner_self_nonneg (Geometry.roundMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (n := 2))
    x.1.1 u.1
  have hW0 : 0 ≤ gRef.inner x w w := metric_inner_self_nonneg gRef x w
  have hU0 : 0 ≤ gRef.inner x u u := metric_inner_self_nonneg gRef x u
  have hW : 2 * (1 - v) * (Geometry.roundMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (n := 2)).inner x.1.1 w.1 w.1
      ≤ gRef.inner x w w := by
    rw [hinner w]
    exact le_add_of_nonneg_right (mul_self_nonneg w.2)
  have hU : 2 * (1 - v) * (Geometry.roundMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (n := 2)).inner x.1.1 u.1 u.1
      ≤ gRef.inner x u u := by
    rw [hinner u]
    exact le_add_of_nonneg_right (mul_self_nonneg u.2)
  have hle := s16h_real_aux _ _ _ _ _ _ hc hb hW hU hcs hUdef hU0 hW0
  rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hW0, inv_pow]
  rw [div_eq_inv_mul] at hle
  exact hle

theorem abs_scalar_sub_le_of_cylFam_close {v : ℝ} (hv : v < 1)
    (W : TopologicalSpace.Opens Neck.StaticCap.NeckCylinder) (g : SmoothRiemannianMetric Neck.StaticCap.NeckCylinderModel W)
    (x : W) {η : ℝ} (hη : η ≤ 1 / 2)
    (hsmall : ∀ m : ℕ, m ≤ 2 → metricDerivNorm m g
      ((DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) v).restrictOpen W)
      ((DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) v).restrictOpen W) x ≤ η) :
    |metricScalarAt g x - (1 - v)⁻¹| ≤
      3 * ((240 * 3 * η + η * (2 * (1 - v))⁻¹) / (1 - η)) := by
  have h := abs_scalar_curvature_sub_le_of_small_metric_derivatives g
    ((DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) v).restrictOpen W) x η hη hsmall
    (2 * (1 - v))⁻¹ (fun w => ricciSharp_cylFam_norm_le hv W x w)
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by simp
  rw [hdim] at h
  have hR : metricScalarAt ((DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) v).restrictOpen
      W) x = (1 - v)⁻¹ := by
    rw [RicciRestriction.metricScalarAt_restrictOpen]
    exact DifferentialGeometry.RicciFlow.shrinkingCylinderMetric_scalar hv x.1
  rw [hR] at h
  push_cast at h
  exact h

end DifferentialGeometry.RicciFlow.LongTime
