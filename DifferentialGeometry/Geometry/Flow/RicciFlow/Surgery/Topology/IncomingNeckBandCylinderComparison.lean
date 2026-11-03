module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.GeometricCutoff
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.NeckBandEstimates
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ShrinkingCylinderIsometries
public import DifferentialGeometry.Geometry.Metric.Convergence.Metric.TensorError
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ShrinkingCylinderIsometries

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Manifold Filter
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

local instance IncomingNeckBandCylinderComparison.instFactEqNatFinrankRealThreeSpaceHAddOfNat : Fact (Module.finrank ℝ ThreeSpace = 2 + 1) := ⟨by simp [ThreeSpace]⟩

universe u

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {δ : ℝ} {k : ℕ}
  {neck : NormalizedNeck (H.event i).terminal.metric δ k} {r : ℝ}

theorem IncomingBackwardNeck.derivNorm_le (B : IncomingBackwardNeck H i neck r)
    (hk : 2 ≤ k) :
    ∃ η : ℝ, η < δ ∧ ∀ v : ℝ, v ∈ Icc (-1 : ℝ) 0 → ∀ x ∈ neckClosedTest δ, ∀ m : ℕ, m ≤ 2 →
      metricDerivNorm m (B.metric v)
        ((DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := ThreeSpace) v).restrictOpen
          (neckBuffer δ))
        ((DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := ThreeSpace) v).restrictOpen
          (neckBuffer δ)) x ≤ η := by
  obtain ⟨η, hη, hbound⟩ := B.parabolic_closeness
  refine ⟨η, hη, fun v hv x hx m hm => ?_⟩
  have h := hbound m 0 (by omega) ⟨v, hv⟩ x hx
  have hv1 : v < 1 := hv.2.trans_lt zero_lt_one
  have hgc : shrinkingCylinderMetric ⟨v, hv1⟩ =
      DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := ThreeSpace) v :=
    shrinkingCylinderMetric_eq_flow ⟨v, hv1⟩
  have hD : B.timeDifferenceJet 0 ⟨v, hv⟩ = metricTensorField (B.metric v) -
      metricTensorField ((DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := ThreeSpace) v).restrictOpen
        (neckBuffer δ)) := by
    ext y w
    rw [B.timeDifferenceJet_eq]
    simp only [iteratedDerivWithin_zero, min_eq_left hv.2, hgc]
    rfl
  simp only at h
  rw [cylinderTensorCovDeriv_eq_tensor02CovDeriv, hD] at h
  rw [hgc] at h
  have h2 := tensor02CovDerivNormWith_metricTensorField_sub_eq_metricDerivNorm (B.metric v)
    ((DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := ThreeSpace) v).restrictOpen (neckBuffer δ))
    ((DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := ThreeSpace) v).restrictOpen (neckBuffer δ))
    m x
  rw [← h2]
  exact h

theorem real_aux (a b W U p : ℝ) (hb : 0 ≤ b) (hW : 2 * a ≤ W) (hU : 2 * b ≤ U)
    (hcs : p ^ 2 ≤ a * b) (hp : U = p) (hU0 : 0 ≤ U) (hW0 : 0 ≤ W) : U ≤ W / 4 := by
  subst hp
  have h1 : (2 * a) * (2 * b) ≤ W * U := mul_le_mul hW hU (by positivity) hW0
  have h4 : 4 * U ^ 2 ≤ W * U := by nlinarith only [h1, hcs]
  rcases hU0.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · by_contra hn
    have hmul : 0 < (4 * U - W) * U := mul_pos (by linarith only [hn]) hpos
    nlinarith only [h4, hmul]

theorem ricciSharp_shrinkingCylinder_norm_le {δ v : ℝ} (hv : v ≤ 0) (x : neckBuffer δ)
    (w : TangentSpace NeckCylinderModel x) :
    let gRef := (DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := ThreeSpace) v).restrictOpen
      (neckBuffer δ)
    Real.sqrt (gRef.inner x (ricciSharp gRef x w) (ricciSharp gRef x w)) ≤
      (1 / 2 : ℝ) * Real.sqrt (gRef.inner x w w) := by
  intro gRef
  have hv1 : v < 1 := hv.trans_lt zero_lt_one
  set u := ricciSharp gRef x w with hu
  have hUdef : gRef.inner x u u =
      (Geometry.roundMetric (E := ThreeSpace) (n := 2)).inner x.1.1 w.1 u.1 := by
    rw [hu, inner_ricciSharp]
    have h1 := Curvature.ricciTensor_restrictOpen
      (DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := ThreeSpace) v) (neckBuffer δ) x w
      (ricciSharp gRef x w)
    rw [mfderiv_subtype_val_apply, mfderiv_subtype_val_apply] at h1
    exact h1.trans (DifferentialGeometry.RicciFlow.ricciTensor_shrinkingCylinderMetric v x.1 w _)
  have hinner : ∀ y : TangentSpace NeckCylinderModel x, gRef.inner x y y =
      2 * (1 - v) * (Geometry.roundMetric (E := ThreeSpace) (n := 2)).inner x.1.1 y.1 y.1 +
        y.2 * y.2 := fun y => DifferentialGeometry.RicciFlow.shrinkingCylinderMetric_inner hv1 x.1 y y
  have hcs := SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq
    (Geometry.roundMetric (E := ThreeSpace) (n := 2)) x.1.1 w.1 u.1
  have ha := metric_inner_self_nonneg (Geometry.roundMetric (E := ThreeSpace) (n := 2))
    x.1.1 w.1
  have hb := metric_inner_self_nonneg (Geometry.roundMetric (E := ThreeSpace) (n := 2))
    x.1.1 u.1
  have hW0 : 0 ≤ gRef.inner x w w := metric_inner_self_nonneg gRef x w
  have hU0 : 0 ≤ gRef.inner x u u := metric_inner_self_nonneg gRef x u
  have hcoeff : (2 : ℝ) ≤ 2 * (1 - v) := by linarith only [hv]
  have hW : 2 * (Geometry.roundMetric (E := ThreeSpace) (n := 2)).inner x.1.1 w.1 w.1 ≤
      gRef.inner x w w := by
    rw [hinner]
    exact (mul_le_mul_of_nonneg_right hcoeff ha).trans
      (le_add_of_nonneg_right (mul_self_nonneg w.2))
  have hU : 2 * (Geometry.roundMetric (E := ThreeSpace) (n := 2)).inner x.1.1 u.1 u.1 ≤
      gRef.inner x u u := by
    rw [hinner]
    exact (mul_le_mul_of_nonneg_right hcoeff hb).trans
      (le_add_of_nonneg_right (mul_self_nonneg u.2))
  have hle := real_aux _ _ _ _ _ hb hW hU hcs hUdef hU0 hW0
  rw [Real.sqrt_le_left (by positivity)]
  rw [mul_pow, Real.sq_sqrt hW0]
  linarith only [hle]

theorem IncomingBackwardNeck.band_cyl (B : IncomingBackwardNeck H i neck r) (hk : 2 ≤ k)
    (hδ : δ ≤ 1 / 40000) :
    ∀ v : ℝ, v ∈ Icc (-1 / 2 : ℝ) 0 → ∀ x : neckBuffer δ, x ∈ neckClosedTest δ →
      3 / 5 ≤ metricScalarAt (B.metric v) x ∧
      ∀ w : TangentSpace NeckCylinderModel x,
        (show ℝ from mfderiv NeckCylinderModel 𝓘(ℝ, ℝ) (fun y : neckBuffer δ => y.1.2) x w) ^ 2 ≤
          2 * (B.metric v).inner x w w := by
  obtain ⟨η, hη, hbound⟩ := B.derivNorm_le hk
  intro v hv x hx
  have hv' : v ∈ Icc (-1 : ℝ) 0 := ⟨by linarith only [hv.1], hv.2⟩
  have hv1 : v < 1 := hv.2.trans_lt zero_lt_one
  set gRef := (DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := ThreeSpace) v).restrictOpen
    (neckBuffer δ) with hgRef
  have hsmall : ∀ m : ℕ, m ≤ 2 → metricDerivNorm m (B.metric v) gRef gRef x ≤ η :=
    fun m hm => hbound v hv' x hx m hm
  have hηs : η ≤ 1 / 40000 := hη.le.trans hδ
  refine ⟨?_, fun w => ?_⟩
  · have h := abs_scalar_curvature_sub_le_of_small_metric_derivatives (B.metric v) gRef x η
      (by linarith only [hηs]) hsmall (1 / 2)
      (fun w => ricciSharp_shrinkingCylinder_norm_le hv.2 x w)
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by simp
    rw [hdim] at h
    have hR : metricScalarAt gRef x = (1 - v)⁻¹ := by
      rw [hgRef, metricScalarAt_restrictOpen]
      exact DifferentialGeometry.RicciFlow.shrinkingCylinderMetric_scalar hv1 x.1
    rw [hR] at h
    have h23 : (2 : ℝ) / 3 ≤ (1 - v)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) (sub_pos.mpr hv1)]
      norm_num
      linarith only [hv.1]
    have hfrac : (3 : ℝ) * ((240 * 3 * η + η * (1 / 2)) / (1 - η)) ≤ 3 / 50 := by
      rw [← mul_div_assoc, div_le_iff₀ (by linarith only [hηs])]
      linarith only [hηs]
    have := (abs_le.mp h).1
    push_cast at this
    linarith only [this, h23, hfrac]
  · have h0 := hsmall 0 (by norm_num)
    have hcmp := (Geometry.Metric.sqrt_inner_comparison_of_metric_difference (B.metric v) gRef x
      η (by linarith only [hηs]) h0 w).1
    have hA : 0 ≤ gRef.inner x w w := metric_inner_self_nonneg _ _ _
    have hB' : 0 ≤ (B.metric v).inner x w w := metric_inner_self_nonneg _ _ _
    have hsq := pow_le_pow_left₀ (by positivity) hcmp 2
    rw [mul_pow, Real.sq_sqrt (by linarith only [hηs]), Real.sq_sqrt hA,
      Real.sq_sqrt hB'] at hsq
    have hinner : gRef.inner x w w =
        2 * (1 - v) * (Geometry.roundMetric (E := ThreeSpace) (n := 2)).inner x.1.1 w.1 w.1 +
          w.2 * w.2 := DifferentialGeometry.RicciFlow.shrinkingCylinderMetric_inner hv1 x.1 w w
    have hround := metric_inner_self_nonneg (Geometry.roundMetric (E := ThreeSpace) (n := 2))
      x.1.1 w.1
    have hlow : w.2 ^ 2 ≤ gRef.inner x w w := by
      rw [hinner]
      nlinarith only [mul_nonneg (by linarith only [hv.2] : (0 : ℝ) ≤ 2 * (1 - v)) hround]
    have hhalf : (1 / 2 : ℝ) * gRef.inner x w w ≤ (B.metric v).inner x w w :=
      (mul_le_mul_of_nonneg_right (by linarith only [hηs]) hA).trans hsq
    rw [mfderiv_height_apply]
    linarith only [hlow, hhalf]

end DifferentialGeometry.RicciFlow.Surgery.Topology
