module

public import DifferentialGeometry.Analysis.Calculus.GraphCoverage
public import DifferentialGeometry.Topology.MetricSpace.GromovHausdorff
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Topology.MetricSpace.HausdorffDistance

public section

set_option autoImplicit false
open Set Metric

namespace DifferentialGeometry.Geometry.Metric.Approximation

variable {M E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

theorem hausdorffDist_coordinate_graph_coverage_le (F : M → H) (η : M → E) (D : Set M)
    (Φ : E → H) (P : H →L[ℝ] E) (hP : ∀ z, ‖P z‖ ≤ ‖z‖) (hgraph : ∀ u, P (Φ u) = u)
    (X : Set H) (x : H) (hx : x ∈ X) {R B e : ℝ} (hR : 0 < R) (hB : 0 ≤ B) (he : 0 ≤ e)
    (hreg : ∀ u ∈ closedBall (P x) R, ContDiffAt ℝ 2 Φ u)
    (hsecond : ∀ u ∈ closedBall (P x) R, ‖iteratedFDeriv ℝ 2 Φ u‖ ≤ B)
    (hlocal : ∀ y ∈ X ∩ closedBall x R, ∃ q ∈ D, F q = y ∧ P y = η q)
    (happrox : ∀ q ∈ D, dist (F q) (Φ (η q)) ≤ e)
    (hcover : ∀ u ∈ closedBall (P x) R, ∃ q ∈ D, η q = u ∧ F q ∈ X) :
    hausdorffDist (X ∩ closedBall x R)
      ((fun v => x + fderiv ℝ Φ (P x) v) '' (univ : Set E) ∩ closedBall x R) ≤
        3 * (2 * e + B * R ^ 2 / 2) := by
  refine Analysis.Calculus.hausdorffDist_graph_tangent_closedBall_le Φ P hP hgraph X x hx hR hB he hreg hsecond
    ?_ ?_
  · intro y hy
    obtain ⟨q, hq, rfl, hPq⟩ := hlocal y hy
    rw [hPq]
    exact happrox q hq
  · intro u hu
    obtain ⟨q, hq, rfl, hX⟩ := hcover u hu
    exact ⟨F q, hX, happrox q hq⟩

omit [CompleteSpace H] in
theorem hausdorffEDist_ball_le_of_scaled_coverage (S Sh : Set H) (x : H) (hx : x ∈ S)
    {c : ℝ} (hc : 0 < c) (hSh : Sh = (fun y => c⁻¹ • y) '' S) (T : E →L[ℝ] H)
    {R t δ r d : ℝ} (hR : 0 < R) (ht0 : 0 < t) (ht1 : t < 1)
    (hcovR : hausdorffDist (Sh ∩ closedBall (c⁻¹ • x) R)
      ((fun v => c⁻¹ • x + T v) '' (univ : Set E) ∩ closedBall (c⁻¹ • x) R) < δ / 2)
    (hcovt : hausdorffDist (Sh ∩ closedBall (c⁻¹ • x) (t * R))
      ((fun v => c⁻¹ • x + T v) '' (univ : Set E) ∩ closedBall (c⁻¹ • x) (t * R)) < δ / 2)
    (hslack : (1 - t) * R ≤ δ / 2) (hr : c * R = r) (hd : c * δ = d) :
    hausdorffEDist (S ∩ ball x r) ((AffineSubspace.mk' x T.range : Set H) ∩ ball x r) ≤
      ENNReal.ofReal d := by
  have hxh : c⁻¹ • x ∈ Sh := by rw [hSh]; exact ⟨x, hx, rfl⟩
  have hci : 0 < c⁻¹ := inv_pos.mpr hc
  obtain ⟨hA, -⟩ := DifferentialGeometry.exists_dist_lt_of_hausdorffDist_closedBall_lt Sh (c⁻¹ • x) hxh T
    hR.le hcovR
  obtain ⟨-, hB⟩ := DifferentialGeometry.exists_dist_lt_of_hausdorffDist_closedBall_lt Sh (c⁻¹ • x) hxh T
    (mul_pos ht0 hR).le hcovt
  have hscale : ∀ y z : H, dist y z = c * dist (c⁻¹ • y) (c⁻¹ • z) := by
    intro y z
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hci, ← mul_assoc, mul_inv_cancel₀ hc.ne',
      one_mul]
  refine hausdorffEDist_le_of_mem_edist (fun y hy => ?_) (fun z hz => ?_)
  · have hyS : c⁻¹ • y ∈ Sh ∩ closedBall (c⁻¹ • x) R := by
      refine ⟨by rw [hSh]; exact ⟨y, hy.1, rfl⟩, ?_⟩
      rw [mem_closedBall]
      have h1 := hy.2
      rw [mem_ball, hscale, ← hr] at h1
      exact (lt_of_mul_lt_mul_left h1 hc.le).le
    obtain ⟨v, hv, hdv⟩ := hA _ hyS
    refine ⟨x + T ((c * t) • v), ⟨?_, ?_⟩, ?_⟩
    · rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left]
      exact LinearMap.mem_range.mpr ⟨_, rfl⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, map_smul, norm_smul, Real.norm_eq_abs,
        abs_of_pos (mul_pos hc ht0), ← hr]
      have hpos := mul_pos (mul_pos hc hR) (sub_pos.mpr ht1)
      calc c * t * ‖T v‖ ≤ c * t * R := mul_le_mul_of_nonneg_left hv (mul_pos hc ht0).le
        _ < c * R := by nlinarith only [hpos]
    · rw [edist_dist]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : dist y (x + c • T v) = c * dist (c⁻¹ • y) (c⁻¹ • x + T v) := by
        rw [hscale, smul_add, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
      have h2 : dist (x + c • T v) (x + T ((c * t) • v)) = c * (1 - t) * ‖T v‖ := by
        rw [dist_add_left, map_smul, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs,
          show c - c * t = c * (1 - t) by ring, abs_of_pos (mul_pos hc (sub_pos.mpr ht1))]
      have h3 : c * (1 - t) * ‖T v‖ ≤ c * (δ / 2) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hc.le
        exact (mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr ht1.le)).trans hslack
      calc dist y (x + T ((c * t) • v)) ≤ dist y (x + c • T v) +
            dist (x + c • T v) (x + T ((c * t) • v)) := dist_triangle _ _ _
        _ ≤ c * (δ / 2) + c * (δ / 2) := by
          rw [h1, h2]
          exact add_le_add (mul_le_mul_of_nonneg_left hdv.le hc.le) h3
        _ = d := by rw [← hd]; ring
  · obtain ⟨hzA, hzr⟩ := hz
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub] at hzA
    obtain ⟨v, hv⟩ := hzA
    have hzv : z = x + T v := by
      have h : T v = z - x := hv
      rw [h]
      abel
    have hTv : ‖T v‖ < c * R := by
      rw [mem_ball, hzv, dist_eq_norm, add_sub_cancel_left, ← hr] at hzr
      exact hzr
    have hTv' : ‖T ((c⁻¹ * t) • v)‖ ≤ t * R := by
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hci ht0)]
      have : c⁻¹ * ‖T v‖ < R := by
        rw [inv_mul_lt_iff₀ hc]
        exact hTv
      simpa only [mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul_of_nonneg_left this.le ht0.le
    obtain ⟨yh, ⟨hyh, hyhB⟩, hdy⟩ := hB _ hTv'
    rw [hSh] at hyh
    obtain ⟨y, hyS, rfl⟩ := hyh
    refine ⟨y, ⟨hyS, ?_⟩, ?_⟩
    · rw [mem_ball, ← hr, hscale]
      rw [mem_closedBall] at hyhB
      have hpos := mul_pos (mul_pos hc hR) (sub_pos.mpr ht1)
      calc c * dist (c⁻¹ • y) (c⁻¹ • x) ≤ c * (t * R) := mul_le_mul_of_nonneg_left hyhB hc.le
        _ < c * R := by nlinarith only [hpos]
    · rw [edist_dist]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : dist (x + c • T ((c⁻¹ * t) • v)) y =
          c * dist (c⁻¹ • x + T ((c⁻¹ * t) • v)) (c⁻¹ • y) := by
        rw [hscale, smul_add, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
      have h2 : dist z (x + c • T ((c⁻¹ * t) • v)) = (1 - t) * ‖T v‖ := by
        rw [hzv, dist_add_left, map_smul, smul_smul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul,
          dist_eq_norm]
        have h : T v - t • T v = (1 - t) • T v := by rw [sub_smul, one_smul]
        rw [h, norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht1)]
      have h3 : (1 - t) * ‖T v‖ ≤ c * (δ / 2) := by
        calc (1 - t) * ‖T v‖ ≤ (1 - t) * (c * R) :=
              mul_le_mul_of_nonneg_left hTv.le (sub_nonneg.mpr ht1.le)
          _ = c * ((1 - t) * R) := by ring
          _ ≤ c * (δ / 2) := mul_le_mul_of_nonneg_left hslack hc.le
      calc dist z y ≤ dist z (x + c • T ((c⁻¹ * t) • v)) +
            dist (x + c • T ((c⁻¹ * t) • v)) y := dist_triangle _ _ _
        _ ≤ c * (δ / 2) + c * (δ / 2) := by
          rw [h1, h2]
          exact add_le_add h3 (mul_le_mul_of_nonneg_left hdy.le hc.le)
        _ = d := by rw [← hd]; ring

end DifferentialGeometry.Geometry.Metric.Approximation
