module

public import DifferentialGeometry.Analysis.InnerProductSpace.AffineProjectionDistance
public import DifferentialGeometry.Analysis.InnerProductSpace.NormalGraphTruncation
public import DifferentialGeometry.Geometry.Metric.HausdorffRescaling

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Metric

namespace DifferentialGeometry.Analysis

theorem hausdorffEDist_normal_graph_truncations_le_of_affine_test
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : Submodule ℝ H) [L.HasOrthogonalProjection]
    (o : H) (g : L → Lᗮ) (T W : Set H) (s a d ρ : ℝ)
    (ha : 0 < a) (hd : 0 < d) (has : 2 * a < s) (hds : 3 * d < s) (hsρ : s < ρ)
    (hgraph : ∀ t : L, ‖t‖ ≤ s →
      o + orthogonalCoordinateSum L (t, g t) ∈ W)
    (hheight : ∀ t : L, ‖t‖ ≤ s → ‖g t‖ ≤ a)
    (hsheet : ∀ w ∈ W ∩ closedBall o s,
      ∃ t : L, w = o + orthogonalCoordinateSum L (t, g t))
    (htest : hausdorffEDist (T ∩ ball o ρ)
      ((AffineSubspace.mk' o L : Set H) ∩ ball o ρ) ≤ ENNReal.ofReal d) :
    hausdorffEDist (T ∩ closedBall o s) (W ∩ closedBall o s) ≤
        ENNReal.ofReal (max (d + 3 * a) (a + 5 * d)) ∧
      hausdorffEDist (T ∩ ball o s) (W ∩ ball o s) ≤
        ENNReal.ofReal (max (d + 3 * a) (a + 5 * d)) := by
  apply hausdorffEDist_normal_graph_truncations_le
    L o g T W s a d ha hd has hds hgraph hheight hsheet
  · intro q hq
    have hqtest : q ∈ T ∩ ball o ρ :=
      ⟨hq.1, (show dist q o ≤ s from hq.2).trans_lt hsρ⟩
    have he : infEDist q (AffineSubspace.mk' o L : Set H) ≤ ENNReal.ofReal d :=
      (infEDist_anti inter_subset_left).trans
        ((infEDist_le_hausdorffEDist_of_mem hqtest).trans htest)
    have hreal : infDist q (AffineSubspace.mk' o L : Set H) ≤ d := by
      simpa only [Metric.infDist, ENNReal.toReal_ofReal hd.le] using
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top he)
    rw [← L.norm_sub_starProjection_eq_infDist_affine] at hreal
    exact hreal
  · intro t ht
    have hplane : o + (t : H) ∈ (AffineSubspace.mk' o L : Set H) := by
      change (o + (t : H)) - o ∈ L
      simpa only [add_sub_cancel_left] using t.property
    have hnear : o + (t : H) ∈ ball o ρ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      change ‖t‖ < ρ
      exact ht.trans_lt hsρ
    have hstrict : ENNReal.ofReal d < ENNReal.ofReal (2 * d) := by
      apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      linarith
    have hswap : hausdorffEDist
        ((AffineSubspace.mk' o L : Set H) ∩ ball o ρ) (T ∩ ball o ρ) <
          ENNReal.ofReal (2 * d) := by
      rw [hausdorffEDist_comm]
      exact htest.trans_lt hstrict
    have hsource : o + (t : H) ∈ ((AffineSubspace.mk' o L : Set H) ∩ ball o ρ) :=
      ⟨hplane, hnear⟩
    obtain ⟨q, hq, hclose⟩ := exists_edist_lt_of_hausdorffEDist_lt hsource hswap
    exact ⟨q, hq.1, edist_lt_ofReal.mp hclose⟩

theorem hausdorffEDist_rescaled_normal_graph_truncations_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : Submodule ℝ H) [L.HasOrthogonalProjection]
    (o : H) (g : L → Lᗮ) (T W : Set H) (r b a d ρ : ℝ)
    (hr : 0 < r) (ha : 0 < a) (hd : 0 < d)
    (hab : 2 * a < b) (hdb : 3 * d < b) (hbρ : b < ρ)
    (hgraph : ∀ t : L, ‖t‖ ≤ r * b →
      o + orthogonalCoordinateSum L (t, g t) ∈ W)
    (hheight : ∀ t : L, ‖t‖ ≤ r * b → ‖g t‖ ≤ a * r)
    (hsheet : ∀ w ∈ W ∩ closedBall o (r * b),
      ∃ t : L, w = o + orthogonalCoordinateSum L (t, g t))
    (htest : hausdorffEDist (T ∩ ball o (r * ρ))
      ((AffineSubspace.mk' o L : Set H) ∩ ball o (r * ρ)) ≤ ENNReal.ofReal (d * r)) :
    hausdorffEDist (((fun x => r⁻¹ • (x - o)) '' T) ∩ closedBall 0 b)
        (((fun x => r⁻¹ • (x - o)) '' W) ∩ closedBall 0 b) ≤
        ENNReal.ofReal (max (d + 3 * a) (a + 5 * d)) ∧
      hausdorffEDist (((fun x => r⁻¹ • (x - o)) '' T) ∩ ball 0 b)
        (((fun x => r⁻¹ • (x - o)) '' W) ∩ ball 0 b) ≤
        ENNReal.ofReal (max (d + 3 * a) (a + 5 * d)) := by
  have har : 2 * (a * r) < r * b := by
    nlinarith [mul_lt_mul_of_pos_left hab hr]
  have hdr : 3 * (d * r) < r * b := by
    nlinarith [mul_lt_mul_of_pos_left hdb hr]
  obtain ⟨hclosed, hopen⟩ := hausdorffEDist_normal_graph_truncations_le_of_affine_test
    L o g T W (r * b) (a * r) (d * r) (r * ρ)
    (mul_pos ha hr) (mul_pos hd hr) har hdr (mul_lt_mul_of_pos_left hbρ hr)
    hgraph hheight hsheet htest
  have hnum : max (d * r + 3 * (a * r)) (a * r + 5 * (d * r)) ≤
      r * max (d + 3 * a) (a + 5 * d) := by
    apply max_le
    · nlinarith [mul_le_mul_of_nonneg_left
        (le_max_left (d + 3 * a) (a + 5 * d)) hr.le]
    · nlinarith [mul_le_mul_of_nonneg_left
        (le_max_right (d + 3 * a) (a + 5 * d)) hr.le]
  have hscale : ENNReal.ofReal r⁻¹ *
      ENNReal.ofReal (max (d * r + 3 * (a * r)) (a * r + 5 * (d * r))) ≤
      ENNReal.ofReal (max (d + 3 * a) (a + 5 * d)) := by
    calc
      _ ≤ ENNReal.ofReal r⁻¹ * ENNReal.ofReal (r * max (d + 3 * a) (a + 5 * d)) :=
        mul_le_mul_right (ENNReal.ofReal_le_ofReal hnum) _
      _ = _ := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hr.le), ← mul_assoc,
          inv_mul_cancel₀ hr.ne', one_mul]
  constructor
  · rw [DifferentialGeometry.MetricGeometry.hausdorffEDist_rescaled_closedBall o hr]
    exact (mul_le_mul_right hclosed _).trans hscale
  · rw [DifferentialGeometry.MetricGeometry.hausdorffEDist_rescaled_ball o hr]
    exact (mul_le_mul_right hopen _).trans hscale

theorem hausdorffEDist_rescaled_normal_graph_truncations_le_of_accuracy_bounds
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : Submodule ℝ H) [L.HasOrthogonalProjection]
    (o : H) (g : L → Lᗮ) (T W : Set H) (r ε a d : ℝ)
    (hr : 0 < r) (hε : 0 < ε) (hεsmall : ε ≤ 1 / 10)
    (ha : 0 < a) (haε : a ≤ ε / 8) (hd : 0 < d) (hdε : d ≤ ε / 16)
    (hgraph : ∀ t : L, ‖t‖ ≤ r * ε⁻¹ →
      o + orthogonalCoordinateSum L (t, g t) ∈ W)
    (hheight : ∀ t : L, ‖t‖ ≤ r * ε⁻¹ → ‖g t‖ ≤ a * r)
    (hsheet : ∀ w ∈ W ∩ closedBall o (r * ε⁻¹),
      ∃ t : L, w = o + orthogonalCoordinateSum L (t, g t))
    (htest : hausdorffEDist (T ∩ ball o (r * d⁻¹))
      ((AffineSubspace.mk' o L : Set H) ∩ ball o (r * d⁻¹)) ≤ ENNReal.ofReal (d * r)) :
    hausdorffEDist (((fun x => r⁻¹ • (x - o)) '' T) ∩ closedBall 0 ε⁻¹)
        (((fun x => r⁻¹ • (x - o)) '' W) ∩ closedBall 0 ε⁻¹) ≤
        ENNReal.ofReal (7 * ε / 16) ∧
      hausdorffEDist (((fun x => r⁻¹ • (x - o)) '' T) ∩ ball 0 ε⁻¹)
        (((fun x => r⁻¹ • (x - o)) '' W) ∩ ball 0 ε⁻¹) ≤
        ENNReal.ofReal (7 * ε / 16) := by
  have hinv : 1 < ε⁻¹ := (one_lt_inv₀ hε).mpr (by linarith)
  have hab : 2 * a < ε⁻¹ := by linarith
  have hdb : 3 * d < ε⁻¹ := by linarith
  have htestRadius : ε⁻¹ < d⁻¹ := (inv_lt_inv₀ hε hd).mpr (by linarith)
  obtain ⟨hclosed, hopen⟩ := hausdorffEDist_rescaled_normal_graph_truncations_le
    L o g T W r ε⁻¹ a d d⁻¹ hr ha hd hab hdb htestRadius
    hgraph hheight hsheet htest
  have hbound : max (d + 3 * a) (a + 5 * d) ≤ 7 * ε / 16 := by
    apply max_le <;> linarith
  exact ⟨hclosed.trans (ENNReal.ofReal_le_ofReal hbound),
    hopen.trans (ENNReal.ofReal_le_ofReal hbound)⟩

end DifferentialGeometry.Analysis
