module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import DifferentialGeometry.Geometry.Metric.Approximation.EdgeCoarseBorder

public section

set_option autoImplicit false

open Set Metric

namespace DifferentialGeometry.Geometry.Metric.Approximation

theorem dist_withLp_eq_abs_snd_sub_of_fst_eq {z w : WithLp 2 (ℝ × ℝ)} (h : z.fst = w.fst) :
    dist z w = |z.snd - w.snd| := by
  rw [WithLp.prod_dist_eq_of_L2, h, dist_self, Real.dist_eq]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  exact Real.sqrt_sq (abs_nonneg _)

theorem abs_fst_le_norm_withLp (z : WithLp 2 (ℝ × ℝ)) : |z.fst| ≤ ‖z‖ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 z
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp (by nlinarith [sq_nonneg |z.snd|])

theorem norm_withLp_le_abs_add_abs (z : WithLp 2 (ℝ × ℝ)) : ‖z‖ ≤ |z.fst| + |z.snd| := by
  have h := WithLp.prod_norm_sq_eq_of_L2 z
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    (by nlinarith [mul_nonneg (abs_nonneg z.fst) (abs_nonneg z.snd)])

variable {X : Type*} [MetricSpace X]

section Chart

variable {Q : X → WithLp 2 (ℝ × ℝ)} {p : X} {A : Set X} {Δ τ : ℝ}

theorem coarseBorder_snd_sub_infDist_le (hΔ : 0 < Δ)
    (hdist : ∀ x ∈ ball p (200 * Δ), ∀ y ∈ ball p (200 * Δ),
      |dist (Q x) (Q y) - dist x y| ≤ τ * Δ)
    (hheight : ∀ x ∈ ball p (200 * Δ), 0 ≤ (Q x).snd)
    (hpA : p ∈ A)
    (hborder : ∀ a ∈ A ∩ ball p (190 * Δ), (Q a).snd ≤ τ * Δ)
    {x : X} (hx : x ∈ ball p (100 * Δ))
    (hinf : infDist x A ≤ 70 * Δ) :
    (Q x).snd - infDist x A ≤ 2 * (τ * Δ) := by
  have hp : p ∈ ball p (200 * Δ) := mem_ball_self (by positivity)
  have hxp : dist x p < 100 * Δ := hx
  have hx200 : x ∈ ball p (200 * Δ) := (show dist x p < 200 * Δ by
    linarith)
  have hsnd : (Q x).snd ≤ ‖Q x‖ := by
    have hnorm := hheight x hx200
    have h := WithLp.prod_norm_sq_eq_of_L2 (Q x)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h
    nlinarith [norm_nonneg (Q x), sq_nonneg (Q x).fst]
  by_contra hlt
  push Not at hlt
  have hlt' : infDist x A < min ((Q x).snd - 2 * (τ * Δ)) (infDist x A + Δ) :=
    lt_min (by linarith) (by linarith)
  obtain ⟨z, hzA, hz⟩ := (infDist_lt_iff ⟨p, hpA⟩).mp hlt'
  have hz1 := hz.trans_le (min_le_left _ _)
  have hz2 := hz.trans_le (min_le_right _ _)
  have hzp : dist z p < 190 * Δ := by
    have htri := dist_triangle z x p
    rw [dist_comm z x] at htri
    nlinarith
  have hz200 : z ∈ ball p (200 * Δ) := (show dist z p < 200 * Δ by
    nlinarith)
  have hd := (abs_le.mp (hdist x hx200 z hz200)).2
  have hsnd' : (Q x).snd - (Q z).snd ≤ dist (Q x) (Q z) := by
    have h := WithLp.dist_snd_le (Q x) (Q z)
    rw [Real.dist_eq] at h
    linarith [le_abs_self ((Q x).snd - (Q z).snd)]
  linarith [hborder z ⟨hzA, hzp⟩]

theorem coarseBorder_abs_infDist_sub_height_le (hΔ : 0 < Δ) (hτ : τ ≤ 1)
    (hQp : Q p = 0)
    (hdist : ∀ x ∈ ball p (200 * Δ), ∀ y ∈ ball p (200 * Δ),
      |dist (Q x) (Q y) - dist x y| ≤ τ * Δ)
    (hheight : ∀ x ∈ ball p (200 * Δ), 0 ≤ (Q x).snd)
    (hpA : p ∈ A)
    (hborder : ∀ a ∈ A ∩ ball p (190 * Δ), (Q a).snd ≤ τ * Δ)
    (hbordercover : ∀ t : ℝ, |t| ≤ 100 * Δ →
      ∃ a ∈ A ∩ ball p (190 * Δ), dist (Q a) (WithLp.toLp 2 (t, (0 : ℝ))) ≤ τ * Δ)
    {x : X} (hx : x ∈ ball p (70 * Δ)) :
    |infDist x A - (Q x).snd| ≤ 2 * (τ * Δ) := by
  have hp : p ∈ ball p (200 * Δ) := mem_ball_self (by positivity)
  have hτ0 : 0 ≤ τ * Δ := by simpa using hdist p hp p hp
  have hxp : dist x p < 70 * Δ := hx
  have hx200 : x ∈ ball p (200 * Δ) := (show dist x p < 200 * Δ by linarith)
  have hQx : ‖Q x‖ ≤ dist x p + τ * Δ := by
    have h := (abs_le.mp (hdist x hx200 p hp)).2
    rw [hQp, dist_zero_right] at h
    linarith
  have hbx := hheight x hx200
  have hτΔ : τ * Δ ≤ Δ := by nlinarith
  have hx100 : x ∈ ball p (100 * Δ) := (show dist x p < 100 * Δ by linarith)
  have hinf : infDist x A ≤ 70 * Δ :=
    (infDist_le_dist_of_mem (x := x) hpA).trans (le_of_lt hx)
  have hbase := coarseBorder_snd_sub_infDist_le hΔ hdist hheight hpA hborder hx100 hinf
  refine abs_le.mpr ⟨by linarith, ?_⟩
  · obtain ⟨a, ⟨haA, ha190⟩, hQa⟩ := hbordercover (Q x).fst (by
      have h := abs_fst_le_norm_withLp (Q x)
      linarith)
    have ha200 : a ∈ ball p (200 * Δ) := (show dist a p < 200 * Δ by
      have : dist a p < 190 * Δ := ha190
      linarith)
    have hd := (abs_le.mp (hdist x hx200 a ha200)).1
    have hmid : dist (Q x) (WithLp.toLp 2 ((Q x).fst, (0 : ℝ))) = (Q x).snd := by
      rw [dist_withLp_eq_abs_snd_sub_of_fst_eq (z := Q x)
        (w := WithLp.toLp 2 ((Q x).fst, (0 : ℝ))) rfl]
      simp only [WithLp.toLp_snd, sub_zero, abs_of_nonneg hbx]
    have htri := dist_triangle (Q x) (WithLp.toLp 2 ((Q x).fst, (0 : ℝ))) (Q a)
    rw [hmid, dist_comm (WithLp.toLp 2 ((Q x).fst, (0 : ℝ))) (Q a)] at htri
    have hinf := infDist_le_dist_of_mem (x := x) haA
    linarith

theorem exists_coarseBorder_outward_point (hΔ : 0 < Δ) (hτ : τ ≤ 1)
    (hQp : Q p = 0)
    (hdist : ∀ x ∈ ball p (200 * Δ), ∀ y ∈ ball p (200 * Δ),
      |dist (Q x) (Q y) - dist x y| ≤ τ * Δ)
    (hheight : ∀ x ∈ ball p (200 * Δ), 0 ≤ (Q x).snd)
    (hcover : ∀ z : WithLp 2 (ℝ × ℝ), |z.fst| ≤ 100 * Δ → z.snd ∈ Icc 0 (100 * Δ) →
      ∃ x ∈ ball p (200 * Δ), dist (Q x) z ≤ τ * Δ)
    (hpA : p ∈ A)
    (hborder : ∀ a ∈ A ∩ ball p (190 * Δ), (Q a).snd ≤ τ * Δ)
    (hbordercover : ∀ t : ℝ, |t| ≤ 100 * Δ →
      ∃ a ∈ A ∩ ball p (190 * Δ), dist (Q a) (WithLp.toLp 2 (t, (0 : ℝ))) ≤ τ * Δ)
    {x : X} (hx : x ∈ ball p (30 * Δ)) (hxA : infDist x A ≤ 12 * Δ) :
    ∃ y ∈ ball p (70 * Δ), |dist x y - infDist x A| ≤ 4 * (τ * Δ) ∧
      |infDist y A - 2 * infDist x A| ≤ 7 * (τ * Δ) := by
  have hp : p ∈ ball p (200 * Δ) := mem_ball_self (by positivity)
  have hτ0 : 0 ≤ τ * Δ := by simpa using hdist p hp p hp
  have hτΔ : τ * Δ ≤ Δ := by nlinarith
  have hxp : dist x p < 30 * Δ := hx
  have hx70 : x ∈ ball p (70 * Δ) := (show dist x p < 70 * Δ by linarith)
  have hx200 : x ∈ ball p (200 * Δ) := (show dist x p < 200 * Δ by linarith)
  have hax := abs_le.mp (coarseBorder_abs_infDist_sub_height_le hΔ hτ hQp hdist hheight hpA hborder
    hbordercover hx70)
  have hbx := hheight x hx200
  have hQx : ‖Q x‖ ≤ dist x p + τ * Δ := by
    have h := (abs_le.mp (hdist x hx200 p hp)).2
    rw [hQp, dist_zero_right] at h
    linarith
  have hux : |(Q x).fst| ≤ 31 * Δ := by linarith [abs_fst_le_norm_withLp (Q x)]
  set z : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 ((Q x).fst, 2 * (Q x).snd) with hz
  obtain ⟨y, hy200, hQy⟩ := hcover z (by simp only [hz, WithLp.toLp_fst]; linarith)
    ⟨by simp only [hz, WithLp.toLp_snd]; linarith, by simp only [hz, WithLp.toLp_snd]; linarith⟩
  have hnz : ‖z‖ ≤ 31 * Δ + 2 * (Q x).snd := by
    have h := norm_withLp_le_abs_add_abs z
    simp only [hz, WithLp.toLp_fst, WithLp.toLp_snd,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * (Q x).snd)] at h
    linarith
  have hyp : dist y p < 70 * Δ := by
    have h := (abs_le.mp (hdist y hy200 p hp)).1
    rw [hQp, dist_zero_right] at h
    have hn := norm_sub_norm_le (Q y) z
    rw [← dist_eq_norm] at hn
    linarith
  have hy70 : y ∈ ball p (70 * Δ) := hyp
  have hay := abs_le.mp (coarseBorder_abs_infDist_sub_height_le hΔ hτ hQp hdist hheight hpA hborder
    hbordercover hy70)
  have hxz : dist (Q x) z = (Q x).snd := by
    rw [dist_withLp_eq_abs_snd_sub_of_fst_eq (z := Q x) (w := z) rfl]
    simp only [hz, WithLp.toLp_snd]
    rw [show (Q x).snd - 2 * (Q x).snd = -(Q x).snd by ring, abs_neg, abs_of_nonneg hbx]
  have hdxy := abs_le.mp (hdist x hx200 y hy200)
  have ht1 := dist_triangle (Q x) z (Q y)
  have ht2 := dist_triangle (Q x) (Q y) z
  rw [hxz, dist_comm z (Q y)] at ht1
  rw [hxz] at ht2
  have hsnd : |(Q y).snd - z.snd| ≤ τ * Δ := by
    have h := WithLp.dist_snd_le (Q y) z
    rw [Real.dist_eq] at h
    linarith
  have hzs : z.snd = 2 * (Q x).snd := by simp only [hz, WithLp.toLp_snd]
  rw [hzs] at hsnd
  have hs := abs_le.mp hsnd
  refine ⟨y, hy70, abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

end Chart

section

universe u v
variable {X : Type u} {Y : Type v} [mX : MetricSpace X] [MetricSpace Y]

theorem coarseBorder_distance_of_edge_maps {p : X} {q : Y} {C b s : ℝ} {hC : 0 ≤ C}
    {Δ τ b' s' : ℝ} {Λ : NNReal} {ρ : X → ℝ}
    (F : KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), q)) b)
    (G : KleinerLottApproximation.KleinerLottApprox q (⟨0, le_rfl, hC⟩ : Icc (0 : ℝ) C) s)
    (hρ : LipschitzWith Λ ρ) (hρpos : ∀ x, 0 < ρ x) (hρp : ρ p = 1)
    (hΔ : 1 ≤ Δ) (hτ : 0 < τ) (hτsmall : τ < 1 / 10000)
    (hscale : (Λ : ℝ) < 1 / (1000000 * Δ))
    (hend : (Λ : ℝ) < s' / (100000000 * Δ ^ 2))
    (hb'domain : b' < 1 / (1000000 * Δ)) (hs'domain : s' < 1 / (1000000 * Δ))
    (hb'error : b' < τ * Δ / 1000000000) (hs'error : s' < τ * Δ / 1000000000)
    (hsb' : s < b' / 100000) (hss' : s < s' / 100000)
    (hbs : b < s / 100000) (hlength : 200 * Δ ≤ C) :
    let A : Set X := closure {x | @isEdgePoint.{u, v} X
      (mX.rescale (ρ x)⁻¹ (inv_pos.mpr (hρpos x))) x Δ b' s'}
    (∀ x ∈ ball p (70 * Δ), |infDist x A - (F.stripMap G x).snd| ≤ 2 * (τ * Δ)) ∧
    ∀ x ∈ ball p (30 * Δ), infDist x A ≤ 12 * Δ →
      ∃ y ∈ ball p (70 * Δ), |dist x y - infDist x A| ≤ 4 * (τ * Δ) ∧
        |infDist y A - 2 * infDist x A| ≤ 7 * (τ * Δ) := by
  intro A
  obtain ⟨-, hpA, hQp, hheight, hdist, hcover, hborder, hbordercover⟩ :=
    F.coarse_border_of_lipschitz_scale (hC := hC) G hρ hρpos hρp hΔ hτ hτsmall hscale hend
      hb'domain hs'domain hb'error hs'error hsb' hss' hbs hlength
  have hΔ0 : 0 < Δ := by linarith
  have hcover' : ∀ z : WithLp 2 (ℝ × ℝ), |z.fst| ≤ 100 * Δ → z.snd ∈ Icc 0 (100 * Δ) →
      ∃ x ∈ ball p (200 * Δ), dist (F.stripMap G x) z ≤ τ * Δ := fun z h1 h2 => by
    obtain ⟨x, hx, hxz⟩ := hcover z h1 h2
    exact ⟨x, hx, hxz.le⟩
  have hbc' : ∀ t : ℝ, |t| ≤ 100 * Δ → ∃ a ∈ A ∩ ball p (190 * Δ),
      dist (F.stripMap G a) (WithLp.toLp 2 (t, (0 : ℝ))) ≤ τ * Δ := fun t ht => by
    obtain ⟨a, ⟨haE, ha⟩, hat⟩ := hbordercover t ht
    exact ⟨a, ⟨subset_closure haE, ha⟩, hat.le⟩
  refine ⟨fun x hx => coarseBorder_abs_infDist_sub_height_le hΔ0 (by linarith) hQp hdist
    (fun x _ => hheight x) hpA hborder hbc' hx, fun x hx hxA => ?_⟩
  exact exists_coarseBorder_outward_point hΔ0 (by linarith) hQp hdist (fun x _ => hheight x)
    hcover' hpA hborder hbc' hx hxA

end

end DifferentialGeometry.Geometry.Metric.Approximation
