module

public import Mathlib.Data.Set.Function
public import DifferentialGeometry.Analysis.Calculus.SqrtLipschitz
public import DifferentialGeometry.Geometry.Metric.Approximation.EdgeRescalingBounds
public import DifferentialGeometry.Geometry.Metric.Approximation.HalfPlaneExclusion
public import DifferentialGeometry.Geometry.Metric.Approximation.HalfPlaneObstruction
public import DifferentialGeometry.Geometry.Metric.Approximation.IntervalTargetRescaling
public import DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankLocality
public import DifferentialGeometry.Geometry.Metric.Approximation.RealProductRescaling
public import DifferentialGeometry.Geometry.Metric.Approximation.SmallFactorExclusion
public import DifferentialGeometry.Geometry.Metric.Approximation.SplittingRank
public import DifferentialGeometry.Geometry.Metric.LocalIsometry
public import DifferentialGeometry.Geometry.Metric.Scaling.LipschitzScale
public import DifferentialGeometry.Geometry.Metric.Scaling.Rescale

@[expose] public section

set_option autoImplicit false
open Set Metric Function

namespace DifferentialGeometry.Geometry.Metric.Approximation

universe u v
variable {X : Type u} [mX : MetricSpace X]

def isEdgePoint (p : X) (Δ β σ : ℝ) : Prop :=
  ∃ (Y : Type v) (mY : MetricSpace Y), letI := mY
    ∃ (q : Y) (C : ℝ) (hC : 0 ≤ C), 200 * Δ < C ∧
      Nonempty (KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), q)) β) ∧
      Nonempty (KleinerLottApproximation.KleinerLottApprox q (⟨0, le_rfl, hC⟩ : Icc (0 : ℝ) C) σ)

theorem isEdgePoint_of_recentered_interval {Y : Type v} [mY : MetricSpace Y]
    {p : X} {q : Y} {Δ C β σ β' σ' c : ℝ} (hC : 0 ≤ C)
    (F : KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), q)) β)
    (G : KleinerLottApproximation.KleinerLottApprox q (⟨0, le_rfl, hC⟩ : Icc (0 : ℝ) C) σ)
    (a : X) (hc : 0 < c) (hβ' : β' < 1) (hσ' : 0 < σ') (hσ'one : σ' < 1)
    (hlength : 200 * Δ ≤ C) (hcontraction : 200 * Δ * (1 - c) ≤ σ' / 100)
    (hFerror : 3 * c * β ≤ β') (hFdomain : dist a p + β'⁻¹ / c + 2 * β ≤ β⁻¹)
    (hGdomain : dist (F.toFun a).snd q + σ'⁻¹ / c + 2 * σ ≤ σ⁻¹)
    (hGerror : 2 * c * dist (F.toFun a).snd q + 3 * c * σ ≤ σ' / 2) :
    let : MetricSpace X := mX.rescale c hc
    isEdgePoint.{u, v} a Δ β' σ' := by
  let qa := (F.toFun a).snd
  let F' := F.recenterRescaleRealProduct a hc hFerror hβ' hFdomain
  have hG := G.exists_recenterRescaleInterval_strict hC (F.toFun a).snd hc hσ' hσ'one
    hlength hcontraction hGdomain hGerror
  obtain ⟨L, hL, hstrict, _, G', _, _⟩ := hG
  let : MetricSpace X := mX.rescale c hc
  refine ⟨Y, mY.rescale c hc, qa, L, hL, hstrict, ⟨F'⟩, ⟨G'⟩⟩

theorem isEdgePoint_of_lipschitz_scale {Y : Type v} [MetricSpace Y]
    {p a : X} {q : Y} {Δ C β σ β' σ' : ℝ} {Λ : NNReal} {ρ : X → ℝ}
    (hρ : LipschitzWith Λ ρ) (hρp : ρ p = 1) (hρa : 0 < ρ a)
    (hΔ : 1 ≤ Δ) (hC : 0 ≤ C)
    (F : KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), q)) β)
    (G : KleinerLottApproximation.KleinerLottApprox q (⟨0, le_rfl, hC⟩ : Icc (0 : ℝ) C) σ)
    (hβ' : 0 < β') (hσ' : 0 < σ')
    (hsmallβ' : β' < 1 / 10000) (hsmallσ' : σ' < 1 / 10000)
    (hscale : (Λ : ℝ) < 1 / (1000000 * Δ))
    (hend : (Λ : ℝ) < σ' / (100000000 * Δ ^ 2))
    (hβΔ : β' < 1 / (1000000 * Δ))
    (hσβ : σ < β' / 100000) (hσσ : σ < σ' / 100000)
    (hβσ : β < σ / 100000) (hββ : β < β' / 100000)
    (hlength : 200 * Δ ≤ C) (ha : dist a p ≤ 101 * Δ)
    (hqa : dist (F.toFun a).snd q < 2 * β) :
    let : MetricSpace X := mX.rescale (ρ a)⁻¹ (inv_pos.mpr hρa)
    isEdgePoint.{u, v} a Δ β' σ' := by
  have hclose : |ρ a - 1| ≤ 101 * Δ * Λ := by
    have hh := Scaling.abs_scale_ratio_sub_one_le hρ (p := p) (a := a) (by rw [hρp]; norm_num)
    rw [hρp, div_one, div_one] at hh
    exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_left ha Λ.coe_nonneg])
  obtain ⟨_, _, hFerror, hFdomain, hcontraction, hGdomain, hGerror⟩ :=
    edge_recenter_rescale_budgets hΔ Λ.coe_nonneg hρa F.error_pos G.error_pos
      hβ' hσ' hsmallβ' hsmallσ' hscale hend hβΔ hσβ hσσ hβσ hββ hclose
      dist_nonneg ha dist_nonneg hqa
  exact isEdgePoint_of_recentered_interval hC F G a (inv_pos.mpr hρa)
    (by linarith) hσ' (by linarith) hlength hcontraction hFerror hFdomain hGdomain hGerror

theorem abs_sub_le_of_sq {P Q A d e : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hP2 : P ^ 2 = A ^ 2 + d ^ 2) (hQ2 : Q ^ 2 = A ^ 2 + e ^ 2) : |P - Q| ≤ |d - e| := by
  have hP' : P = Real.sqrt (A ^ 2 + d ^ 2) := by
    rw [← hP2, Real.sqrt_sq hP]
  have hQ' : Q = Real.sqrt (A ^ 2 + e ^ 2) := by
    rw [← hQ2, Real.sqrt_sq hQ]
  rw [hP', hQ']
  exact Real.abs_sqrt_sq_add_sq_sub_le_of_abs A d e

theorem exists_halfPlane_map_of_isEdgePoint {X : Type u} [MetricSpace X] {p : X}
    {Δ b s : ℝ} (hb : b ≤ 1 / 6) (hs : s ≤ 1 / 7) (he : isEdgePoint.{u, v} p Δ b s) :
    0 < b ∧ 0 < s ∧ ∃ π : X → EuclideanSpace ℝ (Fin 2), π p = 0 ∧ (∀ x, 0 ≤ π x 1) ∧
      ∀ x ∈ ball p 6, ∀ y ∈ ball p 6, |(dist x y - ‖π x - π y‖)| ≤ b + s := by
  obtain ⟨Y, mY, q, C, hC, -, ⟨F⟩, ⟨G⟩⟩ := he
  have hb0 := F.error_pos
  have hs0 := G.error_pos
  have hb6 : 6 ≤ b⁻¹ := (le_inv_comm₀ (by norm_num) hb0).mpr (by simpa using hb)
  have hs7 : 7 ≤ s⁻¹ := (le_inv_comm₀ (by norm_num) hs0).mpr (by simpa using hs)
  let π : X → EuclideanSpace ℝ (Fin 2) := fun x =>
    !₂[(F.toFun x).fst, ((G.toFun (F.toFun x).snd : Icc (0 : ℝ) C) : ℝ)]
  refine ⟨hb0, hs0, π, ?_, fun x => (G.toFun (F.toFun x).snd).2.1, ?_⟩
  · have hFp : F.toFun p = WithLp.toLp 2 ((0 : ℝ), q) := F.basepoint
    have hGq : G.toFun q = ⟨0, le_rfl, hC⟩ := G.basepoint
    ext i
    fin_cases i <;> simp [π, hFp, hGq]
  intro x hx y hy
  have hxb : x ∈ ball p b⁻¹ := ball_subset_ball hb6 hx
  have hyb : y ∈ ball p b⁻¹ := ball_subset_ball hb6 hy
  have hFd := F.distortion x hxb y hyb
  have hsq := WithLp.prod_dist_sq_eq_add_sq (F.toFun x) (F.toFun y)
  have hy1 : (F.toFun x).snd ∈ ball q s⁻¹ := by
    have h1 := WithLp.dist_snd_le (F.toFun x) (WithLp.toLp 2 ((0 : ℝ), q))
    have h2 := F.radial_error x hxb
    have h3 : dist x p < 6 := hx
    rw [mem_ball]
    simp only [WithLp.toLp_snd] at h1
    rw [abs_le] at h2
    linarith [h2.2]
  have hy2 : (F.toFun y).snd ∈ ball q s⁻¹ := by
    have h1 := WithLp.dist_snd_le (F.toFun y) (WithLp.toLp 2 ((0 : ℝ), q))
    have h2 := F.radial_error y hyb
    have h3 : dist y p < 6 := hy
    rw [mem_ball]
    simp only [WithLp.toLp_snd] at h1
    rw [abs_le] at h2
    linarith [h2.2]
  have hGd := G.distortion _ hy1 _ hy2
  have hGe : dist (G.toFun (F.toFun x).snd) (G.toFun (F.toFun y).snd) =
      |((G.toFun (F.toFun x).snd : Icc (0 : ℝ) C) : ℝ) -
        ((G.toFun (F.toFun y).snd : Icc (0 : ℝ) C) : ℝ)| := by
    rw [Subtype.dist_eq, Real.dist_eq]
  rw [hGe] at hGd
  have hnorm : ‖π x - π y‖ ^ 2 = ((F.toFun x).fst - (F.toFun y).fst) ^ 2 +
      (((G.toFun (F.toFun x).snd : Icc (0 : ℝ) C) : ℝ) -
        ((G.toFun (F.toFun y).snd : Icc (0 : ℝ) C) : ℝ)) ^ 2 := by
    have : π x - π y = !₂[(F.toFun x).fst - (F.toFun y).fst,
        ((G.toFun (F.toFun x).snd : Icc (0 : ℝ) C) : ℝ) -
          ((G.toFun (F.toFun y).snd : Icc (0 : ℝ) C) : ℝ)] := by
      ext i
      fin_cases i <;> simp [π]
    rw [this, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
  have hd1 : dist (F.toFun x).fst (F.toFun y).fst ^ 2 =
      ((F.toFun x).fst - (F.toFun y).fst) ^ 2 := by
    rw [Real.dist_eq, sq_abs]
  generalize hg1 : ((G.toFun (F.toFun x).snd : Icc (0 : ℝ) C) : ℝ) = g₁ at hnorm hGd
  generalize hg2 : ((G.toFun (F.toFun y).snd : Icc (0 : ℝ) C) : ℝ) = g₂ at hnorm hGd
  generalize hdd : dist (F.toFun x).snd (F.toFun y).snd = d at hsq hGd
  have hd0 : 0 ≤ d := hdd ▸ dist_nonneg
  have hP := abs_sub_le_of_sq (P := dist (F.toFun x) (F.toFun y))
    (Q := ‖π x - π y‖) (A := (F.toFun x).fst - (F.toFun y).fst) (d := d) (e := |g₁ - g₂|)
    dist_nonneg (norm_nonneg _) (by rw [hsq, hd1]) (by rw [hnorm, sq_abs])
  have hGd' : |(d - |g₁ - g₂|)| ≤ s := by
    rw [abs_sub_comm]
    exact hGd
  have h6 := abs_sub_le (dist x y) (dist (F.toFun x) (F.toFun y)) ‖π x - π y‖
  rw [abs_sub_comm (dist x y) (dist (F.toFun x) (F.toFun y))] at h6
  linarith

theorem normSq_sub_le_of_halfPlane (z w : EuclideanSpace ℝ (Fin 2)) (h0 : 0 ≤ z 0 * w 0)
    (hz : 0 ≤ z 1) (hw : 0 ≤ w 1) : ‖z - w‖ ^ 2 ≤ ‖z‖ ^ 2 + ‖w‖ ^ 2 := by
  rw [DifferentialGeometry.Geometry.Metric.Approximation.norm_sq_fin_two, DifferentialGeometry.Geometry.Metric.Approximation.norm_sq_fin_two, DifferentialGeometry.Geometry.Metric.Approximation.norm_sq_fin_two]
  simp only [PiLp.sub_apply]
  nlinarith [mul_nonneg hz hw]

theorem exists_pair_mul_nonneg (a₁ a₂ a₃ : ℝ) :
    0 ≤ a₁ * a₂ ∨ 0 ≤ a₁ * a₃ ∨ 0 ≤ a₂ * a₃ := by
  by_contra h
  simp only [not_or, not_le] at h
  obtain ⟨h12, h13, h23⟩ := h
  nlinarith [mul_pos_of_neg_of_neg h13 h23, sq_nonneg a₃, mul_nonneg (sq_nonneg a₃)
    (le_of_lt (neg_pos.mpr h12))]

theorem not_isEdgePoint_of_three_points {X : Type u} [MetricSpace X] {p x₁ x₂ x₃ : X}
    {Δ b s r D : ℝ} (hb : b ≤ 1 / 6) (hs : s ≤ 1 / 7) (hr : r < 6)
    (h₁ : dist x₁ p ≤ r) (h₂ : dist x₂ p ≤ r) (h₃ : dist x₃ p ≤ r)
    (h₁₂ : D ≤ dist x₁ x₂) (h₁₃ : D ≤ dist x₁ x₃) (h₂₃ : D ≤ dist x₂ x₃)
    (hD : b + s ≤ D) (hgap : 2 * (r + (b + s)) ^ 2 < (D - (b + s)) ^ 2) :
    ¬ isEdgePoint.{u, v} p Δ b s := by
  intro he
  obtain ⟨hb0, hs0, π, hp, hH, hπ⟩ := exists_halfPlane_map_of_isEdgePoint hb hs he
  have hpb : p ∈ ball p 6 := mem_ball_self (by norm_num)
  have hmem : ∀ x : X, dist x p ≤ r → x ∈ ball p 6 := fun x hx => by
    rw [mem_ball]
    linarith
  have hnorm : ∀ x : X, dist x p ≤ r → ‖π x‖ ^ 2 ≤ (r + (b + s)) ^ 2 := by
    intro x hx
    have h := hπ x (hmem x hx) p hpb
    rw [hp, sub_zero, abs_le] at h
    have h0 := norm_nonneg (π x)
    have h1 : ‖π x‖ ≤ r + (b + s) := by linarith [h.1]
    exact pow_le_pow_left₀ h0 h1 2
  have hdist : ∀ x y : X, dist x p ≤ r → dist y p ≤ r → D ≤ dist x y →
      (D - (b + s)) ^ 2 ≤ ‖π x - π y‖ ^ 2 := by
    intro x y hx hy hxy
    have h := hπ x (hmem x hx) y (hmem y hy)
    rw [abs_le] at h
    have h1 : D - (b + s) ≤ ‖π x - π y‖ := by linarith [h.2]
    exact pow_le_pow_left₀ (by linarith) h1 2
  have key : ∀ x y : X, dist x p ≤ r → dist y p ≤ r → D ≤ dist x y →
      0 ≤ π x 0 * π y 0 → False := by
    intro x y hx hy hxy h0
    have h1 := normSq_sub_le_of_halfPlane (π x) (π y) h0 (hH x) (hH y)
    have h2 := hdist x y hx hy hxy
    have h3 := hnorm x hx
    have h4 := hnorm y hy
    linarith
  rcases exists_pair_mul_nonneg (π x₁ 0) (π x₂ 0) (π x₃ 0) with h | h | h
  · exact key x₁ x₂ h₁ h₂ h₁₂ h
  · exact key x₁ x₃ h₁ h₃ h₁₃ h
  · exact key x₂ x₃ h₂ h₃ h₂₃ h

theorem not_isEdgePoint_of_hasEuclideanSplitting_two {X : Type u} [MetricSpace X] {p : X}
    {β Δ b s : ℝ} (hβ : β ≤ 3 / 20) (h2 : SplittingRank.HasEuclideanSplitting.{u, v} p 2 β) (hb : b ≤ 1 / 6)
    (hs : s ≤ 1 / 7) (hbs : b + s ≤ 1 / 100) : ¬ isEdgePoint.{u, v} p Δ b s := by
  rintro ⟨Y, mY, q, C, hC, -, ⟨F⟩, ⟨G⟩⟩
  obtain ⟨Y', mY', q', ⟨f⟩⟩ := h2
  have hb0 := F.error_pos
  have hs0 := G.error_pos
  have hb6 : 6 ≤ b⁻¹ := (le_inv_comm₀ (by norm_num) hb0).mpr (by simpa using hb)
  have hs7 : 7 ≤ s⁻¹ := (le_inv_comm₀ (by norm_num) hs0).mpr (by simpa using hs)
  let π : X → EuclideanSpace ℝ (Fin 2) := fun x =>
    !₂[(F.toFun x).fst, ((G.toFun (F.toFun x).snd : Icc (0 : ℝ) C) : ℝ)]
  have hπ : ∀ x ∈ ball p 6, ∀ y ∈ ball p 6, |(dist x y - ‖π x - π y‖)| ≤ b + s := by
    intro x hx y hy
    have hxb : x ∈ ball p b⁻¹ := ball_subset_ball hb6 hx
    have hyb : y ∈ ball p b⁻¹ := ball_subset_ball hb6 hy
    have hFd := F.distortion x hxb y hyb
    have hsq := WithLp.prod_dist_sq_eq_add_sq (F.toFun x) (F.toFun y)
    have hy1 : (F.toFun x).snd ∈ ball q s⁻¹ := by
      have h1 := WithLp.dist_snd_le (F.toFun x) (WithLp.toLp 2 ((0 : ℝ), q))
      have h2 := F.radial_error x hxb
      have h3 : dist x p < 6 := hx
      rw [mem_ball]
      simp only [WithLp.toLp_snd] at h1
      rw [abs_le] at h2
      linarith [h2.2]
    have hy2 : (F.toFun y).snd ∈ ball q s⁻¹ := by
      have h1 := WithLp.dist_snd_le (F.toFun y) (WithLp.toLp 2 ((0 : ℝ), q))
      have h2 := F.radial_error y hyb
      have h3 : dist y p < 6 := hy
      rw [mem_ball]
      simp only [WithLp.toLp_snd] at h1
      rw [abs_le] at h2
      linarith [h2.2]
    have hGd := G.distortion _ hy1 _ hy2
    have hGe : dist (G.toFun (F.toFun x).snd) (G.toFun (F.toFun y).snd) =
        |((G.toFun (F.toFun x).snd : Icc (0 : ℝ) C) : ℝ) -
          ((G.toFun (F.toFun y).snd : Icc (0 : ℝ) C) : ℝ)| := by
      rw [Subtype.dist_eq, Real.dist_eq]
    rw [hGe] at hGd
    have hnorm : ‖π x - π y‖ ^ 2 = ((F.toFun x).fst - (F.toFun y).fst) ^ 2 +
        (((G.toFun (F.toFun x).snd : Icc (0 : ℝ) C) : ℝ) -
          ((G.toFun (F.toFun y).snd : Icc (0 : ℝ) C) : ℝ)) ^ 2 := by
      have : π x - π y = !₂[(F.toFun x).fst - (F.toFun y).fst,
          ((G.toFun (F.toFun x).snd : Icc (0 : ℝ) C) : ℝ) -
            ((G.toFun (F.toFun y).snd : Icc (0 : ℝ) C) : ℝ)] := by
        ext i
        fin_cases i <;> simp [π]
      rw [this, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two]
    have hd1 : dist (F.toFun x).fst (F.toFun y).fst ^ 2 =
        ((F.toFun x).fst - (F.toFun y).fst) ^ 2 := by
      rw [Real.dist_eq, sq_abs]
    generalize hg1 : ((G.toFun (F.toFun x).snd : Icc (0 : ℝ) C) : ℝ) = g₁ at hnorm hGd
    generalize hg2 : ((G.toFun (F.toFun y).snd : Icc (0 : ℝ) C) : ℝ) = g₂ at hnorm hGd
    generalize hdd : dist (F.toFun x).snd (F.toFun y).snd = d at hsq hGd
    have hd0 : 0 ≤ d := hdd ▸ dist_nonneg
    have hP := abs_sub_le_of_sq (P := dist (F.toFun x) (F.toFun y))
      (Q := ‖π x - π y‖) (A := (F.toFun x).fst - (F.toFun y).fst) (d := d) (e := |g₁ - g₂|)
      dist_nonneg (norm_nonneg _) (by rw [hsq, hd1]) (by rw [hnorm, sq_abs])
    have hGd' : |(d - |g₁ - g₂|)| ≤ s := by
      rw [abs_sub_comm]
      exact hGd
    have h5 := abs_sub (dist x y) ‖π x - π y‖
    have h6 := abs_sub_le (dist x y) (dist (F.toFun x) (F.toFun y)) ‖π x - π y‖
    rw [abs_sub_comm (dist x y) (dist (F.toFun x) (F.toFun y))] at h6
    linarith
  have hH : ∀ x ∈ ball p 6, 0 ≤ π x 1 := fun x _ => (G.toFun (F.toFun x).snd).2.1
  have hp0 : ‖π p‖ ≤ 1 / 20 := by
    have hFp : F.toFun p = WithLp.toLp 2 ((0 : ℝ), q) := F.basepoint
    have hGq : G.toFun q = ⟨0, le_rfl, hC⟩ := G.basepoint
    have : π p = 0 := by
      ext i
      fin_cases i <;> simp [π, hFp, hGq]
    rw [this, norm_zero]
    norm_num
  exact DifferentialGeometry.Geometry.Metric.Approximation.not_splitting_ge_two_at_halfplane_boundary_of_norm_le hβ (by linarith) π hπ hH hp0
    (n := 2) le_rfl q' ⟨f⟩

universe w

theorem not_isEdgePoint_of_thin_line {X : Type u} [mX : MetricSpace X] {p : X}
    {Δ b s δ D : ℝ} (hΔ : 1 ≤ Δ) (hbs : b + s ≤ 1 / 100) (hδD : δ + D ≤ 1 / 100)
    (hthin : ∃ (Z : Type w) (mZ : MetricSpace Z) (z : Z), letI := mZ
      (∀ y y' : Z, dist y y' ≤ D) ∧
      Nonempty (KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), z)) δ)) :
    ¬ isEdgePoint.{u, v} p Δ b s := by
  rintro ⟨Y, mY, q, C, hC, hCΔ, ⟨F⟩, ⟨G⟩⟩
  obtain ⟨Z, mZ, z, hZ, ⟨f⟩⟩ := hthin
  have hb0 := F.error_pos
  have hs0 := G.error_pos
  have hδ0 := f.error_pos
  have hD0 : 0 ≤ D := le_trans dist_nonneg (hZ z z)
  have hb1 : b ≤ 1 / 100 := by linarith
  have hs1 : s ≤ 1 / 100 := by linarith
  have hδ1 : δ ≤ 1 / 100 := by linarith
  have hbinv : 100 ≤ b⁻¹ := (le_inv_comm₀ (by norm_num) hb0).mpr (by simpa using hb1)
  have hsinv : 100 ≤ s⁻¹ := (le_inv_comm₀ (by norm_num) hs0).mpr (by simpa using hs1)
  have hδinv : 100 ≤ δ⁻¹ := (le_inv_comm₀ (by norm_num) hδ0).mpr (by simpa using hδ1)
  have hC4 : 4 ≤ C := by linarith
  let g : X → ℝ := fun x => ((G.toFun (F.toFun x).snd : Icc (0 : ℝ) C) : ℝ)
  have hnear : ∀ x : X, dist x p < 6 → dist (F.toFun x).snd q < s⁻¹ := by
    intro x hx
    have hxb : x ∈ ball p b⁻¹ := by
      rw [mem_ball]
      linarith
    have h1 := WithLp.dist_snd_le (F.toFun x) (WithLp.toLp 2 ((0 : ℝ), q))
    have h2 := F.radial_error x hxb
    simp only [WithLp.toLp_snd] at h1
    rw [abs_le] at h2
    linarith [h2.2]
  have hπ : ∀ x y : X, dist x p < 6 → dist y p < 6 →
      |dist x y - √(((F.toFun x).fst - (F.toFun y).fst) ^ 2 + (g x - g y) ^ 2)| ≤ b + s := by
    intro x y hx hy
    have hxb : x ∈ ball p b⁻¹ := by
      rw [mem_ball]
      linarith
    have hyb : y ∈ ball p b⁻¹ := by
      rw [mem_ball]
      linarith
    have hFd := F.distortion x hxb y hyb
    have hsq := WithLp.prod_dist_sq_eq_add_sq (F.toFun x) (F.toFun y)
    have hGd := G.distortion _ (mem_ball.mpr (hnear x hx)) _ (mem_ball.mpr (hnear y hy))
    have hGe : dist (G.toFun (F.toFun x).snd) (G.toFun (F.toFun y).snd) = |g x - g y| := by
      rw [Subtype.dist_eq, Real.dist_eq]
    rw [hGe] at hGd
    have hd1 : dist (F.toFun x).fst (F.toFun y).fst ^ 2 =
        ((F.toFun x).fst - (F.toFun y).fst) ^ 2 := by
      rw [Real.dist_eq, sq_abs]
    have hQ0 : 0 ≤ ((F.toFun x).fst - (F.toFun y).fst) ^ 2 + (g x - g y) ^ 2 := by positivity
    have hP := abs_sub_le_of_sq (P := dist (F.toFun x) (F.toFun y))
      (Q := √(((F.toFun x).fst - (F.toFun y).fst) ^ 2 + (g x - g y) ^ 2))
      (A := (F.toFun x).fst - (F.toFun y).fst)
      (d := dist (F.toFun x).snd (F.toFun y).snd) (e := |g x - g y|)
      dist_nonneg (Real.sqrt_nonneg _) (by rw [hsq, hd1])
      (by rw [Real.sq_sqrt hQ0, sq_abs])
    have hGd' : |(dist (F.toFun x).snd (F.toFun y).snd - |g x - g y|)| ≤ s := by
      rw [abs_sub_comm]
      exact hGd
    have h5 := abs_sub (dist x y) (dist (F.toFun x) (F.toFun y))
    have h6 := abs_sub_le (dist x y) (dist (F.toFun x) (F.toFun y))
      (√(((F.toFun x).fst - (F.toFun y).fst) ^ 2 + (g x - g y) ^ 2))
    rw [abs_sub_comm (dist x y) (dist (F.toFun x) (F.toFun y))] at h6
    linarith
  have hpt : ∀ u₁ u₂ : ℝ, |u₁| ≤ 3 → 0 ≤ u₂ → u₂ ≤ 4 → ∃ x : X, dist x p < 6 ∧
      |(F.toFun x).fst - u₁| < 2 * b ∧ |g x - u₂| < 2 * b + 3 * s := by
    intro u₁ u₂ hu₁ hu₂0 hu₂4
    let t : Icc (0 : ℝ) C := ⟨u₂, hu₂0, by linarith⟩
    have ht : dist t (⟨0, le_rfl, hC⟩ : Icc (0 : ℝ) C) < s⁻¹ - s := by
      rw [Subtype.dist_eq, Real.dist_eq]
      change |u₂ - 0| < s⁻¹ - s
      rw [sub_zero, abs_of_nonneg hu₂0]
      linarith
    obtain ⟨w, hw, hwt⟩ := G.coverage_witness t ht
    have hGw : dist (G.toFun w) (⟨0, le_rfl, hC⟩ : Icc (0 : ℝ) C) ≤ u₂ + 2 * s := by
      have h1 := dist_triangle (G.toFun w) t (⟨0, le_rfl, hC⟩ : Icc (0 : ℝ) C)
      have h2 : dist t (⟨0, le_rfl, hC⟩ : Icc (0 : ℝ) C) = u₂ := by
        rw [Subtype.dist_eq, Real.dist_eq]
        change |u₂ - 0| = u₂
        rw [sub_zero, abs_of_nonneg hu₂0]
      rw [dist_comm (G.toFun w) t] at h1
      linarith
    have hwq : dist w q ≤ u₂ + 3 * s := by
      have h1 := G.radial_error w hw
      rw [abs_le] at h1
      linarith [h1.1]
    let y : WithLp 2 (ℝ × Y) := WithLp.toLp 2 (u₁, w)
    have hyq : dist y (WithLp.toLp 2 ((0 : ℝ), q)) ≤ 51 / 10 := by
      have hsq := WithLp.prod_dist_sq_eq_add_sq y (WithLp.toLp 2 ((0 : ℝ), q))
      simp only [y, WithLp.toLp_fst, WithLp.toLp_snd, Real.dist_eq, sub_zero, sq_abs] at hsq
      have hu : u₁ ^ 2 ≤ 9 := by
        have := sq_abs u₁
        nlinarith [abs_nonneg u₁]
      have hw2 : dist w q ^ 2 ≤ (41 / 10) ^ 2 := by
        have := dist_nonneg (x := w) (y := q)
        nlinarith
      refine (sq_le_sq₀ dist_nonneg (by norm_num)).1 ?_
      nlinarith
    have hy : dist y (WithLp.toLp 2 ((0 : ℝ), q)) < b⁻¹ - b := by linarith
    obtain ⟨x, hx, hxy⟩ := F.coverage_witness y hy
    have hxp : dist x p < 6 := by
      have h1 := F.radial_error x hx
      rw [abs_le] at h1
      have h2 : dist (F.toFun x) (WithLp.toLp 2 ((0 : ℝ), q)) ≤
          dist (F.toFun x) y + dist y (WithLp.toLp 2 ((0 : ℝ), q)) := dist_triangle _ _ _
      rw [dist_comm (F.toFun x) y] at h2
      linarith [h1.1, h1.2]
    refine ⟨x, hxp, ?_, ?_⟩
    · have h1 := WithLp.dist_fst_le y (F.toFun x)
      have h2 : |u₁ - (F.toFun x).fst| ≤ dist u₁ (F.toFun x).fst := by rw [Real.dist_eq]
      simp only [y, WithLp.toLp_fst] at h1
      rw [abs_sub_comm]
      rw [Real.dist_eq] at h1
      linarith
    · have h1 := WithLp.dist_snd_le y (F.toFun x)
      simp only [y, WithLp.toLp_snd] at h1
      have h2 : dist w (F.toFun x).snd < 2 * b := lt_of_le_of_lt h1 hxy
      have hGd := G.distortion _ (mem_ball.mpr (hnear x hxp)) w hw
      have hGd1 : dist (G.toFun (F.toFun x).snd) (G.toFun w) ≤ dist (F.toFun x).snd w + s := by
        rw [abs_le] at hGd
        linarith [hGd.2]
      rw [dist_comm (F.toFun x).snd w] at hGd1
      have h3 : |g x - ((G.toFun w : Icc (0 : ℝ) C) : ℝ)| < 2 * b + s := by
        have := hGd1
        rw [Subtype.dist_eq, Real.dist_eq] at this
        change |g x - ((G.toFun w : Icc (0 : ℝ) C) : ℝ)| ≤ _ at this
        linarith
      have h4 : |u₂ - ((G.toFun w : Icc (0 : ℝ) C) : ℝ)| < 2 * s := by
        have := hwt
        rw [Subtype.dist_eq, Real.dist_eq] at this
        exact this
      have h5 := abs_sub_le (g x) ((G.toFun w : Icc (0 : ℝ) C) : ℝ) u₂
      rw [abs_sub_comm ((G.toFun w : Icc (0 : ℝ) C) : ℝ) u₂] at h5
      linarith
  obtain ⟨x₁, hx₁p, hx₁a, hx₁g⟩ := hpt (-3) 0 (by norm_num) le_rfl (by norm_num)
  obtain ⟨x₂, hx₂p, hx₂a, hx₂g⟩ := hpt 3 0 (by norm_num) le_rfl (by norm_num)
  obtain ⟨x₃, hx₃p, hx₃a, hx₃g⟩ := hpt 0 4 (by norm_num) (by norm_num) le_rfl
  have hpair : ∀ (xa xb : X) (ua₁ ua₂ ub₁ ub₂ L : ℝ), dist xa p < 6 → dist xb p < 6 →
      |(F.toFun xa).fst - ua₁| < 2 * b → |g xa - ua₂| < 2 * b + 3 * s →
      |(F.toFun xb).fst - ub₁| < 2 * b → |g xb - ub₂| < 2 * b + 3 * s →
      L ^ 2 = (ua₁ - ub₁) ^ 2 + (ua₂ - ub₂) ^ 2 → 0 ≤ L → |dist xa xb - L| ≤ 9 / 100 := by
    intro xa xb ua₁ ua₂ ub₁ ub₂ L hxa hxb h1 h2 h3 h4 hL hL0
    have hQ := hπ xa xb hxa hxb
    have hsq := Real.abs_sqrt_sq_add_sq_sub_le_l1 ((F.toFun xa).fst - (F.toFun xb).fst) (g xa - g xb)
      (ua₁ - ub₁) (ua₂ - ub₂)
    have hLs : √((ua₁ - ub₁) ^ 2 + (ua₂ - ub₂) ^ 2) = L := by
      rw [← hL, Real.sqrt_sq hL0]
    rw [hLs] at hsq
    have e1 : |((F.toFun xa).fst - (F.toFun xb).fst) - (ua₁ - ub₁)| < 4 * b := by
      have := abs_sub_le ((F.toFun xa).fst - ua₁) 0 ((F.toFun xb).fst - ub₁)
      rw [abs_lt] at h1 h3 ⊢
      constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]
    have e2 : |(g xa - g xb) - (ua₂ - ub₂)| < 4 * b + 6 * s := by
      rw [abs_lt] at h2 h4 ⊢
      constructor <;> linarith [h2.1, h2.2, h4.1, h4.2]
    have h5 := abs_sub_le (dist xa xb)
      (√(((F.toFun xa).fst - (F.toFun xb).fst) ^ 2 + (g xa - g xb) ^ 2)) L
    linarith
  have h12 : |dist x₁ x₂ - 11 / 2| ≤ 59 / 100 := by
    have h := hpair x₁ x₂ (-3) 0 3 0 6 hx₁p hx₂p hx₁a hx₁g hx₂a hx₂g (by norm_num) (by norm_num)
    rw [abs_le] at h ⊢
    constructor <;> linarith [h.1, h.2]
  have h13 : |dist x₁ x₃ - 11 / 2| ≤ 59 / 100 := by
    have h := hpair x₁ x₃ (-3) 0 0 4 5 hx₁p hx₃p hx₁a hx₁g hx₃a hx₃g (by norm_num) (by norm_num)
    rw [abs_le] at h ⊢
    constructor <;> linarith [h.1, h.2]
  have h23 : |dist x₂ x₃ - 11 / 2| ≤ 59 / 100 := by
    have h := hpair x₂ x₃ 3 0 0 4 5 hx₂p hx₃p hx₂a hx₂g hx₃a hx₃g (by norm_num) (by norm_num)
    rw [abs_le] at h ⊢
    constructor <;> linarith [h.1, h.2]
  have hd : ∀ i j : Fin 3, i ≠ j → |dist (![x₁, x₂, x₃] i) (![x₁, x₂, x₃] j) - 11 / 2| ≤
      59 / 100 := by
    intro i j hij
    have key : ∀ a b : X, |dist a b - 11 / 2| ≤ 59 / 100 → |dist b a - 11 / 2| ≤ 59 / 100 :=
      fun a b h => by rwa [dist_comm]
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h12
    · exact h13
    · exact key _ _ h12
    · exact absurd rfl hij
    · exact h23
    · exact key _ _ h13
    · exact key _ _ h23
    · exact absurd rfl hij
  refine not_small_factor_of_three_points.{w} (p := p) (β := δ) (D := D + 1 / 100)
    (κ := 59 / 100) (s := 11 / 2) ![x₁, x₂, x₃] (fun i => ?_) hd (by linarith) ?_
  · rw [mem_ball]
    fin_cases i
    · exact lt_of_lt_of_le hx₁p (by linarith)
    · exact lt_of_lt_of_le hx₂p (by linarith)
    · exact lt_of_lt_of_le hx₃p (by linarith)
  · refine ⟨Z, mZ, z, ?_, ?_, ⟨f⟩⟩
    · exact Metric.isBounded_iff.mpr ⟨D, fun a _ b _ => hZ a b⟩
    · have : Metric.diam (Set.univ : Set Z) ≤ D :=
        Metric.diam_le_of_forall_dist_le hD0 (fun a _ b _ => hZ a b)
      linarith

theorem not_isEdgePoint_sup_plane {Δ b s : ℝ} (hb : b ≤ 1 / 200) (hs : s ≤ 1 / 200) :
    ¬ isEdgePoint.{0, v} ((0, 0) : ℝ × ℝ) Δ b s := by
  intro he
  have hb6 : b ≤ 1 / 6 := by linarith
  have hs7 : s ≤ 1 / 7 := by linarith
  obtain ⟨hb0, hs0, -⟩ := exists_halfPlane_map_of_isEdgePoint hb6 hs7 he
  refine not_isEdgePoint_of_three_points (x₁ := ((1, 0) : ℝ × ℝ)) (x₂ := ((-1, 1) : ℝ × ℝ))
    (x₃ := ((-1, -1) : ℝ × ℝ)) (r := 1) (D := 2) hb6 hs7 (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    (by linarith) ?_ he
  · simp [Prod.dist_eq]
  · simp [Prod.dist_eq]
  · simp [Prod.dist_eq]
  · norm_num [Prod.dist_eq, Real.dist_eq]
  · norm_num [Prod.dist_eq, Real.dist_eq]
  · norm_num [Prod.dist_eq, Real.dist_eq]
  · nlinarith [hb0, hs0]

universe u'

section EdgeLocality

variable {X : Type u} {X' : Type u'} [MetricSpace X] [MetricSpace X']

theorem isEdgePoint_of_ballIsometry (φ : X' → X) {p' : X'} {p : X} (hp : φ p' = p) {R : ℝ}
    (hdist : ∀ x ∈ ball p' R, ∀ y ∈ ball p' R, dist (φ x) (φ y) = dist x y)
    (honto : ball p R ⊆ φ '' ball p' R) {Δ β σ : ℝ} (hβR : β⁻¹ ≤ R)
    (h : isEdgePoint.{u, v} p Δ β σ) : isEdgePoint.{u', v} p' Δ β σ := by
  obtain ⟨Y, mY, q, C, hC, hlen, ⟨F⟩, hG⟩ := h
  obtain ⟨hd, ho⟩ := ballIsometry_mono φ hp hβR hdist honto
  exact ⟨Y, mY, q, C, hC, hlen, ⟨F.pullback φ hp hd ho⟩, hG⟩

end EdgeLocality

section Scaled

variable {M : Type u} {M' : Type u'}

theorem isEdgePoint_rescale_iff_of_ballIsometry (m : MetricSpace M) (m' : MetricSpace M')
    (φ : M' → M) {p' : M'} {p : M} (hp : φ p' = p) {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c')
    (hcc : c' = c) {R : ℝ} (hR : 0 < R)
    (hdist : ∀ x ∈ @ball M' m'.toPseudoMetricSpace p' (R * c),
      ∀ y ∈ @ball M' m'.toPseudoMetricSpace p' (R * c),
        @dist M m.toDist (φ x) (φ y) = @dist M' m'.toDist x y)
    (himage : φ '' @ball M' m'.toPseudoMetricSpace p' (R * c) =
      @ball M m.toPseudoMetricSpace p (R * c))
    {Δ β σ : ℝ} (hβR : β⁻¹ ≤ R) :
    @isEdgePoint.{u', v} M' (m'.rescale c'⁻¹ (inv_pos.mpr hc')) p' Δ β σ ↔
      @isEdgePoint.{u, v} M (m.rescale c⁻¹ (inv_pos.mpr hc)) p Δ β σ := by
  subst hcc
  let mR := m.rescale c'⁻¹ (inv_pos.mpr hc)
  let mR' := m'.rescale c'⁻¹ (inv_pos.mpr hc')
  have hN : Nonempty M' := ⟨p'⟩
  have hballR : @ball M mR.toPseudoMetricSpace p R = @ball M m.toPseudoMetricSpace p (R * c') :=
    Scaling.rescale_inv_ball m hc p R
  have hballR' : @ball M' mR'.toPseudoMetricSpace p' R =
      @ball M' m'.toPseudoMetricSpace p' (R * c') :=
    Scaling.rescale_inv_ball m' hc' p' R
  have hdR : ∀ x ∈ @ball M' mR'.toPseudoMetricSpace p' R,
      ∀ y ∈ @ball M' mR'.toPseudoMetricSpace p' R,
        @dist M mR.toDist (φ x) (φ y) = @dist M' mR'.toDist x y := by
    intro x hx y hy
    rw [hballR'] at hx hy
    change c'⁻¹ * @dist M m.toDist (φ x) (φ y) = c'⁻¹ * @dist M' m'.toDist x y
    rw [hdist x hx y hy]
  have hiR : φ '' @ball M' mR'.toPseudoMetricSpace p' R = @ball M mR.toPseudoMetricSpace p R := by
    rw [hballR, hballR', himage]
  obtain ⟨hψp, hψd, hψo⟩ := @ballIsometry_symm M M' mR mR' hN φ p' p hp R hR hdR hiR
  constructor
  · intro h
    exact @isEdgePoint_of_ballIsometry M' M mR' mR
      (invFunOn φ (@ball M' mR'.toPseudoMetricSpace p' R)) p p' hψp R hψd hψo Δ β σ hβR h
  · intro h
    exact @isEdgePoint_of_ballIsometry M M' mR mR' φ p' p hp R hdR hiR.symm.subset Δ β σ hβR h

end Scaled

section WeakEdge

variable {M : Type u} {M' : Type u'} [m : MetricSpace M] [m' : MetricSpace M']

theorem infDist_weakEdge_eq_of_ballIsometry (φ : M' → M) (ρ : M → ℝ) (hρ : ∀ y, 0 < ρ y)
    (ρ' : M' → ℝ) (hρ' : ∀ y, 0 < ρ' y) (hρφ : ∀ y, ρ' y = ρ (φ y))
    {Δ β σ a Rb : ℝ} (ha : 0 < a) (hβ : 0 < β) {j' : M'}
    (hdist : ∀ x ∈ ball j' Rb, ∀ y ∈ ball j' Rb, dist (φ x) (φ y) = dist x y)
    (himage : φ '' ball j' Rb = ball (φ j') Rb)
    (hbudget : ∀ y ∈ ball j' (3 * a), 3 * a + β⁻¹ * ρ' y ≤ Rb)
    (hj : j' ∈ closure {y | @isEdgePoint.{u', v} M' (m'.rescale (ρ' y)⁻¹ (inv_pos.mpr (hρ' y)))
      y Δ β σ})
    (x' : M') (hx : x' ∈ ball j' a) :
    infDist x' (closure {y | @isEdgePoint.{u', v} M' (m'.rescale (ρ' y)⁻¹ (inv_pos.mpr (hρ' y)))
        y Δ β σ}) =
      infDist (φ x') (closure {y | @isEdgePoint.{u, v} M (m.rescale (ρ y)⁻¹ (inv_pos.mpr (hρ y)))
        y Δ β σ}) := by
  set S' := {y | @isEdgePoint.{u', v} M' (m'.rescale (ρ' y)⁻¹ (inv_pos.mpr (hρ' y))) y Δ β σ}
    with hS'
  set S := {y | @isEdgePoint.{u, v} M (m.rescale (ρ y)⁻¹ (inv_pos.mpr (hρ y))) y Δ β σ} with hS
  rw [infDist_closure, infDist_closure]
  have hj3 : j' ∈ ball j' (3 * a) := mem_ball_self (by positivity)
  have hRb3 : 3 * a < Rb := by
    have h1 := hbudget j' hj3
    have h2 : 0 < β⁻¹ * ρ' j' := mul_pos (inv_pos.mpr hβ) (hρ' j')
    linarith
  have hjRb : j' ∈ ball j' Rb := mem_ball_self (by linarith)
  have h3Rb : ∀ y ∈ ball j' (3 * a), y ∈ ball j' Rb := fun y hy => ball_subset_ball hRb3.le hy
  have htrans : ∀ y' ∈ ball j' (3 * a), (y' ∈ S' ↔ φ y' ∈ S) := by
    intro y' hy'
    have hb := hbudget y' hy'
    have hsub : ball y' (β⁻¹ * ρ' y') ⊆ ball j' Rb := fun z hz => by
      rw [mem_ball] at hz hy' ⊢
      calc dist z j' ≤ dist z y' + dist y' j' := dist_triangle _ _ _
        _ < β⁻¹ * ρ' y' + 3 * a := add_lt_add hz hy'
        _ ≤ Rb := by linarith
    have hy'Rb : y' ∈ ball j' Rb := h3Rb y' hy'
    have hdist' : ∀ x ∈ ball y' (β⁻¹ * ρ (φ y')), ∀ y ∈ ball y' (β⁻¹ * ρ (φ y')),
        dist (φ x) (φ y) = dist x y := by
      rw [← hρφ]
      exact fun x hx y hy => hdist x (hsub hx) y (hsub hy)
    have himage' : φ '' ball y' (β⁻¹ * ρ (φ y')) = ball (φ y') (β⁻¹ * ρ (φ y')) := by
      rw [← hρφ]
      apply Subset.antisymm
      · rintro _ ⟨z, hz, rfl⟩
        rw [mem_ball, hdist z (hsub hz) y' hy'Rb]
        exact hz
      · intro w hw
        have hwj : w ∈ ball (φ j') Rb := by
          rw [mem_ball] at hw hy' ⊢
          calc dist w (φ j') ≤ dist w (φ y') + dist (φ y') (φ j') := dist_triangle _ _ _
            _ = dist w (φ y') + dist y' j' := by rw [hdist y' hy'Rb j' hjRb]
            _ < β⁻¹ * ρ' y' + 3 * a := add_lt_add hw hy'
            _ ≤ Rb := by linarith
        rw [← himage] at hwj
        obtain ⟨z, hz, rfl⟩ := hwj
        refine ⟨z, ?_, rfl⟩
        rw [mem_ball, ← hdist z hz y' hy'Rb]
        exact hw
    exact isEdgePoint_rescale_iff_of_ballIsometry m m' φ rfl (hρ (φ y')) (hρ' y') (hρφ y')
      (inv_pos.mpr hβ) hdist' himage' le_rfl
  obtain ⟨y0, hy0S, hy0⟩ := Metric.mem_closure_iff.mp hj a ha
  have hxj : dist x' j' < a := hx
  have hy0j : dist y0 j' < a := by rw [dist_comm]; exact hy0
  have hy03 : y0 ∈ ball j' (3 * a) := by rw [mem_ball]; linarith
  have hx3 : x' ∈ ball j' (3 * a) := by rw [mem_ball]; linarith
  have hxy0 : dist x' y0 < 2 * a := by
    calc dist x' y0 ≤ dist x' j' + dist j' y0 := dist_triangle _ _ _
      _ < a + a := add_lt_add hxj hy0
      _ = 2 * a := by ring
  have hφy0 : φ y0 ∈ S := (htrans y0 hy03).mp hy0S
  have hdxy0 : dist (φ x') (φ y0) = dist x' y0 := hdist x' (h3Rb x' hx3) y0 (h3Rb y0 hy03)
  refine infDist_eq_of_local_match (r := 2 * a)
    ((infDist_le_dist_of_mem hy0S).trans_lt hxy0)
    ((infDist_le_dist_of_mem hφy0).trans_lt (hdxy0 ▸ hxy0)) ⟨y0, hy0S⟩ ⟨φ y0, hφy0⟩ ?_ ?_
  · intro y' hy'S hxy'
    have hy'3 : y' ∈ ball j' (3 * a) := by
      rw [mem_ball]
      calc dist y' j' ≤ dist y' x' + dist x' j' := dist_triangle _ _ _
        _ < 2 * a + a := by rw [dist_comm]; exact add_lt_add hxy' hxj
        _ = 3 * a := by ring
    exact ⟨φ y', (htrans y' hy'3).mp hy'S, hdist x' (h3Rb x' hx3) y' (h3Rb y' hy'3)⟩
  · intro y hyS hxy
    have hyj : y ∈ ball (φ j') Rb := by
      rw [mem_ball]
      calc dist y (φ j') ≤ dist y (φ x') + dist (φ x') (φ j') := dist_triangle _ _ _
        _ = dist y (φ x') + dist x' j' := by rw [hdist x' (h3Rb x' hx3) j' hjRb]
        _ < 2 * a + a := by rw [dist_comm]; exact add_lt_add hxy hxj
        _ ≤ Rb := by linarith
    rw [← himage] at hyj
    obtain ⟨y', hy'Rb, rfl⟩ := hyj
    have hy'3 : y' ∈ ball j' (3 * a) := by
      rw [mem_ball, ← hdist y' hy'Rb j' hjRb]
      calc dist (φ y') (φ j') ≤ dist (φ y') (φ x') + dist (φ x') (φ j') := dist_triangle _ _ _
        _ = dist (φ y') (φ x') + dist x' j' := by rw [hdist x' (h3Rb x' hx3) j' hjRb]
        _ < 2 * a + a := by rw [dist_comm]; exact add_lt_add hxy hxj
        _ = 3 * a := by ring
    exact ⟨y', (htrans y' hy'3).mpr hyS, (hdist x' (h3Rb x' hx3) y' hy'Rb).symm⟩

end WeakEdge

end DifferentialGeometry.Geometry.Metric.Approximation
