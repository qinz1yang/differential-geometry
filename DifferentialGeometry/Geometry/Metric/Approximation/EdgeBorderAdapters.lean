module

public import DifferentialGeometry.Geometry.Metric.Approximation.EdgeCoarseBorder
public import DifferentialGeometry.Geometry.Metric.Approximation.IntervalTargetExtension
public import DifferentialGeometry.Geometry.Metric.Scaling.RescaleComposition

public section

set_option autoImplicit false

open Set Metric

namespace DifferentialGeometry.Geometry.Metric.Approximation

theorem not_four_half_plane_border_directions {q₁p q₁m q₂p q₂m : WithLp 2 (ℝ × ℝ)} {e : ℝ}
    (he : 0 ≤ e) (hesmall : e ≤ 1 / 1000)
    (h₁p : 0 ≤ q₁p.snd) (h₁m : 0 ≤ q₁m.snd) (h₂p : 0 ≤ q₂p.snd) (h₂m : 0 ≤ q₂m.snd)
    (n₁p : |‖q₁p‖ - 1| ≤ e) (n₁m : |‖q₁m‖ - 1| ≤ e) (n₂p : |‖q₂p‖ - 1| ≤ e) (n₂m : |‖q₂m‖ - 1| ≤ e)
    (o₁ : |dist q₁p q₁m - 2| ≤ e) (o₂ : |dist q₂p q₂m - 2| ≤ e)
    (cpp : |dist q₁p q₂p - Real.sqrt 2| ≤ e) (cpm : |dist q₁p q₂m - Real.sqrt 2| ≤ e)
    (cmp : |dist q₁m q₂p - Real.sqrt 2| ≤ e) (cmm : |dist q₁m q₂m - Real.sqrt 2| ≤ e) : False := by
  let q : Fin 2 × Bool → WithLp 2 (ℝ × ℝ) := fun i =>
    if i.1 = 0 then (if i.2 then q₁m else q₁p) else (if i.2 then q₂m else q₂p)
  refine WithLp.not_approximate_orthogonal_cross_in_half_plane q he hesmall ?_ ?_ ?_ ?_
  · rintro ⟨i, t⟩
    fin_cases i <;> cases t <;> simpa [q]
  · rintro ⟨i, t⟩
    fin_cases i <;> cases t <;> simpa [q]
  · intro i
    fin_cases i <;> simpa [q]
  · intro s t
    cases s <;> cases t <;> simpa [q]

namespace KleinerLottApproximation.KleinerLottApprox

variable {Y : Type*} [MetricSpace Y] {q : Y} {C s Δ : ℝ}

theorem exists_endpoint_extension_strict (hC : 0 ≤ C)
    (G : KleinerLottApprox q (⟨0, le_rfl, hC⟩ : Icc (0 : ℝ) C) s)
    (hlength : 200 * Δ ≤ C) (hs : s < 1 / 4) :
    ∃ (L : ℝ) (hL : 0 ≤ L), L = max C (200 * Δ + s) ∧ 200 * Δ < L ∧
      ∃ G' : KleinerLottApprox q (⟨0, le_rfl, hL⟩ : Icc (0 : ℝ) L) (4 * s),
        ∀ y, (G'.toFun y : ℝ) = G.toFun y := by
  have hs0 := G.error_pos
  have hCL : C ≤ max C (200 * Δ + s) := le_max_left _ _
  have hLC : max C (200 * Δ + s) ≤ C + s := max_le (by linarith) (by linarith)
  refine ⟨max C (200 * Δ + s), hC.trans hCL, rfl,
    (show 200 * Δ < 200 * Δ + s by linarith).trans_le (le_max_right _ _),
    G.enlargeIntervalTarget hC hCL hLC hs, fun y => rfl⟩

end KleinerLottApproximation.KleinerLottApprox

universe u v
variable {X : Type u} {Y : Type v} [mX : MetricSpace X] [MetricSpace Y]

theorem isEdgePoint_of_physical_lipschitz_scale {p a : X} {q : Y}
    {Δ C β σ β' σ' : ℝ} {Λ : NNReal} {ρ : X → ℝ}
    (hρ : LipschitzWith Λ ρ) (hρpos : ∀ x, 0 < ρ x)
    (hΔ : 1 ≤ Δ) (hC : 0 ≤ C)
    (F : @KleinerLottApproximation.KleinerLottApprox X (WithLp 2 (ℝ × Y)) (mX.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))) _
      p (WithLp.toLp 2 ((0 : ℝ), q)) β)
    (G : KleinerLottApproximation.KleinerLottApprox q (⟨0, le_rfl, hC⟩ : Icc (0 : ℝ) C) σ)
    (hβ' : 0 < β') (hσ' : 0 < σ')
    (hsmallβ' : β' < 1 / 10000) (hsmallσ' : σ' < 1 / 10000)
    (hscale : (Λ : ℝ) < 1 / (1000000 * Δ))
    (hend : (Λ : ℝ) < σ' / (100000000 * Δ ^ 2))
    (hβΔ : β' < 1 / (1000000 * Δ))
    (hσβ : σ < β' / 100000) (hσσ : σ < σ' / 100000)
    (hβσ : β < σ / 100000) (hββ : β < β' / 100000)
    (hlength : 200 * Δ ≤ C) (ha : dist a p ≤ 101 * Δ * ρ p)
    (hqa : dist (@KleinerLottApproximation.KleinerLottApprox.toFun X (WithLp 2 (ℝ × Y))
      (mX.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))) _ p _ β F a).snd q < 2 * β) :
    @isEdgePoint.{u, v} X (mX.rescale (ρ a)⁻¹ (inv_pos.mpr (hρpos a))) a Δ β' σ' := by
  have hrpos : 0 < ρ a / ρ p := div_pos (hρpos a) (hρpos p)
  have hr := @Scaling.lipschitzWith_normalized_scale X mX ρ Λ hρ p (hρpos p)
  have hra : @dist X (mX.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))).toDist a p ≤ 101 * Δ := by
    rw [MetricSpace.rescale_dist, ← div_eq_inv_mul, div_le_iff₀ (hρpos p)]
    exact ha
  have h := @isEdgePoint_of_lipschitz_scale X (mX.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))) Y _
    p a q Δ C β σ β' σ' Λ
    (fun x => ρ x / ρ p) hr (div_self (hρpos p).ne') hrpos hΔ hC F G hβ' hσ' hsmallβ' hsmallσ'
    hscale hend hβΔ hσβ hσσ hβσ hββ hlength hra hqa
  have heq := mX.rescale_inv_ratio (hρpos p) (hρpos a)
  simp only at h
  rw [heq] at h
  exact h

theorem coarse_border_of_physical_lipschitz_scale {p : X} {q : Y} {C b s : ℝ} {hC : 0 ≤ C}
    {Δ τ b' s' : ℝ} {Λ : NNReal} {ρ : X → ℝ}
    (hρ : LipschitzWith Λ ρ) (hρpos : ∀ x, 0 < ρ x)
    (F : @KleinerLottApproximation.KleinerLottApprox X (WithLp 2 (ℝ × Y)) (mX.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))) _
      p (WithLp.toLp 2 ((0 : ℝ), q)) b)
    (G : KleinerLottApproximation.KleinerLottApprox q (⟨0, le_rfl, hC⟩ : Icc (0 : ℝ) C) s)
    (hΔ : 1 ≤ Δ) (hτ : 0 < τ) (hτsmall : τ < 1 / 10000)
    (hscale : (Λ : ℝ) < 1 / (1000000 * Δ))
    (hend : (Λ : ℝ) < s' / (100000000 * Δ ^ 2))
    (hb'domain : b' < 1 / (1000000 * Δ)) (hs'domain : s' < 1 / (1000000 * Δ))
    (hb'error : b' < τ * Δ / 1000000000) (hs'error : s' < τ * Δ / 1000000000)
    (hsb' : s < b' / 100000) (hss' : s < s' / 100000)
    (hbs : b < s / 100000) (hlength : 200 * Δ ≤ C) :
    let E : Set X := {x | @isEdgePoint.{u, v} X
      (mX.rescale (ρ x)⁻¹ (inv_pos.mpr (hρpos x))) x Δ b' s'}
    letI := mX.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))
    IsClosed (closure E) ∧ p ∈ closure E ∧ F.stripMap G p = 0 ∧
      (∀ x, 0 ≤ (F.stripMap G x).snd) ∧
      (∀ x ∈ ball p (200 * Δ), ∀ y ∈ ball p (200 * Δ),
        |dist (F.stripMap G x) (F.stripMap G y) - dist x y| ≤ τ * Δ) ∧
      (∀ y : WithLp 2 (ℝ × ℝ), |y.fst| ≤ 100 * Δ → y.snd ∈ Icc 0 (100 * Δ) →
        ∃ x ∈ ball p (200 * Δ), dist (F.stripMap G x) y < τ * Δ) ∧
      (∀ a ∈ closure E ∩ ball p (190 * Δ), (F.stripMap G a).snd ≤ τ * Δ) ∧
      ∀ t : ℝ, |t| ≤ 100 * Δ → ∃ a ∈ E ∩ ball p (190 * Δ),
        dist (F.stripMap G a) (WithLp.toLp 2 (t, (0 : ℝ))) < τ * Δ := by
  have hr := @Scaling.lipschitzWith_normalized_scale X mX ρ Λ hρ p (hρpos p)
  have h := @KleinerLottApproximation.KleinerLottApprox.coarse_border_of_lipschitz_scale X Y
    (mX.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))) _ p q C b s hC Δ τ b' s'
    Λ (fun x => ρ x / ρ p) F G hr (fun x => div_pos (hρpos x) (hρpos p))
    (div_self (hρpos p).ne') hΔ hτ hτsmall hscale hend hb'domain hs'domain hb'error hs'error
    hsb' hss' hbs hlength
  intro E
  have hE : {x | @isEdgePoint.{u, v} X ((mX.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))).rescale
      (ρ x / ρ p)⁻¹ (inv_pos.mpr (div_pos (hρpos x) (hρpos p)))) x Δ b' s'} = E := by
    ext x
    simp only [mem_ofPred_eq, E]
    rw [mX.rescale_inv_ratio (hρpos p) (hρpos x)]
  simp only at h
  rw [hE] at h
  exact h

theorem exists_coarse_border_chart_of_isEdgePoint {Δ τ b s b' s' : ℝ} {Λ : NNReal} {ρ : X → ℝ}
    (hρ : LipschitzWith Λ ρ) (hρpos : ∀ x, 0 < ρ x)
    (hΔ : 1 ≤ Δ) (hτ : 0 < τ) (hτsmall : τ < 1 / 10000)
    (hscale : (Λ : ℝ) < 1 / (1000000 * Δ))
    (hend : (Λ : ℝ) < s' / (100000000 * Δ ^ 2))
    (hb'domain : b' < 1 / (1000000 * Δ)) (hs'domain : s' < 1 / (1000000 * Δ))
    (hb'error : b' < τ * Δ / 1000000000) (hs'error : s' < τ * Δ / 1000000000)
    (hsb' : s < b' / 100000) (hss' : s < s' / 100000) (hbs : b < s / 100000) (p : X)
    (hp : @isEdgePoint.{u, v} X (mX.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))) p Δ b s) :
    ∃ Q : X → WithLp 2 (ℝ × ℝ), Q p = 0 ∧
      (∀ x ∈ ball p (200 * (Δ * ρ p)), ∀ y ∈ ball p (200 * (Δ * ρ p)),
        |dist (Q x) (Q y) - dist x y| ≤ τ * (Δ * ρ p)) ∧
      (∀ x ∈ ball p (200 * (Δ * ρ p)), 0 ≤ (Q x).snd) ∧
      (∀ z : WithLp 2 (ℝ × ℝ), |z.fst| ≤ 100 * (Δ * ρ p) →
        z.snd ∈ Icc 0 (100 * (Δ * ρ p)) →
          ∃ x ∈ ball p (200 * (Δ * ρ p)), dist (Q x) z ≤ τ * (Δ * ρ p)) ∧
      p ∈ closure {x | @isEdgePoint.{u, v} X (mX.rescale (ρ x)⁻¹ (inv_pos.mpr (hρpos x)))
        x Δ b' s'} ∧
      (∀ a ∈ closure {x | @isEdgePoint.{u, v} X (mX.rescale (ρ x)⁻¹ (inv_pos.mpr (hρpos x)))
          x Δ b' s'} ∩ ball p (190 * (Δ * ρ p)), (Q a).snd ≤ τ * (Δ * ρ p)) ∧
      (∀ t : ℝ, |t| ≤ 100 * (Δ * ρ p) →
        ∃ a ∈ closure {x | @isEdgePoint.{u, v} X (mX.rescale (ρ x)⁻¹ (inv_pos.mpr (hρpos x)))
          x Δ b' s'} ∩ ball p (190 * (Δ * ρ p)),
          dist (Q a) (WithLp.toLp 2 (t, (0 : ℝ))) ≤ τ * (Δ * ρ p)) := by
  obtain ⟨Y, mY, q, C, hC, hCΔ, ⟨F⟩, ⟨G⟩⟩ := hp
  obtain ⟨-, hpA, hS0, hSnn, hSd, hSc, hSb, hSbc⟩ :=
    coarse_border_of_physical_lipschitz_scale (X := X) (Y := Y) (hC := hC) hρ hρpos F G hΔ hτ hτsmall
      hscale hend hb'domain hs'domain hb'error hs'error hsb' hss' hbs hCΔ.le
  have hc : 0 < ρ p := hρpos p
  have hball : ∀ r : ℝ, ∀ x : X,
      x ∈ @ball X (mX.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))).toPseudoMetricSpace p r ↔
        x ∈ ball p (r * (ρ p)) := by
    intro r x
    change (ρ p)⁻¹ * dist x p < r ↔ dist x p < r * (ρ p)
    rw [← div_eq_inv_mul, div_lt_iff₀ hc]
  let S : X → WithLp 2 (ℝ × ℝ) :=
    letI := mX.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))
    F.stripMap G
  have hcnorm : ‖(ρ p)‖ = (ρ p) := Real.norm_of_nonneg hc.le
  refine ⟨fun x => (ρ p) • S x, ?_, ?_, ?_, ?_, hpA, ?_, ?_⟩
  · change (ρ p) • S p = 0
    rw [show S p = 0 from hS0, smul_zero]
  · intro x hx y hy
    have hx' : x ∈ @ball X (mX.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))).toPseudoMetricSpace p
        (200 * Δ) := (hball _ x).mpr (by rwa [mul_assoc])
    have hy' : y ∈ @ball X (mX.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))).toPseudoMetricSpace p
        (200 * Δ) := (hball _ y).mpr (by rwa [mul_assoc])
    have h : |dist (S x) (S y) - (ρ p)⁻¹ * dist x y| ≤ τ * Δ := hSd x hx' y hy'
    rw [dist_smul₀, hcnorm]
    have hxy : dist x y = (ρ p) * ((ρ p)⁻¹ * dist x y) := by field_simp
    rw [hxy, ← mul_sub, abs_mul, abs_of_pos hc]
    calc (ρ p) * |dist (S x) (S y) - (ρ p)⁻¹ * dist x y| ≤ (ρ p) * (τ * Δ) :=
          mul_le_mul_of_nonneg_left h hc.le
      _ = τ * (Δ * (ρ p)) := by ring
  · intro x _
    change 0 ≤ ((ρ p) • S x).snd
    rw [WithLp.smul_snd, smul_eq_mul]
    exact mul_nonneg hc.le (hSnn x)
  · intro z hz1 hz2
    have hz1' : |((ρ p)⁻¹ • z).fst| ≤ 100 * Δ := by
      rw [WithLp.smul_fst, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hc), ← div_eq_inv_mul,
        div_le_iff₀ hc]
      linarith
    have hz2' : ((ρ p)⁻¹ • z).snd ∈ Icc 0 (100 * Δ) := by
      rw [WithLp.smul_snd, smul_eq_mul]
      refine ⟨mul_nonneg (inv_nonneg.mpr hc.le) hz2.1, ?_⟩
      rw [← div_eq_inv_mul, div_le_iff₀ hc]
      linarith [hz2.2]
    obtain ⟨x, hx, hxz⟩ := hSc ((ρ p)⁻¹ • z) hz1' hz2'
    refine ⟨x, by rw [← mul_assoc]; exact (hball _ x).mp hx, ?_⟩
    have hzz : z = (ρ p) • ((ρ p)⁻¹ • z) := by rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
    change dist ((ρ p) • S x) z ≤ τ * (Δ * (ρ p))
    rw [hzz, dist_smul₀, hcnorm]
    have h2 : (ρ p) * dist (S x) ((ρ p)⁻¹ • z) ≤ (ρ p) * (τ * Δ) := mul_le_mul_of_nonneg_left hxz.le hc.le
    linarith
  · rintro a ⟨haA, ha⟩
    have ha' : a ∈ @ball X (mX.rescale (ρ p)⁻¹ (inv_pos.mpr (hρpos p))).toPseudoMetricSpace p
        (190 * Δ) := (hball _ a).mpr (by rwa [mul_assoc])
    have h : (S a).snd ≤ τ * Δ := hSb a ⟨haA, ha'⟩
    change ((ρ p) • S a).snd ≤ τ * (Δ * (ρ p))
    rw [WithLp.smul_snd, smul_eq_mul]
    have h2 := mul_le_mul_of_nonneg_left h hc.le
    linarith
  · intro t ht
    have ht' : |t / (ρ p)| ≤ 100 * Δ := by
      rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]
      linarith
    obtain ⟨y0, ⟨hy0E, hy0⟩, hy0t⟩ := hSbc (t / (ρ p)) ht'
    refine ⟨y0, ⟨subset_closure hy0E, by rw [← mul_assoc]; exact (hball _ y0).mp hy0⟩, ?_⟩
    have htt : (WithLp.toLp 2 (t, (0 : ℝ)) : WithLp 2 (ℝ × ℝ)) =
        (ρ p) • WithLp.toLp 2 (t / (ρ p), (0 : ℝ)) := by
      rw [← WithLp.toLp_smul, Prod.smul_mk, smul_eq_mul, smul_zero, mul_div_cancel₀ t hc.ne']
    have hy0t' : dist (S y0) (WithLp.toLp 2 (t / (ρ p), (0 : ℝ))) ≤ τ * Δ := le_of_lt hy0t
    change dist ((ρ p) • S y0) (WithLp.toLp 2 (t, (0 : ℝ))) ≤ τ * (Δ * (ρ p))
    rw [htt, dist_smul₀, hcnorm]
    have h2 := mul_le_mul_of_nonneg_left hy0t' hc.le
    linarith

end DifferentialGeometry.Geometry.Metric.Approximation
