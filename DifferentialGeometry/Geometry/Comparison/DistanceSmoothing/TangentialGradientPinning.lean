module

public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.LongTestValues
public import DifferentialGeometry.Geometry.Comparison.AdaptedStabilityRiemannian
public import DifferentialGeometry.Geometry.Comparison.Toponogov.ScaledRiemannianProductAnchors
public import DifferentialGeometry.Geometry.Metric.Approximation.EndpointProductLifts
public import DifferentialGeometry.Geometry.Metric.Approximation.KleinerLott
public import DifferentialGeometry.Geometry.Metric.BasicBounds
public import DifferentialGeometry.Geometry.Operator.Gradient.Comparison

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set Metric
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Topology
open DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Comparison.DistanceSmoothing

namespace DifferentialGeometry.Geometry.Comparison.DistanceSmoothing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]

private theorem sqrt_le_third {A ι : ℝ} (hι : 0 < ι) (hA : A ≤ ι ^ 2 / 9) :
    Real.sqrt A ≤ ι / 3 := by
  have h := Real.sqrt_le_sqrt (show A ≤ (ι / 3) ^ 2 by linarith)
  rwa [Real.sqrt_sq (by positivity)] at h

universe uE uH u v

theorem exists_tangential_gradient_pinning {ι : ℝ} (hι : 0 < ι) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ Δ : ℝ, 0 < Δ → ∃ b₀ : ℝ, 0 < b₀ ∧
      ∀ σ θ b : ℝ, 0 ≤ σ → σ ≤ σ₀ → θ ≤ σ₀ → 0 < b → b < b₀ →
      ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
        (H : Type uH) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
        (M : Type u) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [SigmaCompactSpace M] [CompleteSpace M]
        [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
        [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
        (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
        (Y : Type v) [MetricSpace Y] (p : M) (y₀ : Y)
        (α : KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), y₀)) b),
        (∀ z ∈ Metric.ball p b⁻¹, SectionalBoundedBelowAt g z (-b ^ 2)) →
        ∀ f : M → ℝ, LipschitzWith (Real.toNNReal (1 + σ)) f →
        (∀ x ∈ Metric.ball p (100 * Δ), ∀ x' ∈ Metric.ball p (1000 * Δ),
          100 * Δ < dist x x' → ∀ w : TangentSpace I x, g.inner x w w = 1 →
          intrinsicGeodesic g hEnorm x w (dist x x') = x' →
          |mvfderiv (I := I) f x w - ((α.toFun x').fst - (α.toFun x).fst) / dist x x'| < σ) →
        ∀ y ∈ Metric.ball p (16 * Δ), MDifferentiableAt I 𝓘(ℝ, ℝ) f y →
        ∀ a : M, Δ / 80 ≤ dist y a → dist y a ≤ 40 * Δ →
        (1 - θ) * dist y a ≤ (α.toFun a).fst - (α.toFun y).fst →
        ∀ v : TangentSpace I y, g.inner y v v = 1 →
        intrinsicGeodesic g hEnorm y v (dist y a) = a →
        ∀ X : TangentSpace I y,
          |mvfderiv (I := I) f y X - g.inner y v X| ≤ ι * Real.sqrt (g.inner y X X) := by
  set η₀ : ℝ := min 1 (ι ^ 2 / 100) with hη₀
  have hη₀pos : 0 < η₀ := lt_min one_pos (by positivity)
  have hη₀one : η₀ ≤ 1 := min_le_left _ _
  have hη₀ι : η₀ ≤ ι ^ 2 / 100 := min_le_right _ _
  set τ : ℝ := η₀ / 4 with hτ
  have hτpos : 0 < τ := by positivity
  refine ⟨η₀ / 4, by positivity, ?_⟩
  intro Δ hΔ
  obtain ⟨β₁, hβ₁, hA⟩ := exists_scaled_product_anchor_directions (L := Δ / 100) (R := 30000)
    (τ := τ) (by positivity) (by norm_num) hτpos
  refine ⟨min (β₁ / 4) (min (1 / (300 * Δ + 10)) (min (10 * Δ * η₀) (Δ / 100))),
    lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity))),
    ?_⟩
  intro σ θ b hσ hσ₀ hθ hb hb₀ E _ _ _ _ H _ I _ M _ _ _ _ _ _ _ _ g hEnorm Y _ p y₀ α hsec
    f hflip htest y hy hfy a ha1 ha2 hD v hv hva X
  have hbβ : b < β₁ / 4 := hb₀.trans_le (min_le_left _ _)
  have hb300 : b < 1 / (300 * Δ + 10) :=
    hb₀.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hbη : b < 10 * Δ * η₀ :=
    hb₀.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hbΔ : b < Δ / 100 :=
    hb₀.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hbinv : 300 * Δ + 10 ≤ b⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hb]
    exact hb300.le.trans (by rw [one_div])
  have hbone : b ≤ 1 / 10 := by
    have h10 : (10 : ℝ) ≤ b⁻¹ := by linarith only [hbinv, hΔ]
    have h := mul_le_mul_of_nonneg_left h10 hb.le
    rw [mul_inv_cancel₀ hb.ne'] at h
    linarith only [h]
  have hd (x z : M) : (riemannianEDist I x z).toReal = dist x z := by
    rw [← IsRiemannianManifold.out, edist_dist, ENNReal.toReal_ofReal dist_nonneg]
  have hyp : dist y p < 16 * Δ := hy
  have hyball : y ∈ ball p b⁻¹ := mem_ball.mpr (by linarith only [hyp, hbinv, hΔ])
  have hrad := (abs_le.mp (α.radial_error y hyball)).2
  have hfy0 := WithLp.dist_fst_le (α.toFun y) (WithLp.toLp 2 ((0 : ℝ), y₀))
  have hsy0 := WithLp.dist_snd_le (α.toFun y) (WithLp.toLp 2 ((0 : ℝ), y₀))
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.dist_eq, sub_zero] at hfy0 hsy0
  set T₀ : ℝ := 200 * Δ with hT₀
  have hT₀pos : 0 < T₀ := by positivity
  have hbuffer : |(α.toFun y).fst + T₀| + dist (α.toFun y).snd y₀ + 3 * b < b⁻¹ := by
    have := abs_add_le (α.toFun y).fst T₀
    rw [abs_of_pos hT₀pos] at this
    linarith only [this, hfy0, hsy0, hrad, hyp, hT₀, hbone, hbinv, hΔ]
  obtain ⟨l, hlp, hlimg, -⟩ := α.exists_product_lift_radius _ _ hbuffer
  set tgt : WithLp 2 (ℝ × Y) := WithLp.toLp 2 ((α.toFun y).fst + T₀, (α.toFun y).snd)
  have hlp' : dist l p < 232 * Δ + 5 * b := by
    have := abs_add_le (α.toFun y).fst T₀
    rw [abs_of_pos hT₀pos] at this
    linarith only [hlp, this, hfy0, hsy0, hrad, hyp, hT₀]
  have hlball : l ∈ ball p b⁻¹ :=
    mem_ball.mpr (by linarith only [hlp', hbone, hbinv, hΔ])
  have htgt : dist (α.toFun y) tgt = T₀ := by
    have hdist : dist (α.toFun y) tgt =
        Real.sqrt (dist (α.toFun y).fst tgt.fst ^ 2 + dist (α.toFun y).snd tgt.snd ^ 2) := by
      simpa [Real.sqrt_eq_rpow, Real.rpow_two] using
        (WithLp.prod_dist_eq_add (p := 2) (by norm_num : 0 < (2 : ENNReal).toReal) (α.toFun y) tgt)
    rw [hdist]
    change Real.sqrt (dist (α.toFun y).fst ((α.toFun y).fst + T₀) ^ 2 +
      dist (α.toFun y).snd (α.toFun y).snd ^ 2) = T₀
    rw [dist_self, Real.dist_eq, show (α.toFun y).fst - ((α.toFun y).fst + T₀) = -T₀ by ring,
      abs_neg, abs_of_pos hT₀pos, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hT₀pos.le]
  have hyl : |dist y l - T₀| < 3 * b := by
    have h1 := abs_le.mp (α.distortion y hyball l hlball)
    have h2 := dist_triangle (α.toFun y) tgt (α.toFun l)
    have h3 := dist_triangle (α.toFun y) (α.toFun l) tgt
    rw [dist_comm tgt (α.toFun l)] at h2
    rw [abs_lt]
    constructor <;> linarith only [h1.1, h1.2, h2, h3, hlimg, htgt]
  have hul : T₀ - 2 * b ≤ (α.toFun l).fst - (α.toFun y).fst := by
    have h := (WithLp.dist_fst_le (α.toFun l) tgt).trans_lt hlimg
    simp only [tgt, WithLp.toLp_fst, Real.dist_eq] at h
    linarith only [(abs_lt.mp h).1]
  have hdyl : 0 < dist y l := by
    linarith only [(abs_lt.mp hyl).1, hT₀, hbΔ, hΔ]
  set eb : ℝ := 5 * b / T₀ with heb
  have heb0 : 0 ≤ eb := by positivity
  have hebT : eb * T₀ = 5 * b := by rw [heb]; field_simp
  have hebη : eb ≤ η₀ / 4 := by
    rw [heb, div_le_iff₀ hT₀pos, hT₀]
    linarith only [hbη]
  have hslope : 1 - eb ≤ ((α.toFun l).fst - (α.toFun y).fst) / dist y l := by
    rw [le_div_iff₀ hdyl]
    have heb1 : 0 ≤ 1 - eb := by linarith only [hebη, hη₀one]
    have hup : dist y l < T₀ + 3 * b := by linarith only [(abs_lt.mp hyl).2]
    linarith only [hul, hebT, mul_le_mul_of_nonneg_left hup.le heb1,
      mul_nonneg hb.le heb0]
  obtain ⟨wP, hwP, hwPl⟩ := exists_unit_intrinsic_vector_of_pos_distance g hEnorm y l
    (by rw [hd]; exact hdyl)
  rw [hd] at hwPl
  have htP := abs_lt.mp (htest y (mem_ball.mpr (by linarith only [hyp, hΔ]))
    l (mem_ball.mpr (by linarith only [hlp', hbΔ, hΔ]))
    (by linarith only [(abs_lt.mp hyl).1, hT₀, hbΔ, hΔ]) wP hwP hwPl)
  have hsatP : 1 - (σ + eb) ≤ mvfderiv (I := I) f y wP := by
    linarith only [htP.1, hslope]
  have hunit : ∀ w : TangentSpace I y, g.inner y w w = 1 →
      |mvfderiv (I := I) f y w| ≤ 1 + σ := fun w hw =>
    DifferentialGeometry.Geometry.Comparison.abs_mvfderiv_le_of_lipschitzOn g hEnorm
      isOpen_univ (mem_univ y) hfy (fun x _ z _ => by
        have h := hflip.dist_le_mul x z
        rwa [Real.dist_eq, Real.coe_toNNReal _ (by linarith only [hσ])] at h) w hw
  have hR := abs_sub_le_of_direction_saturation g hEnorm (α := σ) (ε := σ + eb)
    (by linarith only [hσ, heb0]) (by linarith only [hσ, heb0])
    (DifferentialGeometry.Geometry.Operator.abs_mvfderiv_le_mul_sqrt_of_unit g hEnorm hunit) hwP hsatP X
  have h4 : (4 * b)⁻¹ = b⁻¹ / 4 := by rw [mul_inv]; ring
  obtain ⟨α', hα'⟩ := DifferentialGeometry.Geometry.Collapse.exists_recentered_product_approx α y (δ := 4 * b)
    (by linarith only [hb]) (by linarith only [hbone])
    (by rw [h4]; linarith only [hyp, hbinv, hbone, hΔ])
  have hsec' : ∀ z ∈ ball y (4 * b)⁻¹, SectionalBoundedBelowAt g z (-(4 * b) ^ 2) := by
    intro z hz
    refine SectionalBoundedBelowAt.mono (hsec z ?_) ?_
    · have ht := dist_triangle z y p
      have hz' : dist z y < (4 * b)⁻¹ := hz
      rw [h4] at hz'
      exact mem_ball.mpr (by linarith only [ht, hz', hyp, hbinv, hΔ])
    · linarith only [sq_nonneg b, show (4 * b) ^ 2 = 16 * b ^ 2 by ring]
  obtain ⟨A, hAaway, -, -, htestA⟩ := hA (4 * b) (by positivity)
    (by linarith only [hbβ]) E H I M g hEnorm
    Y y (α.toFun y).snd α' hsec'
  have hyA : 0 < dist y A := by
    have h := hAaway
    rw [mem_ball, not_lt] at h
    rw [dist_comm]
    linarith only [h, show 0 < 2 * (Δ / 100) by positivity]
  obtain ⟨U, hU, hUA⟩ := exists_unit_intrinsic_vector_of_pos_distance g hEnorm y A
    (by rw [hd]; exact hyA)
  rw [hd] at hUA
  have hyy : y ∈ ball y (2 * (Δ / 100)) := mem_ball_self (by positivity)
  have hcoord (z : M) : (α'.toFun z).fst - (α'.toFun y).fst =
      (α.toFun z).fst - (α.toFun y).fst := by
    rw [hα', hα']; ring
  have htUa := abs_lt.mp (htestA y hyy a (mem_ball.mpr (by
      rw [dist_comm]; linarith only [ha2, hΔ]))
    (by linarith only [ha1, hΔ]) U v hU hv hUA hva)
  have htUl := abs_lt.mp (htestA y hyy l (mem_ball.mpr (by
      rw [dist_comm]; linarith only [(abs_lt.mp hyl).2, hT₀, hbΔ, hΔ]))
    (by linarith only [(abs_lt.mp hyl).1, hT₀, hbΔ, hΔ]) U wP hU hwP hUA hwPl)
  rw [hcoord] at htUa htUl
  have hya : 0 < dist y a := by linarith only [ha1, hΔ]
  have hratio : 1 - θ ≤ ((α.toFun a).fst - (α.toFun y).fst) / dist y a := by
    rw [le_div_iff₀ hya]; exact hD
  have hUv : 1 - (θ + τ) ≤ g.inner y U v := by linarith only [htUa.1, hratio]
  have hUw : 1 - (eb + τ) ≤ g.inner y wP U := by
    rw [g.symm]
    linarith only [htUl.1, hslope]
  have h2 := DifferentialGeometry.Geometry.Metric.abs_inner_sub_inner_le_of_inner_ge g hEnorm hwP hU hUw X
  have h3 := DifferentialGeometry.Geometry.Metric.abs_inner_sub_inner_le_of_inner_ge g hEnorm hU hv hUv X
  have hε₁ : σ + eb ≤ η₀ / 2 := by linarith only [hσ₀, hebη]
  have hk1 : Real.sqrt (4 * (σ + eb) + (σ + eb) ^ 2) ≤ ι / 3 := by
    apply sqrt_le_third hι
    have h0 : 0 ≤ σ + eb := by linarith only [hσ, heb0]
    have hsq : (σ + eb) ^ 2 ≤ (σ + eb) * (1 / 2) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (by linarith only [hε₁, hη₀one]) h0
    linarith only [hε₁, hsq, hη₀ι, sq_nonneg ι]
  have hk2 : Real.sqrt (2 * (eb + τ)) ≤ ι / 3 :=
    sqrt_le_third hι (by linarith only [hebη, hτ, hη₀ι, sq_nonneg ι])
  have hk3 : Real.sqrt (2 * (θ + τ)) ≤ ι / 3 :=
    sqrt_le_third hι (by linarith only [hθ, hτ, hη₀ι, sq_nonneg ι])
  have hX := Real.sqrt_nonneg (g.inner y X X)
  calc |mvfderiv (I := I) f y X - g.inner y v X|
      ≤ |mvfderiv (I := I) f y X - g.inner y wP X| + |g.inner y wP X - g.inner y U X| +
          |g.inner y U X - g.inner y v X| := by
        linarith only [abs_sub_le (mvfderiv (I := I) f y X) (g.inner y wP X) (g.inner y v X),
          abs_sub_le (g.inner y wP X) (g.inner y U X) (g.inner y v X)]
    _ ≤ (ι / 3) * Real.sqrt (g.inner y X X) + (ι / 3) * Real.sqrt (g.inner y X X) +
          (ι / 3) * Real.sqrt (g.inner y X X) := by
        exact add_le_add
          (add_le_add (hR.trans (mul_le_mul_of_nonneg_right hk1 hX))
            (h2.trans (mul_le_mul_of_nonneg_right hk2 hX)))
          (h3.trans (mul_le_mul_of_nonneg_right hk3 hX))
    _ = ι * Real.sqrt (g.inner y X X) := by ring

end DifferentialGeometry.Geometry.Comparison.DistanceSmoothing
