module

public import DifferentialGeometry.Geometry.Metric.Approximation.ProductComparisonSplitting
public import DifferentialGeometry.Geometry.Collapse.BoundaryCollar.CollarSplittingComparison
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCollar
public import DifferentialGeometry.Analysis.Calculus.Manifold.GermDerivative
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAffineHeightSupport

public section

set_option autoImplicit false

noncomputable section

open Set Function Bundle Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Metric.Approximation.SplittingRank
   DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Geometry.Geodesic.Equation
open scoped Manifold ENNReal ContDiff

namespace DifferentialGeometry.Geometry.Collapse

universe u

variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}
  {X : Set W.Carrier}

theorem CuspEmbedding.band_of_contract (e : CuspEmbedding W g K δ X) (hK : 1 ≤ K)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 1000) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000)
    {η : W.Carrier → ℝ} (hη : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ η)
    (hZ : ∀ p ∈ cuspDomain, 2 ≤ p.2.val 0 → p.2.val 0 ≤ 98 →
      |η (e.toFun p) - p.2.val 0| < ε ∧
      (∀ v : TangentSpace halfCollarModel p,
        |(show ℝ from mfderiv halfCollarModel 𝓘(ℝ, ℝ) (η ∘ e.toFun) p v) -
            (show ℝ from v.2 0)| ≤
          ε * Real.sqrt (e.cusp.metric.inner p v v)) ∧
      ∀ v w : TangentSpace halfCollarModel p,
        |(CovariantDerivative.trivial W.model W.Carrier ℝ).hessian (leviCivitaConnection g)
            (fun y => η y - (invFunOn e.toFun cuspDomain y).2.val 0) (e.toFun p)
            (mfderiv halfCollarModel W.model e.toFun p v)
            (mfderiv halfCollarModel W.model e.toFun p w)| ≤
          ε * Real.sqrt (e.cusp.metric.inner p v v) * Real.sqrt (e.cusp.metric.inner p w w))
    {p : CuspHalfSpace} (hp : p ∈ cuspDomain) (h2 : 2 ≤ p.2.val 0) (h98 : p.2.val 0 ≤ 98) :
      |η (e.toFun p) - p.2.val 0| < ε ∧
        (∀ u : TangentSpace W.model (e.toFun p),
          |mvfderiv W.model (fun y => η y - (invFunOn e.toFun cuspDomain y).2.val 0)
              (e.toFun p) u| ≤ ε * (1 - δ)⁻¹ * Real.sqrt (g.inner (e.toFun p) u u)) ∧
        (∀ u w : TangentSpace W.model (e.toFun p),
          |(CovariantDerivative.trivial W.model W.Carrier ℝ).hessian (leviCivitaConnection g)
              (fun y => η y - (invFunOn e.toFun cuspDomain y).2.val 0) (e.toFun p) u w| ≤
            ε * (1 - δ)⁻¹ * Real.sqrt (g.inner (e.toFun p) u u) *
              Real.sqrt (g.inner (e.toFun p) w w)) ∧
        (∀ u : TangentSpace W.model (e.toFun p),
          |mvfderiv W.model η (e.toFun p) u| ≤
            (1 + 1 / 200) * Real.sqrt (g.inner (e.toFun p) u u)) ∧
        (∃ u : TangentSpace W.model (e.toFun p), 0 < mvfderiv W.model η (e.toFun p) u ∧
          199 / 200 * Real.sqrt (g.inner (e.toFun p) u u) ≤ mvfderiv W.model η (e.toFun p) u) ∧
        (∀ u w : TangentSpace W.model (e.toFun p),
          |(CovariantDerivative.trivial W.model W.Carrier ℝ).hessian (leviCivitaConnection g) η
              (e.toFun p) u w| ≤
            3 / 2 * Real.sqrt (g.inner (e.toFun p) u u) * Real.sqrt (g.inner (e.toFun p) w w)) ∧
        99 / 100 < (show ℝ from mfderiv halfCollarModel 𝓘(ℝ, ℝ) (η ∘ e.toFun) p
            ((0, 0), EuclideanSpace.single 0 1)) ∧
          (show ℝ from mfderiv halfCollarModel 𝓘(ℝ, ℝ) (η ∘ e.toFun) p
            ((0, 0), EuclideanSpace.single 0 1)) < 101 / 100 := by
  obtain ⟨h0, h1, h2'⟩ := hZ p hp h2 h98
  obtain ⟨ha1, ha2⟩ := e.sub_height_derivative_bounds_of_contract hδ0 (by linarith) hη hε.le hp h1 h2'
  obtain ⟨hb1, hb2, hb3⟩ := e.smooth_height_differential_bounds_of_contract hδ hη hε.le hε1 hp h1
  have hz : 0 < p.2.val 0 := by linarith
  have hH := e.abs_hessian_smooth_height_le_three_halves_of_contract hK hδ hη hε.le hε1 (by linarith) (by linarith) hp hz
    h2' (e.abs_hessian_height_le hK hδ0 (by linarith) hp)
  exact ⟨h0, ha1, ha2, hb1, hb2, hH, hb3⟩

theorem CuspEmbedding.of_contract [ConnectedSpace W.Carrier] (e : CuspEmbedding W g K δ X)
    (hK : 1 ≤ K) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 1000) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000)
    {η : W.Carrier → ℝ} (hη : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ η)
    (hZ : ∀ p ∈ cuspDomain, 2 ≤ p.2.val 0 → p.2.val 0 ≤ 98 →
      |η (e.toFun p) - p.2.val 0| < ε ∧
      (∀ v : TangentSpace halfCollarModel p,
        |(show ℝ from mfderiv halfCollarModel 𝓘(ℝ, ℝ) (η ∘ e.toFun) p v) -
            (show ℝ from v.2 0)| ≤
          ε * Real.sqrt (e.cusp.metric.inner p v v)) ∧
      ∀ v w : TangentSpace halfCollarModel p,
        |(CovariantDerivative.trivial W.model W.Carrier ℝ).hessian (leviCivitaConnection g)
            (fun y => η y - (invFunOn e.toFun cuspDomain y).2.val 0) (e.toFun p)
            (mfderiv halfCollarModel W.model e.toFun p v)
            (mfderiv halfCollarModel W.model e.toFun p w)| ≤
          ε * Real.sqrt (e.cusp.metric.inner p v v) * Real.sqrt (e.cusp.metric.inner p w w)) :
    ∀ (β γ L r : ℝ) (q₀ : CuspHalfSpace) (hr : 0 < r), 0 < β → β < γ → γ < 1 → 0 ≤ L →
      δ ≤ β ^ 2 / 1000 → ε ≤ β ^ 2 / 1000 → r ≤ β ^ 3 / (2000 * (1 + L)) →
      2 ≤ q₀.2.val 0 → q₀.2.val 0 ≤ 98 → 5 ≤ η (e.toFun q₀) → η (e.toFun q₀) ≤ 95 →
      @HasEuclideanSplitting.{u, 0} W.Carrier
          ((inducedMetricSpace g).rescale r⁻¹ (inv_pos.mpr hr)) (e.toFun q₀) 1 β ∧
      (∀ x x' : W.Carrier,
        r⁻¹ * (riemannianEDistOf g x (e.toFun q₀)).toReal ≤ β⁻¹ + β + L →
        r⁻¹ * (riemannianEDistOf g x' (e.toFun q₀)).toReal ≤ β⁻¹ + β + L →
        (1 - β ^ 2 / 20) * (r⁻¹ * (riemannianEDistOf g x x').toReal) ≤
            Real.sqrt (((η x - η (e.toFun q₀)) / r - (η x' - η (e.toFun q₀)) / r) ^ 2 +
              (r⁻¹ * Real.exp (-(q₀.2.val 0) / 2) * (riemannianEDistOf e.cusp.torusMetric
                (invFunOn e.toFun cuspDomain x).1
                (invFunOn e.toFun cuspDomain x').1).toReal) ^ 2) ∧
          Real.sqrt (((η x - η (e.toFun q₀)) / r - (η x' - η (e.toFun q₀)) / r) ^ 2 +
              (r⁻¹ * Real.exp (-(q₀.2.val 0) / 2) * (riemannianEDistOf e.cusp.torusMetric
                (invFunOn e.toFun cuspDomain x).1
                (invFunOn e.toFun cuspDomain x').1).toReal) ^ 2) ≤
            (1 + β ^ 2 / 20) * (r⁻¹ * (riemannianEDistOf g x x').toReal)) ∧
      (∀ x x' : W.Carrier, r⁻¹ * (riemannianEDistOf g x (e.toFun q₀)).toReal < 1 →
        r⁻¹ * (riemannianEDistOf g x' (e.toFun q₀)).toReal < 1 →
        |(η x - η (e.toFun q₀)) / r - (η x' - η (e.toFun q₀)) / r| ≤
          (1 + γ / 2) * (r⁻¹ * (riemannianEDistOf g x x').toReal)) ∧
      (∀ (c : ℝ → W.Carrier) (x₀ ℓ : ℝ), 0 < ℓ → ℓ ≤ 1 + γ⁻¹ →
        (∀ t ∈ Icc x₀ (x₀ + ℓ), ContMDiffAt 𝓘(ℝ, ℝ) W.model 2 c t) →
        (∀ t ∈ Icc x₀ (x₀ + ℓ), HasGeodesicEquationAt g c t) →
        (∀ t ∈ Icc x₀ (x₀ + ℓ), ∃ p ∈ cuspDomain, 2 ≤ p.2.val 0 ∧ p.2.val 0 ≤ 98 ∧
          e.toFun p = c t) →
        (∀ t ∈ Icc x₀ (x₀ + ℓ), g.inner (c t)
          (mfderiv 𝓘(ℝ, ℝ) W.model c t ((NormedSpace.fromTangentSpace t).symm 1))
          (mfderiv 𝓘(ℝ, ℝ) W.model c t ((NormedSpace.fromTangentSpace t).symm 1)) ≤ r ^ 2) →
        |deriv (fun t => (η (c t) - η (e.toFun q₀)) / r) x₀ -
          ((η (c (x₀ + ℓ)) - η (e.toFun q₀)) / r - (η (c x₀) - η (e.toFun q₀)) / r) / ℓ| <
          γ) ∧
      (∃ xp xm : W.Carrier, r⁻¹ * (riemannianEDistOf g xp (e.toFun q₀)).toReal < 1 ∧
        r⁻¹ * (riemannianEDistOf g xm (e.toFun q₀)).toReal < 1 ∧
        |(η xp - η (e.toFun q₀)) / r - 1| < γ ∧ |(η xm - η (e.toFun q₀)) / r + 1| < γ) ∧
      ∀ x : W.Carrier, r⁻¹ * (riemannianEDistOf g x (e.toFun q₀)).toReal < 1 →
        |(η x - η (e.toFun q₀)) / r| < 1 + γ := by
  have hb := fun p (hp : p ∈ cuspDomain) (h2 : 2 ≤ p.2.val 0) (h98 : p.2.val 0 ≤ 98) =>
    e.band_of_contract hK hδ0 hδ hε hε1 hη hZ hp h2 h98
  intro β γ L r q₀ hr hβ hβγ hγ1 hL hδβ hεβ hrβ hz2 hz98 hη5 hη95
  obtain ⟨hρ, hε'0, hε'b, hrγ3, hrγ, hδγ, hε'γ, hδ34, hinvβ⟩ :=
    parameters_of_small_scale hβ hβγ hγ1 hL hδβ hε hεβ hr hrβ
  have hβ1 : β < 1 := hβγ.trans hγ1
  have hγ0 : 0 < γ := hβ.trans hβγ
  have hq₀ : q₀ ∈ cuspDomain := cusp_mem_cuspDomain_of_le (by norm_num [cuspDepth]) hz98
  have hηz₀ := (hb q₀ hq₀ hz2 hz98).1
  set z₀ : ℝ := q₀.2.val 0 with hz₀
  set p₀ : W.Carrier := e.toFun q₀ with hp₀
  have hz4 : 4 < z₀ := by linarith only [(abs_lt.mp hηz₀).2, hη5, hεβ, hε1]
  have hz96 : z₀ < 96 := by linarith only [(abs_lt.mp hηz₀).1, hη95, hε1]
  set R₁ : ℝ := β⁻¹ + β + L with hR₁
  have hR₁0 : 0 < R₁ := by positivity
  set ρ₁ : ℝ := r * R₁ with hρ₁
  have hρ0 : 0 < ρ₁ := mul_pos hr hR₁0
  have hb1 : β ^ 2 < 1 := by nlinarith only [hβ, hβ1]
  have hρ1 : ρ₁ ≤ 1 / 1000 := le_trans hρ (by linarith only [hb1])
  set ε' : ℝ := ε * (1 - δ)⁻¹ with hε'
  have hε'40 : ε' ≤ β ^ 2 / 40 := le_trans hε'b (by linarith only [sq_nonneg β])
  have hΔ := e.slab_derivative hη (fun p hp h2 h98 => (hb p hp h2 h98).2.1) hz4 hz96 hρ1
  have hinv : ∀ p ∈ cuspDomain, invFunOn e.toFun cuspDomain (e.toFun p) = p :=
    fun p hp => e.injOn_cuspDomain.leftInvOn_invFunOn hp
  have hs0 : 1 / 2 < Real.sqrt (1 - δ) := by
    rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith only [hδ34])
  have hball : ∀ y : W.Carrier, r⁻¹ * (riemannianEDistOf g y p₀).toReal ≤ R₁ →
      riemannianEDistOf g p₀ y < ENNReal.ofReal (Real.sqrt (1 - δ) * (4 * ρ₁ / 2)) := by
    intro y hy
    have hle : (riemannianEDistOf g y p₀).toReal ≤ ρ₁ := by
      rw [hρ₁]
      have := (inv_mul_le_iff₀ hr).mp hy
      linarith only [this]
    rw [riemannianEDistOf_comm, ← ENNReal.ofReal_toReal (riemannianEDistOf_ne_top g _ _)]
    refine (ENNReal.ofReal_lt_ofReal_iff (by nlinarith only [hs0, hρ0])).mpr ?_
    nlinarith only [hs0, hρ0, hle]
  have hup16 : z₀ + 16 * ρ₁ < cuspDepth := by
    have : z₀ + 16 * ρ₁ < 100 := by linarith only [hz96, hρ1]
    simpa [cuspDepth] using this
  have hΔlip : ∀ x x' : W.Carrier, r⁻¹ * (riemannianEDistOf g x p₀).toReal ≤ R₁ →
      r⁻¹ * (riemannianEDistOf g x' p₀).toReal ≤ R₁ →
      |(η x - (invFunOn e.toFun cuspDomain x).2.val 0) -
          (η x' - (invFunOn e.toFun cuspDomain x').2.val 0)| ≤
        ε' * (riemannianEDistOf g x x').toReal := fun x x' hx hx' =>
    e.abs_sub_le_mul_of_mvfderiv_le (f := fun y => η y - (invFunOn e.toFun cuspDomain y).2.val 0)
      hup16 hδ34 hε'0 hΔ (hball x hx) (hball x' hx')
  have hp₀R : r⁻¹ * (riemannianEDistOf g p₀ p₀).toReal ≤ R₁ := by
    rw [riemannianEDistOf_self, ENNReal.toReal_zero, mul_zero]
    exact hR₁0.le
  have hbuf := fun x x' (hx : r⁻¹ * (riemannianEDistOf g x p₀).toReal ≤ R₁)
      (hx' : r⁻¹ * (riemannianEDistOf g x' p₀).toReal ≤ R₁) =>
    e.bilipschitz_product_comparison (η := η) hβ hβ1 hδβ hr hR₁0 hρ hz4 hz96 hε'0 hε'40 hΔ hx hx'
  have hlip : ∀ x x' : W.Carrier, r⁻¹ * (riemannianEDistOf g x p₀).toReal < 1 →
      r⁻¹ * (riemannianEDistOf g x' p₀).toReal < 1 →
      |(η x - η p₀) / r - (η x' - η p₀) / r| ≤
        (1 + γ / 2) * (r⁻¹ * (riemannianEDistOf g x x').toReal) := by
    intro x x' hx hx'
    have hR1 : 1 ≤ R₁ := by linarith only [hinvβ, hβ, hL]
    obtain ⟨-, hup⟩ := hbuf x x' (hx.le.trans hR1) (hx'.le.trans hR1)
    have habs := Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg (r⁻¹ *
      Real.exp (-z₀ / 2) * (riemannianEDistOf e.cusp.torusMetric (invFunOn e.toFun cuspDomain x).1
        (invFunOn e.toFun cuspDomain x').1).toReal)) :
      ((η x - η p₀) / r - (η x' - η p₀) / r) ^ 2 ≤ _)
    have hd0 : 0 ≤ r⁻¹ * (riemannianEDistOf g x x').toReal :=
      mul_nonneg (inv_pos.mpr hr).le ENNReal.toReal_nonneg
    have hβγ' : β ^ 2 / 20 ≤ γ / 2 := by nlinarith only [hβ, hβ1, hβγ]
    calc _ ≤ _ := habs
      _ ≤ (1 + β ^ 2 / 20) * (r⁻¹ * (riemannianEDistOf g x x').toReal) := hup
      _ ≤ (1 + γ / 2) * (r⁻¹ * (riemannianEDistOf g x x').toReal) := by gcongr
  refine ⟨?_, hbuf, hlip, ?_, ?_, ?_⟩
  · have hc : 0 < r⁻¹ * Real.exp (-z₀ / 2) := mul_pos (inv_pos.mpr hr) (Real.exp_pos _)
    have hinv₀ : invFunOn e.toFun cuspDomain p₀ = q₀ := hinv q₀ hq₀
    have hRle : β⁻¹ + β ≤ R₁ := by linarith only [hL]
    refine @DifferentialGeometry.Geometry.Metric.Approximation.hasEuclideanSplitting_of_coordinate_bounds W.Carrier
      ((inducedMetricSpace g).rescale r⁻¹ (inv_pos.mpr hr)) p₀ β (β ^ 2 / 20)
      (r⁻¹ * Real.exp (-z₀ / 2)) hβ hβ1 (by positivity) (by linarith only [hb1]) ?_ Topology.Torus
      (fun x => (η x - η p₀) / r) (fun x => (invFunOn e.toFun cuspDomain x).1)
      (fun t t' => (riemannianEDistOf e.cusp.torusMetric t t').toReal) (by simp) ?_ ?_ Topology.Torus
      ((inducedMetricSpace e.cusp.torusMetric).rescale _ hc) id surjective_id (fun _ _ => rfl)
    · have hinvβ' : β * β⁻¹ = 1 := mul_inv_cancel₀ hβ.ne'
      have h3 : β ^ 3 < β := by nlinarith only [hβ, hβ1, hb1]
      calc 2 * (β ^ 2 / 20) * (β⁻¹ + β) = β / 10 * (β * β⁻¹) + β ^ 3 / 10 := by ring
        _ = β / 10 + β ^ 3 / 10 := by rw [hinvβ', mul_one]
        _ < β / 4 := by linarith only [h3, hβ]
    · intro x x' hx hx'
      change r⁻¹ * (riemannianEDistOf g x p₀).toReal ≤ β⁻¹ + β at hx
      change r⁻¹ * (riemannianEDistOf g x' p₀).toReal ≤ β⁻¹ + β at hx'
      exact hbuf x x' (hx.trans hRle) (hx'.trans hRle)
    · intro s t hst
      change Real.sqrt (s ^ 2 + (r⁻¹ * Real.exp (-z₀ / 2) * (riemannianEDistOf e.cusp.torusMetric
        t (invFunOn e.toFun cuspDomain p₀).1).toReal) ^ 2) ≤ β⁻¹ + β - β / 4 at hst
      rw [hinv₀] at hst
      exact e.coordinate_coverage hq₀ hβ hβ1 hr hδ0 hδβ hρ0 hρ
        (mul_le_mul_of_nonneg_left hRle hr.le) hRle hz4 hz96 hε'0.le hε'b hΔlip s t hst
  · exact fun c x₀ ℓ hℓ hℓγ hc hgeo hband hspeed => e.chord_estimate_of_hessian_bound hη
      (fun p hp h2 h98 => (hb p hp h2 h98).2.2.2.2.2.1) hγ0 hγ1 hr hrγ3 c x₀ ℓ hℓ hℓγ hc hgeo
      hband hspeed
  · exact e.coordinate_image hq₀ hγ0 hγ1 hr hrγ hδ0 hδγ hz4 hz96 hε'0.le hε'γ
      (by linarith only [hinvβ, hβ, hL]) hΔlip
  · intro x hx
    have h := hlip x p₀ hx (by
      rw [riemannianEDistOf_self, ENNReal.toReal_zero, mul_zero]
      exact zero_lt_one)
    rw [sub_self, zero_div, sub_zero] at h
    have hd0 : 0 ≤ r⁻¹ * (riemannianEDistOf g x p₀).toReal :=
      mul_nonneg (inv_pos.mpr hr).le ENNReal.toReal_nonneg
    have : (1 + γ / 2) * (r⁻¹ * (riemannianEDistOf g x p₀).toReal) < 1 + γ := by
      nlinarith only [hd0, hx, hγ0]
    linarith only [h, this]

end DifferentialGeometry.Geometry.Collapse

open Set Function Bundle Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Metric.Approximation.SplittingRank
   DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Geometry.Geodesic.Equation
open scoped Manifold ENNReal ContDiff

namespace DifferentialGeometry.Geometry.Collapse

universe u

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}
  {X : Set W.Carrier}

theorem CuspEmbedding.abs_deriv_sub_chord_le (e : CuspEmbedding W g K δ X)
    {η : W.Carrier → ℝ} (hη : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ η)
    (hH : ∀ p ∈ cuspDomain, 2 ≤ p.2.val 0 → p.2.val 0 ≤ 98 →
      ∀ u w : TangentSpace W.model (e.toFun p),
        |(CovariantDerivative.trivial W.model W.Carrier ℝ).hessian (leviCivitaConnection g) η
            (e.toFun p) u w| ≤
          3 / 2 * Real.sqrt (g.inner (e.toFun p) u u) * Real.sqrt (g.inner (e.toFun p) w w))
    {R a : ℝ} (hR : 0 < R) (c : ℝ → W.Carrier) (x₀ ℓ : ℝ) (hℓ : 0 < ℓ)
    (hc : ∀ t ∈ Icc x₀ (x₀ + ℓ), ContMDiffAt 𝓘(ℝ, ℝ) W.model 2 c t)
    (hgeo : ∀ t ∈ Icc x₀ (x₀ + ℓ), HasGeodesicEquationAt g c t)
    (hband : ∀ t ∈ Icc x₀ (x₀ + ℓ), ∃ p ∈ cuspDomain, 2 ≤ p.2.val 0 ∧ p.2.val 0 ≤ 98 ∧
      e.toFun p = c t)
    (hspeed : ∀ t ∈ Icc x₀ (x₀ + ℓ), g.inner (c t)
      (mfderiv 𝓘(ℝ, ℝ) W.model c t ((NormedSpace.fromTangentSpace t).symm 1))
      (mfderiv 𝓘(ℝ, ℝ) W.model c t ((NormedSpace.fromTangentSpace t).symm 1)) ≤ R ^ 2) :
    |deriv (fun t => (η (c t) - a) / R) x₀ -
      ((η (c (x₀ + ℓ)) - a) / R - (η (c x₀) - a) / R) / ℓ| ≤ 3 / 4 * R * ℓ := by
  have hf : ∀ t ∈ Icc x₀ (x₀ + ℓ), ContDiffAt ℝ 2 (η ∘ c) t := fun t ht =>
    contMDiffAt_iff_contDiffAt.mp (((hη _).of_le (by simp)).comp t (hc t ht))
  have hM : ∀ t ∈ Icc x₀ (x₀ + ℓ), ‖iteratedFDeriv ℝ 2 (η ∘ c) t‖ ≤ 3 / 2 * R ^ 2 := by
    intro t ht
    obtain ⟨p, hp, h2, h98, hpt⟩ := hband t ht
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    exact e.abs_iteratedDeriv_two_comp_geodesic_le hη (hc t ht) (hgeo t ht) hp (by linarith only [h2]) hpt
      (hH p hp h2 h98) (hspeed t ht)
  have h := DifferentialGeometry.Analysis.abs_deriv_sub_chord_le hℓ hf hM
  have hderiv : deriv (fun t => (η (c t) - a) / R) x₀ = deriv (η ∘ c) x₀ / R := by
    rw [deriv_div_const, deriv_sub_const]
    rfl
  have hchord : ((η (c (x₀ + ℓ)) - a) / R - (η (c x₀) - a) / R) / ℓ =
      ((η ∘ c) (x₀ + ℓ) - (η ∘ c) x₀) / ℓ / R := by
    simp only [Function.comp]
    rw [div_sub_div_same, div_div, div_div, sub_sub_sub_cancel_right, mul_comm]
  rw [hderiv, hchord, ← sub_div, abs_div, abs_of_pos hR, div_le_iff₀ hR]
  calc |deriv (η ∘ c) x₀ - ((η ∘ c) (x₀ + ℓ) - (η ∘ c) x₀) / ℓ| ≤ 3 / 2 * R ^ 2 / 2 * ℓ := h
    _ = 3 / 4 * R * ℓ * R := by ring

theorem CuspEmbedding.exists_height_of_geodesic (e : CuspEmbedding W g K δ X) {R : ℝ}
    (hR : 0 ≤ R) (c : ℝ → W.Carrier) (x₀ ℓ : ℝ)
    (hc : ∀ t ∈ Icc x₀ (x₀ + ℓ), ContMDiffAt 𝓘(ℝ, ℝ) W.model 2 c t)
    (hspeed : ∀ t ∈ Icc x₀ (x₀ + ℓ), g.inner (c t)
      (mfderiv 𝓘(ℝ, ℝ) W.model c t ((NormedSpace.fromTangentSpace t).symm 1))
      (mfderiv 𝓘(ℝ, ℝ) W.model c t ((NormedSpace.fromTangentSpace t).symm 1)) ≤ R ^ 2)
    {p : CuspHalfSpace} (hp : e.toFun p = c x₀) {s : ℝ} (hs : 0 < s)
    (hps : p.2.val 0 + s < cuspDepth) (hRs : R * ℓ < Real.sqrt (1 - δ) * s) :
    ∀ t ∈ Icc x₀ (x₀ + ℓ), ∃ q ∈ cuspDomain, e.toFun q = c t ∧ |q.2.val 0 - p.2.val 0| < s := by
  intro t ht
  have hsub : Icc x₀ t ⊆ Icc x₀ (x₀ + ℓ) := Icc_subset_Icc le_rfl ht.2
  have hcon : ContMDiffOn 𝓘(ℝ, ℝ) W.model 1 c (Icc x₀ t) := fun τ hτ =>
    ((hc τ (hsub hτ)).of_le (by norm_num)).contMDiffWithinAt
  have hd := riemannianEDistOf_le_of_curve_speed_bound g ht.1 hcon (C := R) (fun τ hτ =>
    (Real.sqrt_le_sqrt (hspeed τ (hsub (Ioo_subset_Icc_self hτ)))).trans
      (le_of_eq (Real.sqrt_sq hR)))
  have hℓ0 : 0 ≤ ℓ := by linarith only [ht.1, ht.2]
  have hRt : R * (t - x₀) ≤ R * ℓ := mul_le_mul_of_nonneg_left (by linarith only [ht.2]) hR
  refine e.exists_abs_height_sub_lt_of_edist_lt hs hps ?_
  rw [hp]
  refine hd.trans_lt ?_
  rw [← ENNReal.ofReal_mul hR]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith only [mul_nonneg hR hℓ0, hRs])).mpr
    (by linarith only [hRt, hRs])

namespace BoundaryCollar

variable {A : ℝ → ℝ} {w₀ ε : ℝ}

theorem cusp_norm_hessian (P : BoundaryCollar W g K A w₀ ε) (hK : 1 ≤ K)
    (hε : ε ≤ 1 / 1000) (i : Fin P.cusp.count) {p : CuspHalfSpace} (hp : p ∈ cuspDomain)
    (h2 : 2 ≤ p.2.val 0) (h98 : p.2.val 0 ≤ 98) :
    (∀ u : TangentSpace W.model ((P.cusp.collar i).toFun p),
      |mvfderiv W.model (fun y => P.height i y -
          (invFunOn (P.cusp.collar i).toFun cuspDomain y).2.val 0) ((P.cusp.collar i).toFun p) u| ≤
        2 * ε * Real.sqrt (g.inner ((P.cusp.collar i).toFun p) u u)) ∧
    (∀ u : TangentSpace W.model ((P.cusp.collar i).toFun p),
      |mvfderiv W.model (P.height i) ((P.cusp.collar i).toFun p) u| ≤
        (1 + 2 * (ε + w₀)) * Real.sqrt (g.inner ((P.cusp.collar i).toFun p) u u)) ∧
    ∀ (R : ℝ), 0 < R → ∀ u w : TangentSpace W.model ((P.cusp.collar i).toFun p),
      R⁻¹ * |(CovariantDerivative.trivial W.model W.Carrier ℝ).hessian (leviCivitaConnection g)
          (P.height i) ((P.cusp.collar i).toFun p) u w| ≤
        2 * R * (R⁻¹ * Real.sqrt (g.inner ((P.cusp.collar i).toFun p) u u)) *
          (R⁻¹ * Real.sqrt (g.inner ((P.cusp.collar i).toFun p) w w)) := by
  set e := P.cusp.collar i with he
  have hw : w₀ ≤ 1 / 6408 := P.threshold
  have hδ0 : 0 ≤ w₀ := e.delta_nonneg
  have hεpos : 0 < ε := P.tolerance_pos
  obtain ⟨-, hdiff, -, -, -, hH, -⟩ := e.band_of_contract hK hδ0 (by linarith only [hw]) hεpos hε
    (P.contMDiff_height i) (P.height_contract i) hp h2 h98
  have hs : (1 : ℝ) - w₀ ≤ Real.sqrt (1 - w₀) := by
    have h0 : 0 ≤ 1 - w₀ := by linarith only [hw]
    have h1 : 1 - w₀ ≤ 1 := by linarith only [hδ0]
    calc 1 - w₀ = Real.sqrt ((1 - w₀) ^ 2) := (Real.sqrt_sq h0).symm
      _ ≤ Real.sqrt (1 - w₀) := Real.sqrt_le_sqrt (by nlinarith only [h0, h1])
  have hs0 : 0 < Real.sqrt (1 - w₀) := lt_of_lt_of_le (by linarith only [hw]) hs
  refine ⟨fun u => ?_, fun u => ?_, fun R hR u w => ?_⟩
  · have h := hdiff u
    have hg := Real.sqrt_nonneg (g.inner (e.toFun p) u u)
    have hinv : (1 - w₀)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith only [hw]) (by norm_num)]
      linarith only [hw]
    calc _ ≤ ε * (1 - w₀)⁻¹ * Real.sqrt (g.inner (e.toFun p) u u) := h
      _ ≤ 2 * ε * Real.sqrt (g.inner (e.toFun p) u u) := by
          refine mul_le_mul_of_nonneg_right ?_ hg
          simpa only [mul_comm ε] using mul_le_mul_of_nonneg_left hinv hεpos.le
  · have hηd : MDifferentiableAt W.model 𝓘(ℝ, ℝ) (P.height i) (e.toFun p) :=
      ((P.contMDiff_height i) _).mdifferentiableAt (by simp)
    have hζd : MDifferentiableAt W.model 𝓘(ℝ, ℝ)
        (fun y => (invFunOn e.toFun cuspDomain y).2.val 0) (e.toFun p) :=
      (e.contMDiffOn_height.contMDiffAt
        (e.isOpen_image_openness.mem_nhds (mem_image_of_mem _ hp))).mdifferentiableAt
          one_ne_zero
    have hsplit : mvfderiv W.model (P.height i) (e.toFun p) u =
        mvfderiv W.model (fun y => P.height i y - (invFunOn e.toFun cuspDomain y).2.val 0)
          (e.toFun p) u +
        mvfderiv W.model (fun y => (invFunOn e.toFun cuspDomain y).2.val 0) (e.toFun p) u := by
      rw [mvfderiv_fun_sub hηd hζd, sub_apply]
      ring
    have h1 := e.abs_mvfderiv_sub_height_le (by linarith only [hw]) (P.contMDiff_height i) hεpos.le hp
      (fun v => (P.height_contract i p hp h2 h98).2.1 v) u
    have h2' := e.abs_mfderiv_height_invFunOn_le (by linarith only [hw]) hp u
    change |mvfderiv W.model (fun y => (invFunOn e.toFun cuspDomain y).2.val 0) (e.toFun p) u| ≤
      _ at h2'
    have hg := Real.sqrt_nonneg (g.inner (e.toFun p) u u)
    have hi0 : 0 ≤ (Real.sqrt (1 - w₀))⁻¹ := inv_nonneg.mpr hs0.le
    have hkey : (ε + 1) * (Real.sqrt (1 - w₀))⁻¹ ≤ 1 + 2 * (ε + w₀) := by
      rw [← div_eq_mul_inv, div_le_iff₀ hs0]
      have hmul : (1 + 2 * (ε + w₀)) * (1 - w₀) ≤ (1 + 2 * (ε + w₀)) * Real.sqrt (1 - w₀) :=
        mul_le_mul_of_nonneg_left hs (by linarith only [hεpos, hδ0])
      have hsmall : 0 ≤ 1 - 2 * w₀ := by linarith only [hw]
      have hextra := mul_nonneg (add_nonneg hεpos.le hδ0) hsmall
      nlinarith only [hmul, hextra]
    rw [hsplit]
    calc _ ≤ |mvfderiv W.model (fun y => P.height i y - (invFunOn e.toFun cuspDomain y).2.val 0)
          (e.toFun p) u| +
          |mvfderiv W.model (fun y => (invFunOn e.toFun cuspDomain y).2.val 0) (e.toFun p) u| :=
          abs_add_le _ _
      _ ≤ ε * (Real.sqrt (1 - w₀))⁻¹ * Real.sqrt (g.inner (e.toFun p) u u) +
          (Real.sqrt (1 - w₀))⁻¹ * Real.sqrt (g.inner (e.toFun p) u u) := add_le_add h1 h2'
      _ = (ε + 1) * (Real.sqrt (1 - w₀))⁻¹ * Real.sqrt (g.inner (e.toFun p) u u) := by ring
      _ ≤ (1 + 2 * (ε + w₀)) * Real.sqrt (g.inner (e.toFun p) u u) :=
          mul_le_mul_of_nonneg_right hkey hg
  · set su := Real.sqrt (g.inner (e.toFun p) u u) with hsu
    set sw := Real.sqrt (g.inner (e.toFun p) w w) with hsw
    have h := hH u w
    have hRi : 0 < R⁻¹ := inv_pos.mpr hR
    have hu : (0 : ℝ) ≤ su := by rw [hsu]; exact Real.sqrt_nonneg _
    have hw' : (0 : ℝ) ≤ sw := by rw [hsw]; exact Real.sqrt_nonneg _
    have heq : 2 * R * (R⁻¹ * su) * (R⁻¹ * sw) = R⁻¹ * (2 * su * sw) := by
      calc 2 * R * (R⁻¹ * su) * (R⁻¹ * sw)
          = 2 * (R * R⁻¹) * su * (R⁻¹ * sw) := by ring
        _ = 2 * 1 * su * (R⁻¹ * sw) := by rw [mul_inv_cancel₀ hR.ne']
        _ = R⁻¹ * (2 * su * sw) := by ring
    rw [heq]
    refine mul_le_mul_of_nonneg_left (h.trans ?_) hRi.le
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num : (3 / 2 : ℝ) ≤ 2) hu) hw'

theorem cusp_taylor (P : BoundaryCollar W g K A w₀ ε) (hK : 1 ≤ K)
    (hε : ε ≤ 1 / 1000) (i : Fin P.cusp.count) {R a : ℝ} (hR : 0 < R) (c : ℝ → W.Carrier)
    (x₀ ℓ : ℝ) (hℓ : 0 < ℓ)
    (hc : ∀ t ∈ Icc x₀ (x₀ + ℓ), ContMDiffAt 𝓘(ℝ, ℝ) W.model 2 c t)
    (hgeo : ∀ t ∈ Icc x₀ (x₀ + ℓ), HasGeodesicEquationAt g c t)
    (hspeed : ∀ t ∈ Icc x₀ (x₀ + ℓ), g.inner (c t)
      (mfderiv 𝓘(ℝ, ℝ) W.model c t ((NormedSpace.fromTangentSpace t).symm 1))
      (mfderiv 𝓘(ℝ, ℝ) W.model c t ((NormedSpace.fromTangentSpace t).symm 1)) ≤ R ^ 2)
    {p : CuspHalfSpace} (hp : (P.cusp.collar i).toFun p = c x₀)
    (h2 : 2 + 2 * R * ℓ ≤ p.2.val 0) (h98 : p.2.val 0 + 2 * R * ℓ ≤ 98) :
    (∀ t ∈ Icc x₀ (x₀ + ℓ), ∃ q ∈ cuspDomain, (P.cusp.collar i).toFun q = c t ∧
      2 ≤ q.2.val 0 ∧ q.2.val 0 ≤ 98) ∧
    |deriv (fun t => (P.height i (c t) - a) / R) x₀ -
      ((P.height i (c (x₀ + ℓ)) - a) / R - (P.height i (c x₀) - a) / R) / ℓ| ≤ R * ℓ := by
  set e := P.cusp.collar i with he
  have hw : w₀ ≤ 1 / 6408 := P.threshold
  have hδ0 : 0 ≤ w₀ := e.delta_nonneg
  have hRℓ : 0 < R * ℓ := mul_pos hR hℓ
  have hhalf : (1 / 2 : ℝ) < Real.sqrt (1 - w₀) := by
    rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith only [hw])
  have hseg := e.exists_height_of_geodesic hR.le c x₀ ℓ hc hspeed hp (s := 2 * R * ℓ)
    (by positivity) (by simp only [cuspDepth]; linarith only [h98]) (by nlinarith only [hhalf, hRℓ])
  have hband : ∀ t ∈ Icc x₀ (x₀ + ℓ), ∃ q ∈ cuspDomain, 2 ≤ q.2.val 0 ∧ q.2.val 0 ≤ 98 ∧
      e.toFun q = c t := by
    intro t ht
    obtain ⟨q, hq, hqt, hqz⟩ := hseg t ht
    have := abs_lt.mp hqz
    exact ⟨q, hq, by linarith only [this.1, h2], by linarith only [this.2, h98], hqt⟩
  refine ⟨fun t ht => ?_, ?_⟩
  · obtain ⟨q, hq, h2q, h98q, hqt⟩ := hband t ht
    exact ⟨q, hq, hqt, h2q, h98q⟩
  · have h := e.abs_deriv_sub_chord_le (P.contMDiff_height i)
      (fun q hq h2q h98q => (e.band_of_contract hK hδ0 (by linarith only [hw])
        P.tolerance_pos hε (P.contMDiff_height i) (P.height_contract i) hq h2q h98q).2.2.2.2.2.1)
      (a := a) hR c x₀ ℓ hℓ hc hgeo hband hspeed
    linarith only [h, hRℓ]

end BoundaryCollar

end DifferentialGeometry.Geometry.Collapse
