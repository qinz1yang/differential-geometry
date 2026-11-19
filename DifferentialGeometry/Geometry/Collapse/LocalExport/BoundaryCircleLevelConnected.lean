module

public import DifferentialGeometry.Geometry.Comparison.AdaptedStabilityRiemannian
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortConstantComparison
public import DifferentialGeometry.Geometry.Fibration.CircleGramExternal
public import DifferentialGeometry.Geometry.Fibration.OriginalSlabs

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Analysis
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open scoped ENNReal

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section Generic

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}
  {vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

theorem isCompact_circleSlab_of_localCover
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      U₁ U₂ Ue₁ Ue₂) {j : X} (hj : j ∈ L.circle.centres) {a : ℝ} (ha : a < 100) :
    IsCompact {p | p ∈ ball j (200 * ρ j) ∧ ‖circleCoord L j hj p‖ ≤ a} := by
  have hr := hρ j
  have hball200 : @ball X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hr)).toPseudoMetricSpace j (200) =
      @ball X mX.toPseudoMetricSpace j ((200) * ρ j) := by
    have h := MetricSpace.rescale_ball (m := mX) (ρ j)⁻¹ (inv_pos.mpr hr) j ((200) * ρ j)
    have hrad : (ρ j)⁻¹ * ((200) * ρ j) = (200) := by field_simp
    simpa [hrad] using h
  have hc0 := L.circle.chart_center j hj
  let c := L.circle.chart j hj
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr hr)
  have hc : c.center = j := hc0
  have h1 := c.isCompact_closedSlab ha
  rw [hc] at h1
  convert h1 using 1
  ext x
  exact and_congr_left' (Set.ext_iff.mp hball200 x).symm

theorem isConnected_circleLevel_of_localCover
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      U₁ U₂ Ue₁ Ue₂) {j : X} (hj : j ∈ L.circle.centres) {a : ℝ²} (ha : ‖a‖ < 100) :
    IsConnected {p | p ∈ ball j (200 * ρ j) ∧ circleCoord L j hj p = a} := by
  have hr := hρ j
  have hball200 : @ball X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hr)).toPseudoMetricSpace j (200) =
      @ball X mX.toPseudoMetricSpace j ((200) * ρ j) := by
    have h := MetricSpace.rescale_ball (m := mX) (ρ j)⁻¹ (inv_pos.mpr hr) j ((200) * ρ j)
    have hrad : (ρ j)⁻¹ * ((200) * ρ j) = (200) := by field_simp
    simpa [hrad] using h
  have hc0 := L.circle.chart_center j hj
  let c := L.circle.chart j hj
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr hr)
  have hc : c.center = j := hc0
  have hz : a ∈ normedBallOpens (F := ℝ²) 100 := mem_normedBallOpens_iff.mpr ha
  have hf := (c.fibres ⟨a, hz⟩).2
  have him := hf.image Subtype.val continuous_subtype_val.continuousOn
  convert him using 1
  ext x
  constructor
  · rintro ⟨hx, hxa⟩
    have hxR : x ∈ @ball X mR.toPseudoMetricSpace c.center 200 := by
      rw [hc]
      exact (Set.ext_iff.mp hball200 x).mpr hx
    have hxa' : c.coord x = a := hxa
    refine ⟨⟨x, hxR, ?_⟩, ?_, rfl⟩
    · change c.coord x ∈ ball (0 : ℝ²) 100
      rw [hxa', mem_ball_zero_iff]
      exact ha
    · exact Subtype.ext hxa'
  · intro hx
    obtain ⟨y, hy, hyx⟩ := hx
    have hy' : c.coord x = a := by
      rw [← hyx]
      exact congrArg Subtype.val hy
    have hxR' : x ∈ @ball X mR.toPseudoMetricSpace c.center 200 := hyx ▸ y.2.1
    rw [hc] at hxR'
    exact ⟨(Set.ext_iff.mp hball200 x).mp hxR', hy'⟩

theorem circle_gram_right_inverse
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      U₁ U₂ Ue₁ Ue₂) (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10) {j : X}
    (hj : j ∈ L.circle.centres) {x : X} (hx : x ∈ ball j (200 * ρ j)) :
    ∃ R : ℝ² →L[ℝ] E3,
      (show E3 →L[ℝ] ℝ² from mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) (circleCoord L j hj) x).comp R =
        ContinuousLinearMap.id ℝ ℝ² ∧
      ∀ w, (ρ j)⁻¹ * Real.sqrt (g.inner x (R w) (R w)) ≤ 2 * ‖w‖ := by
  have hrj := hρ j
  have hγ0 := circle_adaptation_error_nonneg L hj
  have hβ0 : 0 ≤ β 2 := by
    let Aj := L.circleAdapted j hj
    let _ := Aj.instY
    exact (@KleinerLottApprox.error_pos X _ (mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))) _ _ _ _
      Aj.split).le
  let _ := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr hrj)
  have hnorm : ∀ w : TangentSpace 𝓘(ℝ, E3) x, ‖w‖ = Real.sqrt ((ρ j)⁻¹ ^ 2 * g.inner x w w) :=
    fun w => norm_tangent_radialScaled g hrj x w
  have hηd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) (circleCoord L j hj) x :=
    ((circleCoord_contMDiffOn L hj).contMDiffAt
      (isOpen_ball.mem_nhds hx)).mdifferentiableAt (by simp)
  have hphys := (coord_sub_split_lt_and_lipschitz L hγ0 hj).2
  have hup : ∀ w : TangentSpace 𝓘(ℝ, E3) x, ‖w‖ = 1 →
      ‖mvfderiv 𝓘(ℝ, E3) (circleCoord L j hj) x w‖ ≤ 1 + γ := by
    intro w hw
    have h := DifferentialGeometry.Geometry.Comparison.norm_mvfderiv_le_of_lipschitzOn_riemannianEDistOf
      g hmetric isOpen_ball hx hηd
      (L := (1 + γ) / ρ j) (by positivity) hphys w
    have hs : Real.sqrt ((ρ j)⁻¹ ^ 2 * g.inner x w w) =
        (ρ j)⁻¹ * Real.sqrt (g.inner x w w) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.mpr hrj).le]
    have h1 : (ρ j)⁻¹ * Real.sqrt (g.inner x w w) = 1 := by rw [← hs, ← hnorm, hw]
    calc ‖mvfderiv 𝓘(ℝ, E3) (circleCoord L j hj) x w‖
        ≤ (1 + γ) / ρ j * Real.sqrt (g.inner x w w) := h
      _ = (1 + γ) * ((ρ j)⁻¹ * Real.sqrt (g.inner x w w)) := by ring
      _ = 1 + γ := by rw [h1, mul_one]
  have hlow : ∀ ξ : ℝ², ‖ξ‖ = 1 → ∃ w : TangentSpace 𝓘(ℝ, E3) x, ‖w‖ = 1 ∧
      1 - (γ + β 2) < inner ℝ (mvfderiv 𝓘(ℝ, E3) (circleCoord L j hj) x w) ξ := by
    intro ξ hξ
    obtain ⟨w, hw1, hw2⟩ := circleAdapted_gram_lower_local L hβ hj hx ξ hξ
    refine ⟨w, by rw [hnorm, hw1, Real.sqrt_one], ?_⟩
    have hcs : inner ℝ (mvfderiv 𝓘(ℝ, E3) (circleCoord L j hj) x w - ξ) ξ ≥
        -‖mvfderiv 𝓘(ℝ, E3) (circleCoord L j hj) x w - ξ‖ := by
      have h := real_inner_le_norm (-(mvfderiv 𝓘(ℝ, E3) (circleCoord L j hj) x w - ξ)) ξ
      rw [inner_neg_left, norm_neg, hξ, mul_one] at h
      linarith
    have hsplit : inner ℝ (mvfderiv 𝓘(ℝ, E3) (circleCoord L j hj) x w) ξ =
        inner ℝ (mvfderiv 𝓘(ℝ, E3) (circleCoord L j hj) x w - ξ) ξ +
          inner ℝ ξ ξ := by
      rw [inner_sub_left]
      ring
    have hξξ : inner ℝ ξ ξ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hξ]; norm_num
    linarith
  obtain ⟨-, R, hR, -, hR2⟩ := gram_external_right_inverse
    (mvfderiv 𝓘(ℝ, E3) (circleCoord L j hj) x) hγ0 (by linarith) hd hup hlow
  refine ⟨R, hR, fun w => ?_⟩
  have hn := norm_tangent_radialScaled g hrj x (R w)
  have hle : ‖R w‖ ≤ 2 * ‖w‖ :=
    (R.le_opNorm w).trans (mul_le_mul_of_nonneg_right hR2.le (norm_nonneg w))
  have hs : Real.sqrt ((ρ j)⁻¹ ^ 2 * g.inner x (R w) (R w)) =
      (ρ j)⁻¹ * Real.sqrt (g.inner x (R w) (R w)) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.mpr hrj).le]
  calc (ρ j)⁻¹ * Real.sqrt _ = Real.sqrt ((ρ j)⁻¹ ^ 2 * g.inner x (R w) (R w)) := hs.symm
    _ = ‖R w‖ := hn.symm
    _ ≤ 2 * ‖w‖ := hle

end Generic

end DifferentialGeometry.Geometry.Collapse
