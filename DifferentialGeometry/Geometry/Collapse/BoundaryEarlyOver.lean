module

public import DifferentialGeometry.Geometry.Collapse.BoundaryEarlyStagedGeneric
public import DifferentialGeometry.Geometry.Collapse.BoundaryEarlyThresholds

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

structure BoundaryEarlyChainScale (Θ : BoundaryStratumThresholds) (θ ν : ℝ)
    (χ : BoundaryChainThresholds) extends BoundaryEarlyScale Θ θ ν,
    BoundaryEarlyOverX Θ.toBoundaryParameterThresholds χ

def LocalChartFamilyScaleParameters.toBdryParamsScale (p : LocalChartFamilyScaleParameters) : BdryParamsScale :=
  ⟨⟨p.γ, p.βc, p.γc⟩, p.β₂, p.Δ⟩

def baRequests (Θ : BoundaryStratumThresholds) (θ : ℝ) (hθ : 0 < θ) :
    LocalChartFamilyCollarScaleToleranceBounds where
  γ _ := θ ^ 2 / 10000000
  γc _ := 1
  βc _ := 1
  β₂ _ := min (Θ.σC / 3) (θ ^ 2 / 10000000)
  Δ _ := 0
  σc _ := θ ^ 2 / 10000000
  ε _ := 1
  μ p := θ / (4 * p.Δ)
  τ _ := 1
  s _ := 1
  b' _ := 1
  s' _ := 1
  Λ _ := 1
  w _ := 1
  b p := min (Θ.sigmaEdge (LocalChartFamilyScaleParameters.toBdryParamsScale p.toLocalChartFamilyScaleParameters) / 3)
    (min (1 / (2 * (421 * p.Δ + 1))) (θ ^ 2 / 10000000))
  σs _ := θ ^ 2 / 10000000
  vs _ := θ / 4
  ζ _ := 1
  β₁ p := min (Θ.ηC / 2) (min (Θ.etaEdge (LocalChartFamilyScaleParameters.toBdryParamsScale p.toLocalChartFamilyScaleParameters) / 2)
    (min (Θ.etaSlim (LocalChartFamilyScaleParameters.toBdryParamsScale p.toLocalChartFamilyScaleParameters) / 2)
      (min (Θ.sigmaSlim (LocalChartFamilyScaleParameters.toBdryParamsScale p.toLocalChartFamilyScaleParameters) / 3)
        (min (1 / (2 * (1950002 * p.Δ + 1))) (θ ^ 2 / 10000000)))))
  cap _ := 1
  T _ := 0
  e _ := 1
  Lmax _ _ := 0
  γ_pos _ := div_pos (pow_pos hθ 2) (by norm_num)
  γc_pos _ := one_pos
  βc_pos _ := one_pos
  β₂_pos _ := lt_min (div_pos Θ.σC_pos (by norm_num)) (div_pos (pow_pos hθ 2) (by norm_num))
  σc_pos _ := div_pos (pow_pos hθ 2) (by norm_num)
  ε_pos _ := one_pos
  μ_pos p := div_pos hθ (mul_pos (by norm_num) ((by norm_num : (0 : ℝ) < 1000000).trans p.Δ_gt6))
  τ_pos _ := one_pos
  s_pos _ := one_pos
  b'_pos _ := one_pos
  s'_pos _ := one_pos
  Λ_pos _ := one_pos
  w_pos _ := one_pos
  b_pos p := lt_min (div_pos (Θ.sigmaEdge_pos (LocalChartFamilyScaleParameters.toBdryParamsScale p.toLocalChartFamilyScaleParameters)) (by norm_num))
    (lt_min (div_pos (by norm_num) (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg
        (mul_pos (by norm_num) ((by norm_num : (0 : ℝ) < 1000000).trans p.Δ_gt6)) (by norm_num))))
      (div_pos (pow_pos hθ 2) (by norm_num)))
  σs_pos _ := div_pos (pow_pos hθ 2) (by norm_num)
  vs_pos _ := div_pos hθ (by norm_num)
  ζ_pos _ := one_pos
  β₁_pos p := lt_min (div_pos Θ.ηC_pos (by norm_num))
    (lt_min (div_pos (Θ.etaEdge_pos (LocalChartFamilyScaleParameters.toBdryParamsScale p.toLocalChartFamilyScaleParameters)) (by norm_num))
      (lt_min (div_pos (Θ.etaSlim_pos (LocalChartFamilyScaleParameters.toBdryParamsScale p.toLocalChartFamilyScaleParameters)) (by norm_num))
        (lt_min (div_pos (Θ.sigmaSlim_pos (LocalChartFamilyScaleParameters.toBdryParamsScale p.toLocalChartFamilyScaleParameters)) (by norm_num))
          (lt_min (div_pos (by norm_num) (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg
              (mul_pos (by norm_num) ((by norm_num : (0 : ℝ) < 1000000).trans p.Δ_gt6)) (by norm_num))))
            (div_pos (pow_pos hθ 2) (by norm_num))))))
  cap_pos _ := one_pos
  e_pos _ := one_pos

theorem exists_boundaryEarlyChainScale_of_requests (Θ : BoundaryStratumThresholds)
    {θ ν : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1 / 100)
    (hν : 3 * ν ≤ threeSplittingExclusionThreshold.{0, 0}) (χ : BoundaryChainThresholds)
    (hθχ : θ ≤ χ.ϑ₀) (Rq : LocalChartFamilyCollarScaleToleranceBounds) :
    ∃ E : BoundaryEarlyChainScale Θ θ ν χ, E.ϑmin = θ ∧ ∃ P : LocalChartFamilyParameters,
      Rq.toStagedRequests.Meets P ∧ E.toBoundaryEarlyParams = P.toBdryParams := by
  obtain ⟨E, hEϑ, P, hM', hEP⟩ := exists_boundaryEarlyOverX_staged_layer
    Θ.toBoundaryParameterThresholds χ hθ hθ1 hθχ ((baRequests Θ θ hθ).inf Rq)
  rw [LocalChartFamilyCollarScaleToleranceBounds.toToleranceBounds_inf] at hM'
  have hM : (baRequests Θ θ hθ).toStagedRequests.Meets P := LocalChartFamilyToleranceBounds.Meets.inf_left hM'
  have hMR : Rq.toStagedRequests.Meets P := LocalChartFamilyToleranceBounds.Meets.inf_right hM'
  have eγ : E.γ = P.γ := congrArg (fun q : BoundaryEarlyParams => q.γ) hEP
  have eβ₂ : E.β₂ = P.β₂ := congrArg (fun q : BoundaryEarlyParams => q.β₂) hEP
  have eΔ : E.Δ = P.Δ := congrArg (fun q : BoundaryEarlyParams => q.Δ) hEP
  have eσc : E.σc = P.σc := congrArg (fun q : BoundaryEarlyParams => q.σc) hEP
  have eμ : E.μ = P.μ := congrArg (fun q : BoundaryEarlyParams => q.μ) hEP
  have eb : E.b = P.b := congrArg (fun q : BoundaryEarlyParams => q.b) hEP
  have eσs : E.σs = P.σs := congrArg (fun q : BoundaryEarlyParams => q.σs) hEP
  have evs : E.vs = P.vs := congrArg (fun q : BoundaryEarlyParams => q.vs) hEP
  have eβ : E.β = P.β := congrArg (fun q : BoundaryEarlyParams => q.β) hEP
  have esc : E.toBdryParamsScale =
      LocalChartFamilyScaleParameters.toBdryParamsScale P.toLocalChartFamilyScaleParameters :=
    congrArg (fun q : BoundaryEarlyParams => q.toBdryParamsScale) hEP
  have hΔ : 0 < P.Δ := (by norm_num : (0 : ℝ) < 1000000).trans P.Δ_gt6
  have hγ : P.γ ≤ θ ^ 2 / 10000000 := hM.γ_le
  have hβ₂ : P.β₂ ≤ min (Θ.σC / 3) (θ ^ 2 / 10000000) := hM.β₂_le
  have hσc : P.σc ≤ θ ^ 2 / 10000000 := hM.σc_le
  have hμ : P.μ ≤ θ / (4 * P.Δ) := hM.μ_le
  have hb : P.b ≤ min (Θ.sigmaEdge (LocalChartFamilyScaleParameters.toBdryParamsScale P.toLocalChartFamilyScaleParameters) / 3)
      (min (1 / (2 * (421 * P.Δ + 1))) (θ ^ 2 / 10000000)) := hM.b_le
  have hσs : P.σs ≤ θ ^ 2 / 10000000 := hM.σs_le
  have hvs : P.vs ≤ θ / 4 := hM.vs_le
  have hβ₁ : P.β 1 ≤ min (Θ.ηC / 2)
      (min (Θ.etaEdge (LocalChartFamilyScaleParameters.toBdryParamsScale P.toLocalChartFamilyScaleParameters) / 2)
        (min (Θ.etaSlim (LocalChartFamilyScaleParameters.toBdryParamsScale P.toLocalChartFamilyScaleParameters) / 2)
          (min (Θ.sigmaSlim (LocalChartFamilyScaleParameters.toBdryParamsScale P.toLocalChartFamilyScaleParameters) / 3)
            (min (1 / (2 * (1950002 * P.Δ + 1))) (θ ^ 2 / 10000000))))) := hM.β₁_le
  have hβ₁pos : 0 < P.β 1 := by rw [← eβ]; exact E.β₁_pos
  have hβ₁lt : P.β 1 < 1 := by rw [← eβ]; exact E.β₁_lt
  have hβ₁m : P.β 1 * (2 * (1950002 * P.Δ + 1)) ≤ 1 := by
    have h := hβ₁.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
    rwa [le_div_iff₀ (by positivity)] at h
  refine ⟨{ E with
      γ_le_θ := by rw [eγ]; exact hγ
      three_β₂_le_σC := by rw [eβ₂]; linarith only [hβ₂.trans (min_le_left _ _)]
      β₂_le_θ := by rw [eβ₂]; exact hβ₂.trans (min_le_right _ _)
      μΔ_le_θ := by
        rw [eμ, eΔ]
        have h := mul_le_mul_of_nonneg_right hμ hΔ.le
        have e : θ / (4 * P.Δ) * P.Δ = θ / 4 := by field_simp
        rwa [e] at h
      σc_le_θ := by rw [eσc]; exact hσc
      three_b_le_σE := by rw [esc, eb]; linarith only [hb.trans (min_le_left _ _)]
      b_mul_le := by
        rw [eb, eΔ]
        have h := hb.trans ((min_le_right _ _).trans (min_le_left _ _))
        rwa [le_div_iff₀ (by positivity)] at h
      b_le_θ := by rw [eb]; exact hb.trans ((min_le_right _ _).trans (min_le_right _ _))
      vs_le_θ := by rw [evs]; exact hvs
      σs_le_θ := by rw [eσs]; exact hσs
      three_ν_le := by rw [eβ, P.β_three]; exact hν
      two_β₁_le_ηC := by rw [eβ]; linarith only [hβ₁.trans (min_le_left _ _)]
      two_β₁_le_ηE := by
        rw [esc, eβ]; linarith only [hβ₁.trans ((min_le_right _ _).trans (min_le_left _ _))]
      two_β₁_le_ηS := by
        rw [esc, eβ]
        linarith only [hβ₁.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          (min_le_left _ _)))]
      Δβ₁_lt := by
        rw [eΔ, eβ]
        have h3 : P.β 1 ^ 3 ≤ P.β 1 := pow_le_of_le_one hβ₁pos.le hβ₁lt.le (by norm_num)
        have e6 : P.β 1 * (2 * (1950002 * P.Δ + 1)) =
            1000000 * P.Δ * P.β 1 + P.β 1 * (2900004 * P.Δ + 2) := by ring
        have h6' : 0 < P.β 1 * (2900004 * P.Δ + 2) := by positivity
        have h6 : 1000000 * P.Δ * P.β 1 < P.β 1 * (2 * (1950002 * P.Δ + 1)) := by
          linarith only [e6, h6']
        have h7 : 1000000 * P.Δ * P.β 1 ^ 3 ≤ 1000000 * P.Δ * P.β 1 :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
        linarith only [h7, h6, hβ₁m]
      three_β₁_le_σS := by
        rw [esc, eβ]
        linarith only [hβ₁.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _))))]
      β₁_mul_le := by rw [eβ, eΔ]; exact hβ₁m
      β₁_le_θ := by
        rw [eβ]
        exact hβ₁.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))) }, ?_,
    P, hMR, hEP⟩
  change min (E.ϑ 0) (min (E.ϑ 1) (E.ϑ 2)) = θ
  rw [hEϑ]
  simp only [min_self]

end DifferentialGeometry.Geometry.Collapse
