module

public import DifferentialGeometry.Geometry.Collapse.BoundaryEarlyOver
public import DifferentialGeometry.Geometry.Collapse.BoundaryMemberModel
public import DifferentialGeometry.Geometry.Collapse.BoundaryCollarResidual
public import DifferentialGeometry.Geometry.Collapse.BoundarySequenceStageOrder

@[expose] public section

set_option autoImplicit false

noncomputable section

section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem exists_boundaryEarlyOverX_staged_layer_three (Θ : BoundaryParameterThresholds)
    (χ : BoundaryChainThresholds) {θ₀ : ℝ} (hθ₀ : 0 < θ₀) (hθ₀1 : θ₀ < 1 / 100)
    (hθ₀ϑ : θ₀ ≤ χ.ϑ₀) (Rq : LocalChartFamilyCollarScaleToleranceBounds) :
    ∃ E : BoundaryEarlyOverX Θ χ, E.ϑ = (fun _ => θ₀) ∧ ∃ P : LocalChartFamilyParameters,
      Rq.toStagedRequests.Meets P ∧ 3 * P.βc ≤ P.β 2 ∧
        E.toBoundaryEarlyParams = P.toBdryParams := by
  let t : LocalChartFamilyTolerances :=
    { γT := 1
      θs := 1 / 2
      θe := 1 / 2
      θ2 := 1 / 2
      Cρ := 1
      e₁ := 1
      C₁ := 1
      γT_pos := one_pos
      γT_le := le_rfl
      θs_pos := half_pos one_pos
      θs_lt := half_lt_self one_pos
      θe_pos := half_pos one_pos
      θe_lt := half_lt_self one_pos
      θ2_pos := half_pos one_pos
      θ2_lt := half_lt_self one_pos
      Cρ_pos := one_pos
      e₁_pos := one_pos
      C₁_pos := one_pos }
  obtain ⟨E, hEϑ, -, -, -, P, -, hM', h3, hEP⟩ :=
    exists_boundaryEarlyOver_staged Θ t (fun _ => θ₀)
      (fun _ => hθ₀) 0 le_rfl 1 le_rfl (supportCountBound + 1) le_rfl
      ((chiRequests χ).inf Rq)
  rw [LocalChartFamilyCollarScaleToleranceBounds.toToleranceBounds_inf] at hM'
  have hM : (chiRequests χ).toStagedRequests.Meets P := LocalChartFamilyToleranceBounds.Meets.inf_left hM'
  have hMR : Rq.toStagedRequests.Meets P := LocalChartFamilyToleranceBounds.Meets.inf_right hM'
  have eγ : E.γ = P.γ := congrArg (fun q : BoundaryEarlyParams => q.γ) hEP
  have eβc : E.βc = P.βc := congrArg (fun q : BoundaryEarlyParams => q.βc) hEP
  have eγc : E.γc = P.γc := congrArg (fun q : BoundaryEarlyParams => q.γc) hEP
  have eβ₂ : E.β₂ = P.β₂ := congrArg (fun q : BoundaryEarlyParams => q.β₂) hEP
  have eΔ : E.Δ = P.Δ := congrArg (fun q : BoundaryEarlyParams => q.Δ) hEP
  have eσc : E.σc = P.σc := congrArg (fun q : BoundaryEarlyParams => q.σc) hEP
  have eμ : E.μ = P.μ := congrArg (fun q : BoundaryEarlyParams => q.μ) hEP
  have eΛ : E.Λ = P.Λ := congrArg (fun q : BoundaryEarlyParams => q.Λ) hEP
  have eb : E.b = P.b := congrArg (fun q : BoundaryEarlyParams => q.b) hEP
  have eσs : E.σs = P.σs := congrArg (fun q : BoundaryEarlyParams => q.σs) hEP
  have evs : E.vs = P.vs := congrArg (fun q : BoundaryEarlyParams => q.vs) hEP
  have eβ : E.β = P.β := congrArg (fun q : BoundaryEarlyParams => q.β) hEP
  have eζ : E.ζ = P.ζ := congrArg (fun q : BoundaryEarlyParams => q.ζ) hEP
  have ecap : E.cap = P.cap := congrArg (fun q : BoundaryEarlyParams => q.cap) hEP
  have eT : E.T = P.T := congrArg (fun q : BoundaryEarlyParams => q.T) hEP
  have hΔ := P.Δ_gt6
  have hΔ0 : 0 < P.Δ := by linarith only [hΔ]
  have hC1 := edgeGraphBound_pos
  have hC2 := sgpGraphBound_pos
  have hC0 : 0 < tcpGraphConst := lt_of_lt_of_le one_pos one_le_tcpGraphConst
  have he0 := χ.eg_pos 0
  have he1 := χ.eg_pos 1
  have he2 := χ.eg_pos 2
  have hθs := χ.θs_pos P.β₂ P.Δ
  have hθt := χ.θt_pos
  have hγ : P.γ ≤ χ.γ₀ := hM.γ_le
  have hγc : P.γc ≤ χ.γ₀ := hM.γc_le
  have hβc : P.βc ≤ χ.ηc := hM.βc_le
  have hβ₂ : P.β₂ ≤ min (χ.σ / 3) χ.η₂ := hM.β₂_le
  have hσc : P.σc ≤ min (1 / 1000) (min (χ.θt ^ 2 / 1000)
      ((χ.eg 1 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8)) := hM.σc_le
  have hμ : P.μ ≤ min (1 / (100000 * P.Δ))
      (min (χ.θt / (100 * P.Δ)) (χ.eg 1 / (20 * egpGraphConst) / (200 * P.Δ))) := hM.μ_le
  have hΛ : P.Λ ≤ min (χ.eg 0 / (2000 * tcpGraphConst * P.Δ))
      (min (χ.eg 1 / (2000 * egpGraphConst * P.Δ)) (χ.eg 2 / (2000 * sgpGraphBound * P.Δ))) :=
    hM.Λ_le
  have hb : P.b ≤ min (edgeReplacementCutoff P.Δ)
      (min (edgeReplacementScale P.Δ / 3) (min (χ.η₁ P.β₂ P.Δ) (χ.η₀₁ P.β₂ P.Δ))) := hM.b_le
  have hσs : P.σs ≤ min (χ.θt ^ 2 / 1000)
      (min ((χ.eg 1 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8) (χ.θs P.β₂ P.Δ ^ 2 / (2 * 10 ^ 6))) :=
    hM.σs_le
  have hvs : P.vs ≤ min (χ.θt / 100)
      (min (χ.eg 1 / (20 * egpGraphConst) / 200) (χ.θs P.β₂ P.Δ / 200)) := hM.vs_le
  have hζ : P.ζ ≤ min (χ.θt ^ 2 / 1000) (min ((χ.eg 1 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8)
      (min (1 / (1000 * (1000000 * P.Δ))) (χ.θs P.β₂ P.Δ ^ 2 / (2 * 10 ^ 6)))) := hM.ζ_le
  have hβ₁ : P.β 1 ≤ min (χ.η₁ P.β₂ P.Δ) (min (χ.η₀₁ P.β₂ P.Δ) (χ.η₀₂ P.β₂ P.Δ)) := hM.β₁_le
  have hcap : P.cap ≤ min (χ.θt / 100) (min (χ.eg 1 / (20 * egpGraphConst) /
      (100 * (1000000 * P.Δ))) (χ.θs P.β₂ P.Δ / (100 * (1000000 * P.Δ)))) := hM.cap_le
  have hμΔ1 : P.μ * P.Δ ≤ 1 / 100000 := by
    have h := mul_le_mul_of_nonneg_right (hμ.trans (min_le_left _ _)) hΔ0.le
    have e : 1 / (100000 * P.Δ) * P.Δ = 1 / 100000 := by
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (ne_of_gt hΔ0)]
    exact h.trans_eq e
  have hμΔ2 : P.μ * P.Δ ≤ χ.θt / 100 := by
    have h := mul_le_mul_of_nonneg_right
      (hμ.trans ((min_le_right _ _).trans (min_le_left _ _))) hΔ0.le
    have e : χ.θt / (100 * P.Δ) * P.Δ = χ.θt / 100 := by
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (ne_of_gt hΔ0)]
    exact h.trans_eq e
  have hμΔ3 : P.μ * P.Δ ≤ χ.eg 1 / (20 * egpGraphConst) / 200 := by
    have h := mul_le_mul_of_nonneg_right
      (hμ.trans ((min_le_right _ _).trans (min_le_right _ _))) hΔ0.le
    have e : χ.eg 1 / (20 * egpGraphConst) / (200 * P.Δ) * P.Δ =
        χ.eg 1 / (20 * egpGraphConst) / 200 := by
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (ne_of_gt hΔ0)]
    exact h.trans_eq e
  have hgraph : ∀ (C e x : ℝ), 0 < C → 0 < e → x ≤ e / (2000 * C * P.Δ) →
      1000 * C * P.Δ * x < e := by
    intro C e x hC he hx
    have h : 1000 * C * P.Δ * x ≤ 1000 * C * P.Δ * (e / (2000 * C * P.Δ)) :=
      mul_le_mul_of_nonneg_left hx (mul_nonneg (mul_nonneg (by norm_num) hC.le) hΔ0.le)
    have e' : 1000 * C * P.Δ * (e / (2000 * C * P.Δ)) = e / 2 := by
      rw [show (1000 : ℝ) * C * P.Δ = (2000 * C * P.Δ) / 2 by ring,
        div_mul_eq_mul_div, mul_comm ((2000 : ℝ) * C * P.Δ) (e / (2000 * C * P.Δ)),
        div_mul_cancel₀ e (mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt hC))
          (ne_of_gt hΔ0))]
    exact (h.trans_eq e').trans_lt (half_lt_self he)
  have hζΔ : P.ζ ≤ 1 / (1000 * (1000000 * P.Δ)) :=
    hζ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hϑmin : min θ₀ (min θ₀ θ₀) = θ₀ := by simp only [min_self]
  have hϑ0 : E.ϑ 0 = θ₀ := congrFun hEϑ 0
  have hϑ1 : E.ϑ 1 = θ₀ := congrFun hEϑ 1
  have hϑ2 : E.ϑ 2 = θ₀ := congrFun hEϑ 2
  refine ⟨{ toBoundaryEarlyOver := E
            γ_le_γ₀ := le_of_eq_of_le eγ hγ
            γc_le_γ₀ := le_of_eq_of_le eγc hγc
            βc_le_ηc := le_of_eq_of_le eβc hβc
            β₂_lt6 := lt_of_eq_of_lt eβ₂ (P.β₂_le7.trans_lt (by norm_num))
            three_β₂_le_σ := by rw [eβ₂]; linarith only [hβ₂.trans (min_le_left _ _)]
            β₂_le_η₂ := le_of_eq_of_le eβ₂ (hβ₂.trans (min_le_right _ _))
            σc_le_milli := le_of_eq_of_le eσc (hσc.trans (min_le_left _ _))
            σc_le_θt := le_of_eq_of_le eσc (hσc.trans ((min_le_right _ _).trans (min_le_left _ _)))
            σc_le_eg := le_of_eq_of_le eσc (hσc.trans ((min_le_right _ _).trans (min_le_right _ _)))
            μΔ_lt := lt_of_eq_of_lt (congrArg₂ (fun a b : ℝ => a * b) eμ eΔ)
              (hμΔ1.trans_lt (by norm_num))
            μΔ_le_θt := le_of_eq_of_le (congrArg₂ (fun a b : ℝ => a * b) eμ eΔ) hμΔ2
            μΔ_lt_eg := by
              rw [eμ, eΔ]
              have : 0 < χ.eg 1 / (20 * egpGraphConst) :=
                div_pos (χ.eg_pos 1) (mul_pos (by norm_num) edgeGraphBound_pos)
              linarith only [hμΔ3, this]
            Λ_lt_eg₀ := by
              rw [eΔ, eΛ]; exact hgraph _ _ _ hC0 he0 (hΛ.trans (min_le_left _ _))
            Λ_lt_eg₁ := by
              rw [eΔ, eΛ]
              exact hgraph _ _ _ hC1 he1 (hΛ.trans ((min_le_right _ _).trans (min_le_left _ _)))
            Λ_lt_eg₂ := by
              rw [eΔ, eΛ]
              exact hgraph _ _ _ hC2 he2 (hΛ.trans ((min_le_right _ _).trans (min_le_right _ _)))
            b_le_η := by rw [eb, eΔ]; exact hb.trans (min_le_left _ _)
            three_b_le_σ := by
              rw [eb, eΔ]; linarith only [hb.trans ((min_le_right _ _).trans (min_le_left _ _))]
            b_le_η₁ := by
              rw [eb, eβ₂, eΔ]
              exact hb.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
            b_le_η₀₁ := by
              rw [eb, eβ₂, eΔ]
              exact hb.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
                (min_le_right _ _)))
            σs_le_θt := le_of_eq_of_le eσs (hσs.trans (min_le_left _ _))
            σs_le_eg := le_of_eq_of_le eσs (hσs.trans ((min_le_right _ _).trans (min_le_left _ _)))
            σs_lt_θs := by
              rw [eσs, eβ₂, eΔ]
              have h := hσs.trans ((min_le_right _ _).trans (min_le_right _ _))
              have : 0 < χ.θs P.β₂ P.Δ ^ 2 := pow_pos (χ.θs_pos P.β₂ P.Δ) 2
              have e : χ.θs P.β₂ P.Δ ^ 2 / (2 * 10 ^ 6) = χ.θs P.β₂ P.Δ ^ 2 / 10 ^ 6 / 2 := by ring
              have : 0 < χ.θs P.β₂ P.Δ ^ 2 / 10 ^ 6 :=
                div_pos (pow_pos (χ.θs_pos P.β₂ P.Δ) 2) (by norm_num)
              linarith only [h, e, this]
            vs_le_θt := le_of_eq_of_le evs (hvs.trans (min_le_left _ _))
            vs_lt_eg := by
              rw [evs]
              have h := hvs.trans ((min_le_right _ _).trans (min_le_left _ _))
              have : 0 < χ.eg 1 / (20 * egpGraphConst) :=
                div_pos (χ.eg_pos 1) (mul_pos (by norm_num) edgeGraphBound_pos)
              linarith only [h, this]
            vs_lt_θs := by
              rw [evs, eβ₂, eΔ]
              have h := hvs.trans ((min_le_right _ _).trans (min_le_right _ _))
              linarith only [h, hθs]
            three_ν_le_β₃ := by rw [eβ, P.β_three]; exact χ.three_ν_le
            β₁_le_η₁ := by rw [eβ, eβ₂, eΔ]; exact hβ₁.trans (min_le_left _ _)
            β₁_le_η₀₁ := by
              rw [eβ, eβ₂, eΔ]; exact hβ₁.trans ((min_le_right _ _).trans (min_le_left _ _))
            β₁_le_η₀₂ := by
              rw [eβ, eβ₂, eΔ]; exact hβ₁.trans ((min_le_right _ _).trans (min_le_right _ _))
            ζ_le_θt := le_of_eq_of_le eζ (hζ.trans (min_le_left _ _))
            ζ_le_eg := le_of_eq_of_le eζ (hζ.trans ((min_le_right _ _).trans (min_le_left _ _)))
            ζ_le_Δ := by rw [eζ, eΔ]; exact hζΔ
            ζ_lt_θs := by
              rw [eζ, eβ₂, eΔ]
              have h := hζ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
                (min_le_right _ _)))
              have : 0 < χ.θs P.β₂ P.Δ ^ 2 / 10 ^ 6 :=
                div_pos (pow_pos (χ.θs_pos P.β₂ P.Δ) 2) (by norm_num)
              have e : χ.θs P.β₂ P.Δ ^ 2 / (2 * 10 ^ 6) = χ.θs P.β₂ P.Δ ^ 2 / 10 ^ 6 / 2 := by ring
              linarith only [h, e, this]
            cap_le_θt := le_of_eq_of_le ecap (hcap.trans (min_le_left _ _))
            cap_le_eg := by
              rw [ecap, eΔ]; exact hcap.trans ((min_le_right _ _).trans (min_le_left _ _))
            cap_le_θs := by
              rw [ecap, eβ₂, eΔ]; exact hcap.trans ((min_le_right _ _).trans (min_le_right _ _))
            T_ge_Δ := by rw [eT, eΔ]; exact P.T_Δ
            ϑmin_lt := by
              rw [hϑ0, hϑ1, hϑ2, hϑmin]
              exact hθ₀1
            ϑmin_le := by
              rw [hϑ0, hϑ1, hϑ2, hϑmin]
              exact hθ₀ϑ }, hEϑ, P, hMR, h3, hEP⟩

theorem exists_boundaryEarlyChainScale_of_requests_with_three_beta_c_le (Θ : BoundaryStratumThresholds)
    {θ ν : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1 / 100)
    (hν : 3 * ν ≤ threeSplittingExclusionThreshold.{0, 0}) (χ : BoundaryChainThresholds)
    (hθχ : θ ≤ χ.ϑ₀) (Rq : LocalChartFamilyCollarScaleToleranceBounds) :
    ∃ E : BoundaryEarlyChainScale Θ θ ν χ, E.ϑmin = θ ∧ ∃ P : LocalChartFamilyParameters,
      Rq.toStagedRequests.Meets P ∧ 3 * P.βc ≤ P.β 2 ∧
        E.toBoundaryEarlyParams = P.toBdryParams := by
  obtain ⟨E, hEϑ, P, hM', h3, hEP⟩ := exists_boundaryEarlyOverX_staged_layer_three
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
  have hΔ : 0 < P.Δ := by linarith only [P.Δ_gt6]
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
  have hβ₁pos : 0 < P.β 1 := lt_of_lt_of_eq E.β₁_pos (congrFun eβ 1)
  have hβ₁lt : P.β 1 < 1 := lt_of_eq_of_lt (congrFun eβ 1).symm E.β₁_lt
  have hβ₁m : P.β 1 * (2 * (1950002 * P.Δ + 1)) ≤ 1 := by
    have h := hβ₁.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
    rwa [le_div_iff₀ (mul_pos (by norm_num) (by linarith only [hΔ]))] at h
  refine ⟨{ E with
      γ_le_θ := le_of_eq_of_le eγ hγ
      three_β₂_le_σC := by rw [eβ₂]; linarith only [hβ₂.trans (min_le_left _ _)]
      β₂_le_θ := le_of_eq_of_le eβ₂ (hβ₂.trans (min_le_right _ _))
      μΔ_le_θ := by
        rw [eμ, eΔ]
        have h := mul_le_mul_of_nonneg_right hμ hΔ.le
        have e : θ / (4 * P.Δ) * P.Δ = θ / 4 := by
          rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (ne_of_gt hΔ)]
        exact h.trans_eq e
      σc_le_θ := le_of_eq_of_le eσc hσc
      three_b_le_σE := by rw [esc, eb]; linarith only [hb.trans (min_le_left _ _)]
      b_mul_le := by
        rw [eb, eΔ]
        have h := hb.trans ((min_le_right _ _).trans (min_le_left _ _))
        rwa [le_div_iff₀ (mul_pos (by norm_num) (by linarith only [hΔ]))] at h
      b_le_θ := le_of_eq_of_le eb (hb.trans ((min_le_right _ _).trans (min_le_right _ _)))
      vs_le_θ := le_of_eq_of_le evs hvs
      σs_le_θ := le_of_eq_of_le eσs hσs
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
        have h6' : 0 < P.β 1 * (2900004 * P.Δ + 2) := mul_pos hβ₁pos (by linarith only [hΔ])
        have h6 : 1000000 * P.Δ * P.β 1 < P.β 1 * (2 * (1950002 * P.Δ + 1)) := by linarith only [e6, h6']
        have h7 : 1000000 * P.Δ * P.β 1 ^ 3 ≤ 1000000 * P.Δ * P.β 1 :=
          mul_le_mul_of_nonneg_left h3 (mul_nonneg (by norm_num) hΔ.le)
        linarith only [h6, h7, hβ₁m]
      three_β₁_le_σS := by
        rw [esc, eβ]
        linarith only [hβ₁.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _))))]
      β₁_mul_le := le_of_eq_of_le
        (congrArg₂ (fun a b : ℝ => a * (2 * (1950002 * b + 1))) (congrFun eβ 1) eΔ)
        hβ₁m
      β₁_le_θ := by
        rw [eβ]
        exact hβ₁.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))) }, ?_,
    P, hMR, h3, hEP⟩
  change min (E.ϑ 0) (min (E.ϑ 1) (E.ϑ 2)) = θ
  rw [hEϑ]
  simp only [min_self]

end DifferentialGeometry.Geometry.Collapse

end

section

open Set Function
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Collapse

universe u

structure BoundaryAnalyticSupply (K : ℕ) (A : ℝ → ℝ) (D : BoundaryEarlyData)
    (W : ℕ → CompactCarrier.{u}) (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
    (B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio D.δStar (n + 1)))
    where
  models : ∀ n, BoundaryCuspModel (W n) (g n) (B n)
  thresholds : BoundaryThresholdsWithDetailedErrors D
  valid : PartialBoundaryThresholdValidityWithCollarBounds K D thresholds
  outputs : BoundaryOutputParameters D
  family : @PartialBoundaryFamilyWithOutputParameters K A D (fun n => (models n).W₀)
    (fun n => (models n).connected₀) (fun n => (models n).g₀) (fun n => (models n).B₀) thresholds
    outputs

def boundarySupply (K : ℕ) (A : ℝ → ℝ) : Prop :=
  ∃ D : BoundaryEarlyData,
    ∀ (W : ℕ → CompactCarrier.{u}) [∀ n, ConnectedSpace (W n).Carrier]
      (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
      (B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K
        (boundaryCounterexampleRatio D.δStar (n + 1))),
      (∀ n, boundaryVolumeCollapsed (W n) (g n) (boundaryCounterexampleRatio D.δStar (n + 1)) ∧
        Curvature.CurvatureRadius.VolumeScale.curvatureDerivativesControlled (g n) K A (boundaryCounterexampleRatio D.δStar (n + 1))) →
      Nonempty (BoundaryAnalyticSupply K A D W g B)

namespace BoundaryAnalyticSupply

variable {K : ℕ} {A : ℝ → ℝ} {D : BoundaryEarlyData} {W : ℕ → CompactCarrier.{u}}
  {g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier}
  {B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio D.δStar (n + 1))}

theorem standing_models (S : BoundaryAnalyticSupply K A D W g B)
    (hs : ∀ n, boundaryVolumeCollapsed (W n) (g n) (boundaryCounterexampleRatio D.δStar (n + 1)) ∧
      Curvature.CurvatureRadius.VolumeScale.curvatureDerivativesControlled (g n) K A (boundaryCounterexampleRatio D.δStar (n + 1)))
    (n : ℕ) :
    boundaryVolumeCollapsed (S.models n).W₀ (S.models n).g₀
        (boundaryCounterexampleRatio D.δStar (n + 1)) ∧
      Curvature.CurvatureRadius.VolumeScale.curvatureDerivativesControlled (S.models n).g₀ K A
        (boundaryCounterexampleRatio D.δStar (n + 1)) :=
  ⟨BoundaryModel.boundaryVolumeCollapsed_iff.mpr (hs n).1,
    BoundaryModel.curvatureDerivativesControlled_iff.mpr (hs n).2⟩

theorem exists_tail_boundaryCollarCompletionResidual (S : BoundaryAnalyticSupply K A D W g B)
    (R : BoundaryRegisterWithRefinedErrors D S.thresholds) :
    ∃ N : ℕ, R.tail ≤ N ∧ ∀ n : ℕ, N ≤ n →
      letI := (S.models n).connected₀
      ∃ Pk : BoundaryCollarWithProductOrSeparation (S.models n).W₀ (S.models n).g₀ K A
          (boundaryCounterexampleRatio D.δStar (n + 1))
          (cuspTolerance (closedBetaByDimension R.later.split.β₁ R.later.excl 1) R.cuspQuality
            R.cuspQuality),
        Pk.cusp = (S.models n).B₀ ∧
        BoundaryCollarCompletionResidual (S.models n).W₀ (S.models n).g₀ K A
          (boundaryCounterexampleRatio D.δStar (n + 1)) ((n + 1 : ℕ) : ℝ) R.later.scale.Λ
          R.later.scale.w (closedBetaByDimension R.later.split.β₁ R.later.excl) R.later.excl.Δ
          R.later.err.co.qs R.later.err.co.qe R.later.err.bd.μ R.later.split.b R.later.err.s
          R.later.err.wk.b' R.later.err.wk.s' R.later.err.co.ε R.later.circle.γc
          R.later.circle.βc R.later.Lmax R.later.err.bd.τ R.later.circle.γ
          (S.outputs.δF R.stage R.later.circle R.later.excl R.later.err R.later.scale
            R.later.split.b R.later.split.β₁ R.later.split.T₀)
          (S.outputs.εrF R.stage R.later.circle R.later.excl R.later.err R.later.scale
            R.later.split.b R.later.split.β₁)
          R.later.err.co.e₀ R.later.split.T₀ R.later.split.V R.later.err.co.ve R.later.err.co.ζ
          (S.outputs.ΛzF R.stage R.later.circle R.later.excl R.later.err R.later.scale
            R.later.split.b R.later.split.β₁)
          R.cuspQuality R.cuspQuality Pk := by
  obtain ⟨-, -, -, -, -, -, -, -, hn⟩ := S.family R
  refine ⟨R.tail, le_rfl, fun n hN => ?_⟩
  have : ConnectedSpace (S.models n).W₀.Carrier := (S.models n).connected₀
  exact boundaryCollarCompletion_iff_residual.mp (hn n hN)

end BoundaryAnalyticSupply

end DifferentialGeometry.Geometry.Collapse

end
