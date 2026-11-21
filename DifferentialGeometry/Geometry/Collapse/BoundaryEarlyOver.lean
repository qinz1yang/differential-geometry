module

public import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterExt
public import DifferentialGeometry.Geometry.Collapse.BoundaryEarlyStaged
public import DifferentialGeometry.Geometry.Collapse.BoundaryParameterThresholds

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section BoundaryEarlyStagedSource

open Set Function _root_.Metric _root_.Bundle _root_.Manifold _root_.Filter
open scoped _root_.ContDiff _root_.Manifold _root_.Topology _root_.ENNReal

theorem exists_boundaryEarlyOver_staged (Θ : BoundaryParameterThresholds) (t : LocalChartFamilyTolerances)
    (ϑ : Fin 3 → ℝ) (hϑ : ∀ j, 0 < ϑ j) (c₃ : ℝ) (hc₃ : 0 ≤ c₃) (Pstar : ℝ) (hP : 1 ≤ Pstar)
    (N : ℕ) (hN : supportCountBound + 1 ≤ N) (Rq : LocalChartFamilyCollarScaleToleranceBounds) :
    ∃ E : BoundaryEarlyOver Θ, E.ϑ = ϑ ∧ E.c₃ = c₃ ∧ E.Pstar = Pstar ∧ E.N = N ∧
      ∃ P : LocalChartFamilyParameters, P.toLocalChartFamilyTolerances = t ∧ Rq.toStagedRequests.Meets P ∧ 3 * P.βc ≤ P.β 2 ∧
        E.toBoundaryEarlyParams = P.toBdryParams := by
  obtain ⟨a₂, ha₂e⟩ : ∃ a₂ : ℝ, Θ.a₂ = a₂ := ⟨_, rfl⟩
  have ha₂ : 0 < a₂ := ha₂e ▸ Θ.a₂_pos
  have h0 := Θ.chain
  rw [ha₂e] at h0
  let RqB := Rq.withBdryCaps (ϑ 2) (hϑ 2)
  obtain ⟨p1, rfl, rfl, h1γ, e1, h⟩ :=
    c14_stage_circ t ha₂ (RqB.γ_pos t) h0
  obtain ⟨p2, rfl, h2βc, h2γc, e2σ, e2Δ, h⟩ := exists_collar_parameter_refinement p1
    (fun g => min (RqB.βc g.toLocalChartFamilyCircleParameters)
      (c14β₂Value RqB g / 3))
    (fun g => lt_min (RqB.βc_pos _)
      (div_pos (c14β₂Value_pos _ g) zero_lt_three))
    (RqB.γc_pos p1) h
  have h2 : p2.βc ≤ min p2.β₀ (min (RqB.β₂ p2.toGc)
      (min (1 / 10000000) (p2.γT / 20))) / 3 :=
    h2βc.trans (min_le_right _ _)
  obtain ⟨p3, rfl, h3β₂, h3v, h⟩ :=
    exists_exclusion_parameter_refinement p2 (RqB.β₂_pos p2.toGc) h
  have h3βc : 3 * p3.βc ≤ p3.β₂ := by
    rw [h3v]
    linarith only [h2]
  obtain ⟨p4, rfl, h4Δ, e4τ, e4bc, h⟩ :=
    c14_stage_scale p3 (RqB.Δ p3) h
  obtain ⟨p5, rfl, h5σc, h5ε, h5μ, h5τ, h5s, h5b', h5s', e5a, e5b, h⟩ := c14_stage_edge p4
    (RqB.σc_pos p4) (RqB.ε_pos p4)
    (RqB.μ_pos p4) (RqB.τ_pos p4)
    (RqB.s_pos p4) (RqB.b'_pos p4)
    (RqB.s'_pos p4) h
  obtain ⟨p6, rfl, h6Λ, e6w, h⟩ :=
    c14_stage_lip p5 (RqB.Λ_pos p5) h
  obtain ⟨p7, rfl, h7w, e7bd, h⟩ :=
    c14_stage_vol p6 (RqB.w_pos p6) h
  obtain ⟨p8, rfl, h8b, h⟩ :=
    c14_stage_split p7 (RqB.b_pos p7) h
  obtain ⟨p9, rfl, h9σs, h9vs, e9b, h⟩ := c14_stage_slim p8
    (RqB.σs_pos p8) (RqB.vs_pos p8)
    h
  obtain ⟨p10, rfl, h10ζ, h10β, h⟩ := c14_stage_beta p9
    (RqB.ζ_pos p9) (RqB.β₁_pos p9)
    h
  obtain ⟨p11, rfl, h11cap, e11r, e11d, e11z⟩ :=
    c14_stage_zero_dep p10 (RqB.cap_pos p10) h
  obtain ⟨P, rfl, h12T, h12e, -⟩ := c14_stage p11
    (RqB.T p11) (RqB.e_pos p11)
    (Q := fun _ _ => True) (fun _ _ _ _ _ _ => trivial)
  have hM : RqB.toStagedRequests.Meets P :=
    ⟨h1γ, h2γc, h2βc.trans (min_le_left _ _), h3β₂, h4Δ, h5σc, h5ε, h5μ, h5τ, h5s, h5b', h5s',
      h6Λ, h7w, h8b, h9σs, h9vs, h10ζ, h10β, h11cap, h12T, h12e⟩
  obtain ⟨hMR, hw2, hvs8⟩ := LocalChartFamilyCollarScaleToleranceBounds.meets_of_withBdryCaps hM
  have hcap := boundaryVolumeCap_pos
  have hϑ2 := hϑ 2
  refine ⟨{ toBoundaryEarlyParams := P.toBdryParams
            γ_pos := P.γ_pos
            γ_lt := P.γ_lt
            βc_pos := P.βc_pos
            βc_lt := P.βc_lt
            γc_pos := P.γc_pos
            γc_lt := P.γc_lt
            β₂_pos := P.β₂_pos
            β₂_le := P.β₂_le.trans_eq e1
            β₂_lt := P.β₂_lt
            Δ_gt := P.Δ_gt
            Δ_ge := e2Δ.symm.trans_le P.Δ₀_le
            σc_pos := P.σc_pos
            σc_le := P.σc_le.trans_eq e2σ
            σc_lt := P.σc_lt
            ε_pos := P.ε_pos
            ε_lt := P.ε_lt
            μ_pos := P.μ_pos
            μ_le := P.μ_le
            τ_pos := P.τ_pos
            τ_le := P.τ_le.trans_eq e4τ
            τ_sqrt := P.τ_sqrt
            ε_le8 := P.ε_le8
            μ_le8 := P.μ_le8
            s_pos := P.s_pos
            s_lt := P.s_lt
            s_lt_b' := P.s_lt_b'
            s_lt_s' := P.s_lt_s'
            b'_lt := P.b'_lt
            s'_lt := P.s'_lt
            b'_lt_τ := P.b'_lt_τ
            s'_lt_τ := P.s'_lt_τ
            σ_pos := P.σ_pos
            σ_le_a₂ := P.σ_le_a₂.trans_eq ha₂e.symm
            σ_le_thr := P.σ_le_thr
            σ_le_a₀ := P.σ_le_a₀.trans_eq e5a
            Λ_pos := P.Λ_pos
            Λ_c1 := P.Λ_c1
            Λ_c2 := P.Λ_c2
            Λ_c3 := P.Λ_c3
            budget := P.budget
            Λ_c5 := P.Λ_c5
            Λ_c6 := P.Λ_c6
            w_pos := P.w_pos
            w_lt := P.w_lt.trans_eq e6w
            w_lt_pi := P.w_lt_pi
            b_pos := P.b_pos
            b_lt_s := P.b_lt_s
            b_lt_bc₀ := P.b_lt_bc₀.trans_eq e4bc
            b_lt_b₁ := P.b_lt_b₁.trans_eq e5b
            b_inv := P.b_inv
            b_lt_bd₀ := P.b_lt_bd₀.trans_eq e7bd
            σs_pos := P.σs_pos
            σs_le := P.σs_le
            vs_pos := P.vs_pos
            β_two := P.β_two
            β₁_pos := P.β₁_pos
            β₁_lt_b₀ := P.β₁_lt_b₀.trans_eq e9b
            β₁_lt := P.β₁_lt
            β_three := P.β_three.le
            β₁_lt_ζ := P.β₁_lt_ζ
            ζ_lt := P.ζ_lt
            cap_pos := P.cap_pos
            T_pos := P.T_pos
            T_ge := (mul_le_mul_of_nonneg_left e11z.symm.le (by norm_num)).trans P.T_Λz
            e_pos := P.e_pos
            e_lt := P.e_lt
            ϑ := ϑ
            ϑ_pos := hϑ
            c₃ := c₃
            c₃_nonneg := hc₃
            Pstar := Pstar
            one_le_Pstar := hP
            N := N
            N_ge := hN
            w_lt_cap := hw2.trans_lt (half_lt_self hcap)
            vs_lt_ϑ := hvs8.trans_lt (by linarith only [hϑ2]) }, rfl, rfl, rfl, rfl, P, rfl, hMR,
    by rw [P.β_two]; exact h3βc, rfl⟩

theorem exists_boundaryEarlyOverX_staged_layer (Θ : BoundaryParameterThresholds)
    (χ : BoundaryChainThresholds) {θ₀ : ℝ} (hθ₀ : 0 < θ₀) (hθ₀1 : θ₀ < 1 / 100)
    (hθ₀ϑ : θ₀ ≤ χ.ϑ₀) (Rq : LocalChartFamilyCollarScaleToleranceBounds) :
    ∃ E : BoundaryEarlyOverX Θ χ, E.ϑ = (fun _ => θ₀) ∧ ∃ P : LocalChartFamilyParameters,
      Rq.toStagedRequests.Meets P ∧ E.toBoundaryEarlyParams = P.toBdryParams := by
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
      θs_pos := by norm_num
      θs_lt := by norm_num
      θe_pos := by norm_num
      θe_lt := by norm_num
      θ2_pos := by norm_num
      θ2_lt := by norm_num
      Cρ_pos := one_pos
      e₁_pos := one_pos
      C₁_pos := one_pos }
  obtain ⟨E, hEϑ, -, -, -, P, -, hM', -, hEP⟩ :=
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
      rw [div_mul_eq_mul_div, one_mul, mul_comm (100000 : ℝ) P.Δ, div_mul_eq_div_div,
        div_self hΔ0.ne']
    exact h.trans_eq e
  have hμΔ2 : P.μ * P.Δ ≤ χ.θt / 100 := by
    have h := mul_le_mul_of_nonneg_right
      (hμ.trans ((min_le_right _ _).trans (min_le_left _ _))) hΔ0.le
    have e : χ.θt / (100 * P.Δ) * P.Δ = χ.θt / 100 := by
      rw [div_mul_eq_mul_div, mul_comm (100 : ℝ) P.Δ, div_mul_eq_div_div, mul_div_assoc,
        div_self hΔ0.ne', mul_one]
    exact h.trans_eq e
  have hμΔ3 : P.μ * P.Δ ≤ χ.eg 1 / (20 * egpGraphConst) / 200 := by
    have h := mul_le_mul_of_nonneg_right
      (hμ.trans ((min_le_right _ _).trans (min_le_right _ _))) hΔ0.le
    have e : χ.eg 1 / (20 * egpGraphConst) / (200 * P.Δ) * P.Δ =
        χ.eg 1 / (20 * egpGraphConst) / 200 := by
      rw [div_mul_eq_mul_div, mul_comm (200 : ℝ) P.Δ, div_mul_eq_div_div, mul_div_assoc,
        div_self hΔ0.ne', mul_one]
    exact h.trans_eq e
  have hgraph : ∀ (C e x : ℝ), 0 < C → 0 < e → x ≤ e / (2000 * C * P.Δ) →
      1000 * C * P.Δ * x < e := by
    intro C e x hC he hx
    have hK : 0 < 1000 * C * P.Δ := mul_pos (mul_pos (by norm_num) hC) hΔ0
    have h := mul_le_mul_of_nonneg_left hx hK.le
    have e' : 1000 * C * P.Δ * (e / (2000 * C * P.Δ)) = e / 2 := by
      rw [← mul_div_assoc,
        show 2000 * C * P.Δ = (1000 * C * P.Δ) * 2 by ring, mul_div_mul_left e 2 hK.ne']
    exact (h.trans_eq e').trans_lt (half_lt_self he)
  have hζΔ : P.ζ ≤ 1 / (1000 * (1000000 * P.Δ)) :=
    hζ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hϑmin : min θ₀ (min θ₀ θ₀) = θ₀ := by simp
  have hϑ0 : E.ϑ 0 = θ₀ := by rw [hEϑ]
  have hϑ1 : E.ϑ 1 = θ₀ := by rw [hEϑ]
  have hϑ2 : E.ϑ 2 = θ₀ := by rw [hEϑ]
  refine ⟨{ toBoundaryEarlyOver := E
            γ_le_γ₀ := by rw [eγ]; exact hγ
            γc_le_γ₀ := by rw [eγc]; exact hγc
            βc_le_ηc := by rw [eβc]; exact hβc
            β₂_lt6 := by rw [eβ₂]; linarith only [P.β₂_le7]
            three_β₂_le_σ := by rw [eβ₂]; linarith only [hβ₂.trans (min_le_left _ _)]
            β₂_le_η₂ := by rw [eβ₂]; exact hβ₂.trans (min_le_right _ _)
            σc_le_milli := by rw [eσc]; exact hσc.trans (min_le_left _ _)
            σc_le_θt := by rw [eσc]; exact hσc.trans ((min_le_right _ _).trans (min_le_left _ _))
            σc_le_eg := by
              rw [eσc]; exact hσc.trans ((min_le_right _ _).trans (min_le_right _ _))
            μΔ_lt := by rw [eμ, eΔ]; linarith only [hμΔ1]
            μΔ_le_θt := by rw [eμ, eΔ]; exact hμΔ2
            μΔ_lt_eg := by
              rw [eμ, eΔ]
              have : 0 < χ.eg 1 / (20 * egpGraphConst) := div_pos he1 (mul_pos (by norm_num) hC1)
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
              rw [eb, eΔ]
              linarith only [hb.trans ((min_le_right _ _).trans (min_le_left _ _))]
            b_le_η₁ := by
              rw [eb, eβ₂, eΔ]
              exact hb.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
            b_le_η₀₁ := by
              rw [eb, eβ₂, eΔ]
              exact hb.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
                (min_le_right _ _)))
            σs_le_θt := by rw [eσs]; exact hσs.trans (min_le_left _ _)
            σs_le_eg := by rw [eσs]; exact hσs.trans ((min_le_right _ _).trans (min_le_left _ _))
            σs_lt_θs := by
              rw [eσs, eβ₂, eΔ]
              have h := hσs.trans ((min_le_right _ _).trans (min_le_right _ _))
              have e : χ.θs P.β₂ P.Δ ^ 2 / (2 * 10 ^ 6) = χ.θs P.β₂ P.Δ ^ 2 / 10 ^ 6 / 2 := by ring
              have : 0 < χ.θs P.β₂ P.Δ ^ 2 / 10 ^ 6 := div_pos (pow_pos hθs 2) (by norm_num)
              linarith only [h, e, this]
            vs_le_θt := by rw [evs]; exact hvs.trans (min_le_left _ _)
            vs_lt_eg := by
              rw [evs]
              have h := hvs.trans ((min_le_right _ _).trans (min_le_left _ _))
              have : 0 < χ.eg 1 / (20 * egpGraphConst) := div_pos he1 (mul_pos (by norm_num) hC1)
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
            ζ_le_θt := by rw [eζ]; exact hζ.trans (min_le_left _ _)
            ζ_le_eg := by rw [eζ]; exact hζ.trans ((min_le_right _ _).trans (min_le_left _ _))
            ζ_le_Δ := by rw [eζ, eΔ]; exact hζΔ
            ζ_lt_θs := by
              rw [eζ, eβ₂, eΔ]
              have h := hζ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
                (min_le_right _ _)))
              have : 0 < χ.θs P.β₂ P.Δ ^ 2 / 10 ^ 6 := div_pos (pow_pos hθs 2) (by norm_num)
              have e : χ.θs P.β₂ P.Δ ^ 2 / (2 * 10 ^ 6) = χ.θs P.β₂ P.Δ ^ 2 / 10 ^ 6 / 2 := by ring
              linarith only [h, e, this]
            cap_le_θt := by rw [ecap]; exact hcap.trans (min_le_left _ _)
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
              exact hθ₀ϑ }, hEϑ, P, hMR, hEP⟩

theorem exists_boundaryEarlyOverX_staged (Θ : BoundaryParameterThresholds)
    (χ : BoundaryChainThresholds) (Rq : LocalChartFamilyCollarScaleToleranceBounds) :
    ∃ E : BoundaryEarlyOverX Θ χ, ∃ P : LocalChartFamilyParameters, Rq.toStagedRequests.Meets P ∧
      E.toBoundaryEarlyParams = P.toBdryParams := by
  obtain ⟨E, -, P, hM, hEP⟩ := exists_boundaryEarlyOverX_staged_layer Θ χ
    (θ₀ := min (1 / 200 : ℝ) χ.ϑ₀) (lt_min (by norm_num) χ.ϑ₀_pos)
    ((min_le_left _ _).trans_lt (by norm_num)) (min_le_right _ _) Rq
  exact ⟨E, P, hM, hEP⟩

end BoundaryEarlyStagedSource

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
