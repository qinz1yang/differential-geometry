module

public import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterExt
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundaryEarlyStaged
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundarySequenceAssignment

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse

attribute [local instance] Collapse.BoundaryStandingSequence.conn

abbrev BoundaryEarlyChoicesX (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume → 0 < A w)
    (χ : Collapse.BoundaryChainThresholds) : Type :=
  Collapse.BoundaryEarlyOverX (bdryThresholds K hK A hA) χ

namespace BoundaryEarlyOverX

variable {Θ : Collapse.BoundaryParameterThresholds} {χ : Collapse.BoundaryChainThresholds}
  (E : Collapse.BoundaryEarlyOverX Θ χ)

end BoundaryEarlyOverX

section Values

variable {Θ : Collapse.BoundaryParameterThresholds} {χ : Collapse.BoundaryChainThresholds}
  (E : Collapse.BoundaryEarlyOverX Θ χ)

end Values

theorem exists_boundarySequenceAssignmentX_req {K : ℕ} {hK : 10 ≤ K} {A : ℝ → ℝ}
    {hA : ∀ w, 0 < w → w < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume → 0 < A w}
    {χ : Collapse.BoundaryChainThresholds} (E : BoundaryEarlyChoicesX K hK A hA χ)
    (S : Collapse.BoundaryStandingSequence K A (bdryThresholds K hK A hA).δStar)
    (Rq : Collapse.BoundaryLateRequests) :
    ∃ V : ℝ, E.T ≤ V ∧ ∃ R : Collapse.BoundaryRegisterOverX E V,
      Rq.Lmax V R.δlocal ≤ R.Lmax ∧ R.βd ≤ Rq.βd V R.δlocal R.Lmax ∧
      R.εN = Rq.εN V R.δlocal R.Lmax ∧ Rq.H V R.δlocal R.Lmax R.βd R.εN ≤ R.Hd ∧
      R.rd ≤ Rq.rd V R.δlocal R.Lmax R.βd R.εN R.Hd ∧
      ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → Nonempty (Collapse.BoundaryMemberOutputX S n R) := by
  obtain ⟨V, hTV, R, h1, h2, h3, h4, h5, n₀, hR⟩ :=
    exists_boundarySequenceAssignment_req E.toBoundaryEarlyOver S
      (Collapse.BoundaryLateRequests.withX E Rq)
  have hL : Collapse.bdryLmaxX E ≤ R.Lmax := (le_max_right _ _).trans h1
  refine ⟨V, hTV, Collapse.BoundaryRegisterOverX.ofRegister E R hTV hL,
    (le_max_left _ _).trans h1, h2, h3, h4, h5, max n₀ ⌈1140 * E.Δ / 35⌉₊, fun n hn => ?_⟩
  obtain ⟨hR'⟩ := hR n ((le_max_left _ _).trans hn)
  refine ⟨hR', ?_⟩
  have h1' : 1140 * E.Δ / 35 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have h2' : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  linarith

theorem exists_boundarySequenceAssignmentX {K : ℕ} {hK : 10 ≤ K} {A : ℝ → ℝ}
    {hA : ∀ w, 0 < w → w < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume → 0 < A w}
    {χ : Collapse.BoundaryChainThresholds} (E : BoundaryEarlyChoicesX K hK A hA χ)
    (S : Collapse.BoundaryStandingSequence K A (bdryThresholds K hK A hA).δStar) :
    ∃ V : ℝ, ∃ R : Collapse.BoundaryRegisterOverX E V, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      Nonempty (Collapse.BoundaryMemberOutputX S n R) := by
  obtain ⟨V, -, R, -, -, -, -, -, hR⟩ :=
    exists_boundarySequenceAssignmentX_req E S Collapse.BoundaryLateRequests.trivial
  exact ⟨V, R, hR⟩

namespace BoundaryRegisterOverX

variable {Θ : Collapse.BoundaryParameterThresholds} {χ : Collapse.BoundaryChainThresholds}
  {E : Collapse.BoundaryEarlyOverX Θ χ} {V : ℝ} (R : Collapse.BoundaryRegisterOverX E V)

end BoundaryRegisterOverX

theorem nonempty_boundaryEarlyChoicesX (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume → 0 < A w)
    (χ : Collapse.BoundaryChainThresholds) :
    Nonempty (BoundaryEarlyChoicesX K hK A hA χ) := by
  let t : Collapse.LocalChartFamilyTolerances :=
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
  have hϑ : 0 < min (1 / 200 : ℝ) χ.ϑ₀ := lt_min (by norm_num) χ.ϑ₀_pos
  obtain ⟨E, hEϑ, -, -, -, P, -, hM, -, hEP⟩ :=
    exists_boundaryEarlyChoices_staged K hK A hA t (fun _ => min (1 / 200 : ℝ) χ.ϑ₀)
      (fun _ => hϑ) 0 le_rfl 1 le_rfl (Collapse.supportCountBound + 1) le_rfl (Collapse.chiRequests χ)
  have eγ : E.γ = P.γ := congrArg (fun q : Collapse.BoundaryEarlyParams => q.γ) hEP
  have eβc : E.βc = P.βc := congrArg (fun q : Collapse.BoundaryEarlyParams => q.βc) hEP
  have eγc : E.γc = P.γc := congrArg (fun q : Collapse.BoundaryEarlyParams => q.γc) hEP
  have eβ₂ : E.β₂ = P.β₂ := congrArg (fun q : Collapse.BoundaryEarlyParams => q.β₂) hEP
  have eΔ : E.Δ = P.Δ := congrArg (fun q : Collapse.BoundaryEarlyParams => q.Δ) hEP
  have eσc : E.σc = P.σc := congrArg (fun q : Collapse.BoundaryEarlyParams => q.σc) hEP
  have eμ : E.μ = P.μ := congrArg (fun q : Collapse.BoundaryEarlyParams => q.μ) hEP
  have eΛ : E.Λ = P.Λ := congrArg (fun q : Collapse.BoundaryEarlyParams => q.Λ) hEP
  have eb : E.b = P.b := congrArg (fun q : Collapse.BoundaryEarlyParams => q.b) hEP
  have eσs : E.σs = P.σs := congrArg (fun q : Collapse.BoundaryEarlyParams => q.σs) hEP
  have evs : E.vs = P.vs := congrArg (fun q : Collapse.BoundaryEarlyParams => q.vs) hEP
  have eβ : E.β = P.β := congrArg (fun q : Collapse.BoundaryEarlyParams => q.β) hEP
  have eζ : E.ζ = P.ζ := congrArg (fun q : Collapse.BoundaryEarlyParams => q.ζ) hEP
  have ecap : E.cap = P.cap := congrArg (fun q : Collapse.BoundaryEarlyParams => q.cap) hEP
  have eT : E.T = P.T := congrArg (fun q : Collapse.BoundaryEarlyParams => q.T) hEP
  have hΔ := P.Δ_gt6
  have hΔ0 : 0 < P.Δ := by linarith only [hΔ]
  have hC1 := Collapse.edgeGraphBound_pos
  have hC2 := Collapse.sgpGraphBound_pos
  have hC0 : 0 < Collapse.tcpGraphConst := lt_of_lt_of_le one_pos Collapse.one_le_tcpGraphConst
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
      ((χ.eg 1 / (20 * Collapse.egpGraphConst)) ^ 2 / 10 ^ 8)) := hM.σc_le
  have hμ : P.μ ≤ min (1 / (100000 * P.Δ))
      (min (χ.θt / (100 * P.Δ)) (χ.eg 1 / (20 * Collapse.egpGraphConst) / (200 * P.Δ))) := hM.μ_le
  have hΛ : P.Λ ≤ min (χ.eg 0 / (2000 * Collapse.tcpGraphConst * P.Δ))
      (min (χ.eg 1 / (2000 * Collapse.egpGraphConst * P.Δ)) (χ.eg 2 / (2000 * Collapse.sgpGraphBound * P.Δ))) :=
    hM.Λ_le
  have hb : P.b ≤ min (Collapse.edgeReplacementCutoff P.Δ)
      (min (Collapse.edgeReplacementScale P.Δ / 3) (min (χ.η₁ P.β₂ P.Δ) (χ.η₀₁ P.β₂ P.Δ))) := hM.b_le
  have hσs : P.σs ≤ min (χ.θt ^ 2 / 1000)
      (min ((χ.eg 1 / (20 * Collapse.egpGraphConst)) ^ 2 / 10 ^ 8) (χ.θs P.β₂ P.Δ ^ 2 / (2 * 10 ^ 6))) :=
    hM.σs_le
  have hvs : P.vs ≤ min (χ.θt / 100)
      (min (χ.eg 1 / (20 * Collapse.egpGraphConst) / 200) (χ.θs P.β₂ P.Δ / 200)) := hM.vs_le
  have hζ : P.ζ ≤ min (χ.θt ^ 2 / 1000) (min ((χ.eg 1 / (20 * Collapse.egpGraphConst)) ^ 2 / 10 ^ 8)
      (min (1 / (1000 * (1000000 * P.Δ))) (χ.θs P.β₂ P.Δ ^ 2 / (2 * 10 ^ 6)))) := hM.ζ_le
  have hβ₁ : P.β 1 ≤ min (χ.η₁ P.β₂ P.Δ) (min (χ.η₀₁ P.β₂ P.Δ) (χ.η₀₂ P.β₂ P.Δ)) := hM.β₁_le
  have hcap : P.cap ≤ min (χ.θt / 100) (min (χ.eg 1 / (20 * Collapse.egpGraphConst) /
      (100 * (1000000 * P.Δ))) (χ.θs P.β₂ P.Δ / (100 * (1000000 * P.Δ)))) := hM.cap_le
  have hμΔ1 : P.μ * P.Δ ≤ 1 / 100000 := by
    have h := mul_le_mul_of_nonneg_right (hμ.trans (min_le_left _ _)) hΔ0.le
    have e : 1 / (100000 * P.Δ) * P.Δ = 1 / 100000 := by field_simp
    simpa only [e] using h
  have hμΔ2 : P.μ * P.Δ ≤ χ.θt / 100 := by
    have h := mul_le_mul_of_nonneg_right
      (hμ.trans ((min_le_right _ _).trans (min_le_left _ _))) hΔ0.le
    have e : χ.θt / (100 * P.Δ) * P.Δ = χ.θt / 100 := by field_simp
    simpa only [e] using h
  have hμΔ3 : P.μ * P.Δ ≤ χ.eg 1 / (20 * Collapse.egpGraphConst) / 200 := by
    have h := mul_le_mul_of_nonneg_right
      (hμ.trans ((min_le_right _ _).trans (min_le_right _ _))) hΔ0.le
    have e : χ.eg 1 / (20 * Collapse.egpGraphConst) / (200 * P.Δ) * P.Δ =
        χ.eg 1 / (20 * Collapse.egpGraphConst) / 200 := by field_simp
    simpa only [e] using h
  have hgraph : ∀ (C e x : ℝ), 0 < C → 0 < e → x ≤ e / (2000 * C * P.Δ) →
      1000 * C * P.Δ * x < e := by
    intro C e x hC he hx
    have h := mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ 1000 * C * P.Δ)
    have e' : 1000 * C * P.Δ * (e / (2000 * C * P.Δ)) = e / 2 := by field_simp; ring
    linarith only [h, e', he]
  have hζΔ : P.ζ ≤ 1 / (1000 * (1000000 * P.Δ)) :=
    hζ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hϑmin : min (min (1 / 200 : ℝ) χ.ϑ₀) (min (min (1 / 200 : ℝ) χ.ϑ₀)
      (min (1 / 200 : ℝ) χ.ϑ₀)) = min (1 / 200 : ℝ) χ.ϑ₀ := by simp
  have hϑ0 : E.ϑ 0 = min (1 / 200 : ℝ) χ.ϑ₀ := by rw [hEϑ]
  have hϑ1 : E.ϑ 1 = min (1 / 200 : ℝ) χ.ϑ₀ := by rw [hEϑ]
  have hϑ2 : E.ϑ 2 = min (1 / 200 : ℝ) χ.ϑ₀ := by rw [hEϑ]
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
            μΔ_lt := by rw [eμ, eΔ]; exact hμΔ1.trans_lt (by norm_num)
            μΔ_le_θt := by rw [eμ, eΔ]; exact hμΔ2
            μΔ_lt_eg := by
              rw [eμ, eΔ]
              have : 0 < χ.eg 1 / (20 * Collapse.egpGraphConst) := by positivity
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
            σs_le_θt := by rw [eσs]; exact hσs.trans (min_le_left _ _)
            σs_le_eg := by rw [eσs]; exact hσs.trans ((min_le_right _ _).trans (min_le_left _ _))
            σs_lt_θs := by
              rw [eσs, eβ₂, eΔ]
              have h := hσs.trans ((min_le_right _ _).trans (min_le_right _ _))
              have : 0 < χ.θs P.β₂ P.Δ ^ 2 := by positivity
              have e : χ.θs P.β₂ P.Δ ^ 2 / (2 * 10 ^ 6) = χ.θs P.β₂ P.Δ ^ 2 / 10 ^ 6 / 2 := by ring
              have : 0 < χ.θs P.β₂ P.Δ ^ 2 / 10 ^ 6 := by positivity
              linarith only [h, e, this]
            vs_le_θt := by rw [evs]; exact hvs.trans (min_le_left _ _)
            vs_lt_eg := by
              rw [evs]
              have h := hvs.trans ((min_le_right _ _).trans (min_le_left _ _))
              have : 0 < χ.eg 1 / (20 * Collapse.egpGraphConst) := by positivity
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
              have : 0 < χ.θs P.β₂ P.Δ ^ 2 / 10 ^ 6 := by positivity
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
              exact (min_le_left _ _).trans_lt (by norm_num)
            ϑmin_le := by
              rw [hϑ0, hϑ1, hϑ2, hϑmin]
              exact min_le_right _ _ }⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse
