module

public import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterOver
public import DifferentialGeometry.Geometry.Collapse.BoundaryRequestParameters
public import DifferentialGeometry.Geometry.Collapse.BoundaryZeroSublevelChartFamily
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspPhysical
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspRequest
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeFamilyCentreClosure
public import DifferentialGeometry.Geometry.Collapse.BoundaryCollarCompletionCore
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryReplacementRegister
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedTransferStages

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter

namespace DifferentialGeometry.Geometry.Collapse

attribute [local instance] BoundaryStandingSequence.conn

structure BoundaryChainThresholds where
  ν : ℝ
  eg : Fin 3 → ℝ
  σ : ℝ
  η₂ : ℝ
  γ₀ : ℝ
  ηc : ℝ
  θt : ℝ
  ϑ₀ : ℝ
  η₁ : ℝ → ℝ → ℝ
  Lc₁ : ℝ → ℝ → ℝ
  η₀₁ : ℝ → ℝ → ℝ
  θs : ℝ → ℝ → ℝ
  Lc₂ : ℝ → ℝ → ℝ
  η₀₂ : ℝ → ℝ → ℝ
  ν_pos : 0 < ν
  three_ν_le : 3 * ν ≤ threeSplittingExclusionThreshold.{0, 0}
  eg_pos : ∀ j, 0 < eg j
  σ_pos : 0 < σ
  η₂_pos : 0 < η₂
  γ₀_pos : 0 < γ₀
  ηc_pos : 0 < ηc
  θt_pos : 0 < θt
  ϑ₀_pos : 0 < ϑ₀
  η₁_pos : ∀ β₂ Δ, 0 < η₁ β₂ Δ
  η₀₁_pos : ∀ β₂ Δ, 0 < η₀₁ β₂ Δ
  θs_pos : ∀ β₂ Δ, 0 < θs β₂ Δ
  η₀₂_pos : ∀ β₂ Δ, 0 < η₀₂ β₂ Δ

structure BoundaryEarlyOverX (Θ : BoundaryParameterThresholds)
    (χ : BoundaryChainThresholds) extends BoundaryEarlyOver Θ where
  γ_le_γ₀ : γ ≤ χ.γ₀
  γc_le_γ₀ : γc ≤ χ.γ₀
  βc_le_ηc : βc ≤ χ.ηc
  β₂_lt6 : β₂ < 1 / 1000000
  three_β₂_le_σ : 3 * β₂ ≤ χ.σ
  β₂_le_η₂ : β₂ ≤ χ.η₂
  σc_le_milli : σc ≤ 1 / 1000
  σc_le_θt : σc ≤ χ.θt ^ 2 / 1000
  σc_le_eg : σc ≤ (χ.eg 1 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8
  μΔ_lt : μ * Δ < 1 / 10000
  μΔ_le_θt : μ * Δ ≤ χ.θt / 100
  μΔ_lt_eg : μ * Δ < χ.eg 1 / (20 * egpGraphConst) / 100
  Λ_lt_eg₀ : 1000 * tcpGraphConst * Δ * Λ < χ.eg 0
  Λ_lt_eg₁ : 1000 * egpGraphConst * Δ * Λ < χ.eg 1
  Λ_lt_eg₂ : 1000 * sgpGraphBound * Δ * Λ < χ.eg 2
  b_le_η : b ≤ edgeReplacementCutoff Δ
  three_b_le_σ : 3 * b ≤ edgeReplacementScale Δ
  b_le_η₁ : b ≤ χ.η₁ β₂ Δ
  b_le_η₀₁ : b ≤ χ.η₀₁ β₂ Δ
  σs_le_θt : σs ≤ χ.θt ^ 2 / 1000
  σs_le_eg : σs ≤ (χ.eg 1 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8
  σs_lt_θs : σs < χ.θs β₂ Δ ^ 2 / 10 ^ 6
  vs_le_θt : vs ≤ χ.θt / 100
  vs_lt_eg : vs < χ.eg 1 / (20 * egpGraphConst) / 100
  vs_lt_θs : vs < χ.θs β₂ Δ / 100
  three_ν_le_β₃ : 3 * χ.ν ≤ β 3
  β₁_le_η₁ : β 1 ≤ χ.η₁ β₂ Δ
  β₁_le_η₀₁ : β 1 ≤ χ.η₀₁ β₂ Δ
  β₁_le_η₀₂ : β 1 ≤ χ.η₀₂ β₂ Δ
  ζ_le_θt : ζ ≤ χ.θt ^ 2 / 1000
  ζ_le_eg : ζ ≤ (χ.eg 1 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8
  ζ_le_Δ : ζ ≤ 1 / (1000 * (1000000 * Δ))
  ζ_lt_θs : ζ < χ.θs β₂ Δ ^ 2 / 10 ^ 6
  cap_le_θt : cap ≤ χ.θt / 100
  cap_le_eg : cap ≤ χ.eg 1 / (20 * egpGraphConst) / (100 * (1000000 * Δ))
  cap_le_θs : cap ≤ χ.θs β₂ Δ / (100 * (1000000 * Δ))
  T_ge_Δ : 1600 * (1000000 * Δ) ≤ T
  ϑmin_lt : min (ϑ 0) (min (ϑ 1) (ϑ 2)) < 1 / 100
  ϑmin_le : min (ϑ 0) (min (ϑ 1) (ϑ 2)) ≤ χ.ϑ₀

namespace BoundaryEarlyOverX

variable {Θ : BoundaryParameterThresholds} {χ : BoundaryChainThresholds}
  (E : BoundaryEarlyOverX Θ χ)

theorem one_hundred_million_lt_delta : 100000000 < E.Δ := by
  have h : 100000000 < 100 / E.β₂ := by
    rw [lt_div_iff₀ E.β₂_pos]
    linarith [E.β₂_lt6]
  linarith [E.Δ_gt]

theorem theta : E.ϑmin < 1 / 100 ∧ E.ϑmin ≤ χ.ϑ₀ :=
  ⟨E.ϑmin_lt, E.ϑmin_le⟩

theorem stage_graph :
    1000 * tcpGraphConst * E.Δ * E.Λ < χ.eg 0 ∧ 1000 * egpGraphConst * E.Δ * E.Λ < χ.eg 1 ∧
      1000 * sgpGraphBound * E.Δ * E.Λ < χ.eg 2 :=
  ⟨E.Λ_lt_eg₀, E.Λ_lt_eg₁, E.Λ_lt_eg₂⟩

end BoundaryEarlyOverX

structure BoundaryRegisterOverX {Θ : BoundaryParameterThresholds}
    {χ : BoundaryChainThresholds} (E : BoundaryEarlyOverX Θ χ) (V : ℝ) extends
    BoundaryRegisterOver E.toBoundaryEarlyOver V where
  T_le_V : E.T ≤ V
  Lmax_ge_bcf : (edgeReplacementScale E.Δ)⁻¹ ≤ Lmax
  Lmax_ge_σ : χ.σ⁻¹ ≤ Lmax
  Lmax_ge_Lc₁ : χ.Lc₁ E.β₂ E.Δ ≤ Lmax
  Lmax_ge_Lc₂ : χ.Lc₂ E.β₂ E.Δ ≤ Lmax
  Lmax_ge_buf : 4 * (10 + 2 * (2000000 * E.Δ) + E.Δ / 3) ≤ Lmax

def BoundaryMemberOutputX {Θ : BoundaryParameterThresholds}
    {χ : BoundaryChainThresholds} {K : ℕ} {A : ℝ → ℝ} {E : BoundaryEarlyOverX Θ χ}
    {V : ℝ} (S : BoundaryStandingSequence K A Θ.δStar) (n : ℕ)
    (R : BoundaryRegisterOverX E V) : Prop :=
  BoundaryMemberOutput S n R.toBoundaryRegisterOver ∧
    1140 * E.Δ ≤ 35 * ((n + 1 : ℕ) : ℝ)

section Values

variable {Θ : BoundaryParameterThresholds} {χ : BoundaryChainThresholds}
  (E : BoundaryEarlyOverX Θ χ)

def bdryLmaxX : ℝ :=
  max (max (edgeReplacementScale E.Δ)⁻¹ χ.σ⁻¹)
    (max (max (χ.Lc₁ E.β₂ E.Δ) (χ.Lc₂ E.β₂ E.Δ)) (4 * (10 + 2 * (2000000 * E.Δ) + E.Δ / 3)))

def BoundaryLateRequests.withX (Rq : BoundaryLateRequests) :
    BoundaryLateRequests :=
  { Rq with Lmax := fun V δ => max (Rq.Lmax V δ) (bdryLmaxX E) }

def BoundaryRegisterOverX.ofRegister {V : ℝ}
    (R : BoundaryRegisterOver E.toBoundaryEarlyOver V) (hTV : E.T ≤ V)
    (h : bdryLmaxX E ≤ R.Lmax) : BoundaryRegisterOverX E V where
  toBoundaryRegisterOver := R
  T_le_V := hTV
  Lmax_ge_bcf := ((le_max_left _ _).trans (le_max_left _ _)).trans h
  Lmax_ge_σ := ((le_max_right _ _).trans (le_max_left _ _)).trans h
  Lmax_ge_Lc₁ := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans h
  Lmax_ge_Lc₂ := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans h
  Lmax_ge_buf := ((le_max_right _ _).trans (le_max_right _ _)).trans h

end Values

namespace BoundaryRegisterOverX

variable {Θ : BoundaryParameterThresholds} {χ : BoundaryChainThresholds}
  {E : BoundaryEarlyOverX Θ χ} {V : ℝ} (R : BoundaryRegisterOverX E V)

theorem premises {m : ℕ} (hm : 1140 * E.Δ ≤ 35 * (m : ℝ)) :
    2 ≤ E.Δ ∧ 0 ≤ E.Λ ∧ E.μ ≤ 1 / 10 ^ 8 ∧ E.τ ≤ 1 / 10 ^ 8 ∧ E.σc ≤ 1 / 1000 ∧
      1140 * E.Δ ≤ 35 * (m : ℝ) ∧ 1000 * E.Δ ≤ E.T ∧ 0 ≤ E.σs ∧ E.σs ≤ 1 / 100 ∧
      E.b < 1 / 1000000 ∧ E.s < 1 / 1000000 ∧ E.β 2 < 1 / 1000000 ∧
      (edgeReplacementScale E.Δ)⁻¹ ≤ R.Lmax ∧ E.b ≤ edgeReplacementCutoff E.Δ ∧
      3 * E.b ≤ edgeReplacementScale E.Δ ∧ E.b * (2 * (20 * E.Δ + 1)) ≤ 1 ∧
      1000000 * E.Δ * E.Λ < 1 / 100000 ∧ E.μ * E.Δ < 1 / 10000 := by
  obtain ⟨hΔ, hΛ, hμ, hτ, hσs, hσs1, hb, hbH, hs, hLΛ⟩ :=
    register_given E.toBoundaryEarlyOver
  have hT : 1000 * E.Δ ≤ E.T := by
    have := E.T_ge_Δ
    linarith
  refine ⟨hΔ, hΛ, hμ, hτ, E.σc_le_milli, hm, hT, hσs, hσs1, hb, hs, ?_, R.Lmax_ge_bcf, E.b_le_η,
    E.three_b_le_σ, hbH, hLΛ, E.μΔ_lt⟩
  rw [E.β_two]
  exact E.β₂_lt6

include R in
theorem register_block :
    0 ≤ E.Λ ∧ 0 < E.Δ ∧ E.μ ≤ 1 / 100 ∧ E.τ ≤ 1 / 100 ∧ 100 * E.Δ * E.Λ ≤ 1 / 100 ∧ 0 ≤ V ∧
      0 < E.β 1 ∧ 0 < E.b ∧ E.e ≤ 1 / 10 ∧ 1 ≤ E.Δ ∧ 1000000 * E.Δ * E.Λ < 1 / 100000 := by
  obtain ⟨hΔ, hΛ, -, hτ, -, -, -, -, -, hLΛ⟩ :=
    register_given E.toBoundaryEarlyOver
  have hV : 0 ≤ V := E.T_pos.le.trans R.T_le_V
  exact ⟨hΛ, by linarith, by linarith [E.μ_le], by linarith, by linarith [E.Λ_c3], hV,
    E.β₁_pos, E.b_pos, by linarith [E.e_lt], by linarith, hLΛ⟩

theorem chi_block :
    0 ≤ E.Λ ∧ E.μ ≤ 1 / 100 ∧ E.τ ≤ 1 / 100 ∧ 1000000 * E.Δ * E.Λ < 1 / 100000 ∧
    4 * (10 + 2 * (2000000 * E.Δ) + E.Δ / 3) ≤ R.Lmax ∧ E.e < 1 / 40 ∧
    1600 * (1000000 * E.Δ) ≤ E.T ∧
    0 ≤ E.ε ∧ E.ε ≤ 1 ∧ 0 ≤ E.σc ∧ E.σc ≤ χ.θt ^ 2 / 1000 ∧ E.μ * E.Δ ≤ χ.θt / 100 ∧
    3 * χ.ν ≤ E.β 3 ∧ E.β 3 < 1 ∧
    3 * E.β 2 ≤ χ.σ ∧ E.β 2 ≤ χ.η₂ ∧ E.γ ≤ χ.γ₀ ∧ 0 < E.γc ∧ E.γc ≤ χ.γ₀ ∧ E.βc ≤ χ.ηc ∧
    E.b ≤ χ.η₁ E.β₂ E.Δ ∧ E.β 1 ≤ χ.η₁ E.β₂ E.Δ ∧ 0 < E.σs ∧
    E.σs ≤ χ.θt ^ 2 / 1000 ∧ E.vs ≤ χ.θt / 100 ∧ 0 < E.ζ ∧
    E.ζ ≤ χ.θt ^ 2 / 1000 ∧ E.εr ≤ χ.θt / 100 ∧ 20 * E.Λz ≤ E.T ∧ χ.σ⁻¹ ≤ R.Lmax ∧
    1000 * tcpGraphConst * E.Δ * E.Λ < χ.eg 0 ∧
    E.b ≤ χ.η₀₁ E.β₂ E.Δ ∧ E.s < 1 / 1000000 ∧ E.β 1 ≤ χ.η₀₁ E.β₂ E.Δ ∧
    χ.Lc₁ E.β₂ E.Δ ≤ R.Lmax ∧
    E.σc ≤ (χ.eg 1 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 ∧
    E.μ * E.Δ < χ.eg 1 / (20 * egpGraphConst) / 100 ∧
    E.σs ≤ (χ.eg 1 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 ∧
    E.vs < χ.eg 1 / (20 * egpGraphConst) / 100 ∧
    E.ζ ≤ (χ.eg 1 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 ∧
    E.ζ ≤ 1 / (1000 * (1000000 * E.Δ)) ∧
    E.εr < χ.eg 1 / (20 * egpGraphConst) / (100 * (1000000 * E.Δ)) ∧
    E.β 2 = E.β₂ ∧ E.β 1 ≤ χ.η₀₂ E.β₂ E.Δ ∧
    χ.Lc₂ E.β₂ E.Δ ≤ R.Lmax ∧ E.σs < χ.θs E.β₂ E.Δ ^ 2 / 10 ^ 6 ∧
    E.vs < χ.θs E.β₂ E.Δ / 100 ∧ E.ζ < χ.θs E.β₂ E.Δ ^ 2 / 10 ^ 6 ∧
    E.ζ < 1 / (100 * (1000000 * E.Δ)) ∧ E.εr < χ.θs E.β₂ E.Δ / (100 * (1000000 * E.Δ)) ∧
    0 ≤ E.εr := by
  obtain ⟨hΔ2, hΛ, -, hτ, -, -, -, -, hs, hLΛ⟩ :=
    register_given E.toBoundaryEarlyOver
  have hΔ := E.one_hundred_million_lt_delta
  have hεr := E.εr_pos
  have hεrcap := E.εr_lt_cap
  have hβ3 : E.β 3 < 1 := by
    have := threeSplittingExclusionThreshold_lt.{0, 0}
    linarith [E.β_three]
  have hζ : 0 < E.ζ := E.β₁_pos.trans E.β₁_lt_ζ
  have hζΔ : E.ζ < 1 / (100 * (1000000 * E.Δ)) := by
    have h : 1 / (1000 * (1000000 * E.Δ)) < 1 / (100 * (1000000 * E.Δ)) := by
      apply one_div_lt_one_div_of_lt (by positivity)
      nlinarith
    exact E.ζ_le_Δ.trans_lt h
  have hTΛz : 20 * E.Λz ≤ E.T := E.T_ge
  refine ⟨hΛ, by linarith [E.μ_le], by linarith, hLΛ, R.Lmax_ge_buf, E.e_lt, E.T_ge_Δ,
    E.ε_pos.le, by linarith [E.ε_lt], E.σc_pos.le, E.σc_le_θt, E.μΔ_le_θt, E.three_ν_le_β₃, hβ3,
    by rw [E.β_two]; exact E.three_β₂_le_σ, by rw [E.β_two]; exact E.β₂_le_η₂, E.γ_le_γ₀,
    E.γc_pos, E.γc_le_γ₀, E.βc_le_ηc, E.b_le_η₁, E.β₁_le_η₁, E.σs_pos, E.σs_le_θt, E.vs_le_θt,
    hζ, E.ζ_le_θt, (hεrcap.trans_le E.cap_le_θt).le, hTΛz, R.Lmax_ge_σ, E.Λ_lt_eg₀, E.b_le_η₀₁,
    hs, E.β₁_le_η₀₁, R.Lmax_ge_Lc₁, E.σc_le_eg, E.μΔ_lt_eg, E.σs_le_eg, E.vs_lt_eg, E.ζ_le_eg,
    E.ζ_le_Δ, hεrcap.trans_le E.cap_le_eg, E.β_two, E.β₁_le_η₀₂, R.Lmax_ge_Lc₂, E.σs_lt_θs,
    E.vs_lt_θs, E.ζ_lt_θs, hζΔ, hεrcap.trans_le E.cap_le_θs, hεr.le⟩

end BoundaryRegisterOverX

def BoundaryRegisterPremisesX {Θ : BoundaryParameterThresholds}
    {χ : BoundaryChainThresholds} (E : BoundaryEarlyOverX Θ χ) {V : ℝ}
    (R : BoundaryRegisterOverX E V) (m : ℕ) : Prop :=
  (2 ≤ E.Δ ∧ 0 ≤ E.Λ ∧ E.μ ≤ 1 / 10 ^ 8 ∧ E.τ ≤ 1 / 10 ^ 8 ∧ E.σc ≤ 1 / 1000 ∧
    1140 * E.Δ ≤ 35 * (m : ℝ) ∧ 1000 * E.Δ ≤ E.T ∧ 0 ≤ E.σs ∧ E.σs ≤ 1 / 100 ∧
    E.b < 1 / 1000000 ∧ E.s < 1 / 1000000 ∧ E.β 2 < 1 / 1000000 ∧
    (edgeReplacementScale E.Δ)⁻¹ ≤ R.Lmax ∧ E.b ≤ edgeReplacementCutoff E.Δ ∧
    3 * E.b ≤ edgeReplacementScale E.Δ ∧ E.b * (2 * (20 * E.Δ + 1)) ≤ 1 ∧
    1000000 * E.Δ * E.Λ < 1 / 100000 ∧ E.μ * E.Δ < 1 / 10000) ∧
  (0 ≤ E.Λ ∧ 0 < E.Δ ∧ E.μ ≤ 1 / 100 ∧ E.τ ≤ 1 / 100 ∧ 100 * E.Δ * E.Λ ≤ 1 / 100 ∧ 0 ≤ V ∧
    0 < E.β 1 ∧ 0 < E.b ∧ E.e ≤ 1 / 10 ∧ 1 ≤ E.Δ ∧ 1000000 * E.Δ * E.Λ < 1 / 100000) ∧
  (1000 * tcpGraphConst * E.Δ * E.Λ < χ.eg 0 ∧ 1000 * egpGraphConst * E.Δ * E.Λ < χ.eg 1 ∧
    1000 * sgpGraphBound * E.Δ * E.Λ < χ.eg 2) ∧
  (0 ≤ E.Λ ∧ E.μ ≤ 1 / 100 ∧ E.τ ≤ 1 / 100 ∧ 1000000 * E.Δ * E.Λ < 1 / 100000 ∧
    4 * (10 + 2 * (2000000 * E.Δ) + E.Δ / 3) ≤ R.Lmax ∧ E.e < 1 / 40 ∧
    1600 * (1000000 * E.Δ) ≤ E.T ∧
    0 ≤ E.ε ∧ E.ε ≤ 1 ∧ 0 ≤ E.σc ∧ E.σc ≤ χ.θt ^ 2 / 1000 ∧ E.μ * E.Δ ≤ χ.θt / 100 ∧
    3 * χ.ν ≤ E.β 3 ∧ E.β 3 < 1 ∧
    3 * E.β 2 ≤ χ.σ ∧ E.β 2 ≤ χ.η₂ ∧ E.γ ≤ χ.γ₀ ∧ 0 < E.γc ∧ E.γc ≤ χ.γ₀ ∧ E.βc ≤ χ.ηc ∧
    E.b ≤ χ.η₁ E.β₂ E.Δ ∧ E.β 1 ≤ χ.η₁ E.β₂ E.Δ ∧ 0 < E.σs ∧
    E.σs ≤ χ.θt ^ 2 / 1000 ∧ E.vs ≤ χ.θt / 100 ∧ 0 < E.ζ ∧
    E.ζ ≤ χ.θt ^ 2 / 1000 ∧ E.εr ≤ χ.θt / 100 ∧ 20 * E.Λz ≤ E.T ∧ χ.σ⁻¹ ≤ R.Lmax ∧
    1000 * tcpGraphConst * E.Δ * E.Λ < χ.eg 0 ∧
    E.b ≤ χ.η₀₁ E.β₂ E.Δ ∧ E.s < 1 / 1000000 ∧ E.β 1 ≤ χ.η₀₁ E.β₂ E.Δ ∧
    χ.Lc₁ E.β₂ E.Δ ≤ R.Lmax ∧
    E.σc ≤ (χ.eg 1 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 ∧
    E.μ * E.Δ < χ.eg 1 / (20 * egpGraphConst) / 100 ∧
    E.σs ≤ (χ.eg 1 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 ∧
    E.vs < χ.eg 1 / (20 * egpGraphConst) / 100 ∧
    E.ζ ≤ (χ.eg 1 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 ∧
    E.ζ ≤ 1 / (1000 * (1000000 * E.Δ)) ∧
    E.εr < χ.eg 1 / (20 * egpGraphConst) / (100 * (1000000 * E.Δ)) ∧
    E.β 2 = E.β₂ ∧ E.β 1 ≤ χ.η₀₂ E.β₂ E.Δ ∧
    χ.Lc₂ E.β₂ E.Δ ≤ R.Lmax ∧ E.σs < χ.θs E.β₂ E.Δ ^ 2 / 10 ^ 6 ∧
    E.vs < χ.θs E.β₂ E.Δ / 100 ∧ E.ζ < χ.θs E.β₂ E.Δ ^ 2 / 10 ^ 6 ∧
    E.ζ < 1 / (100 * (1000000 * E.Δ)) ∧ E.εr < χ.θs E.β₂ E.Δ / (100 * (1000000 * E.Δ)) ∧
    0 ≤ E.εr) ∧
  (E.ϑmin < 1 / 100 ∧ E.ϑmin ≤ χ.ϑ₀)

theorem BoundaryRegisterOverX.premises_with_register_bounds {Θ : BoundaryParameterThresholds}
    {χ : BoundaryChainThresholds} {E : BoundaryEarlyOverX Θ χ} {V : ℝ}
    (R : BoundaryRegisterOverX E V) {m : ℕ} (hm : 1140 * E.Δ ≤ 35 * (m : ℝ)) :
    BoundaryRegisterPremisesX E R m :=
  ⟨R.premises hm, R.register_block, E.stage_graph, R.chi_block,
    E.theta⟩

theorem BoundaryMemberOutputX.premises {Θ : BoundaryParameterThresholds}
    {χ : BoundaryChainThresholds} {K : ℕ} {A : ℝ → ℝ} {E : BoundaryEarlyOverX Θ χ}
    {V : ℝ} {S : BoundaryStandingSequence K A Θ.δStar} {n : ℕ}
    {R : BoundaryRegisterOverX E V} (h : BoundaryMemberOutputX S n R) :
    BoundaryRegisterPremisesX E R (n + 1) :=
  R.premises_with_register_bounds h.2

def chiRequests (χ : BoundaryChainThresholds) : LocalChartFamilyCollarScaleToleranceBounds where
  γ _ := χ.γ₀
  γc _ := χ.γ₀
  βc _ := χ.ηc
  β₂ _ := min (χ.σ / 3) χ.η₂
  Δ _ := 0
  σc _ := min (1 / 1000) (min (χ.θt ^ 2 / 1000) ((χ.eg 1 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8))
  ε _ := 1
  μ p := min (1 / (100000 * p.Δ))
    (min (χ.θt / (100 * p.Δ)) (χ.eg 1 / (20 * egpGraphConst) / (200 * p.Δ)))
  τ _ := 1
  s _ := 1
  b' _ := 1
  s' _ := 1
  Λ p := min (χ.eg 0 / (2000 * tcpGraphConst * p.Δ))
    (min (χ.eg 1 / (2000 * egpGraphConst * p.Δ)) (χ.eg 2 / (2000 * sgpGraphBound * p.Δ)))
  w _ := 1
  b p := min (edgeReplacementCutoff p.Δ)
    (min (edgeReplacementScale p.Δ / 3) (min (χ.η₁ p.β₂ p.Δ) (χ.η₀₁ p.β₂ p.Δ)))
  σs p := min (χ.θt ^ 2 / 1000)
    (min ((χ.eg 1 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8) (χ.θs p.β₂ p.Δ ^ 2 / (2 * 10 ^ 6)))
  vs p := min (χ.θt / 100) (min (χ.eg 1 / (20 * egpGraphConst) / 200) (χ.θs p.β₂ p.Δ / 200))
  ζ p := min (χ.θt ^ 2 / 1000) (min ((χ.eg 1 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8)
    (min (1 / (1000 * (1000000 * p.Δ))) (χ.θs p.β₂ p.Δ ^ 2 / (2 * 10 ^ 6))))
  β₁ p := min (χ.η₁ p.β₂ p.Δ) (min (χ.η₀₁ p.β₂ p.Δ) (χ.η₀₂ p.β₂ p.Δ))
  cap p := min (χ.θt / 100) (min (χ.eg 1 / (20 * egpGraphConst) / (100 * (1000000 * p.Δ)))
    (χ.θs p.β₂ p.Δ / (100 * (1000000 * p.Δ))))
  T _ := 0
  e _ := 1
  Lmax _ _ := 0
  γ_pos _ := χ.γ₀_pos
  γc_pos _ := χ.γ₀_pos
  βc_pos _ := χ.ηc_pos
  β₂_pos _ := lt_min (by linarith [χ.σ_pos]) χ.η₂_pos
  σc_pos _ := by
    have := χ.θt_pos
    have := χ.eg_pos 1
    have := edgeGraphBound_pos
    exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  ε_pos _ := one_pos
  μ_pos p := by
    have := p.Δ_gt6
    have := χ.θt_pos
    have := χ.eg_pos 1
    have := edgeGraphBound_pos
    have hΔ : 0 < p.Δ := by linarith
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  τ_pos _ := one_pos
  s_pos _ := one_pos
  b'_pos _ := one_pos
  s'_pos _ := one_pos
  Λ_pos p := by
    have := p.Δ_gt6
    have := χ.eg_pos 0
    have := χ.eg_pos 1
    have := χ.eg_pos 2
    have := edgeGraphBound_pos
    have := sgpGraphBound_pos
    have := one_le_tcpGraphConst
    have hΔ : 0 < p.Δ := by linarith
    have hC : 0 < tcpGraphConst := by linarith
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  w_pos _ := one_pos
  b_pos p := by
    have h6 := p.Δ_gt6
    obtain ⟨hσ, -, hη, -⟩ := constants_spec (Δ := p.Δ) (by linarith)
    exact lt_min hη (lt_min (by positivity) (lt_min (χ.η₁_pos _ _) (χ.η₀₁_pos _ _)))
  σs_pos p := by
    have := χ.θt_pos
    have := χ.eg_pos 1
    have := edgeGraphBound_pos
    have := χ.θs_pos p.β₂ p.Δ
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  vs_pos p := by
    have := χ.θt_pos
    have := χ.eg_pos 1
    have := edgeGraphBound_pos
    have := χ.θs_pos p.β₂ p.Δ
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  ζ_pos p := by
    have := p.Δ_gt6
    have := χ.θt_pos
    have := χ.eg_pos 1
    have := edgeGraphBound_pos
    have := χ.θs_pos p.β₂ p.Δ
    have hΔ : 0 < p.Δ := by linarith
    exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  β₁_pos p := lt_min (χ.η₁_pos _ _) (lt_min (χ.η₀₁_pos _ _) (χ.η₀₂_pos _ _))
  cap_pos p := by
    have := p.Δ_gt6
    have := χ.θt_pos
    have := χ.eg_pos 1
    have := edgeGraphBound_pos
    have := χ.θs_pos p.β₂ p.Δ
    have hΔ : 0 < p.Δ := by linarith
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  e_pos _ := one_pos

end DifferentialGeometry.Geometry.Collapse
