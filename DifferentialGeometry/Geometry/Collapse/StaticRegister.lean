module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.LeftRightNhds
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Topology

namespace DifferentialGeometry.Geometry.Collapse

def closedAdjustTolerance : ℝ := 1 / 1000

structure ClosedEarlyData where
  N : ℕ
  P : ℝ
  one_le_P : 1 ≤ P
  C : Fin 3 → ℝ
  C_pos : ∀ j, 0 < C j
  L₀ : ℝ
  one_le_L₀ : 1 ≤ L₀
  Ξ : Fin 3 → ℝ → ℝ
  Ξ_pos : ∀ j Γ, 0 < Γ → 0 < Ξ j Γ
  Ξ_tendsto : ∀ j, Tendsto (Ξ j) (𝓝[>] 0) (𝓝 0)

namespace ClosedEarlyData

variable (D : ClosedEarlyData)

def Ω : ℝ := max 1 (max (D.C 0) (max (D.C 1) (D.C 2)))

def bcut : ℝ := 10000 * ((D.N : ℝ) + 1) ^ 2 * D.P ^ 4

def κ : ℝ := 1 / (1000 * ((D.N : ℝ) + 1) * D.P ^ 2)

def α (c : ℝ) : ℝ := min (c / (16 * (1 + D.bcut) * (1 + D.L₀))) (1 / (16 * (1 + D.L₀)))

theorem one_le_Ω : 1 ≤ D.Ω := le_max_left _ _

theorem Ω_pos : 0 < D.Ω := zero_lt_one.trans_le D.one_le_Ω

theorem P_pos : 0 < D.P := zero_lt_one.trans_le D.one_le_P

theorem bcut_pos : 0 < D.bcut := by
  have := D.P_pos
  unfold bcut
  positivity

theorem κ_pos : 0 < D.κ := by
  have := D.P_pos
  unfold κ
  positivity

theorem α_pos {c : ℝ} (hc : 0 < c) : 0 < D.α c := by
  have := D.bcut_pos
  have := D.one_le_L₀
  unfold α
  exact lt_min (by positivity) (by positivity)

end ClosedEarlyData

def stageT (α Sig : ℝ) : ℝ := min (3 * Sig / 10) (min α 1)

theorem stageT_pos {α Sig : ℝ} (hα : 0 < α) (hSig : 0 < Sig) : 0 < stageT α Sig :=
  lt_min (by positivity) (lt_min hα one_pos)

def closedC₃Bound (D : ClosedEarlyData) : ℝ :=
  min (min closedAdjustTolerance (min (1 / 1000) (1 / 512)))
    (min (1 / 10 ^ 5) (1 / (10 ^ 5 * (D.P + 1))))

def closedNextTargetBound (D : ClosedEarlyData) (c Sig : ℝ) : ℝ :=
  min c (min (stageT (D.α c) Sig) (min (4 * D.κ / 5) (min (1 / 1000) (1 / 512))))

def closedAccuracyBound (D : ClosedEarlyData) (c : ℝ) : ℝ :=
  min (1 / 10) (min (D.α c) (1 / (1000 * (D.Ω + 1))))

def closedSigmaBound (D : ClosedEarlyData) (j : Fin 3) (Γ : ℝ) : ℝ :=
  min (1 / 2) (min (D.Ξ j Γ / 10000) (min (Γ / 200) (Γ ^ 3 / (100 * D.C j))))

def closedErrorBound (D : ClosedEarlyData) (Γ Sig : ℝ) : ℝ :=
  min (1 / 100) (min (Γ * Sig / 100) (min (Sig / 1000) (1 / (200 * D.Ω))))

structure ClosedStage (D : ClosedEarlyData) where
  c : Fin 3 → ℝ
  Γ : Fin 3 → ℝ
  Sig : Fin 3 → ℝ
  e : Fin 3 → ℝ
  c_pos : ∀ j, 0 < c j
  c₃_lt : c 2 < closedC₃Bound D
  c₂_le : c 1 ≤ closedNextTargetBound D (c 2) (Sig 2)
  c₁_le : c 0 ≤ closedNextTargetBound D (c 1) (Sig 1)
  Γ_pos : ∀ j, 0 < Γ j
  Γ_le : ∀ j, Γ j ≤ c j / 16
  Ξ_lt : ∀ j, D.Ξ j (Γ j) < closedAccuracyBound D (c j)
  Sig_pos : ∀ j, 0 < Sig j
  Sig_lt : ∀ j, Sig j < closedSigmaBound D j (Γ j)
  e_pos : ∀ j, 0 < e j
  e_lt : ∀ j, e j < closedErrorBound D (Γ j) (Sig j)

structure ClosedCircleRequests where
  θs : ℝ
  θe : ℝ
  θ₂ : ℝ
  γ : ℝ
  E : ℝ
  δ : ℝ

structure ClosedExclusions where
  β₃ : ℝ
  β₂ : ℝ
  Δ : ℝ

structure ClosedErrors where
  qe : ℝ
  ve : ℝ
  e₀ : ℝ
  ε₀ : ℝ
  τ : ℝ
  μ : ℝ
  b' : ℝ
  s' : ℝ
  s : ℝ

structure ClosedScales where
  Λ : ℝ
  w : ℝ

structure ClosedSplittings where
  b : ℝ
  β₁ : ℝ
  T₀ : ℝ
  V : ℝ

structure ClosedThresholds (D : ClosedEarlyData) where
  Nb : ClosedStage D → ℝ
  Nb_nonneg : ∀ st, 0 ≤ Nb st
  cw : ClosedStage D → ℝ
  cw_nonneg : ∀ st, 0 ≤ cw st
  circleUp : ClosedStage D → ℝ → ℝ → ℝ → ℝ
  circleUp_pos : ∀ st θs θe θ₂, 0 < circleUp st θs θe θ₂
  beta3UpperBound : ℝ
  beta3UpperBound_pos : 0 < beta3UpperBound
  β₂Up : ClosedStage D → ClosedCircleRequests → ℝ → ℝ
  β₂Up_pos : ∀ st ci β₃, 0 < β₂Up st ci β₃
  ΔLow : ClosedStage D → ClosedCircleRequests → ℝ → ℝ → ℝ
  errorsUp : ClosedStage D → ClosedCircleRequests → ClosedExclusions → ℝ
  errorsUp_pos : ∀ st ci ex, 0 < errorsUp st ci ex
  sectionUp : ClosedStage D → ClosedCircleRequests → ClosedExclusions → ℝ
  sectionUp_pos : ∀ st ci ex, 0 < sectionUp st ci ex
  borderParameterBound : ClosedStage D → ClosedCircleRequests → ClosedExclusions → ℝ
  borderParameterBound_pos : ∀ st ci ex, 0 < borderParameterBound st ci ex
  endpointUp : ClosedStage D → ClosedCircleRequests → ClosedExclusions → ℝ
  endpointUp_pos : ∀ st ci ex, 0 < endpointUp st ci ex
  σcol : ℝ
  σcol_pos : 0 < σcol
  σcol_lt_one : σcol < 1
  I₁ : ℝ
  I₁_pos : 0 < I₁
  scaleUp : ClosedStage D → ClosedCircleRequests → ClosedExclusions → ClosedErrors → ℝ
  scaleUp_pos : ∀ st ci ex er, 0 < scaleUp st ci ex er
  wUp : ClosedStage D → ClosedCircleRequests → ClosedExclusions → ClosedErrors → ℝ → ℝ
  wUp_pos : ∀ st ci ex er Λ, 0 < wUp st ci ex er Λ
  splitUp : ClosedStage D → ClosedCircleRequests → ClosedExclusions → ClosedErrors →
    ClosedScales → ℝ
  splitUp_pos : ∀ st ci ex er sc, 0 < splitUp st ci ex er sc
  β₁Up : ClosedStage D → ClosedCircleRequests → ClosedExclusions → ClosedErrors →
    ClosedScales → ℝ → ℝ
  β₁Up_pos : ∀ st ci ex er sc b, 0 < β₁Up st ci ex er sc b
  T₀Low : ClosedStage D → ClosedCircleRequests → ClosedExclusions → ClosedErrors →
    ClosedScales → ℝ → ℝ → ℝ
  splittingUpperScale : ClosedStage D → ClosedCircleRequests → ClosedExclusions → ClosedErrors →
    ClosedScales → ℝ → ℝ → ℝ → ℝ
  T₀_le_splittingUpperScale : ∀ st ci ex er sc b β₁ T₀, T₀ ≤ splittingUpperScale st ci ex er sc b β₁ T₀
  tailLow : ClosedStage D → ClosedCircleRequests → ClosedExclusions → ClosedErrors →
    ClosedScales → ClosedSplittings → ℕ
  H : ℕ → ℝ
  H_tendsto : Tendsto H atTop atTop

def closedScaleConstant (D : ClosedEarlyData) (T : ClosedThresholds D) (st : ClosedStage D) : ℝ :=
  100 * (D.L₀ + 1) * (1 + D.bcut + T.Nb st * T.cw st / st.Sig 0)

def closedLongLength (ex : ClosedExclusions) : ℝ := 10 ^ 6 * ex.Δ

def closedShortLength (ex : ClosedExclusions) : ℝ := 10 ^ 5 * ex.Δ

def closedWPrime (sc : ClosedScales) : ℝ := sc.w / (2 * (1 + 2 * sc.Λ⁻¹) ^ 3)

def closedVStar {D : ClosedEarlyData} (T : ClosedThresholds D) (sc : ClosedScales) : ℝ :=
  closedWPrime sc / (24 * T.I₁)

def closedAnalyticBound (K : ℕ) (A' : ℝ → ℝ → ℝ) (sc : ClosedScales) (R : ℝ) : ℝ :=
  2 ^ (K + 2) * A' (2 * R + 2) (closedWPrime sc)

structure ClosedLater (D : ClosedEarlyData) (T : ClosedThresholds D) (st : ClosedStage D) where
  circle : ClosedCircleRequests
  excl : ClosedExclusions
  err : ClosedErrors
  scale : ClosedScales
  split : ClosedSplittings
  tail : ℕ
  edpβ : ℝ
  edpH : ℝ
  θs_pos : 0 < circle.θs
  θs_lt : circle.θs < st.e 2 / (10 * D.C 2)
  θe_pos : 0 < circle.θe
  θe_lt : circle.θe < min (st.e 1 / (10 * D.C 1)) (1 / 100)
  θ₂_pos : 0 < circle.θ₂
  θ₂_lt : circle.θ₂ < st.e 0 / (100 * D.C 0 ^ 2)
  γ_pos : 0 < circle.γ
  γ_lt : circle.γ < min (circle.θ₂ ^ 2 / 10 ^ 12) (T.circleUp st circle.θs circle.θe circle.θ₂)
  E_pos : 0 < circle.E
  E_lt : circle.E < min (circle.θ₂ ^ 2 / 10 ^ 8) (T.circleUp st circle.θs circle.θe circle.θ₂)
  δ_pos : 0 < circle.δ
  δ_lt : circle.δ < min (circle.θ₂ ^ 2 / 10 ^ 8) (T.circleUp st circle.θs circle.θe circle.θ₂)
  β₃_pos : 0 < excl.β₃
  β₃_lt : excl.β₃ < T.beta3UpperBound
  β₂_pos : 0 < excl.β₂
  β₂_lt : excl.β₂ < min (T.β₂Up st circle excl.β₃) (1 / 10 ^ 6)
  Δ_gt : max (10 ^ 6) (max (100 / excl.β₂) (T.ΔLow st circle excl.β₃ excl.β₂)) < excl.Δ
  qe_pos : 0 < err.qe
  qe_lt : err.qe < min (min (circle.θe ^ 2 / 10 ^ 8) (1 / (1000 * closedLongLength excl)))
    (T.errorsUp st circle excl)
  ve_pos : 0 < err.ve
  ve_lt : err.ve < min (circle.θe / 100) (T.errorsUp st circle excl)
  e₀_pos : 0 < err.e₀
  e₀_lt : err.e₀ < min (1 / 1000) (T.errorsUp st circle excl)
  ε₀_pos : 0 < err.ε₀
  ε₀_lt : err.ε₀ < min (1 / 100) (T.errorsUp st circle excl)
  τ_pos : 0 < err.τ
  τ_lt : err.τ < min (1 / 10 ^ 8) (T.sectionUp st circle excl)
  τ_Δ : 4 * err.τ * excl.Δ < excl.β₂
  μ_pos : 0 < err.μ
  μ_lt : err.μ < min (1 / 10 ^ 8) (T.sectionUp st circle excl)
  b'_pos : 0 < err.b'
  b'_lt : err.b' < min (T.borderParameterBound st circle excl) (1 / 10 ^ 8)
  s'_pos : 0 < err.s'
  s'_lt : err.s' < min (T.borderParameterBound st circle excl) (1 / 10 ^ 8)
  s_pos : 0 < err.s
  s_lt : err.s < min (1 / 10 ^ 5 * min err.b' err.s') (T.endpointUp st circle excl)
  Λ_pos : 0 < scale.Λ
  Λ_lt : scale.Λ < T.scaleUp st circle excl err
  regScale_L : closedLongLength excl * scale.Λ < 1 / 10 ^ 5
  regScale_delta : 100 * excl.Δ * scale.Λ < 1 / 10 ^ 8
  regScale_Cρ : closedScaleConstant D T st * excl.Δ * scale.Λ < 1 / 10 ^ 6
  regScale_e : excl.Δ * scale.Λ < st.e 0 / (1000 * D.C 0)
  regScale_two : 100 * (2 * 10 ^ 6) * excl.Δ * scale.Λ < 1
  scale_lt_errorBound_div_exclusionScale_sq : scale.Λ < err.s' / (10 ^ 8 * excl.Δ ^ 2)
  w_pos : 0 < scale.w
  w_lt : scale.w < min (T.wUp st circle excl err scale.Λ) Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume
  b_pos : 0 < split.b
  b_lt : split.b < min (T.splitUp st circle excl err scale) (1 / 10 ^ 6)
  β₁_pos : 0 < split.β₁
  β₁_lt : split.β₁ < min (T.β₁Up st circle excl err scale split.b) excl.β₂
  T₀_ge : max (1600 * closedLongLength excl) (T.T₀Low st circle excl err scale split.b split.β₁)
    ≤ split.T₀
  V_eq : split.V = T.splittingUpperScale st circle excl err scale split.b split.β₁ split.T₀
  tail_ge : T.tailLow st circle excl err scale split ≤ tail
  H_gt : ∀ α, tail ≤ α → 400 * split.V < T.H α
  edpβ_pos : 0 < edpβ
  edpβ_lt : edpβ < 1 / 1000
  edpH_pos : 0 < edpH
  edpH_lt : edpH < 1 / 1000

structure ClosedRegister (D : ClosedEarlyData) (T : ClosedThresholds D) where
  stage : ClosedStage D
  later : ClosedLater D T stage

theorem closedC₃Bound_pos (D : ClosedEarlyData) : 0 < closedC₃Bound D := by
  have := D.P_pos
  unfold closedC₃Bound closedAdjustTolerance
  exact lt_min (lt_min (by norm_num) (lt_min (by norm_num) (by norm_num)))
    (lt_min (by norm_num) (by positivity))

theorem closedNextTargetBound_pos (D : ClosedEarlyData) {c Sig : ℝ} (hc : 0 < c)
    (hSig : 0 < Sig) : 0 < closedNextTargetBound D c Sig := by
  have := D.κ_pos
  exact lt_min hc (lt_min (stageT_pos (D.α_pos hc) hSig)
    (lt_min (by positivity) (lt_min (by norm_num) (by norm_num))))

theorem closedAccuracyBound_pos (D : ClosedEarlyData) {c : ℝ} (hc : 0 < c) :
    0 < closedAccuracyBound D c := by
  have := D.Ω_pos
  exact lt_min (by norm_num) (lt_min (D.α_pos hc) (by positivity))

theorem closedSigmaBound_pos (D : ClosedEarlyData) (j : Fin 3) {Γ : ℝ} (hΓ : 0 < Γ) :
    0 < closedSigmaBound D j Γ := by
  have := D.Ξ_pos j Γ hΓ
  have := D.C_pos j
  exact lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))

theorem closedErrorBound_pos (D : ClosedEarlyData) {Γ Sig : ℝ} (hΓ : 0 < Γ) (hSig : 0 < Sig) :
    0 < closedErrorBound D Γ Sig := by
  have := D.Ω_pos
  exact lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))

theorem exists_closed_stage_step (D : ClosedEarlyData) (j : Fin 3) {c : ℝ} (hc : 0 < c) :
    ∃ Γ Sig e : ℝ, 0 < Γ ∧ Γ ≤ c / 16 ∧ D.Ξ j Γ < closedAccuracyBound D c ∧
      0 < Sig ∧ Sig < closedSigmaBound D j Γ ∧ 0 < e ∧ e < closedErrorBound D Γ Sig := by
  have hev : ∀ᶠ Γ in 𝓝[>] (0 : ℝ), D.Ξ j Γ < closedAccuracyBound D c ∧ Γ ∈ Ioo 0 (c / 16) :=
    ((D.Ξ_tendsto j).eventually (gt_mem_nhds (closedAccuracyBound_pos D hc))).and
      (Ioo_mem_nhdsGT (by positivity))
  obtain ⟨Γ, hΞ, hΓ⟩ := hev.exists
  obtain ⟨Sig, hSig, hSigl⟩ := exists_between (closedSigmaBound_pos D j hΓ.1)
  obtain ⟨e, he, hel⟩ := exists_between (closedErrorBound_pos D hΓ.1 hSig)
  exact ⟨Γ, Sig, e, hΓ.1, hΓ.2.le, hΞ, hSig, hSigl, he, hel⟩

theorem exists_closedStage (D : ClosedEarlyData) : Nonempty (ClosedStage D) := by
  obtain ⟨c₃, hc₃, hc₃l⟩ := exists_between (closedC₃Bound_pos D)
  obtain ⟨Γ₃, S₃, e₃, hΓ₃, hΓ₃c, hΞ₃, hS₃, hS₃l, he₃, he₃l⟩ := exists_closed_stage_step D 2 hc₃
  have hc₂ := closedNextTargetBound_pos D hc₃ hS₃
  obtain ⟨Γ₂, S₂, e₂, hΓ₂, hΓ₂c, hΞ₂, hS₂, hS₂l, he₂, he₂l⟩ := exists_closed_stage_step D 1 hc₂
  have hc₁ := closedNextTargetBound_pos D hc₂ hS₂
  obtain ⟨Γ₁, S₁, e₁, hΓ₁, hΓ₁c, hΞ₁, hS₁, hS₁l, he₁, he₁l⟩ := exists_closed_stage_step D 0 hc₁
  refine ⟨{
    c := ![closedNextTargetBound D (closedNextTargetBound D c₃ S₃) S₂,
      closedNextTargetBound D c₃ S₃, c₃]
    Γ := ![Γ₁, Γ₂, Γ₃]
    Sig := ![S₁, S₂, S₃]
    e := ![e₁, e₂, e₃]
    c_pos := ?_, c₃_lt := hc₃l, c₂_le := le_rfl, c₁_le := le_rfl
    Γ_pos := ?_, Γ_le := ?_, Ξ_lt := ?_, Sig_pos := ?_, Sig_lt := ?_, e_pos := ?_, e_lt := ?_ }⟩
  all_goals intro j; fin_cases j <;> simpa

private theorem exists_gt_max (a : ℝ) : ∃ x, a < x := ⟨a + 1, lt_add_one a⟩

theorem exists_closedLater (D : ClosedEarlyData) (T : ClosedThresholds D) (st : ClosedStage D) :
    Nonempty (ClosedLater D T st) := by
  have hC := D.C_pos
  have he := st.e_pos
  obtain ⟨θs, hθs, hθsl⟩ := exists_between (show 0 < st.e 2 / (10 * D.C 2) by
    have := hC 2; have := he 2; positivity)
  obtain ⟨θe, hθe, hθel⟩ := exists_between (show 0 < min (st.e 1 / (10 * D.C 1)) (1 / 100) by
    have := hC 1; have := he 1; exact lt_min (by positivity) (by norm_num))
  obtain ⟨θ₂, hθ₂, hθ₂l⟩ := exists_between (show 0 < st.e 0 / (100 * D.C 0 ^ 2) by
    have := hC 0; have := he 0; positivity)
  have hcu := T.circleUp_pos st θs θe θ₂
  obtain ⟨γ, hγ, hγl⟩ := exists_between (lt_min (show 0 < θ₂ ^ 2 / 10 ^ 12 by positivity) hcu)
  obtain ⟨E, hE, hEl⟩ := exists_between (lt_min (show 0 < θ₂ ^ 2 / 10 ^ 8 by positivity) hcu)
  obtain ⟨δ, hδ, hδl⟩ := exists_between (lt_min (show 0 < θ₂ ^ 2 / 10 ^ 8 by positivity) hcu)
  let ci : ClosedCircleRequests := ⟨θs, θe, θ₂, γ, E, δ⟩
  obtain ⟨β₃, hβ₃, hβ₃l⟩ := exists_between T.beta3UpperBound_pos
  obtain ⟨β₂, hβ₂, hβ₂l⟩ := exists_between
    (lt_min (T.β₂Up_pos st ci β₃) (show (0 : ℝ) < 1 / 10 ^ 6 by norm_num))
  obtain ⟨Δ, hΔ⟩ := exists_gt_max (max (10 ^ 6) (max (100 / β₂) (T.ΔLow st ci β₃ β₂)))
  have hΔpos : 0 < Δ := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hΔ.le)
  let ex : ClosedExclusions := ⟨β₃, β₂, Δ⟩
  have heu := T.errorsUp_pos st ci ex
  have hsu := T.sectionUp_pos st ci ex
  have hLpos : 0 < closedLongLength ex := by unfold closedLongLength; positivity
  obtain ⟨qe, hqe, hqel⟩ := exists_between
    (lt_min (lt_min (show 0 < θe ^ 2 / 10 ^ 8 by positivity)
      (show 0 < 1 / (1000 * closedLongLength ex) by positivity)) heu)
  obtain ⟨ve, hve, hvel⟩ := exists_between (lt_min (show 0 < θe / 100 by positivity) heu)
  obtain ⟨e₀, he₀, he₀l⟩ := exists_between (lt_min (show (0 : ℝ) < 1 / 1000 by norm_num) heu)
  obtain ⟨ε₀, hε₀, hε₀l⟩ := exists_between (lt_min (show (0 : ℝ) < 1 / 100 by norm_num) heu)
  obtain ⟨τ, hτ, hτl⟩ := exists_between
    (lt_min (lt_min (show (0 : ℝ) < 1 / 10 ^ 8 by norm_num) hsu)
      (show 0 < β₂ / (4 * Δ) by positivity))
  obtain ⟨μ, hμ, hμl⟩ := exists_between (lt_min (show (0 : ℝ) < 1 / 10 ^ 8 by norm_num) hsu)
  have hW := T.borderParameterBound_pos st ci ex
  obtain ⟨b', hb', hb'l⟩ := exists_between (lt_min hW (show (0 : ℝ) < 1 / 10 ^ 8 by norm_num))
  obtain ⟨s', hs', hs'l⟩ := exists_between (lt_min hW (show (0 : ℝ) < 1 / 10 ^ 8 by norm_num))
  obtain ⟨s, hs, hsl⟩ := exists_between
    (lt_min (show 0 < 1 / 10 ^ 5 * min b' s' by have := lt_min hb' hs'; positivity)
      (T.endpointUp_pos st ci ex))
  let er : ClosedErrors := ⟨qe, ve, e₀, ε₀, τ, μ, b', s', s⟩
  set Cρ := closedScaleConstant D T st with hCρ
  have hCρpos : 0 < Cρ := by
    have := D.bcut_pos
    have := D.one_le_L₀
    have := T.Nb_nonneg st
    have := T.cw_nonneg st
    have := st.Sig_pos 0
    rw [hCρ]
    unfold closedScaleConstant
    positivity
  obtain ⟨Λ, hΛ, hΛl⟩ := exists_between (show 0 < min (T.scaleUp st ci ex er)
      (min (1 / 10 ^ 5 / closedLongLength ex) (min (1 / 10 ^ 8 / (100 * Δ))
        (min (1 / 10 ^ 6 / (Cρ * Δ)) (min (st.e 0 / (1000 * D.C 0) / Δ)
          (min (1 / (100 * (2 * 10 ^ 6) * Δ)) (s' / (10 ^ 8 * Δ ^ 2))))))) by
    have := hC 0; have := he 0
    exact lt_min (T.scaleUp_pos st ci ex er) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))))
  simp only [lt_min_iff] at hΛl
  obtain ⟨hΛ1, hΛ2, hΛ3, hΛ4, hΛ5, hΛ6, hΛ7⟩ := hΛl
  obtain ⟨w, hw, hwl⟩ := exists_between (lt_min (T.wUp_pos st ci ex er Λ)
    (show 0 < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume by unfold Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume; positivity))
  let sc : ClosedScales := ⟨Λ, w⟩
  obtain ⟨b, hb, hbl⟩ := exists_between
    (lt_min (T.splitUp_pos st ci ex er sc) (show (0 : ℝ) < 1 / 10 ^ 6 by norm_num))
  obtain ⟨β₁, hβ₁, hβ₁l⟩ := exists_between (lt_min (T.β₁Up_pos st ci ex er sc b) hβ₂)
  let T₀ := max (1600 * closedLongLength ex) (T.T₀Low st ci ex er sc b β₁)
  let sp : ClosedSplittings := ⟨b, β₁, T₀, T.splittingUpperScale st ci ex er sc b β₁ T₀⟩
  obtain ⟨α₀, hα₀⟩ := (tendsto_atTop.mp T.H_tendsto (400 * sp.V + 1)).exists_forall_of_atTop
  refine ⟨{
    circle := ci, excl := ex, err := er, scale := sc, split := sp
    tail := max (T.tailLow st ci ex er sc sp) α₀
    edpβ := 1 / 2000, edpH := 1 / 2000
    θs_pos := hθs, θs_lt := hθsl, θe_pos := hθe, θe_lt := hθel, θ₂_pos := hθ₂, θ₂_lt := hθ₂l
    γ_pos := hγ, γ_lt := hγl, E_pos := hE, E_lt := hEl, δ_pos := hδ, δ_lt := hδl
    β₃_pos := hβ₃, β₃_lt := hβ₃l, β₂_pos := hβ₂, β₂_lt := hβ₂l, Δ_gt := hΔ
    qe_pos := hqe, qe_lt := hqel, ve_pos := hve, ve_lt := hvel, e₀_pos := he₀, e₀_lt := he₀l
    ε₀_pos := hε₀, ε₀_lt := hε₀l, τ_pos := hτ, τ_lt := (lt_min_iff.mp hτl).1
    τ_Δ := ?_, μ_pos := hμ, μ_lt := hμl, b'_pos := hb', b'_lt := hb'l
    s'_pos := hs', s'_lt := hs'l, s_pos := hs, s_lt := hsl
    Λ_pos := hΛ, Λ_lt := hΛ1, regScale_L := ?_, regScale_delta := ?_, regScale_Cρ := ?_
    regScale_e := ?_, regScale_two := ?_, scale_lt_errorBound_div_exclusionScale_sq := hΛ7
    w_pos := hw, w_lt := hwl, b_pos := hb, b_lt := hbl, β₁_pos := hβ₁, β₁_lt := hβ₁l
    T₀_ge := le_rfl, V_eq := rfl, tail_ge := le_max_left _ _
    H_gt := ?_
    edpβ_pos := by norm_num, edpβ_lt := by norm_num
    edpH_pos := by norm_num, edpH_lt := by norm_num }⟩
  · have h := (lt_div_iff₀ (show 0 < 4 * Δ by positivity)).mp (lt_min_iff.mp hτl).2
    change 4 * τ * Δ < β₂
    calc 4 * τ * Δ = τ * (4 * Δ) := by ring
      _ < β₂ := h
  · have h := (lt_div_iff₀ hLpos).mp hΛ2
    change closedLongLength ex * Λ < 1 / 10 ^ 5
    rwa [mul_comm]
  · have h := (lt_div_iff₀ (show 0 < 100 * Δ by positivity)).mp hΛ3
    change 100 * Δ * Λ < 1 / 10 ^ 8
    rwa [mul_comm]
  · have h := (lt_div_iff₀ (show 0 < Cρ * Δ by positivity)).mp hΛ4
    change Cρ * Δ * Λ < 1 / 10 ^ 6
    rwa [mul_comm]
  · have h := (lt_div_iff₀ hΔpos).mp hΛ5
    change Δ * Λ < st.e 0 / (1000 * D.C 0)
    rwa [mul_comm]
  · have h := (lt_div_iff₀ (show 0 < 100 * (2 * 10 ^ 6) * Δ by positivity)).mp hΛ6
    change 100 * (2 * 10 ^ 6) * Δ * Λ < 1
    rwa [mul_comm]
  · intro α hα
    have := hα₀ α ((le_max_right _ _).trans hα)
    linarith

theorem exists_closedRegister (D : ClosedEarlyData) (T : ClosedThresholds D) :
    Nonempty (ClosedRegister D T) := by
  obtain ⟨st⟩ := exists_closedStage D
  obtain ⟨la⟩ := exists_closedLater D T st
  exact ⟨⟨st, la⟩⟩

theorem ClosedStage.c₃_lt_audit {D : ClosedEarlyData} (st : ClosedStage D) : st.c 2 < 1 / 10 ^ 5 :=
  st.c₃_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))

theorem ClosedStage.c₃_lt_adjust {D : ClosedEarlyData} (st : ClosedStage D) :
    st.c 2 < closedAdjustTolerance :=
  st.c₃_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))

theorem ClosedStage.Sig_lt_accuracy {D : ClosedEarlyData} (st : ClosedStage D) (j : Fin 3) :
    st.Sig j < D.Ξ j (st.Γ j) / 10000 :=
  (st.Sig_lt j).trans_le ((min_le_right _ _).trans (min_le_left _ _))

namespace ClosedLater

variable {D : ClosedEarlyData} {T : ClosedThresholds D} {st : ClosedStage D}

theorem Δ_pos (la : ClosedLater D T st) : 0 < la.excl.Δ :=
  lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans la.Δ_gt.le)

theorem hundred_lt_Δ (la : ClosedLater D T st) : 100 < la.excl.Δ :=
  lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans la.Δ_gt.le)

theorem hundred_div_β₂_lt_Δ (la : ClosedLater D T st) : 100 / la.excl.β₂ < la.excl.Δ :=
  ((le_max_left _ _).trans (le_max_right _ _)).trans_lt la.Δ_gt

theorem θe_lt_hundredth (la : ClosedLater D T st) : la.circle.θe < 1 / 100 :=
  la.θe_lt.trans_le (min_le_right _ _)

theorem β₂_lt_audit (la : ClosedLater D T st) : la.excl.β₂ < 1 / 10 ^ 6 :=
  la.β₂_lt.trans_le (min_le_right _ _)

theorem b_lt_audit (la : ClosedLater D T st) : la.split.b < 1 / 10 ^ 6 :=
  la.b_lt.trans_le (min_le_right _ _)

theorem s_lt_audit (la : ClosedLater D T st) : la.err.s < 1 / 10 ^ 6 := by
  have h1 := la.s_lt.trans_le (min_le_left _ _)
  have h2 : min la.err.b' la.err.s' < 1 / 10 ^ 8 :=
    (min_le_left _ _).trans_lt (la.b'_lt.trans_le (min_le_right _ _))
  have h3 : 0 ≤ min la.err.b' la.err.s' := (lt_min la.b'_pos la.s'_pos).le
  nlinarith

theorem edgeError_lt (la : ClosedLater D T st) :
    5 * la.excl.β₂ + la.split.b + la.err.s < 7 / 10 ^ 6 := by
  have := la.β₂_lt_audit
  have := la.b_lt_audit
  have := la.s_lt_audit
  linarith

theorem edgeError_lt_obstruction (la : ClosedLater D T st) :
    5 * la.excl.β₂ + la.split.b + la.err.s < 1 / 1000 :=
  la.edgeError_lt.trans (by norm_num)

theorem β₁_lt_β₂ (la : ClosedLater D T st) : la.split.β₁ < la.excl.β₂ :=
  la.β₁_lt.trans_le (min_le_right _ _)

theorem longLength_le_T₀ (la : ClosedLater D T st) :
    1600 * closedLongLength la.excl ≤ la.split.T₀ :=
  (le_max_left _ _).trans la.T₀_ge

theorem T₀_le_V (la : ClosedLater D T st) : la.split.T₀ ≤ la.split.V := by
  rw [la.V_eq]
  exact T.T₀_le_splittingUpperScale _ _ _ _ _ _ _ _

theorem w_lt_volume (la : ClosedLater D T st) : la.scale.w < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume :=
  la.w_lt.trans_le (min_le_right _ _)

theorem wPrime_pos (la : ClosedLater D T st) : 0 < closedWPrime la.scale := by
  have := la.w_pos
  have := la.Λ_pos
  unfold closedWPrime
  positivity

theorem wPrime_lt_w (la : ClosedLater D T st) : closedWPrime la.scale < la.scale.w := by
  have hw := la.w_pos
  have hΛ := la.Λ_pos
  have hd : 1 < 2 * (1 + 2 * la.scale.Λ⁻¹) ^ 3 := by
    have : 1 ≤ (1 + 2 * la.scale.Λ⁻¹) ^ 3 := one_le_pow₀ (by have := inv_pos.mpr hΛ; linarith)
    linarith
  unfold closedWPrime
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

theorem vStar_pos (la : ClosedLater D T st) : 0 < closedVStar T la.scale := by
  have := la.wPrime_pos
  have := T.I₁_pos
  unfold closedVStar
  positivity

end ClosedLater

theorem exists_closedRegister_edgeError_lt (D : ClosedEarlyData) (T : ClosedThresholds D) :
    ∃ R : ClosedRegister D T,
      5 * R.later.excl.β₂ + R.later.split.b + R.later.err.s < 7 / 10 ^ 6 ∧
        5 * R.later.excl.β₂ + R.later.split.b + R.later.err.s < 1 / 1000 := by
  obtain ⟨R⟩ := exists_closedRegister D T
  exact ⟨R, R.later.edgeError_lt, R.later.edgeError_lt_obstruction⟩

end DifferentialGeometry.Geometry.Collapse
