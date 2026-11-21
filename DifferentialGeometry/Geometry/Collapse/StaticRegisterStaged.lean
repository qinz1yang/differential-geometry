module

public import DifferentialGeometry.Geometry.Collapse.ClosedStaticRegisterConstruction
public import DifferentialGeometry.Geometry.Collapse.ThresholdCapBounds

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

universe u

theorem ClosedStaticThresholds.withCollarβ₂_below {D : ClosedEarlyData}
    (U : ClosedStaticThresholds D) : ClosedStrategyBelow U.withCollarβ₂ U where
  threshold_le_threeSplittingExclusionThreshold := le_rfl
  circleUp_le := fun _ _ _ _ _ => le_rfl
  β₂Up_le := fun _ _ _ => min_le_left _ _
  ΔLow_ge := fun _ _ _ _ => le_rfl
  errorsUp_le := fun _ _ _ => le_rfl
  sectionUp_le := fun _ _ _ _ => le_rfl
  coarseBorderScale_le := fun _ _ _ _ _ => le_rfl
  endpointUp_le := fun _ _ _ _ _ _ => le_rfl
  σcolUp_le := fun _ _ _ _ _ _ _ => le_rfl
  scaleUp_le := fun _ _ _ _ => le_rfl
  wUp_le := fun _ _ _ _ _ => le_rfl
  splitUp_le := fun _ _ _ _ _ => le_rfl
  β₁Up_le := fun _ _ _ _ _ _ => le_rfl
  T₀Low_ge := fun _ _ _ _ _ _ _ => le_rfl
  LmaxLow_ge := fun _ _ _ _ _ _ => le_rfl
  tailLow_ge := fun _ _ _ _ _ _ _ => le_rfl

end DifferentialGeometry.Geometry.Collapse

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Topology

namespace DifferentialGeometry.Geometry.Collapse

namespace ClosedStaticChoices

variable {D : ClosedEarlyData} {T : ClosedStaticThresholds D} {st : ClosedStage D}

theorem exists_rechoose_β₂_of_lt_bound (la₀ : ClosedStaticChoices D T st) {β₂ : ℝ} (hβ₂ : 0 < β₂)
    (hβ₂l : β₂ < min (T.β₂Up st la₀.circle.toPrefix la₀.excl.β₃) (1 / 10 ^ 6)) :
    ∃ la : ClosedStaticChoices D T st, la.excl.β₃ = la₀.excl.β₃ ∧
      la.circle.toPrefix = la₀.circle.toPrefix ∧ la.excl.β₂ = β₂ := by
  have hC := D.C_pos
  have he := st.e_pos
  set β₃ := la₀.excl.β₃ with hβ₃def
  set θs := la₀.circle.θs
  set θe := la₀.circle.θe
  set θ₂ := la₀.circle.θ₂
  set γ := la₀.circle.γ
  set E := la₀.circle.E
  set δ := la₀.circle.δ
  set γc := la₀.circle.γc
  have hγc : 0 < γc := la₀.γc_pos
  have hcu := T.circleUp_pos st β₃ θs θe θ₂
  obtain ⟨βc, hβc, hβcl⟩ := exists_between
    (lt_min (lt_min (div_pos hγc (by norm_num : (0 : ℝ) < 1000)) hcu)
      (div_pos hβ₂ (by norm_num : (0 : ℝ) < 3)))
  let ci : ClosedCircleParameters := ⟨θs, θe, θ₂, γ, E, δ, γc, βc⟩
  obtain ⟨Δ, hΔ⟩ : ∃ x, max (10 ^ 6) (max (100 / β₂) (T.ΔLow st ci β₃ β₂)) < x :=
    ⟨_, lt_add_one _⟩
  have hΔpos : 0 < Δ := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hΔ.le)
  let ex : ClosedExclusions := ⟨β₃, β₂, Δ⟩
  have heu := T.errorsUp_pos st ci ex
  have hLpos : 0 < closedLongLength ex := by
    unfold closedLongLength
    exact mul_pos (by norm_num) hΔpos
  have hθe : 0 < θe := la₀.θe_pos
  have hqb : 0 < min (min (θe ^ 2 / 10 ^ 8) (1 / (1000 * closedLongLength ex)))
      (T.errorsUp st ci ex) :=
    lt_min (lt_min (div_pos (pow_pos hθe 2) (by norm_num))
      (div_pos one_pos (mul_pos (by norm_num) hLpos))) heu
  obtain ⟨qe, hqe, hqel⟩ := exists_between hqb
  obtain ⟨qs, hqs, hqsl⟩ := exists_between hqb
  obtain ⟨ve, hve, hvel⟩ := exists_between (lt_min (div_pos hθe (by norm_num : (0 : ℝ) < 100)) heu)
  obtain ⟨ε, hε, hεl⟩ := exists_between heu
  obtain ⟨ζ, hζ, hζl⟩ := exists_between heu
  obtain ⟨e₀, he₀, he₀l⟩ := exists_between
    (lt_min (show (0 : ℝ) < 1 / 1000 by norm_num) heu)
  obtain ⟨ε₀, hε₀, hε₀l⟩ := exists_between (lt_min (show (0 : ℝ) < 1 / 100 by norm_num) heu)
  let co : ClosedCoordErrors := ⟨qe, qs, ve, ε, ζ, e₀, ε₀⟩
  have hsu := T.sectionUp_pos st ci ex co
  obtain ⟨τ, hτ, hτl⟩ := exists_between
    (lt_min (lt_min (show (0 : ℝ) < 1 / 10 ^ 8 by norm_num) hsu)
      (div_pos hβ₂ (mul_pos (by norm_num : (0 : ℝ) < 4) hΔpos)))
  obtain ⟨μ, hμ, hμl⟩ := exists_between
    (lt_min (show (0 : ℝ) < 1 / 10 ^ 8 by norm_num) hsu)
  let bd : ClosedBorder := ⟨τ, μ⟩
  have hW := T.coarseBorderBound_pos st ci ex co bd
  obtain ⟨b', hb', hb'l⟩ := exists_between
    (lt_min hW (show (0 : ℝ) < 1 / 10 ^ 8 by norm_num))
  obtain ⟨s', hs', hs'l⟩ := exists_between
    (lt_min hW (show (0 : ℝ) < 1 / 10 ^ 8 by norm_num))
  let wk : ClosedWeak := ⟨b', s'⟩
  obtain ⟨s, hs, hsl⟩ := exists_between
    (lt_min (mul_pos (by norm_num : (0 : ℝ) < 1 / 10 ^ 5) (lt_min hb' hs'))
      (T.endpointUp_pos st ci ex co bd wk))
  obtain ⟨σ, hσ, hσl⟩ := exists_between
    (lt_min (T.σcolUp_pos st ci ex co bd wk s) one_pos)
  let er : ClosedErrorParameters := ⟨co, bd, wk, s, σ⟩
  set Cρ := closedStaticScaleConstant D T st with hCρ
  have hCρpos : 0 < Cρ := by
    have hb := D.bcut_pos
    have hL := D.one_le_L₀
    have hN := T.Nb_nonneg st
    have hc := T.cw_nonneg st
    have hS := st.Sig_pos 0
    rw [hCρ]
    unfold closedStaticScaleConstant
    have h1 : (0 : ℝ) < D.L₀ + 1 :=
      add_pos_of_nonneg_of_pos (le_trans zero_le_one hL) zero_lt_one
    have h2 : (0 : ℝ) < 1 + D.bcut + T.Nb st * T.cw st / st.Sig 0 :=
      add_pos_of_pos_of_nonneg (add_pos one_pos hb)
        (div_nonneg (mul_nonneg hN hc) (le_of_lt hS))
    exact mul_pos (mul_pos (by norm_num) h1) h2
  obtain ⟨Λ, hΛ, hΛl⟩ := exists_between (show 0 < min (T.scaleUp st ci ex er)
      (min (1 / 10 ^ 5 / closedLongLength ex) (min (1 / 10 ^ 8 / (100 * Δ))
        (min (1 / 10 ^ 6 / (Cρ * Δ)) (min (st.e 0 / (1000 * D.C 0) / Δ)
          (min (1 / (100 * (2 * 10 ^ 6) * Δ)) (s' / (10 ^ 8 * Δ ^ 2))))))) by
    exact lt_min (T.scaleUp_pos st ci ex er) (lt_min (div_pos (by norm_num) hLpos)
      (lt_min (div_pos (by norm_num) (mul_pos (by norm_num) hΔpos))
      (lt_min (div_pos (by norm_num) (mul_pos hCρpos hΔpos))
      (lt_min (div_pos (div_pos (he 0) (mul_pos (by norm_num) (hC 0))) hΔpos)
      (lt_min (div_pos one_pos (mul_pos (mul_pos (by norm_num) (by norm_num)) hΔpos))
        (div_pos hs' (mul_pos (by norm_num) (pow_pos hΔpos 2)))))))))
  simp only [lt_min_iff] at hΛl
  obtain ⟨hΛ1, hΛ2, hΛ3, hΛ4, hΛ5, hΛ6, hΛ7⟩ := hΛl
  obtain ⟨w, hw, hwl⟩ := exists_between (lt_min (T.wUp_pos st ci ex er Λ)
    (show 0 < Riemannian.euclideanThreeUnitBallVolume by unfold Riemannian.euclideanThreeUnitBallVolume; positivity))
  let sc : ClosedScales := ⟨Λ, w⟩
  obtain ⟨b, hb, hbl⟩ := exists_between
    (lt_min (T.splitUp_pos st ci ex er sc) (show (0 : ℝ) < 1 / 10 ^ 6 by norm_num))
  obtain ⟨β₁, hβ₁, hβ₁l⟩ := exists_between
    (lt_min (T.β₁Up_pos st ci ex er sc b) (lt_min hβ₂ hζ))
  let T₀ := max (1600 * closedLongLength ex) (T.T₀Low st ci ex er sc b β₁)
  let sp : ClosedSplittings := ⟨b, β₁, T₀, T.volumeScale st ci ex er sc b β₁ T₀⟩
  let Lm := max (400 * sp.V) (T.LmaxLow st ci ex er sc sp) + 1
  obtain ⟨α₀, hα₀⟩ := (tendsto_atTop.mp T.H_tendsto (400 * sp.V + 1)).exists_forall_of_atTop
  refine ⟨{
    circle := ci, excl := ex, err := er, scale := sc, split := sp, Lmax := Lm
    tail := max (T.tailLow st ci ex er sc sp Lm) α₀
    edpβ := 1 / 2000, edpH := 1 / 2000
    β₃_pos := la₀.β₃_pos, β₃_lt := la₀.β₃_lt
    θs_pos := la₀.θs_pos, θs_lt := la₀.θs_lt, θe_pos := la₀.θe_pos, θe_lt := la₀.θe_lt
    θ₂_pos := la₀.θ₂_pos, θ₂_lt := la₀.θ₂_lt
    γ_pos := la₀.γ_pos, γ_lt := la₀.γ_lt, E_pos := la₀.E_pos, E_lt := la₀.E_lt
    δ_pos := la₀.δ_pos, δ_lt := la₀.δ_lt
    γc_pos := la₀.γc_pos, γc_lt := la₀.γc_lt
    β₂_pos := hβ₂, β₂_lt := hβ₂l, βc_pos := hβc, βc_lt := hβcl, Δ_gt := hΔ
    qe_pos := hqe, qe_lt := hqel, qs_pos := hqs, qs_lt := hqsl, ve_pos := hve, ve_lt := hvel
    ε_pos := hε, ε_lt := hεl, ζ_pos := hζ, ζ_lt := hζl
    e₀_pos := he₀, e₀_lt := he₀l, ε₀_pos := hε₀, ε₀_lt := hε₀l
    τ_pos := hτ, τ_lt := (lt_min_iff.mp hτl).1
    τ_Δ := ?_, μ_pos := hμ, μ_lt := hμl, b'_pos := hb', b'_lt := hb'l
    s'_pos := hs', s'_lt := hs'l, s_pos := hs, s_lt := hsl, σcol_pos := hσ, σcol_lt := hσl
    Λ_pos := hΛ, Λ_lt := hΛ1, regScale_L := ?_, hundred_mul_Δ_mul_scale_lt := ?_, regScale_Cρ := ?_
    regScale_e := ?_, regScale_two := ?_, scale_lt_s' := hΛ7
    w_pos := hw, w_lt := hwl, b_pos := hb, b_lt := hbl, β₁_pos := hβ₁, β₁_lt := hβ₁l
    T₀_ge := le_rfl, V_eq := rfl, Lmax_gt := lt_add_one _, tail_ge := le_max_left _ _
    H_gt := ?_
    edpβ_pos := by norm_num, edpβ_lt := by norm_num
    edpH_pos := by norm_num, edpH_lt := by norm_num }, rfl, rfl, rfl⟩
  · have h := (lt_div_iff₀ (mul_pos (by norm_num) hΔpos)).mp (lt_min_iff.mp hτl).2
    change 4 * τ * Δ < β₂
    calc 4 * τ * Δ = τ * (4 * Δ) := by rw [mul_comm 4 τ, mul_assoc]
      _ < β₂ := h
  · have h := (lt_div_iff₀ hLpos).mp hΛ2
    change closedLongLength ex * Λ < 1 / 10 ^ 5
    rwa [mul_comm]
  · have h := (lt_div_iff₀ (mul_pos (by norm_num) hΔpos)).mp hΛ3
    change 100 * Δ * Λ < 1 / 10 ^ 8
    rwa [mul_comm]
  · have h := (lt_div_iff₀ (mul_pos hCρpos hΔpos)).mp hΛ4
    change Cρ * Δ * Λ < 1 / 10 ^ 6
    rwa [mul_comm]
  · have h := (lt_div_iff₀ hΔpos).mp hΛ5
    change Δ * Λ < st.e 0 / (1000 * D.C 0)
    rwa [mul_comm]
  · have h := (lt_div_iff₀ (mul_pos (mul_pos (by norm_num) (by norm_num)) hΔpos)).mp hΛ6
    change 100 * (2 * 10 ^ 6) * Δ * Λ < 1
    rwa [mul_comm]
  · intro α hα
    exact lt_of_lt_of_le (lt_add_one _) (hα₀ α ((le_max_right _ _).trans hα))

theorem β₂_bound_eq_of_prefix (la₀ la : ClosedStaticChoices D T st) (h₃ : la.excl.β₃ = la₀.excl.β₃)
    (hp : la.circle.toPrefix = la₀.circle.toPrefix) :
    min (T.β₂Up st la.circle.toPrefix la.excl.β₃) (1 / 10 ^ 6) =
      min (T.β₂Up st la₀.circle.toPrefix la₀.excl.β₃) (1 / 10 ^ 6) := by
  rw [h₃, hp]

theorem β₂_realized_iff {la₀ : ClosedStaticChoices D T st} {β₂ : ℝ} :
    (∃ la : ClosedStaticChoices D T st, la.excl.β₃ = la₀.excl.β₃ ∧
      la.circle.toPrefix = la₀.circle.toPrefix ∧ la.excl.β₂ = β₂) ↔
      0 < β₂ ∧ β₂ < min (T.β₂Up st la₀.circle.toPrefix la₀.excl.β₃) (1 / 10 ^ 6) := by
  constructor
  · rintro ⟨la, h₃, hp, rfl⟩
    exact ⟨la.β₂_pos, (β₂_bound_eq_of_prefix la₀ la h₃ hp) ▸ la.β₂_lt⟩
  · rintro ⟨h0, hl⟩
    exact exists_rechoose_β₂_of_lt_bound la₀ h0 hl

end ClosedStaticChoices

theorem ClosedStaticRegister.exists_rechoose_β₂_of_lt_bound {D : ClosedEarlyData} {T : ClosedStaticThresholds D}
    (R : ClosedStaticRegister D T) {β₂ : ℝ} (hβ₂ : 0 < β₂)
    (hβ₂l : β₂ < min (T.β₂Up R.stage R.later.circle.toPrefix R.later.excl.β₃) (1 / 10 ^ 6)) :
    ∃ R' : ClosedStaticRegister D T, R'.stage = R.stage ∧ R'.later.excl.β₃ = R.later.excl.β₃ ∧
      R'.later.circle.toPrefix = R.later.circle.toPrefix ∧ R'.β 2 = β₂ ∧
      3 * R'.later.circle.βc < β₂ := by
  obtain ⟨la, h₃, hp, h₂⟩ := R.later.exists_rechoose_β₂_of_lt_bound hβ₂ hβ₂l
  refine ⟨⟨R.stage, la⟩, rfl, h₃, hp, ?_, ?_⟩
  · rw [ClosedStaticRegister.β_two]
    exact h₂
  · have := la.three_mul_βc_lt_β₂
    rw [h₂] at this
    exact this

end DifferentialGeometry.Geometry.Collapse
