module

public import DifferentialGeometry.Geometry.Collapse.ClosedCollapseRegisterConstruction

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Topology

namespace DifferentialGeometry.Geometry.Collapse

structure ClosedCirclePrefix where
  θs : ℝ
  θe : ℝ
  θ₂ : ℝ
  γ : ℝ
  E : ℝ
  δ : ℝ
  γc : ℝ

def ClosedCircleParameters.toPrefix (ci : ClosedCircleParameters) : ClosedCirclePrefix :=
  ⟨ci.θs, ci.θe, ci.θ₂, ci.γ, ci.E, ci.δ, ci.γc⟩

structure ClosedStaticThresholds (D : ClosedEarlyData) where
  Nb : ClosedStage D → ℝ
  Nb_nonneg : ∀ st, 0 ≤ Nb st
  cw : ClosedStage D → ℝ
  cw_nonneg : ∀ st, 0 ≤ cw st
  threeSplittingExclusionBound : ℝ
  threeSplittingExclusionBound_pos : 0 < threeSplittingExclusionBound
  circleUp : ClosedStage D → ℝ → ℝ → ℝ → ℝ → ℝ
  circleUp_pos : ∀ st β₃ θs θe θ₂, 0 < circleUp st β₃ θs θe θ₂
  β₂Up : ClosedStage D → ClosedCirclePrefix → ℝ → ℝ
  β₂Up_pos : ∀ st ci β₃, 0 < β₂Up st ci β₃
  ΔLow : ClosedStage D → ClosedCircleParameters → ℝ → ℝ → ℝ
  errorsUp : ClosedStage D → ClosedCircleParameters → ClosedExclusions → ℝ
  errorsUp_pos : ∀ st ci ex, 0 < errorsUp st ci ex
  sectionUp : ClosedStage D → ClosedCircleParameters → ClosedExclusions → ClosedCoordErrors → ℝ
  sectionUp_pos : ∀ st ci ex co, 0 < sectionUp st ci ex co
  coarseBorderBound : ClosedStage D → ClosedCircleParameters → ClosedExclusions → ClosedCoordErrors →
    ClosedBorder → ℝ
  coarseBorderBound_pos : ∀ st ci ex co bd, 0 < coarseBorderBound st ci ex co bd
  endpointUp : ClosedStage D → ClosedCircleParameters → ClosedExclusions → ClosedCoordErrors →
    ClosedBorder → ClosedWeak → ℝ
  endpointUp_pos : ∀ st ci ex co bd wk, 0 < endpointUp st ci ex co bd wk
  σcolUp : ClosedStage D → ClosedCircleParameters → ClosedExclusions → ClosedCoordErrors →
    ClosedBorder → ClosedWeak → ℝ → ℝ
  σcolUp_pos : ∀ st ci ex co bd wk s, 0 < σcolUp st ci ex co bd wk s
  I₁ : ℝ
  I₁_pos : 0 < I₁
  scaleUp : ClosedStage D → ClosedCircleParameters → ClosedExclusions → ClosedErrorParameters → ℝ
  scaleUp_pos : ∀ st ci ex er, 0 < scaleUp st ci ex er
  wUp : ClosedStage D → ClosedCircleParameters → ClosedExclusions → ClosedErrorParameters → ℝ → ℝ
  wUp_pos : ∀ st ci ex er Λ, 0 < wUp st ci ex er Λ
  splitUp : ClosedStage D → ClosedCircleParameters → ClosedExclusions → ClosedErrorParameters →
    ClosedScales → ℝ
  splitUp_pos : ∀ st ci ex er sc, 0 < splitUp st ci ex er sc
  β₁Up : ClosedStage D → ClosedCircleParameters → ClosedExclusions → ClosedErrorParameters →
    ClosedScales → ℝ → ℝ
  β₁Up_pos : ∀ st ci ex er sc b, 0 < β₁Up st ci ex er sc b
  T₀Low : ClosedStage D → ClosedCircleParameters → ClosedExclusions → ClosedErrorParameters →
    ClosedScales → ℝ → ℝ → ℝ
  volumeScale : ClosedStage D → ClosedCircleParameters → ClosedExclusions → ClosedErrorParameters →
    ClosedScales → ℝ → ℝ → ℝ → ℝ
  T₀_le_volumeScale : ∀ st ci ex er sc b β₁ T₀, T₀ ≤ volumeScale st ci ex er sc b β₁ T₀
  LmaxLow : ClosedStage D → ClosedCircleParameters → ClosedExclusions → ClosedErrorParameters →
    ClosedScales → ClosedSplittings → ℝ
  tailLow : ClosedStage D → ClosedCircleParameters → ClosedExclusions → ClosedErrorParameters →
    ClosedScales → ClosedSplittings → ℝ → ℕ
  H : ℕ → ℝ
  H_tendsto : Tendsto H atTop atTop

def closedStaticScaleConstant (D : ClosedEarlyData) (T : ClosedStaticThresholds D)
    (st : ClosedStage D) : ℝ :=
  100 * (D.L₀ + 1) * (1 + D.bcut + T.Nb st * T.cw st / st.Sig 0)

def closedStaticVStar {D : ClosedEarlyData} (T : ClosedStaticThresholds D) (sc : ClosedScales) : ℝ :=
  closedWPrime sc / (24 * T.I₁)

structure ClosedStaticChoices (D : ClosedEarlyData) (T : ClosedStaticThresholds D) (st : ClosedStage D)
    where
  circle : ClosedCircleParameters
  excl : ClosedExclusions
  err : ClosedErrorParameters
  scale : ClosedScales
  split : ClosedSplittings
  Lmax : ℝ
  tail : ℕ
  edpβ : ℝ
  edpH : ℝ
  β₃_pos : 0 < excl.β₃
  β₃_lt : excl.β₃ < T.threeSplittingExclusionBound
  θs_pos : 0 < circle.θs
  θs_lt : circle.θs < st.e 2 / (10 * D.C 2)
  θe_pos : 0 < circle.θe
  θe_lt : circle.θe < min (st.e 1 / (10 * D.C 1)) (1 / 100)
  θ₂_pos : 0 < circle.θ₂
  θ₂_lt : circle.θ₂ < st.e 0 / (100 * D.C 0 ^ 2)
  γ_pos : 0 < circle.γ
  γ_lt : circle.γ < min (circle.θ₂ ^ 2 / 10 ^ 12)
    (T.circleUp st excl.β₃ circle.θs circle.θe circle.θ₂)
  E_pos : 0 < circle.E
  E_lt : circle.E < min (circle.θ₂ ^ 2 / 10 ^ 8)
    (T.circleUp st excl.β₃ circle.θs circle.θe circle.θ₂)
  δ_pos : 0 < circle.δ
  δ_lt : circle.δ < min (circle.θ₂ ^ 2 / 10 ^ 8)
    (T.circleUp st excl.β₃ circle.θs circle.θe circle.θ₂)
  γc_pos : 0 < circle.γc
  γc_lt : circle.γc < T.circleUp st excl.β₃ circle.θs circle.θe circle.θ₂
  β₂_pos : 0 < excl.β₂
  β₂_lt : excl.β₂ < min (T.β₂Up st circle.toPrefix excl.β₃) (1 / 10 ^ 6)
  βc_pos : 0 < circle.βc
  βc_lt : circle.βc < min (min (circle.γc / 1000)
    (T.circleUp st excl.β₃ circle.θs circle.θe circle.θ₂)) (excl.β₂ / 3)
  Δ_gt : max (10 ^ 6) (max (100 / excl.β₂) (T.ΔLow st circle excl.β₃ excl.β₂)) < excl.Δ
  qe_pos : 0 < err.co.qe
  qe_lt : err.co.qe < min (min (circle.θe ^ 2 / 10 ^ 8) (1 / (1000 * closedLongLength excl)))
    (T.errorsUp st circle excl)
  qs_pos : 0 < err.co.qs
  qs_lt : err.co.qs < min (min (circle.θe ^ 2 / 10 ^ 8) (1 / (1000 * closedLongLength excl)))
    (T.errorsUp st circle excl)
  ve_pos : 0 < err.co.ve
  ve_lt : err.co.ve < min (circle.θe / 100) (T.errorsUp st circle excl)
  ε_pos : 0 < err.co.ε
  ε_lt : err.co.ε < T.errorsUp st circle excl
  ζ_pos : 0 < err.co.ζ
  ζ_lt : err.co.ζ < T.errorsUp st circle excl
  e₀_pos : 0 < err.co.e₀
  e₀_lt : err.co.e₀ < min (1 / 1000) (T.errorsUp st circle excl)
  ε₀_pos : 0 < err.co.ε₀
  ε₀_lt : err.co.ε₀ < min (1 / 100) (T.errorsUp st circle excl)
  τ_pos : 0 < err.bd.τ
  τ_lt : err.bd.τ < min (1 / 10 ^ 8) (T.sectionUp st circle excl err.co)
  τ_Δ : 4 * err.bd.τ * excl.Δ < excl.β₂
  μ_pos : 0 < err.bd.μ
  μ_lt : err.bd.μ < min (1 / 10 ^ 8) (T.sectionUp st circle excl err.co)
  b'_pos : 0 < err.wk.b'
  b'_lt : err.wk.b' < min (T.coarseBorderBound st circle excl err.co err.bd) (1 / 10 ^ 8)
  s'_pos : 0 < err.wk.s'
  s'_lt : err.wk.s' < min (T.coarseBorderBound st circle excl err.co err.bd) (1 / 10 ^ 8)
  s_pos : 0 < err.s
  s_lt : err.s < min (1 / 10 ^ 5 * min err.wk.b' err.wk.s')
    (T.endpointUp st circle excl err.co err.bd err.wk)
  σcol_pos : 0 < err.σcol
  σcol_lt : err.σcol < min (T.σcolUp st circle excl err.co err.bd err.wk err.s) 1
  Λ_pos : 0 < scale.Λ
  Λ_lt : scale.Λ < T.scaleUp st circle excl err
  regScale_L : closedLongLength excl * scale.Λ < 1 / 10 ^ 5
  hundred_mul_Δ_mul_scale_lt : 100 * excl.Δ * scale.Λ < 1 / 10 ^ 8
  regScale_Cρ : closedStaticScaleConstant D T st * excl.Δ * scale.Λ < 1 / 10 ^ 6
  regScale_e : excl.Δ * scale.Λ < st.e 0 / (1000 * D.C 0)
  regScale_two : 100 * (2 * 10 ^ 6) * excl.Δ * scale.Λ < 1
  scale_lt_s' : scale.Λ < err.wk.s' / (10 ^ 8 * excl.Δ ^ 2)
  w_pos : 0 < scale.w
  w_lt : scale.w < min (T.wUp st circle excl err scale.Λ) Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume
  b_pos : 0 < split.b
  b_lt : split.b < min (T.splitUp st circle excl err scale) (1 / 10 ^ 6)
  β₁_pos : 0 < split.β₁
  β₁_lt : split.β₁ < min (T.β₁Up st circle excl err scale split.b) (min excl.β₂ err.co.ζ)
  T₀_ge : max (1600 * closedLongLength excl) (T.T₀Low st circle excl err scale split.b split.β₁)
    ≤ split.T₀
  V_eq : split.V = T.volumeScale st circle excl err scale split.b split.β₁ split.T₀
  Lmax_gt : max (400 * split.V) (T.LmaxLow st circle excl err scale split) < Lmax
  tail_ge : T.tailLow st circle excl err scale split Lmax ≤ tail
  H_gt : ∀ α, tail ≤ α → 400 * split.V < T.H α
  edpβ_pos : 0 < edpβ
  edpβ_lt : edpβ < 1 / 1000
  edpH_pos : 0 < edpH
  edpH_lt : edpH < 1 / 1000

structure ClosedStaticRegister (D : ClosedEarlyData) (T : ClosedStaticThresholds D) where
  stage : ClosedStage D
  later : ClosedStaticChoices D T stage

theorem exists_closedStaticChoices (D : ClosedEarlyData) (T : ClosedStaticThresholds D)
    (st : ClosedStage D) : Nonempty (ClosedStaticChoices D T st) := by
  have hC := D.C_pos
  have he := st.e_pos
  obtain ⟨β₃, hβ₃, hβ₃l⟩ := exists_between T.threeSplittingExclusionBound_pos
  obtain ⟨θs, hθs, hθsl⟩ := exists_between (show 0 < st.e 2 / (10 * D.C 2) by
    have := hC 2; have := he 2; positivity)
  obtain ⟨θe, hθe, hθel⟩ := exists_between
    (show 0 < min (st.e 1 / (10 * D.C 1)) (1 / 100) by
      have := hC 1; have := he 1; exact lt_min (by positivity) (by norm_num))
  obtain ⟨θ₂, hθ₂, hθ₂l⟩ := exists_between (show 0 < st.e 0 / (100 * D.C 0 ^ 2) by
    have := hC 0; have := he 0; positivity)
  have hcu := T.circleUp_pos st β₃ θs θe θ₂
  obtain ⟨γ, hγ, hγl⟩ := exists_between
    (lt_min (show 0 < θ₂ ^ 2 / 10 ^ 12 by positivity) hcu)
  obtain ⟨E, hE, hEl⟩ := exists_between (lt_min (show 0 < θ₂ ^ 2 / 10 ^ 8 by positivity) hcu)
  obtain ⟨δ, hδ, hδl⟩ := exists_between (lt_min (show 0 < θ₂ ^ 2 / 10 ^ 8 by positivity) hcu)
  obtain ⟨γc, hγc, hγcl⟩ := exists_between hcu
  let cp : ClosedCirclePrefix := ⟨θs, θe, θ₂, γ, E, δ, γc⟩
  obtain ⟨β₂, hβ₂, hβ₂l⟩ := exists_between
    (lt_min (T.β₂Up_pos st cp β₃) (show (0 : ℝ) < 1 / 10 ^ 6 by norm_num))
  obtain ⟨βc, hβc, hβcl⟩ := exists_between
    (lt_min (lt_min (show 0 < γc / 1000 by positivity) hcu) (show 0 < β₂ / 3 by positivity))
  let ci : ClosedCircleParameters := ⟨θs, θe, θ₂, γ, E, δ, γc, βc⟩
  obtain ⟨Δ, hΔ⟩ : ∃ x, max (10 ^ 6) (max (100 / β₂) (T.ΔLow st ci β₃ β₂)) < x :=
    ⟨_, lt_add_one _⟩
  have hΔpos : 0 < Δ := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hΔ.le)
  let ex : ClosedExclusions := ⟨β₃, β₂, Δ⟩
  have heu := T.errorsUp_pos st ci ex
  have hLpos : 0 < closedLongLength ex := by unfold closedLongLength; positivity
  have hqb : 0 < min (min (θe ^ 2 / 10 ^ 8) (1 / (1000 * closedLongLength ex)))
      (T.errorsUp st ci ex) :=
    lt_min (lt_min (by positivity) (by positivity)) heu
  obtain ⟨qe, hqe, hqel⟩ := exists_between hqb
  obtain ⟨qs, hqs, hqsl⟩ := exists_between hqb
  obtain ⟨ve, hve, hvel⟩ := exists_between (lt_min (show 0 < θe / 100 by positivity) heu)
  obtain ⟨ε, hε, hεl⟩ := exists_between heu
  obtain ⟨ζ, hζ, hζl⟩ := exists_between heu
  obtain ⟨e₀, he₀, he₀l⟩ := exists_between
    (lt_min (show (0 : ℝ) < 1 / 1000 by norm_num) heu)
  obtain ⟨ε₀, hε₀, hε₀l⟩ := exists_between (lt_min (show (0 : ℝ) < 1 / 100 by norm_num) heu)
  let co : ClosedCoordErrors := ⟨qe, qs, ve, ε, ζ, e₀, ε₀⟩
  have hsu := T.sectionUp_pos st ci ex co
  obtain ⟨τ, hτ, hτl⟩ := exists_between
    (lt_min (lt_min (show (0 : ℝ) < 1 / 10 ^ 8 by norm_num) hsu)
      (show 0 < β₂ / (4 * Δ) by positivity))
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
    (lt_min (show 0 < 1 / 10 ^ 5 * min b' s' by have := lt_min hb' hs'; positivity)
      (T.endpointUp_pos st ci ex co bd wk))
  obtain ⟨σ, hσ, hσl⟩ := exists_between
    (lt_min (T.σcolUp_pos st ci ex co bd wk s) one_pos)
  let er : ClosedErrorParameters := ⟨co, bd, wk, s, σ⟩
  set Cρ := closedStaticScaleConstant D T st with hCρ
  have hCρpos : 0 < Cρ := by
    have := D.bcut_pos
    have := D.one_le_L₀
    have := T.Nb_nonneg st
    have := T.cw_nonneg st
    have := st.Sig_pos 0
    rw [hCρ]
    unfold closedStaticScaleConstant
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
    β₃_pos := hβ₃, β₃_lt := hβ₃l
    θs_pos := hθs, θs_lt := hθsl, θe_pos := hθe, θe_lt := hθel, θ₂_pos := hθ₂, θ₂_lt := hθ₂l
    γ_pos := hγ, γ_lt := hγl, E_pos := hE, E_lt := hEl, δ_pos := hδ, δ_lt := hδl
    γc_pos := hγc, γc_lt := hγcl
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

theorem exists_closedStaticRegister (D : ClosedEarlyData) (T : ClosedStaticThresholds D) :
    Nonempty (ClosedStaticRegister D T) := by
  obtain ⟨st⟩ := exists_closedStage D
  obtain ⟨la⟩ := exists_closedStaticChoices D T st
  exact ⟨⟨st, la⟩⟩

namespace ClosedStaticRegister

variable {D : ClosedEarlyData} {T : ClosedStaticThresholds D} (R : ClosedStaticRegister D T)

def β (n : ℕ) : ℝ :=
  if n = 1 then R.later.split.β₁ else if n = 2 then R.later.excl.β₂
    else if n = 3 then R.later.excl.β₃ else 0

@[simp] theorem β_one : R.β 1 = R.later.split.β₁ := by simp [β]

@[simp] theorem β_two : R.β 2 = R.later.excl.β₂ := by simp [β]

@[simp] theorem β_three : R.β 3 = R.later.excl.β₃ := by simp [β]

end ClosedStaticRegister

namespace ClosedStaticChoices

variable {D : ClosedEarlyData} {T : ClosedStaticThresholds D} {st : ClosedStage D}

theorem Δ_pos (la : ClosedStaticChoices D T st) : 0 < la.excl.Δ :=
  lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans la.Δ_gt.le)

theorem hundred_lt_Δ (la : ClosedStaticChoices D T st) : 100 < la.excl.Δ :=
  lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans la.Δ_gt.le)

theorem hundred_div_β₂_lt_Δ (la : ClosedStaticChoices D T st) : 100 / la.excl.β₂ < la.excl.Δ :=
  ((le_max_left _ _).trans (le_max_right _ _)).trans_lt la.Δ_gt

theorem longLength_pos (la : ClosedStaticChoices D T st) : 0 < closedLongLength la.excl := by
  have := la.Δ_pos
  unfold closedLongLength
  positivity

theorem θe_lt_hundredth (la : ClosedStaticChoices D T st) : la.circle.θe < 1 / 100 :=
  la.θe_lt.trans_le (min_le_right _ _)

theorem β₂_lt_audit (la : ClosedStaticChoices D T st) : la.excl.β₂ < 1 / 10 ^ 6 :=
  la.β₂_lt.trans_le (min_le_right _ _)

theorem b_lt_audit (la : ClosedStaticChoices D T st) : la.split.b < 1 / 10 ^ 6 :=
  la.b_lt.trans_le (min_le_right _ _)

theorem τ_lt_hundred_millionth (la : ClosedStaticChoices D T st) : la.err.bd.τ < 1 / 10 ^ 8 :=
  la.τ_lt.trans_le (min_le_left _ _)

theorem μ_lt_hundred_millionth (la : ClosedStaticChoices D T st) : la.err.bd.μ < 1 / 10 ^ 8 :=
  la.μ_lt.trans_le (min_le_left _ _)

theorem b'_lt_hundred_millionth (la : ClosedStaticChoices D T st) : la.err.wk.b' < 1 / 10 ^ 8 :=
  la.b'_lt.trans_le (min_le_right _ _)

theorem s'_lt_hundred_millionth (la : ClosedStaticChoices D T st) : la.err.wk.s' < 1 / 10 ^ 8 :=
  la.s'_lt.trans_le (min_le_right _ _)

theorem s_lt_b' (la : ClosedStaticChoices D T st) : la.err.s < la.err.wk.b' / 100000 := by
  have hs : la.err.s < 1 / 10 ^ 5 * min la.err.wk.b' la.err.wk.s' :=
    la.s_lt.trans_le (min_le_left _ _)
  have hm : min la.err.wk.b' la.err.wk.s' ≤ la.err.wk.b' := min_le_left _ _
  linarith

theorem s_lt_s' (la : ClosedStaticChoices D T st) : la.err.s < la.err.wk.s' / 100000 := by
  have hs : la.err.s < 1 / 10 ^ 5 * min la.err.wk.b' la.err.wk.s' :=
    la.s_lt.trans_le (min_le_left _ _)
  have hm : min la.err.wk.b' la.err.wk.s' ≤ la.err.wk.s' := min_le_right _ _
  linarith

theorem s_lt_audit (la : ClosedStaticChoices D T st) : la.err.s < 1 / 10 ^ 6 := by
  have := la.s_lt_b'
  have := la.b'_lt_hundred_millionth
  linarith

theorem edgeError_lt (la : ClosedStaticChoices D T st) :
    5 * la.excl.β₂ + la.split.b + la.err.s < 7 / 10 ^ 6 := by
  have := la.β₂_lt_audit
  have := la.b_lt_audit
  have := la.s_lt_audit
  linarith

theorem edgeError_lt_obstruction (la : ClosedStaticChoices D T st) :
    5 * la.excl.β₂ + la.split.b + la.err.s < 1 / 1000 :=
  la.edgeError_lt.trans (by norm_num)

theorem σcol_lt_one (la : ClosedStaticChoices D T st) : la.err.σcol < 1 :=
  la.σcol_lt.trans_le (min_le_right _ _)

theorem σcol_lt_up (la : ClosedStaticChoices D T st) :
    la.err.σcol < T.σcolUp st la.circle la.excl la.err.co la.err.bd la.err.wk la.err.s :=
  la.σcol_lt.trans_le (min_le_left _ _)

theorem β₁_lt_β₂ (la : ClosedStaticChoices D T st) : la.split.β₁ < la.excl.β₂ :=
  la.β₁_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))

theorem β₁_lt_ζ (la : ClosedStaticChoices D T st) : la.split.β₁ < la.err.co.ζ :=
  la.β₁_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))

theorem longLength_le_T₀ (la : ClosedStaticChoices D T st) :
    1600 * closedLongLength la.excl ≤ la.split.T₀ :=
  (le_max_left _ _).trans la.T₀_ge

theorem T₀_pos (la : ClosedStaticChoices D T st) : 0 < la.split.T₀ := by
  have := la.longLength_pos
  have := la.longLength_le_T₀
  linarith

theorem T₀_le_V (la : ClosedStaticChoices D T st) : la.split.T₀ ≤ la.split.V := by
  rw [la.V_eq]
  exact T.T₀_le_volumeScale _ _ _ _ _ _ _ _

theorem four_hundred_mul_V_lt_Lmax (la : ClosedStaticChoices D T st) : 400 * la.split.V < la.Lmax :=
  (le_max_left _ _).trans_lt la.Lmax_gt

theorem Lmax_pos (la : ClosedStaticChoices D T st) : 0 < la.Lmax := by
  have := la.T₀_pos
  have := la.T₀_le_V
  have := la.four_hundred_mul_V_lt_Lmax
  linarith

theorem w_lt_volume (la : ClosedStaticChoices D T st) :
    la.scale.w < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume :=
  la.w_lt.trans_le (min_le_right _ _)

theorem wPrime_pos (la : ClosedStaticChoices D T st) : 0 < closedWPrime la.scale := by
  have := la.w_pos
  have := la.Λ_pos
  unfold closedWPrime
  positivity

theorem wPrime_lt_w (la : ClosedStaticChoices D T st) : closedWPrime la.scale < la.scale.w := by
  have hw := la.w_pos
  have hΛ := la.Λ_pos
  have hd : 1 < 2 * (1 + 2 * la.scale.Λ⁻¹) ^ 3 := by
    have : 1 ≤ (1 + 2 * la.scale.Λ⁻¹) ^ 3 := one_le_pow₀ (by have := inv_pos.mpr hΛ; linarith)
    linarith
  unfold closedWPrime
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

theorem vStar_pos (la : ClosedStaticChoices D T st) : 0 < closedStaticVStar T la.scale := by
  have := la.wPrime_pos
  have := T.I₁_pos
  unfold closedStaticVStar
  positivity

theorem qs_le_hundredth (la : ClosedStaticChoices D T st) : la.err.co.qs ≤ 1 / 100 := by
  have h1 : la.err.co.qs < la.circle.θe ^ 2 / 10 ^ 8 :=
    la.qs_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have h2 := la.θe_lt_hundredth
  have h3 := la.θe_pos
  have : la.circle.θe ^ 2 / 10 ^ 8 < 1 / 100 := by
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith
  linarith

theorem qe_lt_one (la : ClosedStaticChoices D T st) : la.err.co.qe < 1 := by
  have h1 : la.err.co.qe < la.circle.θe ^ 2 / 10 ^ 8 :=
    la.qe_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have h2 := la.θe_lt_hundredth
  have h3 := la.θe_pos
  have : la.circle.θe ^ 2 / 10 ^ 8 < 1 := by
    rw [div_lt_one (by norm_num)]
    nlinarith
  linarith

theorem e₀_lt_fortieth (la : ClosedStaticChoices D T st) : la.err.co.e₀ < 1 / 40 :=
  (la.e₀_lt.trans_le (min_le_left _ _)).trans (by norm_num)

theorem βc_lt_γc (la : ClosedStaticChoices D T st) : la.circle.βc < la.circle.γc / 1000 :=
  la.βc_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))

theorem βc_lt_circleUp (la : ClosedStaticChoices D T st) :
    la.circle.βc < T.circleUp st la.excl.β₃ la.circle.θs la.circle.θe la.circle.θ₂ :=
  la.βc_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))

theorem three_mul_βc_lt_β₂ (la : ClosedStaticChoices D T st) : 3 * la.circle.βc < la.excl.β₂ := by
  have h : la.circle.βc < la.excl.β₂ / 3 := la.βc_lt.trans_le (min_le_right _ _)
  linarith

theorem three_mul_βc_le_β₂ (la : ClosedStaticChoices D T st) : 3 * la.circle.βc ≤ la.excl.β₂ :=
  la.three_mul_βc_lt_β₂.le

end ClosedStaticChoices

theorem ClosedStaticRegister.three_mul_βc_le_β_two {D : ClosedEarlyData} {T : ClosedStaticThresholds D}
    (R : ClosedStaticRegister D T) : 3 * R.later.circle.βc ≤ R.β 2 := by
  rw [R.β_two]
  exact R.later.three_mul_βc_le_β₂

end DifferentialGeometry.Geometry.Collapse
