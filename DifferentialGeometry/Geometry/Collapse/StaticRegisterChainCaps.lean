module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterPartialRowsStrategy

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Filter
open scoped Topology

namespace DifferentialGeometry.Geometry.Collapse

def chainErrCap (θ θs eg Δ : ℝ) : ℝ :=
  min (min 1 (min (θ ^ 2 / 1000) (θ / 100)))
    (min (min ((eg / (20 * egpGraphConst)) ^ 2 / 10 ^ 8) (min (eg / (20 * egpGraphConst) / 100)
      (min (1 / (1000 * (1000000 * Δ))) (eg / (20 * egpGraphConst) / (100 * (1000000 * Δ))))))
      (min (θs ^ 2 / 10 ^ 6) (min (θs / 100)
        (min (1 / (100 * (1000000 * Δ))) (θs / (100 * (1000000 * Δ)))))))

theorem chainErrCap_pos {θ θs eg Δ : ℝ} (hθ : 0 < θ) (hθs : 0 < θs) (heg : 0 < eg)
    (hΔ : 0 < Δ) : 0 < chainErrCap θ θs eg Δ := by
  have hC := edgeGraphBound_pos
  unfold chainErrCap
  simp only [lt_min_iff]
  refine ⟨⟨one_pos, by positivity, by positivity⟩, ⟨by positivity, by positivity, by positivity,
    by positivity⟩, by positivity, by positivity, by positivity, by positivity⟩

theorem lt_of_lt_chainErrCap {x θ θs eg Δ : ℝ} (h : x < chainErrCap θ θs eg Δ) :
    x < 1 ∧ x < θ ^ 2 / 1000 ∧ x < θ / 100 ∧ x < (eg / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 ∧
      x < eg / (20 * egpGraphConst) / 100 ∧ x < 1 / (1000 * (1000000 * Δ)) ∧
      x < eg / (20 * egpGraphConst) / (100 * (1000000 * Δ)) ∧ x < θs ^ 2 / 10 ^ 6 ∧
      x < θs / 100 ∧ x < 1 / (100 * (1000000 * Δ)) ∧ x < θs / (100 * (1000000 * Δ)) := by
  unfold chainErrCap at h
  simp only [lt_min_iff] at h
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6, h7⟩, h8, h9, h10, h11⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

def chainSectionCap (θ eg Δ : ℝ) : ℝ :=
  min (θ / (100 * Δ)) (eg / (20 * egpGraphConst) / (100 * Δ))

theorem chainSectionCap_pos {θ eg Δ : ℝ} (hθ : 0 < θ) (heg : 0 < eg) (hΔ : 0 < Δ) :
    0 < chainSectionCap θ eg Δ := by
  have hC := edgeGraphBound_pos
  unfold chainSectionCap
  exact lt_min (by positivity) (by positivity)

theorem mul_lt_of_lt_chainSectionCap {μ θ eg Δ : ℝ} (hΔ : 0 < Δ)
    (h : μ < chainSectionCap θ eg Δ) :
    μ * Δ < θ / 100 ∧ μ * Δ < eg / (20 * egpGraphConst) / 100 := by
  unfold chainSectionCap at h
  simp only [lt_min_iff] at h
  obtain ⟨h1, h2⟩ := h
  have e1 : θ / (100 * Δ) * Δ = θ / 100 := by field_simp
  have e2 : eg / (20 * egpGraphConst) / (100 * Δ) * Δ = eg / (20 * egpGraphConst) / 100 := by
    field_simp
  refine ⟨?_, ?_⟩
  · rw [← e1]
    exact mul_lt_mul_of_pos_right h1 hΔ
  · rw [← e2]
    exact mul_lt_mul_of_pos_right h2 hΔ

def ClosedStaticThresholds.withChainCaps {D : ClosedEarlyData} (U : ClosedStaticThresholds D)
    (σf η₂f γ₀f ηcf θf : ClosedStage D → ℝ → ℝ)
    (η₁f Lc₁f η₀₁f θsf Lc₂f η₀₂f : ClosedStage D → ℝ → ℝ → ℝ) : ClosedStaticThresholds D :=
  { U with
    threeSplittingExclusionBound := min U.threeSplittingExclusionBound 1
    threeSplittingExclusionBound_pos := lt_min U.threeSplittingExclusionBound_pos one_pos
    circleUp := fun st β₃ θs θe θ₂ => min (U.circleUp st β₃ θs θe θ₂)
      (min (posOr (γ₀f st (β₃ / 3))) (min (posOr (ηcf st (β₃ / 3))) 1))
    circleUp_pos := fun st β₃ θs θe θ₂ => lt_min (U.circleUp_pos st β₃ θs θe θ₂)
      (lt_min (posOr_pos _) (lt_min (posOr_pos _) one_pos))
    β₂Up := fun st ci β₃ => min (U.β₂Up st ci β₃)
      (min (posOr (σf st (β₃ / 3) / 3)) (posOr (η₂f st (β₃ / 3))))
    β₂Up_pos := fun st ci β₃ => lt_min (U.β₂Up_pos st ci β₃)
      (lt_min (posOr_pos _) (posOr_pos _))
    errorsUp := fun st ci ex => min (U.errorsUp st ci ex)
      (posOr (chainErrCap (θf st (ex.β₃ / 3)) (θsf st ex.Δ ex.β₂) (st.e 1) ex.Δ))
    errorsUp_pos := fun st ci ex => lt_min (U.errorsUp_pos st ci ex) (posOr_pos _)
    sectionUp := fun st ci ex co => min (U.sectionUp st ci ex co)
      (posOr (chainSectionCap (θf st (ex.β₃ / 3)) (st.e 1) ex.Δ))
    sectionUp_pos := fun st ci ex co => lt_min (U.sectionUp_pos st ci ex co) (posOr_pos _)
    splitUp := fun st ci ex er sc => min (U.splitUp st ci ex er sc)
      (posOr (min (η₁f st (ex.β₃ / 3) ex.Δ) (η₀₁f st ex.Δ ex.β₂)))
    splitUp_pos := fun st ci ex er sc => lt_min (U.splitUp_pos st ci ex er sc) (posOr_pos _)
    β₁Up := fun st ci ex er sc b => min (U.β₁Up st ci ex er sc b)
      (posOr (min (η₁f st (ex.β₃ / 3) ex.Δ) (min (η₀₁f st ex.Δ ex.β₂) (η₀₂f st ex.Δ ex.β₂))))
    β₁Up_pos := fun st ci ex er sc b => lt_min (U.β₁Up_pos st ci ex er sc b) (posOr_pos _)
    T₀Low := fun st ci ex er sc b β₁ => max (U.T₀Low st ci ex er sc b β₁)
      (max (σf st (ex.β₃ / 3))⁻¹ (max (Lc₁f st ex.Δ ex.β₂) (Lc₂f st ex.Δ ex.β₂))) }

theorem ClosedStaticThresholds.withChainCaps_refines {D : ClosedEarlyData}
    (U : ClosedStaticThresholds D) (σf η₂f γ₀f ηcf θf : ClosedStage D → ℝ → ℝ)
    (η₁f Lc₁f η₀₁f θsf Lc₂f η₀₂f : ClosedStage D → ℝ → ℝ → ℝ) :
    ClosedStaticStrategyRefines (U.withChainCaps σf η₂f γ₀f ηcf θf η₁f Lc₁f η₀₁f θsf Lc₂f η₀₂f)
      U where
  Nb_eq := rfl
  cw_eq := rfl
  I₁_eq := rfl
  LmaxLow_eq := rfl
  endpointUp_eq := rfl
  circleUp_le := fun _ _ _ _ _ => min_le_left _ _
  threshold_le_threeSplittingExclusionThreshold := min_le_left _ _
  β₂Up_le := fun _ _ _ => min_le_left _ _
  ΔLow_ge := fun _ _ _ _ => le_rfl
  errorsUp_le := fun _ _ _ => min_le_left _ _
  sectionUp_le := fun _ _ _ _ => min_le_left _ _
  coarseBorderBound_le := fun _ _ _ _ _ => le_rfl
  σcolUp_le := fun _ _ _ _ _ _ _ => le_rfl
  scaleUp_le := fun _ _ _ _ => le_rfl
  wUp_le := fun _ _ _ _ _ => le_rfl
  splitUp_le := fun _ _ _ _ _ => min_le_left _ _
  β₁Up_le := fun _ _ _ _ _ _ => min_le_left _ _
  T₀Low_ge := fun _ _ _ _ _ _ _ => le_max_left _ _
  tailLow_ge := fun _ _ _ _ _ _ _ => le_rfl

protected theorem ClosedStaticStrategyRefines.trans {D : ClosedEarlyData} {T U W : ClosedStaticThresholds D}
    (h₁ : ClosedStaticStrategyRefines T U) (h₂ : ClosedStaticStrategyRefines U W) :
    ClosedStaticStrategyRefines T W where
  Nb_eq := h₁.Nb_eq.trans h₂.Nb_eq
  cw_eq := h₁.cw_eq.trans h₂.cw_eq
  I₁_eq := h₁.I₁_eq.trans h₂.I₁_eq
  LmaxLow_eq := h₁.LmaxLow_eq.trans h₂.LmaxLow_eq
  endpointUp_eq := h₁.endpointUp_eq.trans h₂.endpointUp_eq
  circleUp_le := fun _ _ _ _ _ => (h₁.circleUp_le _ _ _ _ _).trans (h₂.circleUp_le _ _ _ _ _)
  threshold_le_threeSplittingExclusionThreshold := h₁.threshold_le_threeSplittingExclusionThreshold.trans h₂.threshold_le_threeSplittingExclusionThreshold
  β₂Up_le := fun _ _ _ => (h₁.β₂Up_le _ _ _).trans (h₂.β₂Up_le _ _ _)
  ΔLow_ge := fun _ _ _ _ => (h₂.ΔLow_ge _ _ _ _).trans (h₁.ΔLow_ge _ _ _ _)
  errorsUp_le := fun _ _ _ => (h₁.errorsUp_le _ _ _).trans (h₂.errorsUp_le _ _ _)
  sectionUp_le := fun _ _ _ _ => (h₁.sectionUp_le _ _ _ _).trans (h₂.sectionUp_le _ _ _ _)
  coarseBorderBound_le := fun _ _ _ _ _ => (h₁.coarseBorderBound_le _ _ _ _ _).trans (h₂.coarseBorderBound_le _ _ _ _ _)
  σcolUp_le := fun _ _ _ _ _ _ _ =>
    (h₁.σcolUp_le _ _ _ _ _ _ _).trans (h₂.σcolUp_le _ _ _ _ _ _ _)
  scaleUp_le := fun _ _ _ _ => (h₁.scaleUp_le _ _ _ _).trans (h₂.scaleUp_le _ _ _ _)
  wUp_le := fun _ _ _ _ _ => (h₁.wUp_le _ _ _ _ _).trans (h₂.wUp_le _ _ _ _ _)
  splitUp_le := fun _ _ _ _ _ => (h₁.splitUp_le _ _ _ _ _).trans (h₂.splitUp_le _ _ _ _ _)
  β₁Up_le := fun _ _ _ _ _ _ => (h₁.β₁Up_le _ _ _ _ _ _).trans (h₂.β₁Up_le _ _ _ _ _ _)
  T₀Low_ge := fun _ _ _ _ _ _ _ => (h₂.T₀Low_ge _ _ _ _ _ _ _).trans (h₁.T₀Low_ge _ _ _ _ _ _ _)
  tailLow_ge := fun _ _ _ _ _ _ _ =>
    (h₂.tailLow_ge _ _ _ _ _ _ _).trans (h₁.tailLow_ge _ _ _ _ _ _ _)

theorem ClosedStaticRegister.chainCaps {D : ClosedEarlyData} {U T : ClosedStaticThresholds D}
    {σf η₂f γ₀f ηcf θf : ClosedStage D → ℝ → ℝ}
    {η₁f Lc₁f η₀₁f θsf Lc₂f η₀₂f : ClosedStage D → ℝ → ℝ → ℝ}
    (h : ClosedStrategyBelow T (U.withChainCaps σf η₂f γ₀f ηcf θf η₁f Lc₁f η₀₁f θsf Lc₂f
      η₀₂f))
    (R : ClosedStaticRegister D T)
    (hσ : 0 < σf R.stage (R.later.excl.β₃ / 3)) (hη₂ : 0 < η₂f R.stage (R.later.excl.β₃ / 3))
    (hγ₀ : 0 < γ₀f R.stage (R.later.excl.β₃ / 3)) (hηc : 0 < ηcf R.stage (R.later.excl.β₃ / 3))
    (hθ : 0 < θf R.stage (R.later.excl.β₃ / 3))
    (hη₁ : 0 < η₁f R.stage (R.later.excl.β₃ / 3) R.later.excl.Δ)
    (hη₀₁ : 0 < η₀₁f R.stage R.later.excl.Δ R.later.excl.β₂)
    (hθs : 0 < θsf R.stage R.later.excl.Δ R.later.excl.β₂)
    (hη₀₂ : 0 < η₀₂f R.stage R.later.excl.Δ R.later.excl.β₂) :
    R.later.excl.β₃ < 1 ∧ 3 * R.later.excl.β₂ ≤ σf R.stage (R.later.excl.β₃ / 3) ∧
      R.later.excl.β₂ ≤ η₂f R.stage (R.later.excl.β₃ / 3) ∧
      R.later.circle.γ ≤ γ₀f R.stage (R.later.excl.β₃ / 3) ∧
      R.later.circle.γc ≤ γ₀f R.stage (R.later.excl.β₃ / 3) ∧ R.later.circle.γc ≤ 1 ∧
      R.later.circle.βc ≤ ηcf R.stage (R.later.excl.β₃ / 3) ∧
      (∀ x ∈ ({R.later.err.co.qe, R.later.err.co.qs, R.later.err.co.ve, R.later.err.co.ε,
          R.later.err.co.ζ, R.later.err.co.ε₀} : Set ℝ),
        x < chainErrCap (θf R.stage (R.later.excl.β₃ / 3))
          (θsf R.stage R.later.excl.Δ R.later.excl.β₂) (R.stage.e 1) R.later.excl.Δ) ∧
      R.later.err.bd.μ < chainSectionCap (θf R.stage (R.later.excl.β₃ / 3)) (R.stage.e 1)
        R.later.excl.Δ ∧
      R.later.split.b < min (η₁f R.stage (R.later.excl.β₃ / 3) R.later.excl.Δ)
        (η₀₁f R.stage R.later.excl.Δ R.later.excl.β₂) ∧
      R.later.split.β₁ < min (η₁f R.stage (R.later.excl.β₃ / 3) R.later.excl.Δ)
        (min (η₀₁f R.stage R.later.excl.Δ R.later.excl.β₂)
          (η₀₂f R.stage R.later.excl.Δ R.later.excl.β₂)) ∧
      (σf R.stage (R.later.excl.β₃ / 3))⁻¹ ≤ R.later.split.T₀ ∧
      Lc₁f R.stage R.later.excl.Δ R.later.excl.β₂ ≤ R.later.split.T₀ ∧
      Lc₂f R.stage R.later.excl.Δ R.later.excl.β₂ ≤ R.later.split.T₀ := by
  have hΔ := R.later.Δ_pos
  have he := R.stage.e_pos 1
  have hcu := h.circleUp_le R.stage R.later.excl.β₃ R.later.circle.θs R.later.circle.θe
    R.later.circle.θ₂
  change _ ≤ min _ (min (posOr _) (min (posOr _) 1)) at hcu
  rw [posOr_eq hγ₀, posOr_eq hηc] at hcu
  simp only [le_min_iff] at hcu
  obtain ⟨-, hcuγ, hcuη, hcu1⟩ := hcu
  have hγ : R.later.circle.γ < T.circleUp R.stage R.later.excl.β₃ R.later.circle.θs
      R.later.circle.θe R.later.circle.θ₂ := R.later.γ_lt.trans_le (min_le_right _ _)
  have hγc := R.later.γc_lt
  have hβc := R.later.βc_lt_circleUp
  have hbu := h.β₂Up_le R.stage R.later.circle.toPrefix R.later.excl.β₃
  change _ ≤ min _ (min (posOr _) (posOr _)) at hbu
  rw [posOr_eq (by positivity : 0 < σf R.stage (R.later.excl.β₃ / 3) / 3),
    posOr_eq hη₂] at hbu
  simp only [le_min_iff] at hbu
  obtain ⟨-, hbuσ, hbuη⟩ := hbu
  have hβ₂ : R.later.excl.β₂ < T.β₂Up R.stage R.later.circle.toPrefix R.later.excl.β₃ :=
    R.later.β₂_lt.trans_le (min_le_left _ _)
  have heu := h.errorsUp_le R.stage R.later.circle R.later.excl
  change _ ≤ min _ (posOr _) at heu
  rw [posOr_eq (chainErrCap_pos hθ hθs he hΔ)] at heu
  have heu' := heu.trans (min_le_right _ _)
  have hsu := h.sectionUp_le R.stage R.later.circle R.later.excl R.later.err.co
  change _ ≤ min _ (posOr _) at hsu
  rw [posOr_eq (chainSectionCap_pos hθ he hΔ)] at hsu
  have hpu := h.splitUp_le R.stage R.later.circle R.later.excl R.later.err R.later.scale
  change _ ≤ min _ (posOr _) at hpu
  rw [posOr_eq (lt_min hη₁ hη₀₁)] at hpu
  have hqu := h.β₁Up_le R.stage R.later.circle R.later.excl R.later.err R.later.scale
    R.later.split.b
  change _ ≤ min _ (posOr _) at hqu
  rw [posOr_eq (lt_min hη₁ (lt_min hη₀₁ hη₀₂))] at hqu
  have htu := h.T₀Low_ge R.stage R.later.circle R.later.excl R.later.err R.later.scale
    R.later.split.b R.later.split.β₁
  change max _ (max _ (max _ _)) ≤ _ at htu
  have hT₀ : T.T₀Low R.stage R.later.circle R.later.excl R.later.err R.later.scale
      R.later.split.b R.later.split.β₁ ≤ R.later.split.T₀ := (le_max_right _ _).trans R.later.T₀_ge
  simp only [max_le_iff] at htu
  obtain ⟨-, htσ, htL₁, htL₂⟩ := htu
  have hl := h.threshold_le_threeSplittingExclusionThreshold
  change _ ≤ min _ 1 at hl
  refine ⟨R.later.β₃_lt.trans_le (hl.trans (min_le_right _ _)), by linarith [hβ₂.trans_le hbuσ],
    (hβ₂.trans_le hbuη).le, (hγ.trans_le hcuγ).le, (hγc.trans_le hcuγ).le, (hγc.trans_le hcu1).le,
    (hβc.trans_le hcuη).le, ?_, (R.later.μ_lt.trans_le (min_le_right _ _)).trans_le
      (hsu.trans (min_le_right _ _)),
    (R.later.b_lt.trans_le (min_le_left _ _)).trans_le (hpu.trans (min_le_right _ _)),
    (R.later.β₁_lt.trans_le (min_le_left _ _)).trans_le (hqu.trans (min_le_right _ _)),
    htσ.trans hT₀, htL₁.trans hT₀, htL₂.trans hT₀⟩
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (R.later.qe_lt.trans_le (min_le_right _ _)).trans_le heu'
  · exact (R.later.qs_lt.trans_le (min_le_right _ _)).trans_le heu'
  · exact (R.later.ve_lt.trans_le (min_le_right _ _)).trans_le heu'
  · exact R.later.ε_lt.trans_le heu'
  · exact R.later.ζ_lt.trans_le heu'
  · exact (R.later.ε₀_lt.trans_le (min_le_right _ _)).trans_le heu'

end DifferentialGeometry.Geometry.Collapse
