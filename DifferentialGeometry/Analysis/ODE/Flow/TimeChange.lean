module

public import DifferentialGeometry.Analysis.ODE.Flow.IntegralCurveTransport

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Analysis.ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable {I : ModelWithCorners ℝ E H}

theorem exists_strictMono_comp_eq_of_smul [IsManifold I ∞ M]
    [BoundarylessManifold I M] [T2Space M]
    {V V' : (x : M) → TangentSpace I x}
    (_hV : ContMDiff I I.tangent 1
      (fun x => (⟨x, V x⟩ : TangentBundle I M)))
    (hV' : ContMDiff I I.tangent 1
      (fun x => (⟨x, V' x⟩ : TangentBundle I M)))
    {γ δ : ℝ → M} (hγ : IsMIntegralCurve γ V) (hδ : IsMIntegralCurve δ V')
    (h0 : δ 0 = γ 0) {φ : M → ℝ} (hφ : Continuous φ) {m M₀ : ℝ} (hm : 0 < m)
    (hφb : ∀ x, m ≤ φ x ∧ φ x ≤ M₀)
    (hVsmul : ∀ x, V' x = φ x • V x) :
    ∃ σ : ℝ → ℝ, StrictMono σ ∧ σ 0 = 0 ∧ Function.Surjective σ ∧ δ = γ ∘ σ := by
  have hγc : Continuous γ := hγ.continuous
  have hφpos : ∀ y, 0 < φ y := fun y => hm.trans_le (hφb y).1
  set ψ : ℝ → ℝ := fun u => (φ (γ u))⁻¹ with hψdef
  have hψc : Continuous ψ := (hφ.comp hγc).inv₀ fun u => (hφpos _).ne'
  have hψpos : ∀ u, 0 < ψ u := fun u => inv_pos.2 (hφpos _)
  have hψlow : ∀ u, M₀⁻¹ ≤ ψ u := fun u =>
    inv_anti₀ (hφpos _) (hφb _).2
  set θ : ℝ → ℝ := fun u => ∫ v in (0 : ℝ)..u, ψ v with hθdef
  have hθ : ∀ u, HasDerivAt θ (ψ u) u := fun u =>
    intervalIntegral.integral_hasDerivAt_right (hψc.intervalIntegrable _ _)
      (hψc.stronglyMeasurableAtFilter _ _) hψc.continuousAt
  have hθ0 : θ 0 = 0 := by simp [hθdef]
  have hθmono : StrictMono θ := strictMono_of_deriv_pos fun u => by
    rw [(hθ u).deriv]
    exact hψpos u
  have hθc : Continuous θ := continuous_iff_continuousAt.2 fun u => (hθ u).continuousAt
  have hθdiff : Differentiable ℝ θ := fun u => (hθ u).differentiableAt
  have hlow : ∀ u v, u ≤ v → M₀⁻¹ * (v - u) ≤ θ v - θ u := fun u v huv =>
    Convex.mul_sub_le_image_sub_of_le_deriv convex_univ hθc.continuousOn
      hθdiff.differentiableOn (fun w _ => by rw [(hθ w).deriv]; exact hψlow w) u (mem_univ _)
      v (mem_univ _) huv
  have hM₀ : 0 < M₀ := hm.trans_le ((hφb (γ 0)).1.trans (hφb (γ 0)).2)
  have hM₀inv : 0 < M₀⁻¹ := inv_pos.2 hM₀
  have htop : Tendsto θ atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop hM₀inv)
    filter_upwards [eventually_ge_atTop 0] with u hu
    have := hlow 0 u hu
    rw [hθ0] at this
    simpa using this
  have hbot : Tendsto θ atBot atBot := by
    refine tendsto_atBot_mono' atBot ?_ (tendsto_id.const_mul_atBot hM₀inv)
    filter_upwards [eventually_le_atBot 0] with u hu
    have := hlow u 0 hu
    rw [hθ0] at this
    simp only [id]
    linarith
  have hsurj : Function.Surjective θ := hθc.surjective htop hbot
  set e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective θ hθmono hsurj with he
  have he_apply : ∀ u, e u = θ u := fun u => rfl
  set σ : ℝ → ℝ := fun s => e.symm s with hσdef
  have hσθ : ∀ s, θ (σ s) = s := fun s => by
    rw [← he_apply]
    exact e.apply_symm_apply s
  have hσ0 : σ 0 = 0 := hθmono.injective (by rw [hσθ 0, hθ0])
  have hσmono : StrictMono σ := e.symm.strictMono
  have hσsurj : Function.Surjective σ := e.symm.surjective
  have hσc : Continuous σ := e.symm.continuous
  have hσderiv : ∀ s, HasDerivAt σ (φ (γ (σ s))) s := by
    intro s
    have h := HasDerivAt.of_local_left_inverse hσc.continuousAt (hθ (σ s)) (hψpos _).ne'
      (Eventually.of_forall hσθ)
    simpa [hψdef] using h
  set δ' : ℝ → M := fun s => γ (σ s) with hδ'def
  have hδ' : IsMIntegralCurve δ' V' := by
    intro s
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) I γ (σ s)
        ((1 : ℝ →L[ℝ] ℝ).smulRight (V (γ (σ s)))) := hγ (σ s)
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) σ s
        ((1 : ℝ →L[ℝ] ℝ).smulRight (φ (γ (σ s)))) :=
      (hasDerivAt_iff_hasFDerivAt.1 (hσderiv s)).hasMFDerivAt
    have h3 := h1.comp s h2
    have heq : ((1 : ℝ →L[ℝ] ℝ).smulRight (V (γ (σ s)))).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (φ (γ (σ s)))) =
        (1 : ℝ →L[ℝ] ℝ).smulRight (V' (δ' s)) := by
      apply ContinuousLinearMap.ext
      intro r
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
        one_apply_eq_self, hδ'def, hVsmul, smul_smul]
      rfl
    rw [← heq]
    exact h3
  have hflow : δ = δ' :=
    integralCurve_eq_of_agree V' hV' hδ hδ' (t₀ := 0) (by
      change δ 0 = γ (σ 0)
      rw [hσ0, h0])
  exact ⟨σ, hσmono, hσ0, hσsurj, by simpa [hδ'def, Function.comp_def] using hflow⟩

end DifferentialGeometry.Analysis.ODE
