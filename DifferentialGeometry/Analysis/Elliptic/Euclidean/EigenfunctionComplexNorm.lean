module

public import DifferentialGeometry.Analysis.Elliptic.Euclidean.EigenfunctionComplex
public import Mathlib.Analysis.InnerProductSpace.Dual

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory
open scoped ContDiff

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

theorem clm_complex_apply (L : ℂ →L[ℝ] ℝ) (z : ℂ) : L z = z.re * L 1 + z.im * L Complex.I := by
  have h : z = (z.re : ℝ) • (1 : ℂ) + (z.im : ℝ) • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [h]
  rw [map_add, map_smul, map_smul]
  rfl

theorem norm_sq_clm_complex (L : ℂ →L[ℝ] ℝ) :
    ‖L‖ ^ 2 = (L 1) ^ 2 + (L Complex.I) ^ 2 := by
  simpa using OrthonormalBasis.norm_dual Complex.orthonormalBasisOneI L

theorem integrable_gradSq {Ω : Set ℂ} {φ : ℂ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) :
    Integrable (fun z => ‖fderiv ℝ φ z‖ ^ 2) (volume.restrict Ω) := by
  have hcont : Continuous (fun z => ‖fderiv ℝ φ z‖ ^ 2) :=
    ((hφ.continuous_fderiv (by simp)).norm).pow 2
  have hcs : HasCompactSupport (fun z => ‖fderiv ℝ φ z‖ ^ 2) :=
    (hc.fderiv (𝕜 := ℝ)).norm.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  exact (hcont.integrable_of_hasCompactSupport hcs).restrict

theorem integrable_weight_sq_complex {Ω U : Set ℂ} (hU : IsOpen U) (hΩU : Ω ⊆ U)
    {W : ℂ → ℝ} (hW : ContinuousOn W U) {φ : ℂ → ℝ} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) :
    Integrable (fun z => W z * φ z ^ 2) (volume.restrict Ω) := by
  have hcont : Continuous (fun z => W z * φ z ^ 2) := by
    rw [← continuousOn_univ]
    have h1 : ContinuousOn (fun z => W z * φ z ^ 2) U := hW.mul (hφ.pow 2).continuousOn
    have h2 : ContinuousOn (fun z => W z * φ z ^ 2) (tsupport φ)ᶜ := by
      refine continuousOn_const.congr (fun z hz => ?_) (f := fun _ => (0 : ℝ))
      have : φ z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [this]
    have hcover : (Set.univ : Set ℂ) ⊆ U ∪ (tsupport φ)ᶜ := by
      intro z _
      by_cases hz : z ∈ tsupport φ
      · exact Or.inl (hΩU (hs hz))
      · exact Or.inr hz
    exact (h1.union_of_isOpen h2 hU (isClosed_tsupport φ).isOpen_compl).mono hcover
  have hcs : HasCompactSupport (fun z => W z * φ z ^ 2) := by
    apply hc.mono
    intro z hz
    by_contra h
    apply hz
    have : φ z = 0 := Function.notMem_support.mp h
    simp [this]
  exact (hcont.integrable_of_hasCompactSupport hcs).restrict

theorem integral_norm_form {Ω U : Set ℂ} (hU : IsOpen U) (hΩU : Ω ⊆ U)
    {W : ℂ → ℝ} (hW : ContinuousOn W U) {φ : ℂ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) :
    (∫ z in Ω, (‖fderiv ℝ φ z‖ ^ 2 + W z * φ z ^ 2)) =
      (∫ z in Ω, ((fderiv ℝ φ z 1) ^ 2 + (fderiv ℝ φ z Complex.I) ^ 2)) +
        ∫ z in Ω, W z * φ z ^ 2 := by
  rw [integral_add (integrable_gradSq hφ hc)
    (integrable_weight_sq_complex hU hΩU hW hφ.continuous hc hs)]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  exact norm_sq_clm_complex _

theorem exists_positive_first_eigenfunction_complex_norm
    {Ω U : Set ℂ} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : IsPreconnected Ω)
    (hne : Ω.Nonempty) (hU : IsOpen U) (hΩU : closure Ω ⊆ U) {ρ W : ℂ → ℝ}
    (hρs : ContDiffOn ℝ (⊤ : ℕ∞) ρ U) (hWs : ContDiffOn ℝ (⊤ : ℕ∞) W U)
    (hρpos : ∀ z ∈ closure Ω, 0 < ρ z)
    (hstab : ∀ φ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      0 ≤ ∫ z in Ω, (‖fderiv ℝ φ z‖ ^ 2 + W z * φ z ^ 2)) :
    ∃ (u : ℂ → ℝ) (μ : ℝ), ContDiffOn ℝ (⊤ : ℕ∞) u Ω ∧ (∀ z ∈ Ω, 0 < u z) ∧ 0 ≤ μ ∧
      (∫ z in Ω, ρ z * u z ^ 2) = 1 ∧
      (∀ z ∈ Ω, -Laplacian.laplacian u z + W z * u z = μ * ρ z * u z) ∧
      ∀ φ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        μ * (∫ z in Ω, ρ z * φ z ^ 2) ≤ ∫ z in Ω, (‖fderiv ℝ φ z‖ ^ 2 + W z * φ z ^ 2) := by
  have hΩU' : Ω ⊆ U := subset_closure.trans hΩU
  have hWc : ContinuousOn W U := hWs.continuousOn
  obtain ⟨u, μ, hu, hpos, hμ, hN, hEq, hmin⟩ :=
    exists_positive_first_eigenfunction_complex hΩ hΩb hΩc hne hU hΩU hρs hWs hρpos
      (fun φ h1 h2 h3 => by
        have := hstab φ h1 h2 h3
        rwa [integral_norm_form hU hΩU' hWc h1 h2 h3] at this)
  refine ⟨u, μ, hu, hpos, hμ, hN, hEq, fun φ h1 h2 h3 => ?_⟩
  rw [integral_norm_form hU hΩU' hWc h1 h2 h3]
  exact hmin φ h1 h2 h3

end DifferentialGeometry.Analysis.Sobolev.Euclidean

namespace DifferentialGeometry.Analysis

open DifferentialGeometry.Analysis.Sobolev.Euclidean

theorem norm_cplxEquiv_symm (w : EuclideanSpace ℝ (Fin 2)) : ‖cplxEquiv.symm w‖ = ‖w‖ :=
  cplxEquiv.symm.norm_map w

end DifferentialGeometry.Analysis
