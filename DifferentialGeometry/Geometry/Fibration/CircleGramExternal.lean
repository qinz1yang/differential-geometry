module

public import DifferentialGeometry.Geometry.Fibration.ConstantComparison
public import DifferentialGeometry.Analysis.InnerProductSpace.GramAdjoint

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

section Kernel

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

theorem gram_external_right_inverse (A : V →L[ℝ] F) {γ d : ℝ} (hγ : 0 ≤ γ) (hγd : γ ≤ d)
    (hd : d < 1 / 10) (hup : ∀ w : V, ‖w‖ = 1 → ‖A w‖ ≤ 1 + γ)
    (hlow : ∀ ξ : F, ‖ξ‖ = 1 → ∃ w : V, ‖w‖ = 1 ∧ 1 - d < inner ℝ (A w) ξ) :
    (∀ ξ : F, ‖ξ‖ = 1 → 9 / 10 < ‖ContinuousLinearMap.adjoint A ξ‖) ∧
    ∃ R : F →L[ℝ] V, A.comp R = ContinuousLinearMap.id ℝ F ∧ ‖R‖ ≤ 1 / (1 - d) ∧ ‖R‖ < 2 := by
  have hd0 : 0 ≤ d := hγ.trans hγd
  obtain ⟨hsv, hG⟩ := gram_external_kernel A hγ hγd (by linarith) hup hlow
  have hlow' := gram_adjoint_lower A hlow
  refine ⟨fun ξ hξ => ((hsv ξ hξ).1).trans_lt' (by linarith), ?_⟩
  set G := A.comp (ContinuousLinearMap.adjoint A) with hGdef
  have ht : ‖(1 : F →L[ℝ] F) - G‖ < 1 := by
    rw [norm_sub_rev]
    refine hG.trans_lt ?_
    nlinarith
  let u := Units.oneSub ((1 : F →L[ℝ] F) - G) ht
  have hu : (u : F →L[ℝ] F) = G := by
    simp only [u, Units.val_oneSub, sub_sub_cancel]
  refine ⟨(ContinuousLinearMap.adjoint A).comp (↑u⁻¹ : F →L[ℝ] F), ?_, ?_⟩
  · rw [← ContinuousLinearMap.comp_assoc, ← hGdef, ← hu, ← ContinuousLinearMap.mul_def,
      Units.mul_inv, ContinuousLinearMap.one_def]
  have h1d : 0 < 1 - d := by linarith
  have hR : ‖(ContinuousLinearMap.adjoint A).comp (↑u⁻¹ : F →L[ℝ] F)‖ ≤ 1 / (1 - d) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ => ?_
    set y := (↑u⁻¹ : F →L[ℝ] F) ξ with hy
    have hGy : G y = ξ := by
      rw [hy, ← hu, ← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self]
    rw [ContinuousLinearMap.comp_apply, ← hy]
    set z := ContinuousLinearMap.adjoint A y with hz
    have h1 : ‖z‖ ^ 2 = inner ℝ ξ y := by
      rw [← real_inner_self_eq_norm_sq, hz, ContinuousLinearMap.adjoint_inner_right, ← hGy,
        hGdef, ContinuousLinearMap.comp_apply]
    have h2 : inner ℝ ξ y ≤ ‖ξ‖ * ‖y‖ := real_inner_le_norm _ _
    have h3 : (1 - d) * ‖y‖ ≤ ‖z‖ := hlow' y
    have hz0 := norm_nonneg z
    have hξ0 := norm_nonneg ξ
    have hy0 := norm_nonneg y
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ h1d]
    rcases eq_or_ne ‖z‖ 0 with h0 | h0
    · rw [h0, zero_mul]; exact hξ0
    have hzpos : 0 < ‖z‖ := lt_of_le_of_ne hz0 (Ne.symm h0)
    have h4 : (1 - d) * ‖z‖ ^ 2 ≤ ‖ξ‖ * ‖z‖ := by
      have := mul_le_mul_of_nonneg_left h3 hξ0
      nlinarith
    have h5 : ‖z‖ * ((1 - d) * ‖z‖) ≤ ‖z‖ * ‖ξ‖ := by nlinarith
    have := le_of_mul_le_mul_left h5 hzpos
    linarith
  refine ⟨hR, hR.trans_lt ?_⟩
  rw [div_lt_iff₀ h1d]
  linarith

end Kernel

section Binding

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

theorem circle_split_error_nonneg
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    {j : X} (hj : j ∈ P.circle.centres) : 0 ≤ β 2 := by
  let Aj := P.circleAdapted j hj
  let _ := Aj.instY
  exact (@KleinerLottApprox.error_pos X _ (mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))) _ _ _ _
    Aj.split).le

theorem gram_unit
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hβ : β 2 ≤ 1 / 10000000) {j : X} (hj : j ∈ P.circle.centres) {x : X}
    (hx : x ∈ ball j (200 * ρ j)) :
    letI := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    (∀ w : TangentSpace 𝓘(ℝ, E3) x, ‖w‖ = 1 →
      ‖mvfderiv 𝓘(ℝ, E3) (cgpCircleCoord P.toLocalChartFamily j hj) x w‖ ≤ 1 + γ) ∧
    ∀ ξ : ℝ², ‖ξ‖ = 1 → ∃ w : TangentSpace 𝓘(ℝ, E3) x, ‖w‖ = 1 ∧
      1 - (γ + β 2) <
        inner ℝ (mvfderiv 𝓘(ℝ, E3) (cgpCircleCoord P.toLocalChartFamily j hj) x w) ξ := by
  let := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  have hγ0 := circle_quality_nonneg P hj
  obtain ⟨hup, hlow⟩ := gram P hγ0 hβ hj hx
  have hiff : ∀ w : TangentSpace 𝓘(ℝ, E3) x, ‖w‖ = 1 ↔ (ρ j)⁻¹ ^ 2 * g.inner x w w = 1 := by
    intro w
    have h : ‖w‖ ^ 2 = (ρ j)⁻¹ ^ 2 * g.inner x w w := by
      rw [← real_inner_self_eq_norm_sq]
      rfl
    rw [← h]
    constructor
    · intro hw; rw [hw]; norm_num
    · intro hw; exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) (by norm_num)).mp hw
  refine ⟨fun w hw => hup w ((hiff w).mp hw), fun ξ hξ => ?_⟩
  obtain ⟨w, hw, -, hlt⟩ := hlow ξ hξ
  exact ⟨w, (hiff w).mpr hw, hlt⟩

theorem gram_explicit
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1) {j : X} (hj : j ∈ P.circle.centres) {x : X}
    (hx : x ∈ ball j (200 * ρ j)) :
    letI := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    (∀ ξ : ℝ², ‖ξ‖ = 1 →
      1 - (γ + β 2) ≤ ‖ContinuousLinearMap.adjoint
          (mvfderiv 𝓘(ℝ, E3) (cgpCircleCoord P.toLocalChartFamily j hj) x) ξ‖ ∧
        ‖ContinuousLinearMap.adjoint
          (mvfderiv 𝓘(ℝ, E3) (cgpCircleCoord P.toLocalChartFamily j hj) x) ξ‖ ≤ 1 + γ) ∧
    ‖(mvfderiv 𝓘(ℝ, E3) (cgpCircleCoord P.toLocalChartFamily j hj) x).comp
        (ContinuousLinearMap.adjoint
          (mvfderiv 𝓘(ℝ, E3) (cgpCircleCoord P.toLocalChartFamily j hj) x)) -
      ContinuousLinearMap.id ℝ ℝ²‖ ≤ 2 * (γ + β 2) + (γ + β 2) ^ 2 := by
  let := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  have hγ0 := circle_quality_nonneg P hj
  have hβ0 := circle_split_error_nonneg P hj
  obtain ⟨hup, hlow⟩ := gram_unit P hβ hj hx
  exact gram_external_kernel _ hγ0 (by linarith) hd hup hlow

theorem gram_external
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    {γT : ℝ} (hγT : 0 < γT) (hγT1 : γT ≤ 1) (hγ : γ ≤ γT / 20) (hβ : β 2 ≤ 1 / 10000000)
    (hβT : β 2 ≤ γT / 20) {j : X} (hj : j ∈ P.circle.centres) {x : X}
    (hx : x ∈ ball j (200 * ρ j)) :
    letI := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    ‖(mvfderiv 𝓘(ℝ, E3) (cgpCircleCoord P.toLocalChartFamily j hj) x).comp
        (ContinuousLinearMap.adjoint
          (mvfderiv 𝓘(ℝ, E3) (cgpCircleCoord P.toLocalChartFamily j hj) x)) -
      ContinuousLinearMap.id ℝ ℝ²‖ < γT / 4 := by
  let := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  have hγ0 := circle_quality_nonneg P hj
  have hβ0 := circle_split_error_nonneg P hj
  have hd : γ + β 2 < 1 := by linarith
  exact (gram_explicit P hβ hd hj hx).2.trans_lt
    (gram_external_budget hγ0 hβ0 hγ hβT hγT hγT1)

theorem gram_right_inverse
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10) {j : X} (hj : j ∈ P.circle.centres) {x : X}
    (hx : x ∈ ball j (200 * ρ j)) :
    letI := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    (∀ ξ : ℝ², ‖ξ‖ = 1 → 9 / 10 < ‖ContinuousLinearMap.adjoint
          (mvfderiv 𝓘(ℝ, E3) (cgpCircleCoord P.toLocalChartFamily j hj) x) ξ‖) ∧
    ∃ R : ℝ² →L[ℝ] TangentSpace 𝓘(ℝ, E3) x,
      (mvfderiv 𝓘(ℝ, E3) (cgpCircleCoord P.toLocalChartFamily j hj) x).comp R =
        ContinuousLinearMap.id ℝ ℝ² ∧ ‖R‖ ≤ 1 / (1 - (γ + β 2)) ∧ ‖R‖ < 2 := by
  let := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  have hγ0 := circle_quality_nonneg P hj
  have hβ0 := circle_split_error_nonneg P hj
  obtain ⟨hup, hlow⟩ := gram_unit P hβ hj hx
  exact gram_external_right_inverse _ hγ0 (by linarith) hd hup hlow

end Binding

end DifferentialGeometry.Geometry.Collapse
