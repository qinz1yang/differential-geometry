module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import DifferentialGeometry.Analysis.Calculus.FixedJointCutoffNetwork
public import DifferentialGeometry.Analysis.Calculus.FreezeScale
public import DifferentialGeometry.Analysis.Calculus.NormalizedScale
public import DifferentialGeometry.Analysis.Calculus.ScaledCutoffBlock
public import DifferentialGeometry.Analysis.Calculus.SparseOrthogonalBlockApplicationsSol

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric
open scoped ContDiff Topology InnerProductSpace

namespace DifferentialGeometry.Analysis

open DifferentialGeometry.Analysis

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem finite_scaled_cutoff_c1 {ι : Type*} [Fintype ι]
    (φ : ι → E → ℝ) (s : ι → ℝ) {s₀ C L₁ L₂ ε L : ℝ}
    (hs₀ : 0 < s₀) (hs : ∀ j, s₀ ≤ s j) (hC : 0 ≤ C)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hε : 0 ≤ ε) (hL : 0 ≤ L)
    (hφ : ∀ j, ContDiff ℝ 2 (φ j)) (hvalue : ∀ j y, φ j y ∈ Icc 0 1)
    (hsupport : ∀ j, tsupport (φ j) ⊆ closedBall 0 C)
    (hfirst : ∀ j y, ‖fderiv ℝ (φ j) y‖ ≤ L₁)
    (hsecond : ∀ j y, ‖fderiv ℝ (fderiv ℝ (φ j)) y‖ ≤ L₂)
    (U V₀ : ι → V → E) (x : V)
    (hU : ∀ j, DifferentiableAt ℝ (U j) x)
    (hV : ∀ j, DifferentiableAt ℝ (V₀ j) x)
    (hclose : ∀ j, ‖U j x - V₀ j x‖ ≤ ε)
    (hDclose : ∀ j, ‖fderiv ℝ (U j) x - fderiv ℝ (V₀ j) x‖ ≤ ε)
    (hDV : ∀ j, ‖fderiv ℝ (V₀ j) x‖ ≤ L) :
    let F : V → PiLp 2 (fun _ : ι => WithLp 2 (E × ℝ)) :=
      fun y => WithLp.toLp 2 (fun j => scaledCutoffBlock (s j) (φ j) (U j y))
    let G : V → PiLp 2 (fun _ : ι => WithLp 2 (E × ℝ)) :=
      fun y => WithLp.toLp 2 (fun j => scaledCutoffBlock (s j) (φ j) (V₀ j y))
    max ‖F x - G x‖ ‖fderiv ℝ F x - fderiv ℝ G x‖ ≤
      Real.sqrt (Fintype.card ι) *
        ((1 + (C + 1) * L₁ + (2 * L₁ + (C + 1) * L₂) / s₀ * L) * ε) := by
  dsimp only
  let c := (1 + (C + 1) * L₁ + (2 * L₁ + (C + 1) * L₂) / s₀ * L) * ε
  have hC₁ : 0 ≤ C + 1 := add_nonneg hC zero_le_one
  have hnum : 0 ≤ 2 * L₁ + (C + 1) * L₂ :=
    add_nonneg (mul_nonneg zero_le_two hL₁) (mul_nonneg hC₁ hL₂)
  have hc : 0 ≤ c :=
    mul_nonneg (add_nonneg (add_nonneg zero_le_one (mul_nonneg hC₁ hL₁))
      (mul_nonneg (div_nonneg hnum hs₀.le) hL)) hε
  have hblock (j : ι) := scaledCutoffBlock_c1_comp_sub_le (hφ j)
    (hs₀.trans_le (hs j)) hC hL₁ hL₂ (hvalue j) (hsupport j) (hfirst j) (hsecond j)
    (hU j) (hV j) hε hL (hclose j) (hDclose j) (hDV j)
  have hbound (j : ι) :
      (1 + (C + 1) * L₁ + (2 * L₁ + (C + 1) * L₂) / s j * L) * ε ≤ c := by
    apply mul_le_mul_of_nonneg_right _ hε
    apply add_le_add_right _ _
    apply mul_le_mul_of_nonneg_right _ hL
    exact div_le_div_of_nonneg_left hnum hs₀ (hs j)
  have hdiff (U₀ : ι → V → E) (hU₀ : ∀ j, DifferentiableAt ℝ (U₀ j) x) :
      DifferentiableAt ℝ (fun y => WithLp.toLp 2
        (fun j => scaledCutoffBlock (s j) (φ j) (U₀ j y))) x := by
    apply (differentiableAt_piLp 2).mpr
    intro j
    exact ((contDiff_scaledCutoffBlock (hφ j) (s j)).differentiable (by norm_num))
      |>.differentiableAt.comp x (hU₀ j)
  have h := c1_dist_le_of_blocks _ _ (hdiff U hU) (hdiff V₀ hV) hc
    (fun j => (le_max_left _ _).trans ((hblock j).trans (hbound j)))
    (fun j => (le_max_right _ _).trans ((hblock j).trans (hbound j)))
  exact max_le h.1 h.2

theorem finite_joint_cutoff_c1_on {ι : Type*} [Fintype ι] {Δ : ℝ} (hΔ : 1 ≤ Δ)
    (s : ι → ℝ) (hs : ∀ j, s j ∈ Icc (1 / 2) 2)
    (u : ι → E →L[ℝ] ℝ) (v : E →L[ℝ] ℝ) (hu : ∀ j, ‖u j‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (U V₀ : V → E) (D : Set V) {ε L : ℝ} (hε : 0 ≤ ε) (hL : 0 ≤ L)
    (hU : ∀ x ∈ D, DifferentiableAt ℝ U x)
    (hV : ∀ x ∈ D, DifferentiableAt ℝ V₀ x)
    (hclose : ∀ x ∈ D, ‖U x - V₀ x‖ ≤ ε)
    (hDclose : ∀ x ∈ D, ‖fderiv ℝ U x - fderiv ℝ V₀ x‖ ≤ ε)
    (hDV : ∀ x ∈ D, ‖fderiv ℝ V₀ x‖ ≤ L) :
    let N : ℝ := (Fintype.card ι : ℝ) + 1
    let K := 10 * N ^ 2 * edgeProfileDerivativeBound ^ 3
    let W := fixedJointCutoffNetwork Δ s u v
    ContDiff ℝ ∞ W ∧ ∀ x ∈ D,
      max ‖W (U x) - W (V₀ x)‖ ‖fderiv ℝ (W ∘ U) x - fderiv ℝ (W ∘ V₀) x‖ ≤
        (Real.sqrt N * (2 + 20 * K) + (24 * Real.sqrt N * K / Δ) * L) * ε := by
  refine ⟨contDiff_fixedJointCutoffNetwork Δ s u v, ?_⟩
  intro x hx
  exact fixedJointCutoffNetwork_c1_comp_sub_le hΔ s hs u v hu hv (hU x hx) (hV x hx)
    hε hL (hclose x hx) (hDclose x hx) (hDV x hx)

theorem freeze_scale_bounds (ρ : V → ℝ) {Λ : NNReal}
    (hρ : LipschitzWith Λ ρ) {p x : V} (hp : ρ p = 1)
    {L Δ A C D₁ B : ℝ} (hx : x ∈ ball p L) (hsmall : L * Λ ≤ 1 / 2)
    (F : V → E) (u : V → ℝ) (hρd : DifferentiableAt ℝ ρ x)
    (hF : DifferentiableAt ℝ F x) (hu : DifferentiableAt ℝ u x)
    (hvalue : ‖F x‖ ≤ B * Δ) (hDF : ‖fderiv ℝ F x‖ ≤ A)
    (huvalue : |u x| ≤ C * Δ) (hDu : ‖fderiv ℝ u x‖ ≤ D₁) :
    |ρ x - 1| ≤ L * Λ ∧ ρ x ∈ Icc (1 / 2) (3 / 2) ∧
      max ‖ρ x • F x - F x‖ ‖fderiv ℝ (fun y => ρ y • F y) x - fderiv ℝ F x‖ ≤
        Λ * ((L + 1) * B * Δ + L * A) ∧
      max |u x / ρ x - u x| ‖fderiv ℝ (fun y => u y / ρ y) x - fderiv ℝ u x‖ ≤
        Λ * ((2 * L + 4) * C * Δ + 2 * L * D₁) := by
  have hclose : |ρ x - 1| ≤ L * Λ := by
    have hh := hρ.dist_le_mul x p
    rw [Real.dist_eq, hp] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left (mem_ball.mp hx).le
      (NNReal.coe_nonneg Λ)).trans_eq (mul_comm _ _))
  have hd := norm_fderiv_le_of_lipschitz ℝ hρ (x₀ := x)
  refine ⟨hclose, ⟨?_, ?_⟩, ?_, ?_⟩
  · linarith only [hsmall, (abs_le.mp hclose).1]
  · linarith only [hsmall, (abs_le.mp hclose).2]
  · exact freeze_scale_product_c1_le hρd hF hclose hd hvalue hDF
  · exact freeze_scale_quotient_c1_le hρd hu hsmall hclose hd huvalue hDu

end DifferentialGeometry.Analysis

namespace DifferentialGeometry.Analysis

open Set Metric

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem normalized_scale_freeze_product {ρ : E → ℝ} {Λ : NNReal}
    (hρ : LipschitzWith Λ ρ) (p : E) (hp : 0 < ρ p) {L : ℝ}
    (hsmall : L * Λ ≤ 1 / 2) {F : E → H} {x : E}
    (hx : x ∈ closedBall (0 : E) L)
    (hσ : DifferentiableAt ℝ (fun y => ρ (p + ρ p • y) / ρ p) x)
    (hF : DifferentiableAt ℝ F x) {V Δ A : ℝ}
    (hvalue : ‖F x‖ ≤ V * Δ) (hDF : ‖fderiv ℝ F x‖ ≤ A) :
    let σ : E → ℝ := fun y => ρ (p + ρ p • y) / ρ p
    σ x ∈ Icc (1 / 2) (3 / 2) ∧
      max ‖σ x • F x - F x‖ ‖fderiv ℝ (fun y => σ y • F y) x - fderiv ℝ F x‖ ≤
        Λ * ((L + 1) * V * Δ + L * A) := by
  have h := (normalized_scale_in_affine_coordinates hρ p hp hsmall).2.2 x hx
  exact ⟨h.2.2, freeze_scale_product_c1_le hσ hF h.1 h.2.1 hvalue hDF⟩

theorem normalized_scale_freeze_quotient {ρ : E → ℝ} {Λ : NNReal}
    (hρ : LipschitzWith Λ ρ) (p : E) (hp : 0 < ρ p) {L : ℝ}
    (hsmall : L * Λ ≤ 1 / 2) {u : E → ℝ} {x : E}
    (hx : x ∈ closedBall (0 : E) L)
    (hσ : DifferentiableAt ℝ (fun y => ρ (p + ρ p • y) / ρ p) x)
    (hu : DifferentiableAt ℝ u x) {C Δ D : ℝ}
    (hvalue : |u x| ≤ C * Δ) (hDu : ‖fderiv ℝ u x‖ ≤ D) :
    let σ : E → ℝ := fun y => ρ (p + ρ p • y) / ρ p
    max |u x / σ x - u x| ‖fderiv ℝ (fun y => u y / σ y) x - fderiv ℝ u x‖ ≤
      Λ * ((2 * L + 4) * C * Δ + 2 * L * D) := by
  have h := (normalized_scale_in_affine_coordinates hρ p hp hsmall).2.2 x hx
  exact freeze_scale_quotient_c1_le hσ hu hsmall h.1 h.2.1 hvalue hDu

omit [NormedAddCommGroup H] [NormedSpace ℝ H] in
theorem scaledCutoffBlock_domain_c1_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    {s C L₁ L₂ : ℝ} (hs : 0 < s) (hC : 0 ≤ C) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hvalue : ∀ y, φ y ∈ Icc 0 1) (hsupport : tsupport φ ⊆ closedBall 0 C)
    (hfirst : ∀ y, ‖fderiv ℝ φ y‖ ≤ L₁)
    (hsecond : ∀ y, ‖fderiv ℝ (fderiv ℝ φ) y‖ ≤ L₂)
    (D : Set X) {U V : X → E} (hU : ∀ x ∈ D, DifferentiableAt ℝ U x)
    (hV : ∀ x ∈ D, DifferentiableAt ℝ V x) {ε L : ℝ} (hε : 0 ≤ ε) (hL : 0 ≤ L)
    (hclose : ∀ x ∈ D, ‖U x - V x‖ ≤ ε)
    (hDclose : ∀ x ∈ D, ‖fderiv ℝ U x - fderiv ℝ V x‖ ≤ ε)
    (hDV : ∀ x ∈ D, ‖fderiv ℝ V x‖ ≤ L) :
    ∀ x ∈ D, max ‖scaledCutoffBlock s φ (U x) - scaledCutoffBlock s φ (V x)‖
      ‖fderiv ℝ (scaledCutoffBlock s φ ∘ U) x - fderiv ℝ (scaledCutoffBlock s φ ∘ V) x‖ ≤
        (1 + (C + 1) * L₁ + (2 * L₁ + (C + 1) * L₂) / s * L) * ε := by
  intro x hx
  exact scaledCutoffBlock_c1_comp_sub_le hφ hs hC hL₁ hL₂ hvalue hsupport hfirst hsecond
    (hU x hx) (hV x hx) hε hL (hclose x hx) (hDclose x hx) (hDV x hx)

omit [NormedAddCommGroup H] [NormedSpace ℝ H] in
theorem fixedJointCutoffNetwork_c1_lipschitzOn {ι : Type*} [Fintype ι] {Δ : ℝ} (hΔ : 1 ≤ Δ)
    (s : ι → ℝ) (hs : ∀ i, s i ∈ Icc (1 / 2) 2)
    (u : ι → E →L[ℝ] ℝ) (v : E →L[ℝ] ℝ)
    (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {U V : X → E} (D : Set X)
    (hU : ∀ x ∈ D, DifferentiableAt ℝ U x) (hV : ∀ x ∈ D, DifferentiableAt ℝ V x)
    {ε L₀ : ℝ} (hε : 0 ≤ ε) (hL₀ : 0 ≤ L₀)
    (hclose : ∀ x ∈ D, ‖U x - V x‖ ≤ ε) (hDclose : ∀ x ∈ D, ‖fderiv ℝ U x - fderiv ℝ V x‖ ≤ ε)
    (hDV : ∀ x ∈ D, ‖fderiv ℝ V x‖ ≤ L₀) :
    let N : ℝ := (Fintype.card ι : ℝ) + 1
    let K := 10 * N ^ 2 * edgeProfileDerivativeBound ^ 3
    let W := fixedJointCutoffNetwork Δ s u v
    ∀ x ∈ D, max ‖W (U x) - W (V x)‖ ‖fderiv ℝ (W ∘ U) x - fderiv ℝ (W ∘ V) x‖ ≤
      (Real.sqrt N * (2 + 20 * K) + (24 * Real.sqrt N * K / Δ) * L₀) * ε := by
  dsimp only
  intro x hx
  exact fixedJointCutoffNetwork_c1_comp_sub_le hΔ s hs u v hu hv
    (hU x hx) (hV x hx) hε hL₀ (hclose x hx) (hDclose x hx) (hDV x hx)

omit [NormedAddCommGroup H] [NormedSpace ℝ H] in
theorem finite_scaledCutoffBlock_domain_c1_le {ι X : Type*} [Fintype ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    {s C L₁ L₂ : ℝ} (hs : 0 < s) (hC : 0 ≤ C) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hvalue : ∀ y, φ y ∈ Icc 0 1) (hsupport : tsupport φ ⊆ closedBall 0 C)
    (hfirst : ∀ y, ‖fderiv ℝ φ y‖ ≤ L₁)
    (hsecond : ∀ y, ‖fderiv ℝ (fderiv ℝ φ) y‖ ≤ L₂)
    (D : Set X) (U V : ι → X → E) (hU : ∀ i x, x ∈ D → DifferentiableAt ℝ (U i) x)
    (hV : ∀ i x, x ∈ D → DifferentiableAt ℝ (V i) x)
    {ε L : ℝ} (hε : 0 ≤ ε) (hL : 0 ≤ L)
    (hclose : ∀ i x, x ∈ D → ‖U i x - V i x‖ ≤ ε)
    (hDclose : ∀ i x, x ∈ D → ‖fderiv ℝ (U i) x - fderiv ℝ (V i) x‖ ≤ ε)
    (hDV : ∀ i x, x ∈ D → ‖fderiv ℝ (V i) x‖ ≤ L) :
    let F : X → PiLp 2 (fun _ : ι => WithLp 2 (E × ℝ)) :=
      fun x => WithLp.toLp 2 (fun i => scaledCutoffBlock s φ (U i x))
    let G : X → PiLp 2 (fun _ : ι => WithLp 2 (E × ℝ)) :=
      fun x => WithLp.toLp 2 (fun i => scaledCutoffBlock s φ (V i x))
    ∀ x ∈ D, max ‖F x - G x‖ ‖fderiv ℝ F x - fderiv ℝ G x‖ ≤
      Real.sqrt (Fintype.card ι : ℝ) *
        ((1 + (C + 1) * L₁ + (2 * L₁ + (C + 1) * L₂) / s * L) * ε) := by
  dsimp only
  intro x hx
  have hc : 0 ≤ (1 + (C + 1) * L₁ + (2 * L₁ + (C + 1) * L₂) / s * L) * ε := by positivity
  have hblock i := scaledCutoffBlock_domain_c1_le hφ hs hC hL₁ hL₂ hvalue hsupport hfirst hsecond D
    (hU i) (hV i) hε hL (hclose i) (hDclose i) (hDV i) x hx
  have hFu : DifferentiableAt ℝ
      (fun y : X => (WithLp.toLp 2 (fun i => scaledCutoffBlock s φ (U i y)) :
        PiLp 2 (fun _ : ι => WithLp 2 (E × ℝ)))) x := (differentiableAt_piLp 2).mpr (fun i =>
    ((contDiff_scaledCutoffBlock hφ s).differentiable (by norm_num)).differentiableAt.comp x (hU i x hx))
  have hGv : DifferentiableAt ℝ
      (fun y : X => (WithLp.toLp 2 (fun i => scaledCutoffBlock s φ (V i y)) :
        PiLp 2 (fun _ : ι => WithLp 2 (E × ℝ)))) x := (differentiableAt_piLp 2).mpr (fun i =>
    ((contDiff_scaledCutoffBlock hφ s).differentiable (by norm_num)).differentiableAt.comp x (hV i x hx))
  have h := c1_dist_le_of_blocks _ _ hFu hGv hc
    (fun i => (le_max_left _ _).trans (hblock i))
    (fun i => (le_max_right _ _).trans (hblock i))
  exact max_le h.1 h.2

end DifferentialGeometry.Analysis

namespace DifferentialGeometry.Analysis

open DifferentialGeometry.Analysis
open scoped _root_.Topology

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]

theorem orthogonalBlocks_sparse_modulus {f : ∀ i, E → F i}
    (hf : ∀ i, ContDiff ℝ 2 (f i)) (D : Set E) (hD : Convex ℝ D)
    (active : E → Finset ι) {N : ℕ} (hcard : ∀ x ∈ D, (active x).card ≤ N)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hfirst : ∀ x ∈ D, ∀ i ∈ active x, ‖fderiv ℝ (f i) x‖ ≤ A)
    (hsecond : ∀ x ∈ D, ∀ i ∈ active x, ‖fderiv ℝ (fderiv ℝ (f i)) x‖ ≤ B)
    (hzero : ∀ x ∈ D, ∀ i ∉ active x, f i =ᶠ[𝓝 x] 0) :
    (∀ x ∈ D, ‖fderiv ℝ (orthogonalBlocks f) x‖ ≤ Real.sqrt (N : ℝ) * A ∧
      ‖fderiv ℝ (fderiv ℝ (orthogonalBlocks f)) x‖ ≤ Real.sqrt (N : ℝ) * B) ∧
      ∀ x ∈ D, ∀ y ∈ D,
        ‖fderiv ℝ (orthogonalBlocks f) y - fderiv ℝ (orthogonalBlocks f) x‖ ≤
          Real.sqrt (N : ℝ) * B * ‖y - x‖ := by
  have hz₁ (x : E) (hx : x ∈ D) (i : ι) (hi : i ∉ active x) : fderiv ℝ (f i) x = 0 := by
    simpa using (hzero x hx i hi).fderiv_eq (𝕜 := ℝ)
  have hz₂ (x : E) (hx : x ∈ D) (i : ι) (hi : i ∉ active x) :
      fderiv ℝ (fderiv ℝ (f i)) x = 0 := by
    have h := ((hzero x hx i hi).fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
    simpa using h
  exact orthogonalBlocks_active_derivative_modulus hf D hD active hcard hA hB hfirst hsecond hz₁ hz₂

end DifferentialGeometry.Analysis
