module

public import DifferentialGeometry.Analysis.Calculus.CircleResolvent
public import DifferentialGeometry.Analysis.Calculus.IteratedDerivative.WeightedSumBounds
public import DifferentialGeometry.Analysis.InnerProductSpace.ComplexificationRealPart
public import DifferentialGeometry.Analysis.InnerProductSpace.SpectralComplexification
public import DifferentialGeometry.Analysis.InnerProductSpace.SpectralProjection
public import DifferentialGeometry.Analysis.InnerProductSpace.SpectralProjectionBounds
import all DifferentialGeometry.Analysis.InnerProductSpace.Complexification

public section

section

set_option autoImplicit false

noncomputable section

open Complex Metric
open scoped NNReal Topology

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

theorem ContDiffOn.starProjection_eigenspace_ball
    {f : E → H →L[ℂ] H} {s : Set E} {n : WithTop ℕ∞}
    (hf : ContDiffOn ℝ n f s) (hself : ∀ x ∈ s, (f x).toLinearMap.IsSymmetric)
    {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hc : ∀ x ∈ s, sphere c r ⊆ resolventSet ℂ (f x)) :
    ContDiffOn ℝ n (fun x =>
      (⨆ μ ∈ ball c r, Module.End.eigenspace (f x).toLinearMap μ).starProjection) s := by
  let : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  have hi := hf.circleIntegral_resolvent c r (by simpa only [abs_of_nonneg hr] using hc)
  have hj := hi.const_smul ((2 * ↑Real.pi * I : ℂ)⁻¹)
  apply hj.congr
  intro x hx
  exact (ContinuousLinearMap.circleIntegral_resolvent_eq_starProjection
    (f x) (hself x hx) hr (hc x hx)).symm

theorem DifferentiableAt.norm_fderiv_starProjection_eigenspace_ball_le
    {f : E → H →L[ℂ] H} {x : E} (hf : DifferentiableAt ℝ f x)
    (hself : ∀ᶠ y in 𝓝 x, (f y).toLinearMap.IsSymmetric)
    {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hc : sphere c r ⊆ resolventSet ℂ (f x)) (K : ℝ≥0)
    (hK : ∀ z ∈ sphere c r, ‖_root_.resolvent (f x) z‖ ≤ K) :
    ‖fderiv ℝ (fun y =>
      (⨆ μ ∈ ball c r, Module.End.eigenspace (f y).toLinearMap μ).starProjection) x‖ ≤
      r * (K : ℝ) ^ 2 * ‖fderiv ℝ f x‖ := by
  let : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  have hc' : sphere c |r| ⊆ resolventSet ℂ (f x) := by simpa only [abs_of_nonneg hr] using hc
  have hn := hf.continuousAt.eventually
    ((isOpen_setOf_circle_subset_resolventSet c r).mem_nhds hc')
  have heq : (fun y =>
      (⨆ μ ∈ ball c r, Module.End.eigenspace (f y).toLinearMap μ).starProjection)
      =ᶠ[𝓝 x] (fun y => (2 * ↑Real.pi * I : ℂ)⁻¹ •
        (∮ z in C(c, r), _root_.resolvent (f y) z)) := by
    filter_upwards [hself, hn] with y hy hcy
    exact (ContinuousLinearMap.circleIntegral_resolvent_eq_starProjection (f y) hy hr
      (by simpa only [abs_of_nonneg hr] using hcy)).symm
  rw [heq.fderiv_eq]
  simpa only [abs_of_nonneg hr] using hf.norm_fderiv_normalized_circleIntegral_resolvent_le
    c r hc' K (by simpa only [abs_of_nonneg hr] using hK)

theorem ContDiffOn.norm_iteratedFDeriv_starProjection_eigenspace_ball_le
    {U : Set E} (hU : IsOpen U) {f : E → H →L[ℂ] H} {m : ℕ}
    (hf : ContDiffOn ℝ m f U) (hself : ∀ y ∈ U, (f y).toLinearMap.IsSymmetric)
    {c : ℂ} {r : ℝ} (hr : 0 ≤ r) (hc : ∀ y ∈ U, sphere c r ⊆ resolventSet ℂ (f y))
    {x : E} (hx : x ∈ U) {δ σ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hσ : 0 ≤ σ)
    (K B : ℝ≥0) (hK : ∀ z ∈ sphere c r, ‖_root_.resolvent (f x) z‖ ≤ K)
    (hD : ∀ j, 1 ≤ j → j ≤ m → ‖iteratedFDeriv ℝ j f x‖ ≤ δ * B * σ ^ j) :
    ∀ n, 1 ≤ n → n ≤ m →
      ‖iteratedFDeriv ℝ n (fun y =>
        (⨆ μ ∈ ball c r, Module.End.eigenspace (f y).toLinearMap μ).starProjection) x‖ ≤
        r * δ * resolventDerivativeBound K B n * σ ^ n := by
  let : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  have heq : Set.EqOn (fun y =>
      (⨆ μ ∈ ball c r, Module.End.eigenspace (f y).toLinearMap μ).starProjection)
      (fun y => (2 * ↑Real.pi * I : ℂ)⁻¹ • (∮ z in C(c, r), _root_.resolvent (f y) z)) U := by
    intro y hy
    exact (ContinuousLinearMap.circleIntegral_resolvent_eq_starProjection (f y)
      (hself y hy) hr (hc y hy)).symm
  intro n hn hnm
  rw [← iteratedFDerivWithin_of_isOpen n hU hx, iteratedFDerivWithin_congr heq hx n,
    iteratedFDerivWithin_of_isOpen n hU hx]
  simpa only [abs_of_nonneg hr] using hf.norm_iteratedFDeriv_normalized_circleIntegral_resolvent_le
    hU c r (by simpa only [abs_of_nonneg hr] using hc) hx hδ hδ1 hσ K B
    (by simpa only [abs_of_nonneg hr] using hK) hD n hn hnm
end
end


section

set_option autoImplicit false

noncomputable section

open Complex Metric ContinuousLinearMap
open scoped NNReal Topology

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

theorem ContDiffOn.norm_iteratedFDeriv_starProjection_eigenspace_ball_sub_le
    {U : Set E} (hU : IsOpen U) {f : E → H →L[ℂ] H} {m : ℕ}
    (hf : ContDiffOn ℝ m f U) (hself : ∀ y ∈ U, (f y).toLinearMap.IsSymmetric)
    (P : Submodule ℂ H) {δ σ : ℝ} (hδ : 0 ≤ δ) (hδsmall : δ ≤ 1 / 4) (hσ : 0 ≤ σ)
    (hclose : ∀ y ∈ U, ‖f y - P.starProjection‖ ≤ δ) {x : E} (hx : x ∈ U)
    (B : ℝ≥0) (hD : ∀ j, 1 ≤ j → j ≤ m → ‖iteratedFDeriv ℝ j f x‖ ≤ δ * B * σ ^ j) :
    ∀ n, n ≤ m →
      ‖iteratedFDeriv ℝ n (fun y =>
        (⨆ μ ∈ ball (1 : ℂ) (1 / 2), Module.End.eigenspace (f y).toLinearMap μ).starProjection -
          P.starProjection) x‖ ≤
        max 4 ((resolventDerivativeBound 4 B n : ℝ) / 2) * δ * σ ^ n := by
  let : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  have hgap {z : ℂ} (hz : z ∈ sphere (1 : ℂ) (1 / 2)) :
      1 / 2 ≤ min ‖z‖ ‖z - 1‖ := by
    rw [mem_sphere, dist_eq_norm] at hz
    have hn := norm_sub_norm_le (1 : ℂ) z
    rw [norm_one, norm_sub_rev, hz] at hn
    exact le_min (by linarith) hz.ge
  have hc (y : E) (hy : y ∈ U) : sphere (1 : ℂ) (1 / 2) ⊆ resolventSet ℂ (f y) := by
    intro z hz
    exact mem_resolventSet_of_norm_sub_starProjection_lt (f y) P
      ((hclose y hy).trans_lt (hδsmall.trans_lt (lt_of_lt_of_le (by norm_num) (hgap hz))))
  have hK (z : ℂ) (hz : z ∈ sphere (1 : ℂ) (1 / 2)) :
      ‖_root_.resolvent (f x) z‖ ≤ (4 : ℝ≥0) := by
    have hg : (1 : ℝ) / 4 < min ‖z‖ ‖z - 1‖ := lt_of_lt_of_le (by norm_num) (hgap hz)
    apply (norm_resolvent_le_of_norm_sub_starProjection_le (f x) P
      ((hclose x hx).trans hδsmall) hg).trans
    apply (div_le_iff₀ (sub_pos.mpr hg)).mpr
    have hh := hgap hz
    norm_num only [NNReal.coe_ofNat]
    linarith
  intro n hnm
  by_cases hn : n = 0
  · subst n
    rw [norm_iteratedFDeriv_zero, pow_zero, mul_one]
    apply (norm_starProjection_eigenspace_ball_sub_le (f x) (hself x hx) P
      ((hclose x hx).trans hδsmall)).trans
    exact (mul_le_mul_of_nonneg_left (hclose x hx) (by norm_num)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ)
  · have hq : ContDiffAt ℝ n (fun y =>
        (⨆ μ ∈ ball (1 : ℂ) (1 / 2), Module.End.eigenspace (f y).toLinearMap μ).starProjection) x :=
      (((hf.starProjection_eigenspace_ball hself (by norm_num) hc) x hx).contDiffAt
        (hU.mem_nhds hx)).of_le (by exact_mod_cast hnm)
    rw [fun_iteratedFDeriv_sub_apply hq contDiffAt_const,
      iteratedFDeriv_const_of_ne hn, Pi.zero_apply, sub_zero]
    have h := hf.norm_iteratedFDeriv_starProjection_eigenspace_ball_le hU hself
      (by norm_num : (0 : ℝ) ≤ 1 / 2) hc hx hδ (by linarith) hσ 4 B hK hD n (by omega) hnm
    apply h.trans
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right (4 : ℝ) ((resolventDerivativeBound 4 B n : ℝ) / 2)) hδ)
      (pow_nonneg hσ n)
    nlinarith

theorem norm_iteratedFDeriv_starProjection_eigenspace_ball_sum_smul_sub_le
    {ι : Type*} (S : Finset ι) {U : Set E} (hU : IsOpen U) {w : ι → E → ℝ} {m : ℕ}
    (hw : ∀ i ∈ S, ContDiffOn ℝ m (w i) U)
    (hw0 : ∀ y ∈ U, ∀ i ∈ S, 0 ≤ w i y) (hw1 : ∀ y ∈ U, ∑ i ∈ S, w i y = 1)
    (A : ι → H →L[ℂ] H) (hA : ∀ i ∈ S, (A i).toLinearMap.IsSymmetric)
    (P : Submodule ℂ H) {δ σ : ℝ} (hδ : 0 ≤ δ) (hδsmall : δ ≤ 1 / 4) (hσ : 0 ≤ σ)
    (hclose : ∀ i ∈ S, ‖A i - P.starProjection‖ ≤ δ) {x : E} (hx : x ∈ U) (B : ℝ≥0)
    (hD : ∀ j, 1 ≤ j → j ≤ m → (∑ i ∈ S, ‖iteratedFDeriv ℝ j (w i) x‖) ≤ B * σ ^ j) :
    ∀ n, n ≤ m →
      ‖iteratedFDeriv ℝ n (fun y =>
        (⨆ μ ∈ ball (1 : ℂ) (1 / 2),
          Module.End.eigenspace (∑ i ∈ S, w i y • A i).toLinearMap μ).starProjection -
            P.starProjection) x‖ ≤
        max 4 ((resolventDerivativeBound 4 B n : ℝ) / 2) * δ * σ ^ n := by
  classical
  let f : E → H →L[ℂ] H := fun y => ∑ i ∈ S, w i y • A i
  have hf : ContDiffOn ℝ m f U := ContDiffOn.sum (fun i hi => (hw i hi).smul_const (A i))
  have hself (y : E) (_hy : y ∈ U) : (f y).toLinearMap.IsSymmetric := by
    intro u v
    change inner ℂ (f y u) v = inner ℂ u (f y v)
    simp only [f, sum_apply, smul_apply, sum_inner, inner_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [inner_smul_left_eq_smul, inner_smul_right_eq_smul, (hA i hi).apply_clm]
  have hdiff (y : E) (hy : y ∈ U) : f y - P.starProjection =
      ∑ i ∈ S, w i y • (A i - P.starProjection) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1 y hy, one_smul, f]
  have hfc (y : E) (hy : y ∈ U) : ‖f y - P.starProjection‖ ≤ δ := by
    rw [hdiff y hy]
    exact norm_sum_smul_le (hw0 y hy) (hw1 y hy) hclose
  have hfd (j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m) :
      ‖iteratedFDeriv ℝ j f x‖ ≤ δ * B * σ ^ j := by
    have hfx : ContDiffAt ℝ j f x :=
      ((hf x hx).contDiffAt (hU.mem_nhds hx)).of_le (by exact_mod_cast hjm)
    have heq : iteratedFDeriv ℝ j (fun y => f y - P.starProjection) x =
        iteratedFDeriv ℝ j f x := by
      rw [fun_iteratedFDeriv_sub_apply hfx contDiffAt_const,
        iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, sub_zero]
    rw [← heq]
    have h := norm_iteratedFDeriv_sum_smul_sub_le (𝕜 := ℝ) (w := w) (n := j) (x := x) S A P.starProjection
      (fun i hi => (((hw i hi) x hx).contDiffAt (hU.mem_nhds hx)).of_le (by exact_mod_cast hjm))
      (Filter.Eventually.mono (hU.mem_nhds hx) (fun y hy => hw1 y hy))
    apply h.trans
    calc
      _ ≤ ∑ i ∈ S, ‖iteratedFDeriv ℝ j (w i) x‖ * δ := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left (hclose i hi) (norm_nonneg _)
      _ = (∑ i ∈ S, ‖iteratedFDeriv ℝ j (w i) x‖) * δ := (Finset.sum_mul _ _ _).symm
      _ ≤ (B * σ ^ j) * δ := mul_le_mul_of_nonneg_right (hD j hj hjm) hδ
      _ = δ * B * σ ^ j := by ring
  exact hf.norm_iteratedFDeriv_starProjection_eigenspace_ball_sub_le
    hU hself P hδ hδsmall hσ hfc hx B hfd
end
end


set_option autoImplicit false

noncomputable section

open scoped TensorProduct

open Metric ContinuousLinearMap
open scoped NNReal Topology

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

theorem ContDiffOn.norm_iteratedFDeriv_real_starProjection_eigenspace_ball_sub_le
    {U : Set E} (hU : IsOpen U) {f : E → H →L[ℝ] H} {m : ℕ}
    (hf : ContDiffOn ℝ m f U) (hself : ∀ y ∈ U, (f y).toLinearMap.IsSymmetric)
    (P : Submodule ℝ H) {δ σ : ℝ} (hδ : 0 ≤ δ) (hδsmall : δ ≤ 1 / 4) (hσ : 0 ≤ σ)
    (hclose : ∀ y ∈ U, ‖f y - P.starProjection‖ ≤ δ) {x : E} (hx : x ∈ U)
    (B : ℝ≥0) (hD : ∀ j, 1 ≤ j → j ≤ m → ‖iteratedFDeriv ℝ j f x‖ ≤ δ * B * σ ^ j) :
    ∀ n, n ≤ m →
      ‖iteratedFDeriv ℝ n (fun y =>
        (⨆ μ ∈ ball (1 : ℝ) (1 / 2), Module.End.eigenspace (f y).toLinearMap μ).starProjection -
          P.starProjection) x‖ ≤
        max 4 ((resolventDerivativeBound 4 B n : ℝ) / 2) * δ * σ ^ n := by
  let F := (complexifyₗᵢ (H := H) (K := H)).toContinuousLinearMap
  let G := realPartOperator H H
  let fC : E → (ℂ ⊗[ℝ] H) →L[ℂ] (ℂ ⊗[ℝ] H) := fun y => F (f y)
  have hF : ‖F‖ ≤ 1 := LinearIsometry.norm_toContinuousLinearMap_le _
  have hG : ‖G‖ ≤ 1 := norm_realPartOperator_le H H
  have hfC : ContDiffOn ℝ m fC U := F.contDiff.comp_contDiffOn hf
  have hselfC (y : E) (hy : y ∈ U) : (fC y).toLinearMap.IsSymmetric :=
    (hself y hy).complexify
  have hcloseC (y : E) (hy : y ∈ U) :
      ‖fC y - (P.baseChange ℂ).starProjection‖ ≤ δ := by
    have he : fC y - (P.baseChange ℂ).starProjection = F (f y - P.starProjection) := by
      rw [map_sub]
      exact congrArg (fun T => F (f y) - T) P.complexify_starProjection.symm
    rw [he]
    change ‖(f y - P.starProjection).complexify‖ ≤ δ
    rw [norm_complexify]
    exact hclose y hy
  have hDC (j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m) :
      ‖iteratedFDeriv ℝ j fC x‖ ≤ δ * B * σ ^ j := by
    have hh := F.norm_iteratedFDeriv_comp_left
      ((hf x hx).contDiffAt (hU.mem_nhds hx)) (by exact_mod_cast hjm)
    apply hh.trans
    exact ((mul_le_mul_of_nonneg_right hF (norm_nonneg _)).trans_eq (one_mul _)).trans
      (hD j hj hjm)
  have hc (y : E) (hy : y ∈ U) :
      sphere (1 : ℂ) (1 / 2) ⊆ resolventSet ℂ (fC y) := by
    intro z hz
    have hgap : 1 / 2 ≤ min ‖z‖ ‖z - 1‖ := by
      rw [mem_sphere, dist_eq_norm] at hz
      have hn := norm_sub_norm_le (1 : ℂ) z
      rw [norm_one, norm_sub_rev, hz] at hn
      exact le_min (by linarith) hz.ge
    exact mem_resolventSet_of_norm_sub_starProjection_lt (fC y) (P.baseChange ℂ)
      ((hcloseC y hy).trans_lt (hδsmall.trans_lt (lt_of_lt_of_le (by norm_num) hgap)))
  let qC : E → (ℂ ⊗[ℝ] H) →L[ℂ] (ℂ ⊗[ℝ] H) := fun y =>
    (⨆ μ ∈ ball (1 : ℂ) (1 / 2), Module.End.eigenspace (fC y).toLinearMap μ).starProjection -
      (P.baseChange ℂ).starProjection
  have hqC : ContDiffOn ℝ m qC U :=
    (hfC.starProjection_eigenspace_ball hselfC (by norm_num) hc).sub contDiffOn_const
  have heq : (fun y =>
      (⨆ μ ∈ ball (1 : ℝ) (1 / 2), Module.End.eigenspace (f y).toLinearMap μ).starProjection -
        P.starProjection) =ᶠ[𝓝 x] G ∘ qC := by
    filter_upwards [hU.mem_nhds hx] with y hy
    dsimp only [Function.comp_def, G, qC]
    rw [map_sub]
    change _ = realPartOperator H H
      (⨆ μ ∈ ball (1 : ℂ) (1 / 2),
        Module.End.eigenspace (f y).complexify.toLinearMap μ).starProjection -
          realPartOperator H H (P.baseChange ℂ).starProjection
    have hproj := (hself y hy).starProjection_eigenspace_ball_complexify 1 (1 / 2)
    simp only [Complex.ofReal_one] at hproj
    rw [← hproj, ← P.complexify_starProjection, realPartOperator_complexify,
      realPartOperator_complexify]
  intro n hnm
  rw [(heq.iteratedFDeriv ℝ n).self_of_nhds]
  have hh := G.norm_iteratedFDeriv_comp_left
    ((hqC x hx).contDiffAt (hU.mem_nhds hx)) (by exact_mod_cast hnm)
  apply hh.trans
  apply ((mul_le_mul_of_nonneg_right hG (norm_nonneg _)).trans_eq (one_mul _)).trans
  exact hfC.norm_iteratedFDeriv_starProjection_eigenspace_ball_sub_le
    hU hselfC (P.baseChange ℂ) hδ hδsmall hσ hcloseC hx B hDC n hnm

theorem norm_iteratedFDeriv_real_starProjection_eigenspace_ball_sum_smul_sub_le
    {ι : Type*} (S : Finset ι) {U : Set E} (hU : IsOpen U) {w : ι → E → ℝ} {m : ℕ}
    (hw : ∀ i ∈ S, ContDiffOn ℝ m (w i) U)
    (hw0 : ∀ y ∈ U, ∀ i ∈ S, 0 ≤ w i y) (hw1 : ∀ y ∈ U, ∑ i ∈ S, w i y = 1)
    (A : ι → H →L[ℝ] H) (hA : ∀ i ∈ S, (A i).toLinearMap.IsSymmetric)
    (P : Submodule ℝ H) {δ σ : ℝ} (hδ : 0 ≤ δ) (hδsmall : δ ≤ 1 / 4) (hσ : 0 ≤ σ)
    (hclose : ∀ i ∈ S, ‖A i - P.starProjection‖ ≤ δ) {x : E} (hx : x ∈ U) (B : ℝ≥0)
    (hD : ∀ j, 1 ≤ j → j ≤ m → (∑ i ∈ S, ‖iteratedFDeriv ℝ j (w i) x‖) ≤ B * σ ^ j) :
    ∀ n, n ≤ m →
      ‖iteratedFDeriv ℝ n (fun y =>
        (⨆ μ ∈ ball (1 : ℝ) (1 / 2),
          Module.End.eigenspace (∑ i ∈ S, w i y • A i).toLinearMap μ).starProjection -
            P.starProjection) x‖ ≤
        max 4 ((resolventDerivativeBound 4 B n : ℝ) / 2) * δ * σ ^ n := by
  classical
  let f : E → H →L[ℝ] H := fun y => ∑ i ∈ S, w i y • A i
  have hf : ContDiffOn ℝ m f U := ContDiffOn.sum (fun i hi => (hw i hi).smul_const (A i))
  have hself (y : E) (_hy : y ∈ U) : (f y).toLinearMap.IsSymmetric := by
    intro u v
    change inner ℝ (f y u) v = inner ℝ u (f y v)
    simp only [f, sum_apply, smul_apply, sum_inner, inner_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [real_inner_smul_left, real_inner_smul_right, (hA i hi).apply_clm]
  have hdiff (y : E) (hy : y ∈ U) : f y - P.starProjection =
      ∑ i ∈ S, w i y • (A i - P.starProjection) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1 y hy, one_smul, f]
  have hfc (y : E) (hy : y ∈ U) : ‖f y - P.starProjection‖ ≤ δ := by
    rw [hdiff y hy]
    exact norm_sum_smul_le (hw0 y hy) (hw1 y hy) hclose
  have hfd (j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m) :
      ‖iteratedFDeriv ℝ j f x‖ ≤ δ * B * σ ^ j := by
    have hfx : ContDiffAt ℝ j f x :=
      ((hf x hx).contDiffAt (hU.mem_nhds hx)).of_le (by exact_mod_cast hjm)
    have heq : iteratedFDeriv ℝ j (fun y => f y - P.starProjection) x =
        iteratedFDeriv ℝ j f x := by
      rw [fun_iteratedFDeriv_sub_apply hfx contDiffAt_const,
        iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, sub_zero]
    rw [← heq]
    have h := norm_iteratedFDeriv_sum_smul_sub_le (𝕜 := ℝ) (w := w) (n := j) (x := x) S A P.starProjection
      (fun i hi => (((hw i hi) x hx).contDiffAt (hU.mem_nhds hx)).of_le (by exact_mod_cast hjm))
      (Filter.Eventually.mono (hU.mem_nhds hx) (fun y hy => hw1 y hy))
    apply h.trans
    calc
      _ ≤ ∑ i ∈ S, ‖iteratedFDeriv ℝ j (w i) x‖ * δ := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left (hclose i hi) (norm_nonneg _)
      _ = (∑ i ∈ S, ‖iteratedFDeriv ℝ j (w i) x‖) * δ := (Finset.sum_mul _ _ _).symm
      _ ≤ (B * σ ^ j) * δ := mul_le_mul_of_nonneg_right (hD j hj hjm) hδ
      _ = δ * B * σ ^ j := by ring
  exact hf.norm_iteratedFDeriv_real_starProjection_eigenspace_ball_sub_le
    hU hself P hδ hδsmall hσ hfc hx B hfd
