module

public import DifferentialGeometry.Analysis.InnerProductSpace.AdjustmentFactorization
public import DifferentialGeometry.Analysis.InnerProductSpace.AdjustmentMapLocality
public import DifferentialGeometry.Analysis.InnerProductSpace.RetainedCoordinateOrthogonalGraphApplications
public import DifferentialGeometry.Analysis.LinearAlgebra.Kernel
public import DifferentialGeometry.Geometry.Collapse.Fibration.GenericMarkedPatchChart
public import DifferentialGeometry.Geometry.Metric.UniformCutoff

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric Filter Function
open scoped Topology ContDiff

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Analysis

section Adjustment

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

end Adjustment

section Theta

variable {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

theorem mem_markedPatch_of_retained (Z : Set H) (u : H →L[ℝ] E) (v : H →L[ℝ] ℝ) (R ℓ : ℝ)
    (Θ : H → H) {w : H} (hwZ : w ∈ Z) (hu : u (Θ w) = u w) (hv : v (Θ w) = v w)
    (hcond : Θ w ∈ markedCondition u v R ℓ) : w ∈ markedPatch Z u v R ℓ :=
  ⟨hwZ, hv ▸ hcond.1, hu ▸ hcond.2⟩

theorem injOn_theta {ι : Type*} (Z : Set H) (u : ι → H →L[ℝ] E) (v : ι → H →L[ℝ] ℝ)
    (R ℓ : ι → ℝ) (Θ : H → H)
    (hret : ∀ i, ∀ w ∈ ⋃ k, markedPatch Z (u k) (v k) (R k) (ℓ k),
      u i (Θ w) = u i w ∧ v i (Θ w) = v i w)
    (hinj : ∀ i, InjOn (u i) (markedPatch Z (u i) (v i) (R i) (ℓ i))) :
    InjOn Θ (⋃ k, markedPatch Z (u k) (v k) (R k) (ℓ k)) := by
  intro w₁ h₁ w₂ h₂ heq
  obtain ⟨i, hi⟩ := mem_iUnion.mp h₁
  obtain ⟨k, hk⟩ := mem_iUnion.mp h₂
  have hu₂ : u i w₂ = u i w₁ := by
    rw [← (hret i w₂ h₂).1, ← heq, (hret i w₁ h₁).1]
  have hv₂ : v i w₂ = v i w₁ := by
    rw [← (hret i w₂ h₂).2, ← heq, (hret i w₁ h₁).2]
  have hi₂ : w₂ ∈ markedPatch Z (u i) (v i) (R i) (ℓ i) :=
    ⟨hk.1, hv₂ ▸ hi.2.1, hu₂ ▸ hi.2.2⟩
  exact hinj i hi hi₂ hu₂.symm

theorem theta_image_inter_marked {ι : Type*} (Z : Set H) (u : ι → H →L[ℝ] E)
    (v : ι → H →L[ℝ] ℝ) (R ℓ : ι → ℝ) (Θ : H → H)
    (hret : ∀ i, ∀ w ∈ ⋃ k, markedPatch Z (u k) (v k) (R k) (ℓ k),
      u i (Θ w) = u i w ∧ v i (Θ w) = v i w) (i : ι) :
    Θ '' (⋃ k, markedPatch Z (u k) (v k) (R k) (ℓ k)) ∩
        markedCondition (u i) (v i) (R i) (ℓ i) =
      Θ '' markedPatch Z (u i) (v i) (R i) (ℓ i) := by
  ext y
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, hcond⟩
    obtain ⟨k, hk⟩ := mem_iUnion.mp hw
    exact ⟨w, mem_markedPatch_of_retained Z (u i) (v i) (R i) (ℓ i) Θ hk.1
      (hret i w hw).1 (hret i w hw).2 hcond, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    have hwU : w ∈ ⋃ k, markedPatch Z (u k) (v k) (R k) (ℓ k) := mem_iUnion.mpr ⟨i, hw⟩
    refine ⟨⟨w, hwU, rfl⟩, ?_, ?_⟩
    · rw [(hret i w hwU).2]
      exact hw.2.1
    · rw [(hret i w hwU).1]
      exact hw.2.2

theorem theta_inverse_on_patch (Z : Set H) (u : H →L[ℝ] E) (v : H →L[ℝ] ℝ) (R ℓ : ℝ)
    (Θ : H → H) (φ : E → H)
    (hinv : InvOn φ (R⁻¹ • u) (markedPatch Z u v R ℓ) (ball 0 (11 / 2 * ℓ)))
    (hret : ∀ w ∈ markedPatch Z u v R ℓ, u (Θ w) = u w) :
    ∀ y ∈ Θ '' markedPatch Z u v R ℓ,
      φ ((R⁻¹ • u) y) ∈ markedPatch Z u v R ℓ ∧ Θ (φ ((R⁻¹ • u) y)) = y := by
  rintro y ⟨w, hw, rfl⟩
  have hκ : (R⁻¹ • u) (Θ w) = (R⁻¹ • u) w := by
    rw [smul_apply, smul_apply, hret w hw]
  have h1 : φ ((R⁻¹ • u) w) = w := hinv.1 hw
  rw [hκ, h1]
  exact ⟨hw, rfl⟩

theorem theta_patch_param (Z : Set H) (u : H →L[ℝ] E) (v : H →L[ℝ] ℝ) (R ℓ : ℝ)
    (Θ : H → H) (φ : E → H) (hφ : ContDiffOn ℝ ∞ φ (ball 0 (11 / 2 * ℓ)))
    (hinv : InvOn φ (R⁻¹ • u) (markedPatch Z u v R ℓ) (ball 0 (11 / 2 * ℓ)))
    (hmaps : MapsTo φ (ball 0 (11 / 2 * ℓ)) (markedPatch Z u v R ℓ))
    (hΘ : ∀ w ∈ markedPatch Z u v R ℓ, ContDiffAt ℝ ∞ Θ w)
    (hret : ∀ w ∈ markedPatch Z u v R ℓ, u (Θ w) = u w) :
    ContDiffOn ℝ ∞ (Θ ∘ φ) (ball 0 (11 / 2 * ℓ)) ∧
      ∀ b ∈ ball (0 : E) (11 / 2 * ℓ),
        Θ (φ b) ∈ Θ '' markedPatch Z u v R ℓ ∧ (R⁻¹ • u) (Θ (φ b)) = b := by
  refine ⟨fun b hb => (hΘ (φ b) (hmaps hb)).comp_contDiffWithinAt b (hφ b hb), fun b hb => ?_⟩
  refine ⟨⟨φ b, hmaps hb, rfl⟩, ?_⟩
  have h1 : (R⁻¹ • u) (φ b) = b := hinv.2 hb
  rw [smul_apply, hret (φ b) (hmaps hb), ← smul_apply, h1]

end Theta

section Carrier

theorem rf_fiber_eq {M H Y : Type*} (f : M → H) (πE : M → Y) (Θ : H → Y) (V : Set H)
    (B6 : Set M) (hinj : InjOn Θ V) (hfac : ∀ p ∈ B6, f p ∈ V → πE p = Θ (f p)) {w₀ : H}
    (hw₀ : w₀ ∈ V) :
    {p | p ∈ B6 ∩ f ⁻¹' V ∧ πE p = Θ w₀} = {p | p ∈ B6 ∩ f ⁻¹' V ∧ f p = w₀} := by
  ext p
  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, and_congr_right_iff, and_imp]
  intro hp hpV
  rw [hfac p hp hpV]
  exact ⟨fun h => hinj hpV hw₀ h, fun h => by rw [h]⟩

private theorem chart_comp_eq {M H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f πE : M → H) (Θ : H → H) (κ : H →L[ℝ] E)
    (U : Set M) (hfac : ∀ p ∈ U, πE p = Θ (f p)) (hret : ∀ p ∈ U, κ (Θ (f p)) = κ (f p)) :
    ∀ p ∈ U, κ (πE p) = κ (f p) := fun p hp => by rw [hfac p hp, hret p hp]

theorem mem_markedPatch_of_full_marker {M H E : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [NormedAddCommGroup E] [NormedSpace ℝ E] (Z : Set H) (u : H →L[ℝ] E)
    (hu : ‖u‖ ≤ 1) (v : H →L[ℝ] ℝ) (hv : ‖v‖ ≤ 1) (f F' : M → H) (η : M → E) (ρ : M → ℝ)
    {R ℓ c : ℝ} (hR : 0 < R) (hc : 0 ≤ c) {p : M} (hZ : f p ∈ Z) (huF : u (F' p) = R • η p)
    (hvF : v (F' p) = R) (hη : ‖η p‖ < 5 * ℓ) (herr : ‖f p - F' p‖ ≤ c * ρ p)
    (hρ : ρ p ≤ 5 / 4 * R) (hsmall : 5 / 4 * c < 1 / 10) (hsmallℓ : 5 / 4 * c ≤ ℓ / 2) :
    f p ∈ markedPatch Z u v R ℓ := by
  refine ⟨hZ, marker_gt_of_err f F' v hv ρ hR hc hvF herr hρ hsmall, ?_⟩
  have h1 : ‖u (f p - F' p)‖ ≤ c * (5 / 4 * R) :=
    (u.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hu).trans
      (herr.trans (mul_le_mul_of_nonneg_left hρ hc)))
  have h2 : ‖u (F' p)‖ = R * ‖η p‖ := by
    rw [huF, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  have h3 : u (f p) = u (F' p) + u (f p - F' p) := by rw [map_sub]; abel
  have h4 := norm_add_le (u (F' p)) (u (f p - F' p))
  rw [← h3, h2] at h4
  nlinarith

end Carrier

section Assembly

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

theorem stage_two {M ι : Type*} (Q₂ Q₃ : Submodule ℝ H) [Q₂.HasOrthogonalProjection]
    [Q₃.HasOrthogonalProjection] (h32 : Q₃ ≤ Q₂) {P₃ : H → H} (hP₃ : ∀ z, P₃ z ∈ Q₃)
    {ψ₃ : H → ℝ} (hψ : ∀ z, ψ₃ (Q₂.starProjection z) = ψ₃ z) (g₂ : M → H) (B6 : Set M)
    (Z : Set H) (u : ι → H →L[ℝ] E) (v : ι → H →L[ℝ] ℝ) (R ℓ : ι → ℝ)
    (hu : ∀ i, ∀ q ∈ Q₃, u i q = 0) (hv : ∀ i, ∀ q ∈ Q₃, v i q = 0)
    (hinj : ∀ i, InjOn (u i) (markedPatch Z (u i) (v i) (R i) (ℓ i))) :
    (∀ p, Q₂.starProjection (adjustmentMap Q₃ P₃ ψ₃ (g₂ p)) =
      adjustmentMap Q₃ P₃ ψ₃ (Q₂.starProjection (g₂ p))) ∧
    InjOn (adjustmentMap Q₃ P₃ ψ₃) (⋃ k, markedPatch Z (u k) (v k) (R k) (ℓ k)) ∧
    (∀ i, adjustmentMap Q₃ P₃ ψ₃ '' (⋃ k, markedPatch Z (u k) (v k) (R k) (ℓ k)) ∩
        markedCondition (u i) (v i) (R i) (ℓ i) =
      adjustmentMap Q₃ P₃ ψ₃ '' markedPatch Z (u i) (v i) (R i) (ℓ i)) ∧
    (∀ w₀ ∈ ⋃ k, markedPatch Z (u k) (v k) (R k) (ℓ k),
      {p | p ∈ B6 ∩ (fun q => Q₂.starProjection (g₂ q)) ⁻¹'
          (⋃ k, markedPatch Z (u k) (v k) (R k) (ℓ k)) ∧
        Q₂.starProjection (adjustmentMap Q₃ P₃ ψ₃ (g₂ p)) = adjustmentMap Q₃ P₃ ψ₃ w₀} =
      {p | p ∈ B6 ∩ (fun q => Q₂.starProjection (g₂ q)) ⁻¹'
          (⋃ k, markedPatch Z (u k) (v k) (R k) (ℓ k)) ∧
        Q₂.starProjection (g₂ p) = w₀}) ∧
    ∀ i p, u i (Q₂.starProjection (adjustmentMap Q₃ P₃ ψ₃ (g₂ p))) =
      u i (Q₂.starProjection (g₂ p)) := by
  have hfac : ∀ p, Q₂.starProjection (adjustmentMap Q₃ P₃ ψ₃ (g₂ p)) =
      adjustmentMap Q₃ P₃ ψ₃ (Q₂.starProjection (g₂ p)) := by
    intro p
    have h := starProjection_adjustmentMap_of_le (Q := Q₃) h32 hP₃ ψ₃ (g₂ p)
    have hfun : ψ₃ = ψ₃ ∘ Q₂.starProjection := funext fun z => (hψ z).symm
    rwa [← hfun] at h
  have hret : ∀ i, ∀ w ∈ ⋃ k, markedPatch Z (u k) (v k) (R k) (ℓ k),
      u i (adjustmentMap Q₃ P₃ ψ₃ w) = u i w ∧ v i (adjustmentMap Q₃ P₃ ψ₃ w) = v i w :=
    fun i w _ => ⟨adjustmentMap_comp_eq_of_ker Q₃ hP₃ ψ₃ (u i) (hu i) w,
      adjustmentMap_comp_eq_of_ker Q₃ hP₃ ψ₃ (v i) (hv i) w⟩
  have hΘinj := injOn_theta Z u v R ℓ _ hret hinj
  refine ⟨hfac, hΘinj, theta_image_inter_marked Z u v R ℓ _ hret, fun w₀ hw₀ => ?_,
    fun i p => ?_⟩
  · exact rf_fiber_eq (fun q => Q₂.starProjection (g₂ q))
      (fun q => Q₂.starProjection (adjustmentMap Q₃ P₃ ψ₃ (g₂ q))) _ _ B6 hΘinj
      (fun p _ _ => hfac p) hw₀
  · exact chart_comp_eq (fun q => Q₂.starProjection (g₂ q))
      (fun q => Q₂.starProjection (adjustmentMap Q₃ P₃ ψ₃ (g₂ q))) _ (u i) univ
      (fun p _ => hfac p)
      (fun p _ => adjustmentMap_comp_eq_of_ker Q₃ hP₃ ψ₃ (u i) (hu i) _) p trivial

theorem stage_one {M ι : Type*} (Q₂ Q₃ : Submodule ℝ H) [Q₂.HasOrthogonalProjection]
    [Q₃.HasOrthogonalProjection] (h32 : Q₃ ≤ Q₂) {P₂ P₃ : H → H} (hP₂ : ∀ z, P₂ z ∈ Q₂)
    (hP₃ : ∀ z, P₃ z ∈ Q₃) (ψ₂ ψ₃ : H → ℝ) (g₁ : M → H) (B6 : Set M)
    (Z : Set H) (u : ι → H →L[ℝ] E) (v : ι → H →L[ℝ] ℝ) (R ℓ : ι → ℝ)
    (hu : ∀ i, ∀ q ∈ Q₂, u i q = 0) (hv : ∀ i, ∀ q ∈ Q₂, v i q = 0)
    (hinj : ∀ i, InjOn (u i) (markedPatch Z (u i) (v i) (R i) (ℓ i))) :
    InjOn (fun w => adjustmentMap Q₃ P₃ ψ₃ (adjustmentMap Q₂ P₂ ψ₂ w))
      (⋃ k, markedPatch Z (u k) (v k) (R k) (ℓ k)) ∧
    (∀ i, (fun w => adjustmentMap Q₃ P₃ ψ₃ (adjustmentMap Q₂ P₂ ψ₂ w)) ''
        (⋃ k, markedPatch Z (u k) (v k) (R k) (ℓ k)) ∩
        markedCondition (u i) (v i) (R i) (ℓ i) =
      (fun w => adjustmentMap Q₃ P₃ ψ₃ (adjustmentMap Q₂ P₂ ψ₂ w)) ''
        markedPatch Z (u i) (v i) (R i) (ℓ i)) ∧
    (∀ w₀ ∈ ⋃ k, markedPatch Z (u k) (v k) (R k) (ℓ k),
      {p | p ∈ B6 ∩ g₁ ⁻¹' (⋃ k, markedPatch Z (u k) (v k) (R k) (ℓ k)) ∧
        adjustmentMap Q₃ P₃ ψ₃ (adjustmentMap Q₂ P₂ ψ₂ (g₁ p)) =
          adjustmentMap Q₃ P₃ ψ₃ (adjustmentMap Q₂ P₂ ψ₂ w₀)} =
      {p | p ∈ B6 ∩ g₁ ⁻¹' (⋃ k, markedPatch Z (u k) (v k) (R k) (ℓ k)) ∧ g₁ p = w₀}) ∧
    ∀ i p, u i (adjustmentMap Q₃ P₃ ψ₃ (adjustmentMap Q₂ P₂ ψ₂ (g₁ p))) = u i (g₁ p) := by
  have hret : ∀ i, ∀ w ∈ ⋃ k, markedPatch Z (u k) (v k) (R k) (ℓ k),
      u i (adjustmentMap Q₃ P₃ ψ₃ (adjustmentMap Q₂ P₂ ψ₂ w)) = u i w ∧
        v i (adjustmentMap Q₃ P₃ ψ₃ (adjustmentMap Q₂ P₂ ψ₂ w)) = v i w :=
    fun i w _ => ⟨adjustmentMap_comp_two_eq_of_ker Q₂ Q₃ h32 hP₂ hP₃ ψ₂ ψ₃ (u i) (hu i) w,
      adjustmentMap_comp_two_eq_of_ker Q₂ Q₃ h32 hP₂ hP₃ ψ₂ ψ₃ (v i) (hv i) w⟩
  have hΘinj := injOn_theta Z u v R ℓ _ hret hinj
  refine ⟨hΘinj, theta_image_inter_marked Z u v R ℓ _ hret, fun w₀ hw₀ => ?_,
    fun i p => adjustmentMap_comp_two_eq_of_ker Q₂ Q₃ h32 hP₂ hP₃ ψ₂ ψ₃ (u i) (hu i) (g₁ p)⟩
  exact rf_fiber_eq g₁ (fun q => adjustmentMap Q₃ P₃ ψ₃ (adjustmentMap Q₂ P₂ ψ₂ (g₁ q)))
    (fun w => adjustmentMap Q₃ P₃ ψ₃ (adjustmentMap Q₂ P₂ ψ₂ w)) _ B6 hΘinj
    (fun p _ _ => rfl) hw₀

end Assembly

section GenericMarkedPatchChartApplications

open Set _root_.Metric
open scoped ContDiff

open DifferentialGeometry.Analysis

theorem horizontalLine_graph_eq :
    {z : ℂ | z.im = 1} ∩ ball Complex.I 6 =
      {z | ∃ t ∈ ball (0 : realAxis) 6,
        z = Complex.I + orthogonalCoordinateSum realAxis (t, (fun _ => (0 : realAxisᗮ)) t)} ∩
      ball Complex.I 6 := by
  ext z
  simp only [mem_inter_iff, mem_ofPred_eq, and_congr_left_iff]
  intro hz
  constructor
  · intro him
    refine ⟨⟨(z.re : ℂ), ofRealCLM_mem_realAxis z.re⟩, ?_, ?_⟩
    · rw [mem_ball_zero_iff, ← Submodule.norm_coe]
      rw [mem_ball, dist_eq_norm] at hz
      have h : z - Complex.I = (z.re : ℂ) := by
        apply Complex.ext <;> simp [him]
      rwa [h] at hz
    · change z = Complex.I + ((z.re : ℂ) + 0)
      apply Complex.ext <;> simp [him]
  · rintro ⟨t, -, rfl⟩
    change (Complex.I + ((t : ℂ) + 0)).im = 1
    simp [im_eq_zero_of_mem_realAxis t.property]

theorem horizontalLine_chart :
    BijOn ((1 : ℝ)⁻¹ • Complex.reCLM)
        (markedPatch {z : ℂ | z.im = 1} Complex.reCLM Complex.imCLM 1 1)
        (ball 0 (11 / 2 * 1)) ∧
    (∀ w ∈ markedPatch {z : ℂ | z.im = 1} Complex.reCLM Complex.imCLM 1 1,
      ∃ p ∈ {z : ℂ | z.im = 1}, p + (1 / 200 : ℂ) = w) ∧
    ∃ φ : ℝ → ℂ, ContDiffOn ℝ ∞ φ (ball 0 (11 / 2 * 1)) ∧
      InvOn φ ((1 : ℝ)⁻¹ • Complex.reCLM)
        (markedPatch {z : ℂ | z.im = 1} Complex.reCLM Complex.imCLM 1 1)
        (ball 0 (11 / 2 * 1)) := by
  have hex := existence_all {z : ℂ | z.im = 1} Complex.reCLM Complex.reCLM_norm.le
    Complex.imCLM Complex.imCLM_norm.le (fun z : ℂ => z + (1 / 200 : ℂ)) id
    (fun b : ℝ => (b : ℂ) + Complex.I) (fun _ => (1 : ℝ)) {z : ℂ | z.im = 1}
    (R := 1) (ℓ := 1) (c := 1 / 200) (r₀ := 1 / 100) one_pos (by norm_num) (by norm_num)
    (by norm_num) (fun a _ => by fun_prop)
    (fun a _ b _ => by simp)
    (fun a _ b _ => by
      simp only [id, add_sub_cancel_left, mul_one]
      rw [show (1 / 200 : ℂ) = ((1 / 200 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by norm_num)])
    (fun a _ b _ => by norm_num)
    (fun a _ b _ => ⟨by simp, by simp⟩)
  have hgraph : ∀ a ∈ ball (0 : ℝ) (11 / 2 * 1), ∃ (x : ℂ) (ρ R₀ m s : ℝ)
      (L : Submodule ℝ ℂ) (g : L → Lᗮ), (∀ v' ∈ L, m * ‖v'‖ ≤ ‖Complex.reCLM v'‖) ∧ s < m ∧
      Module.finrank ℝ L = Module.finrank ℝ ℝ ∧ ContDiffOn ℝ ∞ g (ball 0 R₀) ∧
      (∀ t ∈ ball (0 : L) R₀, ‖fderiv ℝ g t‖ ≤ s) ∧
      {z : ℂ | z.im = 1} ∩ ball x ρ =
        {z | ∃ t ∈ ball (0 : L) R₀, z = x + orthogonalCoordinateSum L (t, g t)} ∩ ball x ρ ∧
      ∀ w ∈ markedPatch {z : ℂ | z.im = 1} Complex.reCLM Complex.imCLM 1 1,
        ((1 : ℝ)⁻¹ • Complex.reCLM) w = a → w ∈ ball x ρ := by
    intro a _
    refine ⟨Complex.I, 6, 6, 1, 0, realAxis, fun _ => 0, fun v' hv' => ?_, one_pos,
      finrank_realAxis, contDiffOn_const, fun t _ => by simp, horizontalLine_graph_eq,
      fun w hw _ => ?_⟩
    · have h0 := im_eq_zero_of_mem_realAxis hv'
      have hv : v' = (v'.re : ℂ) := by apply Complex.ext <;> simp [h0]
      rw [one_mul, hv, Complex.norm_real]
      simp
    · obtain ⟨him, -, hre⟩ := hw
      change w.im = 1 at him
      rw [mem_ball, dist_eq_norm]
      have h : w - Complex.I = (w.re : ℂ) := by apply Complex.ext <;> simp [him]
      rw [h, Complex.norm_real]
      have : ‖w.re‖ ≤ ‖w‖ := by
        rw [Real.norm_eq_abs]
        exact Complex.abs_re_le_norm w
      change ‖w.re‖ < 6
      have hre' : ‖Complex.reCLM w‖ < 11 / 2 * 1 * 1 := hre
      simp only [Complex.reCLM_apply] at hre'
      linarith
  obtain ⟨hbij, hexh, φ, hφ, hinv, -, -⟩ := marked_patch_chart {z : ℂ | z.im = 1}
    Complex.reCLM Complex.reCLM_norm.le Complex.imCLM one_pos (fun z : ℂ => z + (1 / 200 : ℂ))
    {z : ℂ | z.im = 1} hgraph hex
  exact ⟨hbij, hexh, φ, hφ, hinv⟩

theorem horizontal_line_graph_eq_at (c : ℝ) :
    {z : ℂ | z.im = 1} ∩ ball ((c : ℂ) + Complex.I) 6 =
      {z | ∃ t ∈ ball (0 : realAxis) 6, z = ((c : ℂ) + Complex.I) +
        orthogonalCoordinateSum realAxis (t, (fun _ => (0 : realAxisᗮ)) t)} ∩
      ball ((c : ℂ) + Complex.I) 6 := by
  ext z
  simp only [mem_inter_iff, mem_ofPred_eq, and_congr_left_iff]
  intro hz
  constructor
  · intro him
    refine ⟨⟨((z.re - c : ℝ) : ℂ), ofRealCLM_mem_realAxis (z.re - c)⟩, ?_, ?_⟩
    · rw [mem_ball_zero_iff, ← Submodule.norm_coe]
      rw [mem_ball, dist_eq_norm] at hz
      have h : z - ((c : ℂ) + Complex.I) = ((z.re - c : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [him]
      rwa [h] at hz
    · change z = ((c : ℂ) + Complex.I) + (((z.re - c : ℝ) : ℂ) + 0)
      apply Complex.ext <;> simp [him]
  · rintro ⟨t, -, rfl⟩
    change ((c : ℂ) + Complex.I + ((t : ℂ) + 0)).im = 1
    simp [im_eq_zero_of_mem_realAxis t.property]

private theorem re_lower_bound_realAxis : ∀ v' ∈ realAxis, 1 * ‖v'‖ ≤ ‖Complex.reCLM v'‖ := by
  intro v' hv'
  have h0 := im_eq_zero_of_mem_realAxis hv'
  have hv : v' = (v'.re : ℂ) := by apply Complex.ext <;> simp [h0]
  rw [one_mul, hv, Complex.norm_real]
  simp

theorem one_sheet_horizontalLine :
    BijOn ((1 : ℝ)⁻¹ • Complex.reCLM)
        (markedPatch {z : ℂ | z.im = 1} Complex.reCLM Complex.imCLM 1 1)
        (ball 0 (11 / 2 * 1)) ∧
    (∀ w ∈ markedPatch {z : ℂ | z.im = 1} Complex.reCLM Complex.imCLM 1 1,
      ∃ p ∈ {z : ℂ | z.im = 1}, p + (1 / 200 : ℂ) = w) ∧
    ∀ K ⊆ ball (0 : ℝ) (11 / 2 * 1), IsCompact K →
      IsCompact (markedPatch {z : ℂ | z.im = 1} Complex.reCLM Complex.imCLM 1 1 ∩
        ((1 : ℝ)⁻¹ • Complex.reCLM) ⁻¹' K) := by
  have hΦd : ∀ b : ℝ, HasFDerivAt (fun b : ℝ => (b : ℂ) + Complex.I) Complex.ofRealCLM b :=
    fun b => Complex.ofRealCLM.hasFDerivAt.add_const Complex.I
  obtain ⟨h1, h2, -, -, -, -, h7⟩ := one_sheet {z : ℂ | z.im = 1} Complex.reCLM
    Complex.reCLM_norm.le Complex.imCLM Complex.imCLM_norm.le (R := 1) (ℓ := 1) (Ω := 1) (e := 0)
    (ε := 0) (S := 1) (c := 1 / 200) (r₀ := 1 / 100) one_pos le_rfl one_pos (by norm_num) le_rfl
    (by positivity) (fun b : ℝ => (b : ℂ) + Complex.I) convex_univ
    (fun b _ => (hΦd b).differentiableAt)
    (fun b _ => by rw [(hΦd b).fderiv, Complex.ofRealCLM_norm])
    (fun a : ℝ => (a : ℂ) + Complex.I) (fun _ => 1) (fun _ => 6)
    (fun a _ => ⟨trivial, by simp, by norm_num, by norm_num⟩)
    (fun a _ => ⟨6, 1, 0, realAxis, fun _ => 0, re_lower_bound_realAxis, one_pos,
      finrank_realAxis, contDiffOn_const, fun t _ => by simp,
      horizontal_line_graph_eq_at a⟩)
    (fun w hw => ⟨w, w.re, trivial, by
      have him : w.im = 1 := hw.1
      have h0 : (1 : ℝ)⁻¹ • w - ((w.re : ℂ) + Complex.I) = 0 := by
        apply Complex.ext <;> simp [him]
      rw [h0, norm_zero], by simp, by simp⟩)
    (fun z : ℂ => z + (1 / 200 : ℂ)) id (fun b : ℝ => (b : ℂ) + Complex.I) (fun _ => (1 : ℝ))
    {z : ℂ | z.im = 1} (by norm_num) (by norm_num) (by norm_num) (fun a _ => by fun_prop)
    (fun a _ b _ => by simp)
    (fun a _ b _ => by
      simp only [id, add_sub_cancel_left, mul_one]
      rw [show (1 / 200 : ℂ) = ((1 / 200 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by norm_num)])
    (fun a _ b _ => by norm_num)
    (fun a _ b _ => ⟨by simp, by simp⟩)
  exact ⟨h1, h2, h7⟩

end GenericMarkedPatchChartApplications

section GenericLaterTransportApplications

open Set _root_.Metric
open scoped ContDiff

open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Calculus.Cutoff

theorem adjustmentMap_cfsUniformAxisCutoff_starProjection_injOn_contDiffAt {H E : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [NormedAddCommGroup E] [NormedSpace ℝ E] {M ι : Type*}
    {I : Type*} [Fintype I] {Es : I → Type*} [∀ i, NormedAddCommGroup (Es i)]
    [∀ i, InnerProductSpace ℝ (Es i)] (Q₂ Q₃ : Submodule ℝ H) [Q₂.HasOrthogonalProjection]
    [Q₃.HasOrthogonalProjection] (h32 : Q₃ ≤ Q₂) {P₃ : H → H} (hP₃ : ∀ z, P₃ z ∈ Q₃)
    (χ : ℝ → ℝ) (ℓs : ℝ) (Rs : I → ℝ) (us : ∀ i, H →L[ℝ] Es i) (vs : I → H →L[ℝ] ℝ)
    (hus : ∀ i z, us i (Q₂.starProjection z) = us i z)
    (hvs : ∀ i z, vs i (Q₂.starProjection z) = vs i z) (g₂ : M → H)
    (Z : Set H) (u : ι → H →L[ℝ] E) (v : ι → H →L[ℝ] ℝ) (R ℓ : ι → ℝ)
    (hu : ∀ i, ∀ q ∈ Q₃, u i q = 0) (hv : ∀ i, ∀ q ∈ Q₃, v i q = 0)
    (hinj : ∀ i, InjOn (u i) (markedPatch Z (u i) (v i) (R i) (ℓ i))) :
    (∀ p, Q₂.starProjection (adjustmentMap Q₃ P₃ (cfsUniformAxisCutoff χ ℓs Rs us vs) (g₂ p)) =
      adjustmentMap Q₃ P₃ (cfsUniformAxisCutoff χ ℓs Rs us vs) (Q₂.starProjection (g₂ p))) ∧
    InjOn (adjustmentMap Q₃ P₃ (cfsUniformAxisCutoff χ ℓs Rs us vs))
      (⋃ k, markedPatch Z (u k) (v k) (R k) (ℓ k)) ∧
    ∀ y, ContDiffAt ℝ ∞ (adjustmentMap Q₃ P₃ (cfsUniformAxisCutoff χ ℓs Rs us vs)) y →
      ContDiffAt ℝ ∞ (adjustmentMap Q₃ P₃ (cfsUniformAxisCutoff χ ℓs Rs us vs))
        (Q₂.starProjection y) := by
  have hψ : ∀ z, cfsUniformAxisCutoff χ ℓs Rs us vs (Q₂.starProjection z) =
      cfsUniformAxisCutoff χ ℓs Rs us vs z := fun z =>
    congrFun (DifferentialGeometry.Geometry.Metric.cfsUniformAxisCutoff_comp_of_factor χ ℓs Rs us vs
      Q₂.starProjection hus hvs) z
  obtain ⟨h1, h2, -, -, -⟩ := stage_two Q₂ Q₃ h32 hP₃ hψ g₂ univ Z u v R ℓ hu hv hinj
  exact ⟨h1, h2, fun y hy => contDiffAt_adjustmentMap_starProjection Q₂ Q₃ h32 P₃ hψ hy⟩

abbrev imaginaryAxis : Set ℂ := {z : ℂ | z.re = 0}

theorem injOn_im_markedPatch_imaginaryAxis (R ℓ : ℝ) :
    InjOn Complex.imCLM (markedPatch imaginaryAxis Complex.imCLM Complex.imCLM R ℓ) := by
  intro z₁ h₁ z₂ h₂ h
  have hre₁ : z₁.re = 0 := h₁.1
  have hre₂ : z₂.re = 0 := h₂.1
  have him : z₁.im = z₂.im := h
  exact Complex.ext (hre₁.trans hre₂.symm) him

theorem adjustmentMap_injOn_and_fiber_eq_imaginaryAxis :
    InjOn (adjustmentMap realAxis (fun _ => 0) (fun _ => 1))
      (⋃ _k : Unit, markedPatch imaginaryAxis Complex.imCLM Complex.imCLM 1 1) ∧
    ∀ w₀ ∈ ⋃ _k : Unit, markedPatch imaginaryAxis Complex.imCLM Complex.imCLM 1 1,
      {p : ℂ | p ∈ univ ∩ (fun q => (⊤ : Submodule ℝ ℂ).starProjection (id q)) ⁻¹'
          (⋃ _k : Unit, markedPatch imaginaryAxis Complex.imCLM Complex.imCLM 1 1) ∧
        (⊤ : Submodule ℝ ℂ).starProjection
            (adjustmentMap realAxis (fun _ => 0) (fun _ => 1) (id p)) =
          adjustmentMap realAxis (fun _ => 0) (fun _ => 1) w₀} =
      {p : ℂ | p ∈ univ ∩ (fun q => (⊤ : Submodule ℝ ℂ).starProjection (id q)) ⁻¹'
          (⋃ _k : Unit, markedPatch imaginaryAxis Complex.imCLM Complex.imCLM 1 1) ∧
        (⊤ : Submodule ℝ ℂ).starProjection (id p) = w₀} := by
  have hψ : ∀ z, (fun _ : ℂ => (1 : ℝ)) ((⊤ : Submodule ℝ ℂ).starProjection z) =
      (fun _ : ℂ => (1 : ℝ)) z := fun _ => rfl
  obtain ⟨-, h2, -, h4, -⟩ := stage_two (⊤ : Submodule ℝ ℂ) realAxis le_top
    (P₃ := fun _ => 0) (ψ₃ := fun _ => 1) (fun _ => realAxis.zero_mem) hψ id univ imaginaryAxis
    (fun _ : Unit => Complex.imCLM) (fun _ : Unit => Complex.imCLM) (fun _ => 1) (fun _ => 1)
    (fun _ _ hq => im_eq_zero_of_mem_realAxis hq) (fun _ _ hq => im_eq_zero_of_mem_realAxis hq)
    (fun _ => injOn_im_markedPatch_imaginaryAxis 1 1)
  exact ⟨h2, h4⟩

theorem adjustmentMap_comp_injOn_and_im_eq_imaginaryAxis :
    InjOn (fun w => adjustmentMap (⊥ : Submodule ℝ ℂ) (fun _ => 0) (fun _ => 1)
        (adjustmentMap realAxis (fun _ => 0) (fun _ => 1) w))
      (⋃ _k : Unit, markedPatch imaginaryAxis Complex.imCLM Complex.imCLM 1 1) ∧
    ∀ p : ℂ, Complex.imCLM (adjustmentMap (⊥ : Submodule ℝ ℂ) (fun _ => 0) (fun _ => 1)
        (adjustmentMap realAxis (fun _ => 0) (fun _ => 1) (id p))) = Complex.imCLM (id p) := by
  obtain ⟨h1, -, -, h4⟩ := stage_one realAxis (⊥ : Submodule ℝ ℂ) bot_le
    (P₂ := fun _ => 0) (P₃ := fun _ => 0) (fun _ => realAxis.zero_mem)
    (fun _ => (⊥ : Submodule ℝ ℂ).zero_mem) (fun _ => 1) (fun _ => 1) id univ imaginaryAxis
    (fun _ : Unit => Complex.imCLM) (fun _ : Unit => Complex.imCLM) (fun _ => 1) (fun _ => 1)
    (fun _ _ hq => im_eq_zero_of_mem_realAxis hq) (fun _ _ hq => im_eq_zero_of_mem_realAxis hq)
    (fun _ => injOn_im_markedPatch_imaginaryAxis 1 1)
  exact ⟨h1, fun p => h4 () p⟩

theorem imaginary_unit_mem_markedPatch_imaginaryAxis :
    Complex.I ∈ markedPatch imaginaryAxis Complex.imCLM Complex.imCLM 1 1 :=
  mem_markedPatch_of_full_marker (M := ℂ) imaginaryAxis Complex.imCLM
    Complex.imCLM_norm.le Complex.imCLM Complex.imCLM_norm.le id id (fun z => z.im) (fun _ => 1)
    (c := 0) one_pos le_rfl (by simp) (by simp) (by simp) (by norm_num) (by simp) (by norm_num)
    (by norm_num) (by norm_num)

end GenericLaterTransportApplications

end DifferentialGeometry.Geometry.Collapse
