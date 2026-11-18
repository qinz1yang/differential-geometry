module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Tactic.Linter.Style
public import DifferentialGeometry.Analysis.Calculus.SecondDerivativeComposition

@[expose] public section

noncomputable section

open Set

namespace DifferentialGeometry.Analysis.Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def affineInverseHomeomorph (b : E) {r : ℝ} (hr : r ≠ 0) : E ≃ₜ E where
  toFun x := r⁻¹ • (x - b)
  invFun x := b + r • x
  left_inv x := by
    simp [smul_smul, hr, sub_eq_add_neg]
  right_inv x := by
    simp [smul_smul, hr, sub_eq_add_neg, add_assoc]
  continuous_toFun := continuous_const.smul (continuous_id.sub continuous_const)
  continuous_invFun := continuous_const.add (continuous_const.smul continuous_id)

private def spatialAffineInverseHomeomorph (b : E) {r : ℝ} (hr : r ≠ 0) :
    (ℝ × E) ≃ₜ (ℝ × E) where
  toFun p := (p.1, r⁻¹ • (p.2 - b))
  invFun p := (p.1, b + r • p.2)
  left_inv p := by
    rcases p with ⟨t, x⟩
    simp [smul_smul, hr, sub_eq_add_neg]
  right_inv p := by
    rcases p with ⟨t, x⟩
    simp [smul_smul, hr, sub_eq_add_neg, add_assoc]
  continuous_toFun :=
    continuous_fst.prodMk (continuous_const.smul (continuous_snd.sub continuous_const))
  continuous_invFun :=
    continuous_fst.prodMk (continuous_const.add (continuous_const.smul continuous_snd))

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem contDiff_comp_affine_inverse (b : E) (r : ℝ)
    {k : WithTop ℕ∞} {φ : E → F} (hφ : ContDiff ℝ k φ) :
    ContDiff ℝ k (fun z => φ (r⁻¹ • (z - b))) := by
  exact hφ.comp (contDiff_const.smul (contDiff_id.sub contDiff_const))

theorem contDiff_comp_spatial_affine_inverse (b : E) (r : ℝ)
    {k : WithTop ℕ∞} {φ : ℝ × E → F} (hφ : ContDiff ℝ k φ) :
    ContDiff ℝ k (fun p : ℝ × E => φ (p.1, r⁻¹ • (p.2 - b))) := by
  exact hφ.comp
    (contDiff_fst.prodMk (contDiff_const.smul (contDiff_snd.sub contDiff_const)))

theorem fderiv_comp_affine_inverse_apply (b : E) (r : ℝ) {φ : E → F} {z : E}
    (hφ : DifferentiableAt ℝ φ (r⁻¹ • (z - b))) (v : E) :
    fderiv ℝ (fun x => φ (r⁻¹ • (x - b))) z v =
      r⁻¹ • fderiv ℝ φ (r⁻¹ • (z - b)) v := by
  have hmap : HasFDerivAt (fun x : E => r⁻¹ • (x - b))
      (r⁻¹ • ContinuousLinearMap.id ℝ E) z :=
    ((hasFDerivAt_id z).sub_const b).const_smul r⁻¹
  have hd := (hφ.hasFDerivAt.comp z hmap).fderiv
  calc
    fderiv ℝ (fun x => φ (r⁻¹ • (x - b))) z v =
        fderiv ℝ φ (r⁻¹ • (z - b)) (r⁻¹ • v) :=
      congrArg (fun L : E →L[ℝ] F => L v) hd
    _ = r⁻¹ • fderiv ℝ φ (r⁻¹ • (z - b)) v := map_smul _ _ _

theorem fderiv_comp_spatial_affine_inverse_apply (b : E) (r : ℝ)
    {φ : ℝ × E → F} {p : ℝ × E}
    (hφ : DifferentiableAt ℝ φ (p.1, r⁻¹ • (p.2 - b))) (v : ℝ × E) :
    fderiv ℝ (fun q : ℝ × E => φ (q.1, r⁻¹ • (q.2 - b))) p v =
      fderiv ℝ φ (p.1, r⁻¹ • (p.2 - b)) (v.1, r⁻¹ • v.2) := by
  have hmap : HasFDerivAt (fun q : ℝ × E => (q.1, r⁻¹ • (q.2 - b)))
      ((ContinuousLinearMap.fst ℝ ℝ E).prod
        (r⁻¹ • ContinuousLinearMap.snd ℝ ℝ E)) p :=
    hasFDerivAt_fst.prodMk ((hasFDerivAt_snd.sub_const b).const_smul r⁻¹)
  exact congrArg (fun L : (ℝ × E) →L[ℝ] F => L v)
    (hφ.hasFDerivAt.comp p hmap).fderiv

theorem fderiv_comp_spatial_affine_inverse_time (b : E) (r : ℝ)
    {φ : ℝ × E → F} {p : ℝ × E}
    (hφ : DifferentiableAt ℝ φ (p.1, r⁻¹ • (p.2 - b))) :
    fderiv ℝ (fun q : ℝ × E => φ (q.1, r⁻¹ • (q.2 - b))) p (1, 0) =
      fderiv ℝ φ (p.1, r⁻¹ • (p.2 - b)) (1, 0) := by
  simpa only [smul_zero] using
    fderiv_comp_spatial_affine_inverse_apply b r hφ (1, 0)

theorem fderiv_comp_spatial_affine_inverse_spatial (b : E) (r : ℝ)
    {φ : ℝ × E → F} {p : ℝ × E}
    (hφ : DifferentiableAt ℝ φ (p.1, r⁻¹ • (p.2 - b))) (v : E) :
    fderiv ℝ (fun q : ℝ × E => φ (q.1, r⁻¹ • (q.2 - b))) p (0, v) =
      r⁻¹ • fderiv ℝ φ (p.1, r⁻¹ • (p.2 - b)) (0, v) := by
  rw [fderiv_comp_spatial_affine_inverse_apply b r hφ]
  simpa using
    map_smul (fderiv ℝ φ (p.1, r⁻¹ • (p.2 - b))) r⁻¹ ((0 : ℝ), v)

section ClmComp

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem fderiv_clm_comp_affine (Lf : G →L[ℝ] F) {W : ℝ → G} (hW : Differentiable ℝ W)
    (σ c a v : ℝ) :
    fderiv ℝ (fun a => Lf (W (σ * a + c))) a v = Lf (fderiv ℝ W (σ * a + c) (σ * v)) := by
  have h1 : HasFDerivAt (fun a : ℝ => σ * a + c) (σ • ContinuousLinearMap.id ℝ ℝ) a := by
    have h := ((ContinuousLinearMap.id ℝ ℝ).hasFDerivAt (x := a)).const_smul σ
    refine (h.add_const c).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
    simp [smul_eq_mul]
  have h2 := (Lf.hasFDerivAt.comp a ((hW (σ * a + c)).hasFDerivAt.comp a h1))
  have hfun : (Lf ∘ (W ∘ fun a : ℝ => σ * a + c)) = fun a => Lf (W (σ * a + c)) := rfl
  rw [hfun] at h2
  rw [h2.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul]

end ClmComp

theorem fderiv_comp_affine_inverse_at_image (b : E) {r : ℝ} (hr : r ≠ 0)
    {φ : E → F} {y : E} (hφ : DifferentiableAt ℝ φ y) (v : E) :
    fderiv ℝ (fun x => φ (r⁻¹ • (x - b))) (b + r • y) v =
      r⁻¹ • fderiv ℝ φ y v := by
  have hcancel : r⁻¹ • (b + r • y - b) = y := by
    simp [smul_smul, hr, sub_eq_add_neg, add_assoc]
  have hφ' : DifferentiableAt ℝ φ (r⁻¹ • (b + r • y - b)) := by
    simpa only [hcancel] using hφ
  simpa only [hcancel] using fderiv_comp_affine_inverse_apply b r hφ' v

theorem fderiv_comp_spatial_affine_inverse_time_at_image (b : E)
    {r : ℝ} (hr : r ≠ 0) {φ : ℝ × E → F} {t : ℝ} {y : E}
    (hφ : DifferentiableAt ℝ φ (t, y)) :
    fderiv ℝ (fun q : ℝ × E => φ (q.1, r⁻¹ • (q.2 - b))) (t, b + r • y) (1, 0) =
      fderiv ℝ φ (t, y) (1, 0) := by
  have hcancel : r⁻¹ • (b + r • y - b) = y := by
    simp [smul_smul, hr, sub_eq_add_neg, add_assoc]
  have hφ' : DifferentiableAt ℝ φ (t, r⁻¹ • (b + r • y - b)) := by
    simpa only [hcancel] using hφ
  simpa only [hcancel] using
    fderiv_comp_spatial_affine_inverse_time b r (p := (t, b + r • y)) hφ'

theorem fderiv_comp_spatial_affine_inverse_spatial_at_image (b : E)
    {r : ℝ} (hr : r ≠ 0) {φ : ℝ × E → F} {t : ℝ} {y : E}
    (hφ : DifferentiableAt ℝ φ (t, y)) (v : E) :
    fderiv ℝ (fun q : ℝ × E => φ (q.1, r⁻¹ • (q.2 - b))) (t, b + r • y) (0, v) =
      r⁻¹ • fderiv ℝ φ (t, y) (0, v) := by
  have hcancel : r⁻¹ • (b + r • y - b) = y := by
    simp [smul_smul, hr, sub_eq_add_neg, add_assoc]
  have hφ' : DifferentiableAt ℝ φ (t, r⁻¹ • (b + r • y - b)) := by
    simpa only [hcancel] using hφ
  simpa only [hcancel] using
    fderiv_comp_spatial_affine_inverse_spatial b r (p := (t, b + r • y)) hφ' v

variable {G : Type*} [Zero G]

theorem hasCompactSupport_comp_affine_inverse (b : E) {r : ℝ} (hr : r ≠ 0)
    {φ : E → G} (hφ : HasCompactSupport φ) :
    HasCompactSupport (fun z => φ (r⁻¹ • (z - b))) := by
  exact hφ.comp_homeomorph (affineInverseHomeomorph b hr)

theorem hasCompactSupport_comp_spatial_affine_inverse (b : E) {r : ℝ} (hr : r ≠ 0)
    {φ : ℝ × E → G} (hφ : HasCompactSupport φ) :
    HasCompactSupport (fun p : ℝ × E => φ (p.1, r⁻¹ • (p.2 - b))) := by
  exact hφ.comp_homeomorph (spatialAffineInverseHomeomorph b hr)

theorem tsupport_comp_affine_inverse_subset (b : E) {r : ℝ} (hr : r ≠ 0)
    {φ : E → G} {Ω : Set E} (hφ : tsupport φ ⊆ Ω) :
    tsupport (fun z => φ (r⁻¹ • (z - b))) ⊆ (fun y => b + r • y) '' Ω := by
  intro z hz
  have hz' : r⁻¹ • (z - b) ∈ tsupport φ :=
    tsupport_comp_subset_preimage φ
      (continuous_const.smul (continuous_id.sub continuous_const)) hz
  refine ⟨r⁻¹ • (z - b), hφ hz', ?_⟩
  simp [smul_smul, hr, sub_eq_add_neg]

theorem tsupport_comp_spatial_affine_inverse_subset (b : E) {r : ℝ} (hr : r ≠ 0)
    {φ : ℝ × E → G} {T : Set ℝ} {Ω : Set E}
    (hφ : tsupport φ ⊆ T ×ˢ Ω) :
    tsupport (fun p : ℝ × E => φ (p.1, r⁻¹ • (p.2 - b))) ⊆
      T ×ˢ ((fun y => b + r • y) '' Ω) := by
  intro p hp
  have hp' : (p.1, r⁻¹ • (p.2 - b)) ∈ tsupport φ :=
    tsupport_comp_subset_preimage φ
      (continuous_fst.prodMk (continuous_const.smul
        (continuous_snd.sub continuous_const))) hp
  refine ⟨(hφ hp').1, ⟨r⁻¹ • (p.2 - b), (hφ hp').2, ?_⟩⟩
  simp [smul_smul, hr, sub_eq_add_neg]

theorem tsupport_comp_affine_inverse_subset_of_preimage (b : E) {r : ℝ} (hr : r ≠ 0)
    {φ : E → G} {Ω : Set E} (hφ : tsupport φ ⊆ (fun y => b + r • y) ⁻¹' Ω) :
    tsupport (fun z => φ (r⁻¹ • (z - b))) ⊆ Ω := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := tsupport_comp_affine_inverse_subset b hr hφ hz
  exact hy

theorem tsupport_comp_spatial_affine_inverse_subset_of_preimage
    (b : E) {r : ℝ} (hr : r ≠ 0) {φ : ℝ × E → G} {T : Set ℝ} {Ω : Set E}
    (hφ : tsupport φ ⊆ T ×ˢ ((fun y => b + r • y) ⁻¹' Ω)) :
    tsupport (fun p : ℝ × E => φ (p.1, r⁻¹ • (p.2 - b))) ⊆ T ×ˢ Ω := by
  intro p hp
  obtain ⟨ht, y, hy, heq⟩ := tsupport_comp_spatial_affine_inverse_subset b hr hφ hp
  exact ⟨ht, heq ▸ hy⟩

end DifferentialGeometry.Analysis.Calculus

namespace DifferentialGeometry.Analysis

theorem iteratedFDeriv_affine_comp_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {W : ℝ → F} (hW : ContDiff ℝ 2 W) {B : ℝ} (hB : 0 ≤ B)
    (h1 : ∀ y, ‖fderiv ℝ W y‖ ≤ B)
    (h2 : ∀ y, ‖fderiv ℝ (fderiv ℝ W) y‖ ≤ B) {σ c : ℝ} (hσ : |σ| ≤ 1)
    (a : ℝ) {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ 2) :
    ‖iteratedFDeriv ℝ n (fun a => W (σ * a + c)) a‖ ≤ B := by
  let W' : ℝ → F := fun y => W (y + c)
  let Lσ : ℝ →L[ℝ] ℝ := σ • ContinuousLinearMap.id ℝ ℝ
  have hW' : ContDiff ℝ 2 W' := hW.comp (contDiff_id.add contDiff_const)
  have hd1 : ∀ y, fderiv ℝ W' y = fderiv ℝ W (y + c) := fun y => fderiv_comp_add_right c
  have hDW' : fderiv ℝ W' = fun y => fderiv ℝ W (y + c) := funext hd1
  have hd2 : ∀ y, fderiv ℝ (fderiv ℝ W') y = fderiv ℝ (fderiv ℝ W) (y + c) := by
    intro y
    rw [hDW']
    exact fderiv_comp_add_right (f := fderiv ℝ W) c
  have hL : ‖Lσ‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
    change ‖σ • y‖ ≤ 1 * ‖y‖
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hσ (norm_nonneg y)
  obtain ⟨hb1, hb2⟩ := linear_precomp_derivative_bounds Lσ hW' zero_le_one hB hB hL
    (fun y => (hd1 y).symm ▸ h1 (y + c)) (fun y => (hd2 y).symm ▸ h2 (y + c)) a
  have hfun : (fun a => W (σ * a + c)) = W' ∘ Lσ := by
    funext y
    change W (σ * y + c) = W (σ • y + c)
    rw [smul_eq_mul]
  rw [hfun]
  interval_cases n
  · rw [norm_iteratedFDeriv_one]
    simpa using hb1
  · rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
    simpa using hb2


theorem fderiv_real_affine_comp_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : ℝ → E} {σ c a : ℝ} (hW : DifferentiableAt ℝ W (σ * a + c)) (h : ℝ) :
    fderiv ℝ (fun y => W (σ * y + c)) a h = fderiv ℝ W (σ * a + c) (σ * h) := by
  have haff : HasFDerivAt (fun y : ℝ => σ * y + c) (σ • ContinuousLinearMap.id ℝ ℝ) a :=
    ((hasFDerivAt_id a).const_smul σ).add_const c
  have hD := (hW.hasFDerivAt.comp a haff).fderiv
  change fderiv ℝ (W ∘ fun y : ℝ => σ * y + c) a h = _
  rw [hD, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul]

theorem norm_fderiv_affine_comp_le {E F' G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {W : F' → G} (hW : ContDiff ℝ 2 W) {B c : ℝ} (hB : 0 ≤ B)
    (h1 : ∀ y, ‖fderiv ℝ W y‖ ≤ B) (h2 : ∀ y, ‖fderiv ℝ (fderiv ℝ W) y‖ ≤ B)
    (A : E →L[ℝ] F') (hA : ‖A‖ ≤ c) (y₀ : F') (a : E) :
    ‖fderiv ℝ (fun a => W (A a + y₀)) a‖ ≤ c * B ∧
      ‖fderiv ℝ (fderiv ℝ (fun a => W (A a + y₀))) a‖ ≤ c ^ 2 * B := by
  let k : E → F' := fun a => A a + y₀
  have hfun : (fun a => W (A a + y₀)) = W ∘ k := rfl
  have hk : ∀ b, HasFDerivAt k A b := fun b => A.hasFDerivAt.add_const y₀
  have hDk : fderiv ℝ k = fun _ => A := funext fun b => (hk b).fderiv
  have hkd : Differentiable ℝ k := fun b => (hk b).differentiableAt
  have hWd : Differentiable ℝ W := hW.differentiable (by norm_num)
  have hDW : Differentiable ℝ (fderiv ℝ W) :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp hW).2.2.differentiable (by norm_num)
  have hDDk : fderiv ℝ (fderiv ℝ k) a = 0 := by
    rw [hDk]
    exact fderiv_const_apply A
  rw [hfun]
  constructor
  · rw [fderiv_comp a (hWd (k a)) (hkd a), (hk a).fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc ‖fderiv ℝ W (k a)‖ * ‖A‖ ≤ B * c := mul_le_mul (h1 _) hA (norm_nonneg _) hB
      _ = c * B := mul_comm _ _
  · have hDkd : DifferentiableAt ℝ (fderiv ℝ k) a := by
      rw [hDk]
      exact differentiableAt_const A
    refine (norm_second_fderiv_comp_le hWd hkd (hDW (k a)) hDkd).trans ?_
    rw [hDDk, norm_zero, mul_zero, add_zero, (hk a).fderiv]
    have hA2 : ‖A‖ ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hA 2
    calc ‖fderiv ℝ (fderiv ℝ W) (k a)‖ * ‖A‖ ^ 2 ≤ B * c ^ 2 :=
          mul_le_mul (h2 _) hA2 (sq_nonneg _) hB
      _ = c ^ 2 * B := mul_comm _ _

end DifferentialGeometry.Analysis

end
