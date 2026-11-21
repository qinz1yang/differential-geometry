module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import DifferentialGeometry.Analysis.Calculus.CompositionBounds
public import DifferentialGeometry.Analysis.Calculus.OrthogonalBlockDerivatives
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Tactic.GCongr
public import DifferentialGeometry.Analysis.Calculus.BilinearBounds
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Tactic.FieldSimp
public import DifferentialGeometry.Analysis.Calculus.SecondDerivativeComposition
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import DifferentialGeometry.Analysis.Calculus.WeightedAffineCutoff

@[expose] public section

section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem unit_scalar_product_derivative_bounds {f g : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) {x : E} {a b A B : ℝ}
    (hfv : |f x| ≤ 1) (hgv : |g x| ≤ 1)
    (hDf : ‖fderiv ℝ f x‖ ≤ a) (hDg : ‖fderiv ℝ g x‖ ≤ b)
    (hDDf : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ A)
    (hDDg : ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ B) :
    ‖fderiv ℝ (fun y => f y * g y) x‖ ≤ a + b ∧
      ‖fderiv ℝ (fderiv ℝ (fun y => f y * g y)) x‖ ≤ A + 2 * a * b + B := by
  have ha : 0 ≤ a := (norm_nonneg _).trans hDf
  have hA : 0 ≤ A := (norm_nonneg _).trans hDDf
  let T : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hT : ‖T‖ = 1 := ContinuousLinearMap.opNorm_lsmul ℝ ℝ
  have hf' := hf.differentiable (by norm_num)
  have hg' := hg.differentiable (by norm_num)
  have hDf' : Differentiable ℝ (fderiv ℝ f) :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp hf).2.2.differentiable (by norm_num)
  have hDg' : Differentiable ℝ (fderiv ℝ g) :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp hg).2.2.differentiable (by norm_num)
  have h1 := T.norm_fderiv_bilinear_le (hf' x) (hg' x)
  have h2 := T.norm_second_fderiv_bilinear_le hf' hg' (hDf' x) (hDg' x)
  simp only [hT, one_mul, Real.norm_eq_abs] at h1 h2
  constructor
  · apply h1.trans
    calc
      _ ≤ 1 * b + a * 1 := by gcongr
      _ = _ := by ring
  · apply h2.trans
    calc
      _ ≤ 1 * B + 2 * a * b + A * 1 := by gcongr
      _ = _ := by ring

theorem finite_sum_derivative_bounds {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {f : ι → E → H}
    (hf : ∀ i, ContDiff ℝ 2 (f i)) {a b : ℝ}
    (hfirst : ∀ i x, ‖fderiv ℝ (f i) x‖ ≤ a)
    (hsecond : ∀ i x, ‖fderiv ℝ (fderiv ℝ (f i)) x‖ ≤ b) (x : E) :
    ‖fderiv ℝ (fun y => ∑ i, f i y) x‖ ≤ (Fintype.card ι : ℝ) * a ∧
      ‖fderiv ℝ (fderiv ℝ (fun y => ∑ i, f i y)) x‖ ≤ (Fintype.card ι : ℝ) * b := by
  have hd (i : ι) := (hf i).differentiable (by norm_num)
  have hDd (i : ι) : Differentiable ℝ (fderiv ℝ (f i)) :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp (hf i)).2.2.differentiable (by norm_num)
  have heq : fderiv ℝ (fun y => ∑ i, f i y) = fun y => ∑ i, fderiv ℝ (f i) y := by
    funext y
    exact fderiv_fun_sum (fun i _ => hd i y)
  rw [heq, fderiv_fun_sum (fun i _ => hDd i x)]
  constructor
  · exact (norm_sum_le _ _).trans (by simpa using Finset.sum_le_sum (s := (Finset.univ : Finset ι)) (fun i _ => hfirst i x))
  · exact (norm_sum_le _ _).trans (by simpa using Finset.sum_le_sum (s := (Finset.univ : Finset ι)) (fun i _ => hsecond i x))

end DifferentialGeometry.Analysis
end

section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def edgeCutoff (Δ : ℝ) (f g : ℝ → ℝ) (u v : E →L[ℝ] ℝ) (x : E) : ℝ :=
  f (Δ⁻¹ * u x) * g (Δ⁻¹ * v x)

noncomputable def jointEdgeCutoff {ι : Type*} [Fintype ι]
    (Δ : ℝ) (f g h χ : ℝ → ℝ) (u : ι → E →L[ℝ] ℝ) (v : E →L[ℝ] ℝ) (x : E) : ℝ :=
  h (Δ⁻¹ * v x) * χ (∑ i, edgeCutoff Δ f g (u i) v x)

theorem contDiff_edgeCutoff {f g : ℝ → ℝ} {n : WithTop ℕ∞}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) (Δ : ℝ) (u v : E →L[ℝ] ℝ) :
    ContDiff ℝ n (edgeCutoff Δ f g u v) :=
  (hf.comp (contDiff_const.mul u.contDiff)).mul (hg.comp (contDiff_const.mul v.contDiff))

theorem contDiff_jointEdgeCutoff {ι : Type*} [Fintype ι] {f g h χ : ℝ → ℝ}
    {n : WithTop ℕ∞} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g)
    (hh : ContDiff ℝ n h) (hχ : ContDiff ℝ n χ)
    (Δ : ℝ) (u : ι → E →L[ℝ] ℝ) (v : E →L[ℝ] ℝ) :
    ContDiff ℝ n (jointEdgeCutoff Δ f g h χ u v) :=
  (hh.comp (contDiff_const.mul v.contDiff)).mul
    (hχ.comp (ContDiff.sum fun i _ => contDiff_edgeCutoff hf hg Δ (u i) v))

theorem edgeCutoff_mem_Icc {f g : ℝ → ℝ} (hf : ∀ x, f x ∈ Set.Icc 0 1)
    (hg : ∀ x, g x ∈ Set.Icc 0 1) (Δ : ℝ) (u v : E →L[ℝ] ℝ) (x : E) :
    edgeCutoff Δ f g u v x ∈ Set.Icc 0 1 := by
  exact ⟨mul_nonneg (hf _).1 (hg _).1,
    (mul_le_mul (hf _).2 (hg _).2 (hg _).1 (by norm_num)).trans_eq (one_mul _)⟩

theorem jointEdgeCutoff_mem_Icc {ι : Type*} [Fintype ι] {h χ : ℝ → ℝ}
    (hh : ∀ x, h x ∈ Set.Icc 0 1) (hχ : ∀ x, χ x ∈ Set.Icc 0 1)
    (Δ : ℝ) (f g : ℝ → ℝ) (u : ι → E →L[ℝ] ℝ) (v : E →L[ℝ] ℝ) (x : E) :
    jointEdgeCutoff Δ f g h χ u v x ∈ Set.Icc 0 1 := by
  exact ⟨mul_nonneg (hh _).1 (hχ _).1,
    (mul_le_mul (hh _).2 (hχ _).2 (hχ _).1 (by norm_num)).trans_eq (one_mul _)⟩

private theorem scaled_coordinate_bounds (u : E →L[ℝ] ℝ) (hu : ‖u‖ ≤ 1)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {Δ P : ℝ} (hΔ : 0 < Δ) (hP : 0 ≤ P)
    (hD : ∀ x, ‖fderiv ℝ f x‖ ≤ P) (hDD : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ P) (x : E) :
    ‖fderiv ℝ (fun y => f (Δ⁻¹ * u y)) x‖ ≤ P * Δ⁻¹ ∧
      ‖fderiv ℝ (fderiv ℝ (fun y => f (Δ⁻¹ * u y))) x‖ ≤ P * Δ⁻¹ ^ 2 := by
  let U : E →L[ℝ] ℝ := Δ⁻¹ • u
  have hU : ‖U‖ ≤ Δ⁻¹ := by
    rw [show U = Δ⁻¹ • u from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hΔ)]
    exact (mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hΔ.le)).trans_eq (mul_one _)
  exact linear_precomp_derivative_bounds U hf (inv_nonneg.mpr hΔ.le) hP hP hU hD hDD x

theorem edgeCutoff_derivative_bounds {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) {Δ P : ℝ} (hΔ : 0 < Δ) (hP : 1 ≤ P)
    (hfv : ∀ x, f x ∈ Set.Icc 0 1) (hgv : ∀ x, g x ∈ Set.Icc 0 1)
    (hDf : ∀ x, ‖fderiv ℝ f x‖ ≤ P) (hDg : ∀ x, ‖fderiv ℝ g x‖ ≤ P)
    (hDDf : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ P)
    (hDDg : ∀ x, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ P)
    (u v : E →L[ℝ] ℝ) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (x : E) :
    ‖fderiv ℝ (edgeCutoff Δ f g u v) x‖ ≤ 2 * P * Δ⁻¹ ∧
      ‖fderiv ℝ (fderiv ℝ (edgeCutoff Δ f g u v)) x‖ ≤ 4 * P ^ 2 * Δ⁻¹ ^ 2 := by
  have hP0 : 0 ≤ P := by linarith
  have hfb := scaled_coordinate_bounds u hu hf hΔ hP0 hDf hDDf x
  have hgb := scaled_coordinate_bounds v hv hg hΔ hP0 hDg hDDg x
  have hh := unit_scalar_product_derivative_bounds
    (hf.comp (contDiff_const.mul u.contDiff)) (hg.comp (contDiff_const.mul v.contDiff))
    (x := x) (by dsimp only [Function.comp_apply]; rw [abs_of_nonneg (hfv _).1]; exact (hfv _).2)
    (by dsimp only [Function.comp_apply]; rw [abs_of_nonneg (hgv _).1]; exact (hgv _).2) hfb.1 hgb.1 hfb.2 hgb.2
  constructor
  · exact hh.1.trans_eq (by ring)
  · apply hh.2.trans
    have hsq : P ≤ P ^ 2 := by nlinarith
    have hp := mul_le_mul_of_nonneg_right hsq (sq_nonneg Δ⁻¹)
    nlinarith

theorem edgeCutoff_weight_bound {f g : ℝ → ℝ} {Δ : ℝ} (hΔ : 0 < Δ)
    (hf : tsupport f ⊆ Set.Icc (-9) 9) (u v : E →L[ℝ] ℝ) {x : E}
    (hx : x ∈ tsupport (edgeCutoff Δ f g u v)) : |u x| ≤ 9 * Δ := by
  have hs := tsupport_mul_subset_left hx
  have ht := hf (tsupport_comp_subset_preimage f (continuous_const.mul u.continuous) hs)
  have hh : |Δ⁻¹ * u x| ≤ 9 := abs_le.mpr ht
  rw [abs_mul, abs_of_pos (inv_pos.mpr hΔ)] at hh
  have hm := mul_le_mul_of_nonneg_left hh hΔ.le
  rwa [← mul_assoc, mul_inv_cancel₀ hΔ.ne', one_mul, mul_comm Δ] at hm

theorem jointEdgeCutoff_weight_bound {ι : Type*} [Fintype ι] {f g h χ : ℝ → ℝ}
    {Δ : ℝ} (hΔ : 0 < Δ) (hh : tsupport h ⊆ Set.Icc (1 / 5) 9)
    (u : ι → E →L[ℝ] ℝ) (v : E →L[ℝ] ℝ) {x : E}
    (hx : x ∈ tsupport (jointEdgeCutoff Δ f g h χ u v)) : |v x| ≤ 9 * Δ := by
  have hs := tsupport_mul_subset_left hx
  have ht := hh (tsupport_comp_subset_preimage h (continuous_const.mul v.continuous) hs)
  change 1 / 5 ≤ Δ⁻¹ * v x ∧ Δ⁻¹ * v x ≤ 9 at ht
  have hb : |Δ⁻¹ * v x| ≤ 9 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
  rw [abs_mul, abs_of_pos (inv_pos.mpr hΔ)] at hb
  have hm := mul_le_mul_of_nonneg_left hb hΔ.le
  rwa [← mul_assoc, mul_inv_cancel₀ hΔ.ne', one_mul, mul_comm Δ] at hm

theorem jointEdgeCutoff_derivative_bounds {ι : Type*} [Fintype ι]
    {f g h χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hh : ContDiff ℝ 2 h) (hχ : ContDiff ℝ 2 χ) {Δ P : ℝ} (hΔ : 0 < Δ) (hP : 1 ≤ P)
    (hfv : ∀ x, f x ∈ Set.Icc 0 1) (hgv : ∀ x, g x ∈ Set.Icc 0 1)
    (hhv : ∀ x, h x ∈ Set.Icc 0 1) (hχv : ∀ x, χ x ∈ Set.Icc 0 1)
    (hDf : ∀ x, ‖fderiv ℝ f x‖ ≤ P) (hDg : ∀ x, ‖fderiv ℝ g x‖ ≤ P)
    (hDh : ∀ x, ‖fderiv ℝ h x‖ ≤ P) (hDχ : ∀ x, ‖fderiv ℝ χ x‖ ≤ P)
    (hDDf : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ P)
    (hDDg : ∀ x, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ P)
    (hDDh : ∀ x, ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ P)
    (hDDχ : ∀ x, ‖fderiv ℝ (fderiv ℝ χ) x‖ ≤ P)
    (u : ι → E →L[ℝ] ℝ) (v : E →L[ℝ] ℝ)
    (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ‖v‖ ≤ 1) (x : E) :
    let n : ℝ := Fintype.card ι
    ‖fderiv ℝ (jointEdgeCutoff Δ f g h χ u v) x‖ ≤ (1 + 2 * n) * P ^ 2 * Δ⁻¹ ∧
      ‖fderiv ℝ (fderiv ℝ (jointEdgeCutoff Δ f g h χ u v)) x‖ ≤
        (1 + 8 * n + 4 * n ^ 2) * P ^ 3 * Δ⁻¹ ^ 2 := by
  let n : ℝ := Fintype.card ι
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hP0 : 0 ≤ P := by linarith
  have ht : 0 ≤ Δ⁻¹ := inv_nonneg.mpr hΔ.le
  let z (i : ι) := edgeCutoff Δ f g (u i) v
  let Z : E → ℝ := fun y => ∑ i, z i y
  have hz (i : ι) : ContDiff ℝ 2 (z i) := contDiff_edgeCutoff hf hg Δ (u i) v
  have hZ : ContDiff ℝ 2 Z := ContDiff.sum fun i _ => hz i
  have hzb (i : ι) (y : E) := edgeCutoff_derivative_bounds hf hg hΔ hP hfv hgv
    hDf hDg hDDf hDDg (u i) v (hu i) hv y
  have hZb := finite_sum_derivative_bounds hz
    (fun i y => (hzb i y).1) (fun i y => (hzb i y).2) x
  have hZ1 : ‖fderiv ℝ Z x‖ ≤ n * (2 * P * Δ⁻¹) := hZb.1
  have hZ2 : ‖fderiv ℝ (fderiv ℝ Z) x‖ ≤ n * (4 * P ^ 2 * Δ⁻¹ ^ 2) := hZb.2
  have hχd := hχ.differentiable (by norm_num)
  have hZd := hZ.differentiable (by norm_num)
  have hDχd : Differentiable ℝ (fderiv ℝ χ) := hχ.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2) |>.differentiable (by norm_num)
  have hDZd : Differentiable ℝ (fderiv ℝ Z) := hZ.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2) |>.differentiable (by norm_num)
  have hχZ1 : ‖fderiv ℝ (χ ∘ Z) x‖ ≤ 2 * n * P ^ 2 * Δ⁻¹ := by
    rw [fderiv_comp x (hχd (Z x)) (hZd x)]
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    calc
      _ ≤ P * (n * (2 * P * Δ⁻¹)) := by gcongr; exact hDχ _
      _ = _ := by ring
  have hχZ2 : ‖fderiv ℝ (fderiv ℝ (χ ∘ Z)) x‖ ≤ 4 * (n ^ 2 + n) * P ^ 3 * Δ⁻¹ ^ 2 := by
    apply (norm_second_fderiv_comp_le hχd hZd (hDχd (Z x)) (hDZd x)).trans
    calc
      _ ≤ P * (n * (2 * P * Δ⁻¹)) ^ 2 + P * (n * (4 * P ^ 2 * Δ⁻¹ ^ 2)) := by
        gcongr
        · exact hDDχ _
        · exact hDχ _
      _ = _ := by ring
  have hhbound := scaled_coordinate_bounds v hv hh hΔ hP0 hDh hDDh x
  have hprod := unit_scalar_product_derivative_bounds
    (hh.comp (contDiff_const.mul v.contDiff)) (hχ.comp hZ)
    (x := x) (by dsimp only [Function.comp_apply]; rw [abs_of_nonneg (hhv _).1]; exact (hhv _).2)
    (by dsimp only [Function.comp_apply]; rw [abs_of_nonneg (hχv _).1]; exact (hχv _).2)
    hhbound.1 hχZ1 hhbound.2 hχZ2
  have hP2 : P ≤ P ^ 2 := by nlinarith
  have hP3 : P ≤ P ^ 3 := by
    have hp := mul_le_mul_of_nonneg_left hP2 hP0
    nlinarith
  dsimp only
  constructor
  · apply hprod.1.trans
    have hp := mul_le_mul_of_nonneg_right hP2 ht
    nlinarith
  · apply hprod.2.trans
    have hp := mul_le_mul_of_nonneg_right hP3 (sq_nonneg Δ⁻¹)
    nlinarith

theorem jointEdgeCutoff_eq_zero_of_all_edgeCutoff_zero {ι : Type*} [Fintype ι]
    {Δ : ℝ} {f g h χ : ℝ → ℝ} (hχ : χ 0 = 0)
    (u : ι → E →L[ℝ] ℝ) (v : E →L[ℝ] ℝ) {x : E}
    (hx : ∀ i, edgeCutoff Δ f g (u i) v x = 0) : jointEdgeCutoff Δ f g h χ u v x = 0 := by
  simp only [jointEdgeCutoff, hx, Finset.sum_const_zero, hχ, mul_zero]

theorem joint_cutoff_common_constant {n P : ℝ} (hn : 0 ≤ n) (hP : 1 ≤ P) :
    let K := 10 * (n + 1) ^ 2 * P ^ 3
    2 * P ≤ K ∧ 4 * P ^ 2 ≤ K ∧ (1 + 2 * n) * P ^ 2 ≤ K ∧
      (1 + 8 * n + 4 * n ^ 2) * P ^ 3 ≤ K := by
  have hP0 : 0 ≤ P := by linarith
  have hP2 : P ≤ P ^ 2 := by nlinarith
  have hP23 : P ^ 2 ≤ P ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left hP2 hP0]
  have hP3 : P ≤ P ^ 3 := hP2.trans hP23
  have h1 : 2 ≤ 10 * (n + 1) ^ 2 := by nlinarith [sq_nonneg n]
  have h2 : 4 ≤ 10 * (n + 1) ^ 2 := by nlinarith [sq_nonneg n]
  have h3 : 1 + 2 * n ≤ 10 * (n + 1) ^ 2 := by nlinarith [sq_nonneg n]
  have h4 : 1 + 8 * n + 4 * n ^ 2 ≤ 10 * (n + 1) ^ 2 := by nlinarith [sq_nonneg n]
  exact ⟨(mul_le_mul_of_nonneg_left hP3 (by norm_num)).trans
      (mul_le_mul_of_nonneg_right h1 (pow_nonneg hP0 _)),
    (mul_le_mul_of_nonneg_left hP23 (by norm_num)).trans
      (mul_le_mul_of_nonneg_right h2 (pow_nonneg hP0 _)),
    (mul_le_mul_of_nonneg_left hP23 (by positivity)).trans
      (mul_le_mul_of_nonneg_right h3 (pow_nonneg hP0 _)),
    mul_le_mul_of_nonneg_right h4 (pow_nonneg hP0 _)⟩

end DifferentialGeometry.Analysis
end

section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def weightedCoordinateCutoff (s : ℝ) (φ : E → ℝ) (u : E →L[ℝ] ℝ)
    (x : E) : WithLp 2 (ℝ × ℝ) := φ x • WithLp.toLp 2 (s * u x, s)

theorem contDiff_weightedCoordinateCutoff {φ : E → ℝ} {n : WithTop ℕ∞}
    (hφ : ContDiff ℝ n φ) (s : ℝ) (u : E →L[ℝ] ℝ) :
    ContDiff ℝ n (weightedCoordinateCutoff s φ u) :=
  hφ.smul ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.contDiff.comp
    ((contDiff_const.mul u.contDiff).prodMk contDiff_const))

theorem weightedCoordinateCutoff_bounds {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    (u : E →L[ℝ] ℝ) (hu : ‖u‖ ≤ 1) {s Δ K : ℝ}
    (hs : |s| ≤ 2) (hΔ : 1 ≤ Δ) (hK : 0 ≤ K)
    (hvalue : ∀ y, φ y ∈ Set.Icc 0 1)
    (hfirst : ∀ y, ‖fderiv ℝ φ y‖ ≤ K / Δ)
    (hsecond : ∀ y, ‖fderiv ℝ (fderiv ℝ φ) y‖ ≤ K / Δ ^ 2)
    (hsupport : ∀ y ∈ tsupport φ, |u y| ≤ 9 * Δ) (x : E) :
    ‖weightedCoordinateCutoff s φ u x‖ ≤ 20 * Δ ∧
      ‖fderiv ℝ (weightedCoordinateCutoff s φ u) x‖ ≤ 2 + 20 * K ∧
      ‖fderiv ℝ (fderiv ℝ (weightedCoordinateCutoff s φ u)) x‖ ≤ 24 * K / Δ := by
  have hΔ0 : 0 < Δ := by linarith
  let L : E →L[ℝ] WithLp 2 (ℝ × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap.comp ((s • u).prod 0)
  let b : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (0, s)
  have hLy (y : E) : ‖L y‖ = |s| * |u y| := by
    change ‖WithLp.toLp 2 (s * u y, (0 : ℝ))‖ = _
    rw [WithLp.norm_toLp_fst, Real.norm_eq_abs, abs_mul]
  have hL : ‖L‖ ≤ 2 := by
    apply L.opNorm_le_bound (by norm_num)
    intro y
    rw [hLy]
    have hy : |u y| ≤ ‖y‖ := (u.le_opNorm y).trans
      ((mul_le_mul_of_nonneg_right hu (norm_nonneg y)).trans_eq (one_mul _))
    exact mul_le_mul hs hy (abs_nonneg _) (by norm_num)
  have hb : ‖b‖ = |s| := by
    change ‖WithLp.toLp 2 ((0 : ℝ), s)‖ = _
    rw [WithLp.norm_toLp_snd, Real.norm_eq_abs]
  have hweight (y : E) (hy : y ∈ tsupport φ) : ‖L y + b‖ ≤ 20 * Δ := by
    have ht := norm_add_le (L y) b
    rw [hLy, hb] at ht
    have hm := mul_le_mul hs (hsupport y hy) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith
  have heq : (fun y => φ y • (L y + b)) = weightedCoordinateCutoff s φ u := by
    funext y
    apply (WithLp.equiv 2 (ℝ × ℝ)).injective
    simp [L, b, weightedCoordinateCutoff]
  have hbnd := weighted_affine_cutoff_derivative_bounds L b hφ (M := 1) (by norm_num)
    (C := 20 * Δ) (by positivity) (div_nonneg hK hΔ0.le) (div_nonneg hK (sq_nonneg Δ))
    (fun y => by rw [abs_of_nonneg (hvalue y).1]; exact (hvalue y).2)
    hfirst hsecond hweight x
  dsimp only at hbnd
  rw [heq] at hbnd
  have h1 : K / Δ * (20 * Δ) = 20 * K := by field_simp
  have h2 : K / Δ ^ 2 * (20 * Δ) = 20 * K / Δ := by field_simp
  rw [h1, h2] at hbnd
  refine ⟨?_, ?_, ?_⟩
  · rw [← congrFun heq x, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hvalue x).1]
    by_cases hx : x ∈ tsupport φ
    · exact (mul_le_mul (hvalue x).2 (hweight x hx) (norm_nonneg _) (by norm_num)).trans_eq
        (one_mul _)
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
      positivity
  · nlinarith [hbnd.1]
  · have hm := mul_le_mul_of_nonneg_left hL (show 0 ≤ 2 * (K / Δ) by positivity)
    calc
      _ ≤ 2 * (K / Δ) * 2 + 20 * K / Δ := by nlinarith [hbnd.2]
      _ = _ := by ring

end DifferentialGeometry.Analysis
end


set_option autoImplicit false

namespace DifferentialGeometry.Analysis

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

noncomputable def jointCutoffBlockFamily (Δ : ℝ) (s : ι → ℝ) (f g h χ : ℝ → ℝ)
    (u : ι → E →L[ℝ] ℝ) (v : E →L[ℝ] ℝ) : Option ι → E → WithLp 2 (ℝ × ℝ)
  | none => weightedCoordinateCutoff 1 (jointEdgeCutoff Δ f g h χ u v) v
  | some i => weightedCoordinateCutoff (s i) (edgeCutoff Δ f g (u i) v) (u i)

noncomputable def jointCutoffNetwork (Δ : ℝ) (s : ι → ℝ) (f g h χ : ℝ → ℝ)
    (u : ι → E →L[ℝ] ℝ) (v : E →L[ℝ] ℝ) : E → PiLp 2 (fun _ : Option ι => WithLp 2 (ℝ × ℝ)) :=
  orthogonalBlocks (jointCutoffBlockFamily Δ s f g h χ u v)

theorem contDiff_jointCutoffNetwork {f g h χ : ℝ → ℝ} {n : WithTop ℕ∞}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) (hh : ContDiff ℝ n h) (hχ : ContDiff ℝ n χ)
    (Δ : ℝ) (s : ι → ℝ) (u : ι → E →L[ℝ] ℝ) (v : E →L[ℝ] ℝ) :
    ContDiff ℝ n (jointCutoffNetwork Δ s f g h χ u v) := by
  refine contDiff_piLp' (p := 2) (fun i => ?_)
  cases i with
  | none => exact contDiff_weightedCoordinateCutoff (contDiff_jointEdgeCutoff hf hg hh hχ Δ u v) 1 v
  | some i => exact contDiff_weightedCoordinateCutoff (contDiff_edgeCutoff hf hg Δ (u i) v) (s i) (u i)

theorem jointCutoffNetwork_bounds {f g h χ : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h) (hχ : ContDiff ℝ 2 χ)
    {Δ P : ℝ} (hΔ : 1 ≤ Δ) (hP : 1 ≤ P)
    (hfv : ∀ x, f x ∈ Set.Icc 0 1) (hgv : ∀ x, g x ∈ Set.Icc 0 1)
    (hhv : ∀ x, h x ∈ Set.Icc 0 1) (hχv : ∀ x, χ x ∈ Set.Icc 0 1)
    (hDf : ∀ x, ‖fderiv ℝ f x‖ ≤ P) (hDg : ∀ x, ‖fderiv ℝ g x‖ ≤ P)
    (hDh : ∀ x, ‖fderiv ℝ h x‖ ≤ P) (hDχ : ∀ x, ‖fderiv ℝ χ x‖ ≤ P)
    (hDDf : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ P)
    (hDDg : ∀ x, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ P)
    (hDDh : ∀ x, ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ P)
    (hDDχ : ∀ x, ‖fderiv ℝ (fderiv ℝ χ) x‖ ≤ P)
    (hfsupp : tsupport f ⊆ Set.Icc (-9) 9) (hhsupp : tsupport h ⊆ Set.Icc (1 / 5) 9)
    (s : ι → ℝ) (hs : ∀ i, s i ∈ Set.Icc (1 / 2) 2)
    (u : ι → E →L[ℝ] ℝ) (v : E →L[ℝ] ℝ)
    (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ‖v‖ ≤ 1) (x : E) :
    let N : ℝ := (Fintype.card ι : ℝ) + 1
    let K := 10 * N ^ 2 * P ^ 3
    ‖jointCutoffNetwork Δ s f g h χ u v x‖ ≤ 20 * Real.sqrt N * Δ ∧
      ‖fderiv ℝ (jointCutoffNetwork Δ s f g h χ u v) x‖ ≤ Real.sqrt N * (2 + 20 * K) ∧
      ‖fderiv ℝ (fderiv ℝ (jointCutoffNetwork Δ s f g h χ u v)) x‖ ≤
        24 * Real.sqrt N * K / Δ := by
  let N : ℝ := (Fintype.card ι : ℝ) + 1
  let K := 10 * N ^ 2 * P ^ 3
  have hΔ0 : 0 < Δ := by linarith
  have hP0 : 0 ≤ P := by linarith
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hconstants := joint_cutoff_common_constant (n := (Fintype.card ι : ℝ)) (by positivity) hP
  let b := jointCutoffBlockFamily Δ s f g h χ u v
  have hb (i : Option ι) (y : E) :
      ‖b i y‖ ≤ 20 * Δ ∧ ‖fderiv ℝ (b i) y‖ ≤ 2 + 20 * K ∧
        ‖fderiv ℝ (fderiv ℝ (b i)) y‖ ≤ 24 * K / Δ := by
    cases i with
    | none =>
      apply weightedCoordinateCutoff_bounds (contDiff_jointEdgeCutoff hf hg hh hχ Δ u v) v hv
        (by norm_num) hΔ hK (jointEdgeCutoff_mem_Icc hhv hχv Δ f g u v)
      · intro z
        have hbound := (jointEdgeCutoff_derivative_bounds hf hg hh hχ hΔ0 hP hfv hgv hhv hχv
          hDf hDg hDh hDχ hDDf hDDg hDDh hDDχ u v hu hv z).1
        exact hbound.trans (by simpa only [div_eq_mul_inv] using
          mul_le_mul_of_nonneg_right hconstants.2.2.1 (inv_nonneg.mpr hΔ0.le))
      · intro z
        have hbound := (jointEdgeCutoff_derivative_bounds hf hg hh hχ hΔ0 hP hfv hgv hhv hχv
          hDf hDg hDh hDχ hDDf hDDg hDDh hDDχ u v hu hv z).2
        exact hbound.trans (by simpa only [div_eq_mul_inv, inv_pow] using
          mul_le_mul_of_nonneg_right hconstants.2.2.2 (sq_nonneg Δ⁻¹))
      · intro z hz
        exact jointEdgeCutoff_weight_bound hΔ0 hhsupp u v hz
    | some i =>
      apply weightedCoordinateCutoff_bounds (contDiff_edgeCutoff hf hg Δ (u i) v) (u i) (hu i)
        (abs_le.mpr ⟨by linarith [(hs i).1], (hs i).2⟩) hΔ hK
        (edgeCutoff_mem_Icc hfv hgv Δ (u i) v)
      · intro z
        have hbound := (edgeCutoff_derivative_bounds hf hg hΔ0 hP hfv hgv
          hDf hDg hDDf hDDg (u i) v (hu i) hv z).1
        exact hbound.trans (by simpa only [div_eq_mul_inv] using
          mul_le_mul_of_nonneg_right hconstants.1 (inv_nonneg.mpr hΔ0.le))
      · intro z
        have hbound := (edgeCutoff_derivative_bounds hf hg hΔ0 hP hfv hgv
          hDf hDg hDDf hDDg (u i) v (hu i) hv z).2
        exact hbound.trans (by simpa only [div_eq_mul_inv, inv_pow] using
          mul_le_mul_of_nonneg_right hconstants.2.1 (sq_nonneg Δ⁻¹))
      · intro z hz
        exact edgeCutoff_weight_bound hΔ0 hfsupp (u i) v hz
  have hreg (i : Option ι) : ContDiff ℝ 2 (b i) := by
    cases i with
    | none => exact contDiff_weightedCoordinateCutoff (contDiff_jointEdgeCutoff hf hg hh hχ Δ u v) 1 v
    | some i => exact contDiff_weightedCoordinateCutoff (contDiff_edgeCutoff hf hg Δ (u i) v) (s i) (u i)
  have hout := orthogonalBlocks_derivative_bounds hreg (by positivity) (by positivity) (by positivity)
    (fun i z => (hb i z).1) (fun i z => (hb i z).2.1) (fun i z => (hb i z).2.2) x
  have hcard : (Fintype.card (Option ι) : ℝ) = N := by simp [N]
  rw [hcard] at hout
  exact ⟨hout.1.trans_eq (by ring), hout.2.1, hout.2.2.trans_eq (by ring)⟩

theorem jointCutoffNetwork_c1_comp_sub_le {f g h χ : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h) (hχ : ContDiff ℝ 2 χ)
    {Δ P : ℝ} (hΔ : 1 ≤ Δ) (hP : 1 ≤ P)
    (hfv : ∀ x, f x ∈ Set.Icc 0 1) (hgv : ∀ x, g x ∈ Set.Icc 0 1)
    (hhv : ∀ x, h x ∈ Set.Icc 0 1) (hχv : ∀ x, χ x ∈ Set.Icc 0 1)
    (hDf : ∀ x, ‖fderiv ℝ f x‖ ≤ P) (hDg : ∀ x, ‖fderiv ℝ g x‖ ≤ P)
    (hDh : ∀ x, ‖fderiv ℝ h x‖ ≤ P) (hDχ : ∀ x, ‖fderiv ℝ χ x‖ ≤ P)
    (hDDf : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ P)
    (hDDg : ∀ x, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ P)
    (hDDh : ∀ x, ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ P)
    (hDDχ : ∀ x, ‖fderiv ℝ (fderiv ℝ χ) x‖ ≤ P)
    (hfsupp : tsupport f ⊆ Set.Icc (-9) 9) (hhsupp : tsupport h ⊆ Set.Icc (1 / 5) 9)
    (s : ι → ℝ) (hs : ∀ i, s i ∈ Set.Icc (1 / 2) 2)
    (u : ι → E →L[ℝ] ℝ) (v : E →L[ℝ] ℝ)
    (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {U V : X → E} {x : X}
    (hU : DifferentiableAt ℝ U x) (hV : DifferentiableAt ℝ V x)
    {ε L₀ : ℝ} (hε : 0 ≤ ε) (hL₀ : 0 ≤ L₀)
    (hclose : ‖U x - V x‖ ≤ ε) (hDclose : ‖fderiv ℝ U x - fderiv ℝ V x‖ ≤ ε)
    (hDV : ‖fderiv ℝ V x‖ ≤ L₀) :
    let N : ℝ := (Fintype.card ι : ℝ) + 1
    let K := 10 * N ^ 2 * P ^ 3
    let W := jointCutoffNetwork Δ s f g h χ u v
    max ‖W (U x) - W (V x)‖ ‖fderiv ℝ (W ∘ U) x - fderiv ℝ (W ∘ V) x‖ ≤
      (Real.sqrt N * (2 + 20 * K) + (24 * Real.sqrt N * K / Δ) * L₀) * ε := by
  have hP0 : 0 ≤ P := by linarith
  have hΔ0 : 0 ≤ Δ := by linarith
  have hW := contDiff_jointCutoffNetwork hf hg hh hχ Δ s u v
  have hDW : Differentiable ℝ (fderiv ℝ (jointCutoffNetwork Δ s f g h χ u v)) :=
    (hW.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable (by norm_num)
  have hb (y : E) := jointCutoffNetwork_bounds hf hg hh hχ hΔ hP hfv hgv hhv hχv
    hDf hDg hDh hDχ hDDf hDDg hDDh hDDχ hfsupp hhsupp s hs u v hu hv y
  exact c1_comp_sub_le_of_derivative_bounds (hW.differentiable (by norm_num)) hDW hU hV
    (by positivity) (by positivity) hL₀ hε (fun y => (hb y).2.1) (fun y => (hb y).2.2)
    hclose hDclose hDV

theorem jointCutoffNetwork_some (Δ : ℝ) (s : ι → ℝ) (f g h χ : ℝ → ℝ)
    (u : ι → E →L[ℝ] ℝ) (v : E →L[ℝ] ℝ) (x : E) (i : ι) :
    jointCutoffNetwork Δ s f g h χ u v x (some i) =
      WithLp.toLp 2 (s i * (u i x * edgeCutoff Δ f g (u i) v x),
        s i * edgeCutoff Δ f g (u i) v x) := by
  apply (WithLp.equiv 2 (ℝ × ℝ)).injective
  simp only [jointCutoffNetwork, orthogonalBlocks, jointCutoffBlockFamily,
    weightedCoordinateCutoff, WithLp.equiv_apply, PiLp.toLp_apply,
    WithLp.ofLp_smul, Prod.smul_mk, smul_eq_mul]
  congr 1 <;> ring

theorem jointCutoffNetwork_none (Δ : ℝ) (s : ι → ℝ) (f g h χ : ℝ → ℝ)
    (u : ι → E →L[ℝ] ℝ) (v : E →L[ℝ] ℝ) (x : E) :
    jointCutoffNetwork Δ s f g h χ u v x none =
      WithLp.toLp 2 (v x * jointEdgeCutoff Δ f g h χ u v x,
        jointEdgeCutoff Δ f g h χ u v x) := by
  apply (WithLp.equiv 2 (ℝ × ℝ)).injective
  simp only [jointCutoffNetwork, orthogonalBlocks, jointCutoffBlockFamily,
    weightedCoordinateCutoff, WithLp.equiv_apply, PiLp.toLp_apply,
    WithLp.ofLp_smul, Prod.smul_mk, smul_eq_mul, one_mul, mul_one]
  congr 1; ring

end DifferentialGeometry.Analysis
