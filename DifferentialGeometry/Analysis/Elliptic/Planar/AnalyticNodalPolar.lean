module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import DifferentialGeometry.Analysis.Elliptic.Planar.PolarZeroLocalization

@[expose] public section

section

set_option autoImplicit false

noncomputable section

open Set Filter Metric
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

def shearEquiv (c d : ℝ) (hd : d ≠ 0) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ))
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((-(c / d)) • ContinuousLinearMap.fst ℝ ℝ ℝ + d⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ))
    (fun q => by
      ext
      · simp
      · simp
        field_simp
        ring)
    (fun q => by
      ext
      · simp
      · simp
        field_simp
        ring)

theorem shearEquiv_apply (c d : ℝ) (hd : d ≠ 0) (q : ℝ × ℝ) :
    shearEquiv c d hd q = (q.1, c * q.1 + d * q.2) := by
  simp [shearEquiv]

theorem hasFDerivAt_graphMap {W : ℝ × ℝ → ℝ} {b : ℝ × ℝ} (hW : DifferentiableAt ℝ W b)
    (hd : fderiv ℝ W b (0, 1) ≠ 0) :
    HasFDerivAt (fun q : ℝ × ℝ => (q.1, W q))
      ((shearEquiv (fderiv ℝ W b (1, 0)) (fderiv ℝ W b (0, 1)) hd :
        (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) b := by
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := b)).prodMk hW.hasFDerivAt
  convert h using 1
  refine ContinuousLinearMap.ext (fun q => ?_)
  have hq : q = q.1 • ((1 : ℝ), (0 : ℝ)) + q.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  refine Prod.ext ?_ ?_
  · simp [shearEquiv_apply]
  · have e2 : (fderiv ℝ W b) q =
        q.1 * (fderiv ℝ W b) (1, 0) + q.2 * (fderiv ℝ W b) (0, 1) := by
      conv_lhs => rw [hq, map_add, map_smul, map_smul]
      simp
    simp only [ContinuousLinearEquiv.coe_coe, shearEquiv_apply, e2,
      ContinuousLinearMap.prod_apply]
    ring

theorem exists_simple_root_arc {W : ℝ × ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hW : ContDiffOn ℝ ∞ W {q : ℝ × ℝ | |q.1| < ε}) {θs : ℝ}
    (h0 : W (0, θs) = 0) (hd : fderiv ℝ W (0, θs) (0, 1) ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∃ η' : ℝ, 0 < η' ∧ η' ≤ η ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∃ ϑ : ℝ → ℝ, ϑ 0 = θs ∧
      ContDiffOn ℝ ∞ ϑ (Ioo (-δ) δ) ∧
      (∀ r : ℝ, |r| < δ → |ϑ r - θs| < η' ∧ W (r, ϑ r) = 0 ∧
        fderiv ℝ W (r, ϑ r) (0, 1) ≠ 0) ∧
      (∀ r : ℝ, |r| < δ → ∀ θ : ℝ, |θ - θs| < η' → W (r, θ) = 0 → θ = ϑ r) := by
  classical
  set a : ℝ × ℝ := (0, θs) with ha
  have hopen : IsOpen {q : ℝ × ℝ | |q.1| < ε} :=
    isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
  have hWat : ∀ q ∈ {q : ℝ × ℝ | |q.1| < ε}, ContDiffAt ℝ ∞ W q :=
    fun q hq => hW.contDiffAt (hopen.mem_nhds hq)
  have haε : a ∈ {q : ℝ × ℝ | |q.1| < ε} := by simp [ha, hε]
  let f : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, W q)
  have hfC : ∀ q ∈ {q : ℝ × ℝ | |q.1| < ε}, ContDiffAt ℝ ∞ f q :=
    fun q hq => contDiffAt_fst.prodMk (hWat q hq)
  have hfd : HasFDerivAt f ((shearEquiv (fderiv ℝ W a (1, 0)) (fderiv ℝ W a (0, 1)) hd :
      (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) a :=
    hasFDerivAt_graphMap ((hWat a haε).differentiableAt (by simp)) hd
  let e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) :=
    (hfC a haε).toOpenPartialHomeomorph f hfd (by simp)
  have he : (e : ℝ × ℝ → ℝ × ℝ) = f := rfl
  have hae : a ∈ e.source := (hfC a haε).mem_toOpenPartialHomeomorph_source hfd (by simp)
  have hfa : f a = (0, 0) := by
    change (a.1, W a) = (0, 0)
    rw [h0]
  have hea : e a = (0, 0) := by rw [he, hfa]
  have hsymm0 : e.symm (0, 0) = a := by rw [← hea]; exact e.left_inv hae
  have htgt : ((0 : ℝ), (0 : ℝ)) ∈ e.target := by rw [← hea]; exact e.map_source hae
  have hcont : ContinuousAt (fun q : ℝ × ℝ => fderiv ℝ W q (0, 1)) a := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ W) a := (hWat a haε).fderiv_right (by norm_cast)
    exact (h1.continuousAt).clm_apply continuousAt_const
  have hnhds : e.source ∩ {q : ℝ × ℝ | |q.1| < ε} ∩ {q : ℝ × ℝ | fderiv ℝ W q (0, 1) ≠ 0} ∈
      𝓝 a :=
    inter_mem (inter_mem (e.open_source.mem_nhds hae) (hopen.mem_nhds haε))
      (hcont.eventually_ne hd)
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  set η' : ℝ := min η ρ₀ with hη'
  have hη'pos : 0 < η' := lt_min hη hρ₀
  have hη'η : η' ≤ η := min_le_left _ _
  have hη'ρ : η' ≤ ρ₀ := min_le_right _ _
  have hev : ∀ᶠ r : ℝ in 𝓝 0, ((r, (0 : ℝ)) ∈ e.target ∧ e.symm (r, 0) ∈ Metric.ball a η') := by
    have hlim : Tendsto (fun r : ℝ => (r, (0 : ℝ))) (𝓝 0) (𝓝 ((0 : ℝ), (0 : ℝ))) :=
      (continuous_id.prodMk continuous_const).tendsto 0
    have h1 : ∀ᶠ y in 𝓝 ((0 : ℝ), (0 : ℝ)), y ∈ e.target := e.open_target.mem_nhds htgt
    have h2 : ∀ᶠ y in 𝓝 ((0 : ℝ), (0 : ℝ)), e.symm y ∈ Metric.ball a η' := by
      have hc := (e.continuousAt_symm htgt).tendsto
      rw [hsymm0] at hc
      exact hc.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hη'pos))
    exact (hlim.eventually h1).and (hlim.eventually h2)
  obtain ⟨δ₀, hδ₀, hδ₀'⟩ := Metric.eventually_nhds_iff.mp hev
  set δ : ℝ := min δ₀ (min ρ₀ ε) with hδ
  have hδpos : 0 < δ := lt_min hδ₀ (lt_min hρ₀ hε)
  have hδε : δ ≤ ε := (min_le_right _ _).trans (min_le_right _ _)
  have hδρ : δ ≤ ρ₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hδδ : δ ≤ δ₀ := min_le_left _ _
  have hr₀ : ∀ r : ℝ, |r| < δ → (r, (0 : ℝ)) ∈ e.target ∧ e.symm (r, 0) ∈ Metric.ball a η' := by
    intro r hr
    apply hδ₀'
    rw [Real.dist_eq, sub_zero]
    exact hr.trans_le hδδ
  let ϑ : ℝ → ℝ := fun r => (e.symm (r, 0)).2
  have hb : ∀ r : ℝ, |r| < δ → e.symm (r, 0) = (r, ϑ r) ∧ W (r, ϑ r) = 0 := by
    intro r hr
    obtain ⟨hrt, hrb⟩ := hr₀ r hr
    have hinv : f (e.symm (r, 0)) = (r, 0) := by
      have := e.right_inv hrt
      rwa [he] at this
    have h1 : (e.symm (r, 0)).1 = r := by simpa [f] using congrArg Prod.fst hinv
    have h2 : W (e.symm (r, 0)) = 0 := by simpa [f] using congrArg Prod.snd hinv
    have hpair : e.symm (r, 0) = (r, ϑ r) := Prod.ext h1 rfl
    exact ⟨hpair, by rw [← hpair]; exact h2⟩
  refine ⟨η', hη'pos, hη'η, δ, hδpos, hδε, ϑ, ?_, ?_, ?_, ?_⟩
  · simp [ϑ, hsymm0, ha]
  · intro r hr
    have hr' : |r| < δ := by
      rw [mem_Ioo] at hr
      exact abs_lt.mpr hr
    obtain ⟨hrt, hrb⟩ := hr₀ r hr'
    obtain ⟨hpair, hW0⟩ := hb r hr'
    have hbS := hball (Metric.ball_subset_ball hη'ρ hrb)
    have hndeg : fderiv ℝ W (e.symm (r, 0)) (0, 1) ≠ 0 := hbS.2
    have hbε : e.symm (r, 0) ∈ {q : ℝ × ℝ | |q.1| < ε} := hbS.1.2
    have hfd' := hasFDerivAt_graphMap ((hWat _ hbε).differentiableAt (by simp)) hndeg
    have hcd : ContDiffAt ℝ ∞ e.symm (r, 0) :=
      e.contDiffAt_symm hrt (f₀' := shearEquiv _ _ hndeg) hfd' (hfC _ hbε)
    have hcd2 : ContDiffAt ℝ ∞ ϑ r :=
      contDiffAt_snd.comp r (hcd.comp r (contDiffAt_id.prodMk contDiffAt_const))
    exact hcd2.contDiffWithinAt
  · intro r hr
    obtain ⟨hrt, hrb⟩ := hr₀ r hr
    obtain ⟨hpair, hW0⟩ := hb r hr
    have hbS := hball (Metric.ball_subset_ball hη'ρ hrb)
    refine ⟨?_, hW0, ?_⟩
    · have := hrb
      rw [Metric.mem_ball, hpair, Prod.dist_eq] at this
      have h2 := (max_lt_iff.mp this).2
      simpa [ha, Real.dist_eq] using h2
    · rw [← hpair]
      exact hbS.2
  · intro r hr θ hθ hW0
    obtain ⟨hrt, hrb⟩ := hr₀ r hr
    obtain ⟨hpair, hWr⟩ := hb r hr
    have hmem : (r, θ) ∈ Metric.ball a ρ₀ := by
      rw [Metric.mem_ball, Prod.dist_eq]
      refine max_lt ?_ (lt_of_lt_of_le ?_ hη'ρ)
      · simpa [ha, Real.dist_eq] using hr.trans_le hδρ
      · simpa [ha, Real.dist_eq] using hθ
    have hbS := hball (Metric.ball_subset_ball hη'ρ hrb)
    have hsrc : (r, θ) ∈ e.source := (hball hmem).1.1
    have heq : e (r, θ) = e (e.symm (r, 0)) := by
      rw [e.right_inv hrt, he]
      change (r, W (r, θ)) = (r, 0)
      rw [hW0]
    have := e.injOn hsrc hbS.1.1 heq
    rw [hpair] at this
    exact congrArg Prod.snd this

def lowerTriangularLinearMap (a b c : ℝ) : ℂ →ₗ[ℝ] ℂ where
  toFun z := ⟨a * z.re, b * z.re + c * z.im⟩
  map_add' z w := by
    apply Complex.ext <;> simp <;> ring
  map_smul' t z := by
    apply Complex.ext <;> simp <;> ring

def choleskyEquiv (r s g : ℝ) (hr : r ≠ 0) (hs : s ≠ 0) : ℂ ≃L[ℝ] ℂ :=
  ContinuousLinearEquiv.equivOfInverse
    (LinearMap.toContinuousLinearMap (lowerTriangularLinearMap r g s))
    (LinearMap.toContinuousLinearMap (lowerTriangularLinearMap (1 / r) (-g / (r * s)) (1 / s)))
    (fun z => by
      apply Complex.ext
      · simp [lowerTriangularLinearMap]
        field_simp
      · simp [lowerTriangularLinearMap]
        field_simp
        ring)
    (fun z => by
      apply Complex.ext
      · simp [lowerTriangularLinearMap]
        field_simp
      · simp [lowerTriangularLinearMap]
        field_simp
        ring)

theorem choleskyEquiv_apply (r s g : ℝ) (hr : r ≠ 0) (hs : s ≠ 0) (z : ℂ) :
    choleskyEquiv r s g hr hs z = ⟨r * z.re, g * z.re + s * z.im⟩ := rfl

theorem choleskyEquiv_symm_apply (r s g : ℝ) (hr : r ≠ 0) (hs : s ≠ 0) (z : ℂ) :
    (choleskyEquiv r s g hr hs).symm z = ⟨1 / r * z.re, -g / (r * s) * z.re + 1 / s * z.im⟩ :=
  rfl

theorem exists_normalizing_equiv (m : Fin 2 → Fin 2 → ℝ) (hsymm : m 1 0 = m 0 1)
    (h00 : 0 < m 0 0) (hdet : 0 < m 0 0 * m 1 1 - m 0 1 ^ 2) :
    ∃ T : ℂ ≃L[ℝ] ℂ,
      (∀ i j : Fin 2, ∑ l : Fin 2, ![Complex.re, Complex.im] i (T (![1, Complex.I] l)) *
          ![Complex.re, Complex.im] j (T (![1, Complex.I] l)) = m i j) ∧
      (∀ k' l : Fin 2, ∑ i : Fin 2, ∑ j : Fin 2, m i j *
          ![Complex.re, Complex.im] k' (T.symm (![1, Complex.I] i)) *
          ![Complex.re, Complex.im] l (T.symm (![1, Complex.I] j)) = if k' = l then 1 else 0) := by
  set r : ℝ := Real.sqrt (m 0 0) with hr
  set s : ℝ := Real.sqrt ((m 0 0 * m 1 1 - m 0 1 ^ 2) / m 0 0) with hs
  have hrpos : 0 < r := Real.sqrt_pos.mpr h00
  have hspos : 0 < s := Real.sqrt_pos.mpr (div_pos hdet h00)
  have hr2 : r * r = m 0 0 := Real.mul_self_sqrt h00.le
  have hs2 : s * s = (m 0 0 * m 1 1 - m 0 1 ^ 2) / m 0 0 :=
    Real.mul_self_sqrt (div_pos hdet h00).le
  have hs2' : s * s * m 0 0 = m 0 0 * m 1 1 - m 0 1 ^ 2 := by
    rw [hs2]
    field_simp
  refine ⟨choleskyEquiv r s (m 0 1 / r) hrpos.ne' hspos.ne', ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j
    · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue,
        choleskyEquiv_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
        Fin.sum_univ_two, Complex.one_re, mul_one, Matrix.cons_val_one, Complex.I_re, mul_zero,
        add_zero]
      exact hr2
    · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue,
        choleskyEquiv_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
        Fin.mk_one, Matrix.cons_val_one, Fin.sum_univ_two, Complex.one_re, mul_one,
        Complex.one_im, mul_zero, add_zero, Complex.I_re, Complex.I_im, zero_add, zero_mul]
      field_simp
    · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.mk_one, Fin.isValue,
        choleskyEquiv_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_one,
        Fin.zero_eta, Matrix.cons_val_zero, Fin.sum_univ_two, Complex.one_re, mul_one,
        Complex.one_im, mul_zero, add_zero, Complex.I_re, Complex.I_im, zero_add, hsymm]
      field_simp
    · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.mk_one, Fin.isValue,
        choleskyEquiv_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_one,
        Fin.sum_univ_two, Matrix.cons_val_zero, Complex.one_re, mul_one, Complex.one_im,
        mul_zero, add_zero, Complex.I_re, Complex.I_im, zero_add]
      have e1 : m 0 1 / r * (m 0 1 / r) = m 0 1 ^ 2 / m 0 0 := by
        rw [← hr2]
        field_simp
      rw [e1, hs2]
      field_simp
      ring
  · intro k' l
    fin_cases k' <;> fin_cases l
    · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue,
        choleskyEquiv_symm_apply, one_div, Matrix.cons_val', Matrix.cons_val_fin_one,
        Matrix.cons_val_zero, Fin.sum_univ_two, Complex.one_re, mul_one, Matrix.cons_val_one,
        Complex.I_re, mul_zero, add_zero, hsymm, zero_mul, ↓reduceIte]
      rw [← hr2]
      field_simp
    · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue,
        choleskyEquiv_symm_apply, one_div, Matrix.cons_val', Matrix.cons_val_fin_one,
        Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one, Fin.sum_univ_two,
        Complex.one_re, mul_one, Complex.one_im, mul_zero, add_zero, Complex.I_re, Complex.I_im,
        zero_add, hsymm, zero_mul, zero_ne_one, ↓reduceIte]
      rw [← hr2]
      field_simp
      ring
    · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.mk_one, Fin.isValue,
        choleskyEquiv_symm_apply, one_div, Matrix.cons_val', Matrix.cons_val_fin_one,
        Matrix.cons_val_one, Fin.zero_eta, Matrix.cons_val_zero, Fin.sum_univ_two,
        Complex.one_re, mul_one, Complex.I_re, mul_zero, add_zero, Complex.one_im, hsymm,
        Complex.I_im, zero_add, one_ne_zero, ↓reduceIte]
      rw [← hr2]
      field_simp
      ring
    · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.mk_one, Fin.isValue,
        choleskyEquiv_symm_apply, one_div, Matrix.cons_val', Matrix.cons_val_fin_one,
        Matrix.cons_val_one, Fin.sum_univ_two, Matrix.cons_val_zero, Complex.one_re, mul_one,
        Complex.one_im, mul_zero, add_zero, Complex.I_re, Complex.I_im, zero_add, hsymm,
        ↓reduceIte]
      have h11 : m 1 1 = (s * s * m 0 0 + m 0 1 ^ 2) / m 0 0 := by
        field_simp
        linarith [hs2']
      rw [h11, ← hr2]
      field_simp
      ring

end DifferentialGeometry.Analysis

end

end

set_option autoImplicit false

noncomputable section

open Set Filter Metric
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

theorem polar_root_arcs {W : ℝ × ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hW : ContDiffOn ℝ ∞ W {q : ℝ × ℝ | |q.1| < ε})
    (hper : ∀ r : ℝ, |r| < ε → Function.Periodic (fun θ => W (r, θ)) (2 * Real.pi))
    {k : ℕ} (hk : 1 ≤ k) {c θ₀ : ℝ} (hc : c ≠ 0)
    (hW0 : ∀ θ : ℝ, W (0, θ) = c * Real.sin (k * (θ - θ₀))) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ ≤ ε ∧ ∃ ϑ : Fin (2 * k) → ℝ → ℝ,
      (∀ m, ϑ m 0 = θ₀ + ((m : ℕ) : ℝ) * Real.pi / k) ∧
      (∀ m, ContDiffOn ℝ ∞ (ϑ m) (Ioo (-ρ₁) ρ₁)) ∧
      (∀ m, ∀ r : ℝ, |r| < ρ₁ → W (r, ϑ m r) = 0 ∧ fderiv ℝ W (r, ϑ m r) (0, 1) ≠ 0) ∧
      (∀ m m', m ≠ m' → ∀ r : ℝ, |r| < ρ₁ → ∀ n : ℤ, ϑ m r ≠ ϑ m' r + 2 * Real.pi * n) ∧
      (∀ r : ℝ, 0 ≤ r → r < ρ₁ → ∀ θ : ℝ, W (r, θ) = 0 →
        ∃ m, ∃ n : ℤ, θ = ϑ m r + 2 * Real.pi * n) := by
  classical
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  set θm : Fin (2 * k) → ℝ := fun m => θ₀ + ((m : ℕ) : ℝ) * Real.pi / k with hθm
  have hzero_m : ∀ m, W (0, θm m) = 0 := by
    intro m
    rw [hW0]
    have : (k : ℝ) * (θm m - θ₀) = ((m : ℕ) : ℝ) * Real.pi := by
      simp only [hθm]
      field_simp
      ring
    rw [this, Real.sin_nat_mul_pi, mul_zero]
  have hderiv_m : ∀ m, fderiv ℝ W (0, θm m) (0, 1) ≠ 0 := by
    intro m
    have hopen : IsOpen {q : ℝ × ℝ | |q.1| < ε} :=
      isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
    have hWd : DifferentiableAt ℝ W (0, θm m) :=
      ((hW.contDiffAt (hopen.mem_nhds (by simp [hε]))).differentiableAt (by simp))
    have h1 : HasDerivAt (fun θ : ℝ => W (0, θ)) (fderiv ℝ W (0, θm m) (0, 1)) (θm m) := by
      have hl : HasDerivAt (fun θ : ℝ => ((0 : ℝ), θ)) ((0 : ℝ), (1 : ℝ)) (θm m) :=
        HasDerivAt.prodMk (hasDerivAt_const (θm m) (0 : ℝ)) (hasDerivAt_id (θm m))
      exact hWd.hasFDerivAt.comp_hasDerivAt (θm m) hl
    have h2 : HasDerivAt (fun θ : ℝ => W (0, θ))
        (c * (Real.cos (k * (θm m - θ₀)) * k)) (θm m) := by
      have : (fun θ : ℝ => W (0, θ)) = fun θ => c * Real.sin (k * (θ - θ₀)) := funext hW0
      rw [this]
      have h3 := ((hasDerivAt_id (θm m)).sub_const θ₀).const_mul (k : ℝ) |>.sin.const_mul c
      simpa using h3
    rw [h1.unique h2]
    have : (k : ℝ) * (θm m - θ₀) = ((m : ℕ) : ℝ) * Real.pi := by
      simp only [hθm]
      field_simp
      ring
    rw [this, Real.cos_nat_mul_pi]
    have : ((-1 : ℝ) ^ (m : ℕ)) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact mul_ne_zero hc (mul_ne_zero this hkpos.ne')
  have hη : (0 : ℝ) < Real.pi / (2 * k) := by positivity
  have hloc := fun m : Fin (2 * k) =>
    exists_simple_root_arc hε hW (hzero_m m) (hderiv_m m) hη
  choose η' hη'pos hη'le δ hδpos hδε ϑ hϑ0 hϑC hϑprop huniq using hloc
  set a₀ : ℝ := θ₀ - Real.pi / (2 * k) with ha₀
  have hp2 : (0 : ℝ) < 2 * Real.pi := by positivity
  let O' : Set ℝ := ⋃ m : Fin (2 * k), Metric.ball (θm m) (η' m)
  have hO' : IsOpen O' := isOpen_iUnion fun _ => Metric.isOpen_ball
  have hWcont : ContinuousOn W (Ico 0 ε ×ˢ (univ : Set ℝ)) := by
    refine hW.continuousOn.mono ?_
    rintro q ⟨hq, -⟩
    change |q.1| < ε
    rw [abs_of_nonneg hq.1]
    exact hq.2
  have hzero : ∀ θ ∈ Icc a₀ (a₀ + 2 * Real.pi), W (0, θ) = 0 → θ ∈ O' := by
    intro θ hθ hW00
    rw [hW0] at hW00
    have hsin : Real.sin (k * (θ - θ₀)) = 0 := by
      rcases mul_eq_zero.mp hW00 with h | h
      · exact absurd h hc
      · exact h
    obtain ⟨j, hj⟩ := Real.sin_eq_zero_iff.mp hsin
    have hlo : (-1 : ℝ) < j := by
      by_contra hcon
      push Not at hcon
      have h1 : (k : ℝ) * (a₀ - θ₀) ≤ k * (θ - θ₀) := by
        apply mul_le_mul_of_nonneg_left _ hkpos.le
        linarith [hθ.1]
      have h2 : (k : ℝ) * (a₀ - θ₀) = -(Real.pi / 2) := by
        simp only [ha₀]
        field_simp
        ring
      have h3 : (j : ℝ) * Real.pi ≤ -Real.pi := by
        have := mul_le_mul_of_nonneg_right hcon Real.pi_pos.le
        linarith
      nlinarith [Real.pi_pos]
    have hhi : (j : ℝ) < 2 * k := by
      by_contra hcon
      push Not at hcon
      have h1 : (k : ℝ) * (θ - θ₀) ≤ k * (a₀ + 2 * Real.pi - θ₀) := by
        apply mul_le_mul_of_nonneg_left _ hkpos.le
        linarith [hθ.2]
      have h2 : (k : ℝ) * (a₀ + 2 * Real.pi - θ₀) = 2 * k * Real.pi - Real.pi / 2 := by
        simp only [ha₀]
        field_simp
        ring
      have h3 : 2 * (k : ℝ) * Real.pi ≤ (j : ℝ) * Real.pi :=
        mul_le_mul_of_nonneg_right hcon Real.pi_pos.le
      nlinarith [Real.pi_pos]
    have hj0 : 0 ≤ j := by
      have : (-1 : ℤ) < j := by exact_mod_cast hlo
      omega
    have hj2 : j < 2 * k := by exact_mod_cast hhi
    refine mem_iUnion.mpr ⟨⟨j.toNat, by omega⟩, ?_⟩
    have hθeq : θ = θm ⟨j.toNat, by omega⟩ := by
      have hjc : ((j.toNat : ℕ) : ℝ) = (j : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hj0
      simp only [hθm, hjc]
      field_simp
      linarith
    rw [hθeq]
    exact Metric.mem_ball_self (hη'pos _)
  obtain ⟨κ, hκ, hκε, hcov⟩ :=
    exists_pos_radius_zero_mem_open_of_isCompact hε hWcont isCompact_Icc hO' hzero
  have hne : (Finset.univ : Finset (Fin (2 * k))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  set δm : ℝ := Finset.univ.inf' hne δ with hδm
  have hδmpos : 0 < δm := (Finset.lt_inf'_iff hne).mpr fun m _ => hδpos m
  have hδmle : ∀ m, δm ≤ δ m := fun m => Finset.inf'_le _ (Finset.mem_univ m)
  set ρ₁ : ℝ := min (min κ δm) ε with hρ₁
  have hρ₁pos : 0 < ρ₁ := lt_min (lt_min hκ hδmpos) hε
  have hρ₁κ : ρ₁ ≤ κ := (min_le_left _ _).trans (min_le_left _ _)
  have hρ₁δ : ∀ m, ρ₁ ≤ δ m := fun m => ((min_le_left _ _).trans (min_le_right _ _)).trans (hδmle m)
  have hρ₁ε : ρ₁ ≤ ε := min_le_right _ _
  refine ⟨ρ₁, hρ₁pos, hρ₁ε, ϑ, hϑ0, fun m => ?_, fun m r hr => ?_, ?_, ?_⟩
  · refine (hϑC m).mono (Ioo_subset_Ioo ?_ ?_)
    · linarith [hρ₁δ m]
    · exact hρ₁δ m
  · have := (hϑprop m r (hr.trans_le (hρ₁δ m))).2
    exact this
  · intro m m' hmm r hr n heq
    have hr1 := hϑprop m r (hr.trans_le (hρ₁δ m))
    have hr2 := hϑprop m' r (hr.trans_le (hρ₁δ m'))
    have e1 : |ϑ m r - θm m| < η' m := hr1.1
    have e2 : |ϑ m' r - θm m'| < η' m' := hr2.1
    have h1 : η' m ≤ Real.pi / (2 * k) := hη'le m
    have h2 : η' m' ≤ Real.pi / (2 * k) := hη'le m'
    have habs : |((m : ℕ) - (m' : ℕ) - 2 * k * n : ℝ)| * (Real.pi / k) < Real.pi / k := by
      have hid : ((m : ℕ) - (m' : ℕ) - 2 * k * n : ℝ) * (Real.pi / k) =
          (ϑ m' r - θm m') - (ϑ m r - θm m) := by
        simp only [hθm]
        have : ϑ m r = ϑ m' r + 2 * Real.pi * n := heq
        rw [this]
        field_simp
        ring
      rw [← abs_of_pos (show 0 < Real.pi / k by positivity), ← abs_mul, hid,
        abs_of_pos (show 0 < Real.pi / k by positivity)]
      calc |ϑ m' r - θm m' - (ϑ m r - θm m)| ≤ |ϑ m' r - θm m'| + |ϑ m r - θm m| := abs_sub _ _
        _ < Real.pi / (2 * k) + Real.pi / (2 * k) := add_lt_add (e2.trans_le h2) (e1.trans_le h1)
        _ = Real.pi / k := by field_simp; ring
    have habs1 : |((m : ℕ) - (m' : ℕ) - 2 * k * n : ℝ)| < 1 := by
      have hpk : 0 < Real.pi / k := by positivity
      nlinarith
    have habsZ : |(((m : ℕ) : ℤ) - ((m' : ℕ) : ℤ) - 2 * (k : ℤ) * n)| < 1 := by
      exact_mod_cast habs1
    have hm : (m : ℕ) < 2 * k := m.2
    have hm' : (m' : ℕ) < 2 * k := m'.2
    have hmne : (m : ℕ) ≠ (m' : ℕ) := fun h => hmm (Fin.ext h)
    rw [abs_lt] at habsZ
    have hd : ((m : ℕ) : ℤ) - ((m' : ℕ) : ℤ) = 2 * (k : ℤ) * n := by omega
    rcases lt_trichotomy n 0 with hn | hn | hn
    · have : 2 * (k : ℤ) * n ≤ -(2 * (k : ℤ)) := by nlinarith
      omega
    · subst hn
      omega
    · have : 2 * (k : ℤ) ≤ 2 * (k : ℤ) * n := by nlinarith
      omega
  · intro r hr0 hrρ θ hθ
    set n := toIcoDiv hp2 a₀ θ with hn
    set θ' := θ - n • (2 * Real.pi) with hθ'
    have hθ'mem : θ' ∈ Ico a₀ (a₀ + 2 * Real.pi) := by
      have := toIcoMod_mem_Ico hp2 a₀ θ
      rwa [toIcoMod, ← hn] at this
    have hrε' : |r| < ε := by rw [abs_of_nonneg hr0]; exact hrρ.trans_le hρ₁ε
    have hWθ' : W (r, θ') = 0 := by
      have := (hper r hrε').sub_zsmul_eq (x := θ) n
      rw [hθ', this]
      exact hθ
    have hO'mem := hcov r ⟨hr0, hrρ.trans_le hρ₁κ⟩ θ' (Ico_subset_Icc_self hθ'mem) hWθ'
    obtain ⟨m, hm⟩ := mem_iUnion.mp hO'mem
    have hrδ : |r| < δ m := by rw [abs_of_nonneg hr0]; exact hrρ.trans_le (hρ₁δ m)
    have := huniq m r hrδ θ' (by simpa [Real.dist_eq] using hm) hWθ'
    refine ⟨m, n, ?_⟩
    rw [← this, hθ', zsmul_eq_mul]
    ring

end DifferentialGeometry.Analysis
