module

public import DifferentialGeometry.Analysis.Elliptic.Planar.AnalyticNodalPolar
public import DifferentialGeometry.Analysis.Elliptic.Planar.AnalyticNodalPrincipal
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import DifferentialGeometry.Analysis.Calculus.Cutoff.Compact
public import DifferentialGeometry.Analysis.Calculus.ParametricIntegral.ParametricIntervalIntegral

@[expose] public section
section AnalyticNodalArcPointSource

set_option autoImplicit false

noncomputable section

open Set Filter Metric
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

theorem iteratedFDeriv_affine_comp (w : ℂ → ℝ) (p : ℂ) (T : ℂ ≃L[ℝ] ℂ) (j : ℕ)
    (m : Fin j → ℂ) :
    iteratedFDeriv ℝ j (fun y => w (p + T y)) 0 m = iteratedFDeriv ℝ j w p (fun i => T (m i)) := by
  have h1 : (fun y => w (p + T y)) = (fun z => w (p + z)) ∘ T := rfl
  have h2 := T.iteratedFDerivWithin_comp_right (fun z => w (p + z)) uniqueDiffOn_univ
    (show T 0 ∈ (univ : Set ℂ) from mem_univ _) j
  simp only [preimage_univ, iteratedFDerivWithin_univ] at h2
  rw [h1, h2]
  rw [iteratedFDeriv_comp_add_left]
  simp

def arcPoint (T : ℂ ≃L[ℝ] ℂ) (p : ℂ) (r θ : ℝ) : ℂ :=
  p + T ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))

theorem norm_symm_arcPoint (T : ℂ ≃L[ℝ] ℂ) (p : ℂ) (r θ : ℝ) :
    ‖T.symm (arcPoint T p r θ - p)‖ = |r| := by
  simp only [arcPoint, add_sub_cancel_left, ContinuousLinearEquiv.symm_apply_apply,
    norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [Complex.norm_exp_ofReal_mul_I, mul_one]

theorem arcPoint_zero (T : ℂ ≃L[ℝ] ℂ) (p : ℂ) (θ : ℝ) : arcPoint T p 0 θ = p := by
  simp [arcPoint]

theorem hasDerivAt_arcPoint (T : ℂ ≃L[ℝ] ℂ) (p : ℂ) {ϑ : ℝ → ℝ} {ϑ' r : ℝ}
    (h : HasDerivAt ϑ ϑ' r) :
    HasDerivAt (fun s => arcPoint T p s (ϑ s))
      (T (Complex.exp ((ϑ r : ℝ) * Complex.I) *
        (1 + ((r * ϑ' : ℝ) : ℂ) * Complex.I))) r := by
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 r := (hasDerivAt_id r).ofReal_comp
  have h2 : HasDerivAt (fun s : ℝ => Complex.exp ((ϑ s : ℝ) * Complex.I))
      (Complex.exp ((ϑ r : ℝ) * Complex.I) * ((ϑ' : ℂ) * Complex.I)) r := by
    have := (h.ofReal_comp.mul_const Complex.I).cexp
    simpa using this
  have h3 := h1.mul h2
  have h4 := T.hasFDerivAt.comp_hasDerivAt r h3
  have h5 := h4.const_add p
  convert h5 using 1
  · funext s
    rfl
  · change T _ = T _
    congr 1
    push_cast
    ring

theorem hasDerivAt_arcPoint_angle (T : ℂ ≃L[ℝ] ℂ) (p : ℂ) (r t : ℝ) :
    HasDerivAt (fun s : ℝ => arcPoint T p r s)
      (T ((r : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) * Complex.I))) t := by
  have h1 : HasDerivAt (fun s : ℝ => ((s : ℂ) * Complex.I)) Complex.I t := by
    simpa using (hasDerivAt_id t).ofReal_comp.mul_const Complex.I
  have h2 := (h1.cexp).const_mul (r : ℂ)
  have h3 := T.hasFDerivAt.comp_hasDerivAt t h2
  have h4 := h3.const_add p
  convert h4 using 1
  · funext s
    rfl
  · change T _ = T _
    congr 1

theorem arcDeriv_ne_zero (T : ℂ ≃L[ℝ] ℂ) (ϑ x : ℝ) :
    T (Complex.exp ((ϑ : ℝ) * Complex.I) * (1 + ((x : ℝ) : ℂ) * Complex.I)) ≠ 0 := by
  intro h
  have h0 : Complex.exp ((ϑ : ℝ) * Complex.I) * (1 + ((x : ℝ) : ℂ) * Complex.I) = 0 := by
    simpa using h
  rcases mul_eq_zero.mp h0 with h1 | h1
  · exact Complex.exp_ne_zero _ h1
  · have := congrArg Complex.re h1
    simp at this

end DifferentialGeometry.Analysis

end

end AnalyticNodalArcPointSource

section PolarBlowupSource

set_option autoImplicit false

noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff Interval

namespace DifferentialGeometry.Analysis

private theorem global_polar_blowup (g : ℂ → ℝ) (hg : ContDiff ℝ ∞ g)
    (a : ℂ) (m : ℕ) (hj : ∀ k < m + 1, iteratedFDeriv ℝ k g a = 0) :
    ∃ W : (ℝ × ℝ) → ℝ, ContDiff ℝ ∞ W ∧
      (∀ r θ : ℝ, g (a + r • Complex.exp ((θ : ℂ) * Complex.I)) =
        r ^ (m + 1) * W (r, θ)) ∧
      (∀ θ : ℝ, W (0, θ) = ((m + 1).factorial : ℝ)⁻¹ •
        iteratedFDeriv ℝ (m + 1) g a (fun _ => Complex.exp ((θ : ℂ) * Complex.I))) ∧
      (∀ r : ℝ, Function.Periodic (fun θ => W (r, θ)) (2 * Real.pi)) := by
  let c : ℝ → ℂ := fun θ => Complex.exp ((θ : ℂ) * Complex.I)
  have hc : ContDiff ℝ ∞ c :=
    Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)
  let f : (ℝ × ℝ) → ℝ → ℝ := fun p t =>
    (1 - t) ^ m * iteratedFDeriv ℝ (m + 1) g (a + t • (p.1 • c p.2))
      (fun _ => c p.2)
  let W : (ℝ × ℝ) → ℝ := fun p => (m.factorial : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, f p t
  have hd : ContDiff ℝ ∞ (iteratedFDeriv ℝ (m + 1) g) :=
    hg.iteratedFDeriv_right (by simp)
  have heval : ContDiff ℝ ∞ (fun p : (ℂ [×(m + 1)]→L[ℝ] ℝ) × (Fin (m + 1) → ℂ) =>
      p.1 p.2) := by
    exact contDiffOn_univ.mp
      (ContinuousLinearMap.id ℝ (ℂ [×(m + 1)]→L[ℝ] ℝ)).cpolynomialOn_uncurry_of_multilinear.contDiffOn
  have hf : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => f p.1 p.2) := by
    have harg : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => a + p.2 • (p.1.1 • c p.1.2)) := by
      fun_prop
    have hvec : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => fun _ : Fin (m + 1) => c p.1.2) := by
      fun_prop
    exact (by fun_prop : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => (1 - p.2) ^ m)).mul
      (heval.comp ((hd.comp harg).prodMk hvec))
  have hW : ContDiff ℝ ∞ W :=
    contDiff_const.mul (contDiffOn_univ.mp
      (Calculus.contDiffOn_paramIntervalIntegral f hf.contDiffOn))
  refine ⟨W, hW, ?_, ?_, ?_⟩
  · intro r θ
    have ht := map_add_eq_sum_add_integral_iteratedFDeriv
      (f := g) (x := a) (y := r • c θ) (n := m)
      (fun t _ => (hg.of_le (by simp)).contDiffAt)
    have hsum : ∑ k ∈ Finset.range (m + 1), (k.factorial : ℝ)⁻¹ •
        iteratedFDeriv ℝ k g a (fun _ => r • c θ) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      simp [hj k (Finset.mem_range.mp hk)]
    rw [hsum, zero_add] at ht
    have hscale (t : ℝ) :
        iteratedFDeriv ℝ (m + 1) g (a + t • (r • c θ)) (fun _ => r • c θ) =
          r ^ (m + 1) * iteratedFDeriv ℝ (m + 1) g (a + t • (r • c θ)) (fun _ => c θ) := by
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
        (iteratedFDeriv ℝ (m + 1) g (a + t • (r • c θ))).map_smul_univ
          (fun _ => r) (fun _ => c θ)
    simp_rw [hscale, smul_eq_mul] at ht
    have hint : (∫ t in (0 : ℝ)..1, (1 - t) ^ m *
        (r ^ (m + 1) * iteratedFDeriv ℝ (m + 1) g (a + t • (r • c θ)) (fun _ => c θ))) =
        r ^ (m + 1) * ∫ t in (0 : ℝ)..1, f (r, θ) t := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _
      dsimp [f]
      ring
    rw [hint] at ht
    change g (a + r • c θ) = r ^ (m + 1) * W (r, θ)
    rw [ht]
    dsimp [W]
    ring
  · intro θ
    have hint : (∫ t in (0 : ℝ)..1, (1 - t) ^ m) = ((m + 1 : ℕ) : ℝ)⁻¹ := by
      rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ => t ^ m) 1]
      simp [integral_pow]
    change (m.factorial : ℝ)⁻¹ * (∫ t in (0 : ℝ)..1, f (0, θ) t) = _
    simp only [f, zero_smul, smul_zero, add_zero]
    rw [intervalIntegral.integral_mul_const, hint]
    simp only [Nat.factorial_succ, Nat.cast_mul, smul_eq_mul, mul_inv_rev]
    ring
  · intro r θ
    have hcperiod : c (θ + 2 * Real.pi) = c θ := by
      simpa only [c, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat] using
        Complex.exp_mul_I_periodic (θ : ℂ)
    dsimp [W, f]
    rw [hcperiod]

theorem exists_smooth_polar_blowup_of_vanishing_jets
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {a : ℂ} (ha : a ∈ Ω)
    {n : ℕ} (hn : 1 ≤ n) {v : ℂ → ℝ} (hv : ContDiffOn ℝ ∞ v Ω)
    (hj : ∀ k < n, iteratedFDeriv ℝ k v a = 0) :
    ∃ ε : ℝ, ∃ W : (ℝ × ℝ) → ℝ, 0 < ε ∧ closedBall a ε ⊆ Ω ∧
      ContDiffOn ℝ ∞ W {p : ℝ × ℝ | |p.1| < ε} ∧
      (∀ r θ : ℝ, |r| < ε → v (a + r • Complex.exp ((θ : ℂ) * Complex.I)) =
        r ^ n * W (r, θ)) ∧
      (∀ θ : ℝ, W (0, θ) = (n.factorial : ℝ)⁻¹ •
        iteratedFDeriv ℝ n v a (fun _ => Complex.exp ((θ : ℂ) * Complex.I))) ∧
      (∀ r : ℝ, |r| < ε → Function.Periodic (fun θ => W (r, θ)) (2 * Real.pi)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨g, hg, _, hgv⟩ := exists_contDiffOn_cutoff_extension
    (S := (univ : Set ℂ)) hΩ (by simpa only [univ_inter] using hv) ha
  have hgd : ContDiff ℝ ∞ g := contDiffOn_univ.mp hg
  have hgjet (k : ℕ) : iteratedFDeriv ℝ k g a = iteratedFDeriv ℝ k v a :=
    (hgv.iteratedFDeriv ℝ k).self_of_nhds
  obtain ⟨W, hW, heq, hzero, hper⟩ := global_polar_blowup g hgd a m
    (fun k hk => (hgjet k).trans (hj k hk))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem (hΩ.mem_nhds ha) hgv)
  refine ⟨δ / 2, W, half_pos hδ, ?_, hW.contDiffOn, ?_, ?_, fun r _ => hper r⟩
  · exact (fun z hz => (hball (closedBall_subset_ball (half_lt_self hδ) hz)).1)
  · intro r θ hr
    have hx : a + r • Complex.exp ((θ : ℂ) * Complex.I) ∈ ball a δ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs]
      exact hr.trans (half_lt_self hδ)
    exact (hball hx).2.symm.trans (heq r θ)
  · intro θ
    rw [hzero, hgjet]

end DifferentialGeometry.Analysis

end

end PolarBlowupSource

set_option autoImplicit false

noncomputable section

open Set Filter Metric
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

def IsNodalHalfArcsAt (O : Set ℂ) (a : Fin 2 → Fin 2 → ℂ → ℝ) (w : ℂ → ℝ) (p : ℂ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ (∀ j < k, iteratedFDeriv ℝ j w p = 0) ∧ iteratedFDeriv ℝ k w p ≠ 0 ∧
    ∃ (V : Set ℂ) (T : ℂ ≃L[ℝ] ℂ) (lam θ₀ ρ : ℝ) (Γ : Fin (2 * k) → ℝ → ℂ),
      IsOpen V ∧ p ∈ V ∧ V ⊆ O ∧ 0 < lam ∧ 0 < ρ ∧
      (∀ k' l : Fin 2, ∑ i, ∑ j, a i j p *
        ![Complex.re, Complex.im] k' (T.symm (![1, Complex.I] i)) *
        ![Complex.re, Complex.im] l (T.symm (![1, Complex.I] j)) = if k' = l then lam else 0) ∧
      (∀ m, Γ m 0 = p ∧ ContDiffOn ℝ 1 (Γ m) (Icc 0 ρ) ∧ InjOn (Γ m) (Icc 0 ρ) ∧
        (∀ r ∈ Icc 0 ρ, derivWithin (Γ m) (Icc 0 ρ) r ≠ 0) ∧
        HasDerivWithinAt (Γ m)
          (T (Complex.exp (((θ₀ + ((m : ℕ) : ℝ) * Real.pi / k : ℝ) : ℂ) * Complex.I)))
          (Icc 0 ρ) 0 ∧
        MapsTo (Γ m) (Ico 0 ρ) V) ∧
      (∀ m m', m ≠ m' → ∀ r ∈ Icc 0 ρ, ∀ r' ∈ Icc 0 ρ, Γ m r = Γ m' r' → r = 0 ∧ r' = 0) ∧
      (∀ z ∈ V, w z = 0 ↔ ∃ m, ∃ r ∈ Ico 0 ρ, z = Γ m r) ∧
      (∀ z ∈ V, w z = 0 → z ≠ p → fderiv ℝ w z ≠ 0) ∧
      (∀ m, ContDiffOn ℝ ∞ (Γ m) (Icc 0 ρ))

theorem nodal_half_arcs_smooth {O : Set ℂ} (hO : IsOpen O) {w : ℂ → ℝ}
    (hwa : AnalyticOnNhd ℝ w O) {a : Fin 2 → Fin 2 → ℂ → ℝ} {p : ℂ} (hp : p ∈ O) {k : ℕ}
    (hk : 1 ≤ k) (hjet : ∀ j < k, iteratedFDeriv ℝ j w p = 0)
    (hjk : iteratedFDeriv ℝ k w p ≠ 0) (T : ℂ ≃L[ℝ] ℂ)
    (hnorm : ∀ k' l : Fin 2, ∑ i, ∑ j, a i j p *
        ![Complex.re, Complex.im] k' (T.symm (![1, Complex.I] i)) *
        ![Complex.re, Complex.im] l (T.symm (![1, Complex.I] j)) = if k' = l then 1 else 0)
    {θ₀ A₀ : ℝ} (hA₀ : 0 < A₀)
    (hsin : ∀ t : ℝ, iteratedFDeriv ℝ k w p
      (fun _ => T (Complex.exp (((θ₀ + t : ℝ) : ℂ) * Complex.I))) = A₀ * Real.sin (k * t)) :
    IsNodalHalfArcsAt O a w p := by
  classical
  let u : ℂ → ℝ := fun y => w (p + T y)
  let Ω : Set ℂ := {y | p + T y ∈ O}
  have hΩ : IsOpen Ω := hO.preimage (continuous_const.add T.continuous)
  have h0Ω : (0 : ℂ) ∈ Ω := by
    change p + T 0 ∈ O
    simpa using hp
  have hwc : ContDiffOn ℝ ∞ w O := hwa.contDiffOn hO.uniqueDiffOn
  have hu : ContDiffOn ℝ ∞ u Ω :=
    hwc.comp (contDiff_const.add T.contDiff).contDiffOn (fun y hy => hy)
  have hjetu : ∀ j < k, iteratedFDeriv ℝ j u 0 = 0 := by
    intro j hj
    ext m
    rw [iteratedFDeriv_affine_comp, hjet j hj]
    simp
  obtain ⟨ε, W, hε, hcb, hWd, hpolar, hWzero, hper⟩ :=
    exists_smooth_polar_blowup_of_vanishing_jets hΩ h0Ω hk hu hjetu
  have hkfac : ((k.factorial : ℝ)) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hc : (k.factorial : ℝ)⁻¹ * A₀ ≠ 0 := mul_ne_zero (inv_ne_zero hkfac) hA₀.ne'
  have hW0 : ∀ θ : ℝ, W (0, θ) = (k.factorial : ℝ)⁻¹ * A₀ * Real.sin (k * (θ - θ₀)) := by
    intro θ
    rw [hWzero θ, smul_eq_mul, iteratedFDeriv_affine_comp]
    have := hsin (θ - θ₀)
    simp only [add_sub_cancel] at this
    rw [this]
    ring
  obtain ⟨ρ₁, hρ₁, hρ₁ε, ϑ, hϑ0, hϑC, hϑW, hsep, hcov⟩ :=
    polar_root_arcs hε hWd hper hk hc hW0
  have hbl : ∀ r θ : ℝ, |r| < ε → w (arcPoint T p r θ) = r ^ k * W (r, θ) := by
    intro r θ hr
    have := hpolar r θ hr
    simp only [u, zero_add, Complex.real_smul] at this
    exact this
  set ρ : ℝ := ρ₁ / 2 with hρ
  have hρpos : 0 < ρ := half_pos hρ₁
  have hρρ₁ : ρ < ρ₁ := half_lt_self hρ₁
  let Γ : Fin (2 * k) → ℝ → ℂ := fun m r => arcPoint T p r (ϑ m r)
  let V : Set ℂ := {z | ‖T.symm (z - p)‖ < ρ}
  have hVo : IsOpen V :=
    isOpen_lt (continuous_norm.comp (T.symm.continuous.comp
      (continuous_id.sub continuous_const))) continuous_const
  have hpV : p ∈ V := by
    change ‖T.symm (p - p)‖ < ρ
    simpa using hρpos
  have hVO : V ⊆ O := by
    intro z hz
    have hyε : T.symm (z - p) ∈ closedBall (0 : ℂ) ε := by
      rw [mem_closedBall, dist_zero_right]
      exact (le_of_lt hz).trans (hρρ₁.le.trans hρ₁ε)
    have h2 : p + T (T.symm (z - p)) ∈ O := hcb hyε
    rwa [ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel] at h2
  have hIccρ : ∀ r ∈ Icc (0 : ℝ) ρ, |r| < ρ₁ := fun r hr => by
    rw [abs_of_nonneg hr.1]
    exact hr.2.trans_lt hρρ₁
  have hϑat : ∀ m r, |r| < ρ₁ → HasDerivAt (ϑ m) (deriv (ϑ m) r) r := by
    intro m r hr
    have hmem := abs_lt.mp hr
    have hca : ContDiffAt ℝ ∞ (ϑ m) r := (hϑC m).contDiffAt (Ioo_mem_nhds hmem.1 hmem.2)
    exact (hca.differentiableAt (by simp)).hasDerivAt
  have hΓd : ∀ m r, |r| < ρ₁ → HasDerivAt (Γ m) (T (Complex.exp (((ϑ m r : ℝ) : ℂ) *
      Complex.I) * (1 + ((r * deriv (ϑ m) r : ℝ) : ℂ) * Complex.I))) r :=
    fun m r hr => hasDerivAt_arcPoint T p (hϑat m r hr)
  have hΓnorm : ∀ m r, ‖T.symm (Γ m r - p)‖ = |r| := fun m r => norm_symm_arcPoint T p r _
  have hΓ0 : ∀ m, Γ m 0 = p := fun m => arcPoint_zero T p _
  have hdecomp : ∀ z ∈ V, w z = 0 → z ≠ p → ∃ m, ∃ r ∈ Ioo 0 ρ, z = Γ m r := by
    intro z hz hwz hzp
    set y : ℂ := T.symm (z - p) with hy
    have hzy : z = arcPoint T p ‖y‖ y.arg := by
      have h1 : ((‖y‖ : ℝ) : ℂ) * Complex.exp ((y.arg : ℂ) * Complex.I) = y :=
        Complex.norm_mul_exp_arg_mul_I y
      unfold arcPoint
      rw [h1, hy, ContinuousLinearEquiv.apply_symm_apply]
      abel
    have hy0 : y ≠ 0 := by
      intro h0
      apply hzp
      have : z - p = 0 := by
        have := congrArg T h0
        simpa [hy] using this
      exact sub_eq_zero.mp this
    have hrpos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hrρ : ‖y‖ < ρ := hz
    have hrρ₁ : ‖y‖ < ρ₁ := hrρ.trans hρρ₁
    have habs : |‖y‖| < ε := by
      rw [abs_of_nonneg (norm_nonneg y)]
      exact hrρ₁.trans_le hρ₁ε
    have hWz : W (‖y‖, y.arg) = 0 := by
      have h1 := hbl ‖y‖ y.arg habs
      rw [← hzy, hwz] at h1
      have hpow : ‖y‖ ^ k ≠ 0 := pow_ne_zero _ hrpos.ne'
      exact (mul_eq_zero.mp h1.symm).resolve_left hpow
    obtain ⟨m, n, hmn⟩ := hcov ‖y‖ (norm_nonneg y) hrρ₁ y.arg hWz
    refine ⟨m, ‖y‖, ⟨hrpos, hrρ⟩, ?_⟩
    rw [hzy]
    simp only [Γ, arcPoint]
    congr 3
    apply Complex.exp_eq_exp_iff_exists_int.mpr
    refine ⟨n, ?_⟩
    rw [hmn]
    push_cast
    ring
  have hGw : ∀ m r, |r| < ρ₁ → w (Γ m r) = 0 := by
    intro m r hr
    have := hbl r (ϑ m r) (hr.trans_le hρ₁ε)
    rw [(hϑW m r hr).1, mul_zero] at this
    exact this
  have hWopen : IsOpen {q : ℝ × ℝ | |q.1| < ε} :=
    isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
  have hsmooth : ∀ m, ContDiffOn ℝ ∞ (Γ m) (Icc 0 ρ) := by
    intro m
    have hmul : ContDiffOn ℝ ∞ (fun r : ℝ =>
        ((r : ℂ) * Complex.exp (((ϑ m r : ℝ) : ℂ) * Complex.I))) (Ioo (-ρ₁) ρ₁) :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn contDiffOn_id).mul
        (Complex.contDiff_exp.comp_contDiffOn
          ((Complex.ofRealCLM.contDiff.comp_contDiffOn (hϑC m)).mul contDiffOn_const))
    have hI : ContDiffOn ℝ ∞ (Γ m) (Ioo (-ρ₁) ρ₁) :=
      contDiffOn_const.add (T.contDiff.comp_contDiffOn hmul)
    refine hI.mono ?_
    intro r hr
    exact abs_lt.mp (hIccρ r hr)
  refine ⟨k, hk, hjet, hjk, V, T, 1, θ₀, ρ, Γ, hVo, hpV, hVO, one_pos, hρpos, hnorm,
    ?_, ?_, ?_, ?_, hsmooth⟩
  · intro m
    refine ⟨hΓ0 m, ?_, ?_, ?_, ?_, ?_⟩
    · have hmul : ContDiffOn ℝ ∞ (fun r : ℝ =>
          ((r : ℂ) * Complex.exp (((ϑ m r : ℝ) : ℂ) * Complex.I))) (Ioo (-ρ₁) ρ₁) :=
        (Complex.ofRealCLM.contDiff.comp_contDiffOn contDiffOn_id).mul
          (Complex.contDiff_exp.comp_contDiffOn
            ((Complex.ofRealCLM.contDiff.comp_contDiffOn (hϑC m)).mul contDiffOn_const))
      have hI : ContDiffOn ℝ ∞ (Γ m) (Ioo (-ρ₁) ρ₁) :=
        contDiffOn_const.add (T.contDiff.comp_contDiffOn hmul)
      refine (hI.mono ?_).of_le (by exact_mod_cast le_top)
      intro r hr
      have := hIccρ r hr
      exact abs_lt.mp this
    · intro r hr r' hr' h
      have := congrArg (fun z => ‖T.symm (z - p)‖) h
      simp only [hΓnorm, abs_of_nonneg hr.1, abs_of_nonneg hr'.1] at this
      exact this
    · intro r hr
      have hd := (hΓd m r (hIccρ r hr)).hasDerivWithinAt (s := Icc 0 ρ)
      rw [hd.derivWithin (uniqueDiffOn_Icc hρpos r hr)]
      exact arcDeriv_ne_zero T _ _
    · have hd := (hΓd m 0 (by simpa using hρ₁)).hasDerivWithinAt (s := Icc 0 ρ)
      convert hd using 2
      rw [hϑ0 m]
      simp
    · intro r hr
      change ‖T.symm (Γ m r - p)‖ < ρ
      rw [hΓnorm, abs_of_nonneg hr.1]
      exact hr.2
  · intro m m' hmm r hr r' hr' h
    have hnr : r = r' := by
      have := congrArg (fun z => ‖T.symm (z - p)‖) h
      simp only [hΓnorm, abs_of_nonneg hr.1, abs_of_nonneg hr'.1] at this
      exact this
    subst hnr
    have hr0 : r = 0 := by
      by_contra hne
      have hrpos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hne)
      have h1 : T ((r : ℂ) * Complex.exp (((ϑ m r : ℝ) : ℂ) * Complex.I)) =
          T ((r : ℂ) * Complex.exp (((ϑ m' r : ℝ) : ℂ) * Complex.I)) := by
        have := h
        simp only [Γ, arcPoint] at this
        exact add_left_cancel this
      have h2 := T.injective h1
      have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrpos.ne'
      have h3 := mul_left_cancel₀ hr' h2
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h3
      apply hsep m m' hmm r (hIccρ r hr) n
      have h4 : ((ϑ m r : ℝ) : ℂ) = ((ϑ m' r + 2 * Real.pi * n : ℝ) : ℂ) := by
        have h5 : (((ϑ m r : ℝ) : ℂ) - ((ϑ m' r + 2 * Real.pi * n : ℝ) : ℂ)) * Complex.I = 0 := by
          push_cast
          rw [sub_mul]
          linear_combination hn
        have := (mul_eq_zero.mp h5).resolve_right Complex.I_ne_zero
        exact sub_eq_zero.mp this
      exact_mod_cast h4
    exact ⟨hr0, hr0⟩
  · intro z hz
    constructor
    · intro hwz
      by_cases hzp : z = p
      · exact ⟨⟨0, by omega⟩, 0, ⟨le_rfl, hρpos⟩, by rw [hΓ0]; exact hzp⟩
      · obtain ⟨m, r, hr, hzr⟩ := hdecomp z hz hwz hzp
        exact ⟨m, r, ⟨hr.1.le, hr.2⟩, hzr⟩
    · rintro ⟨m, r, hr, rfl⟩
      exact hGw m r (hIccρ r ⟨hr.1, hr.2.le⟩)
  · intro z hz hwz hzp
    obtain ⟨m, r, hr, rfl⟩ := hdecomp z hz hwz hzp
    have hrρ₁ : |r| < ρ₁ := hIccρ r ⟨hr.1.le, hr.2.le⟩
    have hrε : |r| < ε := hrρ₁.trans_le hρ₁ε
    have hwdiff : DifferentiableAt ℝ w (Γ m r) := (hwa _ (hVO hz)).differentiableAt
    have hcurve := hasDerivAt_arcPoint_angle T p r (ϑ m r)
    have hwc := hwdiff.hasFDerivAt.comp_hasDerivAt (ϑ m r) hcurve
    have hfun : (w ∘ fun s : ℝ => arcPoint T p r s) = fun s => r ^ k * W (r, s) :=
      funext fun s => hbl r s hrε
    rw [hfun] at hwc
    have hWdiff : DifferentiableAt ℝ W (r, ϑ m r) :=
      (hWd.contDiffAt (hWopen.mem_nhds hrε)).differentiableAt (by simp)
    have hl : HasDerivAt (fun s : ℝ => (r, s)) ((0 : ℝ), (1 : ℝ)) (ϑ m r) :=
      HasDerivAt.prodMk (hasDerivAt_const (ϑ m r) r) (hasDerivAt_id (ϑ m r))
    have hWc := (hWdiff.hasFDerivAt.comp_hasDerivAt (ϑ m r) hl).const_mul (r ^ k)
    have huniq := hwc.unique hWc
    intro hf
    have hndeg := (hϑW m r hrρ₁).2
    rw [hf] at huniq
    simp only [zero_apply] at huniq
    exact mul_ne_zero (pow_ne_zero _ hr.1.ne') hndeg huniq.symm

theorem two_sheet_nodal_structure_smooth {O : Set ℂ} (hO : IsOpen O) {w : ℂ → ℝ}
    {a : Fin 2 → Fin 2 → ℂ → ℝ} {β : Fin 2 → ℂ → ℝ} {c : ℂ → ℝ}
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) O) (hβ : ∀ i, ContDiffOn ℝ ∞ (β i) O)
    (hc : ContDiffOn ℝ ∞ c O) (hsymm : ∀ i j y, a i j y = a j i y)
    (hell : ∀ y ∈ O, ∀ ξ : Fin 2 → ℝ, ξ ≠ 0 → 0 < ∑ i, ∑ j, a i j y * ξ i * ξ j)
    (hwa : AnalyticOnNhd ℝ w O)
    (heq : ∀ y ∈ O, ∑ i, ∑ j, a i j y *
        iteratedFDeriv ℝ 2 w y ![complexPlaneBasis i, complexPlaneBasis j] +
      ∑ i, β i y * fderiv ℝ w y (complexPlaneBasis i) + c y * w y = 0)
    {p : ℂ} (hp : p ∈ O) (hz : w p = 0) (hnz : ¬ (w =ᶠ[𝓝 p] 0)) :
    IsNodalHalfArcsAt O a w p := by
  obtain ⟨k, hk, hjet, hjk⟩ := analytic_finite_order (hwa p hp) hz hnz
  have hA : ∀ i j, ContDiffAt ℝ ∞ (a i j) p := fun i j => (ha i j).contDiffAt (hO.mem_nhds hp)
  have hβ' : ∀ i, ContDiffAt ℝ ∞ (β i) p := fun i => (hβ i).contDiffAt (hO.mem_nhds hp)
  have hc' : ContDiffAt ℝ ∞ c p := hc.contDiffAt (hO.mem_nhds hp)
  have heq' := Filter.eventually_of_mem (hO.mem_nhds hp) heq
  have h00 : 0 < a 0 0 p := by
    have := hell p hp ![1, 0] (by
      intro h
      have := congrFun h 0
      simp at this)
    simpa [Fin.sum_univ_two] using this
  have hdet : 0 < a 0 0 p * a 1 1 p - a 0 1 p ^ 2 := by
    have hξ : (![-(a 0 1 p), a 0 0 p] : Fin 2 → ℝ) ≠ 0 := by
      intro h
      exact h00.ne' (by simpa using congrFun h 1)
    have h1 := hell p hp _ hξ
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    rw [hsymm 1 0 p] at h1
    have h2 : a 0 0 p * (a 0 0 p * a 1 1 p - a 0 1 p ^ 2) > 0 := by nlinarith [h1]
    exact (mul_pos_iff_of_pos_left h00).mp h2
  obtain ⟨T, hT1, hT2⟩ := exists_normalizing_equiv (fun i j => a i j p) (hsymm 1 0 p) h00 hdet
  obtain ⟨θ₀, A₀, hA₀, hsin⟩ := principal_part_harmonic hk (hwa p hp) hA hβ' hc' heq' hjet
    hjk T hT1
  exact nodal_half_arcs_smooth hO hwa hp hk hjet hjk T hT2 hA₀ hsin

end DifferentialGeometry.Analysis

end
