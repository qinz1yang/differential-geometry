import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Potential.Defs
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import DifferentialGeometry.Geometry.Operator.Gradient.Log

open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

namespace DifferentialGeometry.RicciFlow.Entropy

noncomputable section

open scoped Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

private theorem density_grad_at
    (g : SmoothRiemannianMetric I M) (n : ℕ) (tau : ℝ)
    {f : M → ℝ} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) :
    gradientFun g (perelmanDensity n tau f) x =
      (-perelmanDensity n tau f x) • gradientFun g f x := by
  have hphi : HasDerivAt (fun r : ℝ => perelmanDensityPrefactor n tau * Real.exp (-r))
      (-perelmanDensity n tau f x) (f x) := by
    have h := (((hasDerivAt_id (f x)).neg).exp).const_mul (perelmanDensityPrefactor n tau)
    apply h.congr_deriv
    change perelmanDensityPrefactor n tau * (Real.exp (-f x) * -1) =
      -(perelmanDensityPrefactor n tau * Real.exp (-f x))
    ring
  exact (gradientFun_comp g hphi.differentiableAt hf).trans (by rw [hphi.deriv])

theorem density_grad
    (g : SmoothRiemannianMetric I M) (n : ℕ) (tau : ℝ) (f : M → ℝ) (x : M) :
    gradientFun g (perelmanDensity n tau f) x =
      (-perelmanDensity n tau f x) • gradientFun g f x := by
  by_cases hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x
  · exact density_grad_at g n tau hf
  by_cases hp : perelmanDensityPrefactor n tau = 0
  · have hu : perelmanDensity n tau f = fun _ => 0 := by
      ext y
      simp only [perelmanDensity, hp, zero_mul]
    rw [hu, gradientFun_const]
    simp
  · have hu : ¬ MDifferentiableAt I 𝓘(ℝ, ℝ) (perelmanDensity n tau f) x := by
      intro hdu
      have hn : perelmanDensity n tau f x / perelmanDensityPrefactor n tau ≠ 0 :=
        div_ne_zero (mul_ne_zero hp (Real.exp_ne_zero _)) hp
      have hback := (((hasDerivAt_id (perelmanDensity n tau f x)).div_const
        (perelmanDensityPrefactor n tau)).log hn).neg
      have heq : (fun y => -Real.log (perelmanDensity n tau f y / perelmanDensityPrefactor n tau)) = f := by
        ext y
        simp only [perelmanDensity]
        rw [mul_div_cancel_left₀ _ hp, Real.log_exp, neg_neg]
      have hd := hback.differentiableAt.mdifferentiableAt.comp x hdu
      exact hf (heq ▸ hd)
    rw [gradientFun_eq_zero_of_mfderiv_eq_zero g _ (mfderiv_zero_of_not_mdifferentiableAt hu),
      gradientFun_eq_zero_of_mfderiv_eq_zero g _ (mfderiv_zero_of_not_mdifferentiableAt hf), smul_zero]

theorem density_grad_sq
    (g : SmoothRiemannianMetric I M) (n : ℕ) (tau : ℝ) (f : M → ℝ) (x : M) :
    g.inner x (gradientFun g (perelmanDensity n tau f) x)
        (gradientFun g (perelmanDensity n tau f) x) =
      perelmanDensity n tau f x ^ 2 * g.inner x (gradientFun g f x) (gradientFun g f x) := by
  rw [density_grad g n tau f x]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

theorem potential_grad
    (g : SmoothRiemannianMetric I M) (n : Nat) {tau : Real}
    {u : M -> Real} (hu : ContMDiff I 𝓘(Real, Real) ∞ u)
    (hpos : ∀ y : M, 0 < u y) (htau : 0 < tau) (x : M) :
    gradientFun (I := I) g (perelmanPotential n tau u) x =
      (-(u x)⁻¹) • gradientFun (I := I) g u x := by
  let pref : Real := perelmanDensityPrefactor n tau
  let logu : M -> Real := fun y => Real.log (u y)
  have hpref : 0 < pref := by
    simpa only [pref] using prefactor_pos n htau
  have hudiff (y : M) : MDifferentiableAt I 𝓘(Real, Real) u y :=
    hu.mdifferentiable (by simp) y
  have hlog_smooth : ContMDiff I 𝓘(Real, Real) ∞ logu := by
    intro y
    exact (Real.contDiffAt_log.2 (hpos y).ne').comp_contMDiffAt hu.contMDiffAt
  have hlogdiff (y : M) :
      MDifferentiableAt I 𝓘(Real, Real) logu y :=
    hlog_smooth.mdifferentiable (by simp) y
  have hpot_eq :
      perelmanPotential n tau u =
        fun y : M => ((-1 : Real) • logu) y - (-Real.log pref) := by
    funext y
    simp only [perelmanPotential, logu, Pi.smul_apply, smul_eq_mul]
    rw [Real.log_div (hpos y).ne' hpref.ne']
    dsimp only [pref]
    ring
  rw [hpot_eq]
  rw [gradientFun_sub (I := I) g
    ((hlogdiff x).const_smul (-1)) mdifferentiableAt_const]
  rw [gradientFun_const]
  simp only [sub_zero]
  rw [gradientFun_const_smul (I := I) g (-1) (hlogdiff x)]
  rw [gradientFun_log (I := I) g (hudiff x) (hpos x)]
  simp only [smul_smul]
  congr 1
  ring

theorem potential_grad_sq
    (g : SmoothRiemannianMetric I M) (n : Nat) {tau : Real}
    {u : M -> Real} (hu : ContMDiff I 𝓘(Real, Real) ∞ u)
    (hpos : ∀ y : M, 0 < u y) (htau : 0 < tau) (x : M) :
    g.inner x
        (gradientFun (I := I) g (perelmanPotential n tau u) x)
        (gradientFun (I := I) g (perelmanPotential n tau u) x) =
      (u x ^ 2)⁻¹ *
        g.inner x
          (gradientFun (I := I) g u x)
          (gradientFun (I := I) g u x) := by
  rw [potential_grad (I := I) g n hu hpos htau x]
  simp only [map_smul, smul_apply, smul_eq_mul]
  field_simp [(hpos x).ne']

omit [TopologicalSpace M] in
theorem potential_square
    (n : Nat) {tau : Real} {v : M -> Real}
    (hpos : ∀ y : M, 0 < v y) (htau : 0 < tau) (x : M) :
    perelmanPotential n tau (fun y => v y * v y) x =
      -Real.log (v x * v x) + Real.log (perelmanDensityPrefactor n tau) := by
  unfold perelmanPotential
  rw [Real.log_div
    (mul_ne_zero (hpos x).ne' (hpos x).ne') (prefactor_pos n htau).ne']
  ring

theorem square_pot_energy
    (g : SmoothRiemannianMetric I M) (n : Nat) {tau : Real}
    {v : M -> Real} (hv : ContMDiff I 𝓘(Real, Real) ∞ v)
    (hpos : ∀ y : M, 0 < v y) (htau : 0 < tau) (x : M) :
    (v x * v x) *
        g.inner x
          (gradientFun (I := I) g
            (perelmanPotential n tau (fun y => v y * v y)) x)
          (gradientFun (I := I) g
            (perelmanPotential n tau (fun y => v y * v y)) x) =
      4 * g.inner x
        (gradientFun (I := I) g v x)
        (gradientFun (I := I) g v x) := by
  have hvdiff (y : M) : MDifferentiableAt I 𝓘(Real, Real) v y :=
    hv.mdifferentiable (by simp) y
  have hlogdiff : MDifferentiableAt I 𝓘(Real, Real)
      (fun y => Real.log (v y * v y)) x :=
    (Real.hasDerivAt_log (mul_ne_zero (hpos x).ne' (hpos x).ne')).differentiableAt.mdifferentiableAt.comp
      x ((hvdiff x).mul (hvdiff x))
  have hpot : perelmanPotential n tau (fun y => v y * v y) =
      fun y => -Real.log (v y * v y) + Real.log (perelmanDensityPrefactor n tau) := by
    funext y
    exact potential_square n (v := v) hpos htau y
  have hgrad : gradientFun (I := I) g
      (perelmanPotential n tau (fun y => v y * v y)) x =
      -gradientFun (I := I) g (fun y => Real.log (v y * v y)) x := by
    rw [hpot]
    rw [gradientFun_add (I := I) g
      (f := fun y => -Real.log (v y * v y))
      (h := fun _ => Real.log (perelmanDensityPrefactor n tau))
      hlogdiff.neg
      (mdifferentiableAt_const (c := Real.log (perelmanDensityPrefactor n tau)))]
    change gradientFun (I := I) g (-(fun y => Real.log (v y * v y))) x +
        gradientFun (I := I) g
          (fun _ => Real.log (perelmanDensityPrefactor n tau)) x =
      -gradientFun (I := I) g (fun y => Real.log (v y * v y)) x
    rw [gradientFun_neg (I := I) g (f := fun y => Real.log (v y * v y)) hlogdiff]
    rw [gradientFun_const]
    simp
  have harg : (fun y : M => Real.log (v y ^ 2)) =
      (fun y => Real.log (v y * v y)) := by
    funext y
    ring_nf
  have hgen := sq_mul_normSq_gradient_log_sq (I := I) g hv hpos x
  rw [harg] at hgen
  rw [hgrad]
  simpa [pow_two] using hgen

end

end DifferentialGeometry.RicciFlow.Entropy
