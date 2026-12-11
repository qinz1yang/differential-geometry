module

public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.GraphicalCurveShortening.Regularity
public import DifferentialGeometry.Analysis.Parabolic.Euclidean.PeriodicJet
public import DifferentialGeometry.Analysis.Parabolic.Euclidean.Uniqueness
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.GraphicalCurveShortening.Coefficients
public import DifferentialGeometry.Analysis.Integration.IntervalIntegral.ParametricFTC
public import DifferentialGeometry.Analysis.Sobolev.Time.FundamentalTheorem
public import Mathlib.Analysis.Calculus.FDeriv.WithLp

open DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion
open DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Basic

public section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace DifferentialGeometry.Analysis.Parabolic

private theorem graph_diffusion_sub_residual_norm_le
    {P E : Type*} [NormedAddCommGroup P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p q : P) (r s : E) :
    ‖(graphDiffusionCoefficient p • r - graphDiffusionCoefficient q • s) -
        graphDiffusionCoefficient p • (r - s)‖ ≤ ‖p - q‖ * ‖s‖ := by
  have heq : (graphDiffusionCoefficient p • r - graphDiffusionCoefficient q • s) -
      graphDiffusionCoefficient p • (r - s) =
        (graphDiffusionCoefficient p - graphDiffusionCoefficient q) • s := by
    simp only [smul_sub, sub_smul]
    abel
  rw [heq, norm_smul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg s)
  simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
    (graphDiffusionCoefficient_lipschitz (E := P)).dist_le_mul p q

private theorem graph_diffusion_sub_residual_norm_le_of_norm_le
    {P E : Type*} [NormedAddCommGroup P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p q : P) (r s : E) {B : ℝ} (hs : ‖s‖ ≤ B) :
    ‖(graphDiffusionCoefficient p • r - graphDiffusionCoefficient q • s) -
        graphDiffusionCoefficient p • (r - s)‖ ≤ B * ‖p - q‖ := by
  exact (graph_diffusion_sub_residual_norm_le p q r s).trans
    ((mul_le_mul_of_nonneg_left hs (norm_nonneg (p - q))).trans_eq (mul_comm _ _))

private theorem graphical_equation_difference_residual_norm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F G : ℝ → ℝ → E) {t x B : ℝ}
    (hF : ContDiff ℝ 2 (F t)) (hG : ContDiff ℝ 2 (G t))
    (hFt : HasDerivAt (fun s => F s x)
      (graphDiffusionCoefficient (deriv (F t) x) • deriv (deriv (F t)) x) t)
    (hGt : HasDerivAt (fun s => G s x)
      (graphDiffusionCoefficient (deriv (G t) x) • deriv (deriv (G t)) x) t)
    (hGxx : ‖deriv (deriv (G t)) x‖ ≤ B) :
    let w := fun s y => F s y - G s y
    ‖deriv (fun s => w s x) t -
        graphDiffusionCoefficient (deriv (F t) x) • deriv (deriv (w t)) x‖ ≤
      B * ‖deriv (w t) x‖ := by
  intro w
  have hFx := hF.differentiable (by norm_num)
  have hGx := hG.differentiable (by norm_num)
  have hFd : Differentiable ℝ (deriv (F t)) :=
    hF.differentiable_deriv_two
  have hGd : Differentiable ℝ (deriv (G t)) :=
    hG.differentiable_deriv_two
  have hx : deriv (w t) = fun y => deriv (F t) y - deriv (G t) y := by
    funext y
    exact deriv_sub (hFx y) (hGx y)
  have hxx : deriv (deriv (w t)) x = deriv (deriv (F t)) x - deriv (deriv (G t)) x := by
    rw [hx]
    exact deriv_sub (hFd x) (hGd x)
  have ht : deriv (fun s => w s x) t =
      graphDiffusionCoefficient (deriv (F t) x) • deriv (deriv (F t)) x -
        graphDiffusionCoefficient (deriv (G t) x) • deriv (deriv (G t)) x :=
    (hFt.sub hGt).deriv
  rw [ht, hxx, hx]
  exact graph_diffusion_sub_residual_norm_le_of_norm_le _ _ _ _ hGxx

private theorem graphical_curve_shortening_eq_of_derivative_bounds
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F G : ℝ → ℝ → E) {s T R B : ℝ} (hsT : s < T) (hB : 0 ≤ B)
    (hFper : ∀ t ∈ Icc s T, Function.Periodic (F t) 1)
    (hGper : ∀ t ∈ Icc s T, Function.Periodic (G t) 1)
    (hFcont : ContinuousOn (Function.uncurry F) (Icc s T ×ˢ Icc 0 1))
    (hGcont : ContinuousOn (Function.uncurry G) (Icc s T ×ˢ Icc 0 1))
    (hFspace : ∀ t ∈ Ioo s T, ContDiff ℝ 2 (F t))
    (hGspace : ∀ t ∈ Ioo s T, ContDiff ℝ 2 (G t))
    (hFtime : ∀ t ∈ Ioo s T, ∀ x, HasDerivAt (fun r => F r x)
      (graphDiffusionCoefficient (deriv (F t) x) • deriv (deriv (F t)) x) t)
    (hGtime : ∀ t ∈ Ioo s T, ∀ x, HasDerivAt (fun r => G r x)
      (graphDiffusionCoefficient (deriv (G t) x) • deriv (deriv (G t)) x) t)
    (hFslope : ∀ t ∈ Ioo s T, ∀ x, ‖deriv (F t) x‖ ≤ R)
    (hGsecond : ∀ t ∈ Ioo s T, ∀ x, ‖deriv (deriv (G t)) x‖ ≤ B)
    (hinit : ∀ x, F s x = G s x) :
    ∀ t ∈ Icc s T, ∀ x, F t x = G t x := by
  classical
  let w : ℝ → ℝ → E := fun x t => if t ∈ Icc s T then F t x - G t x else 0
  have hw (t : ℝ) (ht : t ∈ Icc s T) :
      (fun x => w x t) = fun x => F t x - G t x := by
    funext x
    exact ite_eq_left ht
  have hwt (x t : ℝ) (ht : t ∈ Ioo s T) :
      (fun r => w x r) =ᶠ[𝓝 t] fun r => F r x - G r x := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
    exact ite_eq_left hr
  have hwper (x t : ℝ) : w (x + 1) t = w x t := by
    by_cases ht : t ∈ Icc s T
    · simp only [w, ite_eq_left ht, hFper t ht x, hGper t ht x]
    · simp only [w, ite_eq_right ht]
  have hwcont : ContinuousOn (Function.uncurry w) (Icc 0 1 ×ˢ Icc s T) := by
    have hc : ContinuousOn (fun p : ℝ × ℝ => F p.2 p.1 - G p.2 p.1)
        (Icc 0 1 ×ˢ Icc s T) :=
      (hFcont.sub hGcont).comp continuous_swap.continuousOn (fun _ ht => ⟨ht.2, ht.1⟩)
    apply hc.congr
    intro p hp
    exact ite_eq_left hp.2
  have hwtime (x t : ℝ) (ht : t ∈ Ioo s T) :
      DifferentiableAt ℝ (fun r => w x r) t :=
    ((hFtime t ht x).sub (hGtime t ht x)).differentiableAt.congr_of_eventuallyEq (hwt x t ht)
  have hzero := periodic_eq_zero_of_parabolic_residual_bound
    (u := w) (a := fun x t => graphDiffusionCoefficient (deriv (F t) x))
    (δ := (1 + R ^ 2)⁻¹) (L := B) hsT (by positivity) hwper hwcont
    (fun x => by rw [congrFun (hw s ⟨le_rfl, hsT.le⟩) x, hinit, sub_self])
    (fun x t ht => by
      rw [hw t ⟨ht.1.le, ht.2.le⟩]
      exact ((hFspace t ht).sub (hGspace t ht)).contDiffAt)
    hwtime (fun x t ht => graphDiffusionCoefficient_lower_bound (hFslope t ht x))
    (fun x t ht => by
      rw [(hwt x t ht).deriv_eq, hw t ⟨ht.1.le, ht.2.le⟩]
      have h := graphical_equation_difference_residual_norm_le F G (hFspace t ht) (hGspace t ht)
        (hFtime t ht x) (hGtime t ht x) (hGsecond t ht x)
      exact h.trans (by
        rw [congrFun (hw t ⟨ht.1.le, ht.2.le⟩) x]
        nlinarith [mul_nonneg hB (norm_nonneg (F t x - G t x))]))
  intro t ht x
  exact sub_eq_zero.mp ((congrFun (hw t ht) x).symm.trans (hzero x t ht))

theorem graphical_curve_shortening_unique
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F G : ℝ → ℝ → E) {s T : ℝ} (hsT : s ≤ T)
    (hFper : ∀ t ∈ Icc s T, Function.Periodic (F t) 1)
    (hGper : ∀ t ∈ Icc s T, Function.Periodic (G t) 1)
    (hFcont : ContinuousOn (Function.uncurry F) (Icc s T ×ˢ Icc 0 1))
    (hGcont : ContinuousOn (Function.uncurry G) (Icc s T ×ˢ Icc 0 1))
    (hFspace : ∀ t ∈ Ioo s T, ContDiff ℝ 2 (F t))
    (hGspace : ∀ t ∈ Ioo s T, ContDiff ℝ 2 (G t))
    (hFtime : ∀ t ∈ Ioo s T, ∀ x, HasDerivAt (fun r => F r x)
      (graphDiffusionCoefficient (deriv (F t) x) • deriv (deriv (F t)) x) t)
    (hGtime : ∀ t ∈ Ioo s T, ∀ x, HasDerivAt (fun r => G r x)
      (graphDiffusionCoefficient (deriv (G t) x) • deriv (deriv (G t)) x) t)
    (hFslope : ContinuousOn (fun p : ℝ × ℝ => deriv (F p.1) p.2) (Icc s T ×ˢ Icc 0 1))
    (hGsecond : ContinuousOn (fun p : ℝ × ℝ => deriv (deriv (G p.1)) p.2) (Icc s T ×ˢ Icc 0 1))
    (hinit : ∀ x, F s x = G s x) :
    ∀ t ∈ Icc s T, ∀ x, F t x = G t x := by
  rcases hsT.eq_or_lt with rfl | hsT
  · intro t ht x
    have he : t = s := le_antisymm ht.2 ht.1
    subst t
    exact hinit x
  obtain ⟨R, hR⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hFslope
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hGsecond
  apply graphical_curve_shortening_eq_of_derivative_bounds F G hsT (le_max_right B 0)
    hFper hGper hFcont hGcont hFspace hGspace hFtime hGtime (R := R) (B := max B 0)
  · intro t ht x
    have ht' : t ∈ Icc s T := ⟨ht.1.le, ht.2.le⟩
    obtain ⟨y, hy, he⟩ := (hFper t ht').deriv.exists_mem_Ico₀ (by norm_num : (0 : ℝ) < 1) x
    rw [he]
    exact hR (t, y) ⟨ht', hy.1, hy.2.le⟩
  · intro t ht x
    have ht' : t ∈ Icc s T := ⟨ht.1.le, ht.2.le⟩
    obtain ⟨y, hy, he⟩ := (hGper t ht').deriv.deriv.exists_mem_Ico₀ (by norm_num : (0 : ℝ) < 1) x
    rw [he]
    exact (hB (t, y) ⟨ht', hy.1, hy.2.le⟩).trans (le_max_left B 0)
  · exact hinit

end DifferentialGeometry.Analysis.Parabolic
end

noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

private theorem graph_initial_derivative_eval
    {ι : Type*}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (F : ι → C^∞⟮𝓘(ℝ, ℝ), AddCircle (1 : ℝ); ℝ⟯)
    (i : ι) (x : AddCircle (1 : ℝ)) :
    let f₀ : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2)) :=
      WithLp.toLp 2 (fun j => TensorHilbert.CovariantJet.ccTensorToHs g 0 (((1 : ℕ) : ℝ) + 2) (scalarCc g (F j)))
    let J := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by norm_num : ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2))
    scalarH1ToContinuous g
      (tensorHsCongrL g 0 0 (by norm_num : ((1 : ℕ) : ℝ) = 1)
        (AddCircle.parameterDerivativeHsPi g 1 (J f₀) i)) x =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (F i) x (AddCircle.parameterTangent x) := by
  intro f₀ J
  have hf₀ : J f₀ = WithLp.toLp 2 (fun j =>
      TensorHilbert.CovariantJet.ccTensorToHs g 0 (((1 : ℕ) : ℝ) + 1) (scalarCc g (F j))) := by
    apply PiLp.ext
    intro j
    exact tensorHsInclusion_ccTensorToHs g 0 (by norm_num : ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2) (scalarCc g (F j))
  rw [hf₀, AddCircle.parameterDerivativeHsPi_apply_ccTensorToHs]
  have hc {a b : ℝ} (hab : a = b) (S : SmoothCcTensor g 0 0) :
      tensorHsCongrL g 0 0 hab (TensorHilbert.CovariantJet.ccTensorToHs g 0 a S) = TensorHilbert.CovariantJet.ccTensorToHs g 0 b S := by
    cases hab
    rfl
  change scalarH1ToContinuous g
    (tensorHsCongrL g 0 0 _ (TensorHilbert.CovariantJet.ccTensorToHs g 0 ((1 : ℕ) : ℝ)
      (AddCircle.parameterDerivativeCcTensor g (scalarCc g (F i))))) x = _
  rw [hc, scalarH1ToContinuous_apply_ccTensorToHs,
    AddCircle.scalar0_parameterDerivativeCcTensor, scalar0_scalarCc]

private theorem mfderiv_coordinate_apply
    {ι : Type*} [Fintype ι]
    (F : C^∞⟮𝓘(ℝ, ℝ), AddCircle (1 : ℝ); 𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι⟯)
    (i : ι) (x : AddCircle (1 : ℝ)) (v : TangentSpace 𝓘(ℝ, ℝ) x) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun z => F z i) x v =
      (show EuclideanSpace ℝ ι from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ ι) F x v).ofLp i := by
  let L : EuclideanSpace ℝ ι →L[ℝ] ℝ := PiLp.proj 2 (fun _ : ι => ℝ) i
  have hL : MDifferentiable 𝓘(ℝ, EuclideanSpace ℝ ι) 𝓘(ℝ, ℝ) L :=
    (L.contDiff (n := ∞)).contMDiff.mdifferentiable (by decide)
  have h := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, EuclideanSpace ℝ ι))
    (I'' := 𝓘(ℝ, ℝ)) (f := F) (g := L) x
    (hL (F x)) (F.contMDiff.mdifferentiableAt (by decide))
  rw [mfderiv_eq_fderiv, L.fderiv] at h
  exact congrArg (fun A => A v) h

private theorem hasDerivWithinAt_of_integral_equation
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {T : ℝ} (f q : ℝ → X)
    (hq : ContinuousOn q (Icc 0 T))
    (hint : ∀ t ∈ Icc 0 T, IntervalIntegrable q volume 0 t ∧
      f t = f 0 + ∫ s in 0..t, q s) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt f (q t) (Icc 0 T) t := by
  exact DifferentialGeometry.Analysis.Integration.IntervalIntegral.hasDerivWithinAt_of_integral_equation f q hq hint

private theorem hasDerivWithinAt_of_joint_integral_equation
    {X Y : Type*} [TopologicalSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {T : ℝ} (f q : ℝ → X → Y) (f₀ : X → Y)
    (hinit : ∀ x, f 0 x = f₀ x)
    (hq : ContinuousOn (Function.uncurry q) (Icc 0 T ×ˢ univ))
    (hint : ∀ x t, t ∈ Icc 0 T → IntervalIntegrable (fun s => q s x) volume 0 t ∧
      f t x = f₀ x + ∫ s in 0..t, q s x) :
    ∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun s => f s x) (q t x) (Icc 0 T) t := by
  exact DifferentialGeometry.Analysis.Integration.IntervalIntegral.hasDerivWithinAt_of_joint_integral_equation f q f₀ hinit hq hint

private theorem integral_eq_of_timeH1_ae_derivative
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {T : ℝ} (hT : 0 < T) (u : timeH1 X T) (L : X →L[ℝ] Y) (v : X)
    (q : ℝ → Y)
    (hq : ∀ᵐ t ∂timeMeasure T,
      HasDerivAt (fun s => L (v + u.toFun s)) (q t) t) :
    ∀ t ∈ Icc 0 T, IntervalIntegrable q volume 0 t ∧
      L (v + u.toFun t) = L (v + u.toFun 0) + ∫ s in 0..t, q s := by
  exact DifferentialGeometry.Analysis.Sobolev.integral_eq_of_timeH1_ae_derivative hT u L v q hq

private theorem continuousOn_iteratedDeriv_of_circle_h3_representative
    {ι X : Type*} [Fintype ι] [TopologicalSpace X]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (f₀ : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2)))
    (u : X → PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ)))
    (W : X → PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2)))
    {s : Set X} (hW : ContinuousOn W s)
    (n : ℕ) (hn : n ≤ 2) :
    let K := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by norm_num : ((1 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + 2))
    let C := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ)))
    (∀ t ∈ s, K (W t) = u t) →
    let f := fun t (x : ℝ) => scalarH1PiToContinuous g (C (K f₀ + u t))
      (x : AddCircle (1 : ℝ))
    ContinuousOn (fun p : X × ℝ => iteratedDeriv n (f p.1) p.2) (s ×ˢ univ) := by
  intro K C hWu f
  let P := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
    tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by have h : (n : ℝ) ≤ 2 := by exact_mod_cast hn
          norm_num only [Nat.cast_one]
          linarith : (n : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2))
  have hhigh : ContinuousOn (fun t => P (f₀ + W t)) s :=
    P.continuous.comp_continuousOn (continuousOn_const.add hW)
  refine (AddCircle.contDiff_and_continuousOn_iteratedDeriv_scalarH1PiToContinuous
    g n (fun t => C (K f₀ + u t)) (fun t => P (f₀ + W t)) hhigh ?_).2
  intro t ht
  rw [← hWu t ht, ← map_add]
  apply PiLp.ext
  intro i
  apply Tensor.SobolevScale.TensorHs.ext
  rfl

private theorem graphical_rhs_continuousOn_of_circle_h3_representative
    {ι X : Type*} [Fintype ι] [TopologicalSpace X]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (f₀ : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2)))
    (u : X → PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ)))
    (W : X → PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2)))
    {s : Set X} (hW : ContinuousOn W s) :
    let K := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by norm_num : ((1 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + 2))
    let C := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ)))
    (∀ t ∈ s, K (W t) = u t) →
    let f := fun t (x : ℝ) => scalarH1PiToContinuous g (C (K f₀ + u t))
      (x : AddCircle (1 : ℝ))
    ContinuousOn (fun p : X × ℝ => deriv (f p.1) p.2) (s ×ˢ univ) ∧
    ContinuousOn (fun p : X × ℝ => deriv (deriv (f p.1)) p.2) (s ×ˢ univ) ∧
    ContinuousOn (fun p : X × ℝ =>
      graphDiffusionCoefficient (WithLp.toLp 2 (deriv (f p.1) p.2)) •
        deriv (deriv (f p.1)) p.2) (s ×ˢ univ) := by
  intro K C hWu f
  have hfirst : ContinuousOn (fun p : X × ℝ => deriv (f p.1) p.2) (s ×ˢ univ) := by
    simpa only [iteratedDeriv_one] using
      continuousOn_iteratedDeriv_of_circle_h3_representative g f₀ u W hW 1 (by norm_num) hWu
  have hsecond : ContinuousOn (fun p : X × ℝ => deriv (deriv (f p.1)) p.2) (s ×ˢ univ) := by
    simpa only [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using
      continuousOn_iteratedDeriv_of_circle_h3_representative g f₀ u W hW 2 (by norm_num) hWu
  refine ⟨hfirst, hsecond, ?_⟩
  have hslope : ContinuousOn
      (fun p : X × ℝ => (WithLp.toLp 2 (deriv (f p.1) p.2) : EuclideanSpace ℝ ι))
      (s ×ˢ univ) :=
    (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).comp_continuousOn hfirst
  exact (contDiff_graphDiffusionCoefficient.continuous.comp_continuousOn hslope).smul hsecond

private theorem exists_graphical_curve_shortening_coordinates
    {ι : Type*} [Fintype ι]
    (F₀ : C^∞⟮𝓘(ℝ, ℝ), AddCircle (1 : ℝ); 𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι⟯) :
    ∃ T : ℝ, 0 < T ∧ ∃ f : ℝ → ℝ → ι → ℝ,
      (∀ x, f 0 x = (F₀ (x : AddCircle (1 : ℝ))).ofLp) ∧
      (∀ t, Function.Periodic (f t) 1) ∧
      ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ univ) ∧
      (∀ x t, t ∈ Icc 0 T →
        IntervalIntegrable (fun s =>
          graphDiffusionCoefficient (WithLp.toLp 2 (deriv (f s) x)) •
            deriv (deriv (f s)) x) volume 0 t ∧
        f t x = f 0 x + ∫ s in 0..t,
          graphDiffusionCoefficient (WithLp.toLp 2 (deriv (f s) x)) •
            deriv (deriv (f s)) x) ∧
      (∀ t ∈ Icc 0 T, ContDiff ℝ 2 (f t)) ∧
      (ContinuousOn (fun p : ℝ × ℝ => deriv (f p.1) p.2) (Icc 0 T ×ˢ univ) ∧
        ContinuousOn (fun p : ℝ × ℝ => deriv (deriv (f p.1)) p.2) (Icc 0 T ×ˢ univ) ∧
        ContinuousOn (fun p : ℝ × ℝ =>
          graphDiffusionCoefficient (WithLp.toLp 2 (deriv (f p.1) p.2)) •
            deriv (deriv (f p.1)) p.2) (Icc 0 T ×ˢ univ)) ∧
      ∀ᵐ t ∂timeMeasure T, ContDiff ℝ 2 (f t) ∧ ∀ x,
        HasDerivAt (fun s => f s x)
          (graphDiffusionCoefficient (WithLp.toLp 2 (deriv (f t) x)) •
            deriv (deriv (f t)) x) t := by
  let g := AddCircle.graphMetric F₀
  have hgraphMetric : g = AddCircle.graphMetric F₀ := rfl
  clear_value g
  let φ : ι → C^∞⟮𝓘(ℝ, ℝ), AddCircle (1 : ℝ); ℝ⟯ := fun i =>
    ⟨fun z => F₀ z i,
      ((PiLp.proj 2 (fun _ : ι => ℝ) i).contDiff.contMDiff).comp F₀.contMDiff⟩
  have hφ (i : ι) : (φ i : AddCircle (1 : ℝ) → ℝ) = fun z => F₀ z i := rfl
  clear_value φ
  let f₀ : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2)) :=
    WithLp.toLp 2 (fun i => TensorHilbert.CovariantJet.ccTensorToHs g 0 (((1 : ℕ) : ℝ) + 2) (scalarCc g (φ i)))
  let f₄ : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((2 : ℕ) : ℝ) + 2)) :=
    WithLp.toLp 2 (fun i => TensorHilbert.CovariantJet.ccTensorToHs g 0 (((2 : ℕ) : ℝ) + 2) (scalarCc g (φ i)))
  let P : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((2 : ℕ) : ℝ) + 2)) →L[ℝ]
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2)) :=
    ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
    tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((1 : ℕ) : ℝ) + 2 ≤ ((2 : ℕ) : ℝ) + 2))
  have hP : P f₄ = f₀ := by
    apply PiLp.ext
    intro i
    exact tensorHsInclusion_ccTensorToHs g 0
      (by norm_num : ((1 : ℕ) : ℝ) + 2 ≤ ((2 : ℕ) : ℝ) + 2) (scalarCc g (φ i))
  have hf₀ : f₀ = WithLp.toLp 2 (fun i =>
      TensorHilbert.CovariantJet.ccTensorToHs g 0 (((1 : ℕ) : ℝ) + 2) (scalarCc g (φ i))) := rfl
  clear_value f₀ f₄
  let J : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2)) →L[ℝ]
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) :=
    ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
    tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2))
  let K : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2)) →L[ℝ]
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ)) :=
    ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
    tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((1 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + 2))
  let C : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ)) →L[ℝ]
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 1) :=
    ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
    tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ)))
  have hslope (x : AddCircle (1 : ℝ)) :
      WithLp.toLp 2 (fun i : ι => scalarH1ToContinuous g
        (tensorHsCongrL g 0 0 (by norm_num : ((1 : ℕ) : ℝ) = 1)
          (AddCircle.parameterDerivativeHsPi g 1 (J f₀) i)) x) =
      (show EuclideanSpace ℝ ι from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ ι) F₀ x (AddCircle.parameterTangent x)) := by
    rw [hf₀]
    apply PiLp.ext
    intro i
    exact (graph_initial_derivative_eval g φ i x).trans
      (by rw [hφ]; exact mfderiv_coordinate_apply F₀ i x _)
  have hg₄ (x : AddCircle (1 : ℝ)) : AddCircle.metricCoefficient g x =
      1 + ‖WithLp.toLp 2 (fun i : ι => scalarH1ToContinuous g
        (tensorHsCongrL g 0 0 (by norm_num : ((1 : ℕ) : ℝ) = 1)
          (AddCircle.parameterDerivativeHsPi g 1 (J (P f₄)) i)) x)‖ ^ 2 := by
    rw [hP, hslope, hgraphMetric]
    exact congrArg (fun a => a x) (AddCircle.metricCoefficient_graphMetric F₀)
  obtain ⟨T, hT, u, force, FH, W, hu, htrace, hFH, hW, hWlow, hWfield,
      hinit, hperiod, hC2, hpdeTime⟩ :=
    exists_graphical_curve_shortening_with_continuous_h3_representative_of_metric_coefficient
      g f₄ hg₄
  let f := fun t (x : ℝ) => scalarH1PiToContinuous g (C (K (P f₄) + u.toFun t))
    (x : AddCircle (1 : ℝ))
  change (∀ x : ℝ, f 0 x = scalarH1PiToContinuous g (C (K (P f₄)))
      (x : AddCircle (1 : ℝ))) at hinit
  change (∀ t, Function.Periodic (f t) 1) at hperiod
  change (∀ t ∈ Icc 0 T, ContDiff ℝ 2 (f t)) at hC2
  change (∀ᵐ t ∂timeMeasure T, ∀ x : ℝ, HasDerivAt (fun s => f s x)
      (graphDiffusionCoefficient (WithLp.toLp 2 (deriv (f t) x)) •
        deriv (deriv (f t)) x) t) at hpdeTime
  have hpde : ∀ᵐ t ∂timeMeasure T, ContDiff ℝ 2 (f t) ∧ ∀ x,
      HasDerivAt (fun s => f s x)
        (graphDiffusionCoefficient (WithLp.toLp 2 (deriv (f t) x)) •
          deriv (deriv (f t)) x) t := by
    filter_upwards [hpdeTime, ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht htmem
    exact ⟨hC2 t htmem, ht⟩
  have hjets := graphical_rhs_continuousOn_of_circle_h3_representative
    g (P f₄) u.toFun W hW hWlow
  refine ⟨T, hT, f, ?_, hperiod, ?_, ?_, hC2, hjets, hpde⟩
  · intro x
    have hi : f 0 x = scalarH1PiToContinuous g (C (K (P f₄))) (x : AddCircle (1 : ℝ)) :=
      hinit x
    rw [hi, hP, hf₀]
    funext i
    change scalarH1ToContinuous g
      (tensorHsInclusion (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ))
        (tensorHsInclusion (by norm_num : ((1 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + 2)
          (TensorHilbert.CovariantJet.ccTensorToHs g 0 (((1 : ℕ) : ℝ) + 2) (scalarCc g (φ i))))) _ = _
    rw [tensorHsInclusion_ccTensorToHs, tensorHsInclusion_ccTensorToHs,
      scalarH1ToContinuous_apply_ccTensorToHs, scalar0_scalarCc]
    exact congrFun (hφ i) _
  · have hstate : ContinuousOn
        (fun t : ℝ => scalarH1PiToContinuous g (C (K (P f₄) + u.toFun t))) (Icc 0 T) :=
      ((scalarH1PiToContinuous g).comp C).continuous.comp_continuousOn
      ((continuousOn_const (c := K (P f₄))).add u.continuousOn_toFun)
    exact (hstate.comp continuousOn_fst Set.mapsTo_fst_prod).eval
      ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_snd).continuousOn
  · intro x
    let L : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ)) →L[ℝ] (ι → ℝ) :=
      (ContinuousMap.evalCLM ℝ (x : AddCircle (1 : ℝ))).comp
      ((scalarH1PiToContinuous g).comp C)
    exact integral_eq_of_timeH1_ae_derivative hT u L (K (P f₄)) _
      (hpde.mono fun t ht => ht.2 x)

private theorem deriv_toLp
    {ι : Type*} [Finite ι] (f : ℝ → ι → ℝ) :
    deriv (fun x => (WithLp.toLp 2 (f x) : EuclideanSpace ℝ ι)) =
      fun x => WithLp.toLp 2 (deriv f x) := by
  let := Fintype.ofFinite ι
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm
  funext x
  change (fderiv ℝ (e ∘ f) x) 1 = e ((fderiv ℝ f x) 1)
  rw [e.comp_fderiv]
  rfl

private theorem hasDerivAt_graphical_curve_shortening_toLp
    {ι : Type*} [Fintype ι] (f : ℝ → ℝ → ι → ℝ) {t : ℝ}
    (hf : ContDiff ℝ 2 (f t))
    (ht : ∀ x, HasDerivAt (fun s => f s x)
      (graphDiffusionCoefficient (WithLp.toLp 2 (deriv (f t) x)) •
        deriv (deriv (f t)) x) t) :
    let F : ℝ → ℝ → EuclideanSpace ℝ ι := fun s x => WithLp.toLp 2 (f s x)
    ContDiff ℝ 2 (F t) ∧ ∀ x,
      HasDerivAt (fun s => F s x)
        (graphDiffusionCoefficient (deriv (F t) x) •
          deriv (deriv (F t)) x) t := by
  intro F
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm
  have hfirst : deriv (F t) = fun x => WithLp.toLp 2 (deriv (f t) x) :=
    deriv_toLp (f t)
  have hsecond : deriv (deriv (F t)) =
      fun x => WithLp.toLp 2 (deriv (deriv (f t)) x) := by
    rw [hfirst]
    exact deriv_toLp (deriv (f t))
  refine ⟨e.contDiff.comp hf, ?_⟩
  intro x
  rw [hsecond, hfirst]
  have h := (PiLp.hasFDerivAt_toLp 2 (f t x)).comp_hasDerivAt t (ht x)
  convert h using 1 <;> rfl

private theorem exists_graphical_curve_shortening_integral_with_continuous_derivatives
    {ι : Type*} [Fintype ι]
    (F₀ : C^∞⟮𝓘(ℝ, ℝ), AddCircle (1 : ℝ); 𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι⟯) :
    ∃ T : ℝ, 0 < T ∧ ∃ F : ℝ → ℝ → EuclideanSpace ℝ ι,
      (∀ x, F 0 x = F₀ (x : AddCircle (1 : ℝ))) ∧
      (∀ t, Function.Periodic (F t) 1) ∧
      ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ univ) ∧
      (∀ x t, t ∈ Icc 0 T →
        IntervalIntegrable (fun s =>
          graphDiffusionCoefficient (deriv (F s) x) • deriv (deriv (F s)) x) volume 0 t ∧
        F t x = F₀ (x : AddCircle (1 : ℝ)) + ∫ s in 0..t,
          graphDiffusionCoefficient (deriv (F s) x) • deriv (deriv (F s)) x) ∧
      (∀ t ∈ Icc 0 T, ContDiff ℝ 2 (F t)) ∧
      (ContinuousOn (fun p : ℝ × ℝ => deriv (F p.1) p.2) (Icc 0 T ×ˢ univ) ∧
        ContinuousOn (fun p : ℝ × ℝ => deriv (deriv (F p.1)) p.2) (Icc 0 T ×ˢ univ) ∧
        ContinuousOn (fun p : ℝ × ℝ =>
          graphDiffusionCoefficient (deriv (F p.1) p.2) •
            deriv (deriv (F p.1)) p.2) (Icc 0 T ×ˢ univ)) ∧
      ∀ᵐ t ∂timeMeasure T, ContDiff ℝ 2 (F t) ∧ ∀ x,
        HasDerivAt (fun s => F s x)
          (graphDiffusionCoefficient (deriv (F t) x) • deriv (deriv (F t)) x) t := by
  obtain ⟨T, hT, f, hinit, hperiod, hcont, hint, hC2, hjets, hpde⟩ :=
    exists_graphical_curve_shortening_coordinates F₀
  let F : ℝ → ℝ → EuclideanSpace ℝ ι := fun t x => WithLp.toLp 2 (f t x)
  have hfirst (t : ℝ) : deriv (F t) = fun x => WithLp.toLp 2 (deriv (f t) x) :=
    deriv_toLp (f t)
  have hsecond (t : ℝ) : deriv (deriv (F t)) =
      fun x => WithLp.toLp 2 (deriv (deriv (f t)) x) := by
    rw [hfirst]
    exact deriv_toLp (deriv (f t))
  refine ⟨T, hT, F, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    change WithLp.toLp 2 (f 0 x) = F₀ (x : AddCircle (1 : ℝ))
    rw [hinit]
  · intro t x
    change WithLp.toLp 2 (f t (x + 1)) = WithLp.toLp 2 (f t x)
    rw [hperiod t x]
  · exact (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).comp_continuousOn hcont
  · intro x t ht
    let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm.toContinuousLinearMap
    let q := fun s => graphDiffusionCoefficient (WithLp.toLp 2 (deriv (f s) x)) •
      deriv (deriv (f s)) x
    have hrhs : (fun s => graphDiffusionCoefficient (deriv (F s) x) •
        deriv (deriv (F s)) x) = fun s => L (q s) := by
      funext s
      rw [hsecond, hfirst]
      rfl
    obtain ⟨hi, heq⟩ := hint x t ht
    rw [hrhs]
    refine ⟨⟨L.integrable_comp hi.1, L.integrable_comp hi.2⟩, ?_⟩
    rw [L.intervalIntegral_comp_comm hi]
    change L (f t x) = F₀ (x : AddCircle (1 : ℝ)) + L (∫ s in 0..t, q s)
    rw [heq, map_add, hinit]
    rfl
  · intro t ht
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm.contDiff.comp (hC2 t ht)
  · let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm
    refine ⟨?_, ?_, ?_⟩
    · apply (e.continuous.comp_continuousOn hjets.1).congr
      intro p hp
      exact congrFun (hfirst p.1) p.2
    · apply (e.continuous.comp_continuousOn hjets.2.1).congr
      intro p hp
      exact congrFun (hsecond p.1) p.2
    · apply (e.continuous.comp_continuousOn hjets.2.2).congr
      intro p hp
      dsimp only [Function.comp_apply]
      rw [hsecond, hfirst]
      rfl
  · filter_upwards [hpde] with t ht
    exact hasDerivAt_graphical_curve_shortening_toLp f ht.1 ht.2

theorem exists_graphical_curve_shortening_classical_of_smooth
    {ι : Type*} [Fintype ι]
    (F₀ : C^∞⟮𝓘(ℝ, ℝ), AddCircle (1 : ℝ); 𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι⟯) :
    ∃ T : ℝ, 0 < T ∧ ∃ F : ℝ → ℝ → EuclideanSpace ℝ ι,
      (∀ x, F 0 x = F₀ (x : AddCircle (1 : ℝ))) ∧
      (∀ t, Function.Periodic (F t) 1) ∧
      ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ univ) ∧
      (∀ x t, t ∈ Icc 0 T →
        IntervalIntegrable (fun s =>
          graphDiffusionCoefficient (deriv (F s) x) • deriv (deriv (F s)) x) volume 0 t ∧
        F t x = F₀ (x : AddCircle (1 : ℝ)) + ∫ s in 0..t,
          graphDiffusionCoefficient (deriv (F s) x) • deriv (deriv (F s)) x) ∧
      (∀ t ∈ Icc 0 T, ContDiff ℝ 2 (F t)) ∧
      (ContinuousOn (fun p : ℝ × ℝ => deriv (F p.1) p.2) (Icc 0 T ×ˢ univ) ∧
        ContinuousOn (fun p : ℝ × ℝ => deriv (deriv (F p.1)) p.2) (Icc 0 T ×ˢ univ) ∧
        ContinuousOn (fun p : ℝ × ℝ =>
          graphDiffusionCoefficient (deriv (F p.1) p.2) •
            deriv (deriv (F p.1)) p.2) (Icc 0 T ×ˢ univ)) ∧
      (∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun s => F s x)
        (graphDiffusionCoefficient (deriv (F t) x) • deriv (deriv (F t)) x) (Icc 0 T) t) ∧
      ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s => F s x)
        (graphDiffusionCoefficient (deriv (F t) x) • deriv (deriv (F t)) x) t := by
  obtain ⟨T, hT, F, hinit, hperiod, hcont, hint, hC2, hjets, _⟩ :=
    exists_graphical_curve_shortening_integral_with_continuous_derivatives F₀
  have hwithin :=
    hasDerivWithinAt_of_joint_integral_equation F
      (fun t x => graphDiffusionCoefficient (deriv (F t) x) • deriv (deriv (F t)) x)
      (fun x => F₀ (x : AddCircle (1 : ℝ))) hinit hjets.2.2 hint
  refine ⟨T, hT, F, hinit, hperiod, hcont, hint, hC2, hjets, hwithin, ?_⟩
  intro t ht x
  exact (hwithin t ⟨ht.1.le, ht.2.le⟩ x).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

theorem exists_unique_graphical_curve_shortening_classical_of_smooth
    {ι : Type*} [Fintype ι]
    (F₀ : C^∞⟮𝓘(ℝ, ℝ), AddCircle (1 : ℝ); 𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι⟯) :
    ∃ T : ℝ, 0 < T ∧ ∃ F : ℝ → ℝ → EuclideanSpace ℝ ι,
      (∀ x, F 0 x = F₀ (x : AddCircle (1 : ℝ))) ∧
      (∀ t, Function.Periodic (F t) 1) ∧
      ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ univ) ∧
      (∀ x t, t ∈ Icc 0 T →
        IntervalIntegrable (fun s =>
          graphDiffusionCoefficient (deriv (F s) x) • deriv (deriv (F s)) x) volume 0 t ∧
        F t x = F₀ (x : AddCircle (1 : ℝ)) + ∫ s in 0..t,
          graphDiffusionCoefficient (deriv (F s) x) • deriv (deriv (F s)) x) ∧
      (∀ t ∈ Icc 0 T, ContDiff ℝ 2 (F t)) ∧
      (ContinuousOn (fun p : ℝ × ℝ => deriv (F p.1) p.2) (Icc 0 T ×ˢ univ) ∧
        ContinuousOn (fun p : ℝ × ℝ => deriv (deriv (F p.1)) p.2) (Icc 0 T ×ˢ univ) ∧
        ContinuousOn (fun p : ℝ × ℝ =>
          graphDiffusionCoefficient (deriv (F p.1) p.2) •
            deriv (deriv (F p.1)) p.2) (Icc 0 T ×ˢ univ)) ∧
      (∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun s => F s x)
        (graphDiffusionCoefficient (deriv (F t) x) • deriv (deriv (F t)) x) (Icc 0 T) t) ∧
      (∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s => F s x)
        (graphDiffusionCoefficient (deriv (F t) x) • deriv (deriv (F t)) x) t) ∧
      ∀ G : ℝ → ℝ → EuclideanSpace ℝ ι,
        (∀ t ∈ Icc 0 T, Function.Periodic (G t) 1) →
        ContinuousOn (Function.uncurry G) (Icc 0 T ×ˢ Icc 0 1) →
        (∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (G t)) →
        ContinuousOn (fun p : ℝ × ℝ => deriv (deriv (G p.1)) p.2) (Icc 0 T ×ˢ Icc 0 1) →
        (∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s => G s x)
          (graphDiffusionCoefficient (deriv (G t) x) • deriv (deriv (G t)) x) t) →
        (∀ x, G 0 x = F₀ (x : AddCircle (1 : ℝ))) →
        ∀ t ∈ Icc 0 T, ∀ x, G t x = F t x := by
  obtain ⟨T, hT, F, hinit, hperiod, hcont, hint, hC2, hjets, hwithin, hpde⟩ :=
    exists_graphical_curve_shortening_classical_of_smooth F₀
  refine ⟨T, hT, F, hinit, hperiod, hcont, hint, hC2, hjets, hwithin, hpde, ?_⟩
  intro G hGper hGcont hGspace hGsecond hGpde hGinit
  have hsame := graphical_curve_shortening_unique F G hT.le
    (fun t _ => hperiod t) hGper
    (hcont.mono (prod_mono Subset.rfl (subset_univ _))) hGcont
    (fun t ht => hC2 t ⟨ht.1.le, ht.2.le⟩) hGspace hpde hGpde
    (hjets.1.mono (prod_mono Subset.rfl (subset_univ _))) hGsecond
    (fun x => (hinit x).trans (hGinit x).symm)
  exact fun t ht x => (hsame t ht x).symm

theorem exists_graphical_curve_shortening_integral_with_contDiff_two_slices_of_smooth
    {ι : Type*} [Fintype ι]
    (F₀ : C^∞⟮𝓘(ℝ, ℝ), AddCircle (1 : ℝ); 𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι⟯) :
    ∃ T : ℝ, 0 < T ∧ ∃ F : ℝ → ℝ → EuclideanSpace ℝ ι,
      (∀ x, F 0 x = F₀ (x : AddCircle (1 : ℝ))) ∧
      (∀ t, Function.Periodic (F t) 1) ∧
      ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ univ) ∧
      (∀ x t, t ∈ Icc 0 T →
        IntervalIntegrable (fun s =>
          graphDiffusionCoefficient (deriv (F s) x) • deriv (deriv (F s)) x) volume 0 t ∧
        F t x = F₀ (x : AddCircle (1 : ℝ)) + ∫ s in 0..t,
          graphDiffusionCoefficient (deriv (F s) x) • deriv (deriv (F s)) x) ∧
      (∀ t ∈ Icc 0 T, ContDiff ℝ 2 (F t)) ∧
      ∀ᵐ t ∂timeMeasure T, ContDiff ℝ 2 (F t) ∧ ∀ x,
        HasDerivAt (fun s => F s x)
          (graphDiffusionCoefficient (deriv (F t) x) • deriv (deriv (F t)) x) t := by
  obtain ⟨T, hT, F, hinit, hperiod, hcont, hint, hC2, _, _, hpde⟩ :=
    exists_graphical_curve_shortening_classical_of_smooth F₀
  refine ⟨T, hT, F, hinit, hperiod, hcont, hint, hC2, ?_⟩
  have hmem : ∀ᵐ t ∂timeMeasure T, t ∈ Ioo 0 T := by
    unfold timeMeasure
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hmem] with t ht
  exact ⟨hC2 t ⟨ht.1.le, ht.2.le⟩, hpde t ht⟩

theorem exists_graphical_curve_shortening_integral_of_smooth
    {ι : Type*} [Fintype ι]
    (F₀ : C^∞⟮𝓘(ℝ, ℝ), AddCircle (1 : ℝ); 𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι⟯) :
    ∃ T : ℝ, 0 < T ∧ ∃ F : ℝ → ℝ → EuclideanSpace ℝ ι,
      (∀ x, F 0 x = F₀ (x : AddCircle (1 : ℝ))) ∧
      (∀ t, Function.Periodic (F t) 1) ∧
      ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ univ) ∧
      (∀ x t, t ∈ Icc 0 T →
        IntervalIntegrable (fun s =>
          graphDiffusionCoefficient (deriv (F s) x) • deriv (deriv (F s)) x) volume 0 t ∧
        F t x = F₀ (x : AddCircle (1 : ℝ)) + ∫ s in 0..t,
          graphDiffusionCoefficient (deriv (F s) x) • deriv (deriv (F s)) x) ∧
      ∀ᵐ t ∂timeMeasure T, ContDiff ℝ 2 (F t) ∧ ∀ x,
        HasDerivAt (fun s => F s x)
          (graphDiffusionCoefficient (deriv (F t) x) • deriv (deriv (F t)) x) t := by
  obtain ⟨T, hT, F, hinit, hperiod, hcont, hint, _, hpde⟩ :=
    exists_graphical_curve_shortening_integral_with_contDiff_two_slices_of_smooth F₀
  exact ⟨T, hT, F, hinit, hperiod, hcont, hint, hpde⟩

theorem exists_graphical_curve_shortening_ae_of_smooth
    {ι : Type*} [Fintype ι]
    (F₀ : C^∞⟮𝓘(ℝ, ℝ), AddCircle (1 : ℝ); 𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι⟯) :
    ∃ T : ℝ, 0 < T ∧ ∃ F : ℝ → ℝ → EuclideanSpace ℝ ι,
      (∀ x, F 0 x = F₀ (x : AddCircle (1 : ℝ))) ∧
      (∀ t, Function.Periodic (F t) 1) ∧
      (∀ x, ContinuousOn (fun t => F t x) (Icc 0 T)) ∧
      ∀ᵐ t ∂timeMeasure T, ContDiff ℝ 2 (F t) ∧ ∀ x,
        HasDerivAt (fun s => F s x)
          (graphDiffusionCoefficient (deriv (F t) x) • deriv (deriv (F t)) x) t := by
  obtain ⟨T, hT, F, hinit, hperiod, hcont, _, hpde⟩ :=
    exists_graphical_curve_shortening_integral_of_smooth F₀
  refine ⟨T, hT, F, hinit, hperiod, ?_, hpde⟩
  intro x
  exact hcont.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun _ ht => ⟨ht, mem_univ _⟩)

end DifferentialGeometry.Analysis.Parabolic
