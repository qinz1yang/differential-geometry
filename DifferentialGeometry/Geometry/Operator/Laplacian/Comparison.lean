import DifferentialGeometry.Geometry.Operator.Gradient.Regularity
import DifferentialGeometry.Geometry.Operator.Laplacian.Minimum
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison

set_option autoImplicit false

open Filter
open scoped Manifold ContDiff Topology

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem laplacian_le_of_metric_le_of_hessian_le_of_connectionDifference_le
    [I.Boundaryless] [T2Space M]
    (g₀ g₁ : SmoothRiemannianMetric I M)
    {rho : M → ℝ} {U : Set M} {x : M} {Lambda Chess Cd : ℝ}
    (hU : IsOpen U) (hx : x ∈ U)
    (hrho : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ rho U)
    (hChess : 0 ≤ Chess) (hCd : 0 ≤ Cd)
    (hcomp : ∀ v : TangentSpace I x,
      g₀.inner x v v ≤ Lambda * g₁.inner x v v)
    (hgrad : g₀.inner x (gradientFun (I := I) g₀ rho x)
      (gradientFun (I := I) g₀ rho x) ≤ 1)
    (hhess : ∀ v : TangentSpace I x,
      hessFun (I := I) g₀ rho x v v ≤ Chess * g₀.inner x v v)
    (hconn : ∀ u w : TangentSpace I x,
      Real.sqrt (g₀.inner x
          (CovariantDerivative.difference (LeviCivita (I := I) g₁)
            (LeviCivita (I := I) g₀) x u w)
          (CovariantDerivative.difference (LeviCivita (I := I) g₁)
            (LeviCivita (I := I) g₀) x u w)) ≤
        Cd * Real.sqrt (g₀.inner x u u) * Real.sqrt (g₀.inner x w w)) :
    laplacian (I := I) (LeviCivita (I := I) g₁) g₁ rho x ≤
      (Module.finrank ℝ E : ℝ) * ((Chess + Cd) * Lambda) := by
  classical
  obtain ⟨basis, hON⟩ := exists_orthonormal_basis (I := I) g₁ x
  have hinv : MetricInverseInBasis (I := I) g₁ x basis
      (identityInvMetric
        (Idx := Fin (Module.finrank Real (TangentSpace I x)))) :=
    metricInverseInBasis_of_orthonormal (I := I) g₁ basis hON
  have hlap :
      laplacian (I := I) (LeviCivita (I := I) g₁) g₁ rho x =
        ∑ i : Fin (Module.finrank Real (TangentSpace I x)),
          hessFun (I := I) g₁ rho x (basis i) (basis i) := by
    rw [lap_eq_hess_on (I := I) g₁ hU hrho hx,
      metricTracePair0SAt_eq_sum_basis (I := I) g₁ basis
        (identityInvMetric
          (Idx := Fin (Module.finrank Real (TangentSpace I x))))
        hinv (hessTensorAt (I := I) g₁ rho x)]
    simp only [hessTensorAt_apply, identityInvMetric, diagonalInvMetric]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Ne.symm hji]
    · simp
  rw [hlap]
  have hsqrtgrad :
      Real.sqrt (g₀.inner x (gradientFun (I := I) g₀ rho x)
        (gradientFun (I := I) g₀ rho x)) ≤ 1 := by
    have h := Real.sqrt_le_sqrt hgrad
    rwa [Real.sqrt_one] at h
  have hdiag : ∀ i : Fin (Module.finrank Real (TangentSpace I x)),
      hessFun (I := I) g₁ rho x (basis i) (basis i) ≤ (Chess + Cd) * Lambda := by
    intro i
    let e : TangentSpace I x := basis i
    let Dv : TangentSpace I x :=
      (CovariantDerivative.difference (LeviCivita (I := I) g₁)
        (LeviCivita (I := I) g₀) x e) e
    have hone : g₁.inner x e e = 1 := by simpa [e] using hON i i
    have he0 : 0 ≤ g₀.inner x e e :=
      DifferentialGeometry.metric_inner_self_nonneg
        (I := I) (M := M) g₀ x e
    have he_le : g₀.inner x e e ≤ Lambda := by
      have h := hcomp e
      rw [hone, mul_one] at h
      exact h
    have hD : Real.sqrt (g₀.inner x Dv Dv) ≤ Cd * g₀.inner x e e := by
      have h := hconn e e
      calc
        Real.sqrt (g₀.inner x Dv Dv) ≤
            Cd * Real.sqrt (g₀.inner x e e) * Real.sqrt (g₀.inner x e e) := h
        _ = Cd * g₀.inner x e e := by
          rw [mul_assoc, ← pow_two, Real.sq_sqrt he0]
    have hdf : |mvfderiv (I := I) rho x Dv| ≤ Cd * g₀.inner x e e := by
      rw [← inner_gradientFun (I := I) g₀ rho x Dv]
      calc
        |g₀.inner x (gradientFun (I := I) g₀ rho x) Dv| ≤
            Real.sqrt (g₀.inner x (gradientFun (I := I) g₀ rho x)
              (gradientFun (I := I) g₀ rho x)) *
              Real.sqrt (g₀.inner x Dv Dv) :=
          DifferentialGeometry.SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic
            (I := I) (M := M) g₀ x _ _
        _ ≤ 1 * (Cd * g₀.inner x e e) :=
          mul_le_mul hsqrtgrad hD (Real.sqrt_nonneg _) zero_le_one
        _ = Cd * g₀.inner x e e := one_mul _
    have hdiff := hessFun_sub_eq_neg_mvfderiv_connectionDifference
      (I := I) g₁ g₀ hU hrho hx e e
    change hessFun (I := I) g₁ rho x e e - hessFun (I := I) g₀ rho x e e =
      -mvfderiv (I := I) rho x Dv at hdiff
    have hh0 : hessFun (I := I) g₀ rho x e e ≤ Chess * Lambda :=
      (hhess e).trans (mul_le_mul_of_nonneg_left he_le hChess)
    have hcdlam : Cd * g₀.inner x e e ≤ Cd * Lambda :=
      mul_le_mul_of_nonneg_left he_le hCd
    change hessFun (I := I) g₁ rho x e e ≤ (Chess + Cd) * Lambda
    have habs := neg_le_abs (mvfderiv (I := I) rho x Dv)
    nlinarith [hdiff, hh0, hdf, hcdlam, habs]
  calc
    ∑ i : Fin (Module.finrank Real (TangentSpace I x)),
        hessFun (I := I) g₁ rho x (basis i) (basis i) ≤
      ∑ _i : Fin (Module.finrank Real (TangentSpace I x)),
        ((Chess + Cd) * Lambda) := Finset.sum_le_sum fun i _ => hdiag i
    _ = (Module.finrank Real E : Real) * ((Chess + Cd) * Lambda) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [show Module.finrank Real (TangentSpace I x) =
        Module.finrank Real E by rfl]


theorem laplacian_le_of_isLocalMin_sub
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : SmoothRiemannianMetric I M)
    (hcov : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I) cov g)
    {f h : M → ℝ} {x : M} (hx : I.IsInteriorPoint x)
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x)
    (hh : ContMDiffAt I 𝓘(ℝ, ℝ) 2 h x)
    (hmin : IsLocalMin (fun y => f y - h y) x) :
    laplacian (I := I) cov g h x ≤ laplacian (I := I) cov g f x := by
  have hfd : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) f y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by decide)).mp hf).mono
      fun _ hy => hy.mdifferentiableAt (by norm_num)
  have hhd : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) h y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by decide)).mp hh).mono
      fun _ hy => hy.mdifferentiableAt (by norm_num)
  have hgradf := (gradientFun_contMDiffAt_one g hf).mdifferentiableAt (by norm_num)
  have hgradh := (gradientFun_contMDiffAt_one g hh).mdifferentiableAt (by norm_num)
  have hgradsub := (gradientFun_contMDiffAt_one g (hf.sub hh)).mdifferentiableAt (by norm_num)
  have hnonneg := laplacian_nonneg_of_isLocalMin
    cov g hcov hmin hx ((hf.sub hh).mdifferentiableAt (by norm_num))
      ((hfd.and hhd).mono fun _ hy => hy.1.sub hy.2) hgradsub
  rw [laplacian_sub_at cov g hfd hhd hgradf hgradh] at hnonneg
  exact sub_nonneg.mp hnonneg

end DifferentialGeometry.Geometry.Operator
