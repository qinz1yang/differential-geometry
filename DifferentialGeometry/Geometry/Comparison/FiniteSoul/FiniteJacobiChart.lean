module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli
public import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.SectionalPlane
public import DifferentialGeometry.Analysis.Calculus.Variation.JacobiEquation

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Geometry.FiniteSoul

open DifferentialGeometry.MetricKoszul (raisedKoszulOp)
open DifferentialGeometry.Analysis (coefficientRm04)
open DifferentialGeometry.Geometry.Connection (connectionFormCurvature)

section Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem hasDerivAt_pairing_of_parallel {b : E → E →L[ℝ] E →L[ℝ] ℝ}
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {x Z W : ℝ → E} {h : ℝ} {u z₁ : E}
    (hb : DifferentiableAt ℝ b (x h))
    (hcompat : ∀ w p q : E, fderiv ℝ b (x h) w p q = b (x h) (Γ (x h) w p) q + b (x h) p (Γ (x h) w q))
    (hx : HasDerivAt x u h) (hZ : HasDerivAt Z z₁ h) (hW : HasDerivAt W (-(Γ (x h) u (W h))) h) :
    HasDerivAt (fun τ => b (x τ) (Z τ) (W τ)) (b (x h) (z₁ + Γ (x h) u (Z h)) (W h)) h := by
  exact _root_.Jacobi.hasDerivAt_pairing_of_parallel hb hcompat hx hZ hW

theorem hasDerivAt_chart_jacobi_of_geodesic_family {Γ : E → E →L[ℝ] E →L[ℝ] E}
    {Y V : ℝ × ℝ → E} {t₀ h₀ : ℝ} (hY : ContDiffAt ℝ 2 Y (t₀, h₀)) (hV : ContDiffAt ℝ 2 V (t₀, h₀))
    (hΓ : DifferentiableAt ℝ Γ (Y (t₀, h₀)))
    (hsym : ∀ᶠ y in 𝓝 (Y (t₀, h₀)), ∀ u v : E, Γ y u v = Γ y v u)
    (hgY : ∀ᶠ z in 𝓝 (t₀, h₀), HasDerivAt (fun s => Y (z.1, s)) (V z) z.2)
    (hgV : ∀ᶠ z in 𝓝 (t₀, h₀), HasDerivAt (fun s => V (z.1, s)) (-(Γ (Y z) (V z) (V z))) z.2) :
    HasDerivAt (fun s => fderiv ℝ Y (t₀, s) ((1 : ℝ), (0 : ℝ)))
        (fderiv ℝ V (t₀, h₀) ((1 : ℝ), (0 : ℝ))) h₀ ∧
      HasDerivAt (fun s => fderiv ℝ V (t₀, s) ((1 : ℝ), (0 : ℝ)))
        (-(fderiv ℝ Γ (Y (t₀, h₀)) (fderiv ℝ Y (t₀, h₀) ((1 : ℝ), (0 : ℝ))) (V (t₀, h₀))
            (V (t₀, h₀))) -
          (2 : ℝ) • Γ (Y (t₀, h₀)) (fderiv ℝ V (t₀, h₀) ((1 : ℝ), (0 : ℝ))) (V (t₀, h₀))) h₀ := by
  exact _root_.Jacobi.hasDerivAt_equation_of_geodesic_family hY hV hΓ hsym hgY hgV

end Algebra

section Koszul

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

local instance continuousDualEquiv : DifferentialGeometry.ContinuousDualEquiv E :=
  IsCoercive.continuousDualEquivOfFiniteDimensional

local instance bilinNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance bilinNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

theorem koszul_christoffel_data {b : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E} (hb : ContDiffAt ℝ 2 b x)
    (hsymm : ∀ᶠ y in 𝓝 x, ∀ u v : E, b y u v = b y v u) (hco : IsCoercive (b x)) :
    (∀ᶠ y in 𝓝 x, ∀ u v : E, raisedKoszulOp (b y) (fderiv ℝ b y) u v =
        raisedKoszulOp (b y) (fderiv ℝ b y) v u) ∧
      DifferentiableAt ℝ (fun y => (raisedKoszulOp (b y) (fderiv ℝ b y) : E →L[ℝ] E →L[ℝ] E)) x ∧
      ∀ w p q : E, fderiv ℝ b x w p q =
        b x (raisedKoszulOp (b x) (fderiv ℝ b x) w p) q +
          b x p (raisedKoszulOp (b x) (fderiv ℝ b x) w q) := by
  have hbd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ b y :=
    (hb.eventually (by simp)).mono fun y hy => hy.differentiableAt (by simp)
  refine ⟨?_, DifferentialGeometry.Analysis.differentiableAt_raisedKoszulOp hb hco, ?_⟩
  · filter_upwards [DifferentialGeometry.Analysis.eventually_fderiv_symm hbd hsymm] with y hy u v
    exact DifferentialGeometry.Analysis.raisedKoszulOp_symm (b y) hy u v
  · exact (DifferentialGeometry.Analysis.eventually_metric_compat_raisedKoszulOp
      (hb.of_le (by norm_num)) hsymm hco).self_of_nhds

private theorem hasDerivAt_jacobi_pairing {b : E → E →L[ℝ] E →L[ℝ] ℝ} {x U J K W : ℝ → E} {h : ℝ}
    (hb : ContDiffAt ℝ 2 b (x h)) (hsymm : ∀ᶠ y in 𝓝 (x h), ∀ u v : E, b y u v = b y v u)
    (hco : IsCoercive (b (x h))) (hx : HasDerivAt x (U h) h)
    (hU : HasDerivAt U (-(raisedKoszulOp (b (x h)) (fderiv ℝ b (x h)) (U h) (U h))) h)
    (hJ : HasDerivAt J (K h) h)
    (hK : HasDerivAt K
      (-(fderiv ℝ (fun y => (raisedKoszulOp (b y) (fderiv ℝ b y) : E →L[ℝ] E →L[ℝ] E)) (x h) (J h)
          (U h) (U h)) -
        (2 : ℝ) • raisedKoszulOp (b (x h)) (fderiv ℝ b (x h)) (K h) (U h)) h)
    (hW : HasDerivAt W (-(raisedKoszulOp (b (x h)) (fderiv ℝ b (x h)) (U h) (W h))) h) :
    HasDerivAt (fun τ => b (x τ) (J τ) (W τ))
        (b (x h) (K h + raisedKoszulOp (b (x h)) (fderiv ℝ b (x h)) (U h) (J h)) (W h)) h ∧
      HasDerivAt
        (fun τ => b (x τ) (K τ + raisedKoszulOp (b (x τ)) (fderiv ℝ b (x τ)) (U τ) (J τ)) (W τ))
        (-(coefficientRm04 b (x h) (J h) (U h) (U h) (W h))) h := by
  obtain ⟨hΓsym, hΓd, hcompat⟩ := koszul_christoffel_data hb hsymm hco
  have hbd : DifferentiableAt ℝ b (x h) := hb.differentiableAt (by simp)
  refine ⟨hasDerivAt_pairing_of_parallel
    (Γ := fun y => (raisedKoszulOp (b y) (fderiv ℝ b y) : E →L[ℝ] E →L[ℝ] E)) hbd hcompat hx hJ hW, ?_⟩
  have hcov := Jacobi.hasDerivAt_jacobi_covariant
    (Γ := fun y => (raisedKoszulOp (b y) (fderiv ℝ b y) : E →L[ℝ] E →L[ℝ] E)) hΓd hΓsym hx hU hJ hK
  have h2 := hasDerivAt_pairing_of_parallel
    (Γ := fun y => (raisedKoszulOp (b y) (fderiv ℝ b y) : E →L[ℝ] E →L[ℝ] E)) hbd hcompat hx hcov hW
  refine h2.congr_deriv ?_
  rw [sub_add_cancel, map_neg, neg_apply,
    DifferentialGeometry.Analysis.coefficientRm04_eq_connectionFormCurvature hb hsymm hco]

theorem coefficientRm04_first_bianchi {b : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E} (hb : ContDiffAt ℝ 2 b x)
    (hsymm : ∀ᶠ y in 𝓝 x, ∀ u v : E, b y u v = b y v u) (hco : IsCoercive (b x)) (X Y Z W : E) :
    coefficientRm04 b x X Y Z W + coefficientRm04 b x Y Z X W + coefficientRm04 b x Z X Y W = 0 := by
  obtain ⟨hΓsym, hΓd, -⟩ := koszul_christoffel_data hb hsymm hco
  have hcyc := Jacobi.connectionFormCurvature_cyclic hΓsym.self_of_nhds
    (Jacobi.fderiv_apply_symm_of_eventually_symm hΓd hΓsym) X Y Z
  rw [DifferentialGeometry.Analysis.coefficientRm04_eq_connectionFormCurvature hb hsymm hco,
    DifferentialGeometry.Analysis.coefficientRm04_eq_connectionFormCurvature hb hsymm hco,
    DifferentialGeometry.Analysis.coefficientRm04_eq_connectionFormCurvature hb hsymm hco,
    ← add_apply, ← map_add, ← add_apply, ← map_add, hcyc, map_zero, zero_apply]

theorem coefficientRm04_pair_symm {b : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E} (hb : ContDiffAt ℝ 2 b x)
    (hsymm : ∀ᶠ y in 𝓝 x, ∀ u v : E, b y u v = b y v u) (hco : IsCoercive (b x)) (X Y Z W : E) :
    coefficientRm04 b x X Y Z W = coefficientRm04 b x Z W X Y := by
  have hfirst := coefficientRm04_first_bianchi hb hsymm hco
  have hinput := DifferentialGeometry.Analysis.coefficientRm04_swap_left b x
  have houtput := DifferentialGeometry.Analysis.coefficientRm04_swap_right hb hsymm hco
  have hB0 := hfirst X Y Z W
  have hB1 := hfirst Y Z W X
  have hB2 := hfirst Y W Z X
  have hB3 := hfirst X Y W Z
  have hB4 := hfirst X Z W Y
  have hO1 := houtput Y Z X W
  have hO2 := houtput X Y Z W
  have hO3 := houtput X Z Y W
  have hO4 := houtput X W Y Z
  have hO5 := houtput Y W X Z
  have hO6 := houtput Z W X Y
  have hI1 := hinput X Z Y W
  have hI2 := hinput X W Y Z
  have hI3 := hinput X W Z Y
  have hI4 := hinput Y W Z X
  linarith

theorem coefficientRm04_jacobi_symm {b : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E} (hb : ContDiffAt ℝ 2 b x)
    (hsymm : ∀ᶠ y in 𝓝 x, ∀ u v : E, b y u v = b y v u) (hco : IsCoercive (b x)) (X u Y : E) :
    coefficientRm04 b x X u u Y = coefficientRm04 b x Y u u X := by
  rw [coefficientRm04_pair_symm hb hsymm hco X u u Y,
    DifferentialGeometry.Analysis.coefficientRm04_swap_left b x Y u X u,
    DifferentialGeometry.Analysis.coefficientRm04_swap_right hb hsymm hco Y u u X, neg_neg]

theorem hasDerivAt_jacobi_pairing_of_geodesic_family {b : E → E →L[ℝ] E →L[ℝ] ℝ}
    {Y V : ℝ × ℝ → E} {W : ℝ → E} {t₀ h₀ : ℝ}
    (hb : ContDiffAt ℝ 2 b (Y (t₀, h₀)))
    (hsymm : ∀ᶠ y in 𝓝 (Y (t₀, h₀)), ∀ u v : E, b y u v = b y v u) (hco : IsCoercive (b (Y (t₀, h₀))))
    (hY : ContDiffAt ℝ 2 Y (t₀, h₀)) (hV : ContDiffAt ℝ 2 V (t₀, h₀))
    (hgY : ∀ᶠ z in 𝓝 (t₀, h₀), HasDerivAt (fun s => Y (z.1, s)) (V z) z.2)
    (hgV : ∀ᶠ z in 𝓝 (t₀, h₀),
      HasDerivAt (fun s => V (z.1, s)) (-(raisedKoszulOp (b (Y z)) (fderiv ℝ b (Y z)) (V z) (V z))) z.2)
    (hW : HasDerivAt W
      (-(raisedKoszulOp (b (Y (t₀, h₀))) (fderiv ℝ b (Y (t₀, h₀))) (V (t₀, h₀)) (W h₀))) h₀) :
    HasDerivAt (fun s => b (Y (t₀, s)) (fderiv ℝ Y (t₀, s) ((1 : ℝ), (0 : ℝ))) (W s))
        (b (Y (t₀, h₀)) (fderiv ℝ V (t₀, h₀) ((1 : ℝ), (0 : ℝ)) +
          raisedKoszulOp (b (Y (t₀, h₀))) (fderiv ℝ b (Y (t₀, h₀))) (V (t₀, h₀))
            (fderiv ℝ Y (t₀, h₀) ((1 : ℝ), (0 : ℝ)))) (W h₀)) h₀ ∧
      HasDerivAt (fun s => b (Y (t₀, s)) (fderiv ℝ V (t₀, s) ((1 : ℝ), (0 : ℝ)) +
          raisedKoszulOp (b (Y (t₀, s))) (fderiv ℝ b (Y (t₀, s))) (V (t₀, s))
            (fderiv ℝ Y (t₀, s) ((1 : ℝ), (0 : ℝ)))) (W s))
        (-(coefficientRm04 b (Y (t₀, h₀)) (fderiv ℝ Y (t₀, h₀) ((1 : ℝ), (0 : ℝ))) (V (t₀, h₀))
          (V (t₀, h₀)) (W h₀))) h₀ := by
  obtain ⟨hΓsym, hΓd, -⟩ := koszul_christoffel_data hb hsymm hco
  obtain ⟨hJ, hK⟩ := hasDerivAt_chart_jacobi_of_geodesic_family
    (Γ := fun y => (raisedKoszulOp (b y) (fderiv ℝ b y) : E →L[ℝ] E →L[ℝ] E)) hY hV hΓd hΓsym hgY hgV
  exact hasDerivAt_jacobi_pairing (x := fun s => Y (t₀, s)) (U := fun s => V (t₀, s))
    (J := fun s => fderiv ℝ Y (t₀, s) ((1 : ℝ), (0 : ℝ)))
    (K := fun s => fderiv ℝ V (t₀, s) ((1 : ℝ), (0 : ℝ))) hb hsymm hco hgY.self_of_nhds
    hgV.self_of_nhds hJ hK hW

theorem coefficientRm04_jacobi_matrix_symm {b : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E}
    (hb : ContDiffAt ℝ 2 b x) (hsymm : ∀ᶠ y in 𝓝 x, ∀ u v : E, b y u v = b y v u)
    (hco : IsCoercive (b x)) {n : ℕ} (e : Fin n → E) (u : E) (i k : Fin n) :
    coefficientRm04 b x (e k) u u (e i) = coefficientRm04 b x (e i) u u (e k) :=
  coefficientRm04_jacobi_symm hb hsymm hco (e k) u (e i)

end Koszul

end DifferentialGeometry.Geometry.FiniteSoul
