module

public import DifferentialGeometry.Geometry.Metric.Family.Basic
public import DifferentialGeometry.Geometry.Operator.Gradient.Regularity
public import DifferentialGeometry.Geometry.Operator.Laplacian.Minimum
public import DifferentialGeometry.Geometry.Bundle.TangentSpace

@[expose] public section


set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Operator.Family

noncomputable section

open _root_.Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {Time : Type*}

def gradientAt
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Time)
    (t : Time) (f : M -> Real) (x : M) : TangentSpace I x :=
  gradientFun (I := I) (G.metric t) f x

def divergenceAt
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Time)
    (t : Time) (X : (x : M) -> TangentSpace I x) (x : M) : Real :=
  divergence (I := I) (G.connection t) X x

def laplacianAt
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Time)
    (t : Time) (f : M -> Real) (x : M) : Real :=
  laplacian (I := I) (G.connection t) (G.metric t) f x

def driftTerm
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Time)
    (t : Time) (X : (x : M) -> TangentSpace I x)
    (f : M -> Real) (x : M) : Real :=
  (G.metric t).inner x (X x) (gradientAt (I := I) G t f x)

def heatOperatorWithDrift
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Time)
    (t : Time) (X : (x : M) -> TangentSpace I x)
    (f : M -> Real) (x : M) : Real :=
  laplacianAt (I := I) G t f x + driftTerm (I := I) G t X f x

def heatOperator
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Time)
    (t : Time) (f : M -> Real) (x : M) : Real :=
  laplacianAt (I := I) G t f x

@[simp] theorem driftTerm_zero_drift
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Time)
    (t : Time) (f : M -> Real) (x : M) :
    driftTerm (I := I) G t (fun y : M => (0 : TangentSpace I y)) f x = 0 := by
  simp [driftTerm]

@[simp] theorem heatOperator_eq_laplacianAt
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Time)
    (t : Time) (f : M -> Real) (x : M) :
    heatOperator (I := I) G t f x = laplacianAt (I := I) G t f x := by
  rfl

theorem heatOperatorWithDrift_zero_drift
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Time)
    (t : Time) (f : M -> Real) (x : M) :
    heatOperatorWithDrift (I := I) G t
        (fun y : M => (0 : TangentSpace I y)) f x =
      heatOperator (I := I) G t f x := by
  simp [heatOperatorWithDrift, heatOperator]

section FamilyAlgebraicRules

variable [VectorBundle Real E (TangentSpace I : M -> Type _)]

omit [VectorBundle ℝ E (TangentSpace I : M → Type _)] in
theorem driftTerm_sub_const
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Time)
    (t : Time) (X : (x : M) -> TangentSpace I x)
    {f : M -> Real} (c : Real) {x : M}
    (hf : MDifferentiableAt I 𝓘(Real, Real) f x) :
    driftTerm (I := I) G t X (fun y : M => f y - c) x =
      driftTerm (I := I) G t X f x := by
  unfold driftTerm gradientAt
  rw [gradientFun_sub (I := I) (G.metric t) hf mdifferentiableAt_const]
  rw [gradientFun_const]
  simp

omit [VectorBundle ℝ E (TangentSpace I : M → Type _)] in
theorem driftTerm_const_smul
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Time)
    (t : Time) (X : (x : M) -> TangentSpace I x)
    (a : Real) {f : M -> Real} {x : M}
    (hf : MDifferentiableAt I 𝓘(Real, Real) f x) :
    driftTerm (I := I) G t X (a • f) x =
      a * driftTerm (I := I) G t X f x := by
  unfold driftTerm gradientAt
  rw [gradientFun_const_smul (I := I) (G.metric t) a hf]
  simp

omit [VectorBundle ℝ E (TangentSpace I : M → Type _)] in
theorem driftTerm_add
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Time)
    (t : Time) (X : (x : M) -> TangentSpace I x)
    {f h : M -> Real} {x : M}
    (hf : MDifferentiableAt I 𝓘(Real, Real) f x)
    (hh : MDifferentiableAt I 𝓘(Real, Real) h x) :
    driftTerm (I := I) G t X (fun y : M => f y + h y) x =
      driftTerm (I := I) G t X f x +
        driftTerm (I := I) G t X h x := by
  unfold driftTerm gradientAt
  rw [gradientFun_add (I := I) (G.metric t) hf hh]
  simp only [map_add]

omit [VectorBundle ℝ E (TangentSpace I : M → Type _)] in
theorem driftTerm_sub
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Time)
    (t : Time) (X : (x : M) -> TangentSpace I x)
    {f h : M -> Real} {x : M}
    (hf : MDifferentiableAt I 𝓘(Real, Real) f x)
    (hh : MDifferentiableAt I 𝓘(Real, Real) h x) :
    driftTerm (I := I) G t X (fun y : M => f y - h y) x =
      driftTerm (I := I) G t X f x -
        driftTerm (I := I) G t X h x := by
  unfold driftTerm gradientAt
  rw [gradientFun_sub (I := I) (G.metric t) hf hh]
  simp only [map_sub]

omit [VectorBundle ℝ E (TangentSpace I : M → Type _)] in
theorem heatOperatorWithDrift_sub_const
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Time)
    (t : Time) (X : (x : M) -> TangentSpace I x)
    {f : M -> Real} (c : Real)
    (hf : forall y : M, MDifferentiableAt I 𝓘(Real, Real) f y)
    (x : M) :
    heatOperatorWithDrift (I := I) G t X (fun y : M => f y - c) x =
      heatOperatorWithDrift (I := I) G t X f x := by
  unfold heatOperatorWithDrift laplacianAt
  rw [laplacian_sub_const (I := I) (G.connection t) (G.metric t) c hf x]
  rw [driftTerm_sub_const (I := I) G t X c (hf x)]

theorem heatOperatorWithDrift_const_smul
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Time)
    (t : Time) (X : (x : M) -> TangentSpace I x)
    (a : Real) {f : M -> Real} {x : M}
    (hf : forall y : M, MDifferentiableAt I 𝓘(Real, Real) f y)
    (hgrad : MDiffAt (T% fun y : M =>
      gradientFun (I := I) (G.metric t) f y) x) :
    heatOperatorWithDrift (I := I) G t X (a • f) x =
      a * heatOperatorWithDrift (I := I) G t X f x := by
  unfold heatOperatorWithDrift laplacianAt
  rw [laplacian_const_smul (I := I) (G.connection t) (G.metric t) a hf hgrad]
  rw [driftTerm_const_smul (I := I) G t X a (hf x)]
  ring

theorem laplacianAt_sub
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Time)
    (t : Time) {f h : M -> Real} {x : M}
    (hf : forall y : M, MDifferentiableAt I 𝓘(Real, Real) f y)
    (hh : forall y : M, MDifferentiableAt I 𝓘(Real, Real) h y)
    (hgradf : MDiffAt (T% fun y : M =>
      gradientFun (I := I) (G.metric t) f y) x)
    (hgradh : MDiffAt (T% fun y : M =>
      gradientFun (I := I) (G.metric t) h y) x) :
    laplacianAt (I := I) G t (fun y : M => f y - h y) x =
      laplacianAt (I := I) G t f x -
        laplacianAt (I := I) G t h x := by
  unfold laplacianAt
  exact laplacian_sub (I := I) (G.connection t) (G.metric t)
    hf hh hgradf hgradh

theorem laplacianAt_sub_at
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Time)
    (t : Time) {f h : M -> Real} {x : M}
    (hf : ∀ᶠ y in nhds x, MDifferentiableAt I 𝓘(Real, Real) f y)
    (hh : ∀ᶠ y in nhds x, MDifferentiableAt I 𝓘(Real, Real) h y)
    (hgradf : MDiffAt (T% fun y : M =>
      gradientFun (I := I) (G.metric t) f y) x)
    (hgradh : MDiffAt (T% fun y : M =>
      gradientFun (I := I) (G.metric t) h y) x) :
    laplacianAt (I := I) G t (fun y : M => f y - h y) x =
      laplacianAt (I := I) G t f x -
        laplacianAt (I := I) G t h x := by
  unfold laplacianAt
  exact laplacian_sub_at (I := I) (G.connection t) (G.metric t)
    hf hh hgradf hgradh

theorem heatOperatorWithDrift_sub_at
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Time)
    (t : Time) (X : (x : M) -> TangentSpace I x)
    {f h : M -> Real} {x : M}
    (hf : ∀ᶠ y in nhds x, MDifferentiableAt I 𝓘(Real, Real) f y)
    (hh : ∀ᶠ y in nhds x, MDifferentiableAt I 𝓘(Real, Real) h y)
    (hgradf : MDiffAt (T% fun y : M =>
      gradientFun (I := I) (G.metric t) f y) x)
    (hgradh : MDiffAt (T% fun y : M =>
      gradientFun (I := I) (G.metric t) h y) x) :
    heatOperatorWithDrift (I := I) G t X (fun y : M => f y - h y) x =
      heatOperatorWithDrift (I := I) G t X f x -
        heatOperatorWithDrift (I := I) G t X h x := by
  unfold heatOperatorWithDrift
  rw [laplacianAt_sub_at (I := I) G t hf hh hgradf hgradh]
  rw [driftTerm_sub (I := I) G t X (hf.self_of_nhds) (hh.self_of_nhds)]
  ring

theorem laplacianAt_smul
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Time)
    (t : Time) (a : Real) {f : M -> Real} {x : M}
    (hf : forall y : M, MDifferentiableAt I 𝓘(Real, Real) f y)
    (hgrad : MDiffAt (T% fun y : M =>
      gradientFun (I := I) (G.metric t) f y) x) :
    laplacianAt (I := I) G t (a • f) x =
      a * laplacianAt (I := I) G t f x := by
  unfold laplacianAt
  exact laplacian_const_smul (I := I) (G.connection t) (G.metric t)
    a hf hgrad

theorem laplacianAt_add
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Time)
    (t : Time) {f h : M -> Real} {x : M}
    (hf : forall y : M, MDifferentiableAt I 𝓘(Real, Real) f y)
    (hh : forall y : M, MDifferentiableAt I 𝓘(Real, Real) h y)
    (hgradf : MDiffAt (T% fun y : M =>
      gradientFun (I := I) (G.metric t) f y) x)
    (hgradh : MDiffAt (T% fun y : M =>
      gradientFun (I := I) (G.metric t) h y) x) :
    laplacianAt (I := I) G t (fun y : M => f y + h y) x =
      laplacianAt (I := I) G t f x +
        laplacianAt (I := I) G t h x := by
  unfold laplacianAt laplacian
  have hgradient :
      gradientFun (I := I) (G.metric t) (fun z : M => f z + h z) =
        gradientFun (I := I) (G.metric t) f +
          gradientFun (I := I) (G.metric t) h := by
    funext y
    exact gradientFun_add (I := I) (G.metric t) (hf y) (hh y)
  rw [hgradient]
  exact divergence_add (I := I) (G.connection t) inferInstance hgradf hgradh
omit [VectorBundle ℝ E (TangentSpace I : M → Type _)] in
theorem gradientAt_mul
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Time)
    (t : Time) {f h : M -> Real} {x : M}
    (hf : MDifferentiableAt I 𝓘(Real, Real) f x)
    (hh : MDifferentiableAt I 𝓘(Real, Real) h x) :
    gradientAt (I := I) G t (fun y : M => f y * h y) x =
      f x • gradientAt (I := I) G t h x +
        h x • gradientAt (I := I) G t f x := by
  unfold gradientAt
  exact gradientFun_mul (I := I) (G.metric t) hf hh

omit [VectorBundle ℝ E (TangentSpace I : M → Type _)] in
theorem driftTerm_mul
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Time)
    (t : Time) (X : (x : M) -> TangentSpace I x)
    {f h : M -> Real} {x : M}
    (hf : MDifferentiableAt I 𝓘(Real, Real) f x)
    (hh : MDifferentiableAt I 𝓘(Real, Real) h x) :
    driftTerm (I := I) G t X (fun y : M => f y * h y) x =
      f x * driftTerm (I := I) G t X h x +
        h x * driftTerm (I := I) G t X f x := by
  unfold driftTerm
  rw [gradientAt_mul (I := I) G t hf hh]
  simp only [map_add, map_smul, smul_eq_mul]

omit [VectorBundle ℝ E (TangentSpace I : M → Type _)] in
theorem gradientAt_rpow
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Time)
    (t : Time) {f : M -> Real} {x : M} (p : Real)
    (hf : MDifferentiableAt I 𝓘(Real, Real) f x)
    (hpos : 0 < f x) :
    gradientAt (I := I) G t (fun y : M => f y ^ p) x =
      (p * f x ^ (p - 1)) • gradientAt (I := I) G t f x := by
  unfold gradientAt
  exact gradientFun_rpow (I := I) (G.metric t) p hf hpos

theorem laplacianAt_mul
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Time)
    (t : Time) {f h : M -> Real} {x : M}
    (hf : forall y : M, MDifferentiableAt I 𝓘(Real, Real) f y)
    (hh : forall y : M, MDifferentiableAt I 𝓘(Real, Real) h y)
    (hgradf : MDiffAt (T% fun y : M =>
      gradientFun (I := I) (G.metric t) f y) x)
    (hgradh : MDiffAt (T% fun y : M =>
      gradientFun (I := I) (G.metric t) h y) x)
    (hfgradh : MDiffAt (T% (f • fun y : M =>
      gradientFun (I := I) (G.metric t) h y)) x)
    (hhgradf : MDiffAt (T% (h • fun y : M =>
      gradientFun (I := I) (G.metric t) f y)) x) :
    laplacianAt (I := I) G t (fun y : M => f y * h y) x =
      f x * laplacianAt (I := I) G t h x +
        h x * laplacianAt (I := I) G t f x +
          2 * (G.metric t).inner x
            (gradientAt (I := I) G t f x)
            (gradientAt (I := I) G t h x) := by
  unfold laplacianAt gradientAt
  exact laplacian_mul (I := I) (G.connection t) (G.metric t)
    hf hh hgradf hgradh hfgradh hhgradf

theorem laplacianAt_mul_of_scalarRegular
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Time)
    (t : Time) {f h : M -> Real} {x : M}
    (hf : forall y : M, MDifferentiableAt I 𝓘(Real, Real) f y)
    (hh : forall y : M, MDifferentiableAt I 𝓘(Real, Real) h y)
    (hgradf : forall y : M, MDiffAt (T% fun z : M =>
      gradientFun (I := I) (G.metric t) f z) y)
    (hgradh : forall y : M, MDiffAt (T% fun z : M =>
      gradientFun (I := I) (G.metric t) h z) y) :
    laplacianAt (I := I) G t (fun y : M => f y * h y) x =
      f x * laplacianAt (I := I) G t h x +
        h x * laplacianAt (I := I) G t f x +
          2 * (G.metric t).inner x
            (gradientAt (I := I) G t f x)
            (gradientAt (I := I) G t h x) := by
  exact laplacianAt_mul (I := I) G t
    hf hh (hgradf x) (hgradh x)
    ((hf x).smul_section (hgradh x))
    ((hh x).smul_section (hgradf x))

omit [VectorBundle ℝ E (TangentSpace I : M → Type _)] in
theorem heatDrift_comp
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Time)
    (t : Time) (X : (x : M) -> TangentSpace I x)
    {φ : Real -> Real} {f : M -> Real} {x : M}
    (hφ : Differentiable Real φ)
    (hφ' : DifferentiableAt Real (deriv φ) (f x))
    (hf : ∀ y : M, MDifferentiableAt I 𝓘(Real, Real) f y)
    (hgrad : MDiffAt (T% fun y : M =>
      gradientFun (I := I) (G.metric t) f y) x) :
    heatOperatorWithDrift (I := I) G t X
        (fun y : M => φ (f y)) x =
      deriv φ (f x) * heatOperatorWithDrift (I := I) G t X f x +
        deriv (deriv φ) (f x) *
          (G.metric t).inner x
            (gradientAt (I := I) G t f x)
            (gradientAt (I := I) G t f x) := by
  unfold heatOperatorWithDrift laplacianAt driftTerm gradientAt
  rw [laplacian_comp (I := I) (G.connection t) (G.metric t)
    hφ hφ' hf hgrad]
  rw [gradientFun_comp (I := I) (G.metric t) (hφ (f x)) (hf x)]
  simp only [map_smul, smul_eq_mul]
  ring

theorem heatDrift_mul
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Time)
    (t : Time) (X : (x : M) -> TangentSpace I x)
    {f h : M -> Real} {x : M}
    (hf : forall y : M, MDifferentiableAt I 𝓘(Real, Real) f y)
    (hh : forall y : M, MDifferentiableAt I 𝓘(Real, Real) h y)
    (hgradf : forall y : M, MDiffAt (T% fun z : M =>
      gradientFun (I := I) (G.metric t) f z) y)
    (hgradh : forall y : M, MDiffAt (T% fun z : M =>
      gradientFun (I := I) (G.metric t) h z) y) :
    heatOperatorWithDrift (I := I) G t X (fun y : M => f y * h y) x =
      f x * heatOperatorWithDrift (I := I) G t X h x +
        h x * heatOperatorWithDrift (I := I) G t X f x +
          2 * (G.metric t).inner x
            (gradientAt (I := I) G t f x)
            (gradientAt (I := I) G t h x) := by
  unfold heatOperatorWithDrift
  rw [laplacianAt_mul_of_scalarRegular (I := I) G t hf hh hgradf hgradh]
  rw [driftTerm_mul (I := I) G t X (hf x) (hh x)]
  ring

theorem heatDrift_add
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Time)
    (t : Time) (X : (x : M) -> TangentSpace I x)
    {f h : M -> Real} {x : M}
    (hf : forall y : M, MDifferentiableAt I 𝓘(Real, Real) f y)
    (hh : forall y : M, MDifferentiableAt I 𝓘(Real, Real) h y)
    (hgradf : MDiffAt (T% fun y : M =>
      gradientFun (I := I) (G.metric t) f y) x)
    (hgradh : MDiffAt (T% fun y : M =>
      gradientFun (I := I) (G.metric t) h y) x) :
    heatOperatorWithDrift (I := I) G t X (fun y : M => f y + h y) x =
      heatOperatorWithDrift (I := I) G t X f x +
        heatOperatorWithDrift (I := I) G t X h x := by
  unfold heatOperatorWithDrift
  rw [laplacianAt_add (I := I) G t hf hh hgradf hgradh]
  rw [driftTerm_add (I := I) G t X (hf x) (hh x)]
  ring

theorem laplacianAt_rpow
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Time)
    (t : Time) {f : M -> Real} {x : M} (p : Real)
    (hf : forall y : M, MDifferentiableAt I 𝓘(Real, Real) f y)
    (hpos : forall y : M, 0 < f y)
    (hgrad : MDiffAt (T% fun y : M =>
      gradientFun (I := I) (G.metric t) f y) x) :
    laplacianAt (I := I) G t (fun y : M => f y ^ p) x =
      (p * f x ^ (p - 1)) * laplacianAt (I := I) G t f x +
        (p * (p - 1) * f x ^ (p - 2)) *
          (G.metric t).inner x
            (gradientAt (I := I) G t f x)
            (gradientAt (I := I) G t f x) := by
  unfold laplacianAt gradientAt
  exact laplacian_rpow (I := I) (G.connection t) (G.metric t)
    p hf hpos hgrad

theorem laplacianAt_sq
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Time)
    (t : Time) {f : M -> Real} {x : M}
    (hf_all : forall y : M, MDifferentiableAt I 𝓘(Real, Real) f y)
    (hf_x : MDifferentiableAt I 𝓘(Real, Real) f x)
    (hgrad : MDiffAt (T% fun y : M =>
      gradientFun (I := I) (G.metric t) f y) x)
    (hfg : MDiffAt (T% (f • fun y : M =>
      gradientFun (I := I) (G.metric t) f y)) x) :
    laplacianAt (I := I) G t (fun y : M => f y ^ 2) x =
      2 * f x * laplacianAt (I := I) G t f x +
        2 * (G.metric t).inner x
          (gradientAt (I := I) G t f x)
          (gradientAt (I := I) G t f x) := by
  have hhalf :=
    half_laplacian_mul_self
      (I := I) (G.connection t) (G.metric t) (f := f) (x := x)
      hf_all hf_x hgrad hfg
  unfold laplacianAt gradientAt
  have hpow :
      (fun y : M => f y ^ 2) = fun y : M => f y * f y := by
    funext y
    ring
  rw [hpow]
  have hmain :
      laplacian (I := I) (G.connection t) (G.metric t)
          (fun y : M => f y * f y) x =
        2 * (f x * laplacian (I := I) (G.connection t) (G.metric t) f x +
          (G.metric t).inner x
            (gradientFun (I := I) (G.metric t) f x)
            (gradientFun (I := I) (G.metric t) f x)) := by
    linarith
  rw [hmain]
  ring

theorem laplacianAt_sq_of_scalarRegular
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Time)
    (t : Time) {f : M -> Real} {x : M}
    (hf : ∀ y : M, MDifferentiableAt I 𝓘(Real, Real) f y)
    (hgrad : ∀ y : M, MDiffAt (T% fun z : M =>
      gradientFun (I := I) (G.metric t) f z) y) :
    laplacianAt (I := I) G t (fun y : M => f y ^ 2) x =
      2 * f x * laplacianAt (I := I) G t f x +
        2 * (G.metric t).inner x
          (gradientAt (I := I) G t f x)
          (gradientAt (I := I) G t f x) := by
  exact laplacianAt_sq (I := I) G t
    hf (hf x) (hgrad x)
    (scalar_mul_grad_mdiffAt (I := I) (G.metric t) hf hgrad)

end FamilyAlgebraicRules

@[simp] theorem gradientAt_eq
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Time)
    (t : Time) (f : M -> Real) (x : M) :
    gradientAt (I := I) G t f x = gradientFun (I := I) (G.metric t) f x := by
  rfl

omit [FiniteDimensional ℝ E] in
@[simp] theorem divergenceAt_eq
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Time)
    (t : Time) (X : (x : M) -> TangentSpace I x) (x : M) :
    divergenceAt (I := I) G t X x =
      divergence (I := I) (G.connection t) X x := by
  rfl

@[simp] theorem laplacianAt_eq
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Time)
    (t : Time) (f : M -> Real) (x : M) :
    laplacianAt (I := I) G t f x =
      laplacian (I := I) (G.connection t) (G.metric t) f x := by
  rfl

theorem driftTerm_eq_zero_at_spatial_min_of_isInteriorPoint
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Time)
    (t : Time) (X : (x : M) -> TangentSpace I x)
    {f : M -> Real} {x : M}
    (hmin : IsLocalMin f x)
    (hx : I.IsInteriorPoint x)
    (hf : MDifferentiableAt I 𝓘(Real, Real) f x) :
    driftTerm (I := I) G t X f x = 0 := by
  unfold driftTerm gradientAt
  rw [gradientFun_eq_zero_at_spatial_min_of_isInteriorPoint
    (I := I) (G.metric t) hmin hx hf]
  simp

theorem driftTerm_eq_zero_at_spatial_min
    [I.Boundaryless]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Time)
    (t : Time) (X : (x : M) -> TangentSpace I x)
    {f : M -> Real} {x : M}
    (hmin : IsLocalMin f x)
    (hf : MDifferentiableAt I 𝓘(Real, Real) f x) :
    driftTerm (I := I) G t X f x = 0 :=
  driftTerm_eq_zero_at_spatial_min_of_isInteriorPoint
    (I := I) G t X hmin BoundarylessManifold.isInteriorPoint hf

def laplacianNonnegativeAtSpatialMinFamily
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Time) : Prop :=
  forall t : Time,
    LaplacianNonnegativeAtSpatialMin (I := I) (G.connection t) (G.metric t)

theorem laplacian_nonnegative_at_spatial_min_family
    [I.Boundaryless]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Time) :
    laplacianNonnegativeAtSpatialMinFamily (I := I) G := by
  intro t
  exact laplacianNonnegativeAtSpatialMin_of_metricCompatible (I := I)
    (G.connection t) (G.metric t) (G.metricCompatible t)

theorem laplacianAt_nonpos_at_spatial_max
    [I.Boundaryless]
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Time)
    (t : Time) {f : M -> Real} {x : M}
    (hmax : IsLocalMax f x)
    (hf : ContMDiff I 𝓘(Real, Real) ∞ f) :
    laplacianAt (I := I) G t f x <= 0 := by
  have hmdiff : forall y : M, MDifferentiableAt I 𝓘(Real, Real) f y :=
    fun y => hf.mdifferentiable (by simp) y
  have hgrad : MDiffAt (T% fun y : M =>
      gradientFun (I := I) (G.metric t) f y) x :=
    gradientFun_mdiffAt (I := I) (G.metric t) hf x
  have hneggrad : MDiffAt (T% fun y : M =>
      gradientFun (I := I) (G.metric t) (-f) y) x := by
    have heq :
        (T% fun y : M => gradientFun (I := I) (G.metric t) (-f) y) =
          (T% fun y : M => -gradientFun (I := I) (G.metric t) f y) := by
      funext y
      apply congrArg (fun q =>
        (⟨y, q⟩ : TotalSpace E (TangentSpace I : M -> Type _)))
      exact gradientFun_neg (I := I) (G.metric t) (hmdiff y)
    rw [heq]
    exact mdifferentiableAt_neg_section hgrad
  have hneg : 0 <= laplacianAt (I := I) G t (-f) x :=
    laplacian_nonneg_at_spatial_min_of_metricCompatible
      (I := I) (G.connection t) (G.metric t) (G.metricCompatible t)
      hmax.neg (hmdiff x).neg (Filter.Eventually.of_forall (fun y => (hmdiff y).neg)) hneggrad
  have hlin := laplacianAt_smul (I := I) G t (-1 : Real) hmdiff hgrad
  have hfun : (-f) = (-1 : Real) • f := by
    funext y
    simp
  rw [hfun, hlin] at hneg
  linarith

theorem laplacianAt_smul_at
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Time)
    (t : Time) (a : Real) {f : M → Real} {x : M}
    (hf : ∀ᶠ y in nhds x, MDifferentiableAt I 𝓘(Real, Real) f y)
    (hgrad : MDiffAt (T% fun y : M =>
      gradientFun (I := I) (G.metric t) f y) x) :
    laplacianAt (I := I) G t (a • f) x = a * laplacianAt (I := I) G t f x := by
  unfold laplacianAt
  exact laplacian_smul_at (I := I) (G.connection t) (G.metric t) a hf hgrad

theorem laplacianAt_nonpos_at_spatial_max_of_isInteriorPoint
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Time)
    (t : Time) {f : M → Real} {x : M}
    (hmax : IsLocalMax f x)
    (hx : I.IsInteriorPoint x)
    (hf : MDifferentiableAt I 𝓘(Real, Real) f x)
    (hf_near : ∀ᶠ y in nhds x, MDifferentiableAt I 𝓘(Real, Real) f y)
    (hgrad : MDiffAt (T% fun y : M =>
      gradientFun (I := I) (G.metric t) f y) x) :
    laplacianAt (I := I) G t f x ≤ 0 := by
  have hneggrad : MDiffAt (T% fun y : M =>
      gradientFun (I := I) (G.metric t) (-f) y) x := by
    have heq : (fun y : M => gradientFun (I := I) (G.metric t) (-f) y) =ᶠ[nhds x]
        (fun y : M => -gradientFun (I := I) (G.metric t) f y) := by
      filter_upwards [hf_near] with y hy
      exact gradientFun_neg (I := I) (G.metric t) hy
    have htotal :
        (T% fun y : M => gradientFun (I := I) (G.metric t) (-f) y) =ᶠ[nhds x]
          (T% fun y : M => -gradientFun (I := I) (G.metric t) f y) := by
      filter_upwards [heq] with y hy
      change TotalSpace.mk' E y (gradientFun (I := I) (G.metric t) (-f) y) =
        TotalSpace.mk' E y (-gradientFun (I := I) (G.metric t) f y)
      rw [hy]
    exact (mdifferentiableAt_neg_section hgrad).congr_of_eventuallyEq htotal
  have hneg : 0 ≤ laplacianAt (I := I) G t (-f) x := by
    unfold laplacianAt
    exact laplacian_nonneg_of_isLocalMin
      (I := I) (G.connection t) (G.metric t) (G.metricCompatible t)
      hmax.neg hx hf.neg (hf_near.mono (fun _y hy => hy.neg)) hneggrad
  have hlin := laplacianAt_smul_at (I := I) G t (-1 : Real) hf_near hgrad
  have hfun : (-f) = (-1 : Real) • f := by
    funext y
    simp
  rw [hfun, hlin] at hneg
  linarith

theorem heatOperatorWithDrift_at_spatial_min_nonneg_of_isInteriorPoint
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Time)
    (t : Time) (X : (x : M) -> TangentSpace I x)
    {f : M -> Real} {x : M}
    (hmin : IsLocalMin f x)
    (hx : I.IsInteriorPoint x)
    (hf : MDifferentiableAt I 𝓘(Real, Real) f x)
    (hf_near : ∀ᶠ y in nhds x, MDifferentiableAt I 𝓘(Real, Real) f y)
    (hgrad : MDiffAt (T% fun y : M => gradientFun (I := I) (G.metric t) f y) x) :
    0 <= heatOperatorWithDrift (I := I) G t X f x := by
  unfold heatOperatorWithDrift
  rw [driftTerm_eq_zero_at_spatial_min_of_isInteriorPoint
    (I := I) G t X hmin hx hf, add_zero]
  exact laplacian_nonneg_of_isLocalMin
    (I := I) (G.connection t) (G.metric t) (G.metricCompatible t)
      hmin hx hf hf_near hgrad

theorem heatOperatorWithDrift_at_spatial_min_nonneg
    [I.Boundaryless]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Time)
    (t : Time) (X : (x : M) -> TangentSpace I x)
    {f : M -> Real} {x : M}
    (hmin : IsLocalMin f x)
    (hf : MDifferentiableAt I 𝓘(Real, Real) f x)
    (hf_near : ∀ᶠ y in nhds x, MDifferentiableAt I 𝓘(Real, Real) f y)
    (hgrad : MDiffAt (T% fun y : M => gradientFun (I := I) (G.metric t) f y) x) :
    0 <= heatOperatorWithDrift (I := I) G t X f x :=
  heatOperatorWithDrift_at_spatial_min_nonneg_of_isInteriorPoint
    (I := I) G t X hmin BoundarylessManifold.isInteriorPoint hf hf_near hgrad

end

end DifferentialGeometry.Geometry.Operator.Family
