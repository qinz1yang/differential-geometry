module

public import DifferentialGeometry.Analysis.Heat.Smoothing.Regularity.ClosedManifold
public import DifferentialGeometry.Analysis.Parabolic.MaximalRegularity.PerMode.Endpoint
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.MeasureTheory.Function.L2Space
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Tactic.Ring.RingNF
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import DifferentialGeometry.Analysis.Heat.Semigroup.Solution.Duhamel
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import DifferentialGeometry.Analysis.Heat.Semigroup.Generator
public import DifferentialGeometry.Analysis.Parabolic.AbstractSemigroup.Spectral.DuhamelTimeRegularity

@[expose] public section

section MildEquationBody


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Heat.Smoothing.Scalar



variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Spectral.Scalar
open DifferentialGeometry.Analysis.Parabolic

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

private lemma continuous_inner_basis_apply
    (g : SmoothRiemannianMetric I M)
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hf : Continuous f) (i : Heat.Semigroup.EigenIdx (I := I) (M := M) g) :
    Continuous (fun s : ℝ =>
      ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i, f s⟫_ℝ) := by
  set b := resolventHilbertEigenbasisSigma (I := I) (M := M) g
  have h_innerCLM := (innerSL (𝕜 := ℝ)
      (E := Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) (b i)).continuous
  have h_eq : (fun s : ℝ => ⟪b i, f s⟫_ℝ) =
      (fun s : ℝ => (innerSL (𝕜 := ℝ)
        (E := Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) (b i)) (f s)) := by
    funext s; rw [innerSL_apply_apply]
  rw [h_eq]
  exact h_innerCLM.comp hf

private lemma intervalIntegrable_inner_basis_apply
    (g : SmoothRiemannianMetric I M)
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hf : Continuous f) (i : Heat.Semigroup.EigenIdx (I := I) (M := M) g)
    (a b' : ℝ) :
    IntervalIntegrable
      (fun s : ℝ =>
        ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i, f s⟫_ℝ)
      MeasureTheory.volume a b' :=
  (continuous_inner_basis_apply (I := I) (M := M) g hf i).intervalIntegrable a b'

private theorem mildSolution_eq_abstractSpectralDuhamel
    (g : SmoothRiemannianMetric I M)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    (f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    (t : ℝ) :
    Heat.Semigroup.Solution.mildSolution (I := I) (M := M) g u_0 f t =
      abstractSpectralDuhamel
        (resolventHilbertEigenbasisSigma (I := I) (M := M) g)
        (fun i => Heat.Semigroup.lambda_nonneg (I := I) (M := M) (g := g) i) u_0 f t := by
  rfl

theorem mildSolution_inner_basis
    (g : SmoothRiemannianMetric I M)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hf : Continuous f) {t : ℝ} (ht : 0 ≤ t)
    (i : Heat.Semigroup.EigenIdx (I := I) (M := M) g) :
    ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i,
      Heat.Semigroup.Solution.mildSolution (I := I) (M := M) g u_0 f t⟫_ℝ =
      Real.exp (-(Heat.Semigroup.EigenIdx.lambda (I := I) (M := M) i) * t) *
        ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i, u_0⟫_ℝ +
      ∫ s in (0 : ℝ)..t,
        Real.exp (-(Heat.Semigroup.EigenIdx.lambda (I := I) (M := M) i) * (t - s)) *
          ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i, f s⟫_ℝ := by
  let b := resolventHilbertEigenbasisSigma (I := I) (M := M) g
  let hlam : ∀ i, 0 ≤ Heat.Semigroup.EigenIdx.lambda (I := I) (M := M) (g := g) i :=
    fun i => Heat.Semigroup.lambda_nonneg (I := I) (M := M) (g := g) i
  have hsol : Heat.Semigroup.Solution.mildSolution (I := I) (M := M) g u_0 f =
      abstractSpectralDuhamel b hlam u_0 f := by
    funext s
    exact mildSolution_eq_abstractSpectralDuhamel (I := I) (M := M) g u_0 f s
  have h := abstractSpectralDuhamel_repr_apply
    (b := b) (lam := fun i => Heat.Semigroup.EigenIdx.lambda (I := I) (M := M) (g := g) i)
    hlam u_0 hf ht i
  rw [← hsol] at h
  simpa only [b.repr_apply_apply] using h

theorem hasDerivAt_mildSolution_inner_basis
    (g : SmoothRiemannianMetric I M)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hf : Continuous f) {t : ℝ} (ht : 0 < t)
    (i : Heat.Semigroup.EigenIdx (I := I) (M := M) g) :
    HasDerivAt
      (fun s : ℝ =>
        ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i,
          Heat.Semigroup.Solution.mildSolution (I := I) (M := M) g u_0 f s⟫_ℝ)
      (-(Heat.Semigroup.EigenIdx.lambda (I := I) (M := M) i) *
        ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i,
          Heat.Semigroup.Solution.mildSolution (I := I) (M := M) g u_0 f t⟫_ℝ +
        ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i, f t⟫_ℝ)
      t := by
  let b := resolventHilbertEigenbasisSigma (I := I) (M := M) g
  let hlam : ∀ i, 0 ≤ Heat.Semigroup.EigenIdx.lambda (I := I) (M := M) (g := g) i :=
    fun i => Heat.Semigroup.lambda_nonneg (I := I) (M := M) (g := g) i
  have hsol : Heat.Semigroup.Solution.mildSolution (I := I) (M := M) g u_0 f =
      abstractSpectralDuhamel b hlam u_0 f := by
    funext s
    exact mildSolution_eq_abstractSpectralDuhamel (I := I) (M := M) g u_0 f s
  have h := abstractSpectralDuhamel_hasDerivAt_repr_apply
    (b := b) (lam := fun i => Heat.Semigroup.EigenIdx.lambda (I := I) (M := M) (g := g) i)
    hlam u_0 hf ht i
  rw [← hsol] at h
  simpa only [b.repr_apply_apply] using h



end DifferentialGeometry.Analysis.Heat.Smoothing.Scalar

end
end MildEquationBody

section StrongBody

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Heat.Smoothing.Scalar



variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Spectral.Scalar
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]

def IsStrongSolutionAt
    (g : SmoothRiemannianMetric I M)
    (u f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    (t : ℝ) : Prop :=
  ∃ u_h : Elliptic.Operator.laplacianDomain (I := I) (M := M) g,
    Elliptic.Regularity.LaplacianDomain.H1ComplToLp (I := I) (M := M) g (u_h : Elliptic.Regularity.H1Compl g) = u t ∧
      HasDerivAt u (Elliptic.Operator.laplacianOp (I := I) (M := M) g u_h + f t) t

def IsStrongSolutionOn
    (g : SmoothRiemannianMetric I M)
    (u f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    (s : Set ℝ) : Prop :=
  ∀ t ∈ s, IsStrongSolutionAt (I := I) (M := M) g u f t

theorem mildSolution_hasDerivAt_laplacianOp_add_of_lift
    (g : SmoothRiemannianMetric I M)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hf : Continuous f) {t : ℝ} (ht : 0 < t)
    {v : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hderiv : HasDerivAt (Heat.Semigroup.Solution.mildSolution (I := I) (M := M) g u_0 f) v t)
    (u_h : Elliptic.Operator.laplacianDomain (I := I) (M := M) g)
    (hu_h : Elliptic.Regularity.LaplacianDomain.H1ComplToLp (I := I) (M := M) g (u_h : Elliptic.Regularity.H1Compl g) =
      Heat.Semigroup.Solution.mildSolution (I := I) (M := M) g u_0 f t) :
    HasDerivAt (Heat.Semigroup.Solution.mildSolution (I := I) (M := M) g u_0 f)
      (Elliptic.Operator.laplacianOp (I := I) (M := M) g u_h + f t) t := by
  have hv : v = Elliptic.Operator.laplacianOp (I := I) (M := M) g u_h + f t := by
    set b := resolventHilbertEigenbasisSigma (I := I) (M := M) g
    apply b.repr.injective
    ext i
    have hinner : HasDerivAt
        (fun s : ℝ => ⟪b i, Heat.Semigroup.Solution.mildSolution (I := I) (M := M) g u_0 f s⟫_ℝ)
        ⟪b i, v⟫_ℝ t := by
      have hcomp := (innerSL (𝕜 := ℝ)
        (E := Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
        (b i)).hasFDerivAt.comp_hasDerivAt t hderiv
      simpa [Function.comp_def, innerSL_apply_apply] using hcomp
    have hmodal := hasDerivAt_mildSolution_inner_basis
      (I := I) (M := M) g u_0 hf ht i
    have hcoeff := hinner.unique hmodal
    calc
      (b.repr v) i = ⟪b i, v⟫_ℝ := HilbertBasis.repr_apply_apply b v i
      _ = -(Heat.Semigroup.EigenIdx.lambda (I := I) (M := M) i) *
          ⟪b i, Heat.Semigroup.Solution.mildSolution (I := I) (M := M) g u_0 f t⟫_ℝ + ⟪b i, f t⟫_ℝ :=
        hcoeff
      _ = ⟪b i, Elliptic.Operator.laplacianOp (I := I) (M := M) g u_h + f t⟫_ℝ := by
        rw [inner_add_right]
        rw [laplacianOp_inner_eigenbasis (I := I) (M := M) g u_h i]
        rw [hu_h]
      _ = (b.repr (Elliptic.Operator.laplacianOp (I := I) (M := M) g u_h + f t)) i :=
        (HilbertBasis.repr_apply_apply b _ i).symm
  simpa [hv] using hderiv

theorem mildSolution_isStrongSolutionAt_of_differentiable
    (g : SmoothRiemannianMetric I M)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hf : Continuous f) {t : ℝ} (ht : 0 < t)
    (hdiff : DifferentiableAt ℝ (Heat.Semigroup.Solution.mildSolution (I := I) (M := M) g u_0 f) t)
    (u_h : Elliptic.Operator.laplacianDomain (I := I) (M := M) g)
    (hu_h : Elliptic.Regularity.LaplacianDomain.H1ComplToLp (I := I) (M := M) g (u_h : Elliptic.Regularity.H1Compl g) =
      Heat.Semigroup.Solution.mildSolution (I := I) (M := M) g u_0 f t) :
    IsStrongSolutionAt (I := I) (M := M) g
      (Heat.Semigroup.Solution.mildSolution (I := I) (M := M) g u_0 f) f t := by
  refine ⟨u_h, hu_h, ?_⟩
  exact mildSolution_hasDerivAt_laplacianOp_add_of_lift
    (I := I) (M := M) g u_0 hf ht hdiff.hasDerivAt u_h hu_h

theorem heatSemigroup_isStrongSolutionAt
    (g : SmoothRiemannianMetric I M)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    {t : ℝ} (ht : 0 < t) :
    IsStrongSolutionAt (I := I) (M := M) g
      (fun s : ℝ => Heat.Semigroup.heatSemigroup (I := I) (M := M) g s u_0)
      (fun _ => 0) t := by
  let u_h : Elliptic.Operator.laplacianDomain (I := I) (M := M) g :=
    ⟨Heat.Semigroup.heatSemigroupExplicitLift (I := I) (M := M) g 0 t u_0,
      Heat.Semigroup.heatSemigroupExplicitLift_zero_mem_laplacianDomain
        (I := I) (M := M) g t u_0⟩
  refine ⟨u_h, ?_, ?_⟩
  · exact Heat.Semigroup.H1ComplToLp_heatSemigroupExplicitLift (I := I) (M := M) g 0 ht u_0
  · simpa [u_h] using
      Heat.Semigroup.hasDerivAt_heatSemigroup_eq_laplacianOp (I := I) (M := M) g ht u_0

theorem heatSemigroup_isStrongSolutionOn
    (g : SmoothRiemannianMetric I M)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    IsStrongSolutionOn (I := I) (M := M) g
      (fun s : ℝ => Heat.Semigroup.heatSemigroup (I := I) (M := M) g s u_0)
      (fun _ => 0) (Set.Ioi 0) := by
  intro t ht
  exact heatSemigroup_isStrongSolutionAt (I := I) (M := M) g u_0 ht

theorem mildSolution_zero_forcing_isStrongSolutionAt
    (g : SmoothRiemannianMetric I M)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    {t : ℝ} (ht : 0 < t) :
    IsStrongSolutionAt (I := I) (M := M) g
      (Heat.Semigroup.Solution.mildSolution (I := I) (M := M) g u_0 (fun _ => 0))
      (fun _ => 0) t := by
  have hpath : Heat.Semigroup.Solution.mildSolution (I := I) (M := M) g u_0 (fun _ => 0) =
      fun s => Heat.Semigroup.heatSemigroup (I := I) (M := M) g s u_0 := by
    funext s
    exact Heat.Semigroup.Solution.mildSolution_zero_forcing (I := I) (M := M) g u_0 s
  rw [hpath]
  exact heatSemigroup_isStrongSolutionAt (I := I) (M := M) g u_0 ht

theorem mildSolution_zero_forcing_isStrongSolutionOn
    (g : SmoothRiemannianMetric I M)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    IsStrongSolutionOn (I := I) (M := M) g
      (Heat.Semigroup.Solution.mildSolution (I := I) (M := M) g u_0 (fun _ => 0))
      (fun _ => 0) (Set.Ioi 0) := by
  intro t ht
  exact mildSolution_zero_forcing_isStrongSolutionAt
    (I := I) (M := M) g u_0 ht

private lemma exp_convolution_derivative_identity
    (lam : ℝ) {t : ℝ}
    {h dh : ℝ → ℝ}
    (hderiv : ∀ s : ℝ, HasDerivAt h (dh s) s)
    (hdh : Continuous dh) :
    Real.exp (-lam * t) * h 0 +
        ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * dh s =
      -lam * (∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * h s) + h t := by
  let phi : ℝ → ℝ := fun s => Real.exp (-lam * (t - s))
  have hh : Continuous h := continuous_iff_continuousAt.mpr fun s => (hderiv s).continuousAt
  have hphi : Continuous phi := by
    unfold phi
    fun_prop
  have hphi_deriv : ∀ s : ℝ, HasDerivAt phi (lam * phi s) s := by
    intro s
    have harg : HasDerivAt (fun r : ℝ => -lam * (t - r)) lam s := by
      convert ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-lam) using 1
      all_goals (try rfl)
      ring
    have hexp := harg.exp
    simpa [phi, mul_comm] using hexp
  have hprod : ∀ s : ℝ, HasDerivAt (fun r => phi r * h r)
      (lam * (phi s * h s) + phi s * dh s) s := by
    intro s
    convert (hphi_deriv s).mul (hderiv s) using 1
    ring
  have hfirst : Continuous (fun s => lam * (phi s * h s)) :=
    continuous_const.mul (hphi.mul hh)
  have hsecond : Continuous (fun s => phi s * dh s) := hphi.mul hdh
  have hsum : Continuous (fun s => lam * (phi s * h s) + phi s * dh s) := by
    exact hfirst.add hsecond
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := t) (fun s _ => hprod s) (hsum.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_add (hfirst.intervalIntegrable 0 t)
      (hsecond.intervalIntegrable 0 t),
    intervalIntegral.integral_const_mul] at hftc
  have hphi_zero : phi 0 = Real.exp (-lam * t) := by simp [phi]
  have hphi_t : phi t = 1 := by simp [phi]
  rw [hphi_zero, hphi_t, one_mul] at hftc
  have hphi_identity : phi 0 * h 0 + ∫ s in (0 : ℝ)..t, phi s * dh s =
      -lam * (∫ s in (0 : ℝ)..t, phi s * h s) + h t := by
    rw [hphi_zero]
    ring_nf at hftc ⊢
    linarith
  simpa [phi] using hphi_identity

private theorem mildSolution_eq_abstractSpectralDuhamel_strong
    (g : SmoothRiemannianMetric I M)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    (f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    (t : ℝ) :
    Heat.Semigroup.Solution.mildSolution (I := I) (M := M) g u_0 f t =
      abstractSpectralDuhamel
        (resolventHilbertEigenbasisSigma (I := I) (M := M) g)
        (fun i => Heat.Semigroup.lambda_nonneg (I := I) (M := M) (g := g) i) u_0 f t := by
  rfl

private theorem heatPower_eq_neg_abstractSpectralSemigroupDeriv
    (g : SmoothRiemannianMetric I M) {t : ℝ} (ht : 0 < t)
    (u : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    Heat.Semigroup.heatPower (I := I) (M := M) g 1 t u =
      -Spectral.Intrinsic.HeatSemigroup.abstractSpectralSemigroupDeriv
        (resolventHilbertEigenbasisSigma (I := I) (M := M) g)
        (fun i => Heat.Semigroup.EigenIdx.lambda (I := I) (M := M) (g := g) i) t u := by
  let b := resolventHilbertEigenbasisSigma (I := I) (M := M) g
  let lam : Heat.Semigroup.EigenIdx (I := I) (M := M) g → ℝ :=
    fun i => Heat.Semigroup.EigenIdx.lambda (I := I) (M := M) (g := g) i
  let hlam : ∀ i, 0 ≤ lam i :=
    fun i => Heat.Semigroup.lambda_nonneg (I := I) (M := M) (g := g) i
  change Heat.Semigroup.heatPower (I := I) (M := M) g 1 t u =
      -Spectral.Intrinsic.HeatSemigroup.abstractSpectralSemigroupDeriv b lam t u
  apply b.repr.injective
  ext i
  rw [map_neg]
  change (b.repr (Heat.Semigroup.heatPower (I := I) (M := M) g 1 t u)) i =
    -(b.repr (Spectral.Intrinsic.HeatSemigroup.abstractSpectralSemigroupDeriv b lam t u)) i
  rw [Spectral.Intrinsic.HeatSemigroup.abstractSpectralSemigroupDeriv_repr_apply (b := b) (lam := lam) hlam ht u i,
    b.repr_apply_apply,
    Heat.Semigroup.heatPower_inner_eigenbasis (I := I) (M := M) g 1 ht i u]
  rw [Spectral.Intrinsic.HeatSemigroup.heatDerivCoeff_def]
  simp only [pow_one, b, lam, b.repr_apply_apply]
  ring

private theorem mildSolution_strongDerivative_inner_basis
    (g : SmoothRiemannianMetric I M)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    {f f' : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hf : ∀ s : ℝ, HasDerivAt f (f' s) s)
    (hf' : Continuous f') {t : ℝ} (ht : 0 < t)
    (i : Heat.Semigroup.EigenIdx (I := I) (M := M) g) :
    ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i,
      -(Heat.Semigroup.heatPower (I := I) (M := M) g 1 t u_0) +
        Heat.Semigroup.Solution.mildSolution (I := I) (M := M) g (f 0) f' t⟫_ℝ =
      -(Heat.Semigroup.EigenIdx.lambda (I := I) (M := M) i) *
        ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i,
          Heat.Semigroup.Solution.mildSolution (I := I) (M := M) g u_0 f t⟫_ℝ +
        ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i, f t⟫_ℝ := by
  set b := resolventHilbertEigenbasisSigma (I := I) (M := M) g
  set lam := Heat.Semigroup.EigenIdx.lambda (I := I) (M := M) i
  let h : ℝ → ℝ := fun s => ⟪b i, f s⟫_ℝ
  let dh : ℝ → ℝ := fun s => ⟪b i, f' s⟫_ℝ
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun s => (hf s).continuousAt
  have hderiv : ∀ s : ℝ, HasDerivAt h (dh s) s := by
    intro s
    have hcomp := (innerSL (𝕜 := ℝ)
      (E := Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
      (b i)).hasFDerivAt.comp_hasDerivAt s (hf s)
    simpa [h, dh, Function.comp_def, innerSL_apply_apply] using hcomp
  have hdh : Continuous dh := by
    exact (innerSL (𝕜 := ℝ)
      (E := Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
      (b i)).continuous.comp hf'
  have hconv := exp_convolution_derivative_identity (t := t) lam hderiv hdh
  have horig := mildSolution_inner_basis (I := I) (M := M) g u_0 hf_cont ht.le i
  have hder := mildSolution_inner_basis (I := I) (M := M) g (f 0) hf' ht.le i
  rw [inner_add_right, inner_neg_right,
    Heat.Semigroup.heatPower_inner_eigenbasis (I := I) (M := M) g 1 ht i u_0,
    pow_one, hder, horig]
  change -(lam * Real.exp (-lam * t) * ⟪b i, u_0⟫_ℝ) +
      (Real.exp (-lam * t) * h 0 +
        ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * dh s) =
    -lam * (Real.exp (-lam * t) * ⟪b i, u_0⟫_ℝ +
      ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * h s) + h t
  rw [hconv]
  ring

theorem mildSolution_hasDerivAt_of_hasDerivAt_forcing
    (g : SmoothRiemannianMetric I M)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    {f f' : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hf : ∀ s : ℝ, HasDerivAt f (f' s) s)
    (hf' : Continuous f') {t : ℝ} (ht : 0 < t) :
    HasDerivAt (Heat.Semigroup.Solution.mildSolution (I := I) (M := M) g u_0 f)
      (-(Heat.Semigroup.heatPower (I := I) (M := M) g 1 t u_0) +
        Heat.Semigroup.Solution.mildSolution (I := I) (M := M) g (f 0) f' t) t := by
  let b := resolventHilbertEigenbasisSigma (I := I) (M := M) g
  let lam : Heat.Semigroup.EigenIdx (I := I) (M := M) g → ℝ :=
    fun i => Heat.Semigroup.EigenIdx.lambda (I := I) (M := M) (g := g) i
  let hlam : ∀ i, 0 ≤ lam i :=
    fun i => Heat.Semigroup.lambda_nonneg (I := I) (M := M) (g := g) i
  have hsol : Heat.Semigroup.Solution.mildSolution (I := I) (M := M) g u_0 f =
      abstractSpectralDuhamel b hlam u_0 f := by
    funext s
    exact mildSolution_eq_abstractSpectralDuhamel_strong (I := I) (M := M) g u_0 f s
  have hmild : Heat.Semigroup.Solution.mildSolution (I := I) (M := M) g (f 0) f' t =
      abstractSpectralSemigroup b hlam t (f 0) +
        abstractSpectralDuhamel b hlam 0 f' t := by
    rw [mildSolution_eq_abstractSpectralDuhamel_strong (I := I) (M := M) g (f 0) f' t]
    unfold abstractSpectralDuhamel duhamel
    simp only [abstractSpectralBoundedC0Semigroup_apply, map_zero, zero_add]
    rfl
  have hderiv_eq : abstractSpectralDuhamelDeriv b hlam u_0 f f' t =
      -(Heat.Semigroup.heatPower (I := I) (M := M) g 1 t u_0) +
        Heat.Semigroup.Solution.mildSolution (I := I) (M := M) g (f 0) f' t := by
    rw [hmild, heatPower_eq_neg_abstractSpectralSemigroupDeriv (I := I) (M := M) g ht u_0]
    simp only [abstractSpectralDuhamelDeriv, neg_neg]
    abel
  have h := abstractSpectralDuhamel_hasDerivAt_of_hasDerivAt
    (b := b) (lam := lam) hlam u_0 hf hf' ht
  rw [← hsol] at h
  rw [hderiv_eq] at h
  exact h

theorem mildSolution_isStrongSolutionAt_of_hasDerivAt_forcing
    (g : SmoothRiemannianMetric I M)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    {f f' : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hf : ∀ s : ℝ, HasDerivAt f (f' s) s)
    (hf' : Continuous f') {t : ℝ} (ht : 0 < t) :
    IsStrongSolutionAt (I := I) (M := M) g
      (Heat.Semigroup.Solution.mildSolution (I := I) (M := M) g u_0 f) f t := by
  let derivative := -(Heat.Semigroup.heatPower (I := I) (M := M) g 1 t u_0) +
    Heat.Semigroup.Solution.mildSolution (I := I) (M := M) g (f 0) f' t
  let laplacian := derivative - f t
  have hcoeff : ∀ i : Heat.Semigroup.EigenIdx (I := I) (M := M) g,
      ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i, laplacian⟫_ℝ =
        -(Heat.Semigroup.EigenIdx.lambda (I := I) (M := M) i) *
          ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i,
            Heat.Semigroup.Solution.mildSolution (I := I) (M := M) g u_0 f t⟫_ℝ := by
    intro i
    rw [show laplacian = derivative - f t from rfl, inner_sub_right,
      show derivative = -(Heat.Semigroup.heatPower (I := I) (M := M) g 1 t u_0) +
        Heat.Semigroup.Solution.mildSolution (I := I) (M := M) g (f 0) f' t from rfl,
      mildSolution_strongDerivative_inner_basis
        (I := I) (M := M) g u_0 hf hf' ht i]
    ring
  obtain ⟨u_h, hu_h, hlap⟩ :=
    (exists_laplacianDomain_lift_iff_inner_eigenbasis
      (I := I) (M := M) (g := g)
      (u := Heat.Semigroup.Solution.mildSolution (I := I) (M := M) g u_0 f t) (w := laplacian)).mpr hcoeff
  refine ⟨u_h, hu_h, ?_⟩
  rw [hlap]
  have hderiv := mildSolution_hasDerivAt_of_hasDerivAt_forcing
    (I := I) (M := M) g u_0 hf hf' ht
  change HasDerivAt (Heat.Semigroup.Solution.mildSolution (I := I) (M := M) g u_0 f)
    (laplacian + f t) t
  convert hderiv using 1
  change (derivative - f t) + f t = derivative
  abel

theorem mildSolution_isStrongSolutionOn_of_hasDerivAt_forcing
    (g : SmoothRiemannianMetric I M)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    {f f' : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hf : ∀ s : ℝ, HasDerivAt f (f' s) s)
    (hf' : Continuous f') :
    IsStrongSolutionOn (I := I) (M := M) g
      (Heat.Semigroup.Solution.mildSolution (I := I) (M := M) g u_0 f) f (Set.Ioi 0) := by
  intro t ht
  exact mildSolution_isStrongSolutionAt_of_hasDerivAt_forcing
    (I := I) (M := M) g u_0 hf hf' ht

theorem mildSolution_hasDerivAt_of_contDiff_forcing
    (g : SmoothRiemannianMetric I M)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hf : ContDiff ℝ 1 f) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (Heat.Semigroup.Solution.mildSolution (I := I) (M := M) g u_0 f)
      (-(Heat.Semigroup.heatPower (I := I) (M := M) g 1 t u_0) +
        Heat.Semigroup.Solution.mildSolution (I := I) (M := M) g (f 0) (deriv f) t) t := by
  apply mildSolution_hasDerivAt_of_hasDerivAt_forcing
    (I := I) (M := M) g u_0 (f' := deriv f)
  · intro s
    exact (hf.differentiable (by norm_num) s).hasDerivAt
  · exact hf.continuous_deriv_one
  · exact ht

theorem mildSolution_isStrongSolutionOn_of_contDiff_forcing
    (g : SmoothRiemannianMetric I M)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hf : ContDiff ℝ 1 f) :
    IsStrongSolutionOn (I := I) (M := M) g
      (Heat.Semigroup.Solution.mildSolution (I := I) (M := M) g u_0 f) f (Set.Ioi 0) := by
  apply mildSolution_isStrongSolutionOn_of_hasDerivAt_forcing
    (I := I) (M := M) g u_0 (f' := deriv f)
  · intro s
    exact (hf.differentiable (by norm_num) s).hasDerivAt
  · exact hf.continuous_deriv_one



end DifferentialGeometry.Analysis.Heat.Smoothing.Scalar

end
end StrongBody

section ClassicalBody

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Heat.Smoothing.Scalar



variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Spectral.Scalar

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]

omit [NeZero (Module.finrank ℝ E)] in
theorem strongSolutionAt_smooth_representatives_satisfy_heat_equation
    (g : SmoothRiemannianMetric I M)
    {u f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    {t : ℝ}
    (hstrong : IsStrongSolutionAt (I := I) (M := M) g u f t)
    (u_smooth du_smooth f_smooth : Elliptic.Regularity.SmoothScalar g)
    (hu : Elliptic.Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g u_smooth = u t)
    (hdu : HasDerivAt u (Elliptic.Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g du_smooth) t)
    (hf : Elliptic.Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g f_smooth = f t) :
    du_smooth = u_smooth.laplacian + f_smooth := by
  obtain ⟨u_h, hu_h, hstrong_deriv⟩ := hstrong
  let u_smooth_h : Elliptic.Operator.laplacianDomain (I := I) (M := M) g :=
    ⟨Elliptic.Regularity.smoothToH1Compl (I := I) (M := M) g u_smooth,
      Elliptic.Operator.smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) u_smooth⟩
  have hu_h_eq : u_h = u_smooth_h := by
    apply Subtype.ext
    apply H1ComplToLp_injective_on_laplacianDomain (I := I) (M := M) g
    rw [hu_h, ← hu, Elliptic.Regularity.LaplacianDomain.H1ComplToLp_smoothToH1Compl]
  have hderiv_eq :
      Elliptic.Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g du_smooth =
        Elliptic.Operator.laplacianOp (I := I) (M := M) g u_h + f t :=
    hdu.unique hstrong_deriv
  apply Elliptic.Regularity.LaplacianDomain.smoothToLp_injective (I := I) (M := M) g
  rw [map_add, hderiv_eq, hu_h_eq, hf]
  exact congrArg (fun v => v + f t)
    (Elliptic.Operator.laplacianOp_smoothToH1Compl_eq_smoothToLp_laplacian
      (I := I) (M := M) u_smooth)

theorem mildSolution_smooth_representatives_satisfy_heat_equation
    (g : SmoothRiemannianMetric I M)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hf : ContDiff ℝ 1 f) {t : ℝ} (ht : 0 < t)
    (u_smooth du_smooth f_smooth : Elliptic.Regularity.SmoothScalar g)
    (hu : Elliptic.Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g u_smooth =
      Heat.Semigroup.Solution.mildSolution (I := I) (M := M) g u_0 f t)
    (hdu : Elliptic.Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g du_smooth =
      -(Heat.Semigroup.heatPower (I := I) (M := M) g 1 t u_0) +
        Heat.Semigroup.Solution.mildSolution (I := I) (M := M) g (f 0) (deriv f) t)
    (hf_t : Elliptic.Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g f_smooth = f t) :
    du_smooth = u_smooth.laplacian + f_smooth := by
  apply strongSolutionAt_smooth_representatives_satisfy_heat_equation
    (I := I) (M := M) g
    (mildSolution_isStrongSolutionAt_of_hasDerivAt_forcing
      (I := I) (M := M) g u_0
      (f' := deriv f)
      (fun s => (hf.differentiable (by norm_num) s).hasDerivAt)
      hf.continuous_deriv_one ht)
    u_smooth du_smooth f_smooth hu
  · rw [hdu]
    exact mildSolution_hasDerivAt_of_contDiff_forcing
      (I := I) (M := M) g u_0 hf ht
  · exact hf_t



end DifferentialGeometry.Analysis.Heat.Smoothing.Scalar

end
end ClassicalBody

noncomputable section

open Bundle Manifold MeasureTheory Set Filter intervalIntegral
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Heat.Smoothing.Scalar



variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Spectral.Scalar
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]

def mildForcingCoeff
    (g : SmoothRiemannianMetric I M)
    (f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    (i : Heat.Semigroup.EigenIdx (I := I) (M := M) g) (t : ℝ) : ℝ :=
  ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i, f t⟫_ℝ

def forcingSpectralMass
    (g : SmoothRiemannianMetric I M)
    (f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    (t : ℝ) (k : ℕ) (i : Heat.Semigroup.EigenIdx (I := I) (M := M) g) : ℝ :=
  (1 + Heat.Semigroup.EigenIdx.lambda (I := I) (M := M) i) ^ k *
    ∫ s in (0 : ℝ)..t, (mildForcingCoeff (I := I) (M := M) g f i s) ^ 2

theorem mildForcingCoeff_continuous
    (g : SmoothRiemannianMetric I M)
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hf : Continuous f) (i : Heat.Semigroup.EigenIdx (I := I) (M := M) g) :
    Continuous (mildForcingCoeff (I := I) (M := M) g f i) := by
  exact (innerSL (𝕜 := ℝ)
    (E := Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    (resolventHilbertEigenbasisSigma (I := I) (M := M) g i)).continuous.comp hf

theorem summable_one_add_lambda_pow_succ_mildForcingConvolution
    (g : SmoothRiemannianMetric I M)
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hf : Continuous f) {t : ℝ} (ht : 0 < t)
    (hmass : ∀ k : ℕ,
      Summable (forcingSpectralMass (I := I) (M := M) g f t k))
    (k : ℕ) :
    Summable (fun i : Heat.Semigroup.EigenIdx (I := I) (M := M) g =>
      (1 + Heat.Semigroup.EigenIdx.lambda (I := I) (M := M) i) ^ (k + 1) *
        (perModeConvolution (Heat.Semigroup.EigenIdx.lambda (I := I) (M := M) i)
          (mildForcingCoeff (I := I) (M := M) g f i) t) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_)
    ((hmass k).mul_left (t + 1 / 2))
  · exact mul_nonneg (pow_nonneg (by
        linarith [Heat.Semigroup.lambda_nonneg (I := I) (M := M) i]) _)
      (sq_nonneg _)
  · have hgain :=
      DifferentialGeometry.Analysis.Parabolic.MaximalRegularity.one_add_lambda_mul_perModeConvolution_endpoint_sq_le
        (f := mildForcingCoeff (I := I) (M := M) g f i)
        (Heat.Semigroup.EigenIdx.lambda (I := I) (M := M) i)
        (Heat.Semigroup.lambda_nonneg (I := I) (M := M) i)
        (mildForcingCoeff_continuous (I := I) (M := M) g hf i) ht.le
    have hpow_nn : 0 ≤
        (1 + Heat.Semigroup.EigenIdx.lambda (I := I) (M := M) i) ^ k :=
      pow_nonneg (by linarith [Heat.Semigroup.lambda_nonneg (I := I) (M := M) i]) _
    calc
      (1 + Heat.Semigroup.EigenIdx.lambda (I := I) (M := M) i) ^ (k + 1) *
          (perModeConvolution (Heat.Semigroup.EigenIdx.lambda (I := I) (M := M) i)
            (mildForcingCoeff (I := I) (M := M) g f i) t) ^ 2 =
          (1 + Heat.Semigroup.EigenIdx.lambda (I := I) (M := M) i) ^ k *
            ((1 + Heat.Semigroup.EigenIdx.lambda (I := I) (M := M) i) *
              (perModeConvolution (Heat.Semigroup.EigenIdx.lambda (I := I) (M := M) i)
                (mildForcingCoeff (I := I) (M := M) g f i) t) ^ 2) := by
            rw [pow_succ]
            ring
      _ ≤ (1 + Heat.Semigroup.EigenIdx.lambda (I := I) (M := M) i) ^ k *
          ((t + 1 / 2) * ∫ s in (0 : ℝ)..t,
            (mildForcingCoeff (I := I) (M := M) g f i s) ^ 2) :=
        mul_le_mul_of_nonneg_left hgain hpow_nn
      _ = (t + 1 / 2) *
          forcingSpectralMass (I := I) (M := M) g f t k i := by
        simp only [forcingSpectralMass]
        ring

theorem mildSolution_zero_initial_inner_basis
    (g : SmoothRiemannianMetric I M)
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hf : Continuous f) {t : ℝ} (ht : 0 ≤ t)
    (i : Heat.Semigroup.EigenIdx (I := I) (M := M) g) :
    ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i,
      Heat.Semigroup.Solution.mildSolution (I := I) (M := M) g 0 f t⟫_ℝ =
      perModeConvolution (Heat.Semigroup.EigenIdx.lambda (I := I) (M := M) i)
        (mildForcingCoeff (I := I) (M := M) g f i) t := by
  rw [mildSolution_inner_basis (I := I) (M := M) g 0 hf ht i]
  simp only [inner_zero_right, mul_zero, zero_add, mildForcingCoeff, perModeConvolution]
  ring_nf

theorem mildSolution_zero_initial_weighted_coeff_summable
    (g : SmoothRiemannianMetric I M)
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hf : Continuous f) {t : ℝ} (ht : 0 < t)
    (hmass : ∀ k : ℕ,
      Summable (forcingSpectralMass (I := I) (M := M) g f t k))
    (k : ℕ) :
    Summable (fun i : Heat.Semigroup.EigenIdx (I := I) (M := M) g =>
      (1 + Heat.Semigroup.EigenIdx.lambda (I := I) (M := M) i) ^ (2 * k) *
        ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i,
          Heat.Semigroup.Solution.mildSolution (I := I) (M := M) g 0 f t⟫_ℝ ^ 2) := by
  have htop := summable_one_add_lambda_pow_succ_mildForcingConvolution
    (I := I) (M := M) g hf ht hmass (2 * k)
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) htop
  · exact mul_nonneg (pow_nonneg (by
        linarith [Heat.Semigroup.lambda_nonneg (I := I) (M := M) i]) _)
      (sq_nonneg _)
  · rw [mildSolution_zero_initial_inner_basis (I := I) (M := M) g hf ht.le i]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀
        (by linarith [Heat.Semigroup.lambda_nonneg (I := I) (M := M) i]) (by omega))
      (sq_nonneg _)

theorem mildSolution_zero_initial_mem_laplacianDomainPow_all
    (g : SmoothRiemannianMetric I M)
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hf : Continuous f) {t : ℝ} (ht : 0 < t)
    (hmass : ∀ k : ℕ,
      Summable (forcingSpectralMass (I := I) (M := M) g f t k)) :
    ∀ k : ℕ, ∃ u_h : Elliptic.Regularity.H1Compl (I := I) (M := M) g,
      u_h ∈ Elliptic.Regularity.Iterated.laplacianDomainPow (I := I) (M := M) g k ∧
        Elliptic.Regularity.LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h =
          Heat.Semigroup.Solution.mildSolution (I := I) (M := M) g 0 f t := by
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨u_h, hu_h, hu_eq⟩ :=
      Spectral.exists_laplacianDomainPow_succ_lift_of_weighted_coeff_summable
        (I := I) (M := M) g (Heat.Semigroup.Solution.mildSolution (I := I) (M := M) g 0 f t) 0
        (mildSolution_zero_initial_weighted_coeff_summable
          (I := I) (M := M) g hf ht hmass 1)
    exact ⟨u_h, by rw [Elliptic.Regularity.Iterated.laplacianDomainPow_zero]; exact Submodule.mem_top, hu_eq⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    exact Spectral.exists_laplacianDomainPow_succ_lift_of_weighted_coeff_summable
      (I := I) (M := M) g (Heat.Semigroup.Solution.mildSolution (I := I) (M := M) g 0 f t) k
      (mildSolution_zero_initial_weighted_coeff_summable
        (I := I) (M := M) g hf ht hmass (k + 1))

theorem mildSolution_zero_initial_smooth_representative
    (g : SmoothRiemannianMetric I M)
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hf : Continuous f) {t : ℝ} (ht : 0 < t)
    (hmass : ∀ k : ℕ,
      Summable (forcingSpectralMass (I := I) (M := M) g f t k)) :
    ∃ u_smooth : Elliptic.Regularity.SmoothScalar g,
      ((Heat.Semigroup.Solution.mildSolution (I := I) (M := M) g 0 f t :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) =ᵐ[
          riemannianVolumeMeasure (I := I) (M := M) g] u_smooth.toFun := by
  obtain ⟨u_smooth, hu_smooth, hu_ae⟩ :=
    Regularity.smooth_representative_of_memWkpChart_forall
      (I := I) (M := M) g (Heat.Semigroup.Solution.mildSolution (I := I) (M := M) g 0 f t) (by
        intro k
        obtain ⟨u_h, hu_h, hu_eq⟩ :=
          mildSolution_zero_initial_mem_laplacianDomainPow_all
            (I := I) (M := M) g hf ht hmass k
        have hreg := Elliptic.Regularity.LaplacianDomain.Powers.memWkpChart_two_k_of_laplacianDomainPow
          (I := I) (M := M) g k hu_h
        have hcoe : ((Elliptic.Regularity.LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h :
            Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) =
            ((Heat.Semigroup.Solution.mildSolution (I := I) (M := M) g 0 f t :
              Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) := by
          rw [hu_eq]
        rw [hcoe] at hreg
        exact hreg)
  exact ⟨⟨u_smooth, hu_smooth⟩, hu_ae⟩

theorem mildSolution_smooth_representative_of_forcingSpectralMass
    (g : SmoothRiemannianMetric I M)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hf : Continuous f) {t : ℝ} (ht : 0 < t)
    (hmass : ∀ k : ℕ,
      Summable (forcingSpectralMass (I := I) (M := M) g f t k)) :
    ∃ u_smooth : Elliptic.Regularity.SmoothScalar g,
      Elliptic.Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g u_smooth =
        Heat.Semigroup.Solution.mildSolution (I := I) (M := M) g u_0 f t := by
  obtain ⟨u_heat_fun, hu_heat_smooth, hu_heat_ae⟩ :=
    Regularity.heatSemigroup_smooth_representative_of_closed
    (I := I) (M := M) g ht u_0
  let u_heat : Elliptic.Regularity.SmoothScalar g := ⟨u_heat_fun, hu_heat_smooth⟩
  obtain ⟨u_force, hu_force_ae⟩ := mildSolution_zero_initial_smooth_representative
    (I := I) (M := M) g hf ht hmass
  have hu_heat : Elliptic.Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g u_heat =
      Heat.Semigroup.heatSemigroup (I := I) (M := M) g t u_0 := by
    apply Lp.ext
    exact (MemLp.coeFn_toLp u_heat.memLp_two).trans hu_heat_ae.symm
  have hu_force : Elliptic.Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g u_force =
      Heat.Semigroup.Solution.mildSolution (I := I) (M := M) g 0 f t := by
    apply Lp.ext
    exact (MemLp.coeFn_toLp u_force.memLp_two).trans hu_force_ae.symm
  refine ⟨u_heat + u_force, ?_⟩
  rw [map_add, hu_heat, hu_force]
  unfold Heat.Semigroup.Solution.mildSolution
  rw [(Heat.Semigroup.heatSemigroup (I := I) (M := M) g t).map_zero, zero_add]

theorem mildSolution_has_classical_representatives_of_forcingSpectralMass
    (g : SmoothRiemannianMetric I M)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hf : ContDiff ℝ 1 f) {t : ℝ} (ht : 0 < t)
    (hmass : ∀ k : ℕ,
      Summable (forcingSpectralMass (I := I) (M := M) g f t k))
    (hmass_deriv : ∀ k : ℕ,
      Summable (forcingSpectralMass (I := I) (M := M) g (deriv f) t k))
    (f_smooth : Elliptic.Regularity.SmoothScalar g)
    (hf_smooth : Elliptic.Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g f_smooth = f t) :
    ∃ u_smooth du_smooth : Elliptic.Regularity.SmoothScalar g,
      Elliptic.Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g u_smooth =
          Heat.Semigroup.Solution.mildSolution (I := I) (M := M) g u_0 f t ∧
        Elliptic.Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g du_smooth =
          -(Heat.Semigroup.heatPower (I := I) (M := M) g 1 t u_0) +
            Heat.Semigroup.Solution.mildSolution (I := I) (M := M) g (f 0) (deriv f) t ∧
        du_smooth = u_smooth.laplacian + f_smooth := by
  obtain ⟨u_smooth, hu_smooth⟩ :=
    mildSolution_smooth_representative_of_forcingSpectralMass
      (I := I) (M := M) g u_0 hf.continuous ht hmass
  obtain ⟨du_heat, hdu_heat_ae⟩ := Regularity.heatPower_smooth_representative_of_closed
    (I := I) (M := M) g 1 ht u_0
  have hdu_heat : Elliptic.Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g du_heat =
      Heat.Semigroup.heatPower (I := I) (M := M) g 1 t u_0 := by
    apply Lp.ext
    exact (MemLp.coeFn_toLp du_heat.memLp_two).trans hdu_heat_ae.symm
  obtain ⟨du_force, hdu_force⟩ :=
    mildSolution_smooth_representative_of_forcingSpectralMass
      (I := I) (M := M) g (f 0) hf.continuous_deriv_one ht hmass_deriv
  let du_smooth : Elliptic.Regularity.SmoothScalar g := -du_heat + du_force
  have hdu_smooth : Elliptic.Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g du_smooth =
      -(Heat.Semigroup.heatPower (I := I) (M := M) g 1 t u_0) +
        Heat.Semigroup.Solution.mildSolution (I := I) (M := M) g (f 0) (deriv f) t := by
    simp only [du_smooth, map_add, map_neg, hdu_heat, hdu_force]
  refine ⟨u_smooth, du_smooth, hu_smooth, hdu_smooth, ?_⟩
  exact mildSolution_smooth_representatives_satisfy_heat_equation
    (I := I) (M := M) g u_0 hf ht u_smooth du_smooth f_smooth
    hu_smooth hdu_smooth hf_smooth



end DifferentialGeometry.Analysis.Heat.Smoothing.Scalar

end
