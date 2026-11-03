module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import DifferentialGeometry.Analysis.Calculus.Matrix.Inverse
public import DifferentialGeometry.Analysis.LinearAlgebra.MatrixInverseDerivative
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Bundle Manifold Filter Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff _root_.Topology BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

local instance metricCoefficientC1 : IsManifold I 1 M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)

theorem ancient_metric_hasDerivWithinAt
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {b t : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b)
    (ht : t ≤ b) (x : M) (v w : TangentSpace I x) :
    HasDerivWithinAt (fun s => (S.base.metric s).inner x v w)
      (-2 * S.ricciAt t x (vec2 v w)) (Iic b) t := by
  have hint (s : ℝ) (hs : s < b) :
      HasDerivAt (fun r => (S.base.metric r).inner x v w)
        (-2 * S.ricciAt s x (vec2 v w)) s :=
    metricDerivAt S hS ⟨s, by rwa [hregular]⟩ x v w
  rcases ht.lt_or_eq with htb | htb
  · exact (hint t htb).hasDerivWithinAt
  · subst t
    have hRic : ContinuousOn (fun s => S.ricciAt s x (vec2 v w)) D.carrier := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact hS.ricciCont.eval_continuous (P := {s : ℝ // s ∈ D.carrier})
        (τ := Subtype.val) (b := fun _ => x) continuous_subtype_val
        (fun s => s.2) continuous_const (v := fun i _ => vec2 v w i)
        (fun _ => continuous_const)
    have hb : b ∈ D.carrier := by simp only [hcarrier, mem_Iic, le_refl]
    have hmetric := hS.smoothMetric.coeff_cont x v w b hb
    have hrhs : ContinuousWithinAt (fun s => -2 * S.ricciAt s x (vec2 v w))
        (Iio b) b :=
      continuousWithinAt_const.mul ((hRic b hb).mono (by
        rw [hcarrier]; exact Iio_subset_Iic_self))
    refine hasDerivWithinAt_Iic_of_tendsto_deriv (s := Ioo (b - 1) b)
      (fun s hs => (hint s hs.2).differentiableAt.differentiableWithinAt)
      (hmetric.mono (by rw [hcarrier]; exact fun _ hs => hs.2.le))
      (Ioo_mem_nhdsLT (by linarith : b - 1 < b)) ?_
    exact hrhs.tendsto.congr'
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT (by linarith : b - 1 < b))
        fun s hs => (hint s hs.2).deriv).symm

omit [CompleteSpace E] [T2Space M] in
theorem basisInvMetric_hasDerivWithinAt_of_pairings
    {n : ℕ} {x : M} (g : ℝ → SmoothRiemannianMetric I M)
    (basis : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (R : Fin n → Fin n → ℝ) {J : Set ℝ} {t : ℝ}
    (hmetric : ∀ i j, HasDerivWithinAt
      (fun s => (g s).inner x (basis i) (basis j)) (-2 * R i j) J t)
    (i j : Fin n) :
    HasDerivWithinAt (fun s => basisInvMetric (I := I) (g s) x basis i j)
      (2 * ∑ a : Fin n, ∑ c : Fin n,
        basisInvMetric (I := I) (g t) x basis i a *
          basisInvMetric (I := I) (g t) x basis j c * R a c) J t := by
  classical
  let A : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s =>
    Matrix.of fun a c => (g s).inner x (basis a) (basis c)
  let B : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s =>
    Matrix.of fun a c => basisInvMetric (I := I) (g s) x basis a c
  let A' : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a c => -2 * R a c
  have hA : HasDerivWithinAt A A' J t := by
    change HasDerivWithinAt (fun s a c => (g s).inner x (basis a) (basis c))
      (fun a c => -2 * R a c) J t
    exact hasDerivWithinAt_pi.mpr fun a =>
      hasDerivWithinAt_pi.mpr fun c => hmetric a c
  have hAB : ∀ s, A s * B s = 1 := by
    intro s
    ext a c
    simpa [A, B, Matrix.mul_apply, Matrix.one_apply] using
      (basisInvMetric_isInverse (I := I) (g s) x basis a c).2
  have hBA : ∀ s, B s * A s = 1 := by
    intro s
    ext a c
    simpa [A, B, Matrix.mul_apply, Matrix.one_apply] using
      (basisInvMetric_isInverse (I := I) (g s) x basis a c).1
  have hderiv := DifferentialGeometry.Analysis.hasDerivWithinAt_matrix_inv hA (hAB t) (hBA t)
  have hBinv (s : ℝ) : (A s)⁻¹ = B s := Matrix.inv_eq_left_inv (hBA s)
  rw [show (fun s => (A s)⁻¹) = B from funext hBinv] at hderiv
  rw [hBinv t] at hderiv
  have hderiv' : HasDerivWithinAt B (-(B t * A' * B t)) J t := by
    convert hderiv using 1
    simp [neg_mul, Matrix.mul_assoc]
  have hAsymm : Matrix.transpose (A t) = A t := by
    ext a c
    exact (g t).symm x (basis c) (basis a)
  have hcoord := hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp hderiv' i) j
  change HasDerivWithinAt (fun s => B s i j) ((-(B t * A' * B t)) i j) J t at hcoord
  rw [show (-(B t * A' * B t)) i j =
      2 * ∑ a : Fin n, ∑ c : Fin n, B t i a * B t j c * R a c by
    simpa [A'] using
      DifferentialGeometry.Analysis.Matrix.neg_mul_neg_two_mul_apply_eq_sum
        (hBA t) hAsymm R i j] at hcoord
  exact hcoord

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
