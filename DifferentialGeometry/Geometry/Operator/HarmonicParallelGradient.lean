import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import DifferentialGeometry.Geometry.Curvature.Bochner.Scalar.CoordinateFormula
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification
import DifferentialGeometry.Geometry.Curvature.Bochner.HarmonicGradient

set_option autoImplicit false
noncomputable section

open Bundle Set Manifold
open scoped Manifold ContDiff Topology BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem covariantDerivative_eq_zero_of_frobeniusSq_eq_zero
    (g : SmoothRiemannianMetric I M) (V : ∀ x : M, TangentSpace I x) (x : M)
    (hzero : frobeniusSqGradVector g V x = 0) :
    (LeviCivita g).toFun V x = 0 := by
  have hne : (Module.finrank ℝ E : ℕ) ≠ 0 := NeZero.ne _
  classical
  let e : Fin (Module.finrank ℝ E) → TangentSpace I x :=
    fun i ↦ smoothOrthoFrame g x i x
  let L : TangentSpace I x →L[ℝ] TangentSpace I x := (LeviCivita g).toFun V x
  let B : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
    smoothOrthoFrameBasis g x
  have hB (i : Fin (Module.finrank ℝ E)) : B i = e i :=
    smoothOrthoFrameBasis_apply g x i
  have hnonneg (i : Fin (Module.finrank ℝ E)) :
      0 ≤ g.inner x (L (e i)) (L (e i)) := by
    by_cases hi : L (e i) = 0
    · simp [hi]
    · exact (g.pos x _ hi).le
  have hsum : ∑ i, g.inner x (L (e i)) (L (e i)) = 0 := hzero
  have hterm (i : Fin (Module.finrank ℝ E)) :
      g.inner x (L (e i)) (L (e i)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hnonneg j)).mp hsum i (Finset.mem_univ i)
  have hL (i : Fin (Module.finrank ℝ E)) : L (e i) = 0 := by
    by_contra hi
    exact (ne_of_gt (g.pos x _ hi)) (hterm i)
  ext v
  change L v = 0
  calc
    L v = L (∑ i, B.repr v i • B i) := congrArg L (B.sum_repr v).symm
    _ = 0 := by
      simp only [map_sum, map_smul, hB, hL, smul_zero, Finset.sum_const_zero]

variable [I.Boundaryless] [T2Space M]

theorem covariantDerivative_gradient_eq_zero_of_harmonic_constant_norm
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hharmonic : ∀ x : M, laplacian (LeviCivita g) g f x = 0)
    (c : ℝ)
    (hnorm : ∀ x : M, g.inner x (gradientFun g f x) (gradientFun g f x) = c)
    (hRic : ∀ x : M, ∀ v : TangentSpace I x, 0 ≤ ricciTensor g x v v)
    (x : M) :
    (LeviCivita g).toFun (fun y ↦ gradientFun g f y) x = 0 := by
  have hne : (Module.finrank ℝ E : ℕ) ≠ 0 := NeZero.ne _
  have hmax : IsLocalMax (normGradSqFun g f) x := by
    apply Filter.Eventually.of_forall
    intro y
    apply le_of_eq
    calc
      normGradSqFun g f y = g.inner y (gradFun g f y) (gradFun g f y) :=
        (normGradSqFun_def (I := I) g f y).symm
      _ = g.inner y (gradientFun g f y) (gradientFun g f y) := by
        rw [← gradient_eq_gradFun]
      _ = c := hnorm y
      _ = g.inner x (gradientFun g f x) (gradientFun g f x) := (hnorm x).symm
      _ = g.inner x (gradFun g f x) (gradFun g f x) := by
        rw [← gradient_eq_gradFun]
      _ = normGradSqFun g f x := normGradSqFun_def (I := I) g f x
  exact covariantDerivative_gradient_eq_zero_of_harmonic_of_isLocalMax
    (I := I) g hf hharmonic hRic hmax

end DifferentialGeometry.Geometry.Operator

end
