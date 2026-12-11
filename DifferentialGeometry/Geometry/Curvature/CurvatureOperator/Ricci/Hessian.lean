module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.RingTheory.Derivation.Lie
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Analysis.InnerProductSpace.TensorTrace

public section


open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.InnerProductSpace
namespace DifferentialGeometry.Geometry.Curvature

open _root_.Bundle DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open scoped Manifold ContDiff BigOperators InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I (∞ : WithTop ℕ∞) M]
variable [SigmaCompactSpace M] [T2Space M]

omit [SigmaCompactSpace M] in
theorem ricHess_eq_inner
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (g : SmoothRiemannianMetric I M)
    (hmc : IsMetricCompatible (I := I) cov g)
    (f : M -> Real) (hf : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) f)
    (x : M) :
    LinearMap.trace Real (TangentSpace I x)
        ((cotangentSharpLinear (I := I) g x).comp
          ((TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x
              (metricRicciAt (I := I) g x)).toLinearMap.comp
            (cov (fun y : M => gradientFun (I := I) g f y) x).toLinearMap)) =
      inner02 (I := I) g x (metricRicciAt (I := I) g x)
        (hessianSec (I := I) cov hcov f hf x) := by
  classical
  let G : (y : M) -> TangentSpace I y :=
    fun y => gradientFun (I := I) g f y
  let D : TangentSpace I x →L[Real] TangentSpace I x := cov G x
  let Ric := metricRicciAt (I := I) g x
  let S : TangentSpace I x →ₗ[Real] TangentSpace I x :=
    (cotangentSharpLinear (I := I) g x).comp
      ((TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x Ric).toLinearMap)
  let T : TangentSpace I x → TangentSpace I x → Real :=
    fun v w => Ric (vec2 (I := I) v w)
  let D0 := (DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentMetricData (I := I) g x).metric
  let _ : InnerProductSpace.Core ℝ (TangentSpace I x) := D0.toCore
  let _ : NormedAddCommGroup (TangentSpace I x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ (TangentSpace I x) _ _ _ D0.toCore
  let _ : InnerProductSpace ℝ (TangentSpace I x) :=
    @InnerProductSpace.ofCore ℝ (TangentSpace I x) _ _ _ D0.toCore.toCore
  have hS : ∀ v w, ⟪S v, w⟫_ℝ = T v w := by
    intro v w
    change g.inner x (S v) w = T v w
    rw [show S v = cotangentSharp (I := I) g x
      ((TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x Ric) v) by rfl]
    rw [cotangentSharp_inner_eval]
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.tensor0S_curry_apply_cons]
    have hcons : (Fin.cons v (fun _ : Fin 1 => w) : Fin 2 → TangentSpace I x) =
        vec2 (I := I) v w := by
      funext a
      fin_cases a <;> rfl
    rw [hcons]
  have hTsym : ∀ v w, T v w = T w v := by
    intro v w
    exact metricRicciAt_symm (I := I) g x v w
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) g x
  let delta : Fin (Module.finrank Real (TangentSpace I x)) ->
      Fin (Module.finrank Real (TangentSpace I x)) -> Real :=
    fun i j => if i = j then 1 else 0
  have hinv : MetricInverseInBasis (I := I) g x basis delta :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal (I := I) g basis hON
  have horth : Orthonormal ℝ basis := by
    rw [orthonormal_iff_ite]
    intro i j
    change g.inner x (basis i) (basis j) = if i = j then 1 else 0
    exact hON i j
  let b : OrthonormalBasis (Fin (Module.finrank Real (TangentSpace I x))) ℝ (TangentSpace I x) :=
    basis.toOrthonormalBasis horth
  have hb : b.toBasis = basis := Module.Basis.toBasis_toOrthonormalBasis basis horth
  have hrepr (i j : Fin (Module.finrank Real (TangentSpace I x))) :
      basis.repr (D (basis i)) j = g.inner x (D (basis i)) (basis j) := by
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.basis_repr_eq_sum_inv_inner (I := I) g x basis delta hinv]
    simp [delta]
  have hD (i : Fin (Module.finrank Real (TangentSpace I x))) :
      D (basis i) =
        ∑ j, g.inner x (D (basis i)) (basis j) • basis j := by
    calc
      D (basis i) = ∑ j, basis.repr (D (basis i)) j • basis j :=
        (basis.sum_repr (D (basis i))).symm
      _ = ∑ j, g.inner x (D (basis i)) (basis j) • basis j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hrepr i j]
  have hinner :
      inner02 (I := I) g x (metricRicciAt (I := I) g x)
          (hessianSec (I := I) cov hcov f hf x) =
        ∑ i, ∑ j,
          Ric (vec2 (I := I) (basis i) (basis j)) *
            g.inner x (D (basis i)) (basis j) := by
    rw [inner02_eq_coord_direct (I := I) g x basis delta hinv]
    simp_rw [hessSec_inner_cov (I := I) cov hcov g hmc f hf x]
    simp [delta, D, G, Ric]
  have hRic_sum (i : Fin (Module.finrank Real (TangentSpace I x))) :
      Ric (vec2 (I := I) (D (basis i)) (basis i)) =
        ∑ j, g.inner x (D (basis i)) (basis j) *
          Ric (vec2 (I := I) (basis j) (basis i)) := by
    unfold vec2
    rw [← DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.tensor0S_curry_one_apply (I := I) Ric (D (basis i)) (basis i)]
    conv_lhs => rw [hD i]
    rw [map_sum, sum_apply]
    simp only [map_smul]
    apply Finset.sum_congr rfl
    intro j _
    rw [TensorField.Tensor0SSpace.smul_apply, smul_eq_mul]
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.tensor0S_curry_one_apply]
  calc
    LinearMap.trace Real (TangentSpace I x)
        ((cotangentSharpLinear (I := I) g x).comp
          ((TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x
              (metricRicciAt (I := I) g x)).toLinearMap.comp
            (cov (fun y : M => gradientFun (I := I) g f y) x).toLinearMap)) =
        LinearMap.trace Real (TangentSpace I x) (S.comp D.toLinearMap) := by
      rfl
    _ = ∑ i, T (b i) (D (b i)) := by
      exact trace_comp_eq_sum_of_inner_eq S T hS hTsym D.toLinearMap b
    _ = ∑ i, Ric (vec2 (I := I) (basis i) (D (basis i))) := by
      change ∑ i, T (b.toBasis i) (D (b.toBasis i)) =
        ∑ i, Ric (vec2 (I := I) (basis i) (D (basis i)))
      rw [hb]
    _ = ∑ i, Ric (vec2 (I := I) (D (basis i)) (basis i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [metricRicciAt_symm (I := I) g x]
    _ = ∑ i, ∑ j, g.inner x (D (basis i)) (basis j) *
          Ric (vec2 (I := I) (basis j) (basis i)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact hRic_sum i
    _ = ∑ i, ∑ j, Ric (vec2 (I := I) (basis i) (basis j)) *
          g.inner x (D (basis i)) (basis j) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [show Ric (vec2 (I := I) (basis j) (basis i)) =
          Ric (vec2 (I := I) (basis i) (basis j)) by
        exact (metricRicciAt_symm (I := I) g x (basis i) (basis j)).symm]
      ring
    _ = inner02 (I := I) g x (metricRicciAt (I := I) g x)
          (hessianSec (I := I) cov hcov f hf x) := hinner.symm

end DifferentialGeometry.Geometry.Curvature
