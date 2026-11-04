module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dual.Basis
public import DifferentialGeometry.Geometry.Metric.Duality
public import DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.Riemannian

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry
namespace Tensor0SBundle

noncomputable section

open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def dualToCotangentLinear {x : M} :
    Module.Dual Real (TangentSpace I x) →ₗ[Real] Tensor0SSpace 1 I x where
  toFun := dualToCotangent (I := I)
  map_add' α β := by
    apply cotangentToDualLinear_injective (I := I) (x := x)
    ext X
    change (α + β) X = α X + β X
    rfl
  map_smul' c α := by
    apply cotangentToDualLinear_injective (I := I) (x := x)
    ext X
    change (c • α) X = c * α X
    rfl

@[simp] theorem dualToCotangentLinear_apply {x : M}
    (α : Module.Dual Real (TangentSpace I x)) :
    dualToCotangentLinear (I := I) α = dualToCotangent (I := I) α := by
  rfl

noncomputable def basisInvMetric {Idx : Type*}
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (i j : Idx) : Real :=
  basis.coord j ((tangentFlatEquiv (I := I) g x).symm (basis.coord i))

theorem basisInvMetric_symm {Idx : Type*}
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis Idx Real (TangentSpace I x)) :
    forall i j : Idx,
      basisInvMetric (I := I) g x basis i j =
        basisInvMetric (I := I) g x basis j i := by
  intro i j
  simpa [basisInvMetric,
    DifferentialGeometry.Analysis.InnerProductSpace.basisInvCoefficient] using
    DifferentialGeometry.Analysis.InnerProductSpace.basisInvCoefficient_symm
      (tangentFlatEquiv (I := I) g x) (fun v w => g.symm x v w) basis i j
theorem basisInvMetric_isInverse {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis Idx Real (TangentSpace I x)) :
    MetricInverseInBasis (I := I) g x basis
      (basisInvMetric (I := I) g x basis) := by
  intro i j
  constructor
  · simpa [basisInvMetric,
      DifferentialGeometry.Analysis.InnerProductSpace.basisInvCoefficient,
      tangentFlatEquiv_apply] using
      DifferentialGeometry.Analysis.InnerProductSpace.sum_basisInvCoefficient_mul_apply
        (tangentFlatEquiv (I := I) g x) (fun v w => g.symm x v w) basis i j
  · simpa [basisInvMetric,
      DifferentialGeometry.Analysis.InnerProductSpace.basisInvCoefficient,
      tangentFlatEquiv_apply] using
      DifferentialGeometry.Analysis.InnerProductSpace.sum_apply_mul_basisInvCoefficient
        (tangentFlatEquiv (I := I) g x) (fun v w => g.symm x v w) basis i j
omit [FiniteDimensional ℝ E] in
theorem MetricInverseInBasis.unique {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv₁ gInv₂ : Idx → Idx → Real)
    (h₁ : MetricInverseInBasis (I := I) g x basis gInv₁)
    (h₂ : MetricInverseInBasis (I := I) g x basis gInv₂) :
    gInv₁ = gInv₂ := by
  classical
  let A : Matrix Idx Idx Real := gInv₁
  let B : Matrix Idx Idx Real := gInv₂
  let G : Matrix Idx Idx Real := fun i j => g.inner x (basis i) (basis j)
  have hAG : A * G = 1 := by
    ext i j
    change (∑ k, gInv₁ i k * g.inner x (basis k) (basis j)) = (1 : Matrix Idx Idx Real) i j
    rw [Matrix.one_apply]
    exact (h₁ i j).1
  have hGB : G * B = 1 := by
    ext i j
    change (∑ k, g.inner x (basis i) (basis k) * gInv₂ k j) = (1 : Matrix Idx Idx Real) i j
    rw [Matrix.one_apply]
    exact (h₂ i j).2
  have hAB : A = B :=
    DifferentialGeometry.Analysis.InnerProductSpace.matrix_eq_of_mul_eq_one_of_mul_eq_one
      hAG hGB
  funext i j
  exact congrArg (fun C : Matrix Idx Idx Real => C i j) hAB
omit [FiniteDimensional ℝ E] in
theorem MetricInverseInBasis.symmetric {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) g x basis gInv) :
    forall i j : Idx, gInv i j = gInv j i := by
  classical
  let A : Matrix Idx Idx Real := fun i j => gInv i j
  let G : Matrix Idx Idx Real := fun i j => g.inner x (basis i) (basis j)
  have hGA : G * A = 1 := by
    ext i j
    change (∑ k, g.inner x (basis i) (basis k) * gInv k j) = (1 : Matrix Idx Idx Real) i j
    rw [Matrix.one_apply]
    exact (hinv i j).2
  have hGt : Matrix.transpose G = G := by
    ext i j
    rw [Matrix.transpose_apply]
    exact g.symm x (basis j) (basis i)
  have hAt : Matrix.transpose A = A :=
    DifferentialGeometry.Analysis.InnerProductSpace.matrix_transpose_eq_of_mul_eq_one hGA hGt
  intro i j
  have hentry := congrArg (fun B : Matrix Idx Idx Real => B j i) hAt
  change A i j = A j i
  exact (Matrix.transpose_apply A j i).symm.trans hentry
omit [FiniteDimensional ℝ E] in
theorem coord_eq_sum_inverseMetric_mul_inner {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) g x basis gInv)
    (a : Idx) (V : TangentSpace I x) :
    basis.coord a V =
      ∑ k : Idx, gInv a k * g.inner x (basis k) V := by
  have h :=
    DifferentialGeometry.Analysis.InnerProductSpace.coord_eq_sum_of_mul_eq_one
      (tangentFlatLinear (I := I) g x) basis
      (fun i j => by simpa [tangentFlatLinear_apply] using (hinv i j).1) a V
  simpa [tangentFlatLinear_apply] using h
theorem cotangentSharp_inner_eval
    (g : SmoothRiemannianMetric I M) (x : M)
    (α : Tensor0SSpace 1 I x) (X : TangentSpace I x) :
    g.inner x (cotangentSharp (I := I) g x α) X =
      α (fun _ : Fin 1 => X) := by
  rw [cotangentSharp_inner, cotangentToDual_apply]

theorem cotangentSharp_dualToCotangent_tangentFlat
    (g : SmoothRiemannianMetric I M) (x : M) (X : TangentSpace I x) :
    cotangentSharp (I := I) g x
      (dualToCotangent (I := I) (tangentFlatLinear (I := I) g x X)) = X := by
  apply tangentFlatLinear_injective (I := I) g x
  ext Y
  simp [tangentFlatLinear_apply, cotangentSharp_inner]

theorem cotangentInner_dualToCotangent_tangentFlat
    (g : SmoothRiemannianMetric I M) (x : M) (X Y : TangentSpace I x) :
    cotangentInner (I := I) g x
      (dualToCotangent (I := I) (tangentFlatLinear (I := I) g x X))
      (dualToCotangent (I := I) (tangentFlatLinear (I := I) g x Y)) =
        g.inner x X Y := by
  rw [cotangentInner_eq_sharp,
    cotangentSharp_dualToCotangent_tangentFlat,
    cotangentSharp_dualToCotangent_tangentFlat]

end

end Tensor0SBundle
end DifferentialGeometry

namespace DifferentialGeometry

noncomputable section

open Tensor0SBundle
open Geometry.Operator (metricSharp metricSharp_def inner_metricSharp)
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def inverseMetricSharpFib (g : SmoothRiemannianMetric I M) (x : M) :
    Tensor0SSpace 1 I x →L[ℝ] TangentSpace I x :=
  LinearMap.toContinuousLinearMap
    { toFun := fun α => metricSharp (I := I) g x (cotangentToDualLinear (I := I) (x := x) α)
      map_add' := fun α β => by
        rw [map_add (cotangentToDualLinear (I := I) (x := x))]
        rw [metricSharp_def, metricSharp_def, metricSharp_def, map_add]
      map_smul' := fun c α => by
        rw [map_smul (cotangentToDualLinear (I := I) (x := x))]
        rw [metricSharp_def, metricSharp_def, map_smul]; rfl }
@[simp] lemma inverseMetricSharpFib_apply (g : SmoothRiemannianMetric I M) (x : M)
    (α : Tensor0SSpace 1 I x) :
    inverseMetricSharpFib (I := I) g x α =
      metricSharp (I := I) g x (cotangentToDualLinear (I := I) (x := x) α) := by
  rw [inverseMetricSharpFib, LinearMap.coe_toContinuousLinearMap']; rfl
lemma inverseMetricSharpFib_inner (g : SmoothRiemannianMetric I M) (x : M)
    (α : Tensor0SSpace 1 I x) (w : TangentSpace I x) :
    g.inner x (inverseMetricSharpFib (I := I) g x α) w =
      cotangentToDualLinear (I := I) (x := x) α w := by
  rw [inverseMetricSharpFib_apply]
  exact inner_metricSharp (I := I) g x (cotangentToDualLinear (I := I) (x := x) α) w
lemma inverseMetricSharpFib_zero (g : SmoothRiemannianMetric I M) (x : M) :
    inverseMetricSharpFib (I := I) g x 0 = 0 := by
  rw [inverseMetricSharpFib_apply, map_zero]
  rw [metricSharp_def, map_zero]
lemma inverseMetricSharpFib_ne_zero_of_ne_zero (g : SmoothRiemannianMetric I M) (x : M)
    {α : Tensor0SSpace 1 I x} (hα : α ≠ 0) :
    inverseMetricSharpFib (I := I) g x α ≠ 0 := by
  intro hzero
  apply hα
  have hdual : cotangentToDualLinear (I := I) (x := x) α = 0 := by
    ext w
    rw [← inverseMetricSharpFib_inner (I := I) g x α w, hzero]
    simp
  exact cotangentToDualLinear_injective (I := I) (x := x) (by rw [hdual, map_zero])
def cometricBilin (g : SmoothRiemannianMetric I M) (x : M)
    (α β : Tensor0SSpace 1 I x) : ℝ :=
  g.inner x (inverseMetricSharpFib (I := I) g x α) (inverseMetricSharpFib (I := I) g x β)
lemma cometricBilin_eq_inner_sharp (g : SmoothRiemannianMetric I M) (x : M)
    (α β : Tensor0SSpace 1 I x) :
    cometricBilin (I := I) g x α β =
      g.inner x (inverseMetricSharpFib (I := I) g x α)
        (inverseMetricSharpFib (I := I) g x β) := rfl
lemma cometricBilin_eq_dual_sharp (g : SmoothRiemannianMetric I M) (x : M)
    (α β : Tensor0SSpace 1 I x) :
    cometricBilin (I := I) g x α β =
      cotangentToDualLinear (I := I) (x := x) α (inverseMetricSharpFib (I := I) g x β) := by
  rw [cometricBilin_eq_inner_sharp]
  exact inverseMetricSharpFib_inner (I := I) g x α (inverseMetricSharpFib (I := I) g x β)
lemma cometricBilin_symm (g : SmoothRiemannianMetric I M) (x : M)
    (α β : Tensor0SSpace 1 I x) :
    cometricBilin (I := I) g x α β = cometricBilin (I := I) g x β α := by
  rw [cometricBilin_eq_inner_sharp, cometricBilin_eq_inner_sharp]
  exact g.symm x _ _
lemma cometricBilin_self_nonneg (g : SmoothRiemannianMetric I M) (x : M)
    (α : Tensor0SSpace 1 I x) :
    0 ≤ cometricBilin (I := I) g x α α := by
  rw [cometricBilin_eq_inner_sharp]
  rcases eq_or_ne (inverseMetricSharpFib (I := I) g x α) 0 with h | h
  · rw [h]; simp
  · exact le_of_lt (g.pos x (inverseMetricSharpFib (I := I) g x α) h)
lemma cometricBilin_self_pos (g : SmoothRiemannianMetric I M) (x : M)
    {α : Tensor0SSpace 1 I x} (hα : α ≠ 0) :
    0 < cometricBilin (I := I) g x α α := by
  rw [cometricBilin_eq_inner_sharp]
  exact g.pos x (inverseMetricSharpFib (I := I) g x α)
    (inverseMetricSharpFib_ne_zero_of_ne_zero (I := I) g x hα)

end

end DifferentialGeometry
