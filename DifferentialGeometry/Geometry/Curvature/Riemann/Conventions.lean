module

public import DifferentialGeometry.Geometry.Curvature.Components.RicciTrace

public section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open _root_.Bundle DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {x : M}
variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]

@[simp]
theorem ricciFromRm13At_eq_contract_trace
    (Rm13 : Tensor13At (I := I) (M := M) x) :
    ricciFromRm13At (I := I) (M := M) Rm13 =
      (TensorField.Algebra.contractTrace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 0 2 x Rm13)
        (scalarOne0S (I := I) x) := by
  rfl

theorem rm04LowersRm13At_convention
    (g : SmoothRiemannianMetric I M)
    (Rm13 : Tensor13At (I := I) (M := M) x)
    (Rm04 : Tensor04At (I := I) (M := M) x)
    (h : DifferentialGeometry.Geometry.Curvature.Rm04LowersRm13At (I := I) g x Rm13 Rm04)
    (X Y Z W : TangentSpace I x) :
  Rm04 (vec4 X Y Z W) =
      Rm13 (dualToCotangent (I := I) ((DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData.tangentFlatLinear (I := I) g x) W))
        (vec3 X Y Z) :=
  h X Y Z W

theorem ricciCompAt_ricciFromRm13At_eq_sum_invMetric_mul_rm04CompAt
    (g : SmoothRiemannianMetric I M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) g x basis gInv)
    (Rm13 : Tensor13At (I := I) (M := M) x)
    (Rm04 : Tensor04At (I := I) (M := M) x)
    (hLower : DifferentialGeometry.Geometry.Curvature.Rm04LowersRm13At (I := I) g x Rm13 Rm04)
    (i j : Idx) :
    DifferentialGeometry.Geometry.Curvature.ricciCompAt (I := I) basis
        (ricciFromRm13At (I := I) (M := M) Rm13) i j =
      ∑ k : Idx, ∑ l : Idx,
        gInv k l * DifferentialGeometry.Geometry.Curvature.rm04CompAt (I := I) basis Rm04 k i j
          l := by
  have h := DifferentialGeometry.Geometry.Curvature.ricciCompAt_ricciFromCurvatureTensor_eq_riemannCurvature_trace
    (I := I) g basis gInv hinv Rm13 Rm04 hLower i j
  simpa using h

namespace Riemann

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem rm04RealizesConnection_convention
    (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (Rm04 : Tensor04Section (I := I) (M := M))
    (h : rm04RealizesConnection (I := I) g cov Rm04)
    (X Y Z W : SmoothTangentSection (I := I) (M := M)) (x : M) :
    Rm04 x (vec4 (X x) (Y x) (Z x) (W x)) =
      g.inner x (W x) ((connectionRiemannCurvatureField (I := I) cov X Y Z) x) :=
  h X Y Z W x

theorem rm04StandardRealizesConnection_convention
    (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (Rm04 : Tensor04Section (I := I) (M := M))
    (h : rm04RealizesConnection (I := I) g cov Rm04)
    (X Y Z W : SmoothTangentSection (I := I) (M := M)) (x : M) :
    DifferentialGeometry.Geometry.Curvature.tensor04StandardAt (I := I) (M := M) (Rm04 x)
        (X x) (Y x) (Z x) (W x) =
      g.inner x (W x) ((connectionRiemannCurvatureField (I := I) cov X Y Z) x) :=
  h X Y Z W x

end Riemann

namespace DimensionThree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {x : M}

end DimensionThree

end DifferentialGeometry.Geometry.Curvature
