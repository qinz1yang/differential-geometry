module

public import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Tensor.FirstNull.Basic
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Components
public import DifferentialGeometry.Geometry.Operator.Heat.Tensor
public import DifferentialGeometry.Geometry.Operator.Hessian.Trace.Realization
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative

public section

open DifferentialGeometry.Analysis.Parabolic

set_option autoImplicit false
noncomputable section

open Bundle DifferentialGeometry DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Operator

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem laplacian_shifted_tensor_at_eigenvector
    (g : SmoothRiemannianMetric I M)
    (A : TensorField.Coordinates.Field.Tensor0SField (I := I) (M := M) ∞ 2)
    (x : M) (v : TangentSpace I x) (ell : ℝ)
    (V : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hV : V x = v)
    (hcovV :
      ∀ W : ContMDiffSection I E ∞ (TangentSpace I : M → Type _),
        ((leviCivitaConnection g) (fun y => V y) x) (W x) = 0)
    (hleft : ∀ z : TangentSpace I x,
      A x (vec2 v z) = ell * g.inner x v z)
    (hright : ∀ z : TangentSpace I x,
      A x (vec2 z v) = ell * g.inner x z v) :
    laplacian (leviCivitaConnection g) g
        (fun y =>
          (A + (-ell) • metricTensorField g) y (vec2 (V y) (V y))) x =
      tensorHeat0SMetricAt g (iterCov g 2 A 2 x) (vec2 v v) := by
  let cov := leviCivitaConnection g
  let B : TensorField.Coordinates.Field.Tensor0SField (I := I) (M := M) ∞ 2 :=
    A + (-ell) • metricTensorField g
  let f : M → ℝ := fun y => B y (vec2 (V y) (V y))
  have hcovInf :
      CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
        (∞ : WithTop ℕ∞) :=
    leviCivitaConnection_contMDiffCovariantDerivativeLocally g
  have hcovOne :
      CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
        (1 : WithTop ℕ∞) :=
    leviCivitaConnection_contMDiffCovariantDerivativeLocally_one g
  have hmc : IsMetricCompatible cov g :=
    leviCivitaConnection_isMetricCompatible g
  have hrealA :
      TensorNabla.Iterated.TotalNabla0SRealizes (I := I) 2 cov A (iterCov g 2 A 1) := by
    exact Metric.Convergence.iterCov_realizes g A 0
  have hrealMetric :
      TensorNabla.Iterated.TotalNabla0SRealizes (I := I) 2 cov (metricTensorField g)
        (0 : TensorField.Coordinates.Field.Tensor0SField (I := I) (M := M) ∞ 3) :=
    zero_realizes_metric cov g hmc
  have hrealB :
      TensorNabla.Iterated.TotalNabla0SRealizes (I := I) 2 cov B (iterCov g 2 A 1) := by
    simpa only [B, smul_zero, add_zero] using
      (TensorNabla.Iterated.TotalNabla0SRealizes.add hrealA
        (TensorNabla.Iterated.TotalNabla0SRealizes.smul (-ell) hrealMetric))
  have hrealSecond :
      TensorNabla.Iterated.TotalNabla0SRealizes (I := I) 3 cov
        (iterCov g 2 A 1) (iterCov g 2 A 2) := by
    exact Metric.Convergence.iterCov_realizes g A 1
  have hkerL : ∀ z : TangentSpace I x, B x (vec2 v z) = 0 := by
    intro z
    change A x (vec2 v z) +
      (-ell) * metricTensorField g x (vec2 v z) = 0
    rw [hleft z]
    simp only [metricTensorField_apply]
    change ell * g.inner x v z + (-ell) * g.inner x v z = 0
    ring
  have hkerR : ∀ z : TangentSpace I x, B x (vec2 z v) = 0 := by
    intro z
    change A x (vec2 z v) +
      (-ell) * metricTensorField g x (vec2 z v) = 0
    rw [hright z]
    simp only [metricTensorField_apply]
    change ell * g.inner x z v + (-ell) * g.inner x z v = 0
    ring
  have hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f := by
    let slots :
        Fin 2 → ContMDiffSection I E ∞ (TangentSpace I : M → Type _) :=
      fun _ => V
    simpa only [f, slots, vec2_self_eq_const] using
      TensorField.Multilinear.Bundle.contMDiff_tensor0SField_apply B slots
  have hAreg :
      ∀ Y : ContMDiffSection I E ∞ (TangentSpace I : M → Type _),
        ContMDiffAt I (I.prod 𝓘(ℝ, E)) (1 : WithTop ℕ∞)
          (fun y =>
            (⟨y, (cov (fun z => V z) y) (Y y)⟩ :
              TotalSpace E (TangentSpace I : M → Type _))) x := by
    intro Y
    exact CovariantDerivative.smoothSections_cov_contMDiffAt_one
      cov hcovOne Y V x
  have hslots :=
    nabla2Eval_hess_slots (I := I)
      hrealB hrealSecond V hV hcovV hkerL hkerR
      (duSec_realizes f hf)
      (hessianSec_realizesAt cov hcovInf f hf x)
      hAreg
  have hlap :=
    scalarLap_smooth cov hcovInf g hmc (x := x) f hf
  have htrace :=
    lapTrace_of_slots cov g f (iterCov g 2 A 2 x)
      (vec2 v v) (hessianSec cov hcovInf f hf x) hlap hslots
  simpa only [f, B, tensorHeat0SMetricAt_apply] using htrace.symm

end DifferentialGeometry.Geometry.Operator
