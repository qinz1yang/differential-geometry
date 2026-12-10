module

public import DifferentialGeometry.Analysis.Sobolev.Tensor.Chart.Locality
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Countable.Defs
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators

namespace DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity




open DifferentialGeometry.Analysis.Integration.L2.Hilbert
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Sobolev.Tensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable (g : SmoothRiemannianMetric I M) (r s : ℕ)
  (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)

omit [CompleteSpace E] in
theorem eigenvectorSmooth_tensorChartComp_aeEq_chartComponentFun
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    tensorChartComp (I := I) (M := M) g r s
        (SmoothRepresentative.eigenvectorSmooth (I := I) (M := M) g r s i) α Idx Jdx
      =ᵐ[(volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α)]
      RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M) g r s i α
        (Idx, Jdx) := by
  have h_smooth_ae :
      ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
          ((SmoothRepresentative.eigenvectorSmooth (I := I) (M := M) g r s i :
            TensorL2 r s g)) α (Idx, Jdx) :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ)
        =ᵐ[chartLebesgueMeasure (I := I) (M := M) α]
      DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponent (I := I) (M := M) g r s
        (SmoothRepresentative.eigenvectorSmooth (I := I) (M := M) g r s i) α
        (Idx, Jdx).1 (Idx, Jdx).2 :=
    Integration.L2.Tensor.tensorL2ChartComponent_smoothToTensorL2_coeFn (I := I) (M := M) g r s
      (SmoothRepresentative.eigenvectorSmooth (I := I) (M := M) g r s i) α (Idx, Jdx)
  have h_toL2 :
      (SmoothRepresentative.eigenvectorSmooth (I := I) (M := M) g r s i :
          TensorL2 r s g) =
        Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M)
            g r s) i :=
    SmoothRepresentative.eigenvectorSmooth_toL2 (I := I) (M := M) g r s i
  have h_fun_def :
      RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M) g r s i α
          (Idx, Jdx) =
        ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
            (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i) α
            (Idx, Jdx) :
            Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) := rfl
  have h_oriented :
      DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponent (I := I) (M := M) g r s
          (SmoothRepresentative.eigenvectorSmooth (I := I) (M := M) g r s i) α
          (Idx, Jdx).1 (Idx, Jdx).2
        =ᵐ[(volume : Measure EuclN).restrict
            (chartTargetEuclid (I := I) (M := M) α)]
      RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M) g r s i α
        (Idx, Jdx) := by
    rw [h_fun_def, ← h_toL2]
    exact h_smooth_ae.symm
  exact h_oriented

omit [CompleteSpace E] in
theorem tensorEigenvector_memWtwokTwo
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s) (k : ℕ) :
    MemWtwokTwo (I := I) (M := M) g k
      (SmoothRepresentative.eigenvectorSmooth (I := I) (M := M) g r s i) := by
  refine MemWtwokTwo_of_forall_finset_memWkp (I := I) (M := M) g k
    (SmoothRepresentative.eigenvectorSmooth (I := I) (M := M) g r s i)
    (fun α _hα Idx Jdx => ?_)
  have h_fun_memWkp :
      MemWkp (d := Module.finrank ℝ E) (2 * k) 2
        (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M) g r s i α
          (Idx, Jdx))
        (chartTargetEuclid (I := I) (M := M) α) :=
    eigenvector_chartComponent_memWkp_arbitrary (I := I) (M := M)
      g r s i (2 * k) α (Idx, Jdx)
  have h_ae :
      tensorChartComp (I := I) (M := M) g r s
          (SmoothRepresentative.eigenvectorSmooth (I := I) (M := M) g r s i) α Idx Jdx
        =ᵐ[(volume : Measure EuclN).restrict
            (chartTargetEuclid (I := I) (M := M) α)]
      RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M) g r s i α
        (Idx, Jdx) :=
    eigenvectorSmooth_tensorChartComp_aeEq_chartComponentFun
      (I := I) (M := M) g r s i α Idx Jdx
  exact (MemWkp_congr_ae (d := Module.finrank ℝ E)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (chartTargetEuclid_isOpen (I := I) (M := M) α) h_ae).mpr h_fun_memWkp




end DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity

end
