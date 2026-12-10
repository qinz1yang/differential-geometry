module

public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Sobolev.NumeratorRegularity
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.ZeroExtension
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Countable.Defs
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.IteratedRegularity




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Analysis.Elliptic

open DifferentialGeometry.Analysis.Sobolev.Euclidean

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [CompleteSpace E] in
theorem eigenvectorChartIteratedStep_memWkp_K_two
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (m K : ℕ)
    (dirs : Fin m → Fin (Module.finrank ℝ E))
    {fChartEffectivePrev : EuclN → ℝ}
    (l : Fin (Module.finrank ℝ E))
    (h_comp : MemWkp (d := Module.finrank ℝ E) (m + 2 + K) 2
      (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀)
      (chartTargetEuclid (I := I) (M := M) α))
    (h_prev_memWkp_succ :
      MemWkp (d := Module.finrank ℝ E) (K + 1) 2 fChartEffectivePrev
        (chartTargetEuclid (I := I) (M := M) α))
    (h_prev_ae_zero : fChartEffectivePrev =ᵐ[(volume : Measure EuclN).restrict
      (chartTargetEuclid (I := I) (M := M) α \
        chartPouKernel (I := I) (M := M) α)]
      (fun _ => (0 : ℝ))) :
    MemWkp (d := Module.finrank ℝ E) K 2
      (eigenvectorChartIteratedStep (I := I) (M := M)
        g r s i α P₀ m dirs fChartEffectivePrev l)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  set Q : EuclN → ℝ := fun y =>
    RightHandSide.Differentiated.eigenvectorChartRHSDiffNumerator (I := I) (M := M)
      g r s i α P₀ m (Fin.snoc dirs l) fChartEffectivePrev y /
    densityOnEuclid (I := I) g α y with hQ_def
  have h_step_eq :
      eigenvectorChartIteratedStep (I := I) (M := M)
        g r s i α P₀ m dirs fChartEffectivePrev l =
      Set.indicator (chartPouKernel (I := I) (M := M) α) Q := by
    unfold eigenvectorChartIteratedStep
    have h_num := eigenvectorChartIteratedStepNumerator_eq_rhsDiffNumerator
      (I := I) (M := M) g r s i α P₀ m dirs fChartEffectivePrev l
    funext y
    simp only [hQ_def]
    rw [h_num]
  have hQ_memWkp : MemWkp (d := Module.finrank ℝ E) K 2 Q
      (chartTargetEuclid (I := I) (M := M) α) :=
    RightHandSide.Differentiated.Sobolev.eigenvectorChartRHSDiffNumerator_div_density_memWkp (I := I) (M := M)
      g r s i α P₀ m K (Fin.snoc dirs l)
      h_comp h_prev_memWkp_succ h_prev_ae_zero
  have hQ_ae_zero : Q =ᵐ[(volume : Measure EuclN).restrict
      (chartTargetEuclid (I := I) (M := M) α \
        chartPouKernel (I := I) (M := M) α)]
      (fun _ : EuclN => (0 : ℝ)) :=
    RightHandSide.Differentiated.Sobolev.eigenvectorChartRHSDiffNumerator_div_density_ae_zero_off_chartPouKernel
      (I := I) (M := M) g r s i α P₀ m (Fin.snoc dirs l)
      h_prev_ae_zero
  have h_indicator_mem : MemWkp (d := Module.finrank ℝ E) K 2
      (Set.indicator (chartPouKernel (I := I) (M := M) α) Q)
      (chartTargetEuclid (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.memWkp_indicator_of_ae_eq_zero_off
      (d := Module.finrank ℝ E) (k := K) (p := 2) (by norm_num)
      (chartTargetEuclid_isOpen (I := I) (M := M) α)
      (chartPouKernel_measurableSet (I := I) (M := M) α) hQ_memWkp hQ_ae_zero
  rw [h_step_eq]
  exact h_indicator_mem

omit [CompleteSpace E] in
theorem eigenvectorChartIteratedStep_memW1p_two
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (m : ℕ)
    (dirs : Fin m → Fin (Module.finrank ℝ E))
    {fChartEffectivePrev : EuclN → ℝ}
    (l : Fin (Module.finrank ℝ E))
    (h_comp : MemWkp (d := Module.finrank ℝ E) (m + 3) 2
      (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀)
      (chartTargetEuclid (I := I) (M := M) α))
    (h_prev_memWkp_two :
      MemWkp (d := Module.finrank ℝ E) 2 2 fChartEffectivePrev
        (chartTargetEuclid (I := I) (M := M) α))
    (h_prev_ae_zero : fChartEffectivePrev =ᵐ[(volume : Measure EuclN).restrict
      (chartTargetEuclid (I := I) (M := M) α \
        chartPouKernel (I := I) (M := M) α)]
      (fun _ => (0 : ℝ))) :
    DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
      (eigenvectorChartIteratedStep (I := I) (M := M)
        g r s i α P₀ m dirs fChartEffectivePrev l)
      (chartTargetEuclid (I := I) (M := M) α) := by
  have h_prev_memWkp_succ : MemWkp (d := Module.finrank ℝ E) (1 + 1) 2
      fChartEffectivePrev (chartTargetEuclid (I := I) (M := M) α) := by
    have h_eq : (1 + 1 : ℕ) = 2 := by norm_num
    rw [h_eq]; exact h_prev_memWkp_two
  have h_comp' : MemWkp (d := Module.finrank ℝ E) (m + 2 + 1) 2
      (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀)
      (chartTargetEuclid (I := I) (M := M) α) := by
    have h_eq : m + 2 + 1 = m + 3 := by ring
    rw [h_eq]; exact h_comp
  have h_mem := eigenvectorChartIteratedStep_memWkp_K_two (I := I) (M := M)
    g r s i α P₀ m 1 dirs (fChartEffectivePrev := fChartEffectivePrev) l
    h_comp' h_prev_memWkp_succ h_prev_ae_zero
  rw [MemWkp.one_iff_memW1p] at h_mem
  exact h_mem




end DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.IteratedRegularity

end
