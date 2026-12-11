module

public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Defs
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.VariationalIdentity.Basic
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.VariationalIdentity.LeibnizCommutator
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Countable.Defs
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature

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
open DifferentialGeometry.Analysis.Elliptic.Regularity.ChartBilinear.H1Compl
open DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.Differentiated
open DifferentialGeometry.Analysis.Sobolev.Chart
  hiding chartTargetEuclid chartTargetEuclid_isOpen
open DifferentialGeometry.Analysis.Sobolev.Euclidean

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

structure EigenvectorIteratedTensorChartBilinearData
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (m : ℕ) where
  directions : Fin m → Fin (Module.finrank ℝ E)
  diffChartForcing : EuclN → ℝ
  fChartEffective_memLp_weighted :
    MemLp diffChartForcing 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α))
  m_diff_variational_identity :
    ∀ ψ : EuclN → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α →
      (∫ y in chartTargetEuclid (I := I) (M := M) α,
        (∑ a : Fin (Module.finrank ℝ E),
          ∑ b : Fin (Module.finrank ℝ E),
            weightedInvGramOnEuclid (I := I) g α a b y *
              RightHandSide.Differentiated.eigenvectorChartIteratedPartial (I := I) (M := M)
                g r s i α P₀ (m + 1) (Fin.cons a directions) y *
              (fderiv ℝ ψ y) (EuclideanSpace.single b 1))
        ∂(volume : Measure EuclN)) +
      (∫ y in chartTargetEuclid (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y *
          RightHandSide.Differentiated.eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ m directions y * ψ y
        ∂(volume : Measure EuclN)) =
      ∫ y in chartTargetEuclid (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y * diffChartForcing y * ψ y
        ∂(volume : Measure EuclN)

namespace EigenvectorIteratedTensorChartBilinearData

def mkFromHypotheses
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    {i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s}
    {α : M} {P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s} {m : ℕ}
    (directions : Fin m → Fin (Module.finrank ℝ E))
    (diffChartForcing : EuclN → ℝ)
    (fChartEffective_memLp_weighted :
      MemLp diffChartForcing 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)))
    (m_diff_variational_identity :
      ∀ ψ : EuclN → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α →
        (∫ y in chartTargetEuclid (I := I) (M := M) α,
          (∑ a : Fin (Module.finrank ℝ E),
            ∑ b : Fin (Module.finrank ℝ E),
              weightedInvGramOnEuclid (I := I) g α a b y *
                RightHandSide.Differentiated.eigenvectorChartIteratedPartial (I := I) (M := M)
                  g r s i α P₀ (m + 1) (Fin.cons a directions) y *
                (fderiv ℝ ψ y) (EuclideanSpace.single b 1))
          ∂(volume : Measure EuclN)) +
        (∫ y in chartTargetEuclid (I := I) (M := M) α,
          densityOnEuclid (I := I) g α y *
            RightHandSide.Differentiated.eigenvectorChartIteratedPartial (I := I) (M := M)
              g r s i α P₀ m directions y * ψ y
          ∂(volume : Measure EuclN)) =
        ∫ y in chartTargetEuclid (I := I) (M := M) α,
          densityOnEuclid (I := I) g α y * diffChartForcing y * ψ y
          ∂(volume : Measure EuclN)) :
    EigenvectorIteratedTensorChartBilinearData (I := I) (M := M)
      g r s i α P₀ m :=
  { directions := directions
    diffChartForcing := diffChartForcing
    fChartEffective_memLp_weighted := fChartEffective_memLp_weighted
    m_diff_variational_identity := m_diff_variational_identity }

end EigenvectorIteratedTensorChartBilinearData

omit [CompleteSpace E] in
theorem eigenvectorChartIteratedPartial_memWkp_of_memWkp
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s)
    (m : ℕ) :
    ∀ (k : ℕ),
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) (k + m) 2
        (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀)
        (chartTargetEuclid (I := I) (M := M) α) →
      ∀ (dirs : Fin m → Fin (Module.finrank ℝ E)),
        DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
          (d := Module.finrank ℝ E) k 2
          (RightHandSide.Differentiated.eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ m dirs)
          (chartTargetEuclid (I := I) (M := M) α) := by
  induction m with
  | zero =>
      intro k h_parent _dirs
      simpa [RightHandSide.Differentiated.eigenvectorChartIteratedPartial_zero] using h_parent
  | succ m ih =>
      intro k h_parent dirs
      have h_parent' :
          DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
            (d := Module.finrank ℝ E) ((k + 1) + m) 2
            (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
              g r s i α P₀)
            (chartTargetEuclid (I := I) (M := M) α) := by
        have h_eq : (k + 1) + m = k + (m + 1) := by ring
        rw [h_eq]
        exact h_parent
      have h_inner :
          DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
            (d := Module.finrank ℝ E) (k + 1) 2
            (RightHandSide.Differentiated.eigenvectorChartIteratedPartial (I := I) (M := M)
              g r s i α P₀ m (Fin.init dirs))
            (chartTargetEuclid (I := I) (M := M) α) :=
        ih (k + 1) h_parent' (Fin.init dirs)
      have h_step := h_inner.chosenWeakPartial_mem (dirs (Fin.last m))
      rw [RightHandSide.Differentiated.eigenvectorChartIteratedPartial_succ]
      exact h_step

omit [CompleteSpace E] in
theorem eigenvectorChartIteratedPartial_memW1p_of_memWkp
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s)
    (m : ℕ)
    (h_parent : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) (m + 1) 2
      (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀)
      (chartTargetEuclid (I := I) (M := M) α))
    (dirs : Fin m → Fin (Module.finrank ℝ E)) :
    DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
      (RightHandSide.Differentiated.eigenvectorChartIteratedPartial (I := I) (M := M)
        g r s i α P₀ m dirs)
      (chartTargetEuclid (I := I) (M := M) α) := by
  have h_parent' :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) (1 + m) 2
        (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀)
        (chartTargetEuclid (I := I) (M := M) α) := by
    have h_eq : 1 + m = m + 1 := Nat.add_comm 1 m
    rw [h_eq]
    exact h_parent
  have h_memWkp_1 :=
    eigenvectorChartIteratedPartial_memWkp_of_memWkp
      (I := I) (M := M) g r s i α P₀ m 1 h_parent' dirs
  rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.one_iff_memW1p]
    at h_memWkp_1
  exact h_memWkp_1

omit [CompleteSpace E] in
theorem eigenvector_per_pair_ibp
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s)
    (m : ℕ)
    (dirs : Fin m → Fin (Module.finrank ℝ E))
    (h_parent : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) (m + 1) 2
      (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀)
      (chartTargetEuclid (I := I) (M := M) α))
    {φ : EuclN → ℝ}
    (hφ_chart : ContDiffOn ℝ (⊤ : ℕ∞) φ
      (chartTargetEuclid (I := I) (M := M) α))
    {ψ : EuclN → ℝ} (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α)
    (l : Fin (Module.finrank ℝ E)) :
    (∫ y in chartTargetEuclid (I := I) (M := M) α,
        φ y *
        RightHandSide.Differentiated.eigenvectorChartIteratedPartial (I := I) (M := M)
          g r s i α P₀ m dirs y *
        (fderiv ℝ ψ y) (EuclideanSpace.single l 1)
        ∂(volume : Measure EuclN))
    = -((∫ y in chartTargetEuclid (I := I) (M := M) α,
          (fderiv ℝ φ y) (EuclideanSpace.single l 1) *
          RightHandSide.Differentiated.eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ m dirs y *
          ψ y
          ∂(volume : Measure EuclN))
      + (∫ y in chartTargetEuclid (I := I) (M := M) α,
          φ y *
          RightHandSide.Differentiated.eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ (m + 1) (Fin.snoc dirs l) y *
          ψ y
          ∂(volume : Measure EuclN))) := by
  classical
  have h_v_memW1p :
      DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
        (RightHandSide.Differentiated.eigenvectorChartIteratedPartial (I := I) (M := M)
          g r s i α P₀ m dirs)
        (chartTargetEuclid (I := I) (M := M) α) :=
    eigenvectorChartIteratedPartial_memW1p_of_memWkp
      (I := I) (M := M) g r s i α P₀ m h_parent dirs
  have h_w_eq :
      RightHandSide.Differentiated.eigenvectorChartIteratedPartial (I := I) (M := M)
          g r s i α P₀ (m + 1) (Fin.snoc dirs l) =
        chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 l
          (RightHandSide.Differentiated.eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ m dirs)
          (chartTargetEuclid (I := I) (M := M) α) := by
    rw [RightHandSide.Differentiated.eigenvectorChartIteratedPartial_succ]
    have h_last : Fin.snoc (α := fun _ => Fin (Module.finrank ℝ E)) dirs l
        (Fin.last m) = l := by simp
    have h_initial : Fin.init (Fin.snoc (α := fun _ => Fin (Module.finrank ℝ E))
        dirs l) = dirs := by simp
    rw [h_last, h_initial]
  have h_ibp :=
    VariationalIdentity.chartTarget_integral_mul_fderiv_eq_neg_add_chosenWeakPartial (I := I) (M := M) (α := α) h_v_memW1p hφ_chart
      hψ_smooth hψ_cs hψ_support l
  rw [h_w_eq]
  exact h_ibp

def eigenvectorChartIteratedStepNumerator
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (m : ℕ)
    (dirs : Fin m → Fin (Module.finrank ℝ E))
    (fChartEffectivePrev : EuclN → ℝ)
    (l : Fin (Module.finrank ℝ E))
    (y : EuclN) : ℝ :=
  (∑ a : Fin (Module.finrank ℝ E),
    ∑ b : Fin (Module.finrank ℝ E),
      (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α a b l) y)
          (EuclideanSpace.single b 1) *
        RightHandSide.Differentiated.eigenvectorChartIteratedPartial (I := I) (M := M)
          g r s i α P₀ (m + 1) (Fin.cons a dirs) y)
  + (∑ a : Fin (Module.finrank ℝ E),
      ∑ b : Fin (Module.finrank ℝ E),
        weightedInvGramDerivOnEuclid (I := I) g α a b l y *
          chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 b
            (RightHandSide.Differentiated.eigenvectorChartIteratedPartial (I := I) (M := M)
              g r s i α P₀ (m + 1) (Fin.cons a dirs))
            (chartTargetEuclid (I := I) (M := M) α) y)
  - densityDerivOnEuclid (I := I) g α l y *
      RightHandSide.Differentiated.eigenvectorChartIteratedPartial (I := I) (M := M)
        g r s i α P₀ m dirs y
  + densityDerivOnEuclid (I := I) g α l y * fChartEffectivePrev y
  + densityOnEuclid (I := I) g α y *
      chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 l
        fChartEffectivePrev (chartTargetEuclid (I := I) (M := M) α) y

omit [CompleteSpace E] in
theorem eigenvectorChartIteratedStepNumerator_eq_rhsDiffNumerator
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (m : ℕ)
    (dirs : Fin m → Fin (Module.finrank ℝ E))
    (fChartEffectivePrev : EuclN → ℝ)
    (l : Fin (Module.finrank ℝ E)) :
    eigenvectorChartIteratedStepNumerator (I := I) (M := M)
        g r s i α P₀ m dirs fChartEffectivePrev l =
      RightHandSide.Differentiated.eigenvectorChartRHSDiffNumerator (I := I) (M := M)
        g r s i α P₀ m (Fin.snoc dirs l) fChartEffectivePrev := by
  classical
  funext y
  have h_last : Fin.snoc (α := fun _ => Fin (Module.finrank ℝ E)) dirs l
      (Fin.last m) = l := by simp
  have h_initial : Fin.init (Fin.snoc (α := fun _ => Fin (Module.finrank ℝ E))
      dirs l) = dirs := by simp
  unfold eigenvectorChartIteratedStepNumerator
    RightHandSide.Differentiated.eigenvectorChartRHSDiffNumerator
  rw [h_last, h_initial]

def eigenvectorChartIteratedStep
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (m : ℕ)
    (dirs : Fin m → Fin (Module.finrank ℝ E))
    (fChartEffectivePrev : EuclN → ℝ)
    (l : Fin (Module.finrank ℝ E)) : EuclN → ℝ :=
  Set.indicator (chartPouKernel (I := I) (M := M) α)
    (fun y => eigenvectorChartIteratedStepNumerator
        (I := I) (M := M) g r s i α P₀ m dirs fChartEffectivePrev l y /
      densityOnEuclid (I := I) g α y)

omit [CompleteSpace E] in
theorem eigenvectorChartIteratedStep_eq_rhsDiff_succ
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (m : ℕ)
    (dirs : Fin m → Fin (Module.finrank ℝ E))
    (l : Fin (Module.finrank ℝ E)) :
    eigenvectorChartIteratedStep (I := I) (M := M)
        g r s i α P₀ m dirs
        (RightHandSide.Differentiated.eigenvectorChartRHSDiff (I := I) (M := M)
          g r s i α P₀ m dirs) l =
      RightHandSide.Differentiated.eigenvectorChartRHSDiff (I := I) (M := M)
        g r s i α P₀ (m + 1) (Fin.snoc dirs l) := by
  classical
  rw [RightHandSide.Differentiated.eigenvectorChartRHSDiff_succ]
  unfold eigenvectorChartIteratedStep
  have h_initial : Fin.init (Fin.snoc (α := fun _ => Fin (Module.finrank ℝ E))
      dirs l) = dirs := by simp
  have h_num := eigenvectorChartIteratedStepNumerator_eq_rhsDiffNumerator
    (I := I) (M := M) g r s i α P₀ m dirs
    (RightHandSide.Differentiated.eigenvectorChartRHSDiff (I := I) (M := M) g r s i α P₀ m dirs) l
  rw [h_num, h_initial]

omit [CompleteSpace E] in
theorem eigenvectorChartIteratedStep_eq_zero_off_chartPouKernel
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (m : ℕ)
    (dirs : Fin m → Fin (Module.finrank ℝ E))
    (fChartEffectivePrev : EuclN → ℝ)
    (l : Fin (Module.finrank ℝ E))
    {y : EuclN} (hy : y ∉ chartPouKernel (I := I) (M := M) α) :
    eigenvectorChartIteratedStep (I := I) (M := M)
        g r s i α P₀ m dirs fChartEffectivePrev l y = 0 := by
  rw [eigenvectorChartIteratedStep, Set.indicator_of_notMem hy]


omit [CompleteSpace E] in
theorem eigenvectorChartIteratedStep_memLp_two_weighted
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (m : ℕ)
    (dirs : Fin m → Fin (Module.finrank ℝ E))
    {fChartEffectivePrev : EuclN → ℝ}
    (h_prev : MemLp fChartEffectivePrev 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)))
    (l : Fin (Module.finrank ℝ E)) :
    MemLp (eigenvectorChartIteratedStep (I := I) (M := M)
        g r s i α P₀ m dirs fChartEffectivePrev l) 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)) := by
  classical
  set K : Set EuclN := chartPouKernel (I := I) (M := M) α with hK_def
  have hK_compact : IsCompact K := chartPouKernel_isCompact (I := I) (M := M) α
  have hK_meas : MeasurableSet K :=
    chartPouKernel_measurableSet (I := I) (M := M) α
  have hK_in : K ⊆ chartTargetEuclid (I := I) (M := M) α :=
    chartPouKernel_subset_chartTargetEuclid (I := I) (M := M) α
  have h_num : MemLp (fun y => RightHandSide.Differentiated.eigenvectorChartRHSDiffNumerator
      (I := I) (M := M) g r s i α P₀ m (Fin.snoc dirs l)
      fChartEffectivePrev y) 2
      ((volume : Measure EuclN).restrict K) :=
    RightHandSide.Differentiated.eigenvectorChartRHSDiffNumerator_memLp_volume_compact
      (I := I) (M := M) g r s i α P₀ m (Fin.snoc dirs l) h_prev
  have h_div : MemLp (fun y => eigenvectorChartIteratedStepNumerator
      (I := I) (M := M) g r s i α P₀ m dirs fChartEffectivePrev l y /
      densityOnEuclid (I := I) g α y) 2
      ((volume : Measure EuclN).restrict K) := by
    have h_eq : (fun y => eigenvectorChartIteratedStepNumerator
        (I := I) (M := M) g r s i α P₀ m dirs fChartEffectivePrev l y /
        densityOnEuclid (I := I) g α y) =
        fun y => (1 / densityOnEuclid (I := I) g α y) *
          RightHandSide.Differentiated.eigenvectorChartRHSDiffNumerator (I := I) (M := M)
            g r s i α P₀ m (Fin.snoc dirs l) fChartEffectivePrev y := by
      funext y
      rw [eigenvectorChartIteratedStepNumerator_eq_rhsDiffNumerator]
      rw [one_div, mul_comm, ← div_eq_mul_inv]
    rw [h_eq]
    exact RightHandSide.Differentiated.memLp_volume_compact_contDiffOn_mul (I := I) (M := M) α
      (one_div_densityOnEuclid_contDiffOn (I := I) (M := M) g α)
      hK_compact hK_meas hK_in h_num
  have h_plain : MemLp (eigenvectorChartIteratedStep (I := I) (M := M)
      g r s i α P₀ m dirs fChartEffectivePrev l) 2
      ((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)) := by
    rw [eigenvectorChartIteratedStep, memLp_indicator_iff_restrict hK_meas.nullMeasurableSet]
    have h_double : ((volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α)).restrict K =
        (volume : Measure EuclN).restrict K := by
      rw [Measure.restrict_restrict hK_meas]
      congr 1
      exact Set.inter_eq_self_of_subset_left hK_in
    rw [h_double]
    exact h_div
  refine EnergyBound.memLp_chartPulledWeightedMeasure_of_memLp_volume_of_ae_zero_off_compact
    (I := I) (M := M) g α hK_compact hK_meas hK_in
    (Filter.Eventually.of_forall (fun y hy =>
      eigenvectorChartIteratedStep_eq_zero_off_chartPouKernel
        (I := I) (M := M) g r s i α P₀ m dirs fChartEffectivePrev l hy))
    h_plain

omit [CompleteSpace E] in
private lemma eigenvectorChartIteratedPartial_one_cons_elim0_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s)
    (a : Fin (Module.finrank ℝ E)) :
    RightHandSide.Differentiated.eigenvectorChartIteratedPartial (I := I) (M := M)
        g r s i α P₀ 1 (Fin.cons a Fin.elim0) =
      chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 a
        (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀)
        (chartTargetEuclid (I := I) (M := M) α) := by
  rw [RightHandSide.Differentiated.eigenvectorChartIteratedPartial_succ,
    RightHandSide.Differentiated.eigenvectorChartIteratedPartial_zero]
  rfl

omit [CompleteSpace E] in
private lemma eigenvectorChartWeakPartial_ae_eq_iteratedPartial_one
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s)
    (a : Fin (Module.finrank ℝ E)) :
    ChartPartial.eigenvectorChartWeakPartial (I := I) (M := M) g r s i α P₀ a
      =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)]
      RightHandSide.Differentiated.eigenvectorChartIteratedPartial (I := I) (M := M)
        g r s i α P₀ 1 (Fin.cons a Fin.elim0) := by
  classical
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hΩ_def
  have hΩ_open : IsOpen Ω := chartTargetEuclid_isOpen (I := I) (M := M) α
  have h_wp_isWeak : ∀ k : Fin (Module.finrank ℝ E),
      DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) k
        (ChartPartial.eigenvectorChartWeakPartial (I := I) (M := M)
          g r s i α P₀ k)
        (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
          g r s i α P₀)
        Ω :=
    fun k => ChartPartial.eigenvectorChartWeakPartial_hasWeakPartialDeriv
      (I := I) (M := M) g r s i α P₀ k
  have h_wp_memLp : ∀ k : Fin (Module.finrank ℝ E),
      MemLp (ChartPartial.eigenvectorChartWeakPartial (I := I) (M := M)
        g r s i α P₀ k) 2 ((volume : Measure EuclN).restrict Ω) :=
    fun k => Lp.memLp (ChartPartial.eigenvectorChartPartialLp (I := I) (M := M)
      g r s i α P₀ k)
  have h_comp_memLp :
      MemLp (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
        g r s i α P₀) 2 ((volume : Measure EuclN).restrict Ω) :=
    RightHandSide.Differentiated.eigenvectorChartComponentFun_memLp_volume
      (I := I) (M := M) g r s i α P₀
  have h_comp_memW1p :
      DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
        (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
          g r s i α P₀) Ω :=
    ⟨h_comp_memLp, fun k => ⟨_, h_wp_memLp k, h_wp_isWeak k⟩⟩
  have h_iter_isWeak :
      DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) a
        (RightHandSide.Differentiated.eigenvectorChartIteratedPartial (I := I) (M := M)
          g r s i α P₀ 1 (Fin.cons a Fin.elim0))
        (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
          g r s i α P₀) Ω := by
    rw [eigenvectorChartIteratedPartial_one_cons_elim0_eq]
    exact chosenWeakPartialOrZero_isWeakPartial_of_mem h_comp_memW1p a
  have h_wp_local : MeasureTheory.LocallyIntegrable
      (ChartPartial.eigenvectorChartWeakPartial (I := I) (M := M)
        g r s i α P₀ a)
      ((volume : Measure EuclN).restrict Ω) :=
    (h_wp_memLp a).locallyIntegrable (by norm_num)
  have h_iter_local : MeasureTheory.LocallyIntegrable
      (RightHandSide.Differentiated.eigenvectorChartIteratedPartial (I := I) (M := M)
        g r s i α P₀ 1 (Fin.cons a Fin.elim0))
      ((volume : Measure EuclN).restrict Ω) := by
    rw [eigenvectorChartIteratedPartial_one_cons_elim0_eq]
    exact (chosenWeakPartialOrZero_memLp_of_mem h_comp_memW1p a).locallyIntegrable
      (by norm_num)
  exact DeGiorgi.HasWeakPartialDeriv.ae_eq hΩ_open
    (h_wp_isWeak a) h_iter_isWeak h_wp_local h_iter_local

namespace EigenvectorIteratedTensorChartBilinearData

open DifferentialGeometry.Analysis.Spectral in
def ofBase
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) :
    EigenvectorIteratedTensorChartBilinearData (I := I) (M := M)
      g r s i α P₀ 0 where
  directions := Fin.elim0
  diffChartForcing := RightHandSide.Chart.eigenvectorChartRHS (I := I) (M := M) g r s i α P₀
  fChartEffective_memLp_weighted :=
    RightHandSide.Chart.eigenvectorChartRHS_memLp_weighted (I := I) (M := M)
      g r s i α P₀
  m_diff_variational_identity := by
    classical
    intro ψ hψ_smooth hψ_cs hψ_support
    have h_id := VariationalIdentity.eigenvectorChartVariationalIdentity (I := I) (M := M)
      g r s i α P₀ hψ_smooth hψ_cs hψ_support
    have h_principal_eq :
        ∫ y in chartTargetEuclid (I := I) (M := M) α,
          (∑ a : Fin (Module.finrank ℝ E),
            ∑ b : Fin (Module.finrank ℝ E),
              weightedInvGramOnEuclid (I := I) g α a b y *
                RightHandSide.Differentiated.eigenvectorChartIteratedPartial (I := I) (M := M)
                  g r s i α P₀ 1 (Fin.cons a Fin.elim0) y *
                (fderiv ℝ ψ y) (EuclideanSpace.single b 1))
          ∂(volume : Measure EuclN) =
        ∫ y in chartTargetEuclid (I := I) (M := M) α,
          (∑ a : Fin (Module.finrank ℝ E),
            ∑ b : Fin (Module.finrank ℝ E),
              weightedInvGramOnEuclid (I := I) g α a b y *
                ChartPartial.eigenvectorChartWeakPartial (I := I) (M := M)
                  g r s i α P₀ a y *
                (fderiv ℝ ψ y) (EuclideanSpace.single b 1))
          ∂(volume : Measure EuclN) := by
      refine MeasureTheory.integral_congr_ae ?_
      have h_all_ae :
          ∀ᵐ y ∂((volume : Measure EuclN).restrict
              (chartTargetEuclid (I := I) (M := M) α)),
            ∀ a : Fin (Module.finrank ℝ E),
              ChartPartial.eigenvectorChartWeakPartial (I := I) (M := M)
                g r s i α P₀ a y =
              RightHandSide.Differentiated.eigenvectorChartIteratedPartial (I := I) (M := M)
                g r s i α P₀ 1 (Fin.cons a Fin.elim0) y := by
        rw [Filter.eventually_all]
        intro a
        exact eigenvectorChartWeakPartial_ae_eq_iteratedPartial_one
          (I := I) (M := M) g r s i α P₀ a
      filter_upwards [h_all_ae] with y hy
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
      rw [hy a]
    have h_mass_eq :
        ∫ y in chartTargetEuclid (I := I) (M := M) α,
          densityOnEuclid (I := I) g α y *
            RightHandSide.Differentiated.eigenvectorChartIteratedPartial (I := I) (M := M)
              g r s i α P₀ 0 Fin.elim0 y * ψ y
          ∂(volume : Measure EuclN) =
        ∫ y in chartTargetEuclid (I := I) (M := M) α,
          densityOnEuclid (I := I) g α y *
            ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
              (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i)
              α P₀ : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
              EuclN → ℝ) y * ψ y
          ∂(volume : Measure EuclN) := rfl
    rw [h_principal_eq, h_mass_eq]
    exact h_id

end EigenvectorIteratedTensorChartBilinearData




end DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.IteratedRegularity

end
