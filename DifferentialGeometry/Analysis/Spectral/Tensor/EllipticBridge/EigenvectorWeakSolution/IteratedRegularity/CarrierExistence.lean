module

public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.IteratedRegularity.VariationalStep
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Sobolev.Regularity
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Countable.Defs
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section

open DifferentialGeometry.Analysis.Spectral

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
open DifferentialGeometry.Analysis.Sobolev.Chart
  hiding chartTargetEuclid chartTargetEuclid_isOpen
open DifferentialGeometry.Analysis.Sobolev.Euclidean

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [CompleteSpace E] in
lemma eigenvectorChartRHSDiff_ae_zero_off_chartPouKernel
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s)
    (m : ℕ) (l : Fin m → Fin (Module.finrank ℝ E)) :
    RightHandSide.Differentiated.eigenvectorChartRHSDiff (I := I) (M := M) g r s i α P₀ m l
      =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α \
          chartPouKernel (I := I) (M := M) α)] (fun _ : EuclN => (0 : ℝ)) := by
  cases m with
  | zero =>
      rw [RightHandSide.Differentiated.eigenvectorChartRHSDiff_zero]
      exact eigenvectorChartRHS_ae_zero_off_chartPouKernel
        (I := I) (M := M) g r s i α P₀
  | succ m =>
      have hV_meas : MeasurableSet (chartTargetEuclid (I := I) (M := M) α \
          chartPouKernel (I := I) (M := M) α) :=
        (chartTargetEuclid_isOpen (I := I) (M := M) α).measurableSet.diff
          (chartPouKernel_measurableSet (I := I) (M := M) α)
      rw [Filter.EventuallyEq, ae_restrict_iff' hV_meas]
      refine Filter.Eventually.of_forall (fun y hy => ?_)
      exact RightHandSide.Differentiated.eigenvectorChartRHSDiff_succ_eq_zero_off_chartPouKernel
        (I := I) (M := M) g r s i α P₀ m l hy.2

open DifferentialGeometry.Analysis.Spectral in
omit [CompleteSpace E] in
theorem exists_eigenvectorIteratedCarrier
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (m : ℕ)
    (directions : Fin m → Fin (Module.finrank ℝ E))
    (h_pou : ∀ (j : ℕ), j < m → ∀ (β : M) (Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) (j + 2) 2
        (fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
            (Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
              (ChartPartial.eigenvectorResolvent (I := I) (M := M) g r s i))
            β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
        (chartTargetEuclid (I := I) (M := M) β)) :
    ∃ D : EigenvectorIteratedTensorChartBilinearData (I := I) (M := M)
        g r s i α P₀ m,
      D.directions = directions ∧
      D.diffChartForcing =
        RightHandSide.Differentiated.eigenvectorChartRHSDiff (I := I) (M := M)
          g r s i α P₀ m directions := by
  classical
  induction m with
  | zero =>
      refine ⟨EigenvectorIteratedTensorChartBilinearData.ofBase
        (I := I) (M := M) g r s i α P₀, ?_, ?_⟩
      · exact Subsingleton.elim _ _
      · rw [RightHandSide.Differentiated.eigenvectorChartRHSDiff_zero]
        rfl
  | succ m ih =>
      have h_pou_prev : ∀ (j : ℕ), j < m → ∀ (β : M)
          (Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s),
          MemWkp (d := Module.finrank ℝ E) (j + 2) 2
            (fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
                (Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                  (ChartPartial.eigenvectorResolvent (I := I) (M := M) g r s i))
                β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
              EuclN → ℝ) y)
            (chartTargetEuclid (I := I) (M := M) β) :=
        fun j hj => h_pou j (hj.trans (Nat.lt_succ_self m))
      obtain ⟨D_m, hD_m_dirs, hD_m_fChartEffective⟩ :=
        ih (Fin.init directions) h_pou_prev
      set l : Fin (Module.finrank ℝ E) := directions (Fin.last m) with hl_def
      have h_comp_m1 : MemWkp (d := Module.finrank ℝ E) (m + 1) 2
          (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
            g r s i α P₀)
          (chartTargetEuclid (I := I) (M := M) α) := by
        have h_pou_m : ∀ (β : M) (Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s),
            MemWkp (d := Module.finrank ℝ E) (m + 2) 2
              (fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
                  (Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                    (ChartPartial.eigenvectorResolvent (I := I) (M := M)
                      g r s i))
                  β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
                EuclN → ℝ) y)
              (chartTargetEuclid (I := I) (M := M) β) :=
          h_pou m (Nat.lt_succ_self m)
        have h_comp_m2 : MemWkp (d := Module.finrank ℝ E) (m + 2) 2
            (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
              g r s i α P₀)
            (chartTargetEuclid (I := I) (M := M) α) :=
          RightHandSide.Differentiated.Sobolev.eigenvectorChartComponentFun_memWkp_of_pou (I := I) (M := M)
            g r s i (m + 2) h_pou_m α P₀
        exact MemWkp.le_of_le (d := Module.finrank ℝ E)
          (by omega : m + 1 ≤ m + 2) h_comp_m2
      have h_comp_m2 : MemWkp (d := Module.finrank ℝ E) (m + 2) 2
          (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
            g r s i α P₀)
          (chartTargetEuclid (I := I) (M := M) α) :=
        RightHandSide.Differentiated.Sobolev.eigenvectorChartComponentFun_memWkp_of_pou (I := I) (M := M)
          g r s i (m + 2) (h_pou m (Nat.lt_succ_self m)) α P₀
      have h_fChartEffective_memW1p :
          DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2 D_m.diffChartForcing
            (chartTargetEuclid (I := I) (M := M) α) := by
        rw [hD_m_fChartEffective]
        exact RightHandSide.Differentiated.Sobolev.eigenvectorChartRHSDiff_memW1p (I := I) (M := M)
          g r s i α P₀ m (Fin.init directions)
          (h_pou m (Nat.lt_succ_self m))
      have h_fChartEffective_ae_zero :
          D_m.diffChartForcing =ᵐ[(volume : Measure EuclN).restrict
            (chartTargetEuclid (I := I) (M := M) α \
              chartPouKernel (I := I) (M := M) α)]
            (fun _ : EuclN => (0 : ℝ)) := by
        rw [hD_m_fChartEffective]
        exact eigenvectorChartRHSDiff_ae_zero_off_chartPouKernel
          (I := I) (M := M) g r s i α P₀ m (Fin.init directions)
      refine ⟨eigenvectorIteratedTensorChartBilinearDataStep
        (I := I) (M := M) g r s i α P₀ D_m l
        h_comp_m1 h_comp_m2 h_fChartEffective_memW1p h_fChartEffective_ae_zero, ?_, ?_⟩
      · change Fin.snoc D_m.directions l = directions
        rw [hD_m_dirs, hl_def]
        exact Fin.snoc_init_self directions
      · change eigenvectorChartIteratedStep (I := I) (M := M)
            g r s i α P₀ m D_m.directions D_m.diffChartForcing l =
          RightHandSide.Differentiated.eigenvectorChartRHSDiff (I := I) (M := M)
            g r s i α P₀ (m + 1) directions
        rw [hD_m_dirs, hD_m_fChartEffective]
        rw [eigenvectorChartIteratedStep_eq_rhsDiff_succ
          (I := I) (M := M) g r s i α P₀ m (Fin.init directions) l]
        rw [hl_def, Fin.snoc_init_self directions]




end DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.IteratedRegularity

end
