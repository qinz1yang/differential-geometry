module

public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.IteratedRegularity.CarrierExistence
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.IteratedRegularity.SecondOrderRegularity
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity.FirstOrderChartSobolev
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Countable.Defs
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section

open DifferentialGeometry.Analysis.Spectral

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity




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

section MainResults

omit [CompleteSpace E] in
private lemma resolventChartComponent_memWkp_of_componentFun
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s) (N : ℕ)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s)
    (h_comp : MemWkp (d := Module.finrank ℝ E) N 2
      (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀)
      (chartTargetEuclid (I := I) (M := M) α)) :
    MemWkp (d := Module.finrank ℝ E) N 2
      (fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
          (Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
            (ChartPartial.eigenvectorResolvent (I := I) (M := M) g r s i))
          α P₀ : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hΩ_def
  have hΩ_open : IsOpen Ω := chartTargetEuclid_isOpen (I := I) (M := M) α
  have h_chart_eq := ChartPartial.eigenvector_chartComponent_eq (I := I) (M := M)
    g r s i α P₀
  have h_ae :
      (fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
          (Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
            (ChartPartial.eigenvectorResolvent (I := I) (M := M) g r s i))
          α P₀ : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
        =ᵐ[(volume : Measure EuclN).restrict Ω]
      (fun y => i.fst.val *
        RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
          g r s i α P₀ y) := by
    have h_smul := Lp.coeFn_smul i.fst.val
      (Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
        (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M)
            g r s) i) α P₀)
    have hμ_ne : i.fst.val ≠ 0 := i.fst.val_ne_zero
    have h_back :
        i.fst.val •
            Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
              (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i)
              α P₀ =
          Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
            (Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
              (ChartPartial.eigenvectorResolvent (I := I) (M := M) g r s i))
            α P₀ := by
      rw [h_chart_eq, smul_smul, mul_inv_cancel₀ hμ_ne, one_smul]
    rw [h_back] at h_smul
    filter_upwards [h_smul] with y hy
    rw [hy, Pi.smul_apply, smul_eq_mul]
    rfl
  exact (MemWkp_congr_ae (d := Module.finrank ℝ E)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ_open h_ae).mpr
    (MemWkp.const_smul (d := Module.finrank ℝ E)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ_open h_comp i.fst.val)

omit [CompleteSpace E] in
private lemma eigenvector_chartComponent_memWkp_global
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) :
    MemWkp (d := Module.finrank ℝ E) 2 2
      (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  set K : Set EuclN := chartPouKernel (I := I) (M := M) α with hK_def
  have hK_compact : IsCompact K := chartPouKernel_isCompact (I := I) (M := M) α
  have hK_in : K ⊆ chartTargetEuclid (I := I) (M := M) α :=
    chartPouKernel_subset_chartTargetEuclid (I := I) (M := M) α
  have h_chart_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  obtain ⟨R_α, hR_α_pos, hR_α_subset⟩ :=
    hK_compact.exists_cthickening_subset_open h_chart_open hK_in
  set Ω'' : Set EuclN := Metric.thickening (R_α / 2) K with hΩ''_def
  have hΩ''_open : IsOpen Ω'' := Metric.isOpen_thickening
  have h_half_pos : 0 < R_α / 2 := by positivity
  have hK_in_Ω'' : K ⊆ Ω'' := Metric.self_subset_thickening h_half_pos K
  have h_closureΩ''_sub : closure Ω'' ⊆ Metric.cthickening (R_α / 2) K :=
    closure_minimal (Metric.thickening_subset_cthickening _ _)
      Metric.isClosed_cthickening
  have h_cthick_half_in_chart : Metric.cthickening (R_α / 2) K ⊆
      chartTargetEuclid (I := I) (M := M) α := by
    have hle : (R_α / 2) ≤ R_α := by linarith
    exact (Metric.cthickening_mono hle K).trans hR_α_subset
  have h_closureΩ''_in_chart :
      closure Ω'' ⊆ chartTargetEuclid (I := I) (M := M) α :=
    h_closureΩ''_sub.trans h_cthick_half_in_chart
  have hΩ''_compact_closure : IsCompact (closure Ω'') :=
    hK_compact.cthickening.of_isClosed_subset isClosed_closure h_closureΩ''_sub
  set R₀ : ℝ := R_α / 4 with hR₀_def
  have hR₀_pos : 0 < R₀ := by positivity
  have h_room : Metric.cthickening R₀ (closure Ω'') ⊆
      chartTargetEuclid (I := I) (M := M) α := by
    have h1 : Metric.cthickening R₀ (closure Ω'') ⊆
        Metric.cthickening R₀ (Metric.cthickening (R_α / 2) K) :=
      Metric.cthickening_subset_of_subset _ h_closureΩ''_sub
    have h2 : Metric.cthickening R₀ (Metric.cthickening (R_α / 2) K) ⊆
        Metric.cthickening (R₀ + R_α / 2) K := by
      apply Metric.cthickening_cthickening_subset
      · positivity
      · positivity
    have h3 : Metric.cthickening (R₀ + R_α / 2) K ⊆
        Metric.cthickening R_α K := by
      have hle : R₀ + R_α / 2 ≤ R_α := by rw [hR₀_def]; linarith
      exact Metric.cthickening_mono hle K
    exact ((h1.trans h2).trans h3).trans hR_α_subset
  have h_interior :
      MemWkp (d := Module.finrank ℝ E) 2 2
        (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀)
        Ω'' :=
    eigenvector_chartComponent_memWkp g r s i α P₀
      hΩ''_open hΩ''_compact_closure hR₀_pos h_room
  have h_ae_zero :
      RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀
        =ᵐ[(volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α \ K)] 0 :=
    IteratedRegularity.eigenvectorChartComponentFun_ae_zero_off_chartPouKernel
      (I := I) (M := M) g r s i α P₀
  exact DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.extend_of_ae_zero_off_compact
    (d := Module.finrank ℝ E) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    h_chart_open hΩ''_open hK_compact hK_in_Ω''
    (subset_closure.trans h_closureΩ''_in_chart)
    h_ae_zero h_interior

omit [CompleteSpace E] in
private theorem eigenvector_chartComponent_memWkp_pm
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s) :
    ∀ (m : ℕ) (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) (m + 2) 2
        (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀)
        (chartTargetEuclid (I := I) (M := M) α) := by
  intro m
  induction m with
  | zero =>
      intro α P₀
      exact eigenvector_chartComponent_memWkp_global
        (I := I) (M := M) g r s i α P₀
  | succ m ih =>
      intro α P₀
      classical
      have h_pm : MemWkp (d := Module.finrank ℝ E) (m + 2) 2
          (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
            g r s i α P₀)
          (chartTargetEuclid (I := I) (M := M) α) :=
        ih α P₀
      have h_pou : ∀ (j : ℕ), j < m + 1 → ∀ (β : M)
          (Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s),
          MemWkp (d := Module.finrank ℝ E) (j + 2) 2
            (fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
                (Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                  (ChartPartial.eigenvectorResolvent (I := I) (M := M) g r s i))
                β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
              EuclN → ℝ) y)
            (chartTargetEuclid (I := I) (M := M) β) := by
        intro j hj β Q
        have h_pm_βQ : MemWkp (d := Module.finrank ℝ E) (m + 2) 2
            (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
              g r s i β Q)
            (chartTargetEuclid (I := I) (M := M) β) :=
          ih β Q
        have h_drop : MemWkp (d := Module.finrank ℝ E) (j + 2) 2
            (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
              g r s i β Q)
            (chartTargetEuclid (I := I) (M := M) β) :=
          MemWkp.le_of_le (d := Module.finrank ℝ E)
            (by omega : j + 2 ≤ m + 2) h_pm_βQ
        exact resolventChartComponent_memWkp_of_componentFun
          (I := I) (M := M) g r s i (j + 2) β Q h_drop
      have h_top_memWkp_two :
          ∀ (idx : Fin (m + 1) → Fin (Module.finrank ℝ E)),
            MemWkp (d := Module.finrank ℝ E) 2 2
              (RightHandSide.Differentiated.eigenvectorChartIteratedPartial (I := I) (M := M)
                g r s i α P₀ (m + 1) idx)
              (chartTargetEuclid (I := I) (M := M) α) := by
        intro idx
        obtain ⟨D, hD_dir, _hD_fChartEffective⟩ :=
          IteratedRegularity.exists_eigenvectorIteratedCarrier (I := I) (M := M)
            g r s i α P₀ (m + 1) idx h_pou
        exact IteratedRegularity.eigenvectorChartIteratedPartial_memWkp_two_two
          (I := I) (M := M) g r s i α P₀ idx D hD_dir h_pm
      have h_intermediate_w1p :
          ∀ (j : ℕ), j ≤ m + 1 →
            ∀ (idx : Fin j → Fin (Module.finrank ℝ E)),
              MemWkp (d := Module.finrank ℝ E) 1 2
                (RightHandSide.Differentiated.eigenvectorChartIteratedPartial (I := I) (M := M)
                  g r s i α P₀ j idx)
                (chartTargetEuclid (I := I) (M := M) α) := by
        intro j hj idx
        have h_parent : MemWkp (d := Module.finrank ℝ E) (1 + j) 2
            (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
              g r s i α P₀)
            (chartTargetEuclid (I := I) (M := M) α) :=
          MemWkp.le_of_le (d := Module.finrank ℝ E)
            (by omega : 1 + j ≤ m + 2) h_pm
        exact IteratedRegularity.eigenvectorChartIteratedPartial_memWkp_of_memWkp
          (I := I) (M := M) g r s i α P₀ j 1 h_parent idx
      have h_raised : MemWkp (d := Module.finrank ℝ E) ((m + 1) + 2) 2
          (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
            g r s i α P₀)
          (chartTargetEuclid (I := I) (M := M) α) :=
        IteratedRegularity.eigenvectorChartComponent_memWkp_m_plus_two_of_iterated
          (I := I) (M := M) g r s i α P₀ (m + 1)
          h_intermediate_w1p h_top_memWkp_two
      exact h_raised

omit [CompleteSpace E] in
theorem eigenvector_chartComponent_memWkp_arbitrary
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (k : ℕ) (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) :
    MemWkp (d := Module.finrank ℝ E) k 2
      (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀)
      (chartTargetEuclid (I := I) (M := M) α) := by
  have h_pk : MemWkp (d := Module.finrank ℝ E) (k + 2) 2
      (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀)
      (chartTargetEuclid (I := I) (M := M) α) :=
    eigenvector_chartComponent_memWkp_pm
      (I := I) (M := M) g r s i k α P₀
  exact MemWkp.le_of_le (d := Module.finrank ℝ E)
    (by omega : k ≤ k + 2) h_pk

end MainResults




end DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity

end
