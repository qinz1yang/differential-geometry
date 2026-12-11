module

public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Cross.RotationL2Bounds
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.IsBotOne
import all Mathlib.Algebra.Order.Monoid.Canonical.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Countable.Defs
import all Mathlib.Data.Finset.BooleanAlgebra
import all Mathlib.Data.Fintype.Prod
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.LowerOrder




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Analysis.Sobolev.Chart

open DifferentialGeometry.Analysis.Elliptic.Regularity.ChartBilinear.H1Compl
open DifferentialGeometry.Geometry.Coordinates

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

section LowerOrderENormBounds

variable (g : SmoothRiemannianMetric I M) (r s : ℕ)
  (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma eLpNorm_finsetSum_le_const_mul_atomSum
    {ι κ : Type*} (g : SmoothRiemannianMetric I M) (α : M)
    (s : Finset ι) (t : Finset κ) (F : ι → EuclN → ℝ) (atom : κ → EuclN → ℝ)
    (proj : ι → κ) (hproj : ∀ j ∈ s, proj j ∈ t)
    (C : ℝ)
    (h_bd : ∀ j ∈ s, eLpNorm (F j) 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α))
      ≤ ENNReal.ofReal C * eLpNorm (atom (proj j)) 2
          ((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α))) :
    eLpNorm (fun y => ∑ j ∈ s, F j y) 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α))
      ≤ ENNReal.ofReal (C * s.card)
        * ∑ p ∈ t, eLpNorm (atom p) 2
            ((chartPulledWeightedMeasure (I := I) g α).restrict
              (chartTargetEuclid (I := I) (M := M) α)) := by
  classical
  have h_tri := EigenvectorWeakSolution.Cross.eLpNorm_finsetSum_le (I := I) (M := M) g α s F
  have h_step : ∑ j ∈ s, eLpNorm (F j) 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α))
      ≤ ∑ _j ∈ s, ENNReal.ofReal C
        * ∑ p ∈ t, eLpNorm (atom p) 2
            ((chartPulledWeightedMeasure (I := I) g α).restrict
              (chartTargetEuclid (I := I) (M := M) α)) := by
    refine Finset.sum_le_sum (fun j hj => ?_)
    refine (h_bd j hj).trans ?_
    refine mul_le_mul_right ?_ _
    exact Finset.single_le_sum
      (f := fun p => eLpNorm (atom p) 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)))
      (fun p _ => zero_le) (hproj j hj)
  have h_const : ∑ _j ∈ s, ENNReal.ofReal C
        * ∑ p ∈ t, eLpNorm (atom p) 2
            ((chartPulledWeightedMeasure (I := I) g α).restrict
              (chartTargetEuclid (I := I) (M := M) α))
      = (s.card : ℝ≥0∞) * (ENNReal.ofReal C
        * ∑ p ∈ t, eLpNorm (atom p) 2
            ((chartPulledWeightedMeasure (I := I) g α).restrict
              (chartTargetEuclid (I := I) (M := M) α))) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have h_cast : (s.card : ℝ≥0∞) * ENNReal.ofReal C
      = ENNReal.ofReal (C * s.card) := by
    rw [mul_comm C, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  calc
    eLpNorm (fun y => ∑ j ∈ s, F j y) 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α))
        ≤ ∑ j ∈ s, eLpNorm (F j) 2
            ((chartPulledWeightedMeasure (I := I) g α).restrict
              (chartTargetEuclid (I := I) (M := M) α)) := h_tri
    _ ≤ ∑ _j ∈ s, ENNReal.ofReal C
          * ∑ p ∈ t, eLpNorm (atom p) 2
              ((chartPulledWeightedMeasure (I := I) g α).restrict
                (chartTargetEuclid (I := I) (M := M) α)) := h_step
    _ = (s.card : ℝ≥0∞) * (ENNReal.ofReal C
          * ∑ p ∈ t, eLpNorm (atom p) 2
              ((chartPulledWeightedMeasure (I := I) g α).restrict
                (chartTargetEuclid (I := I) (M := M) α))) := h_const
    _ = ((s.card : ℝ≥0∞) * ENNReal.ofReal C)
          * ∑ p ∈ t, eLpNorm (atom p) 2
              ((chartPulledWeightedMeasure (I := I) g α).restrict
                (chartTargetEuclid (I := I) (M := M) α)) := by rw [mul_assoc]
    _ = ENNReal.ofReal (C * s.card)
          * ∑ p ∈ t, eLpNorm (atom p) 2
              ((chartPulledWeightedMeasure (I := I) g α).restrict
                (chartTargetEuclid (I := I) (M := M) α)) := by rw [h_cast]

end LowerOrderENormBounds

section LowerOrderENormBoundsUniform

variable (g : SmoothRiemannianMetric I M) (r s : ℕ)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma eLpNorm_indicatorFactor_mul_atom_le_uniform
    (g : SmoothRiemannianMetric I M) (α : M) {c : EuclN → ℝ}
    (hc : ContDiffOn ℝ ∞ c (chartTargetEuclid (I := I) (M := M) α)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ G : EuclN → ℝ,
        MemLp G 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)) →
        (∀ᵐ y ∂((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α)),
          y ∉ chartPouKernel (I := I) (M := M) α → G y = 0) →
        MemLp (fun y => Set.indicator (chartPouKernel (I := I) (M := M) α) c y *
            G y) 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α)) ∧
          eLpNorm (fun y => Set.indicator (chartPouKernel (I := I) (M := M) α)
              c y * G y) 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
              (chartTargetEuclid (I := I) (M := M) α))
            ≤ ENNReal.ofReal C *
              eLpNorm G 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
                (chartTargetEuclid (I := I) (M := M) α)) := by
  classical
  obtain ⟨C, hC_nn, hC_bd⟩ := EnergyBound.eLpNorm_weighted_contDiffOn_mul_le_uniform
    (I := I) (M := M) g α hc
    (chartPouKernel_isCompact (I := I) (M := M) α)
    (chartPouKernel_subset_chartTargetEuclid (I := I) (M := M) α)
  refine ⟨C, hC_nn, fun G hG hG_zero => ?_⟩
  have h_prod_eq : (fun y => Set.indicator (chartPouKernel (I := I) (M := M) α)
        c y * G y) =ᵐ[(chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)] (fun y => c y * G y) := by
    filter_upwards [hG_zero] with y hy
    by_cases hyK : y ∈ chartPouKernel (I := I) (M := M) α
    · rw [Set.indicator_of_mem hyK]
    · rw [Set.indicator_of_notMem hyK, hy hyK, mul_zero, mul_zero]
  have h_mul_memLp : MemLp (fun y => c y * G y) 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)) :=
    EnergyBound.memLp_weighted_contDiffOn_mul (I := I) (M := M) g α hc
      (chartPouKernel_isCompact (I := I) (M := M) α)
      (chartPouKernel_measurableSet (I := I) (M := M) α)
      (chartPouKernel_subset_chartTargetEuclid (I := I) (M := M) α)
      hG hG_zero
  refine ⟨h_mul_memLp.ae_eq h_prod_eq.symm, ?_⟩
  rw [eLpNorm_congr_ae h_prod_eq]
  exact hC_bd G hG hG_zero

end LowerOrderENormBoundsUniform

section LowerOrderENormBounds

variable (g : SmoothRiemannianMetric I M) (r s : ℕ)

omit [CompleteSpace E] in
lemma partialLpLimit_ae_zero_off_chartPouKernel_weighted
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P : Tensor.Components.TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) :
    ∀ᵐ y ∂((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)),
      y ∉ chartPouKernel (I := I) (M := M) α →
        ((partialLpLimit (I := I) (M := M) g r s i α P k :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y = 0 := by
  classical
  have h_smul : (fun y => ((partialLpLimit (I := I) (M := M)
        g r s i α P k :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
      =ᵐ[chartLebesgueMeasure (I := I) (M := M) α]
      (fun y => i.fst.val •
        ChartPartial.eigenvectorChartWeakPartial (I := I) (M := M)
          g r s i α P k y) := by
    rw [partialLpLimit, ChartPartial.eigenvectorChartWeakPartial]
    exact Lp.coeFn_smul i.fst.val _
  have h_weak_sdiff := IteratedRegularity.eigenvectorChartWeakPartial_ae_zero_off_chartPouKernel
    (I := I) (M := M) g r s i α P k
  have hKc_meas : MeasurableSet
      (chartPouKernel (I := I) (M := M) α)ᶜ :=
    (chartPouKernel_measurableSet (I := I) (M := M) α).compl
  have h_weak_impl : ∀ᵐ y ∂((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)),
      y ∉ chartPouKernel (I := I) (M := M) α →
        ChartPartial.eigenvectorChartWeakPartial (I := I) (M := M)
          g r s i α P k y = 0 := by
    refine (ae_restrict_iff' hKc_meas).mp ?_
    rw [Measure.restrict_restrict hKc_meas]
    have h_inter : (chartPouKernel (I := I) (M := M) α)ᶜ ∩
        chartTargetEuclid (I := I) (M := M) α =
        chartTargetEuclid (I := I) (M := M) α \
          chartPouKernel (I := I) (M := M) α := by
      rw [Set.sdiff_eq, Set.inter_comm]
    rw [h_inter]
    filter_upwards [h_weak_sdiff] with y hy using hy
  have h_weak_w : ∀ᵐ y ∂((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)),
      y ∉ chartPouKernel (I := I) (M := M) α →
        ChartPartial.eigenvectorChartWeakPartial (I := I) (M := M)
          g r s i α P k y = 0 :=
    (EnergyBound.chartPulledWeightedMeasure_restrict_absolutelyContinuous (I := I) (M := M)
      g α).ae_le h_weak_impl
  have h_smul_w : (fun y => ((partialLpLimit (I := I) (M := M)
        g r s i α P k :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
      =ᵐ[(chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)]
      (fun y => i.fst.val •
        ChartPartial.eigenvectorChartWeakPartial (I := I) (M := M)
          g r s i α P k y) :=
    (EnergyBound.chartPulledWeightedMeasure_restrict_absolutelyContinuous (I := I) (M := M)
      g α).ae_le h_smul
  filter_upwards [h_smul_w, h_weak_w] with y hy hy_zero hyK
  rw [hy, smul_eq_mul, hy_zero hyK, mul_zero]

omit [CompleteSpace E] in
lemma partialLpLimit_memLp_weighted
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P : Tensor.Components.TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) :
    MemLp (fun y => ((partialLpLimit (I := I) (M := M)
        g r s i α P k :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y) 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)) := by
  classical
  have h_plain : MemLp (fun y => ((partialLpLimit (I := I) (M := M)
      g r s i α P k :
      Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y) 2
      (chartLebesgueMeasure (I := I) (M := M) α) := Lp.memLp _
  have h_smul : (fun y => ((partialLpLimit (I := I) (M := M)
        g r s i α P k :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
      =ᵐ[chartLebesgueMeasure (I := I) (M := M) α]
      (fun y => i.fst.val •
        ChartPartial.eigenvectorChartWeakPartial (I := I) (M := M)
          g r s i α P k y) := by
    rw [partialLpLimit, ChartPartial.eigenvectorChartWeakPartial]
    exact Lp.coeFn_smul i.fst.val _
  have h_weak_sdiff := IteratedRegularity.eigenvectorChartWeakPartial_ae_zero_off_chartPouKernel
    (I := I) (M := M) g r s i α P k
  have hKc_meas : MeasurableSet
      (chartPouKernel (I := I) (M := M) α)ᶜ :=
    (chartPouKernel_measurableSet (I := I) (M := M) α).compl
  have h_weak_impl : ∀ᵐ y ∂((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)),
      y ∉ chartPouKernel (I := I) (M := M) α →
        ChartPartial.eigenvectorChartWeakPartial (I := I) (M := M)
          g r s i α P k y = 0 := by
    refine (ae_restrict_iff' hKc_meas).mp ?_
    rw [Measure.restrict_restrict hKc_meas]
    have h_inter : (chartPouKernel (I := I) (M := M) α)ᶜ ∩
        chartTargetEuclid (I := I) (M := M) α =
        chartTargetEuclid (I := I) (M := M) α \
          chartPouKernel (I := I) (M := M) α := by
      rw [Set.sdiff_eq, Set.inter_comm]
    rw [h_inter]
    filter_upwards [h_weak_sdiff] with y hy using hy
  have h_atom_zero : ∀ᵐ y ∂(chartLebesgueMeasure (I := I) (M := M) α),
      y ∉ chartPouKernel (I := I) (M := M) α →
        ((partialLpLimit (I := I) (M := M) g r s i α P k :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y = 0 := by
    filter_upwards [h_smul, h_weak_impl] with y hy hy_zero hyK
    rw [hy, smul_eq_mul, hy_zero hyK, mul_zero]
  exact EnergyBound.memLp_chartPulledWeightedMeasure_of_memLp_volume_of_ae_zero_off_compact
    (I := I) (M := M) g α
    (chartPouKernel_isCompact (I := I) (M := M) α)
    (chartPouKernel_measurableSet (I := I) (M := M) α)
    (chartPouKernel_subset_chartTargetEuclid (I := I) (M := M) α)
    h_atom_zero h_plain

omit [CompleteSpace E] in
theorem eLpNorm_covLowerOrderRotationValueCoeffLimit_le_uniform
    (α : M) (P₀ : Tensor.Components.TensorCompIdx (E := E) r s) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s,
        eLpNorm (covLowerOrderRotationValueCoeffLimit (I := I) (M := M)
            g r s i α P₀ : EuclN → ℝ) 2
            ((chartPulledWeightedMeasure (I := I) g α).restrict
              (chartTargetEuclid (I := I) (M := M) α))
          ≤ ENNReal.ofReal C *
            ((∑ P : Tensor.Components.TensorCompIdx (E := E) r s,
                ∑ k : Fin (Module.finrank ℝ E),
                  eLpNorm ((partialLpLimit (I := I) (M := M)
                      g r s i α P k :
                    Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) 2
                    ((chartPulledWeightedMeasure (I := I) g α).restrict
                      (chartTargetEuclid (I := I) (M := M) α)))
              + (∑ p : Tensor.Components.TensorCompIdx (E := E) r s,
                  eLpNorm ((componentLpLimit (I := I) (M := M)
                      g r s i α p :
                    Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) 2
                    ((chartPulledWeightedMeasure (I := I) g α).restrict
                      (chartTargetEuclid (I := I) (M := M) α)))) := by
  classical
  set μw : Measure EuclN :=
    (chartPulledWeightedMeasure (I := I) g α).restrict
      (chartTargetEuclid (I := I) (M := M) α) with hμw_def
  choose CpartF hCpartF_nn hCpartF using
    (fun x : Tensor.Components.TensorCompIdx (E := E) r s × Tensor.Components.TensorCompIdx (E := E) r s
        × Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) =>
      eLpNorm_indicatorFactor_mul_atom_le_uniform (I := I) (M := M) g α
        (valuePartialFactor_contDiffOn (I := I) (M := M)
          g r s α P₀ x.1 x.2.1 x.2.2.1 x.2.2.2))
  choose CcompF hCcompF_nn hCcompF using
    (fun x : Tensor.Components.TensorCompIdx (E := E) r s × Tensor.Components.TensorCompIdx (E := E) r s
        × Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)
        × Tensor.Components.TensorCompIdx (E := E) r s =>
      eLpNorm_indicatorFactor_mul_atom_le_uniform (I := I) (M := M) g α
        (valueComponentFactor_contDiffOn (I := I) (M := M)
          g r s α P₀ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2))
  refine ⟨max
      ((∑ x : Tensor.Components.TensorCompIdx (E := E) r s × Tensor.Components.TensorCompIdx (E := E) r s
        × Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E), CpartF x)
        * (Finset.univ : Finset (Tensor.Components.TensorCompIdx (E := E) r s
          × Tensor.Components.TensorCompIdx (E := E) r s × Fin (Module.finrank ℝ E)
          × Fin (Module.finrank ℝ E))).card)
      ((∑ x : Tensor.Components.TensorCompIdx (E := E) r s × Tensor.Components.TensorCompIdx (E := E) r s
        × Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)
        × Tensor.Components.TensorCompIdx (E := E) r s, CcompF x)
        * (Finset.univ : Finset (Tensor.Components.TensorCompIdx (E := E) r s
          × Tensor.Components.TensorCompIdx (E := E) r s × Fin (Module.finrank ℝ E)
          × Fin (Module.finrank ℝ E) × Tensor.Components.TensorCompIdx (E := E) r s)).card),
    le_trans (mul_nonneg (Finset.sum_nonneg (fun x _ => hCpartF_nn x))
      (by positivity)) (le_max_left _ _), fun i => ?_⟩
  set partAtom : (Tensor.Components.TensorCompIdx (E := E) r s × Fin (Module.finrank ℝ E))
      → EuclN → ℝ := fun pk y =>
    ((partialLpLimit (I := I) (M := M) g r s i α pk.1 pk.2 :
      Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y
    with hpartAtom_def
  set compAtom : Tensor.Components.TensorCompIdx (E := E) r s → EuclN → ℝ := fun p y =>
    ((componentLpLimit (I := I) (M := M) g r s i α p :
      Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y
    with hcompAtom_def
  set Fpart : (Tensor.Components.TensorCompIdx (E := E) r s × Tensor.Components.TensorCompIdx (E := E) r s
      × Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)) → EuclN → ℝ :=
    fun x y =>
      Set.indicator (chartPouKernel (I := I) (M := M) α)
          (valuePartialFactor (I := I) (M := M)
            g r s α P₀ x.1 x.2.1 x.2.2.1 x.2.2.2) y *
        ((partialLpLimit (I := I) (M := M) g r s i α x.1 x.2.2.1 :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y
    with hFpart_def
  set Fcomp : (Tensor.Components.TensorCompIdx (E := E) r s × Tensor.Components.TensorCompIdx (E := E) r s
      × Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)
      × Tensor.Components.TensorCompIdx (E := E) r s) → EuclN → ℝ :=
    fun x y =>
      Set.indicator (chartPouKernel (I := I) (M := M) α)
          (valueComponentFactor (I := I) (M := M)
            g r s α P₀ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) y *
        ((componentLpLimit (I := I) (M := M)
            g r s i α x.2.2.2.2 :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y
    with hFcomp_def
  have h_part_data : ∀ x : Tensor.Components.TensorCompIdx (E := E) r s × Tensor.Components.TensorCompIdx (E := E) r s
      × Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E),
      MemLp (Fpart x) 2 μw ∧
        eLpNorm (Fpart x) 2 μw
          ≤ ENNReal.ofReal (CpartF x) * eLpNorm (partAtom (x.1, x.2.2.1)) 2 μw :=
    fun x => hCpartF x _
      (partialLpLimit_memLp_weighted (I := I) (M := M)
        g r s i α x.1 x.2.2.1)
      (partialLpLimit_ae_zero_off_chartPouKernel_weighted
        (I := I) (M := M) g r s i α x.1 x.2.2.1)
  have h_comp_data : ∀ x : Tensor.Components.TensorCompIdx (E := E) r s × Tensor.Components.TensorCompIdx (E := E) r s
      × Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)
      × Tensor.Components.TensorCompIdx (E := E) r s,
      MemLp (Fcomp x) 2 μw ∧
        eLpNorm (Fcomp x) 2 μw
          ≤ ENNReal.ofReal (CcompF x) * eLpNorm (compAtom x.2.2.2.2) 2 μw :=
    fun x => hCcompF x _
      (EnergyBound.componentLpLimit_memLp_weighted (I := I) (M := M)
        g r s i α x.2.2.2.2)
      (EnergyBound.componentLpLimit_ae_zero_off_chartPouKernel_weighted
        (I := I) (M := M) g r s i α x.2.2.2.2)
  have hCpart_bd : ∀ x : Tensor.Components.TensorCompIdx (E := E) r s × Tensor.Components.TensorCompIdx (E := E) r s
      × Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E),
      eLpNorm (Fpart x) 2 μw
        ≤ ENNReal.ofReal (∑ x : Tensor.Components.TensorCompIdx (E := E) r s
            × Tensor.Components.TensorCompIdx (E := E) r s × Fin (Module.finrank ℝ E)
            × Fin (Module.finrank ℝ E), CpartF x) *
          eLpNorm (partAtom (x.1, x.2.2.1)) 2 μw := by
    intro x
    refine (h_part_data x).2.trans ?_
    gcongr
    exact Finset.single_le_sum (fun k _ => hCpartF_nn k) (Finset.mem_univ x)
  have hCcomp_bd : ∀ x : Tensor.Components.TensorCompIdx (E := E) r s × Tensor.Components.TensorCompIdx (E := E) r s
      × Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)
      × Tensor.Components.TensorCompIdx (E := E) r s,
      eLpNorm (Fcomp x) 2 μw
        ≤ ENNReal.ofReal (∑ x : Tensor.Components.TensorCompIdx (E := E) r s
            × Tensor.Components.TensorCompIdx (E := E) r s × Fin (Module.finrank ℝ E)
            × Fin (Module.finrank ℝ E) × Tensor.Components.TensorCompIdx (E := E) r s, CcompF x) *
          eLpNorm (compAtom x.2.2.2.2) 2 μw := by
    intro x
    refine (h_comp_data x).2.trans ?_
    gcongr
    exact Finset.single_le_sum (fun k _ => hCcompF_nn k) (Finset.mem_univ x)
  have h_part_bound :
      eLpNorm (fun y => ∑ x : Tensor.Components.TensorCompIdx (E := E) r s
          × Tensor.Components.TensorCompIdx (E := E) r s × Fin (Module.finrank ℝ E)
          × Fin (Module.finrank ℝ E), Fpart x y) 2 μw
        ≤ ENNReal.ofReal ((∑ x : Tensor.Components.TensorCompIdx (E := E) r s
            × Tensor.Components.TensorCompIdx (E := E) r s × Fin (Module.finrank ℝ E)
            × Fin (Module.finrank ℝ E), CpartF x) * (Finset.univ :
            Finset (Tensor.Components.TensorCompIdx (E := E) r s × Tensor.Components.TensorCompIdx (E := E) r s
              × Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E))).card)
          * ∑ pk : Tensor.Components.TensorCompIdx (E := E) r s × Fin (Module.finrank ℝ E),
              eLpNorm (partAtom pk) 2 μw := by
    rw [hμw_def]
    exact eLpNorm_finsetSum_le_const_mul_atomSum (I := I) (M := M) g α
      Finset.univ Finset.univ Fpart partAtom
      (fun x => (x.1, x.2.2.1)) (fun x _ => Finset.mem_univ _)
      (∑ x : Tensor.Components.TensorCompIdx (E := E) r s × Tensor.Components.TensorCompIdx (E := E) r s
        × Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E), CpartF x)
      (fun x _ => by rw [← hμw_def]; exact hCpart_bd x)
  have h_comp_bound :
      eLpNorm (fun y => ∑ x : Tensor.Components.TensorCompIdx (E := E) r s
          × Tensor.Components.TensorCompIdx (E := E) r s × Fin (Module.finrank ℝ E)
          × Fin (Module.finrank ℝ E) × Tensor.Components.TensorCompIdx (E := E) r s,
          Fcomp x y) 2 μw
        ≤ ENNReal.ofReal ((∑ x : Tensor.Components.TensorCompIdx (E := E) r s
            × Tensor.Components.TensorCompIdx (E := E) r s × Fin (Module.finrank ℝ E)
            × Fin (Module.finrank ℝ E) × Tensor.Components.TensorCompIdx (E := E) r s, CcompF x)
            * (Finset.univ :
            Finset (Tensor.Components.TensorCompIdx (E := E) r s × Tensor.Components.TensorCompIdx (E := E) r s
              × Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)
              × Tensor.Components.TensorCompIdx (E := E) r s)).card)
          * ∑ p : Tensor.Components.TensorCompIdx (E := E) r s,
              eLpNorm (compAtom p) 2 μw := by
    rw [hμw_def]
    exact eLpNorm_finsetSum_le_const_mul_atomSum (I := I) (M := M) g α
      Finset.univ Finset.univ Fcomp compAtom
      (fun x => x.2.2.2.2) (fun x _ => Finset.mem_univ _)
      (∑ x : Tensor.Components.TensorCompIdx (E := E) r s × Tensor.Components.TensorCompIdx (E := E) r s
        × Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)
        × Tensor.Components.TensorCompIdx (E := E) r s, CcompF x)
      (fun x _ => by rw [← hμw_def]; exact hCcomp_bd x)
  have h_part_eq : (fun y => ∑ x : Tensor.Components.TensorCompIdx (E := E) r s
      × Tensor.Components.TensorCompIdx (E := E) r s × Fin (Module.finrank ℝ E)
      × Fin (Module.finrank ℝ E), Fpart x y)
      = (fun y => ∑ P : Tensor.Components.TensorCompIdx (E := E) r s,
          ∑ Q : Tensor.Components.TensorCompIdx (E := E) r s,
            ∑ k : Fin (Module.finrank ℝ E),
              ∑ l : Fin (Module.finrank ℝ E),
                Set.indicator (chartPouKernel (I := I) (M := M) α)
                    (valuePartialFactor (I := I) (M := M)
                      g r s α P₀ P Q k l) y *
                  (partialLpLimit (I := I) (M := M)
                    g r s i α P k : EuclN → ℝ) y) := by
    funext y
    rw [hFpart_def]
    simp only [Fintype.sum_prod_type]
  have h_comp_eq : (fun y => ∑ x : Tensor.Components.TensorCompIdx (E := E) r s
      × Tensor.Components.TensorCompIdx (E := E) r s × Fin (Module.finrank ℝ E)
      × Fin (Module.finrank ℝ E) × Tensor.Components.TensorCompIdx (E := E) r s, Fcomp x y)
      = (fun y => ∑ P : Tensor.Components.TensorCompIdx (E := E) r s,
          ∑ Q : Tensor.Components.TensorCompIdx (E := E) r s,
            ∑ k : Fin (Module.finrank ℝ E),
              ∑ l : Fin (Module.finrank ℝ E),
                ∑ p : Tensor.Components.TensorCompIdx (E := E) r s,
                  Set.indicator (chartPouKernel (I := I) (M := M) α)
                      (valueComponentFactor (I := I) (M := M)
                        g r s α P₀ P Q k l p) y *
                    (componentLpLimit (I := I) (M := M)
                      g r s i α p : EuclN → ℝ) y) := by
    funext y
    rw [hFcomp_def]
    simp only [Fintype.sum_prod_type]
  have h_part_atom_eq : ∑ pk : Tensor.Components.TensorCompIdx (E := E) r s
      × Fin (Module.finrank ℝ E), eLpNorm (partAtom pk) 2 μw
      = ∑ P : Tensor.Components.TensorCompIdx (E := E) r s,
          ∑ k : Fin (Module.finrank ℝ E),
            eLpNorm ((partialLpLimit (I := I) (M := M)
                g r s i α P k :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) 2
              μw := by
    rw [Fintype.sum_prod_type]
  set Cmax : ℝ := max
      ((∑ x : Tensor.Components.TensorCompIdx (E := E) r s × Tensor.Components.TensorCompIdx (E := E) r s
        × Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E), CpartF x)
        * (Finset.univ : Finset (Tensor.Components.TensorCompIdx (E := E) r s
          × Tensor.Components.TensorCompIdx (E := E) r s × Fin (Module.finrank ℝ E)
          × Fin (Module.finrank ℝ E))).card)
      ((∑ x : Tensor.Components.TensorCompIdx (E := E) r s × Tensor.Components.TensorCompIdx (E := E) r s
        × Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)
        × Tensor.Components.TensorCompIdx (E := E) r s, CcompF x)
        * (Finset.univ : Finset (Tensor.Components.TensorCompIdx (E := E) r s
          × Tensor.Components.TensorCompIdx (E := E) r s × Fin (Module.finrank ℝ E)
          × Fin (Module.finrank ℝ E) × Tensor.Components.TensorCompIdx (E := E) r s)).card)
    with hCmax_def
  have hpart : eLpNorm (fun y => ∑ x : Tensor.Components.TensorCompIdx (E := E) r s
        × Tensor.Components.TensorCompIdx (E := E) r s × Fin (Module.finrank ℝ E)
        × Fin (Module.finrank ℝ E), Fpart x y) 2 μw
      ≤ ENNReal.ofReal Cmax *
        ∑ P : Tensor.Components.TensorCompIdx (E := E) r s,
          ∑ k : Fin (Module.finrank ℝ E),
            eLpNorm ((partialLpLimit (I := I) (M := M)
                g r s i α P k :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) 2
              μw := by
    rw [← h_part_atom_eq]
    refine h_part_bound.trans ?_
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _
  have hcomp : eLpNorm (fun y => ∑ x : Tensor.Components.TensorCompIdx (E := E) r s
        × Tensor.Components.TensorCompIdx (E := E) r s × Fin (Module.finrank ℝ E)
        × Fin (Module.finrank ℝ E) × Tensor.Components.TensorCompIdx (E := E) r s,
        Fcomp x y) 2 μw
      ≤ ENNReal.ofReal Cmax *
        ∑ p : Tensor.Components.TensorCompIdx (E := E) r s,
          eLpNorm ((componentLpLimit (I := I) (M := M)
              g r s i α p :
            Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) 2
            μw := by
    refine h_comp_bound.trans ?_
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _
  unfold covLowerOrderRotationValueCoeffLimit
  have h_bridge : (fun y => (∑ P : Tensor.Components.TensorCompIdx (E := E) r s,
          ∑ Q : Tensor.Components.TensorCompIdx (E := E) r s,
            ∑ k : Fin (Module.finrank ℝ E),
              ∑ l : Fin (Module.finrank ℝ E),
                Set.indicator (chartPouKernel (I := I) (M := M) α)
                    (valuePartialFactor (I := I) (M := M)
                      g r s α P₀ P Q k l) y *
                  (partialLpLimit (I := I) (M := M)
                    g r s i α P k : EuclN → ℝ) y)
        + ∑ P : Tensor.Components.TensorCompIdx (E := E) r s,
            ∑ Q : Tensor.Components.TensorCompIdx (E := E) r s,
              ∑ k : Fin (Module.finrank ℝ E),
                ∑ l : Fin (Module.finrank ℝ E),
                  ∑ p : Tensor.Components.TensorCompIdx (E := E) r s,
                    Set.indicator (chartPouKernel (I := I) (M := M) α)
                        (valueComponentFactor (I := I) (M := M)
                          g r s α P₀ P Q k l p) y *
                      (componentLpLimit (I := I) (M := M)
                        g r s i α p : EuclN → ℝ) y)
      = (fun y => (∑ x : Tensor.Components.TensorCompIdx (E := E) r s
            × Tensor.Components.TensorCompIdx (E := E) r s × Fin (Module.finrank ℝ E)
            × Fin (Module.finrank ℝ E), Fpart x y)
          + ∑ x : Tensor.Components.TensorCompIdx (E := E) r s × Tensor.Components.TensorCompIdx (E := E) r s
              × Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)
              × Tensor.Components.TensorCompIdx (E := E) r s, Fcomp x y) := by
    funext y
    rw [← congrFun h_part_eq y, ← congrFun h_comp_eq y]
  rw [h_bridge]
  calc
    eLpNorm (fun y => (∑ x : Tensor.Components.TensorCompIdx (E := E) r s
          × Tensor.Components.TensorCompIdx (E := E) r s × Fin (Module.finrank ℝ E)
          × Fin (Module.finrank ℝ E), Fpart x y)
        + ∑ x : Tensor.Components.TensorCompIdx (E := E) r s × Tensor.Components.TensorCompIdx (E := E) r s
            × Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)
            × Tensor.Components.TensorCompIdx (E := E) r s, Fcomp x y) 2 μw
        ≤ eLpNorm (fun y => ∑ x : Tensor.Components.TensorCompIdx (E := E) r s
              × Tensor.Components.TensorCompIdx (E := E) r s × Fin (Module.finrank ℝ E)
              × Fin (Module.finrank ℝ E), Fpart x y) 2 μw
          + eLpNorm (fun y => ∑ x : Tensor.Components.TensorCompIdx (E := E) r s
              × Tensor.Components.TensorCompIdx (E := E) r s × Fin (Module.finrank ℝ E)
              × Fin (Module.finrank ℝ E) × Tensor.Components.TensorCompIdx (E := E) r s,
              Fcomp x y) 2 μw :=
        eLpNorm_add_le (by norm_num)
    _ ≤ ENNReal.ofReal Cmax *
          (∑ P : Tensor.Components.TensorCompIdx (E := E) r s,
            ∑ k : Fin (Module.finrank ℝ E),
              eLpNorm ((partialLpLimit (I := I) (M := M)
                  g r s i α P k :
                Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) 2
                μw)
        + ENNReal.ofReal Cmax *
          (∑ p : Tensor.Components.TensorCompIdx (E := E) r s,
            eLpNorm ((componentLpLimit (I := I) (M := M)
                g r s i α p :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) 2
              μw) :=
        add_le_add hpart hcomp
    _ = ENNReal.ofReal Cmax *
          ((∑ P : Tensor.Components.TensorCompIdx (E := E) r s,
              ∑ k : Fin (Module.finrank ℝ E),
                eLpNorm ((partialLpLimit (I := I) (M := M)
                    g r s i α P k :
                  Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) 2
                  μw)
            + (∑ p : Tensor.Components.TensorCompIdx (E := E) r s,
                eLpNorm ((componentLpLimit (I := I) (M := M)
                    g r s i α p :
                  Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) 2
                  μw)) := by
      rw [mul_add]

omit [CompleteSpace E] in
theorem eLpNorm_weightedGradCoeffDivLimit_le_uniform
    (α : M) (P₀ : Tensor.Components.TensorCompIdx (E := E) r s)
    (l : Fin (Module.finrank ℝ E)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s,
        eLpNorm (weightedGradCoeffDivLimit (I := I) (M := M)
            g r s i α P₀ l : EuclN → ℝ) 2
            ((chartPulledWeightedMeasure (I := I) g α).restrict
              (chartTargetEuclid (I := I) (M := M) α))
          ≤ ENNReal.ofReal C *
            ((∑ p : Tensor.Components.TensorCompIdx (E := E) r s,
                eLpNorm ((componentLpLimit (I := I) (M := M)
                    g r s i α p :
                  Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) 2
                  ((chartPulledWeightedMeasure (I := I) g α).restrict
                    (chartTargetEuclid (I := I) (M := M) α)))
              + (∑ p : Tensor.Components.TensorCompIdx (E := E) r s,
                  ∑ l' : Fin (Module.finrank ℝ E),
                    eLpNorm ((partialLpLimit (I := I) (M := M)
                        g r s i α p l' :
                      Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
                      EuclN → ℝ) 2
                      ((chartPulledWeightedMeasure (I := I) g α).restrict
                        (chartTargetEuclid (I := I) (M := M) α)))) := by
  classical
  set μw : Measure EuclN :=
    (chartPulledWeightedMeasure (I := I) g α).restrict
      (chartTargetEuclid (I := I) (M := M) α) with hμw_def
  choose CcompF hCcompF_nn hCcompF using
    (fun x : Tensor.Components.TensorCompIdx (E := E) r s × Tensor.Components.TensorCompIdx (E := E) r s
        × Fin (Module.finrank ℝ E) × Tensor.Components.TensorCompIdx (E := E) r s =>
      eLpNorm_indicatorFactor_mul_atom_le_uniform (I := I) (M := M) g α
        (euclidPartial_weightedGradFactor_contDiffOn (I := I) (M := M)
          g r s α P₀ l x.1 x.2.1 x.2.2.1 x.2.2.2))
  choose CpartF hCpartF_nn hCpartF using
    (fun x : Tensor.Components.TensorCompIdx (E := E) r s × Tensor.Components.TensorCompIdx (E := E) r s
        × Fin (Module.finrank ℝ E) × Tensor.Components.TensorCompIdx (E := E) r s =>
      eLpNorm_indicatorFactor_mul_atom_le_uniform (I := I) (M := M) g α
        (weightedGradFactor_contDiffOn (I := I) (M := M)
          g r s α P₀ l x.1 x.2.1 x.2.2.1 x.2.2.2))
  refine ⟨max
      ((∑ x : Tensor.Components.TensorCompIdx (E := E) r s × Tensor.Components.TensorCompIdx (E := E) r s
        × Fin (Module.finrank ℝ E) × Tensor.Components.TensorCompIdx (E := E) r s, CcompF x)
        * (Finset.univ : Finset (Tensor.Components.TensorCompIdx (E := E) r s
          × Tensor.Components.TensorCompIdx (E := E) r s × Fin (Module.finrank ℝ E)
          × Tensor.Components.TensorCompIdx (E := E) r s)).card)
      ((∑ x : Tensor.Components.TensorCompIdx (E := E) r s × Tensor.Components.TensorCompIdx (E := E) r s
        × Fin (Module.finrank ℝ E) × Tensor.Components.TensorCompIdx (E := E) r s, CpartF x)
        * (Finset.univ : Finset (Tensor.Components.TensorCompIdx (E := E) r s
          × Tensor.Components.TensorCompIdx (E := E) r s × Fin (Module.finrank ℝ E)
          × Tensor.Components.TensorCompIdx (E := E) r s)).card),
    le_trans (mul_nonneg (Finset.sum_nonneg (fun x _ => hCcompF_nn x))
      (by positivity)) (le_max_left _ _), fun i => ?_⟩
  set compAtom : Tensor.Components.TensorCompIdx (E := E) r s → EuclN → ℝ := fun p y =>
    ((componentLpLimit (I := I) (M := M) g r s i α p :
      Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y
    with hcompAtom_def
  set partAtom : (Tensor.Components.TensorCompIdx (E := E) r s × Fin (Module.finrank ℝ E))
      → EuclN → ℝ := fun pl y =>
    ((partialLpLimit (I := I) (M := M) g r s i α pl.1 pl.2 :
      Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y
    with hpartAtom_def
  set Fcomp : (Tensor.Components.TensorCompIdx (E := E) r s × Tensor.Components.TensorCompIdx (E := E) r s
      × Fin (Module.finrank ℝ E) × Tensor.Components.TensorCompIdx (E := E) r s) → EuclN → ℝ :=
    fun x y =>
      Set.indicator (chartPouKernel (I := I) (M := M) α)
          (euclidPartial (E := E) l
            (weightedGradFactor (I := I) (M := M)
              g r s α P₀ l x.1 x.2.1 x.2.2.1 x.2.2.2)) y *
        ((componentLpLimit (I := I) (M := M)
            g r s i α x.2.2.2 :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y
    with hFcomp_def
  set Fpart : (Tensor.Components.TensorCompIdx (E := E) r s × Tensor.Components.TensorCompIdx (E := E) r s
      × Fin (Module.finrank ℝ E) × Tensor.Components.TensorCompIdx (E := E) r s) → EuclN → ℝ :=
    fun x y =>
      Set.indicator (chartPouKernel (I := I) (M := M) α)
          (weightedGradFactor (I := I) (M := M)
            g r s α P₀ l x.1 x.2.1 x.2.2.1 x.2.2.2) y *
        ((partialLpLimit (I := I) (M := M)
            g r s i α x.2.2.2 l :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y
    with hFpart_def
  have h_comp_data : ∀ x : Tensor.Components.TensorCompIdx (E := E) r s × Tensor.Components.TensorCompIdx (E := E) r s
      × Fin (Module.finrank ℝ E) × Tensor.Components.TensorCompIdx (E := E) r s,
      MemLp (Fcomp x) 2 μw ∧
        eLpNorm (Fcomp x) 2 μw
          ≤ ENNReal.ofReal (CcompF x) * eLpNorm (compAtom x.2.2.2) 2 μw :=
    fun x => hCcompF x _
      (EnergyBound.componentLpLimit_memLp_weighted (I := I) (M := M)
        g r s i α x.2.2.2)
      (EnergyBound.componentLpLimit_ae_zero_off_chartPouKernel_weighted
        (I := I) (M := M) g r s i α x.2.2.2)
  have h_part_data : ∀ x : Tensor.Components.TensorCompIdx (E := E) r s × Tensor.Components.TensorCompIdx (E := E) r s
      × Fin (Module.finrank ℝ E) × Tensor.Components.TensorCompIdx (E := E) r s,
      MemLp (Fpart x) 2 μw ∧
        eLpNorm (Fpart x) 2 μw
          ≤ ENNReal.ofReal (CpartF x) * eLpNorm (partAtom (x.2.2.2, l)) 2 μw :=
    fun x => hCpartF x _
      (partialLpLimit_memLp_weighted (I := I) (M := M)
        g r s i α x.2.2.2 l)
      (partialLpLimit_ae_zero_off_chartPouKernel_weighted
        (I := I) (M := M) g r s i α x.2.2.2 l)
  have hCcomp_bd : ∀ x : Tensor.Components.TensorCompIdx (E := E) r s × Tensor.Components.TensorCompIdx (E := E) r s
      × Fin (Module.finrank ℝ E) × Tensor.Components.TensorCompIdx (E := E) r s,
      eLpNorm (Fcomp x) 2 μw
        ≤ ENNReal.ofReal (∑ x : Tensor.Components.TensorCompIdx (E := E) r s
            × Tensor.Components.TensorCompIdx (E := E) r s × Fin (Module.finrank ℝ E)
            × Tensor.Components.TensorCompIdx (E := E) r s, CcompF x) *
          eLpNorm (compAtom x.2.2.2) 2 μw := by
    intro x
    refine (h_comp_data x).2.trans ?_
    gcongr
    exact Finset.single_le_sum (fun k _ => hCcompF_nn k) (Finset.mem_univ x)
  have hCpart_bd : ∀ x : Tensor.Components.TensorCompIdx (E := E) r s × Tensor.Components.TensorCompIdx (E := E) r s
      × Fin (Module.finrank ℝ E) × Tensor.Components.TensorCompIdx (E := E) r s,
      eLpNorm (Fpart x) 2 μw
        ≤ ENNReal.ofReal (∑ x : Tensor.Components.TensorCompIdx (E := E) r s
            × Tensor.Components.TensorCompIdx (E := E) r s × Fin (Module.finrank ℝ E)
            × Tensor.Components.TensorCompIdx (E := E) r s, CpartF x) *
          eLpNorm (partAtom (x.2.2.2, l)) 2 μw := by
    intro x
    refine (h_part_data x).2.trans ?_
    gcongr
    exact Finset.single_le_sum (fun k _ => hCpartF_nn k) (Finset.mem_univ x)
  have h_comp_bound :
      eLpNorm (fun y => ∑ x : Tensor.Components.TensorCompIdx (E := E) r s
          × Tensor.Components.TensorCompIdx (E := E) r s × Fin (Module.finrank ℝ E)
          × Tensor.Components.TensorCompIdx (E := E) r s, Fcomp x y) 2 μw
        ≤ ENNReal.ofReal ((∑ x : Tensor.Components.TensorCompIdx (E := E) r s
            × Tensor.Components.TensorCompIdx (E := E) r s × Fin (Module.finrank ℝ E)
            × Tensor.Components.TensorCompIdx (E := E) r s, CcompF x) * (Finset.univ :
            Finset (Tensor.Components.TensorCompIdx (E := E) r s × Tensor.Components.TensorCompIdx (E := E) r s
              × Fin (Module.finrank ℝ E) × Tensor.Components.TensorCompIdx (E := E) r s)).card)
          * ∑ p : Tensor.Components.TensorCompIdx (E := E) r s,
              eLpNorm (compAtom p) 2 μw := by
    rw [hμw_def]
    exact eLpNorm_finsetSum_le_const_mul_atomSum (I := I) (M := M) g α
      Finset.univ Finset.univ Fcomp compAtom
      (fun x => x.2.2.2) (fun x _ => Finset.mem_univ _)
      (∑ x : Tensor.Components.TensorCompIdx (E := E) r s × Tensor.Components.TensorCompIdx (E := E) r s
        × Fin (Module.finrank ℝ E) × Tensor.Components.TensorCompIdx (E := E) r s, CcompF x)
      (fun x _ => by rw [← hμw_def]; exact hCcomp_bd x)
  have h_part_bound :
      eLpNorm (fun y => ∑ x : Tensor.Components.TensorCompIdx (E := E) r s
          × Tensor.Components.TensorCompIdx (E := E) r s × Fin (Module.finrank ℝ E)
          × Tensor.Components.TensorCompIdx (E := E) r s, Fpart x y) 2 μw
        ≤ ENNReal.ofReal ((∑ x : Tensor.Components.TensorCompIdx (E := E) r s
            × Tensor.Components.TensorCompIdx (E := E) r s × Fin (Module.finrank ℝ E)
            × Tensor.Components.TensorCompIdx (E := E) r s, CpartF x) * (Finset.univ :
            Finset (Tensor.Components.TensorCompIdx (E := E) r s × Tensor.Components.TensorCompIdx (E := E) r s
              × Fin (Module.finrank ℝ E) × Tensor.Components.TensorCompIdx (E := E) r s)).card)
          * ∑ pl : Tensor.Components.TensorCompIdx (E := E) r s × Fin (Module.finrank ℝ E),
              eLpNorm (partAtom pl) 2 μw := by
    rw [hμw_def]
    exact eLpNorm_finsetSum_le_const_mul_atomSum (I := I) (M := M) g α
      Finset.univ Finset.univ Fpart partAtom
      (fun x => (x.2.2.2, l)) (fun x _ => Finset.mem_univ _)
      (∑ x : Tensor.Components.TensorCompIdx (E := E) r s × Tensor.Components.TensorCompIdx (E := E) r s
        × Fin (Module.finrank ℝ E) × Tensor.Components.TensorCompIdx (E := E) r s, CpartF x)
      (fun x _ => by rw [← hμw_def]; exact hCpart_bd x)
  have h_comp_eq : (fun y => ∑ x : Tensor.Components.TensorCompIdx (E := E) r s
      × Tensor.Components.TensorCompIdx (E := E) r s × Fin (Module.finrank ℝ E)
      × Tensor.Components.TensorCompIdx (E := E) r s, Fcomp x y)
      = (fun y => ∑ P : Tensor.Components.TensorCompIdx (E := E) r s,
          ∑ Q : Tensor.Components.TensorCompIdx (E := E) r s,
            ∑ k : Fin (Module.finrank ℝ E),
              ∑ p : Tensor.Components.TensorCompIdx (E := E) r s,
                Set.indicator (chartPouKernel (I := I) (M := M) α)
                    (euclidPartial (E := E) l
                      (weightedGradFactor (I := I) (M := M)
                        g r s α P₀ l P Q k p)) y *
                  (componentLpLimit (I := I) (M := M)
                    g r s i α p : EuclN → ℝ) y) := by
    funext y
    rw [hFcomp_def]
    simp only [Fintype.sum_prod_type]
  have h_part_eq : (fun y => ∑ x : Tensor.Components.TensorCompIdx (E := E) r s
      × Tensor.Components.TensorCompIdx (E := E) r s × Fin (Module.finrank ℝ E)
      × Tensor.Components.TensorCompIdx (E := E) r s, Fpart x y)
      = (fun y => ∑ P : Tensor.Components.TensorCompIdx (E := E) r s,
          ∑ Q : Tensor.Components.TensorCompIdx (E := E) r s,
            ∑ k : Fin (Module.finrank ℝ E),
              ∑ p : Tensor.Components.TensorCompIdx (E := E) r s,
                Set.indicator (chartPouKernel (I := I) (M := M) α)
                    (weightedGradFactor (I := I) (M := M)
                      g r s α P₀ l P Q k p) y *
                  (partialLpLimit (I := I) (M := M)
                    g r s i α p l : EuclN → ℝ) y) := by
    funext y
    rw [hFpart_def]
    simp only [Fintype.sum_prod_type]
  have h_part_atom_eq : ∑ pl : Tensor.Components.TensorCompIdx (E := E) r s
      × Fin (Module.finrank ℝ E), eLpNorm (partAtom pl) 2 μw
      = ∑ p : Tensor.Components.TensorCompIdx (E := E) r s,
          ∑ l' : Fin (Module.finrank ℝ E),
            eLpNorm ((partialLpLimit (I := I) (M := M)
                g r s i α p l' :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) 2
              μw := by
    rw [Fintype.sum_prod_type]
  set Cmax : ℝ := max
      ((∑ x : Tensor.Components.TensorCompIdx (E := E) r s × Tensor.Components.TensorCompIdx (E := E) r s
        × Fin (Module.finrank ℝ E) × Tensor.Components.TensorCompIdx (E := E) r s, CcompF x)
        * (Finset.univ : Finset (Tensor.Components.TensorCompIdx (E := E) r s
          × Tensor.Components.TensorCompIdx (E := E) r s × Fin (Module.finrank ℝ E)
          × Tensor.Components.TensorCompIdx (E := E) r s)).card)
      ((∑ x : Tensor.Components.TensorCompIdx (E := E) r s × Tensor.Components.TensorCompIdx (E := E) r s
        × Fin (Module.finrank ℝ E) × Tensor.Components.TensorCompIdx (E := E) r s, CpartF x)
        * (Finset.univ : Finset (Tensor.Components.TensorCompIdx (E := E) r s
          × Tensor.Components.TensorCompIdx (E := E) r s × Fin (Module.finrank ℝ E)
          × Tensor.Components.TensorCompIdx (E := E) r s)).card)
    with hCmax_def
  have hcomp : eLpNorm (fun y => ∑ x : Tensor.Components.TensorCompIdx (E := E) r s
        × Tensor.Components.TensorCompIdx (E := E) r s × Fin (Module.finrank ℝ E)
        × Tensor.Components.TensorCompIdx (E := E) r s, Fcomp x y) 2 μw
      ≤ ENNReal.ofReal Cmax *
        ∑ p : Tensor.Components.TensorCompIdx (E := E) r s,
          eLpNorm ((componentLpLimit (I := I) (M := M)
              g r s i α p :
            Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) 2
            μw := by
    refine h_comp_bound.trans ?_
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _
  have hpart : eLpNorm (fun y => ∑ x : Tensor.Components.TensorCompIdx (E := E) r s
        × Tensor.Components.TensorCompIdx (E := E) r s × Fin (Module.finrank ℝ E)
        × Tensor.Components.TensorCompIdx (E := E) r s, Fpart x y) 2 μw
      ≤ ENNReal.ofReal Cmax *
        ∑ p : Tensor.Components.TensorCompIdx (E := E) r s,
          ∑ l' : Fin (Module.finrank ℝ E),
            eLpNorm ((partialLpLimit (I := I) (M := M)
                g r s i α p l' :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) 2
              μw := by
    rw [← h_part_atom_eq]
    refine h_part_bound.trans ?_
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _
  unfold weightedGradCoeffDivLimit
  have h_bridge : (fun y => (∑ P : Tensor.Components.TensorCompIdx (E := E) r s,
          ∑ Q : Tensor.Components.TensorCompIdx (E := E) r s,
            ∑ k : Fin (Module.finrank ℝ E),
              ∑ p : Tensor.Components.TensorCompIdx (E := E) r s,
                Set.indicator (chartPouKernel (I := I) (M := M) α)
                    (euclidPartial (E := E) l
                      (weightedGradFactor (I := I) (M := M)
                        g r s α P₀ l P Q k p)) y *
                  (componentLpLimit (I := I) (M := M)
                    g r s i α p : EuclN → ℝ) y)
        + ∑ P : Tensor.Components.TensorCompIdx (E := E) r s,
            ∑ Q : Tensor.Components.TensorCompIdx (E := E) r s,
              ∑ k : Fin (Module.finrank ℝ E),
                ∑ p : Tensor.Components.TensorCompIdx (E := E) r s,
                  Set.indicator (chartPouKernel (I := I) (M := M) α)
                      (weightedGradFactor (I := I) (M := M)
                        g r s α P₀ l P Q k p) y *
                    (partialLpLimit (I := I) (M := M)
                      g r s i α p l : EuclN → ℝ) y)
      = (fun y => (∑ x : Tensor.Components.TensorCompIdx (E := E) r s
            × Tensor.Components.TensorCompIdx (E := E) r s × Fin (Module.finrank ℝ E)
            × Tensor.Components.TensorCompIdx (E := E) r s, Fcomp x y)
          + ∑ x : Tensor.Components.TensorCompIdx (E := E) r s × Tensor.Components.TensorCompIdx (E := E) r s
              × Fin (Module.finrank ℝ E) × Tensor.Components.TensorCompIdx (E := E) r s,
              Fpart x y) := by
    funext y
    rw [← congrFun h_comp_eq y, ← congrFun h_part_eq y]
  rw [h_bridge]
  calc
    eLpNorm (fun y => (∑ x : Tensor.Components.TensorCompIdx (E := E) r s
          × Tensor.Components.TensorCompIdx (E := E) r s × Fin (Module.finrank ℝ E)
          × Tensor.Components.TensorCompIdx (E := E) r s, Fcomp x y)
        + ∑ x : Tensor.Components.TensorCompIdx (E := E) r s × Tensor.Components.TensorCompIdx (E := E) r s
            × Fin (Module.finrank ℝ E) × Tensor.Components.TensorCompIdx (E := E) r s,
            Fpart x y) 2 μw
        ≤ eLpNorm (fun y => ∑ x : Tensor.Components.TensorCompIdx (E := E) r s
              × Tensor.Components.TensorCompIdx (E := E) r s × Fin (Module.finrank ℝ E)
              × Tensor.Components.TensorCompIdx (E := E) r s, Fcomp x y) 2 μw
          + eLpNorm (fun y => ∑ x : Tensor.Components.TensorCompIdx (E := E) r s
              × Tensor.Components.TensorCompIdx (E := E) r s × Fin (Module.finrank ℝ E)
              × Tensor.Components.TensorCompIdx (E := E) r s, Fpart x y) 2 μw :=
        eLpNorm_add_le (by norm_num)
    _ ≤ ENNReal.ofReal Cmax *
          (∑ p : Tensor.Components.TensorCompIdx (E := E) r s,
            eLpNorm ((componentLpLimit (I := I) (M := M)
                g r s i α p :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) 2
              μw)
        + ENNReal.ofReal Cmax *
          (∑ p : Tensor.Components.TensorCompIdx (E := E) r s,
            ∑ l' : Fin (Module.finrank ℝ E),
              eLpNorm ((partialLpLimit (I := I) (M := M)
                  g r s i α p l' :
                Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) 2
                μw) :=
        add_le_add hcomp hpart
    _ = ENNReal.ofReal Cmax *
          ((∑ p : Tensor.Components.TensorCompIdx (E := E) r s,
              eLpNorm ((componentLpLimit (I := I) (M := M)
                  g r s i α p :
                Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) 2
                μw)
            + (∑ p : Tensor.Components.TensorCompIdx (E := E) r s,
                ∑ l' : Fin (Module.finrank ℝ E),
                  eLpNorm ((partialLpLimit (I := I) (M := M)
                      g r s i α p l' :
                    Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
                    EuclN → ℝ) 2 μw)) := by
      rw [mul_add]

end LowerOrderENormBounds




end DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.LowerOrder

end
