module

public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.ChartComponentSupport
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.ChartComponentTerm
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.ChartComponentTransport
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Countable.Defs
import all Mathlib.Data.Finset.Lattice.Basic
import all Mathlib.Data.Finset.SDiff
import all Mathlib.Data.Fintype.Prod
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.MeasureTheory.Measure.Filter
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators Matrix
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative




open DifferentialGeometry.Analysis.Integration.Measure.Family
open DifferentialGeometry.Analysis.Integration.L2.Hilbert
open DifferentialGeometry.Analysis.Sobolev.Chart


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

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma transportChartCenters_subset_chartAtlasPOU_finset (β : M) :
    ChartTransition.transportChartCenters (I := I) (M := M) β ⊆
      chartAtlasPOUFinset (I := I) (M := M) := by
  intro γ hγ
  rw [show γ ∈ ChartTransition.transportChartCenters (I := I) (M := M) β ↔
      (Function.support
          (fun x : M => ((Integration.Measure.Riemannian.chartAtlasPOU I M γ : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
        tsupport
          ((chartKernelCutoff (I := I) (M := M) β : C^∞⟮I, M; ℝ⟯) :
            M → ℝ)).Nonempty from by
    unfold ChartTransition.transportChartCenters
    rw [Set.Finite.mem_toFinset]
    rfl] at hγ
  rw [chartAtlasPOU_finset_mem]
  exact hγ.mono (Set.inter_subset_left)

lemma ite_finsetSum_eq_finsetSum_ite
    {ι : Type*} (t : Finset ι) (p : Prop) [Decidable p] (f : ι → ℝ) :
    (if p then ∑ a ∈ t, f a else 0) = ∑ a ∈ t, (if p then f a else 0) := by
  by_cases hp : p
  · simp only [ite_eq_left hp]
  · simp only [ite_eq_right hp, Finset.sum_const_zero]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
lemma chartPushedPouWeight_toEuclidean_extChartAt
    (α : M) {z : M} (hz : z ∈ (chartAt H α).source) :
    PouComponentBound.chartPushedPouWeight (I := I) (M := M) α
        ((toEuclidean (E := E)) (extChartAt I α z)) =
      ((Integration.Measure.Riemannian.chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) z := by
  unfold PouComponentBound.chartPushedPouWeight
  rw [Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) α _
      (toEuclidean_extChartAt_mem_chartTargetEuclid (I := I) (M := M) α hz),
    symm_toEuclidean_symm_toEuclidean_extChartAt (I := I) (M := M) α hz]

open Classical in
omit [CompleteSpace E] in
private lemma chartPushedRaw_ite_transitionSum_eq_finsetSum
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α β : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (y : EuclN) :
    Integration.Measure.Chart.chartPushedRaw I β
        (fun x => if x ∈ (chartAt H α).source then
          ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
            ChartTransition.TensorChartTransition.transitionCoeff (E := E) (I := I) (M := M) r s α β P₀ Q x *
              DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s
                (eigenvectorSmoothChart (I := I) (M := M) g r s i α)
                α Q.1 Q.2 x
          else 0) y =
      ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
        Integration.Measure.Chart.chartPushedRaw I β
          (fun x => if x ∈ (chartAt H α).source then
            ChartTransition.TensorChartTransition.transitionCoeff (E := E) (I := I) (M := M) r s α β P₀ Q x *
              DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s
                (eigenvectorSmoothChart (I := I) (M := M) g r s i α)
                α Q.1 Q.2 x
          else 0) y := by
  classical
  have h_ite :
      (fun x => if x ∈ (chartAt H α).source then
          ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
            ChartTransition.TensorChartTransition.transitionCoeff (E := E) (I := I) (M := M) r s α β P₀ Q x *
              DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s
                (eigenvectorSmoothChart (I := I) (M := M) g r s i α)
                α Q.1 Q.2 x
          else 0) =
        fun x => ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
          (if x ∈ (chartAt H α).source then
            ChartTransition.TensorChartTransition.transitionCoeff (E := E) (I := I) (M := M) r s α β P₀ Q x *
              DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s
                (eigenvectorSmoothChart (I := I) (M := M) g r s i α)
                α Q.1 Q.2 x
          else 0) := by
    funext x
    exact ite_finsetSum_eq_finsetSum_ite (Finset.univ) _ _
  rw [h_ite]
  exact ChartTransition.chartPushedRaw_finsetSum (I := I) (M := M) β
    (Finset.univ : Finset (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s))
    (fun Q x => if x ∈ (chartAt H α).source then
      ChartTransition.TensorChartTransition.transitionCoeff (E := E) (I := I) (M := M) r s α β P₀ Q x *
        DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s
          (eigenvectorSmoothChart (I := I) (M := M) g r s i α)
          α Q.1 Q.2 x
    else 0) y

omit [CompleteSpace E] in
private lemma eigenvectorSmoothChart_tensorL2ChartComponent_eq_transport_sum
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α β : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) :
    ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
        (eigenvectorSmoothChart (I := I) (M := M) g r s i α :
          TensorL2 r s g) β P₀ :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ)
      =ᵐ[chartLebesgueMeasure (I := I) (M := M) β]
      (fun y => Integration.Measure.Chart.chartPushedRaw I β
          (fun x => ((Integration.Measure.Riemannian.chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) y *
        ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
          ((ChartTransition.chartTransitionTransportCLM (I := I) (M := M) r s α β P₀ Q
              (Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
                (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                  (tensorResolventL2_isCompactOperator (I := I) (M := M)
                    g r s) i)
                α Q) :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
            EuclN → ℝ) y) := by
  classical
  refine (eigenvectorSmoothChart_tensorL2ChartComponent_coeFn_aeEq
    (I := I) (M := M) g r s i α β P₀).trans ?_
  have h_push : ∀ y : EuclN,
      Integration.Measure.Chart.chartPushedRaw I β
          (fun x => ((Integration.Measure.Riemannian.chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) y *
        Integration.Measure.Chart.chartPushedRaw I β
          (fun x => if x ∈ (chartAt H α).source then
            ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
              ChartTransition.TensorChartTransition.transitionCoeff (E := E) (I := I) (M := M) r s α β P₀ Q x *
                DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s
                  (eigenvectorSmoothChart (I := I) (M := M) g r s i α)
                  α Q.1 Q.2 x
            else 0) y =
        ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
          (Integration.Measure.Chart.chartPushedRaw I β
              (fun x => ((Integration.Measure.Riemannian.chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) y *
            Integration.Measure.Chart.chartPushedRaw I β
              (fun x => if x ∈ (chartAt H α).source then
                ChartTransition.TensorChartTransition.transitionCoeff (E := E) (I := I) (M := M) r s α β P₀ Q x *
                  DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s
                    (eigenvectorSmoothChart (I := I) (M := M) g r s i α)
                    α Q.1 Q.2 x
              else 0) y) := by
    intro y
    rw [chartPushedRaw_ite_transitionSum_eq_finsetSum
      (I := I) (M := M) g r s i α β P₀ y, Finset.mul_sum]
  have h_terms : ∀ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
      (fun y => Integration.Measure.Chart.chartPushedRaw I β
          (fun x => ((Integration.Measure.Riemannian.chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) y *
        Integration.Measure.Chart.chartPushedRaw I β
          (fun x => if x ∈ (chartAt H α).source then
            ChartTransition.TensorChartTransition.transitionCoeff (E := E) (I := I) (M := M) r s α β P₀ Q x *
              DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s
                (eigenvectorSmoothChart (I := I) (M := M) g r s i α)
                α Q.1 Q.2 x
          else 0) y)
        =ᵐ[chartLebesgueMeasure (I := I) (M := M) β]
      (fun y => Integration.Measure.Chart.chartPushedRaw I β
          (fun x => ((Integration.Measure.Riemannian.chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) y *
        ((ChartTransition.chartTransitionTransportCLM (I := I) (M := M) r s α β P₀ Q
            (Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
              (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i)
              α Q) :
            Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y) :=
    fun Q => eigenvectorSmoothChart_transport_term_aeEq
      (I := I) (M := M) g r s i β α P₀ Q
  have h_sum := ChartTransition.finsetSum_ae_eq (I := I) (M := M) β
    (Finset.univ : Finset (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s))
    (fun Q _ => h_terms Q)
  refine Filter.EventuallyEq.trans (Filter.EventuallyEq.of_eq (funext h_push)) ?_
  refine h_sum.trans (Filter.EventuallyEq.of_eq ?_)
  funext y
  rw [Finset.mul_sum]

omit [CompleteSpace E] in
private lemma eigenvectorChartComponentFun_ite_chartPushedPouWeight_zero_ae_zero
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) :
    (fun y => if PouComponentBound.chartPushedPouWeight (I := I) (M := M) α y = 0 then
        RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
          g r s i α Q y
      else 0)
      =ᵐ[chartLebesgueMeasure (I := I) (M := M) α]
      (fun _ : EuclN => (0 : ℝ)) := by
  classical
  filter_upwards [eigenvectorChartComponentFun_ae_zero_where_chartPushedPouWeight_zero
    (I := I) (M := M) g r s i α Q] with y hy
  by_cases hw : PouComponentBound.chartPushedPouWeight (I := I) (M := M) α y = 0
  · rw [ite_eq_left hw]
    exact hy hw
  · rw [ite_eq_right hw]

omit [CompleteSpace E] in
private lemma chartTransitionTransportCLM_eigenvector_ae_zero_of_notMem
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α β : M) (P₀ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s)
    (hα : α ∉ ChartTransition.transportChartCenters (I := I) (M := M) β) :
    ((ChartTransition.chartTransitionTransportCLM (I := I) (M := M) r s α β P₀ Q
        (Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
          (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i) α Q) :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ)
      =ᵐ[chartLebesgueMeasure (I := I) (M := M) β]
      (fun _ : EuclN => (0 : ℝ)) := by
  classical
  have h_coeFn := ChartTransition.chartTransitionTransportCLM_coeFn_aeEq (I := I) (M := M) r s α β P₀ Q (Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
      (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M)
          g r s) i) α Q)
  refine h_coeFn.trans ?_
  have hΩ_open : IsOpen (chartOverlapEuclid (I := I) (M := M) β α) :=
    chartOverlapEuclid_isOpen (I := I) (M := M) β α
  have hΩ_meas : MeasurableSet (chartOverlapEuclid (I := I) (M := M) β α) :=
    hΩ_open.measurableSet
  have h_restrict_eq :
      (chartLebesgueMeasure (I := I) (M := M) β).restrict
        (chartOverlapEuclid (I := I) (M := M) β α) =
      (volume : Measure EuclN).restrict
        (chartOverlapEuclid (I := I) (M := M) β α) := by
    rw [chartLebesgueMeasure, Measure.restrict_restrict hΩ_meas,
      Set.inter_eq_left.mpr
        (chartOverlapEuclid_subset_chartTarget (I := I) (M := M) β α)]
  have h_on_overlap :
      (fun y => Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) β
          (ChartTransition.transportCoeffManifold (I := I) (M := M) r s α β P₀ Q) y *
        (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M) g r s i α Q)
          (chartTransitionEuclid (I := I) (M := M) β α y))
        =ᵐ[(chartLebesgueMeasure (I := I) (M := M) β).restrict
            (chartOverlapEuclid (I := I) (M := M) β α)]
      (fun _ : EuclN => (0 : ℝ)) := by
    rw [h_restrict_eq]
    have h_gate_target :=
      eigenvectorChartComponentFun_ite_chartPushedPouWeight_zero_ae_zero
        (I := I) (M := M) g r s i α Q
    have h_gate_overlap :
        (fun y => if PouComponentBound.chartPushedPouWeight (I := I) (M := M) α y = 0 then
            RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
              g r s i α Q y
          else 0)
          =ᵐ[(volume : Measure EuclN).restrict
              (chartOverlapEuclid (I := I) (M := M) α β)]
        (fun _ : EuclN => (0 : ℝ)) := by
      rw [chartLebesgueMeasure] at h_gate_target
      exact ae_mono (Measure.restrict_mono_set _
        (chartOverlapEuclid_subset_chartTarget (I := I) (M := M) α β))
        h_gate_target
    have h_gate_transport := chartTransitionEuclid_comp_ae_eq_restrict
      (I := I) (M := M) β α h_gate_overlap
    have h_mem : ∀ᵐ y ∂((volume : Measure EuclN).restrict
        (chartOverlapEuclid (I := I) (M := M) β α)),
        y ∈ chartOverlapEuclid (I := I) (M := M) β α :=
      ae_restrict_mem hΩ_meas
    filter_upwards [h_mem, h_gate_transport] with y hy_mem hy_gate
    have hy_target : y ∈ chartTargetEuclid (I := I) (M := M) β :=
      chartOverlapEuclid_subset_chartTarget (I := I) (M := M) β α hy_mem
    set z : M := (extChartAt I β).symm ((toEuclidean (E := E)).symm y)
      with hz_def
    have hz_sourceβ : z ∈ (chartAt H β).source :=
      Integration.Measure.Chart.symm_toEuclidean_symm_mem_chartAtSource (I := I) (M := M) β hy_target
    have hz_sourceα : z ∈ (chartAt H α).source :=
      (mem_chartOverlapEuclid_iff_of_mem_chartTargetEuclid
        (I := I) (M := M) β α hy_target).mp hy_mem
    have hsymm_target : (toEuclidean (E := E)).symm y ∈
        (extChartAt I β).target := by
      rw [Integration.Measure.Chart.chartTargetEuclid_eq_preimage_symm (I := I) (M := M)] at hy_target
      exact hy_target
    have hy_eq : (toEuclidean (E := E)) (extChartAt I β z) = y := by
      rw [hz_def, (extChartAt I β).right_inv hsymm_target]
      exact (toEuclidean (E := E)).apply_symm_apply y
    have hT_eq : chartTransitionEuclid (I := I) (M := M) β α y =
        (toEuclidean (E := E)) (extChartAt I α z) := by
      rw [← hy_eq]
      exact chartTransitionEuclid_eq_chartα_image (I := I) (M := M) β α hz_sourceβ
    have h_coeff : Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) β
        (ChartTransition.transportCoeffManifold (I := I) (M := M) r s α β P₀ Q) y =
        ChartTransition.transportCoeffManifold (I := I) (M := M) r s α β P₀ Q z := by
      rw [Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) β _ hy_target, ← hz_def]
    by_cases hχβ : ((chartKernelCutoff (I := I) (M := M) β :
        C^∞⟮I, M; ℝ⟯) : M → ℝ) z = 0
    · rw [h_coeff, ChartTransition.transportCoeffManifold_apply, hχβ]
      ring
    · have hχβ_support : z ∈ tsupport
          ((chartKernelCutoff (I := I) (M := M) β : C^∞⟮I, M; ℝ⟯) : M → ℝ) :=
        subset_tsupport _ hχβ
      have hρα : ((Integration.Measure.Riemannian.chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) z = 0 := by
        by_contra hρα_ne
        exact hα (ChartTransition.mem_transportChartCenters_of_pou_cutoff_ne
          (I := I) (M := M) β α hρα_ne hχβ)
      have hw_zero : PouComponentBound.chartPushedPouWeight (I := I) (M := M) α
          (chartTransitionEuclid (I := I) (M := M) β α y) = 0 := by
        rw [hT_eq, chartPushedPouWeight_toEuclidean_extChartAt
          (I := I) (M := M) α hz_sourceα, hρα]
      have hy_gate' : (if PouComponentBound.chartPushedPouWeight (I := I) (M := M) α
            (chartTransitionEuclid (I := I) (M := M) β α y) = 0 then
          RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M) g r s i α Q
            (chartTransitionEuclid (I := I) (M := M) β α y)
        else 0) = 0 := hy_gate
      rw [ite_eq_left hw_zero] at hy_gate'
      rw [hy_gate', mul_zero]
  have h_off_overlap : ∀ y, y ∉ chartOverlapEuclid (I := I) (M := M) β α →
      Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) β
          (ChartTransition.transportCoeffManifold (I := I) (M := M) r s α β P₀ Q) y *
        (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M) g r s i α Q)
          (chartTransitionEuclid (I := I) (M := M) β α y) = 0 := by
    intro y hy_notin
    by_cases hy_target : y ∈ chartTargetEuclid (I := I) (M := M) β
    · set z : M := (extChartAt I β).symm ((toEuclidean (E := E)).symm y)
        with hz_def
      have hz_notin_sourceα : z ∉ (chartAt H α).source := by
        intro hz_sourceα
        exact hy_notin
          ((mem_chartOverlapEuclid_iff_of_mem_chartTargetEuclid
            (I := I) (M := M) β α hy_target).mpr hz_sourceα)
      have hχα_zero : ((chartKernelCutoff (I := I) (M := M) α :
          C^∞⟮I, M; ℝ⟯) : M → ℝ) z = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h =>
          hz_notin_sourceα
            (chartKernelCutoff_tsupport_subset_source (I := I) (M := M) α h))
      have h_coeff_zero : Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) β
          (ChartTransition.transportCoeffManifold (I := I) (M := M) r s α β P₀ Q) y = 0 := by
        rw [Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) β _ hy_target,
          ← hz_def, ChartTransition.transportCoeffManifold_apply, hχα_zero]
        ring
      rw [h_coeff_zero, zero_mul]
    · rw [Integration.Measure.Chart.chartPushedRaw_apply_of_notMem (I := I) (M := M) β _ hy_target,
        zero_mul]
  exact Integration.Measure.ae_eq_of_ae_eq_restrict_of_eqOn_compl hΩ_meas h_on_overlap h_off_overlap

omit [CompleteSpace E] in
private lemma transportSum_eigenvector_ae_zero_of_notMem
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α β : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s)
    (hα : α ∉ ChartTransition.transportChartCenters (I := I) (M := M) β) :
    (fun y => ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
        ((ChartTransition.chartTransitionTransportCLM (I := I) (M := M) r s α β P₀ Q
            (Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
              (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i)
              α Q) :
            Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
      =ᵐ[chartLebesgueMeasure (I := I) (M := M) β]
      (fun _ : EuclN => (0 : ℝ)) := by
  classical
  have h_each : ∀ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
      ((ChartTransition.chartTransitionTransportCLM (I := I) (M := M) r s α β P₀ Q
          (Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
            (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i)
            α Q) :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ)
        =ᵐ[chartLebesgueMeasure (I := I) (M := M) β] (fun _ : EuclN => (0 : ℝ)) :=
    fun Q => chartTransitionTransportCLM_eigenvector_ae_zero_of_notMem
      (I := I) (M := M) g r s i α β P₀ Q hα
  have h_sum := ChartTransition.finsetSum_ae_eq (I := I) (M := M) β
    (Finset.univ : Finset (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s))
    (fun Q _ => h_each Q)
  refine h_sum.trans (Filter.EventuallyEq.of_eq ?_)
  funext y
  rw [Finset.sum_const_zero]

omit [CompleteSpace E] in
theorem eigenvectorSmooth_tensorL2ChartComponent_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (β : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) :
    Integration.L2.Tensor.tensorL2ChartComponent g r s
        (eigenvectorSmooth g r s i : TensorL2 r s g) β P₀ =
      Integration.L2.Tensor.tensorL2ChartComponent g r s
        (Spectrum.tensorResolventEigenbasisVec
          (tensorResolventL2_isCompactOperator g r s) i :
          TensorL2 r s g) β P₀ := by
  classical
  apply Lp.ext
  have h_coe_sum :
      (eigenvectorSmooth (I := I) (M := M) g r s i : TensorL2 r s g) =
        ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
          (eigenvectorSmoothChart (I := I) (M := M) g r s i α :
            TensorL2 r s g) := by
    rw [← Integration.L2.Tensor.smoothToTensorL2_apply (I := I) (M := M) g r s,
      eigenvectorSmooth_eq (I := I) (M := M) g r s i,
      map_sum]
    refine Finset.sum_congr rfl (fun α _ => ?_)
    rw [Integration.L2.Tensor.smoothToTensorL2_apply]
  have h_lhs_sum :
      Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
          (eigenvectorSmooth (I := I) (M := M) g r s i :
            TensorL2 r s g) β P₀ =
        ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
          Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
            (eigenvectorSmoothChart (I := I) (M := M) g r s i α :
              TensorL2 r s g) β P₀ := by
    rw [← Integration.L2.Tensor.tensorL2ChartComponentCLM_apply (I := I) (M := M) g r s β P₀,
      h_coe_sum, map_sum]
    refine Finset.sum_congr rfl (fun α _ => ?_)
    rw [Integration.L2.Tensor.tensorL2ChartComponentCLM_apply]
  rw [h_lhs_sum]
  refine (ChartTransition.coeFn_finsetSum_chartL2 (I := I) (M := M) β
    (chartAtlasPOUFinset (I := I) (M := M))
    (fun α => Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
      (eigenvectorSmoothChart (I := I) (M := M) g r s i α :
        TensorL2 r s g) β P₀)).trans ?_
  have h_lhs_terms :
      (fun y => ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
            (eigenvectorSmoothChart (I := I) (M := M) g r s i α :
              TensorL2 r s g) β P₀ :
            Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
        =ᵐ[chartLebesgueMeasure (I := I) (M := M) β]
      (fun y => ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        (Integration.Measure.Chart.chartPushedRaw I β
            (fun x => ((Integration.Measure.Riemannian.chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) y *
          ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
            ((ChartTransition.chartTransitionTransportCLM (I := I) (M := M) r s α β P₀ Q
                (Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
                  (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                    (tensorResolventL2_isCompactOperator (I := I) (M := M)
                      g r s) i)
                  α Q) :
                Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
              EuclN → ℝ) y)) :=
    ChartTransition.finsetSum_ae_eq (I := I) (M := M) β
      (chartAtlasPOUFinset (I := I) (M := M))
      (fun α _ => eigenvectorSmoothChart_tensorL2ChartComponent_eq_transport_sum
        (I := I) (M := M) g r s i α β P₀)
  refine h_lhs_terms.trans ?_
  refine Filter.EventuallyEq.symm
    ((PouComponentBound.tensorL2ChartComponent_ae_eq_pou_transport_sum (I := I) (M := M)
      g r s (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s) i)
      β P₀).trans ?_)
  have h_subset : ChartTransition.transportChartCenters (I := I) (M := M) β ⊆
      chartAtlasPOUFinset (I := I) (M := M) :=
    transportChartCenters_subset_chartAtlasPOU_finset (I := I) (M := M) β
  set F : M → EuclN → ℝ := fun α y =>
    Integration.Measure.Chart.chartPushedRaw I β
        (fun x => ((Integration.Measure.Riemannian.chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) y *
      ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
        ((ChartTransition.chartTransitionTransportCLM (I := I) (M := M) r s α β P₀ Q
            (Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
              (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i)
              α Q) :
            Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y
    with hF_def
  have h_rhs_eq :
      (fun y => Integration.Measure.Chart.chartPushedRaw I β
          (fun x => ((Integration.Measure.Riemannian.chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) y *
        ∑ γ ∈ ChartTransition.transportChartCenters (I := I) (M := M) β,
          ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
            ((ChartTransition.chartTransitionTransportCLM (I := I) (M := M) r s γ β P₀ Q
                (Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
                  (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                    (tensorResolventL2_isCompactOperator (I := I) (M := M)
                      g r s) i)
                  γ Q) :
                Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
              EuclN → ℝ) y) =
        fun y => ∑ γ ∈ ChartTransition.transportChartCenters (I := I) (M := M) β, F γ y := by
    funext y
    rw [Finset.mul_sum]
  rw [h_rhs_eq]
  have h_union : chartAtlasPOUFinset (I := I) (M := M) =
      ChartTransition.transportChartCenters (I := I) (M := M) β ∪
        (chartAtlasPOUFinset (I := I) (M := M) \
          ChartTransition.transportChartCenters (I := I) (M := M) β) :=
    (Finset.union_sdiff_of_subset h_subset).symm
  have h_disjoint : Disjoint (ChartTransition.transportChartCenters (I := I) (M := M) β)
      (chartAtlasPOUFinset (I := I) (M := M) \
        ChartTransition.transportChartCenters (I := I) (M := M) β) :=
    Finset.disjoint_sdiff
  have h_split : (fun y => ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        F α y) =
      fun y => (∑ γ ∈ ChartTransition.transportChartCenters (I := I) (M := M) β, F γ y) +
        ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M) \
            ChartTransition.transportChartCenters (I := I) (M := M) β, F α y := by
    funext y
    conv_lhs => rw [h_union]
    rw [Finset.sum_union h_disjoint]
  rw [h_split]
  have h_extra : (fun y => ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M) \
          ChartTransition.transportChartCenters (I := I) (M := M) β, F α y)
        =ᵐ[chartLebesgueMeasure (I := I) (M := M) β] (fun _ : EuclN => (0 : ℝ)) := by
    have h_each : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M) \
        ChartTransition.transportChartCenters (I := I) (M := M) β,
        F α =ᵐ[chartLebesgueMeasure (I := I) (M := M) β] (fun _ : EuclN => (0 : ℝ)) := by
      intro α hα
      have hα_notin : α ∉ ChartTransition.transportChartCenters (I := I) (M := M) β :=
        (Finset.mem_sdiff.mp hα).2
      have h_zero := transportSum_eigenvector_ae_zero_of_notMem
        (I := I) (M := M) g r s i α β P₀ hα_notin
      filter_upwards [h_zero] with y hy
      rw [hF_def]
      change Integration.Measure.Chart.chartPushedRaw I β
          (fun x => ((Integration.Measure.Riemannian.chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) y *
        ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
          ((ChartTransition.chartTransitionTransportCLM (I := I) (M := M) r s α β P₀ Q
              (Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
                (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                  (tensorResolventL2_isCompactOperator (I := I) (M := M)
                    g r s) i)
                α Q) :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y =
        (0 : ℝ)
      rw [hy, mul_zero]
    have h_sum := ChartTransition.finsetSum_ae_eq (I := I) (M := M) β
      (chartAtlasPOUFinset (I := I) (M := M) \
        ChartTransition.transportChartCenters (I := I) (M := M) β)
      (fun α hα => h_each α hα)
    refine h_sum.trans (Filter.EventuallyEq.of_eq ?_)
    funext y
    rw [Finset.sum_const_zero]
  filter_upwards [h_extra] with y hy
  rw [show (∑ α ∈ chartAtlasPOUFinset (I := I) (M := M) \
        ChartTransition.transportChartCenters (I := I) (M := M) β, F α y) = 0 from hy,
    add_zero]




end DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative

end
