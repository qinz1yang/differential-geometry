module

public import DifferentialGeometry.Analysis.Sobolev.Chart.ChartTransition.QuasiMeasurePreserving
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.Defs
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




open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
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

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
lemma mem_chartOverlapEuclid_iff_of_mem_chartTargetEuclid
    (β γ : M) {y : EuclN}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) β) :
    y ∈ chartOverlapEuclid (I := I) (M := M) β γ ↔
      (extChartAt I β).symm ((toEuclidean (E := E)).symm y) ∈
        (chartAt H γ).source := by
  classical
  set z : M := (extChartAt I β).symm ((toEuclidean (E := E)).symm y) with hz_def
  have hz_sourceβ : z ∈ (chartAt H β).source :=
    Integration.Measure.Chart.symm_toEuclidean_symm_mem_chartAtSource (I := I) (M := M) β hy
  have hsymm_target : (toEuclidean (E := E)).symm y ∈ (extChartAt I β).target := by
    rw [Integration.Measure.Chart.chartTargetEuclid_eq_preimage_symm (I := I) (M := M)] at hy
    exact hy
  have hy_eq : (toEuclidean (E := E)) (extChartAt I β z) = y := by
    rw [hz_def, (extChartAt I β).right_inv hsymm_target]
    exact (toEuclidean (E := E)).apply_symm_apply y
  constructor
  · rintro ⟨w, ⟨x, hx_in, hxw⟩, hwy⟩
    have hx_eq_z : x = z := by
      have hx_sourceβ : x ∈ (extChartAt I β).source := by
        rw [extChartAt_source (I := I)]; exact hx_in.1
      rw [hz_def, ← hwy, ← hxw, (toEuclidean (E := E)).symm_apply_apply,
        (extChartAt I β).left_inv hx_sourceβ]
    rw [hx_eq_z] at hx_in
    exact hx_in.2
  · intro hz_sourceγ
    exact ⟨extChartAt I β z, ⟨z, ⟨hz_sourceβ, hz_sourceγ⟩, rfl⟩, hy_eq⟩

private def chartKernelCutoffPushed (γ : M) : EuclN → ℝ :=
  Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) γ
    (fun x => ((chartKernelCutoff (I := I) (M := M) γ : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma chartKernelCutoffPushed_eq_one_on_chartPouKernel
    (γ : M) {y : EuclN}
    (hy : y ∈ chartPouKernel (I := I) (M := M) γ) :
    chartKernelCutoffPushed (I := I) (M := M) γ y = 1 := by
  classical
  rw [chartPouKernel] at hy
  obtain ⟨v, ⟨w, hw_support, hwv⟩, hvy⟩ := hy
  have hw_sourceγ : w ∈ (chartAt H γ).source :=
    (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I M) γ hw_support
  have hw_extsrc : w ∈ (extChartAt I γ).source := by
    rw [extChartAt_source (I := I)]; exact hw_sourceγ
  have hy_target : y ∈ chartTargetEuclid (I := I) (M := M) γ :=
    chartPouKernel_subset_chartTargetEuclid (I := I) (M := M) γ
      ⟨v, ⟨w, hw_support, hwv⟩, hvy⟩
  have hsymm : (extChartAt I γ).symm ((toEuclidean (E := E)).symm y) = w := by
    rw [← hvy, ← hwv, (toEuclidean (E := E)).symm_apply_apply,
      (extChartAt I γ).left_inv hw_extsrc]
  unfold chartKernelCutoffPushed
  rw [Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) γ _ hy_target, hsymm]
  exact chartKernelCutoff_eqOn_one (I := I) (M := M) γ hw_support

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma chartKernelCutoffPushed_toEuclidean_extChartAt
    (γ : M) {z : M} (hz : z ∈ (chartAt H γ).source) :
    chartKernelCutoffPushed (I := I) (M := M) γ
        ((toEuclidean (E := E)) (extChartAt I γ z)) =
      ((chartKernelCutoff (I := I) (M := M) γ : C^∞⟮I, M; ℝ⟯) : M → ℝ) z := by
  unfold chartKernelCutoffPushed
  rw [Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) γ _
      (toEuclidean_extChartAt_mem_chartTargetEuclid (I := I) (M := M) γ hz),
    symm_toEuclidean_symm_toEuclidean_extChartAt (I := I) (M := M) γ hz]

omit [CompleteSpace E] in
private lemma eigenvectorChartComponentFun_ae_eq_chartKernelCutoffPushed_mul
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (γ : M) (Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) :
    RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M) g r s i γ Q
      =ᵐ[(volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) γ)]
      (fun y => chartKernelCutoffPushed (I := I) (M := M) γ y *
        RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
          g r s i γ Q y) := by
  classical
  have hK_meas : MeasurableSet (chartPouKernel (I := I) (M := M) γ) :=
    chartPouKernel_measurableSet (I := I) (M := M) γ
  have h_on_K : ∀ᵐ y ∂((volume : Measure EuclN).restrict
      (chartTargetEuclid (I := I) (M := M) γ)),
      y ∈ chartPouKernel (I := I) (M := M) γ →
        RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M) g r s i γ Q y =
          chartKernelCutoffPushed (I := I) (M := M) γ y *
            RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
              g r s i γ Q y := by
    refine Filter.Eventually.of_forall (fun y hy => ?_)
    rw [chartKernelCutoffPushed_eq_one_on_chartPouKernel (I := I) (M := M) γ hy,
      one_mul]
  have h_off_raw :=
    IteratedRegularity.eigenvectorChartComponentFun_ae_zero_off_chartPouKernel
      (I := I) (M := M) g r s i γ Q
  have h_off_restrict :
      RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M) g r s i γ Q
        =ᵐ[((volume : Measure EuclN).restrict
            (chartTargetEuclid (I := I) (M := M) γ)).restrict
            (chartPouKernel (I := I) (M := M) γ)ᶜ]
        (fun _ : EuclN => (0 : ℝ)) := by
    have h_restrict_eq :
        ((volume : Measure EuclN).restrict
            (chartTargetEuclid (I := I) (M := M) γ)).restrict
          (chartPouKernel (I := I) (M := M) γ)ᶜ =
        (volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) γ \
            chartPouKernel (I := I) (M := M) γ) := by
      rw [Measure.restrict_restrict hK_meas.compl, Set.inter_comm,
        ← Set.sdiff_eq]
    rw [h_restrict_eq]
    exact h_off_raw
  have h_off_K : ∀ᵐ y ∂((volume : Measure EuclN).restrict
      (chartTargetEuclid (I := I) (M := M) γ)),
      y ∉ chartPouKernel (I := I) (M := M) γ →
        RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M) g r s i γ Q y =
          chartKernelCutoffPushed (I := I) (M := M) γ y *
            RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
              g r s i γ Q y := by
    have h_imp := (ae_restrict_iff' hK_meas.compl).mp h_off_restrict
    filter_upwards [h_imp] with y hy hy_off
    have hy_zero : RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
        g r s i γ Q y = 0 := hy hy_off
    rw [hy_zero, mul_zero]
  filter_upwards [h_on_K, h_off_K] with y hy_on hy_off
  by_cases hy_mem : y ∈ chartPouKernel (I := I) (M := M) γ
  · exact hy_on hy_mem
  · exact hy_off hy_mem

omit [CompleteSpace E] in
private lemma chosenComp_comp_chartTransition_ae_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (β γ : M) (Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) :
    (fun y => chosenComp (I := I) (M := M) g r s i γ Q
        (chartTransitionEuclid (I := I) (M := M) β γ y))
      =ᵐ[(volume : Measure EuclN).restrict
          (chartOverlapEuclid (I := I) (M := M) β γ)]
      (fun y => RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
        g r s i γ Q
        (chartTransitionEuclid (I := I) (M := M) β γ y)) := by
  have h_target := (Classical.choose_spec
    (exists_smooth_eigenvectorChartComponent_representative
      (I := I) (M := M) g r s i γ Q)).2.2.2
  have h_overlap :
      chosenComp (I := I) (M := M) g r s i γ Q
        =ᵐ[(volume : Measure EuclN).restrict
            (chartOverlapEuclid (I := I) (M := M) γ β)]
        RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M) g r s i γ Q :=
    ae_mono (Measure.restrict_mono_set _
      (chartOverlapEuclid_subset_chartTarget (I := I) (M := M) γ β)) h_target
  exact chartTransitionEuclid_comp_ae_eq_restrict (I := I) (M := M) β γ h_overlap

omit [CompleteSpace E] in
private lemma eigenvectorChartComponentFun_comp_chartTransition_ae_eq_cutoff_mul
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (β γ : M) (Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) :
    (fun y => RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
        g r s i γ Q
        (chartTransitionEuclid (I := I) (M := M) β γ y))
      =ᵐ[(volume : Measure EuclN).restrict
          (chartOverlapEuclid (I := I) (M := M) β γ)]
      (fun y => chartKernelCutoffPushed (I := I) (M := M) γ
          (chartTransitionEuclid (I := I) (M := M) β γ y) *
        RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
          g r s i γ Q
          (chartTransitionEuclid (I := I) (M := M) β γ y)) := by
  have h_target :=
    eigenvectorChartComponentFun_ae_eq_chartKernelCutoffPushed_mul
      (I := I) (M := M) g r s i γ Q
  have h_overlap :
      RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M) g r s i γ Q
        =ᵐ[(volume : Measure EuclN).restrict
            (chartOverlapEuclid (I := I) (M := M) γ β)]
        (fun y => chartKernelCutoffPushed (I := I) (M := M) γ y *
          RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
            g r s i γ Q y) :=
    ae_mono (Measure.restrict_mono_set _
      (chartOverlapEuclid_subset_chartTarget (I := I) (M := M) γ β)) h_target
  exact chartTransitionEuclid_comp_ae_eq_restrict (I := I) (M := M) β γ h_overlap

open Classical in
omit [CompleteSpace E] in
theorem eigenvectorSmoothChart_transport_term_aeEq
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (β γ : M) (P₀ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) :
    (fun y => Integration.Measure.Chart.chartPushedRaw I β
        (fun x => ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) y *
      Integration.Measure.Chart.chartPushedRaw I β
        (fun x => if x ∈ (chartAt H γ).source then
          ChartTransition.TensorChartTransition.transitionCoeff (E := E) (I := I) (M := M) r s γ β P₀ Q x *
            DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s
              (eigenvectorSmoothChart (I := I) (M := M) g r s i γ)
              γ Q.1 Q.2 x
          else 0) y)
      =ᵐ[chartLebesgueMeasure (I := I) (M := M) β]
    (fun y => Integration.Measure.Chart.chartPushedRaw I β
        (fun x => ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) y *
      ((ChartTransition.chartTransitionTransportCLM (I := I) (M := M) r s γ β P₀ Q
          (Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
            (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i) γ Q) :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y) := by
  classical
  set W : EuclN → ℝ := fun y => Integration.Measure.Chart.chartPushedRaw I β
    (fun x => ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) y with hW_def
  set A : EuclN → ℝ := fun y => Integration.Measure.Chart.chartPushedRaw I β
    (fun x => if x ∈ (chartAt H γ).source then
      ChartTransition.TensorChartTransition.transitionCoeff (E := E) (I := I) (M := M) r s γ β P₀ Q x *
        DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s
          (eigenvectorSmoothChart (I := I) (M := M) g r s i γ)
          γ Q.1 Q.2 x
      else 0) y with hA_def
  set B : EuclN → ℝ := fun y =>
    ((ChartTransition.chartTransitionTransportCLM (I := I) (M := M) r s γ β P₀ Q
        (Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
          (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i) γ Q) :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y with hB_def
  set RHS : EuclN → ℝ := fun y =>
    Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) β
        (ChartTransition.transportCoeffManifold (I := I) (M := M) r s γ β P₀ Q) y *
      RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M) g r s i γ Q
        (chartTransitionEuclid (I := I) (M := M) β γ y) with hRHS_def
  have hB_eq : B =ᵐ[chartLebesgueMeasure (I := I) (M := M) β] RHS := by
    have h := ChartTransition.chartTransitionTransportCLM_coeFn_aeEq (I := I) (M := M) r s γ β
      P₀ Q (Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
        (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M)
            g r s) i) γ Q)
    exact h.trans (Filter.EventuallyEq.of_eq rfl)
  have h_goal : (fun y => W y * A y)
      =ᵐ[chartLebesgueMeasure (I := I) (M := M) β] (fun y => W y * RHS y) := by
    have hΩ_open : IsOpen (chartOverlapEuclid (I := I) (M := M) β γ) :=
      chartOverlapEuclid_isOpen (I := I) (M := M) β γ
    have hΩ_meas : MeasurableSet (chartOverlapEuclid (I := I) (M := M) β γ) :=
      hΩ_open.measurableSet
    have h_restrict_eq :
        (chartLebesgueMeasure (I := I) (M := M) β).restrict
          (chartOverlapEuclid (I := I) (M := M) β γ) =
        (volume : Measure EuclN).restrict
          (chartOverlapEuclid (I := I) (M := M) β γ) := by
      rw [chartLebesgueMeasure, Measure.restrict_restrict hΩ_meas,
        Set.inter_eq_left.mpr
          (chartOverlapEuclid_subset_chartTarget (I := I) (M := M) β γ)]
    have h_on_overlap : (fun y => W y * A y)
        =ᵐ[(chartLebesgueMeasure (I := I) (M := M) β).restrict
            (chartOverlapEuclid (I := I) (M := M) β γ)]
        (fun y => W y * RHS y) := by
      rw [h_restrict_eq]
      have h_mem : ∀ᵐ y ∂((volume : Measure EuclN).restrict
          (chartOverlapEuclid (I := I) (M := M) β γ)),
          y ∈ chartOverlapEuclid (I := I) (M := M) β γ :=
        ae_restrict_mem hΩ_meas
      have h_cc := chosenComp_comp_chartTransition_ae_eq
        (I := I) (M := M) g r s i β γ Q
      have h_kc :=
        eigenvectorChartComponentFun_comp_chartTransition_ae_eq_cutoff_mul
          (I := I) (M := M) g r s i β γ Q
      filter_upwards [h_mem, h_cc, h_kc] with y hy_mem hy_cc hy_kc
      have hy_target : y ∈ chartTargetEuclid (I := I) (M := M) β :=
        chartOverlapEuclid_subset_chartTarget (I := I) (M := M) β γ hy_mem
      set z : M := (extChartAt I β).symm ((toEuclidean (E := E)).symm y)
        with hz_def
      have hz_sourceβ : z ∈ (chartAt H β).source :=
        Integration.Measure.Chart.symm_toEuclidean_symm_mem_chartAtSource (I := I) (M := M) β hy_target
      have hz_sourceγ : z ∈ (chartAt H γ).source :=
        (mem_chartOverlapEuclid_iff_of_mem_chartTargetEuclid
          (I := I) (M := M) β γ hy_target).mp hy_mem
      set zγ : EuclN := (toEuclidean (E := E)) (extChartAt I γ z) with hzγ_def
      have hsymm_target : (toEuclidean (E := E)).symm y ∈
          (extChartAt I β).target := by
        rw [Integration.Measure.Chart.chartTargetEuclid_eq_preimage_symm (I := I) (M := M)] at hy_target
        exact hy_target
      have hy_eq : (toEuclidean (E := E)) (extChartAt I β z) = y := by
        rw [hz_def, (extChartAt I β).right_inv hsymm_target]
        exact (toEuclidean (E := E)).apply_symm_apply y
      have hT_eq : chartTransitionEuclid (I := I) (M := M) β γ y = zγ := by
        rw [← hy_eq, hzγ_def]
        exact chartTransitionEuclid_eq_chartα_image (I := I) (M := M) β γ hz_sourceβ
      have hA_y : A y =
          ChartTransition.TensorChartTransition.transitionCoeff (E := E) (I := I) (M := M) r s γ β P₀ Q z *
            chosenComp (I := I) (M := M) g r s i γ Q zγ := by
        rw [hA_def]
        simp only
        rw [Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) β _ hy_target,
          ← hz_def, ite_eq_left hz_sourceγ]
        congr 1
        have h_raw := tensorChartComponentRaw_eigenvectorSmoothChart_self
          (I := I) (M := M) g r s i γ Q
          (toEuclidean_extChartAt_mem_chartTargetEuclid (I := I) (M := M) γ
            hz_sourceγ)
        rw [symm_toEuclidean_symm_toEuclidean_extChartAt
          (I := I) (M := M) γ hz_sourceγ] at h_raw
        rw [h_raw, hzγ_def]
      have hRHS_y : RHS y =
          (((chartKernelCutoff (I := I) (M := M) β :
                C^∞⟮I, M; ℝ⟯) : M → ℝ) z *
            ((chartKernelCutoff (I := I) (M := M) γ :
                C^∞⟮I, M; ℝ⟯) : M → ℝ) z *
            ChartTransition.TensorChartTransition.transitionCoeff (E := E) (I := I) (M := M) r s γ β P₀ Q z) *
          RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
            g r s i γ Q zγ := by
        rw [hRHS_def]
        simp only
        rw [Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) β _ hy_target,
          ← hz_def, ChartTransition.transportCoeffManifold_apply, hT_eq]
      have h_cutγ : chartKernelCutoffPushed (I := I) (M := M) γ zγ =
          ((chartKernelCutoff (I := I) (M := M) γ : C^∞⟮I, M; ℝ⟯) : M → ℝ) z := by
        rw [hzγ_def]
        exact chartKernelCutoffPushed_toEuclidean_extChartAt
          (I := I) (M := M) γ hz_sourceγ
      rw [hT_eq] at hy_cc hy_kc
      rw [h_cutγ] at hy_kc
      set Eγ : ℝ := RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
        g r s i γ Q zγ with hEγ_def
      rw [hA_y, hy_cc, hRHS_y]
      by_cases hWy : W y = 0
      · rw [hWy, zero_mul, zero_mul]
      · have hWy_val : W y =
            ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) z := by
          rw [hW_def]
          simp only
          rw [Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) β _ hy_target,
            ← hz_def]
        have hz_pou : z ∈ tsupport
            (fun x : M => ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) := by
          refine subset_tsupport _ ?_
          rw [Function.mem_support]
          rw [hWy_val] at hWy
          exact hWy
        have h_cutβ : ((chartKernelCutoff (I := I) (M := M) β :
            C^∞⟮I, M; ℝ⟯) : M → ℝ) z = 1 :=
          chartKernelCutoff_eqOn_one (I := I) (M := M) β hz_pou
        rw [h_cutβ, one_mul]
        rw [show ChartTransition.TensorChartTransition.transitionCoeff (E := E) (I := I) (M := M) r s γ β P₀ Q z * Eγ =
            ChartTransition.TensorChartTransition.transitionCoeff (E := E) (I := I) (M := M) r s γ β P₀ Q z *
              (((chartKernelCutoff (I := I) (M := M) γ :
                  C^∞⟮I, M; ℝ⟯) : M → ℝ) z * Eγ) from by rw [← hy_kc]]
        ring
    have h_off_overlap : ∀ y, y ∉ chartOverlapEuclid (I := I) (M := M) β γ →
        W y * A y = W y * RHS y := by
      intro y hy_notin
      by_cases hy_target : y ∈ chartTargetEuclid (I := I) (M := M) β
      · set z : M := (extChartAt I β).symm ((toEuclidean (E := E)).symm y)
          with hz_def
        have hz_notin_sourceγ : z ∉ (chartAt H γ).source := by
          intro hz_sourceγ
          exact hy_notin
            ((mem_chartOverlapEuclid_iff_of_mem_chartTargetEuclid
              (I := I) (M := M) β γ hy_target).mpr hz_sourceγ)
        have hA_y : A y = 0 := by
          rw [hA_def]
          simp only
          rw [Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) β _ hy_target,
            ← hz_def, ite_eq_right hz_notin_sourceγ]
        have hRHS_y : RHS y = 0 := by
          rw [hRHS_def]
          simp only
          have h_cutγ_zero : ((chartKernelCutoff (I := I) (M := M) γ :
              C^∞⟮I, M; ℝ⟯) : M → ℝ) z = 0 :=
            image_eq_zero_of_notMem_tsupport (fun h =>
              hz_notin_sourceγ
                (chartKernelCutoff_tsupport_subset_source (I := I) (M := M) γ h))
          have h_coeff_zero : Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) β
              (ChartTransition.transportCoeffManifold (I := I) (M := M) r s γ β P₀ Q) y = 0 := by
            rw [Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) β _ hy_target,
              ← hz_def, ChartTransition.transportCoeffManifold_apply, h_cutγ_zero]
            ring
          rw [h_coeff_zero, zero_mul]
        rw [hA_y, hRHS_y]
      · have hWy : W y = 0 := by
          rw [hW_def]
          simp only
          exact Integration.Measure.Chart.chartPushedRaw_apply_of_notMem (I := I) (M := M) β _ hy_target
        rw [hWy, zero_mul, zero_mul]
    exact DifferentialGeometry.Analysis.Integration.Measure.ae_eq_of_ae_eq_restrict_of_eqOn_compl
      hΩ_meas h_on_overlap
      h_off_overlap
  refine h_goal.trans ?_
  exact (Filter.EventuallyEq.refl _ W).mul hB_eq.symm




end DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative

end
