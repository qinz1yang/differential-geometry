module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.SmoothRepresentative
public import DifferentialGeometry.Analysis.Sobolev.Tensor.Representative
public import DifferentialGeometry.Analysis.Sobolev.Embedding.Tensor.SmoothCompleteness
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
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
import all Mathlib.MeasureTheory.OuterMeasure.Defs
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section


noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators Matrix
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction




open DifferentialGeometry.Analysis.Integration.Measure.Family
open DifferentialGeometry.Analysis.Integration.L2.Hilbert
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Geometry.Coordinates.Tensor.Components
open DifferentialGeometry.Analysis.Sobolev.Euclidean


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

private lemma chartTargetEuclid_sdiff_chartPouKernel_isOpen' (α : M) :
    IsOpen (chartTargetEuclid (I := I) (M := M) α \
      Tensor.EllipticBridge.EigenvectorWeakSolution.chartPouKernel (I := I) (M := M) α) :=
  (DifferentialGeometry.Analysis.Elliptic.chartTargetEuclid_isOpen
    (I := I) (M := M) α).sdiff
    (Tensor.EllipticBridge.EigenvectorWeakSolution.chartPouKernel_isCompact (I := I) (M := M) α).isClosed

omit [CompactSpace M] [I.Boundaryless] in
private lemma chartTargetEuclid_sdiff_chartPouKernel_subset' (α : M) :
    chartTargetEuclid (I := I) (M := M) α \
        Tensor.EllipticBridge.EigenvectorWeakSolution.chartPouKernel (I := I) (M := M) α ⊆
      chartTargetEuclid (I := I) (M := M) α :=
  Set.sdiff_subset

theorem exists_smooth_supercritical_chart_component_representative
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (w : TensorL2 r s g) (α : M)
    (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx
      (E := E) r s)
    (h_all : ∀ k : ℕ,
      MemWkp (d := Module.finrank ℝ E) (2 * k) 2
        (fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s w α P₀ :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
        (chartTargetEuclid (I := I) (M := M) α)) :
    ∃ u_smooth : EuclN → ℝ,
      ContDiffOn ℝ (∞ : WithTop ℕ∞) u_smooth
        (chartTargetEuclid (I := I) (M := M) α) ∧
      HasCompactSupport u_smooth ∧
      tsupport u_smooth ⊆ chartTargetEuclid (I := I) (M := M) α ∧
      u_smooth =ᵐ[(volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α)]
        (fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s w α P₀ :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y) := by
  classical
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hΩ_def
  set u : EuclN → ℝ :=
    (fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s w α P₀ :
      Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y) with hu_def
  set K : Set EuclN := Tensor.EllipticBridge.EigenvectorWeakSolution.chartPouKernel (I := I) (M := M) α with hK_def
  have hΩ_open : IsOpen Ω :=
    DifferentialGeometry.Analysis.Elliptic.chartTargetEuclid_isOpen
      (I := I) (M := M) α
  have hK_compact : IsCompact K := Tensor.EllipticBridge.EigenvectorWeakSolution.chartPouKernel_isCompact (I := I) (M := M) α
  have hK_subset_Ω : K ⊆ Ω :=
    Tensor.EllipticBridge.EigenvectorWeakSolution.chartPouKernel_subset_chartTargetEuclid (I := I) (M := M) α
  have hu_memWkp : ∀ k : ℕ,
      MemWkp (d := Module.finrank ℝ E) k 2 u Ω := by
    intro k
    exact MemWkp.le_of_le (d := Module.finrank ℝ E)
      (by omega : k ≤ 2 * k) (h_all k)
  have hu_ae_zero :
      u =ᵐ[(volume : Measure EuclN).restrict (Ω \ K)]
        (fun _ : EuclN => (0 : ℝ)) :=
    Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Chart.tensorL2ChartComponent_aeEq_zero_off_chartPouKernel
      (I := I) (M := M) g r s w α P₀
  obtain ⟨u_smooth, hu_smooth_cdiff, hu_smooth_compact, hu_smooth_tsupp,
      hu_ae_u_smooth⟩ :=
    DifferentialGeometry.Analysis.Sobolev.exists_smoothCcSection_of_forall_memWkp
      (d := Module.finrank ℝ E)
      hΩ_open hK_compact hK_subset_Ω hu_memWkp hu_ae_zero
  exact ⟨u_smooth, hu_smooth_cdiff, hu_smooth_compact, hu_smooth_tsupp, hu_ae_u_smooth⟩

variable (g : SmoothRiemannianMetric I M) (r s : ℕ)

def wChartComp (w : TensorL2 r s g) (α : M)
    (P : TensorCompIdx (E := E) r s) : EuclN → ℝ :=
  fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s w α P :
    Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y

def smoothChartComponentRepresentative (w : TensorL2 r s g)
    (h_all : ∀ k : ℕ, ∀ (α : M) (P₀ : TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) (2 * k) 2
        (wChartComp (I := I) (M := M) g r s w α P₀)
        (chartTargetEuclid (I := I) (M := M) α))
    (α : M) (P : TensorCompIdx (E := E) r s) : EuclN → ℝ :=
  Classical.choose
    (exists_smooth_supercritical_chart_component_representative
      (I := I) (M := M) g r s w α P (fun k => h_all k α P))

lemma contDiffOn_smoothChartComponentRepresentative (w : TensorL2 r s g)
    (h_all : ∀ k : ℕ, ∀ (α : M) (P₀ : TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) (2 * k) 2
        (wChartComp (I := I) (M := M) g r s w α P₀)
        (chartTargetEuclid (I := I) (M := M) α))
    (α : M) (P : TensorCompIdx (E := E) r s) :
    ContDiffOn ℝ ∞ (smoothChartComponentRepresentative (I := I) (M := M) g r s w h_all α P)
      (chartTargetEuclid (I := I) (M := M) α) :=
  (Classical.choose_spec
    (exists_smooth_supercritical_chart_component_representative
      (I := I) (M := M) g r s w α P (fun k => h_all k α P))).1

private lemma smoothChartComponentRepresentative_hasCompactSupport (w : TensorL2 r s g)
    (h_all : ∀ k : ℕ, ∀ (α : M) (P₀ : TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) (2 * k) 2
        (wChartComp (I := I) (M := M) g r s w α P₀)
        (chartTargetEuclid (I := I) (M := M) α))
    (α : M) (P : TensorCompIdx (E := E) r s) :
    HasCompactSupport (smoothChartComponentRepresentative (I := I) (M := M) g r s w h_all α P) :=
  (Classical.choose_spec
    (exists_smooth_supercritical_chart_component_representative
      (I := I) (M := M) g r s w α P (fun k => h_all k α P))).2.1

private lemma smoothChartComponentRepresentative_tsupport (w : TensorL2 r s g)
    (h_all : ∀ k : ℕ, ∀ (α : M) (P₀ : TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) (2 * k) 2
        (wChartComp (I := I) (M := M) g r s w α P₀)
        (chartTargetEuclid (I := I) (M := M) α))
    (α : M) (P : TensorCompIdx (E := E) r s) :
    tsupport (smoothChartComponentRepresentative (I := I) (M := M) g r s w h_all α P) ⊆
      chartTargetEuclid (I := I) (M := M) α :=
  (Classical.choose_spec
    (exists_smooth_supercritical_chart_component_representative
      (I := I) (M := M) g r s w α P (fun k => h_all k α P))).2.2.1

private lemma smoothChartComponentRepresentative_ae_eq (w : TensorL2 r s g)
    (h_all : ∀ k : ℕ, ∀ (α : M) (P₀ : TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) (2 * k) 2
        (wChartComp (I := I) (M := M) g r s w α P₀)
        (chartTargetEuclid (I := I) (M := M) α))
    (α : M) (P : TensorCompIdx (E := E) r s) :
    smoothChartComponentRepresentative (I := I) (M := M) g r s w h_all α P
      =ᵐ[(volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α)]
      wChartComp (I := I) (M := M) g r s w α P :=
  (Classical.choose_spec
    (exists_smooth_supercritical_chart_component_representative
      (I := I) (M := M) g r s w α P (fun k => h_all k α P))).2.2.2

private lemma smoothChartComponentRepresentative_hsupp (w : TensorL2 r s g)
    (h_all : ∀ k : ℕ, ∀ (α : M) (P₀ : TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) (2 * k) 2
        (wChartComp (I := I) (M := M) g r s w α P₀)
        (chartTargetEuclid (I := I) (M := M) α))
    (α : M) :
    ∀ P : TensorCompIdx (E := E) r s,
      HasCompactSupport (smoothChartComponentRepresentative (I := I) (M := M) g r s w h_all α P) ∧
        tsupport (smoothChartComponentRepresentative (I := I) (M := M) g r s w h_all α P) ⊆
          chartTargetEuclid (I := I) (M := M) α :=
  fun P => ⟨smoothChartComponentRepresentative_hasCompactSupport (I := I) (M := M) g r s w h_all α P,
    smoothChartComponentRepresentative_tsupport (I := I) (M := M) g r s w h_all α P⟩

private def wSmoothChart (w : TensorL2 r s g)
    (h_all : ∀ k : ℕ, ∀ (α : M) (P₀ : TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) (2 * k) 2
        (wChartComp (I := I) (M := M) g r s w α P₀)
        (chartTargetEuclid (I := I) (M := M) α))
    (α : M) : Integration.L2.SmoothSections.SmoothCcTensor g r s :=
  Tensor.EllipticBridge.Representation.tensorBundleSectionOfChartComponents (I := I) (M := M) g r s α
    (smoothChartComponentRepresentative (I := I) (M := M) g r s w h_all α)
    (contDiffOn_smoothChartComponentRepresentative (I := I) (M := M) g r s w h_all α)
    (smoothChartComponentRepresentative_hsupp (I := I) (M := M) g r s w h_all α)

private lemma tensorChartComponentRaw_wSmoothChart_self (w : TensorL2 r s g)
    (h_all : ∀ k : ℕ, ∀ (α : M) (P₀ : TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) (2 * k) 2
        (wChartComp (I := I) (M := M) g r s w α P₀)
        (chartTargetEuclid (I := I) (M := M) α))
    (α : M) (P : TensorCompIdx (E := E) r s)
    {y : EuclN} (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    tensorChartComponentRaw (I := I) (M := M) g r s
        (wSmoothChart (I := I) (M := M) g r s w h_all α)
        α P.1 P.2 ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) =
      smoothChartComponentRepresentative (I := I) (M := M) g r s w h_all α P y :=
  Tensor.EllipticBridge.Representation.tensorChartComponentRaw_tensorBundleSectionOfChartComponents
    (I := I) (M := M) g r s α
    (smoothChartComponentRepresentative (I := I) (M := M) g r s w h_all α)
    (contDiffOn_smoothChartComponentRepresentative (I := I) (M := M) g r s w h_all α)
    (smoothChartComponentRepresentative_hsupp (I := I) (M := M) g r s w h_all α) P hy

private lemma wSmoothChart_toSection_eq_zero_off_source (w : TensorL2 r s g)
    (h_all : ∀ k : ℕ, ∀ (α : M) (P₀ : TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) (2 * k) 2
        (wChartComp (I := I) (M := M) g r s w α P₀)
        (chartTargetEuclid (I := I) (M := M) α))
    (α : M) {x : M} (hx : x ∉ (chartAt H α).source) :
    (wSmoothChart (I := I) (M := M) g r s w h_all α).toSection x = 0 :=
  Tensor.EllipticBridge.Representation.tensorBundleSectionOfChartComponents_toSection_eq_zero_off_source
    (I := I) (M := M) g r s α
    (smoothChartComponentRepresentative (I := I) (M := M) g r s w h_all α)
    (contDiffOn_smoothChartComponentRepresentative (I := I) (M := M) g r s w h_all α)
    (smoothChartComponentRepresentative_hsupp (I := I) (M := M) g r s w h_all α) hx

private lemma tensorChartComponentRaw_wSmoothChart_eq_zero_off_source
    (w : TensorL2 r s g)
    (h_all : ∀ k : ℕ, ∀ (α : M) (P₀ : TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) (2 * k) 2
        (wChartComp (I := I) (M := M) g r s w α P₀)
        (chartTargetEuclid (I := I) (M := M) α))
    (α β : M) (P : TensorCompIdx (E := E) r s) {x : M}
    (hx : x ∉ (chartAt H α).source) :
    tensorChartComponentRaw (I := I) (M := M) g r s
        (wSmoothChart (I := I) (M := M) g r s w h_all α)
        β P.1 P.2 x = 0 := by
  rw [DifferentialGeometry.Geometry.Coordinates.Tensor.tensorChartComponentRaw_def]
  have hsec : (wSmoothChart (I := I) (M := M) g r s w h_all α).toSection x = 0 :=
    wSmoothChart_toSection_eq_zero_off_source (I := I) (M := M) g r s w h_all α hx
  rw [show tensorTrivProj (I := I) (M := M) g r s
        (wSmoothChart (I := I) (M := M) g r s w h_all α) β x =
      (trivializationAt (TensorRSModel r s ℝ E)
        (fun y : M => TensorRSSpace r s I y) β).continuousLinearMapAt ℝ x
        ((wSmoothChart (I := I) (M := M) g r s w h_all α).toSection x)
      from rfl, hsec, ContinuousLinearMap.map_zero, ContinuousLinearMap.map_zero]

private def wSmooth (w : TensorL2 r s g)
    (h_all : ∀ k : ℕ, ∀ (α : M) (P₀ : TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) (2 * k) 2
        (wChartComp (I := I) (M := M) g r s w α P₀)
        (chartTargetEuclid (I := I) (M := M) α)) : Integration.L2.SmoothSections.SmoothCcTensor g r s :=
  ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
    wSmoothChart (I := I) (M := M) g r s w h_all α

private lemma wSmooth_eq (w : TensorL2 r s g)
    (h_all : ∀ k : ℕ, ∀ (α : M) (P₀ : TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) (2 * k) 2
        (wChartComp (I := I) (M := M) g r s w α P₀)
        (chartTargetEuclid (I := I) (M := M) α)) :
    wSmooth (I := I) (M := M) g r s w h_all =
      ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        wSmoothChart (I := I) (M := M) g r s w h_all α := rfl

open Classical in
private lemma chartPushedRaw_ite_transitionSum_eq_finsetSum_w (w : TensorL2 r s g)
    (h_all : ∀ k : ℕ, ∀ (α : M) (P₀ : TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) (2 * k) 2
        (wChartComp (I := I) (M := M) g r s w α P₀)
        (chartTargetEuclid (I := I) (M := M) α))
    (α β : M) (P₀ : TensorCompIdx (E := E) r s) (y : EuclN) :
    Integration.Measure.Chart.chartPushedRaw I β
        (fun x => if x ∈ (chartAt H α).source then
          ∑ Q : TensorCompIdx (E := E) r s,
            Tensor.EllipticBridge.ChartTransition.TensorChartTransition.transitionCoeff (E := E) (I := I) (M := M) r s α β P₀ Q x *
              tensorChartComponentRaw (I := I) (M := M) g r s
                (wSmoothChart (I := I) (M := M) g r s w h_all α)
                α Q.1 Q.2 x
          else 0) y =
      ∑ Q : TensorCompIdx (E := E) r s,
        Integration.Measure.Chart.chartPushedRaw I β
          (fun x => if x ∈ (chartAt H α).source then
            Tensor.EllipticBridge.ChartTransition.TensorChartTransition.transitionCoeff (E := E) (I := I) (M := M) r s α β P₀ Q x *
              tensorChartComponentRaw (I := I) (M := M) g r s
                (wSmoothChart (I := I) (M := M) g r s w h_all α)
                α Q.1 Q.2 x
          else 0) y := by
  classical
  have h_ite :
      (fun x => if x ∈ (chartAt H α).source then
          ∑ Q : TensorCompIdx (E := E) r s,
            Tensor.EllipticBridge.ChartTransition.TensorChartTransition.transitionCoeff (E := E) (I := I) (M := M) r s α β P₀ Q x *
              tensorChartComponentRaw (I := I) (M := M) g r s
                (wSmoothChart (I := I) (M := M) g r s w h_all α)
                α Q.1 Q.2 x
          else 0) =
        fun x => ∑ Q : TensorCompIdx (E := E) r s,
          (if x ∈ (chartAt H α).source then
            Tensor.EllipticBridge.ChartTransition.TensorChartTransition.transitionCoeff (E := E) (I := I) (M := M) r s α β P₀ Q x *
              tensorChartComponentRaw (I := I) (M := M) g r s
                (wSmoothChart (I := I) (M := M) g r s w h_all α)
                α Q.1 Q.2 x
          else 0) := by
    funext x
    exact Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.ite_finsetSum_eq_finsetSum_ite (Finset.univ) _ _
  rw [h_ite]
  exact Tensor.EllipticBridge.ChartTransition.chartPushedRaw_finsetSum (I := I) (M := M) β
    (Finset.univ : Finset (TensorCompIdx (E := E) r s))
    (fun Q x => if x ∈ (chartAt H α).source then
      Tensor.EllipticBridge.ChartTransition.TensorChartTransition.transitionCoeff (E := E) (I := I) (M := M) r s α β P₀ Q x *
        tensorChartComponentRaw (I := I) (M := M) g r s
          (wSmoothChart (I := I) (M := M) g r s w h_all α)
          α Q.1 Q.2 x
    else 0) y

open Classical in
private lemma raw_wSmoothChart_eq_ite (w : TensorL2 r s g)
    (h_all : ∀ k : ℕ, ∀ (α : M) (P₀ : TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) (2 * k) 2
        (wChartComp (I := I) (M := M) g r s w α P₀)
        (chartTargetEuclid (I := I) (M := M) α))
    (α β : M) (P₀ : TensorCompIdx (E := E) r s)
    {x : M} (hxβ : x ∈ (chartAt H β).source) :
    tensorChartComponentRaw (I := I) (M := M) g r s
        (wSmoothChart (I := I) (M := M) g r s w h_all α)
        β P₀.1 P₀.2 x =
      (if x ∈ (chartAt H α).source then
        ∑ Q : TensorCompIdx (E := E) r s,
          Tensor.EllipticBridge.ChartTransition.TensorChartTransition.transitionCoeff (E := E) (I := I) (M := M) r s α β P₀ Q x *
            tensorChartComponentRaw (I := I) (M := M) g r s
              (wSmoothChart (I := I) (M := M) g r s w h_all α)
              α Q.1 Q.2 x
        else 0) := by
  classical
  by_cases hxα : x ∈ (chartAt H α).source
  · rw [ite_eq_left hxα]
    exact Tensor.EllipticBridge.ChartTransition.tensorChartComponentRaw_eq_transitionCoeff_sum
      (E := E) (I := I) (M := M) g r s
      (wSmoothChart (I := I) (M := M) g r s w h_all α)
      α β P₀ ⟨hxα, hxβ⟩
  · rw [ite_eq_right hxα]
    exact tensorChartComponentRaw_wSmoothChart_eq_zero_off_source
      (I := I) (M := M) g r s w h_all α β P₀ hxα

open Classical in
private lemma wSmoothChart_tensorL2ChartComponent_coeFn_aeEq (w : TensorL2 r s g)
    (h_all : ∀ k : ℕ, ∀ (α : M) (P₀ : TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) (2 * k) 2
        (wChartComp (I := I) (M := M) g r s w α P₀)
        (chartTargetEuclid (I := I) (M := M) α))
    (α β : M) (P₀ : TensorCompIdx (E := E) r s) :
    ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
        (wSmoothChart (I := I) (M := M) g r s w h_all α : TensorL2 r s g) β P₀ :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ)
      =ᵐ[chartLebesgueMeasure (I := I) (M := M) β]
      (fun y => Integration.Measure.Chart.chartPushedRaw I β
          (fun x => ((Integration.Measure.Riemannian.chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) y *
        Integration.Measure.Chart.chartPushedRaw I β
          (fun x => if x ∈ (chartAt H α).source then
            ∑ Q : TensorCompIdx (E := E) r s,
              Tensor.EllipticBridge.ChartTransition.TensorChartTransition.transitionCoeff (E := E) (I := I) (M := M) r s α β P₀ Q x *
                tensorChartComponentRaw (I := I) (M := M) g r s
                  (wSmoothChart (I := I) (M := M) g r s w h_all α)
                  α Q.1 Q.2 x
            else 0) y) := by
  classical
  have h_coeFn :=
    Integration.L2.Tensor.tensorL2ChartComponent_smoothToTensorL2_coeFn (I := I) (M := M) g r s
      (wSmoothChart (I := I) (M := M) g r s w h_all α) β P₀
  have h_mem : ∀ᵐ y ∂(chartLebesgueMeasure (I := I) (M := M) β),
      y ∈ chartTargetEuclid (I := I) (M := M) β := by
    rw [chartLebesgueMeasure]
    exact ae_restrict_mem
      (DifferentialGeometry.Analysis.Elliptic.chartTargetEuclid_isOpen
        (I := I) (M := M) β).measurableSet
  filter_upwards [h_coeFn, h_mem] with y hy_coe hy
  rw [hy_coe]
  rw [Tensor.EllipticBridge.EigenvectorWeakSolution.CovariantDerivative.tensorChartComponent_eq_chartPushedRaw_pou_mul_chartPushedRaw_raw_on_target
    (I := I) (M := M) g r s
    (wSmoothChart (I := I) (M := M) g r s w h_all α)
    β P₀.1 P₀.2 hy]
  congr 1
  rw [Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) β
      (tensorChartComponentRaw (I := I) (M := M) g r s
        (wSmoothChart (I := I) (M := M) g r s w h_all α)
        β P₀.1 P₀.2) hy,
    Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) β
      (fun x => if x ∈ (chartAt H α).source then
        ∑ Q : TensorCompIdx (E := E) r s,
          Tensor.EllipticBridge.ChartTransition.TensorChartTransition.transitionCoeff (E := E) (I := I) (M := M) r s α β P₀ Q x *
            tensorChartComponentRaw (I := I) (M := M) g r s
              (wSmoothChart (I := I) (M := M) g r s w h_all α)
              α Q.1 Q.2 x
        else 0) hy]
  exact raw_wSmoothChart_eq_ite (I := I) (M := M) g r s w h_all α β
    P₀ (Integration.Measure.Chart.symm_toEuclidean_symm_mem_chartAtSource (I := I) (M := M) β hy)

private def chartKernelCutoffPushed (γ : M) : EuclN → ℝ :=
  Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) γ
    (fun x => ((Tensor.EllipticBridge.chartKernelCutoff (I := I) (M := M) γ : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)

omit [I.Boundaryless] in
private lemma chartKernelCutoffPushed_eq_one_on_chartPouKernel
    (γ : M) {y : EuclN}
    (hy : y ∈ Tensor.EllipticBridge.EigenvectorWeakSolution.chartPouKernel (I := I) (M := M) γ) :
    chartKernelCutoffPushed (I := I) (M := M) γ y = 1 := by
  classical
  rw [Tensor.EllipticBridge.EigenvectorWeakSolution.chartPouKernel] at hy
  obtain ⟨v, ⟨ww, hw_support, hwv⟩, hvy⟩ := hy
  have hw_sourceγ : ww ∈ (chartAt H γ).source :=
    (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I M) γ hw_support
  have hw_extsrc : ww ∈ (extChartAt I γ).source := by
    rw [extChartAt_source (I := I)]; exact hw_sourceγ
  have hy_target : y ∈ chartTargetEuclid (I := I) (M := M) γ :=
    Tensor.EllipticBridge.EigenvectorWeakSolution.chartPouKernel_subset_chartTargetEuclid (I := I) (M := M) γ
      ⟨v, ⟨ww, hw_support, hwv⟩, hvy⟩
  have hsymm : (extChartAt I γ).symm ((toEuclidean (E := E)).symm y) = ww := by
    rw [← hvy, ← hwv, (toEuclidean (E := E)).symm_apply_apply,
      (extChartAt I γ).left_inv hw_extsrc]
  unfold chartKernelCutoffPushed
  rw [Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) γ _ hy_target, hsymm]
  exact Tensor.EllipticBridge.chartKernelCutoff_eqOn_one (I := I) (M := M) γ hw_support

omit [I.Boundaryless] in
private lemma chartKernelCutoffPushed_toEuclidean_extChartAt
    (γ : M) {z : M} (hz : z ∈ (chartAt H γ).source) :
    chartKernelCutoffPushed (I := I) (M := M) γ
        ((toEuclidean (E := E)) (extChartAt I γ z)) =
      ((Tensor.EllipticBridge.chartKernelCutoff (I := I) (M := M) γ : C^∞⟮I, M; ℝ⟯) : M → ℝ) z := by
  unfold chartKernelCutoffPushed
  rw [Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) γ _
      (Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.toEuclidean_extChartAt_mem_chartTargetEuclid (I := I) (M := M) γ hz),
    Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.symm_toEuclidean_symm_toEuclidean_extChartAt (I := I) (M := M) γ hz]

private lemma wChartComp_ae_eq_chartKernelCutoffPushed_mul (w : TensorL2 r s g)
    (γ : M) (Q : TensorCompIdx (E := E) r s) :
    wChartComp (I := I) (M := M) g r s w γ Q
      =ᵐ[(volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) γ)]
      (fun y => chartKernelCutoffPushed (I := I) (M := M) γ y *
        wChartComp (I := I) (M := M) g r s w γ Q y) := by
  classical
  have hK_meas : MeasurableSet (Tensor.EllipticBridge.EigenvectorWeakSolution.chartPouKernel (I := I) (M := M) γ) :=
    Tensor.EllipticBridge.EigenvectorWeakSolution.chartPouKernel_measurableSet (I := I) (M := M) γ
  have h_on_K : ∀ᵐ y ∂((volume : Measure EuclN).restrict
      (chartTargetEuclid (I := I) (M := M) γ)),
      y ∈ Tensor.EllipticBridge.EigenvectorWeakSolution.chartPouKernel (I := I) (M := M) γ →
        wChartComp (I := I) (M := M) g r s w γ Q y =
          chartKernelCutoffPushed (I := I) (M := M) γ y *
            wChartComp (I := I) (M := M) g r s w γ Q y := by
    refine Filter.Eventually.of_forall (fun y hy => ?_)
    rw [chartKernelCutoffPushed_eq_one_on_chartPouKernel (I := I) (M := M) γ hy,
      one_mul]
  have h_off_raw :
      wChartComp (I := I) (M := M) g r s w γ Q
        =ᵐ[(volume : Measure EuclN).restrict
            (chartTargetEuclid (I := I) (M := M) γ \
              Tensor.EllipticBridge.EigenvectorWeakSolution.chartPouKernel (I := I) (M := M) γ)]
        (fun _ : EuclN => (0 : ℝ)) :=
    Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Chart.tensorL2ChartComponent_aeEq_zero_off_chartPouKernel (I := I) (M := M) g r s w γ Q
  have h_off_restrict :
      wChartComp (I := I) (M := M) g r s w γ Q
        =ᵐ[((volume : Measure EuclN).restrict
            (chartTargetEuclid (I := I) (M := M) γ)).restrict
            (Tensor.EllipticBridge.EigenvectorWeakSolution.chartPouKernel (I := I) (M := M) γ)ᶜ]
        (fun _ : EuclN => (0 : ℝ)) := by
    have h_restrict_eq :
        ((volume : Measure EuclN).restrict
            (chartTargetEuclid (I := I) (M := M) γ)).restrict
          (Tensor.EllipticBridge.EigenvectorWeakSolution.chartPouKernel (I := I) (M := M) γ)ᶜ =
        (volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) γ \
            Tensor.EllipticBridge.EigenvectorWeakSolution.chartPouKernel (I := I) (M := M) γ) := by
      rw [Measure.restrict_restrict hK_meas.compl, Set.inter_comm,
        ← Set.sdiff_eq]
    rw [h_restrict_eq]
    exact h_off_raw
  have h_off_K : ∀ᵐ y ∂((volume : Measure EuclN).restrict
      (chartTargetEuclid (I := I) (M := M) γ)),
      y ∉ Tensor.EllipticBridge.EigenvectorWeakSolution.chartPouKernel (I := I) (M := M) γ →
        wChartComp (I := I) (M := M) g r s w γ Q y =
          chartKernelCutoffPushed (I := I) (M := M) γ y *
            wChartComp (I := I) (M := M) g r s w γ Q y := by
    have h_imp := (ae_restrict_iff' hK_meas.compl).mp h_off_restrict
    filter_upwards [h_imp] with y hy hy_off
    have hy_zero : wChartComp (I := I) (M := M) g r s w γ Q y = 0 := hy hy_off
    rw [hy_zero, mul_zero]
  filter_upwards [h_on_K, h_off_K] with y hy_on hy_off
  by_cases hy_mem : y ∈ Tensor.EllipticBridge.EigenvectorWeakSolution.chartPouKernel (I := I) (M := M) γ
  · exact hy_on hy_mem
  · exact hy_off hy_mem

private lemma smoothChartComponentRepresentative_comp_chartTransition_ae_eq (w : TensorL2 r s g)
    (h_all : ∀ k : ℕ, ∀ (α : M) (P₀ : TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) (2 * k) 2
        (wChartComp (I := I) (M := M) g r s w α P₀)
        (chartTargetEuclid (I := I) (M := M) α))
    (β γ : M) (Q : TensorCompIdx (E := E) r s) :
    (fun y => smoothChartComponentRepresentative (I := I) (M := M) g r s w h_all γ Q
        (chartTransitionEuclid (I := I) (M := M) β γ y))
      =ᵐ[(volume : Measure EuclN).restrict
          (chartOverlapEuclid (I := I) (M := M) β γ)]
      (fun y => wChartComp (I := I) (M := M) g r s w γ Q
        (chartTransitionEuclid (I := I) (M := M) β γ y)) := by
  have h_target := smoothChartComponentRepresentative_ae_eq (I := I) (M := M) g r s w h_all γ Q
  have h_overlap :
      smoothChartComponentRepresentative (I := I) (M := M) g r s w h_all γ Q
        =ᵐ[(volume : Measure EuclN).restrict
            (chartOverlapEuclid (I := I) (M := M) γ β)]
        wChartComp (I := I) (M := M) g r s w γ Q :=
    ae_mono (Measure.restrict_mono_set _
      (chartOverlapEuclid_subset_chartTarget (I := I) (M := M) γ β)) h_target
  exact chartTransitionEuclid_comp_ae_eq_restrict (I := I) (M := M) β γ h_overlap

private lemma wChartComp_comp_chartTransition_ae_eq_cutoff_mul (w : TensorL2 r s g)
    (β γ : M) (Q : TensorCompIdx (E := E) r s) :
    (fun y => wChartComp (I := I) (M := M) g r s w γ Q
        (chartTransitionEuclid (I := I) (M := M) β γ y))
      =ᵐ[(volume : Measure EuclN).restrict
          (chartOverlapEuclid (I := I) (M := M) β γ)]
      (fun y => chartKernelCutoffPushed (I := I) (M := M) γ
          (chartTransitionEuclid (I := I) (M := M) β γ y) *
        wChartComp (I := I) (M := M) g r s w γ Q
          (chartTransitionEuclid (I := I) (M := M) β γ y)) := by
  have h_target :=
    wChartComp_ae_eq_chartKernelCutoffPushed_mul (I := I) (M := M) g r s w γ Q
  have h_overlap :
      wChartComp (I := I) (M := M) g r s w γ Q
        =ᵐ[(volume : Measure EuclN).restrict
            (chartOverlapEuclid (I := I) (M := M) γ β)]
        (fun y => chartKernelCutoffPushed (I := I) (M := M) γ y *
          wChartComp (I := I) (M := M) g r s w γ Q y) :=
    ae_mono (Measure.restrict_mono_set _
      (chartOverlapEuclid_subset_chartTarget (I := I) (M := M) γ β)) h_target
  exact chartTransitionEuclid_comp_ae_eq_restrict (I := I) (M := M) β γ h_overlap

open Classical in
private lemma wSmoothChart_transport_term_aeEq (w : TensorL2 r s g)
    (h_all : ∀ k : ℕ, ∀ (α : M) (P₀ : TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) (2 * k) 2
        (wChartComp (I := I) (M := M) g r s w α P₀)
        (chartTargetEuclid (I := I) (M := M) α))
    (β γ : M) (P₀ Q : TensorCompIdx (E := E) r s) :
    (fun y => Integration.Measure.Chart.chartPushedRaw I β
        (fun x => ((Integration.Measure.Riemannian.chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) y *
      Integration.Measure.Chart.chartPushedRaw I β
        (fun x => if x ∈ (chartAt H γ).source then
          Tensor.EllipticBridge.ChartTransition.TensorChartTransition.transitionCoeff (E := E) (I := I) (M := M) r s γ β P₀ Q x *
            tensorChartComponentRaw (I := I) (M := M) g r s
              (wSmoothChart (I := I) (M := M) g r s w h_all γ)
              γ Q.1 Q.2 x
          else 0) y)
      =ᵐ[chartLebesgueMeasure (I := I) (M := M) β]
    (fun y => Integration.Measure.Chart.chartPushedRaw I β
        (fun x => ((Integration.Measure.Riemannian.chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) y *
      ((Tensor.EllipticBridge.ChartTransition.chartTransitionTransportCLM (I := I) (M := M) r s γ β P₀ Q
          (Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s w γ Q) :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y) := by
  classical
  let W : EuclN → ℝ := fun y => Integration.Measure.Chart.chartPushedRaw I β
    (fun x => ((Integration.Measure.Riemannian.chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) y
  let A : EuclN → ℝ := fun y => Integration.Measure.Chart.chartPushedRaw I β
    (fun x => if x ∈ (chartAt H γ).source then
      Tensor.EllipticBridge.ChartTransition.TensorChartTransition.transitionCoeff (E := E) (I := I) (M := M) r s γ β P₀ Q x *
        tensorChartComponentRaw (I := I) (M := M) g r s
          (wSmoothChart (I := I) (M := M) g r s w h_all γ)
          γ Q.1 Q.2 x
      else 0) y
  let B : EuclN → ℝ := fun y =>
    ((Tensor.EllipticBridge.ChartTransition.chartTransitionTransportCLM (I := I) (M := M) r s γ β P₀ Q
        (Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s w γ Q) :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y
  let RHS : EuclN → ℝ := fun y =>
    Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) β
        (Tensor.EllipticBridge.ChartTransition.transportCoeffManifold (I := I) (M := M) r s γ β P₀ Q) y *
      wChartComp (I := I) (M := M) g r s w γ Q
        (chartTransitionEuclid (I := I) (M := M) β γ y)
  change (fun y => W y * A y)
    =ᵐ[chartLebesgueMeasure (I := I) (M := M) β] (fun y => W y * B y)
  have hB_eq : B =ᵐ[chartLebesgueMeasure (I := I) (M := M) β] RHS :=
    Tensor.EllipticBridge.ChartTransition.chartTransitionTransportCLM_coeFn_aeEq (I := I) (M := M) r s γ β
      P₀ Q (Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s w γ Q)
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
      have h_cc := smoothChartComponentRepresentative_comp_chartTransition_ae_eq
        (I := I) (M := M) g r s w h_all β γ Q
      have h_kc :=
        wChartComp_comp_chartTransition_ae_eq_cutoff_mul
          (I := I) (M := M) g r s w β γ Q
      filter_upwards [h_mem, h_cc, h_kc] with y hy_mem hy_cc hy_kc
      have hy_target : y ∈ chartTargetEuclid (I := I) (M := M) β :=
        chartOverlapEuclid_subset_chartTarget (I := I) (M := M) β γ hy_mem
      set z : M := (extChartAt I β).symm ((toEuclidean (E := E)).symm y)
        with hz_def
      have hz_sourceβ : z ∈ (chartAt H β).source :=
        Integration.Measure.Chart.symm_toEuclidean_symm_mem_chartAtSource (I := I) (M := M) β hy_target
      have hz_sourceγ : z ∈ (chartAt H γ).source :=
        (Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.mem_chartOverlapEuclid_iff_of_mem_chartTargetEuclid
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
          Tensor.EllipticBridge.ChartTransition.TensorChartTransition.transitionCoeff (E := E) (I := I) (M := M) r s γ β P₀ Q z *
            smoothChartComponentRepresentative (I := I) (M := M) g r s w h_all γ Q zγ := by
        dsimp only [A]
        rw [Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) β _ hy_target,
          ← hz_def, ite_eq_left hz_sourceγ]
        congr 1
        have h_raw := tensorChartComponentRaw_wSmoothChart_self
          (I := I) (M := M) g r s w h_all γ Q
          (Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.toEuclidean_extChartAt_mem_chartTargetEuclid (I := I) (M := M) γ
            hz_sourceγ)
        rw [Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.symm_toEuclidean_symm_toEuclidean_extChartAt
          (I := I) (M := M) γ hz_sourceγ] at h_raw
        rw [h_raw, hzγ_def]
      have hRHS_y : RHS y =
          (((Tensor.EllipticBridge.chartKernelCutoff (I := I) (M := M) β :
                C^∞⟮I, M; ℝ⟯) : M → ℝ) z *
            ((Tensor.EllipticBridge.chartKernelCutoff (I := I) (M := M) γ :
                C^∞⟮I, M; ℝ⟯) : M → ℝ) z *
            Tensor.EllipticBridge.ChartTransition.TensorChartTransition.transitionCoeff (E := E) (I := I) (M := M) r s γ β P₀ Q z) *
          wChartComp (I := I) (M := M) g r s w γ Q zγ := by
        dsimp only [RHS]
        rw [Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) β _ hy_target,
          ← hz_def, Tensor.EllipticBridge.ChartTransition.transportCoeffManifold_apply, hT_eq]
      have h_cutγ : chartKernelCutoffPushed (I := I) (M := M) γ zγ =
          ((Tensor.EllipticBridge.chartKernelCutoff (I := I) (M := M) γ : C^∞⟮I, M; ℝ⟯) : M → ℝ) z := by
        rw [hzγ_def]
        exact chartKernelCutoffPushed_toEuclidean_extChartAt
          (I := I) (M := M) γ hz_sourceγ
      rw [hT_eq] at hy_cc hy_kc
      rw [h_cutγ] at hy_kc
      let Eγ : ℝ := wChartComp (I := I) (M := M) g r s w γ Q zγ
      rw [hA_y, hy_cc, hRHS_y]
      by_cases hWy : W y = 0
      · rw [hWy, zero_mul, zero_mul]
      · have hWy_val : W y =
            ((Integration.Measure.Riemannian.chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) z := by
          dsimp only [W]
          rw [Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) β _ hy_target,
            ← hz_def]
        have hz_pou : z ∈ tsupport
            (fun x : M => ((Integration.Measure.Riemannian.chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) := by
          refine subset_tsupport _ ?_
          rw [Function.mem_support]
          rw [hWy_val] at hWy
          exact hWy
        have h_cutβ : ((Tensor.EllipticBridge.chartKernelCutoff (I := I) (M := M) β :
            C^∞⟮I, M; ℝ⟯) : M → ℝ) z = 1 :=
          Tensor.EllipticBridge.chartKernelCutoff_eqOn_one (I := I) (M := M) β hz_pou
        rw [h_cutβ, one_mul]
        exact congrArg (fun t : ℝ => W y * t)
          ((congrArg
            (fun t : ℝ => Tensor.EllipticBridge.ChartTransition.TensorChartTransition.transitionCoeff (E := E) (I := I) (M := M)
              r s γ β P₀ Q z * t) hy_kc).trans
            ((mul_left_comm
              (Tensor.EllipticBridge.ChartTransition.TensorChartTransition.transitionCoeff (E := E) (I := I) (M := M) r s γ β P₀ Q z)
              (((Tensor.EllipticBridge.chartKernelCutoff (I := I) (M := M) γ :
                C^∞⟮I, M; ℝ⟯) : M → ℝ) z) Eγ).trans
              (mul_assoc _ _ _).symm))
    have h_off_overlap : ∀ y, y ∉ chartOverlapEuclid (I := I) (M := M) β γ →
        W y * A y = W y * RHS y := by
      intro y hy_notin
      by_cases hy_target : y ∈ chartTargetEuclid (I := I) (M := M) β
      · set z : M := (extChartAt I β).symm ((toEuclidean (E := E)).symm y)
          with hz_def
        have hz_notin_sourceγ : z ∉ (chartAt H γ).source := by
          intro hz_sourceγ
          exact hy_notin
            ((Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.mem_chartOverlapEuclid_iff_of_mem_chartTargetEuclid
              (I := I) (M := M) β γ hy_target).mpr hz_sourceγ)
        have hA_y : A y = 0 := by
          dsimp only [A]
          rw [Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) β _ hy_target,
            ← hz_def, ite_eq_right hz_notin_sourceγ]
        have hRHS_y : RHS y = 0 := by
          dsimp only [RHS]
          have h_cutγ_zero : ((Tensor.EllipticBridge.chartKernelCutoff (I := I) (M := M) γ :
              C^∞⟮I, M; ℝ⟯) : M → ℝ) z = 0 :=
            image_eq_zero_of_notMem_tsupport (fun h =>
              hz_notin_sourceγ
                (Tensor.EllipticBridge.chartKernelCutoff_tsupport_subset_source (I := I) (M := M) γ h))
          have h_coeff_zero : Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) β
              (Tensor.EllipticBridge.ChartTransition.transportCoeffManifold (I := I) (M := M) r s γ β P₀ Q) y = 0 := by
            rw [Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) β _ hy_target,
              ← hz_def, Tensor.EllipticBridge.ChartTransition.transportCoeffManifold_apply, h_cutγ_zero,
              mul_zero, zero_mul]
          rw [h_coeff_zero, zero_mul]
        rw [hA_y, hRHS_y]
      · have hWy : W y = 0 := by
          dsimp only [W]
          exact Integration.Measure.Chart.chartPushedRaw_apply_of_notMem (I := I) (M := M) β _ hy_target
        rw [hWy, zero_mul, zero_mul]
    exact Integration.Measure.ae_eq_of_ae_eq_restrict_of_eqOn_compl hΩ_meas h_on_overlap
      h_off_overlap
  refine h_goal.trans ?_
  exact (Filter.EventuallyEq.refl _ W).mul hB_eq.symm

open Classical in
private lemma wSmoothChart_tensorL2ChartComponent_eq_transport_sum
    (w : TensorL2 r s g)
    (h_all : ∀ k : ℕ, ∀ (α : M) (P₀ : TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) (2 * k) 2
        (wChartComp (I := I) (M := M) g r s w α P₀)
        (chartTargetEuclid (I := I) (M := M) α))
    (α β : M) (P₀ : TensorCompIdx (E := E) r s) :
    ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
        (wSmoothChart (I := I) (M := M) g r s w h_all α : TensorL2 r s g) β P₀ :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ)
      =ᵐ[chartLebesgueMeasure (I := I) (M := M) β]
      (fun y => Integration.Measure.Chart.chartPushedRaw I β
          (fun x => ((Integration.Measure.Riemannian.chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) y *
        ∑ Q : TensorCompIdx (E := E) r s,
          ((Tensor.EllipticBridge.ChartTransition.chartTransitionTransportCLM (I := I) (M := M) r s α β P₀ Q
              (Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s w α Q) :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
            EuclN → ℝ) y) := by
  classical
  refine (wSmoothChart_tensorL2ChartComponent_coeFn_aeEq
    (I := I) (M := M) g r s w h_all α β P₀).trans ?_
  have h_push : ∀ y : EuclN,
      Integration.Measure.Chart.chartPushedRaw I β
          (fun x => ((Integration.Measure.Riemannian.chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) y *
        Integration.Measure.Chart.chartPushedRaw I β
          (fun x => if x ∈ (chartAt H α).source then
            ∑ Q : TensorCompIdx (E := E) r s,
              Tensor.EllipticBridge.ChartTransition.TensorChartTransition.transitionCoeff (E := E) (I := I) (M := M) r s α β P₀ Q x *
                tensorChartComponentRaw (I := I) (M := M) g r s
                  (wSmoothChart (I := I) (M := M) g r s w h_all α)
                  α Q.1 Q.2 x
            else 0) y =
        ∑ Q : TensorCompIdx (E := E) r s,
          (Integration.Measure.Chart.chartPushedRaw I β
              (fun x => ((Integration.Measure.Riemannian.chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) y *
            Integration.Measure.Chart.chartPushedRaw I β
              (fun x => if x ∈ (chartAt H α).source then
                Tensor.EllipticBridge.ChartTransition.TensorChartTransition.transitionCoeff (E := E) (I := I) (M := M) r s α β P₀ Q x *
                  tensorChartComponentRaw (I := I) (M := M) g r s
                    (wSmoothChart (I := I) (M := M) g r s w h_all α)
                    α Q.1 Q.2 x
              else 0) y) := by
    intro y
    rw [chartPushedRaw_ite_transitionSum_eq_finsetSum_w
      (I := I) (M := M) g r s w h_all α β P₀ y, Finset.mul_sum]
  have h_terms : ∀ Q : TensorCompIdx (E := E) r s,
      (fun y => Integration.Measure.Chart.chartPushedRaw I β
          (fun x => ((Integration.Measure.Riemannian.chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) y *
        Integration.Measure.Chart.chartPushedRaw I β
          (fun x => if x ∈ (chartAt H α).source then
            Tensor.EllipticBridge.ChartTransition.TensorChartTransition.transitionCoeff (E := E) (I := I) (M := M) r s α β P₀ Q x *
              tensorChartComponentRaw (I := I) (M := M) g r s
                (wSmoothChart (I := I) (M := M) g r s w h_all α)
                α Q.1 Q.2 x
          else 0) y)
        =ᵐ[chartLebesgueMeasure (I := I) (M := M) β]
      (fun y => Integration.Measure.Chart.chartPushedRaw I β
          (fun x => ((Integration.Measure.Riemannian.chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) y *
        ((Tensor.EllipticBridge.ChartTransition.chartTransitionTransportCLM (I := I) (M := M) r s α β P₀ Q
            (Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s w α Q) :
            Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y) :=
    fun Q => wSmoothChart_transport_term_aeEq
      (I := I) (M := M) g r s w h_all β α P₀ Q
  have h_sum := Tensor.EllipticBridge.ChartTransition.finsetSum_ae_eq (I := I) (M := M) β
    (Finset.univ : Finset (TensorCompIdx (E := E) r s))
    (fun Q _ => h_terms Q)
  refine Filter.EventuallyEq.trans (Filter.EventuallyEq.of_eq (funext h_push)) ?_
  refine h_sum.trans (Filter.EventuallyEq.of_eq ?_)
  funext y
  rw [Finset.mul_sum]

omit [I.Boundaryless] in
private lemma wChartComp_ite_chartPushedPouWeight_zero_ae_zero (w : TensorL2 r s g)
    (α : M) (Q : TensorCompIdx (E := E) r s) :
    (fun y => if Tensor.EllipticBridge.PouComponentBound.chartPushedPouWeight (I := I) (M := M) α y = 0 then
        wChartComp (I := I) (M := M) g r s w α Q y
      else 0)
      =ᵐ[chartLebesgueMeasure (I := I) (M := M) α]
      (fun _ : EuclN => (0 : ℝ)) := by
  classical
  have h_gate : ∀ᵐ y ∂(chartLebesgueMeasure (I := I) (M := M) α),
      Tensor.EllipticBridge.PouComponentBound.chartPushedPouWeight (I := I) (M := M) α y = 0 →
        wChartComp (I := I) (M := M) g r s w α Q y = 0 := by
    filter_upwards [Tensor.EllipticBridge.PouComponentBound.tensorL2ChartComponent_eq_chartPushedPou_mul_cutoff
      (I := I) (M := M) g r s w α Q] with y hy hy_zero
    rw [show wChartComp (I := I) (M := M) g r s w α Q y =
        ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s w α Q :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y from rfl,
      hy]
    rw [show Integration.Measure.Chart.chartPushedRaw I α
          (fun x : M => ((Integration.Measure.Riemannian.chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) y =
        Tensor.EllipticBridge.PouComponentBound.chartPushedPouWeight (I := I) (M := M) α y from rfl, hy_zero, zero_mul]
  filter_upwards [h_gate] with y hy
  by_cases hw : Tensor.EllipticBridge.PouComponentBound.chartPushedPouWeight (I := I) (M := M) α y = 0
  · rw [ite_eq_left hw]; exact hy hw
  · rw [ite_eq_right hw]

private lemma chartTransitionTransportCLM_w_ae_zero_of_notMem (w : TensorL2 r s g)
    (α β : M) (P₀ Q : TensorCompIdx (E := E) r s)
    (hα : α ∉ Tensor.EllipticBridge.ChartTransition.transportChartCenters (I := I) (M := M) β) :
    ((Tensor.EllipticBridge.ChartTransition.chartTransitionTransportCLM (I := I) (M := M) r s α β P₀ Q
        (Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s w α Q) :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ)
      =ᵐ[chartLebesgueMeasure (I := I) (M := M) β]
      (fun _ : EuclN => (0 : ℝ)) := by
  classical
  have h_coeFn := Tensor.EllipticBridge.ChartTransition.chartTransitionTransportCLM_coeFn_aeEq (I := I) (M := M) r s α β P₀ Q (Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s w α Q)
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
          (Tensor.EllipticBridge.ChartTransition.transportCoeffManifold (I := I) (M := M) r s α β P₀ Q) y *
        (wChartComp (I := I) (M := M) g r s w α Q)
          (chartTransitionEuclid (I := I) (M := M) β α y))
        =ᵐ[(chartLebesgueMeasure (I := I) (M := M) β).restrict
            (chartOverlapEuclid (I := I) (M := M) β α)]
      (fun _ : EuclN => (0 : ℝ)) := by
    rw [h_restrict_eq]
    have h_gate_target :=
      wChartComp_ite_chartPushedPouWeight_zero_ae_zero
        (I := I) (M := M) g r s w α Q
    have h_gate_overlap :
        (fun y => if Tensor.EllipticBridge.PouComponentBound.chartPushedPouWeight (I := I) (M := M) α y = 0 then
            wChartComp (I := I) (M := M) g r s w α Q y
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
      (Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.mem_chartOverlapEuclid_iff_of_mem_chartTargetEuclid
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
        (Tensor.EllipticBridge.ChartTransition.transportCoeffManifold (I := I) (M := M) r s α β P₀ Q) y =
        Tensor.EllipticBridge.ChartTransition.transportCoeffManifold (I := I) (M := M) r s α β P₀ Q z := by
      rw [Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) β _ hy_target, ← hz_def]
    by_cases hχβ : ((Tensor.EllipticBridge.chartKernelCutoff (I := I) (M := M) β :
        C^∞⟮I, M; ℝ⟯) : M → ℝ) z = 0
    · rw [h_coeff, Tensor.EllipticBridge.ChartTransition.transportCoeffManifold_apply, hχβ]
      ring
    · have hχβ_support : z ∈ tsupport
          ((Tensor.EllipticBridge.chartKernelCutoff (I := I) (M := M) β : C^∞⟮I, M; ℝ⟯) : M → ℝ) :=
        subset_tsupport _ hχβ
      have hρα : ((Integration.Measure.Riemannian.chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) z = 0 := by
        by_contra hρα_ne
        exact hα (Tensor.EllipticBridge.ChartTransition.mem_transportChartCenters_of_pou_cutoff_ne
          (I := I) (M := M) β α hρα_ne hχβ)
      have hw_zero : Tensor.EllipticBridge.PouComponentBound.chartPushedPouWeight (I := I) (M := M) α
          (chartTransitionEuclid (I := I) (M := M) β α y) = 0 := by
        rw [hT_eq, Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.chartPushedPouWeight_toEuclidean_extChartAt
          (I := I) (M := M) α hz_sourceα, hρα]
      have hy_gate' : (if Tensor.EllipticBridge.PouComponentBound.chartPushedPouWeight (I := I) (M := M) α
            (chartTransitionEuclid (I := I) (M := M) β α y) = 0 then
          wChartComp (I := I) (M := M) g r s w α Q
            (chartTransitionEuclid (I := I) (M := M) β α y)
        else 0) = 0 := hy_gate
      rw [ite_eq_left hw_zero] at hy_gate'
      rw [hy_gate', mul_zero]
  have h_off_overlap : ∀ y, y ∉ chartOverlapEuclid (I := I) (M := M) β α →
      Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) β
          (Tensor.EllipticBridge.ChartTransition.transportCoeffManifold (I := I) (M := M) r s α β P₀ Q) y *
        (wChartComp (I := I) (M := M) g r s w α Q)
          (chartTransitionEuclid (I := I) (M := M) β α y) = 0 := by
    intro y hy_notin
    by_cases hy_target : y ∈ chartTargetEuclid (I := I) (M := M) β
    · set z : M := (extChartAt I β).symm ((toEuclidean (E := E)).symm y)
        with hz_def
      have hz_notin_sourceα : z ∉ (chartAt H α).source := by
        intro hz_sourceα
        exact hy_notin
          ((Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.mem_chartOverlapEuclid_iff_of_mem_chartTargetEuclid
            (I := I) (M := M) β α hy_target).mpr hz_sourceα)
      have hχα_zero : ((Tensor.EllipticBridge.chartKernelCutoff (I := I) (M := M) α :
          C^∞⟮I, M; ℝ⟯) : M → ℝ) z = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h =>
          hz_notin_sourceα
            (Tensor.EllipticBridge.chartKernelCutoff_tsupport_subset_source (I := I) (M := M) α h))
      have h_coeff_zero : Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) β
          (Tensor.EllipticBridge.ChartTransition.transportCoeffManifold (I := I) (M := M) r s α β P₀ Q) y = 0 := by
        rw [Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) β _ hy_target,
          ← hz_def, Tensor.EllipticBridge.ChartTransition.transportCoeffManifold_apply, hχα_zero]
        ring
      rw [h_coeff_zero, zero_mul]
    · rw [Integration.Measure.Chart.chartPushedRaw_apply_of_notMem (I := I) (M := M) β _ hy_target,
        zero_mul]
  exact Integration.Measure.ae_eq_of_ae_eq_restrict_of_eqOn_compl hΩ_meas h_on_overlap h_off_overlap

open Classical in
private lemma wSmooth_tensorL2ChartComponent_eq (w : TensorL2 r s g)
    (h_all : ∀ k : ℕ, ∀ (α : M) (P₀ : TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) (2 * k) 2
        (wChartComp (I := I) (M := M) g r s w α P₀)
        (chartTargetEuclid (I := I) (M := M) α))
    (β : M) (P₀ : TensorCompIdx (E := E) r s) :
    Integration.L2.Tensor.tensorL2ChartComponent g r s
        (wSmooth (I := I) (M := M) g r s w h_all : TensorL2 r s g) β P₀ =
      Integration.L2.Tensor.tensorL2ChartComponent g r s w β P₀ := by
  classical
  apply Lp.ext
  have h_coe_sum :
      (wSmooth (I := I) (M := M) g r s w h_all : TensorL2 r s g) =
        ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
          (wSmoothChart (I := I) (M := M) g r s w h_all α : TensorL2 r s g) := by
    rw [← Integration.L2.Tensor.smoothToTensorL2_apply (I := I) (M := M) g r s,
      wSmooth_eq (I := I) (M := M) g r s w h_all, map_sum]
    refine Finset.sum_congr rfl (fun α _ => ?_)
    rw [Integration.L2.Tensor.smoothToTensorL2_apply]
  have h_lhs_sum :
      Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
          (wSmooth (I := I) (M := M) g r s w h_all : TensorL2 r s g) β P₀ =
        ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
          Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
            (wSmoothChart (I := I) (M := M) g r s w h_all α : TensorL2 r s g)
            β P₀ := by
    rw [← Integration.L2.Tensor.tensorL2ChartComponentCLM_apply (I := I) (M := M) g r s β P₀,
      h_coe_sum, map_sum]
    refine Finset.sum_congr rfl (fun α _ => ?_)
    rw [Integration.L2.Tensor.tensorL2ChartComponentCLM_apply]
  rw [h_lhs_sum]
  refine (Tensor.EllipticBridge.ChartTransition.coeFn_finsetSum_chartL2 (I := I) (M := M) β
    (chartAtlasPOUFinset (I := I) (M := M))
    (fun α => Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
      (wSmoothChart (I := I) (M := M) g r s w h_all α : TensorL2 r s g)
      β P₀)).trans ?_
  have h_lhs_terms :
      (fun y => ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
            (wSmoothChart (I := I) (M := M) g r s w h_all α : TensorL2 r s g)
            β P₀ :
            Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
        =ᵐ[chartLebesgueMeasure (I := I) (M := M) β]
      (fun y => ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        (Integration.Measure.Chart.chartPushedRaw I β
            (fun x => ((Integration.Measure.Riemannian.chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) y *
          ∑ Q : TensorCompIdx (E := E) r s,
            ((Tensor.EllipticBridge.ChartTransition.chartTransitionTransportCLM (I := I) (M := M) r s α β P₀ Q
                (Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s w α Q) :
                Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
              EuclN → ℝ) y)) :=
    Tensor.EllipticBridge.ChartTransition.finsetSum_ae_eq (I := I) (M := M) β
      (chartAtlasPOUFinset (I := I) (M := M))
      (fun α _ => wSmoothChart_tensorL2ChartComponent_eq_transport_sum
        (I := I) (M := M) g r s w h_all α β P₀)
  refine h_lhs_terms.trans ?_
  refine Filter.EventuallyEq.symm
    ((Tensor.EllipticBridge.PouComponentBound.tensorL2ChartComponent_ae_eq_pou_transport_sum (I := I) (M := M)
      g r s w β P₀).trans ?_)
  have h_subset : Tensor.EllipticBridge.ChartTransition.transportChartCenters (I := I) (M := M) β ⊆
      chartAtlasPOUFinset (I := I) (M := M) :=
    Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.transportChartCenters_subset_chartAtlasPOU_finset (I := I) (M := M) β
  set F : M → EuclN → ℝ := fun α y =>
    Integration.Measure.Chart.chartPushedRaw I β
        (fun x => ((Integration.Measure.Riemannian.chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) y *
      ∑ Q : TensorCompIdx (E := E) r s,
        ((Tensor.EllipticBridge.ChartTransition.chartTransitionTransportCLM (I := I) (M := M) r s α β P₀ Q
            (Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s w α Q) :
            Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y
    with hF_def
  have h_rhs_eq :
      (fun y => Integration.Measure.Chart.chartPushedRaw I β
          (fun x => ((Integration.Measure.Riemannian.chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) y *
        ∑ γ ∈ Tensor.EllipticBridge.ChartTransition.transportChartCenters (I := I) (M := M) β,
          ∑ Q : TensorCompIdx (E := E) r s,
            ((Tensor.EllipticBridge.ChartTransition.chartTransitionTransportCLM (I := I) (M := M) r s γ β P₀ Q
                (Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s w γ Q) :
                Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
              EuclN → ℝ) y) =
        fun y => ∑ γ ∈ Tensor.EllipticBridge.ChartTransition.transportChartCenters (I := I) (M := M) β, F γ y := by
    funext y
    rw [Finset.mul_sum]
  rw [h_rhs_eq]
  have h_union : chartAtlasPOUFinset (I := I) (M := M) =
      Tensor.EllipticBridge.ChartTransition.transportChartCenters (I := I) (M := M) β ∪
        (chartAtlasPOUFinset (I := I) (M := M) \
          Tensor.EllipticBridge.ChartTransition.transportChartCenters (I := I) (M := M) β) :=
    (Finset.union_sdiff_of_subset h_subset).symm
  have h_disjoint : Disjoint (Tensor.EllipticBridge.ChartTransition.transportChartCenters (I := I) (M := M) β)
      (chartAtlasPOUFinset (I := I) (M := M) \
        Tensor.EllipticBridge.ChartTransition.transportChartCenters (I := I) (M := M) β) :=
    Finset.disjoint_sdiff
  have h_split : (fun y => ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        F α y) =
      fun y => (∑ γ ∈ Tensor.EllipticBridge.ChartTransition.transportChartCenters (I := I) (M := M) β, F γ y) +
        ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M) \
            Tensor.EllipticBridge.ChartTransition.transportChartCenters (I := I) (M := M) β, F α y := by
    funext y
    conv_lhs => rw [h_union]
    rw [Finset.sum_union h_disjoint]
  rw [h_split]
  have h_extra : (fun y => ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M) \
          Tensor.EllipticBridge.ChartTransition.transportChartCenters (I := I) (M := M) β, F α y)
        =ᵐ[chartLebesgueMeasure (I := I) (M := M) β] (fun _ : EuclN => (0 : ℝ)) := by
    have h_each : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M) \
        Tensor.EllipticBridge.ChartTransition.transportChartCenters (I := I) (M := M) β,
        F α =ᵐ[chartLebesgueMeasure (I := I) (M := M) β] (fun _ : EuclN => (0 : ℝ)) := by
      intro α hα
      have hα_notin : α ∉ Tensor.EllipticBridge.ChartTransition.transportChartCenters (I := I) (M := M) β :=
        (Finset.mem_sdiff.mp hα).2
      have h_zero := Sobolev.Embedding.Tensor.transportSum_eq_zero_ae_of_notMem_transportChartCenters
        (I := I) (M := M) g r s w α β P₀ hα_notin
      filter_upwards [h_zero] with y hy
      rw [hF_def]
      change Integration.Measure.Chart.chartPushedRaw I β
          (fun x => ((Integration.Measure.Riemannian.chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) y *
        ∑ Q : TensorCompIdx (E := E) r s,
          ((Tensor.EllipticBridge.ChartTransition.chartTransitionTransportCLM (I := I) (M := M) r s α β P₀ Q
              (Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s w α Q) :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y =
        (0 : ℝ)
      rw [hy, mul_zero]
    have h_sum := Tensor.EllipticBridge.ChartTransition.finsetSum_ae_eq (I := I) (M := M) β
      (chartAtlasPOUFinset (I := I) (M := M) \
        Tensor.EllipticBridge.ChartTransition.transportChartCenters (I := I) (M := M) β)
      (fun α hα => h_each α hα)
    refine h_sum.trans (Filter.EventuallyEq.of_eq ?_)
    funext y
    rw [Finset.sum_const_zero]
  filter_upwards [h_extra] with y hy
  rw [show (∑ α ∈ chartAtlasPOUFinset (I := I) (M := M) \
        Tensor.EllipticBridge.ChartTransition.transportChartCenters (I := I) (M := M) β, F α y) = 0 from hy,
    add_zero]

theorem tensorSuperCriticalReconstruct
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    TensorSuperCriticalReconstruct (I := I) (M := M) g r s := by
  intro w h_all
  have h_all' : ∀ k : ℕ, ∀ (α : M) (P₀ : TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) (2 * k) 2
        (wChartComp (I := I) (M := M) g r s w α P₀)
        (chartTargetEuclid (I := I) (M := M) α) :=
    fun k α P₀ => h_all k α P₀
  refine ⟨wSmooth (I := I) (M := M) g r s w h_all', ?_⟩
  exact Tensor.EllipticBridge.Representation.tensorL2_eq_of_chartComponent_eq (I := I) (M := M) g r s
    (wSmooth (I := I) (M := M) g r s w h_all' : TensorL2 r s g) w
    (fun β P₀ => wSmooth_tensorL2ChartComponent_eq
      (I := I) (M := M) g r s w h_all' β P₀)




end DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction

end
