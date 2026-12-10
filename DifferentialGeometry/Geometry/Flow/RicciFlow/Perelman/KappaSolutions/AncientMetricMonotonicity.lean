module

public import DifferentialGeometry.Geometry.Curvature.Bounds.RicciUpper
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ModelWitness
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open scoped _root_.Manifold ContDiff
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [IsManifold I 1 M] [T2Space M]

theorem ancientModel_metric_inner_antitoneOn
    (L : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    {kappa : ℝ} (hL : CanonicalNeighborhood.IsAncientKappaSolution (I := I) kappa L) :
    let : TopologicalSpace L.M := L.topology
    let : ChartedSpace H L.M := L.charted
    let : IsManifold I ∞ L.M := L.smooth
    let : IsManifold I 1 L.M :=
      IsManifold.of_le (n := (∞ : WithTop ℕ∞)) (by decide)
    let : SigmaCompactSpace L.M := L.sigmaCompact
    let : T2Space L.M := L.t2
    ∀ (x : L.M) (v : TangentSpace I x),
      AntitoneOn (fun t => (L.S.metric t).inner x v v) (Set.Iic 0) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let : TopologicalSpace L.M := L.topology
  let : ChartedSpace H L.M := L.charted
  let : IsManifold I ∞ L.M := L.smooth
  let : IsManifold I 1 L.M :=
    IsManifold.of_le (n := (∞ : WithTop ℕ∞)) (by decide)
  let : SigmaCompactSpace L.M := L.sigmaCompact
  let : T2Space L.M := L.t2
  change ∀ (x : L.M) (v : TangentSpace I x),
    AntitoneOn (fun t => (L.S.metric t).inner x v v) (Set.Iic 0)
  intro x v s hs t ht hst
  have hRic : ∀ q ∈ Set.Ioo s t, ∀ y : L.M, ∀ w : TangentSpace I y,
      0 ≤ L.S.ricciAt q y (vec2 w w) := by
    intro q hq y w
    have hqmem : q ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier := by
      simpa only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier, Set.mem_Iic] using hq.2.le.trans ht
    apply metricRicciAt_nonnegative_of_curvatureOperator_nonnegative
    apply (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff
      (I := I) (L.S.metric q) y).mpr
    intro n c a b
    simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, metricRm04StandardAt_apply, vec4] using
      hL.nonnegativeCurvatureOperator q hqmem y n c a b
  have hanti := Estimates.metric_inner_antitoneOn_of_ricci_nonnegative_interior L.S L.isSolution
    (a := s) (b := t)
    (fun q hq => by simpa only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier, Set.mem_Iic] using hq.2.trans ht)
    (fun q hq => by simpa only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_regular, Set.mem_Iio] using hq.2.trans_le ht)
    hRic x v
  exact hanti ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst

theorem ancientModel_metric_zero_le
    (L : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    {kappa : ℝ} (hL : CanonicalNeighborhood.IsAncientKappaSolution (I := I) kappa L)
    {s : ℝ} (hs : s ≤ 0) :
    let : TopologicalSpace L.M := L.topology
    let : ChartedSpace H L.M := L.charted
    let : IsManifold I ∞ L.M := L.smooth
    let : IsManifold I 1 L.M :=
      IsManifold.of_le (n := (∞ : WithTop ℕ∞)) (by decide)
    let : SigmaCompactSpace L.M := L.sigmaCompact
    let : T2Space L.M := L.t2
    ∀ (x : L.M) (v : TangentSpace I x),
      (L.S.metric 0).inner x v v ≤ (L.S.metric s).inner x v v := by
  let : TopologicalSpace L.M := L.topology
  let : ChartedSpace H L.M := L.charted
  let : IsManifold I ∞ L.M := L.smooth
  let : IsManifold I 1 L.M :=
    IsManifold.of_le (n := (∞ : WithTop ℕ∞)) (by decide)
  let : SigmaCompactSpace L.M := L.sigmaCompact
  let : T2Space L.M := L.t2
  change ∀ (x : L.M) (v : TangentSpace I x),
    (L.S.metric 0).inner x v v ≤ (L.S.metric s).inner x v v
  intro x v
  exact ancientModel_metric_inner_antitoneOn L hL x v hs (by simp) hs

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end


noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

theorem _root_.DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.IsAncientKappaSolution.metric_inner_antitoneOn
    {D : Analysis.TimeInterval.RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)
    {kappa : ℝ} (hF : CanonicalNeighborhood.IsAncientKappaSolution kappa F)
    (x : F.M) (v : TangentSpace I x) :
    AntitoneOn (fun s : ℝ => (F.S.metric s).inner x v v) (Set.Iic 0) := by
  let _ : IsManifold I 1 F.M := IsManifold.of_le (n := ∞) (by decide)
  intro s _ t ht hst
  have hRic : ∀ r ∈ Set.Ioo s t, ∀ y : F.M, ∀ w : TangentSpace I y,
      0 ≤ F.S.ricciAt r y (vec2 w w) := by
    intro r hr y w
    have hrmem : r ∈ D.carrier := by
      rw [hF.carrier_eq]
      exact hr.2.le.trans ht
    apply metricRicciAt_nonnegative_of_curvatureOperator_nonnegative
    apply (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff
      (I := I) (F.S.metric r) y).mpr
    intro n c a b
    simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, metricRm04StandardAt_apply, vec4] using
      hF.nonnegativeCurvatureOperator r hrmem y n c a b
  have hanti := Estimates.metric_inner_antitoneOn_of_ricci_nonnegative_interior F.S F.isSolution
    (a := s) (b := t)
    (fun r hr => by rw [hF.carrier_eq]; exact hr.2.trans ht)
    (fun r hr => by rw [hF.regular_eq]; exact hr.2.trans_le ht)
    hRic x v
  exact hanti ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open scoped _root_.Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {D : Analysis.TimeInterval.RealTimeInterval} {F : PointedFlowData.{u, uE, uH} (I := I) D}

local instance metricMonotonicityTopology : TopologicalSpace F.M := F.topology
local instance metricMonotonicityCharted : ChartedSpace H F.M := F.charted
local instance metricMonotonicitySmooth : IsManifold I ∞ F.M := F.smooth
private local instance metricMonotonicityC1 : IsManifold I 1 F.M :=
  IsManifold.of_le (n := ∞) (by decide)
private local instance metricMonotonicityT2 : T2Space F.M := F.t2

theorem _root_.DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.IsAncientKappaSolution.metric_inner_le
    {kappa : ℝ} (hF : CanonicalNeighborhood.IsAncientKappaSolution kappa F)
    {s t : ℝ} (hst : s ≤ t) (ht : t ≤ 0)
    (x : F.M) (v : TangentSpace I x) :
    (F.S.metric t).inner x v v ≤ (F.S.metric s).inner x v v := by
  exact (hF.metric_inner_antitoneOn F x v) (hst.trans ht) ht hst

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
