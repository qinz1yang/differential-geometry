module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientTerminalBounds
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.MeasureTheory.Measure.CompleteLattice
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section

set_option autoImplicit false
noncomputable section

section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Filter Set MeasureTheory
open CanonicalNeighborhood
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped ContDiff _root_.Manifold _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

local instance terminalFatouTopology : TopologicalSpace F.M := F.topology
local instance terminalFatouCharted : ChartedSpace H F.M := F.charted
local instance terminalFatouSmooth : IsManifold I ∞ F.M := F.smooth
private local instance terminalFatouC1 : IsManifold I 1 F.M :=
  IsManifold.of_le (n := ∞) (by decide)
local instance terminalFatouT2 : T2Space F.M := F.t2
local instance terminalFatouSigma : SigmaCompactSpace F.M := F.sigmaCompact
private local instance terminalFatouMeasurable : MeasurableSpace F.M := borel F.M
private local instance terminalFatouBorel : BorelSpace F.M := ⟨rfl⟩

theorem ancient_volumeMeasure_le_of_time_le
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    {s t : ℝ} (hst : s ≤ t) (ht : t ≤ 0) :
    riemannianVolumeMeasure (I := I) (M := F.M) (F.S.metric t) ≤
      riemannianVolumeMeasure (I := I) (M := F.M) (F.S.metric s) := by
  have hRic : ∀ q ∈ Ioo s t, ∀ y : F.M, ∀ w : TangentSpace I y,
      0 ≤ F.S.ricciAt q y (vec2 w w) := by
    intro q hq y w
    have hqmem : q ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier := hq.2.le.trans ht
    apply metricRicciAt_nonnegative_of_curvatureOperator_nonnegative
    apply (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff
      (I := I) (F.S.metric q) y).mpr
    intro n c a b
    simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, metricRm04StandardAt_apply, metricRm04_apply] using
      hF.nonnegativeCurvatureOperator q hqmem y n c a b
  have hmetric (x : F.M) (v : TangentSpace I x) :
      (F.S.metric t).inner x v v ≤ (F.S.metric s).inner x v v := by
    have hanti := Estimates.metric_inner_antitoneOn_of_ricci_nonnegative_interior F.S F.isSolution
      (a := s) (b := t) (fun _ hq => hq.2.trans ht)
      (fun _ hq => hq.2.trans_le ht) hRic x v
    exact hanti ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  simpa only [one_pow, Real.sqrt_one, _root_.ENNReal.ofReal_one, one_smul] using
    volumeMeasure_le (F.S.metric s) (F.S.metric t) one_pos
      (fun x v => by simpa only [one_mul] using hmetric x v)

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

section

open Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped ContDiff Manifold ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open CanonicalNeighborhood

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

local instance terminalVolumeTopology : TopologicalSpace F.M := F.topology
local instance terminalVolumeCharted : ChartedSpace H F.M := F.charted
local instance terminalVolumeSmooth : IsManifold I ∞ F.M := F.smooth
local instance terminalVolumeT2 : T2Space F.M := F.t2
local instance terminalVolumeSigma : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : MeasurableSpace F.M := borel F.M
private local instance : BorelSpace F.M := ⟨rfl⟩

theorem exists_ancientKappa_metric_inner_le_exp
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s t : ℝ, s ≤ t → t ≤ 0 →
      ∀ x : F.M, ∀ v : TangentSpace I x,
      (F.S.metric s).inner x v v ≤
        Real.exp (2 * K * (t - s)) * (F.S.metric t).inner x v v := by
  obtain ⟨B, hB⟩ := ancientKappa_rmNormSqBounded_finrank F hF
  let K : ℝ := (Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt B
  refine ⟨K, mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  intro s t hst ht x v
  have hslab : Icc s t ⊆ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier := fun r hr => hr.2.trans ht
  have hreg : Ioo s t ⊆ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular := fun r hr => hr.2.trans_le ht
  have hpde := metricPDE_Icc F.S F.isSolution hslab hreg
  have hric : ∀ r ∈ Icc s t, ∀ y : F.M, ∀ w : TangentSpace I y,
      |ricciTensor (F.S.metric r) y w w| ≤
        K * (F.S.metric r).inner y w w :=
    fun r hr y w => DifferentialGeometry.Geometry.Metric.Family.ricci_quadratic_form_bound_of_solution_curvature_bound F.S y w
      (hB r (hslab hr) y)
  have hpair := (metric_equiv_Icc_of_abs_ricciTensor_le F.S.metric hpde hric t ⟨hst, le_rfl⟩ x v).1
  calc
    (F.S.metric s).inner x v v =
        Real.exp (2 * K * (t - s)) *
          (Real.exp (-(2 * K * (t - s))) * (F.S.metric s).inner x v v) := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (2 * K * (t - s)) * (F.S.metric t).inner x v v :=
      mul_le_mul_of_nonneg_left hpair (Real.exp_pos _).le

theorem exists_ancientKappa_volumeMeasure_le_exp
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s t : ℝ, s ≤ t → t ≤ 0 →
      riemannianVolumeMeasure (I := I) (M := F.M) (F.S.metric s) ≤
        ENNReal.ofReal (Real.sqrt (Real.exp (2 * K * (t - s)) ^ Module.finrank ℝ E)) •
          riemannianVolumeMeasure (I := I) (M := F.M) (F.S.metric t) := by
  obtain ⟨K, hK, hmetric⟩ := exists_ancientKappa_metric_inner_le_exp F hF
  exact ⟨K, hK, fun s t hst ht =>
    volumeMeasure_le _ _ (Real.exp_pos _) (hmetric s t hst ht)⟩

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
