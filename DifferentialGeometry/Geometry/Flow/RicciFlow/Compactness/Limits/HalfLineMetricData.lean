module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLinePrecompactness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.PointedCompactMetricBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.PointedLowerBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.TimeLipschitz
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.HalfLine
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.LocalMetricCompactness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.InjectivityRadius
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Interval.Set.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.ProperSpace

public section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Compactness.Limits

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Neck
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

section

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

theorem exists_complete_halfLineMetricConvergenceData_of_local_curvature_bound
    (X : PointedFlowSeq.{u, uE, uH} (I := I))
    (hD : X.D = ancientTimeInterval)
    (hcomplete : FlowMetricComplete (I := I) X)
    (hconnected : ∀ i : ℕ,
      let _ : TopologicalSpace (X.term i).M := (X.term i).topology
      ConnectedSpace (X.term i).M)
    (hinj : FlowScaleInjectivityBound (I := I) X)
    (hlocal : ∀ A : ℝ, 0 < A → ∀ T : ℝ, 0 < T → ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ i in atTop,
        let _ : TopologicalSpace (X.term i).M := (X.term i).topology
        let _ : ChartedSpace H (X.term i).M := (X.term i).charted
        let _ : IsManifold I ∞ (X.term i).M := (X.term i).smooth
        ∀ t ∈ Set.Icc (-T) 0, ∀ x : (X.term i).M,
          riemannianEDistOf (I := I) ((X.term i).S.metric 0)
              (X.term i).basepoint x ≤ ENNReal.ofReal A →
            (X.term i).rmNormSq (I := I) t x ≤ K)
    (hlower : ∀ T : ℝ, 0 < T → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ i in atTop,
        let _ : TopologicalSpace (X.term i).M := (X.term i).topology
        let _ : ChartedSpace H (X.term i).M := (X.term i).charted
        let _ : IsManifold I ∞ (X.term i).M := (X.term i).smooth
        ∀ t ∈ Set.Icc (-T) 0, ∀ x : (X.term i).M, ∀ v : TangentSpace I x,
          c * ((X.term i).S.metric 0).inner x v v ≤
            ((X.term i).S.metric t).inner x v v) :
    ∃ (P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) (phi : ℕ → ℕ),
      StrictMono phi ∧ ∃ (Phi : PointedCGHMaps (I := I) X P phi)
        (R : SmoothRiemannianMetric I P.M),
        R = P.metric ∧ RiemannianMetricComplete R ∧
        ∃ (bf : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.BumpFamily Phi) (hsrc : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceIsSigmaCompact Phi)
          (_ : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.TargetIsSigmaCompact Phi)
          (co : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc),
          ConnectedSpace P.M ∧
            ∀ t : ℝ, t ≤ 0 →
              DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete ({ P with metric := co.gInf t } : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold I) := by
  classical
  have h0 : (0 : ℝ) ∈ X.D.carrier := by
    simp only [hD, ancientTimeInterval_carrier, mem_Iic, le_refl]
  have hjets := Bounds.Curvature.exists_eventually_curvDerivNorm_le_on_window_of_local_curvature_bound
    X hD hcomplete hlocal hlower
  obtain ⟨mc, hcanonical, _hreference, hconnectedP⟩ :=
    DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.exists_local_pointed_metric_compactness (X.atZero (I := I))
      (hcomplete.at_time h0) hconnected hinj (fun A hA p => by
        obtain ⟨C, hC, hbound⟩ := hjets A hA 1 zero_lt_one p
        refine ⟨C, hC, hbound.mono fun i hi => ?_⟩
        exact fun x hx => hi 0 ⟨by norm_num, le_rfl⟩ x hx)
  let P := mc.limit
  let : ConnectedSpace P.M := hconnectedP
  let Phi := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.pointedCGHMapsOfManifold X P mc.subseq mc.maps
  have hsrc : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceIsSigmaCompact Phi := fun i =>
    DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I (Phi.source_open i)
  have htgt : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.TargetIsSigmaCompact Phi := fun i =>
    DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I (Phi.target_open i)
  obtain ⟨bf⟩ := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.nonempty_bumpFamily Phi
  let G := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.gSeqExt Phi P.metric bf hsrc
  have hG := Fields.eventually_gSeqExt_eq_pullback Phi P.metric bf hsrc
  have hbounds := Fields.exists_eventually_pointed_extension_metric_bounds_on_compact
    X hD hcomplete mc.strictMono.tendsto_atTop mc.maps mc.convergence.metrics hcanonical
    mc.limit_complete G hG hlocal hlower
  have hlow := Fields.exists_eventually_pointed_metric_extension_lower_bound X
    mc.strictMono.tendsto_atTop mc.maps mc.convergence.metrics hcanonical bf hsrc hlower
  have hwindow (n : ℕ) : Icc (-(n : ℝ)) 0 ⊆ Icc (-((n : ℝ) + 1)) 0 :=
    fun _ ht => ⟨by linarith [ht.1], ht.2⟩
  have hind (n i : ℕ) (K : Set P.M) (hK : IsCompact K) (p : ℕ) :
      ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Icc (-(n : ℝ)) 0, ∀ t ∈ Icc (-(n : ℝ)) 0,
        ∀ q ≤ p, ∀ x ∈ K, DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm q (G i s) (G i t) P.metric x ≤ L * |s - t| := by
    have hcar : Icc (-((n : ℝ) + 1)) 0 ⊆ X.D.carrier := by
      rw [hD, ancientTimeInterval_carrier]
      exact Icc_subset_Iic_self
    have hreg : Ico (-((n : ℝ) + 1)) 0 ⊆ X.D.regular := by
      rw [hD, ancientTimeInterval_regular]
      exact Ico_subset_Iio_self
    obtain ⟨L, hL, hb⟩ := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.exists_metric_extension_time_lipschitz_constant_on_closed_interval
      Phi P.metric bf hsrc htgt (neg_neg_of_pos (by positivity)) hcar hreg i K hK p
    exact ⟨L, hL, fun s hs t ht q hq x hx => hb s (hwindow n hs) t (hwindow n ht) q hq x hx⟩
  have hlip (n : ℕ) (K : Set P.M) (hK : IsCompact K) (p : ℕ) :
      ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ i in atTop,
        ∀ s ∈ Icc (-(n : ℝ)) 0, ∀ t ∈ Icc (-(n : ℝ)) 0, ∀ q ≤ p, ∀ x ∈ K,
          DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm q (G i s) (G i t) P.metric x ≤ L * |s - t| := by
    obtain ⟨C, L, _hC, hL, hb⟩ := hbounds ((n : ℝ) + 1) (by positivity) p K hK
    exact ⟨L, hL, hb.mono fun _ hi s hs t ht q hq x hx =>
      hi.2 q hq s (hwindow n hs) t (hwindow n ht) x hx⟩
  have hcov (n : ℕ) (t : ℝ) (ht : t ∈ Icc (-(n : ℝ)) 0) (q : ℕ)
      (K : Set P.M) (hK : IsCompact K) :
      ∃ C : ℝ, ∀ᶠ i in atTop, ∀ x ∈ K, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm q (G i t) P.metric x ≤ C := by
    obtain ⟨C, L, _hC, _hL, hb⟩ := hbounds ((n : ℝ) + 1) (by positivity) q K hK
    exact ⟨C, hb.mono fun _ hi x hx => hi.1 q le_rfl t (hwindow n ht) x hx⟩
  obtain ⟨co⟩ := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.exists_halfLineMetricConvergenceData_of_eventual_pointwise_lower
    Phi P.metric bf hsrc hind hlip hcov (fun n t ht x => by
      obtain ⟨c, hc, hb⟩ := hlow ((n : ℝ) + 1) (by positivity)
      exact ⟨c, hc, (hb {x} isCompact_singleton).mono fun _ hi v =>
        hi t (hwindow n ht) x (mem_singleton x) v⟩)
  refine ⟨P, mc.subseq, mc.strictMono, Phi, P.metric, rfl, ?_,
    bf, hsrc, htgt, co, hconnectedP, ?_⟩
  · exact ⟨mc.limit_complete⟩
  · intro t ht0
    obtain ⟨c, hc, hb⟩ := hlow (1 - t) (by linarith)
    apply co.metricComplete_of_eventually_lower Phi mc.limit_complete ht0 hc
    intro x v
    filter_upwards [co.strictMono.tendsto_atTop.eventually (hb {x} isCompact_singleton)]
      with i hi
    exact hi t ⟨by linarith, ht0⟩ x (mem_singleton x) v

end

end DifferentialGeometry.RicciFlow.Compactness.Limits

end
