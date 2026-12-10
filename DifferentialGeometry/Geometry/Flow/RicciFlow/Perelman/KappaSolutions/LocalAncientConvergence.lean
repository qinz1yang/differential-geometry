module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLinePrecompactness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.PointedCompactMetricBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.PointedLowerBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.TimeLipschitz
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.HalfLine
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.LocalMetricCompactness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PointedFlowSlices
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.InjectivityRadius
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.FlowOfMetric
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SpatialJetTimeContinuity
public import DifferentialGeometry.Analysis.Calculus.MapConvergence.LocalSmoothConvergence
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
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Data.Set.BooleanAlgebra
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
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Topology.NhdsWithin

public section

section LocalAncientFlowCompactness

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Neck
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

section

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

theorem exists_local_ancient_flow_compactness_with_uniform_metric_convergence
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
    ∃ (L : PointedFlowData.{u, uE, uH} (I := I) X.D) (phi : ℕ → ℕ),
      StrictMono phi ∧
      ∃ Phi : PointedCGHMaps (I := I) X (L.atTime (I := I) 0) phi,
        (let _ : TopologicalSpace L.M := L.topology
         ConnectedSpace L.M) ∧
        (∀ t ∈ X.D.carrier, DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (I := I) (L.atTime (I := I) t)) ∧
        (∀ t ∈ X.D.carrier,
          ∃ C : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := I) (Phi.atTime (L := L) t),
            (∀ k, C.domain k = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData
              (I := I) (Phi.atTime (L := L) t) k) ∧
            (∀ k,
              let D := C.domain k
              let _ : TopologicalSpace
                (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) (Phi.atTime (L := L) t) k) := D.topology
              let _ : ChartedSpace H
                (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) (Phi.atTime (L := L) t) k) := D.charted
              let _ : IsManifold I ∞
                (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) (Phi.atTime (L := L) t) k) := D.smooth
              D.referenceMetric = D.limitMetric)) ∧
        ∃ (R : SmoothRiemannianMetric I L.M) (G : ℕ → ℝ → SmoothRiemannianMetric I L.M),
          (∀ K : Set L.M, IsCompact K → ∀ᶠ i in atTop,
            ∃ U : Set L.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ Phi.source i ∧
              ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
                (G i t).inner x v w = ((X.term (phi i)).S.metric t).inner
                  (Phi.map i x) (mfderiv I I (Phi.map i) x v) (mfderiv I I (Phi.map i) x w)) ∧
          (∀ a b : ℝ, Icc a b ⊆ X.D.carrier → ∀ K : Set L.M, IsCompact K →
            ∀ p : ℕ, ∀ epsilon : ℝ, 0 < epsilon → ∃ N : ℕ, ∀ i ≥ N,
              ∀ t ∈ Icc a b,
                DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K p (G i t) (L.S.metric t) R < epsilon) := by
  classical
  have h0 : (0 : ℝ) ∈ X.D.carrier := by
    simp only [hD, ancientTimeInterval_carrier, mem_Iic, le_refl]
  have hjets := Compactness.Bounds.Curvature.exists_eventually_curvDerivNorm_le_on_window_of_local_curvature_bound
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
  have hG := Compactness.Fields.eventually_gSeqExt_eq_pullback Phi P.metric bf hsrc
  have hbounds := Compactness.Fields.exists_eventually_pointed_extension_metric_bounds_on_compact
    X hD hcomplete mc.strictMono.tendsto_atTop mc.maps mc.convergence.metrics hcanonical
    mc.limit_complete G hG hlocal hlower
  have hlow := Compactness.Fields.exists_eventually_pointed_metric_extension_lower_bound X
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
  have hcarrier : X.D.carrier = Iic 0 := by rw [hD, ancientTimeInterval_carrier]
  have hregular : Iio 0 ⊆ X.D.regular := by rw [hD, ancientTimeInterval_regular]
  have hsol := co.isSolutionOn_of_time_lipschitz (htgt := htgt) Phi hcarrier hregular
    (fun n K hK p => by
      obtain ⟨L, _hL, hb⟩ := hlip n K hK p
      exact hb.mono fun _ hi => ⟨L, hi⟩)
  let L := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.flowOfMetric X.D P co.gInf hsol
  let Psi : PointedCGHMaps X (L.atTime 0) (mc.subseq ∘ co.φ) :=
    { partialDiffeomorph := (Phi.compSubseq co.φ co.strictMono).partialDiffeomorph
      source_exhausts := (Phi.compSubseq co.φ co.strictMono).source_exhausts
      base_mem := (Phi.compSubseq co.φ co.strictMono).base_mem
      basepoint_map := (Phi.compSubseq co.φ co.strictMono).basepoint_map }
  refine ⟨L, mc.subseq ∘ co.φ, mc.strictMono.comp co.strictMono, Psi, hconnectedP, ?_, ?_, ?_⟩
  · intro t ht
    have ht0 : t ≤ 0 := by simpa only [hcarrier, mem_Iic] using ht
    obtain ⟨c, hc, hb⟩ := hlow (1 - t) (by linarith)
    apply co.metricComplete_of_eventually_lower Phi mc.limit_complete ht0 hc
    intro x v
    filter_upwards [co.strictMono.tendsto_atTop.eventually (hb {x} isCompact_singleton)]
      with i hi
    exact hi t ⟨by linarith, ht0⟩ x (mem_singleton x) v
  · intro t ht
    have ht0 : t ≤ 0 := by simpa only [hcarrier, mem_Iic] using ht
    exact co.exists_canonicalMetricConvergenceData Phi ht0
  · refine ⟨P.metric, (fun i t => G (co.φ i) t), ?_, ?_⟩
    · intro K hK
      exact co.strictMono.tendsto_atTop.eventually (hG K hK)
    · intro a b hab K hK p epsilon hepsilon
      obtain ⟨n, hn⟩ := exists_nat_ge (-a)
      obtain ⟨N, hN⟩ := (co.convergenceOn n).convergence K hK p epsilon hepsilon
      refine ⟨N, fun i hi t ht => hN i hi t ?_⟩
      have ht0 : t ≤ 0 := by simpa only [hcarrier, mem_Iic] using hab ht
      exact ⟨by linarith [ht.1], ht0⟩

theorem exists_local_ancient_flow_compactness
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
    ∃ (L : PointedFlowData.{u, uE, uH} (I := I) X.D) (phi : ℕ → ℕ),
      StrictMono phi ∧
      ∃ Phi : PointedCGHMaps (I := I) X (L.atTime (I := I) 0) phi,
        (let _ : TopologicalSpace L.M := L.topology
         ConnectedSpace L.M) ∧
        (∀ t ∈ X.D.carrier, DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (I := I) (L.atTime (I := I) t)) ∧
        ∀ t ∈ X.D.carrier,
          ∃ C : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := I) (Phi.atTime (L := L) t),
            (∀ k, C.domain k = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData
              (I := I) (Phi.atTime (L := L) t) k) ∧
            (∀ k,
              let D := C.domain k
              let _ : TopologicalSpace
                (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) (Phi.atTime (L := L) t) k) := D.topology
              let _ : ChartedSpace H
                (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) (Phi.atTime (L := L) t) k) := D.charted
              let _ : IsManifold I ∞
                (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) (Phi.atTime (L := L) t) k) := D.smooth
              D.referenceMetric = D.limitMetric) := by
  obtain ⟨L, phi, hphi, Phi, hconn, hcomp, hconv, _⟩ :=
    exists_local_ancient_flow_compactness_with_uniform_metric_convergence
      X hD hcomplete hconnected hinj hlocal hlower
  exact ⟨L, phi, hphi, Phi, hconn, hcomp, hconv⟩

end

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem exists_local_ancient_flow_compactness_form_iff
    (X : PointedFlowSeq.{u, uE, uH} (I := I)) :
    (∃ (L : PointedFlowData.{u, uE, uH} (I := I) X.D) (phi : ℕ → ℕ),
      StrictMono phi ∧
      ∃ Phi : PointedCGHMaps (I := I) X (L.atTime (I := I) 0) phi,
        (let _ : TopologicalSpace L.M := L.topology
         ConnectedSpace L.M) ∧
        (∀ t ∈ X.D.carrier, DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (I := I) (L.atTime (I := I) t)) ∧
        ∀ t ∈ X.D.carrier,
          ∃ C : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := I) (Phi.atTime (L := L) t),
            (∀ k, C.domain k = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData
              (I := I) (Phi.atTime (L := L) t) k) ∧
            (∀ k,
              let D := C.domain k
              let _ : TopologicalSpace
                (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) (Phi.atTime (L := L) t) k) := D.topology
              let _ : ChartedSpace H
                (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) (Phi.atTime (L := L) t) k) := D.charted
              let _ : IsManifold I ∞
                (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) (Phi.atTime (L := L) t) k) := D.smooth
              D.referenceMetric = D.limitMetric)) ↔
    (∃ (L : PointedFlowData.{u, uE, uH} (I := I) X.D) (phi : ℕ → ℕ),
      StrictMono phi ∧
      ∃ Phi : PointedCGHMaps (I := I) X (L.atTime (I := I) 0) phi,
        (let _ : TopologicalSpace L.M := L.topology
         ConnectedSpace L.M) ∧
        (∀ t ∈ X.D.carrier, DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (I := I) (L.atTime (I := I) t)) ∧
        ∀ t ∈ X.D.carrier,
          ∃ C : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := I) (Phi.atTime (L := L) t),
            ∀ k, C.domain k = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData
              (I := I) (Phi.atTime (L := L) t) k) := by
  constructor
  · rintro ⟨L, phi, hphi, Phi, hconn, hcomplete, hconv⟩
    exact ⟨L, phi, hphi, Phi, hconn, hcomplete, fun t ht => by
      obtain ⟨C, hC, _⟩ := hconv t ht
      exact ⟨C, hC⟩⟩
  · rintro ⟨L, phi, hphi, Phi, hconn, hcomplete, hconv⟩
    refine ⟨L, phi, hphi, Phi, hconn, hcomplete, fun t ht => ?_⟩
    obtain ⟨C, hC⟩ := hconv t ht
    refine ⟨C, hC, fun k => ?_⟩
    rw [hC k]
    with_unfolding_all
      rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem exists_metricConvergenceData_canonical_at_all_times_iff
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    (L : PointedFlowData.{u, uE, uH} (I := I) X.D) (phi : ℕ → ℕ)
    (Phi : PointedCGHMaps (I := I) X (L.atTime (I := I) 0) phi) :
    (∀ t ∈ X.D.carrier,
      ∃ C : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := I)
          (Phi.atTime (X := X) (L := L) (phi := phi) t),
        (∀ k, C.domain k = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData
          (I := I) (Phi.atTime (X := X) (L := L) (phi := phi) t) k) ∧
        (∀ k,
          let D := C.domain k
          let _ : TopologicalSpace
            (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I)
              (Phi.atTime (X := X) (L := L) (phi := phi) t) k) := D.topology
          let _ : ChartedSpace H
            (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I)
              (Phi.atTime (X := X) (L := L) (phi := phi) t) k) := D.charted
          let _ : IsManifold I ∞
            (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I)
              (Phi.atTime (X := X) (L := L) (phi := phi) t) k) := D.smooth
          D.referenceMetric = D.limitMetric)) ↔
    (∀ t ∈ X.D.carrier,
      ∀ K : Set (L.atTime (I := I) t).M,
        (let _ : TopologicalSpace (L.atTime (I := I) t).M := L.topology
         IsCompact K) →
        ∀ p : ℕ, ∀ ε : ℝ, 0 < ε →
          ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k →
            (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData (I := I)
              (Phi.atTime (X := X) (L := L) (phi := phi) t) k).derivNormSupOn
                (I := I) K p < ε) := by
  refine forall_congr' (fun t => ?_)
  by_cases ht : t ∈ X.D.carrier
  · simp only [ht, true_implies]
    exact DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.exists_metricConvergenceData_canonicalSourceData_iff (I := I)
      (Phi.atTime (X := X) (L := L) (phi := phi) t)
  · simp only [ht, false_implies]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem exists_local_ancient_flow_compactness_iff_canonical_convergence
    (X : PointedFlowSeq.{u, uE, uH} (I := I)) :
    (∃ (L : PointedFlowData.{u, uE, uH} (I := I) X.D) (phi : ℕ → ℕ),
      StrictMono phi ∧
      ∃ Phi : PointedCGHMaps (I := I) X (L.atTime (I := I) 0) phi,
        (let _ : TopologicalSpace L.M := L.topology
         ConnectedSpace L.M) ∧
        (∀ t ∈ X.D.carrier, DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (I := I) (L.atTime (I := I) t)) ∧
        ∀ t ∈ X.D.carrier,
          ∃ C : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := I) (Phi.atTime (L := L) t),
            (∀ k, C.domain k = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData
              (I := I) (Phi.atTime (L := L) t) k) ∧
            (∀ k,
              let D := C.domain k
              let _ : TopologicalSpace
                (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) (Phi.atTime (L := L) t) k) := D.topology
              let _ : ChartedSpace H
                (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) (Phi.atTime (L := L) t) k) := D.charted
              let _ : IsManifold I ∞
                (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) (Phi.atTime (L := L) t) k) := D.smooth
              D.referenceMetric = D.limitMetric)) ↔
    (∃ (L : PointedFlowData.{u, uE, uH} (I := I) X.D) (phi : ℕ → ℕ),
      StrictMono phi ∧
      ∃ Phi : PointedCGHMaps (I := I) X (L.atTime (I := I) 0) phi,
        (let _ : TopologicalSpace L.M := L.topology
         ConnectedSpace L.M) ∧
        (∀ t ∈ X.D.carrier, DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (I := I) (L.atTime (I := I) t)) ∧
        ∀ t ∈ X.D.carrier,
          ∀ K : Set (L.atTime (I := I) t).M,
            (let _ : TopologicalSpace (L.atTime (I := I) t).M := L.topology
             IsCompact K) →
            ∀ p : ℕ, ∀ ε : ℝ, 0 < ε →
              ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k →
                (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData (I := I)
                  (Phi.atTime (L := L) t) k).derivNormSupOn (I := I) K p < ε) := by
  constructor
  · rintro ⟨L, phi, hphi, Phi, hconn, hcomplete, hconv⟩
    exact ⟨L, phi, hphi, Phi, hconn, hcomplete,
      (exists_metricConvergenceData_canonical_at_all_times_iff L phi Phi).mp hconv⟩
  · rintro ⟨L, phi, hphi, Phi, hconn, hcomplete, hconv⟩
    exact ⟨L, phi, hphi, Phi, hconn, hcomplete,
      (exists_metricConvergenceData_canonical_at_all_times_iff L phi Phi).mpr hconv⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem exists_local_pointed_metric_compactness_of_ancient_flow_limit
    (X : PointedFlowSeq.{u, uE, uH} (I := I))
    (hD : X.D = ancientTimeInterval)
    (L : PointedFlowData.{u, uE, uH} (I := I) X.D) (phi : ℕ → ℕ) (hphi : StrictMono phi)
    (Phi : PointedCGHMaps (I := I) X (L.atTime (I := I) 0) phi)
    (hconn : let _ : TopologicalSpace L.M := L.topology; ConnectedSpace L.M)
    (hcomp : ∀ t ∈ X.D.carrier, DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (I := I) (L.atTime (I := I) t))
    (hconv : ∀ t ∈ X.D.carrier,
      ∃ C : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := I)
          (Phi.atTime (X := X) (L := L) (phi := phi) t),
        (∀ k, C.domain k = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData
          (I := I) (Phi.atTime (X := X) (L := L) (phi := phi) t) k) ∧
        (∀ k,
          let D := C.domain k
          let _ : TopologicalSpace
            (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I)
              (Phi.atTime (X := X) (L := L) (phi := phi) t) k) := D.topology
          let _ : ChartedSpace H
            (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I)
              (Phi.atTime (X := X) (L := L) (phi := phi) t) k) := D.charted
          let _ : IsManifold I ∞
            (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I)
              (Phi.atTime (X := X) (L := L) (phi := phi) t) k) := D.smooth
          D.referenceMetric = D.limitMetric)) :
    ∃ P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricCompactLimit (I := I) (X.atZero (I := I)),
      (∀ k, P.convergence.metrics.domain k =
        DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData (I := I) P.maps k) ∧
      (∀ k,
        let D := P.convergence.metrics.domain k
        let _ : TopologicalSpace (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) P.maps k) := D.topology
        let _ : ChartedSpace H (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) P.maps k) := D.charted
        let _ : IsManifold I ∞ (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) P.maps k) := D.smooth
        D.referenceMetric = D.limitMetric) ∧
      (let _ : TopologicalSpace P.limit.M := P.limit.topology
       ConnectedSpace P.limit.M) := by
  have h0 : (0 : ℝ) ∈ X.D.carrier := by
    simp only [hD, ancientTimeInterval_carrier, Set.mem_Iic, le_refl]
  obtain ⟨C, hC, hrefC⟩ := hconv 0 h0
  let P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricCompactLimit (I := I) (X.atZero (I := I)) :=
    ⟨phi, hphi, L.atTime (I := I) 0, hcomp 0 h0,
      Phi.atTime (X := X) (L := L) (phi := phi) 0, ⟨C⟩⟩
  refine ⟨P, ?_, ?_, ?_⟩
  · intro k
    exact hC k
  · intro k
    exact hrefC k
  · exact hconn

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

end LocalAncientFlowCompactness

section LocalSmoothConvergence

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter Set
open scoped _root_.Manifold ContDiff _root_.Topology
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature

section Calculus

end Calculus

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]

theorem solution_chartGram_mapCInf_of_carrier_time_sequence {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {b t : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b)
    (ht : t ≤ b) (p : M) (τ : ℕ → ℝ) (hτ : ∀ n, τ n ≤ b)
    (hτt : Tendsto τ atTop (𝓝 t)) (i j : Fin (Module.finrank ℝ E)) :
    Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts (extChartAt I p).target
      (fun n => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S.metric (τ n)) p i j)
      (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S.metric t) p i j) := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  apply DifferentialGeometry.Analysis.mapCInfConvergenceOnCompacts_of_locally
  intro y hy
  obtain ⟨W, hW, hxW, _hWt, hconv⟩ := solution_chartGram_mapCInf_of_time_tendsto
    S hS hcarrier hregular ht p ((extChartAt I p).symm y) ((extChartAt I p).map_target hy)
  refine ⟨W, hW, ?_, hconv τ hτ hτt i j⟩
  simpa only [(extChartAt I p).right_inv hy] using hxW

theorem solution_chartGram_mapCInf_of_closedWindow_time_sequence {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {a c b t : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ D.carrier) (hregular : Ioo a b ⊆ D.regular)
    (ht : t ∈ Icc c b) (p : M) (τ : ℕ → ℝ) (hτ : ∀ n, τ n ∈ Icc c b)
    (hτt : Tendsto τ atTop (𝓝 t)) (i j : Fin (Module.finrank ℝ E)) :
    Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts (extChartAt I p).target
      (fun n => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S.metric (τ n)) p i j)
      (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S.metric t) p i j) := by
  rcases ht.2.lt_or_eq with htb | htb
  · intro K hK hKt m
    apply Analysis.Calculus.MapConvergence.mapCPConvergenceOn_of_tendstoUniformlyOn (isOpen_extChartAt_target p) hKt
      (fun n => (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_contDiffOn (I := I) (S.metric (τ n)) p i j).of_le
        (by exact_mod_cast le_top))
      ((DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_contDiffOn (I := I) (S.metric t) p i j).of_le
        (by exact_mod_cast le_top))
    intro r _hr
    exact (solution_chartGram_jets_tendsto_regular S hS
      (hregular ⟨hac.trans_le ht.1, htb⟩) p hK hKt r i j).seq_tendstoUniformlyOn τ hτt
  · subst t
    let : ProperSpace E := FiniteDimensional.proper ℝ E
    apply DifferentialGeometry.Analysis.mapCInfConvergenceOnCompacts_of_locally
    intro y hy
    obtain ⟨W, hW, hyW, hWt, htime⟩ := solution_chartGram_jets_tendsto_terminal_at_chart_point
      S hS (hac.trans hcb) hslab hregular p ((extChartAt I p).symm y)
      ((extChartAt I p).map_target hy)
    refine ⟨W, hW, ?_, ?_⟩
    · simpa only [(extChartAt I p).right_inv hy] using hyW
    · intro K hK hKW m
      apply Analysis.Calculus.MapConvergence.mapCPConvergenceOn_of_tendstoUniformlyOn hW hKW
        (fun n => ((DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_contDiffOn (I := I) (S.metric (τ n)) p i j).mono hWt).of_le
          (by exact_mod_cast le_top))
        (((DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_contDiffOn (I := I) (S.metric b) p i j).mono hWt).of_le
          (by exact_mod_cast le_top))
      intro r _hr
      have hu : TendstoUniformlyOn (fun s => iteratedFDeriv ℝ r
          (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S.metric s) p i j))
          (iteratedFDeriv ℝ r (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S.metric b) p i j))
          (𝓝[Iic b] b) K := by
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        rw [← insert_Iio, nhdsWithin_insert, eventually_sup, eventually_pure]
        constructor
        · exact fun z _hz => by simpa only [dist_self] using hε
        · exact (Metric.tendstoUniformlyOn_iff.mp ((htime r i j).mono hKW)) ε hε
      exact hu.seq_tendstoUniformlyOn τ
        (tendsto_nhdsWithin_iff.mpr ⟨hτt, Filter.Eventually.of_forall (fun n => (hτ n).2)⟩)

end Geometry
end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
end
end LocalSmoothConvergence
