module

public import DifferentialGeometry.Analysis.Calculus.Derivative.Bounds
public import DifferentialGeometry.Geometry.Curvature.ScalarGradientTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Scaling.ScalarDerivativeTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorIncoming
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabTerminalConvergence
public import DifferentialGeometry.Topology.Order.FiniteMonotone
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.Set.Finite.Range
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Interval.Set.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.NhdsWithin
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory

universe u

private local instance {H : ObservedHistory.{u}} {first last : Fin (H.eventCount + 1)}
    {hle : first ≤ last} {s : ℝ} (G : (H.stage last).IncomingSlab (H.time last) s)
    (K : Set G.terminalRegularOpen) :
    SigmaCompactSpace (H.backwardSurvivorIncomingFootprint first last hle G K) := by
  let _ : SigmaCompactSpace (H.backwardSurvivorDomain first last hle) :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen ThreeModel (H.backwardSurvivorDomain first last hle).isOpen)
  let _ : SigmaCompactSpace (H.backwardSurvivorIncomingDomain first last hle G) :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen ThreeModel
        (H.backwardSurvivorIncomingDomain first last hle G).isOpen)
  exact isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen ThreeModel
      (H.backwardSurvivorIncomingFootprint first last hle G K).isOpen)

private theorem exists_old_event_of_mem_Ioo_not_mem_range
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1))
    {t : ℝ} (ht : t ∈ Ioo (H.time first) (H.time last))
    (hne : t ∉ Set.range H.time) :
    ∃ j : Fin H.eventCount, first ≤ j.castSucc ∧ j.succ ≤ last ∧
      t ∈ Ioo (H.time j.castSucc) (H.time j.succ) := by
  have hfirst_lt_last : first < last :=
    H.time_strictMono.lt_iff_lt.mp (ht.1.trans ht.2)
  have hlast : last ≠ 0 := by
    intro h
    have hval := Fin.lt_def.mp hfirst_lt_last
    rw [h] at hval
    exact Nat.not_lt_zero first.val hval
  let i : Fin H.eventCount := last.pred hlast
  have hi : i.succ = last := Fin.succ_pred last hlast
  have hfirst_le_i : first ≤ i.castSucc := by
    rcases Fin.succ_le_or_le_castSucc first i with h | h
    · have htle : H.time i.succ ≤ H.time first := H.time_strictMono.monotone h
      rw [hi] at htle
      linarith [ht.1, ht.2, htle]
    · exact h
  have ht' : t ∈ Ioo (H.time first) (H.time i.succ) := by
    simpa only [hi] using ht
  obtain ⟨j, hfj, hji, hjx⟩ :=
    DifferentialGeometry.Topology.exists_fin_succ_between_of_strictMono
      H.time_strictMono hfirst_le_i ht' hne
  refine ⟨j, hfj, ?_, hjx⟩
  have hsucc_le : j.succ ≤ i.succ :=
    Fin.le_def.mpr (Nat.succ_le_succ (Fin.le_def.mp hji))
  exact hsucc_le.trans_eq hi

private theorem metricScalarAt_backwardSurvivorIncomingFootprint_old_slab
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {s : ℝ} (G : (H.stage last).IncomingSlab (H.time last) s)
    (K : Set G.terminalRegularOpen)
    [hDomain : IsManifold ThreeModel 1 (H.backwardSurvivorDomain first last hle)]
    [hIncoming : IsManifold ThreeModel 1 (H.backwardSurvivorIncomingDomain first last hle G)]
    [hFootprint : IsManifold ThreeModel 1
      (H.backwardSurvivorIncomingFootprint first last hle G K)]
    (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last)
    [hOld : IsManifold ThreeModel 1 (H.stage j.castSucc).Carrier]
    {t : ℝ} (ht : t < H.time j.succ)
    (z : H.backwardSurvivorIncomingFootprint first last hle G K) :
    metricScalarAt
        (((H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
          (H.backwardSurvivorIncomingDomain first last hle G)).restrictOpen
            (H.backwardSurvivorIncomingFootprint first last hle G K)) z =
      (H.event j).incoming.flow.scalar t
        (H.backwardSurvivorMap first last hle j.castSucc hf
          (j.castSucc_lt_succ.le.trans hl) z.val.val) := by
  rw [CheegerGromovCompactness.metricScalarAt_restrictOpen,
    CheegerGromovCompactness.metricScalarAt_restrictOpen,
    backwardSurvivorSlabMetric, metricScalarAt_localPull,
    (H.event j).terminal.extendedMetric_before ht,
    CheegerGromovCompactness.metricScalarAt_restrictOpen]
  rfl

private theorem metricScalarAt_backwardSurvivorIncomingFootprint_incoming_slab
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {s : ℝ} (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric)
    (K : Set G.terminalRegularOpen)
    [hIncoming : IsManifold ThreeModel 1 (H.backwardSurvivorIncomingDomain first last hle G)]
    [hFootprint : IsManifold ThreeModel 1
      (H.backwardSurvivorIncomingFootprint first last hle G K)]
    [hLast : IsManifold ThreeModel 1 (H.stage last).Carrier]
    {t : ℝ} (ht : t < s)
    (z : H.backwardSurvivorIncomingFootprint first last hle G K) :
    metricScalarAt
        ((H.backwardSurvivorIncomingMetric first last hle G L t).restrictOpen
          (H.backwardSurvivorIncomingFootprint first last hle G K)) z =
      G.flow.scalar t
        (H.backwardSurvivorIncomingFootprintMap first last hle G K z).val := by
  rw [CheegerGromovCompactness.metricScalarAt_restrictOpen,
    backwardSurvivorIncomingMetric, metricScalarAt_localPull,
    L.extendedMetric_before ht, CheegerGromovCompactness.metricScalarAt_restrictOpen]
  rfl

variable {E J M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace J] {I : ModelWithCorners ℝ E J}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace J M]
  [IsManifold I ∞ M] [T2Space M]

private theorem scalar_eq_of_parabolic_backwardSurvivorIncomingFootprint_metric
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {s : ℝ} (G : (H.stage last).IncomingSlab (H.time last) s)
    (K : Set G.terminalRegularOpen)
    [hFootprint : IsManifold ThreeModel 1
      (H.backwardSurvivorIncomingFootprint first last hle G K)]
    (gflow : ℝ → SmoothRiemannianMetric ThreeModel
      (H.backwardSurvivorIncomingFootprint first last hle G K))
    (Phi : M → H.backwardSurvivorIncomingFootprint first last hle G K)
    (hPhi : IsLocalDiffeomorph I ThreeModel ∞ Phi)
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {Q a : ℝ} (hQ : 0 < Q)
    (hmetric : S.base.metric a =
      localPullMetric (scaleMetric Q hQ (gflow (s + a / Q))) Phi hPhi)
    (x : M) :
    S.scalar a x = Q⁻¹ * metricScalarAt (gflow (s + a / Q)) (Phi x) := by
  change metricScalarAt (S.base.metric a) x = _
  rw [hmetric, metricScalarAt_localPull, metricScalarAt_scaleMetric]

theorem abs_derivWithin_scalar_parabolic_backwardSurvivorIncomingFootprint_le
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {s : ℝ} (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric)
    (K : Set G.terminalRegularOpen)
    (gflow : ℝ → SmoothRiemannianMetric ThreeModel
      (H.backwardSurvivorIncomingFootprint first last hle G K))
    (hslabs : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
      ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
        gflow t = ((H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
          (H.backwardSurvivorIncomingDomain first last hle G)).restrictOpen
            (H.backwardSurvivorIncomingFootprint first last hle G K))
    (hlast : ∀ t ∈ Icc (H.time last) s,
      gflow t = (H.backwardSurvivorIncomingMetric first last hle G L t).restrictOpen
        (H.backwardSurvivorIncomingFootprint first last hle G K))
    (Phi : M → H.backwardSurvivorIncomingFootprint first last hle G K)
    (hPhi : IsLocalDiffeomorph I ThreeModel ∞ Phi)
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {Q θ q : ℝ} {C : ℝ≥0} (hQ : 0 < Q)
    (hmetric : ∀ v ∈ Icc (-θ) 0, S.base.metric v =
      localPullMetric (scaleMetric Q hQ (gflow (s + v / Q))) Phi hPhi)
    (hS : IsSolutionOn S) (hcarrier : Ioo (-θ) 0 ⊆ D.carrier)
    (hstart : H.time first ≤ s - θ / Q)
    (hbound : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
      ∀ x : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
        q < (H.event j).incoming.flow.scalar t x →
        |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
          C * (H.event j).incoming.flow.scalar t x ^ 2)
    (hfinal : ∀ x : (H.stage last).Carrier, ∀ t ∈ Ioo (H.time last) s,
      q < G.flow.scalar t x →
      |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| ≤ C * G.flow.scalar t x ^ 2)
    {v : ℝ} (hv : v ∈ Ioo (-θ) 0) (x : M) (hhigh : q / Q < S.scalar v x) :
    |derivWithin (fun w => S.scalar w x) (Iic v) v| ≤ C * S.scalar v x ^ 2 := by
  have hDomainManifold : IsManifold ThreeModel 1 (H.backwardSurvivorDomain first last hle) :=
    inferInstance
  have hIncomingManifold :
      IsManifold ThreeModel 1 (H.backwardSurvivorIncomingDomain first last hle G) :=
    inferInstance
  have hFootprintManifold :
      IsManifold ThreeModel 1 (H.backwardSurvivorIncomingFootprint first last hle G K) :=
    inferInstance
  let A : Set ℝ := (fun t => Q * (t - s)) '' Set.range H.time
  have hA : A.Finite := (Set.finite_range H.time).image _
  have hdiff (w : ℝ) (hw : w ∈ Ioo (-θ) 0) :
      DifferentiableAt ℝ (fun a => S.scalar a x) w :=
    (hS.scalarTime hw hcarrier x).differentiableAt (Ioo_mem_nhds hw.1 hw.2)
  have hderiv (w : ℝ) (hw : w ∈ Ioo (-θ) 0) :
      derivWithin (fun a => S.scalar a x) (Iic w) w = deriv (fun a => S.scalar a x) w :=
    (hdiff w hw).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic w)
  rw [hderiv v hv]
  apply DifferentialGeometry.Analysis.abs_deriv_le_quadratic_of_finite_exception
    hA hdiff ?_ v hv hhigh
  intro w hw hwA hwhigh
  have hphysical : s + w / Q ∈ Ioo (H.time first) s := by
    have hlo := div_lt_div_of_pos_right hw.1 hQ
    have hhi := div_neg_of_neg_of_pos hw.2 hQ
    simp only [neg_div] at hlo
    exact ⟨hstart.trans_lt (by
      simpa only [sub_eq_add_neg] using add_lt_add_of_le_of_lt (le_refl s) hlo),
      by simpa only [add_zero] using add_lt_add_of_le_of_lt (le_refl s) hhi⟩
  have hnot : s + w / Q ∉ Set.range H.time := by
    intro ht
    apply hwA
    refine ⟨s + w / Q, ht, ?_⟩
    dsimp only
    rw [add_sub_cancel_left, mul_comm, div_mul_cancel₀ _ hQ.ne']
  have hscalar (a : ℝ) (ha : a ∈ Ioo (-θ) 0) :=
    scalar_eq_of_parabolic_backwardSurvivorIncomingFootprint_metric
      (hFootprint := hFootprintManifold)
      H first last hle G K gflow Phi hPhi S hQ (hmetric a ⟨ha.1.le, ha.2.le⟩) x
  have htime : ContinuousAt (fun a : ℝ => s + a / Q) w :=
    continuousAt_const.add (continuousAt_id.div_const Q)
  rw [← hderiv w hw]
  by_cases hlt : s + w / Q < H.time last
  · obtain ⟨j, hf, hl, ht⟩ := exists_old_event_of_mem_Ioo_not_mem_range H first last
      ⟨hphysical.1, hlt⟩ hnot
    let y : (H.stage j.castSucc).Carrier := H.backwardSurvivorMap first last hle j.castSucc hf
      (j.castSucc_lt_succ.le.trans hl) (Phi x).val.val
    let r : ℝ → ℝ := fun t => (H.event j).incoming.flow.scalar t y
    have heq : (fun a => S.scalar a x) =ᶠ[𝓝 w] (fun a => Q⁻¹ * r (s + a / Q)) := by
      filter_upwards [Ioo_mem_nhds hw.1 hw.2,
        htime.eventually (Ioo_mem_nhds ht.1 ht.2)] with a ha hta
      rw [hscalar a ha, hslabs j hf hl _ ⟨hta.1.le, hta.2.le⟩]
      exact congrArg (fun z : ℝ => Q⁻¹ * z)
        (metricScalarAt_backwardSurvivorIncomingFootprint_old_slab
          (hDomain := hDomainManifold) (hIncoming := hIncomingManifold)
          (hFootprint := hFootprintManifold)
          H first last hle G K j hf hl hta.2 (Phi x))
    have hdr : DifferentiableWithinAt ℝ r (Iic (s + w / Q)) (s + w / Q) :=
      ((H.event j).incoming.equation.scalarTime ht Ioo_subset_Ico_self y).differentiableAt
        (Ioo_mem_nhds ht.1 ht.2) |>.differentiableWithinAt
    rw [heq.derivWithin_eq_of_nhds, heq.eq_of_nhds]
    apply DifferentialGeometry.Analysis.abs_derivWithin_comp_affine_le_sq hQ hdr
      (hbound j hf hl y _ ht)
    rwa [← heq.eq_of_nhds]
  · have ht : s + w / Q ∈ Ioo (H.time last) s := by
      refine ⟨lt_of_le_of_ne (not_lt.mp hlt) ?_, hphysical.2⟩
      intro he
      exact hnot ⟨last, he⟩
    let y : (H.stage last).Carrier :=
      (H.backwardSurvivorIncomingFootprintMap first last hle G K (Phi x)).val
    let r : ℝ → ℝ := fun t => G.flow.scalar t y
    have heq : (fun a => S.scalar a x) =ᶠ[𝓝 w] (fun a => Q⁻¹ * r (s + a / Q)) := by
      filter_upwards [Ioo_mem_nhds hw.1 hw.2,
        htime.eventually (Ioo_mem_nhds ht.1 ht.2)] with a ha hta
      rw [hscalar a ha, hlast _ ⟨hta.1.le, hta.2.le⟩]
      exact congrArg (fun z : ℝ => Q⁻¹ * z)
        (metricScalarAt_backwardSurvivorIncomingFootprint_incoming_slab
          (hIncoming := hIncomingManifold) (hFootprint := hFootprintManifold)
          H first last hle G L K hta.2 (Phi x))
    have hdr : DifferentiableWithinAt ℝ r (Iic (s + w / Q)) (s + w / Q) :=
      (G.equation.scalarTime ht Ioo_subset_Ico_self y).differentiableAt
        (Ioo_mem_nhds ht.1 ht.2) |>.differentiableWithinAt
    rw [heq.derivWithin_eq_of_nhds, heq.eq_of_nhds]
    apply DifferentialGeometry.Analysis.abs_derivWithin_comp_affine_le_sq hQ hdr (hfinal y _ ht)
    rwa [← heq.eq_of_nhds]

variable (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
  {s : ℝ} (G : (H.stage last).IncomingSlab (H.time last) s)
  (gflow : ℝ → SmoothRiemannianMetric ThreeModel
    (H.backwardSurvivorIncomingDomain first last hle G))

theorem scalar_eventually_eq_backwardSurvivorIncomingDomain_of_old_slab
    (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last)
    (hslab : ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      gflow t = (H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
        (H.backwardSurvivorIncomingDomain first last hle G))
    {t : ℝ} (ht : t ∈ Ioo (H.time j.castSucc) (H.time j.succ))
    (x : H.backwardSurvivorIncomingDomain first last hle G) :
    (fun v => metricScalarAt (gflow v) x) =ᶠ[𝓝 t]
      (fun v => (H.event j).incoming.flow.scalar v
        (H.backwardSurvivorMap first last hle j.castSucc hf
          (j.castSucc_lt_succ.le.trans hl) x.val)) := by
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with v hv
  rw [hslab v hv,
    CheegerGromovCompactness.metricScalarAt_restrictOpen,
    backwardSurvivorSlabMetric, metricScalarAt_localPull,
    (H.event j).terminal.extendedMetric_before hv.2,
    CheegerGromovCompactness.metricScalarAt_restrictOpen]
  rfl

theorem scalar_eventually_eq_backwardSurvivorIncomingDomain_of_incoming_slab
    (L : G.TerminalLimitMetric)
    (hlast : ∀ t ∈ Ioo (H.time last) s,
      gflow t = H.backwardSurvivorIncomingMetric first last hle G L t)
    {t : ℝ} (ht : t ∈ Ioo (H.time last) s)
    (x : H.backwardSurvivorIncomingDomain first last hle G) :
    (fun v => metricScalarAt (gflow v) x) =ᶠ[𝓝 t]
      (fun v => G.flow.scalar v x.val.val) := by
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with v hv
  rw [hlast v hv, backwardSurvivorIncomingMetric,
    metricScalarAt_localPull, L.extendedMetric_before hv.2,
    CheegerGromovCompactness.metricScalarAt_restrictOpen]
  rfl

section

variable {E J M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace J] {I : ModelWithCorners ℝ E J}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace J M]
  [IsManifold I ∞ M] [T2Space M]
  (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
  {s : ℝ} (G : (H.stage last).IncomingSlab (H.time last) s)
  (gflow : ℝ → SmoothRiemannianMetric ThreeModel
    (H.backwardSurvivorIncomingDomain first last hle G))
  (Phi : M → H.backwardSurvivorIncomingDomain first last hle G)
  (hPhi : IsLocalDiffeomorph I ThreeModel ∞ Phi)
  {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
  {T Q a b v C : ℝ} (hQ : 0 < Q)
  (hmetric : ∀ u ∈ Icc a b, S.base.metric u =
    localPullMetric (scaleMetric Q hQ (gflow (T + u / Q))) Phi hPhi)
  (hcarrier : Icc a b ⊆ D.carrier) (hv : v ∈ Ioc a b) (x : M)
  (hbound : |derivWithin (fun u => S.scalar u x) (Iic v) v| ≤ C * S.scalar v x ^ 2)

include hS hmetric hcarrier hv hbound in
theorem abs_derivWithin_scalar_old_slab_le_of_parabolic_backwardSurvivorIncomingDomain
    (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last)
    (hslab : ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      gflow t = (H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
        (H.backwardSurvivorIncomingDomain first last hle G))
    (ht : T + v / Q ∈ Ioo (H.time j.castSucc) (H.time j.succ)) :
    let y := H.backwardSurvivorMap first last hle j.castSucc hf
      (j.castSucc_lt_succ.le.trans hl) (Phi x).val
    |derivWithin (fun t => (H.event j).incoming.flow.scalar t y)
        (Iic (T + v / Q)) (T + v / Q)| ≤
      C * (H.event j).incoming.flow.scalar (T + v / Q) y ^ 2 := by
  have heq := H.scalar_eventually_eq_backwardSurvivorIncomingDomain_of_old_slab
    first last hle G gflow j hf hl hslab ht (Phi x)
  have hb := S.abs_derivWithin_scalar_le_of_parabolic_localPullMetric hS gflow Phi hPhi
    hQ hmetric hcarrier hv x hbound
  rwa [heq.derivWithin_eq_of_nhds, heq.eq_of_nhds] at hb

include hS hmetric hcarrier hv hbound in
theorem abs_derivWithin_scalar_incoming_slab_le_of_parabolic_backwardSurvivorIncomingDomain
    (L : G.TerminalLimitMetric)
    (hlast : ∀ t ∈ Ioo (H.time last) s,
      gflow t = H.backwardSurvivorIncomingMetric first last hle G L t)
    (ht : T + v / Q ∈ Ioo (H.time last) s) :
    |derivWithin (fun t => G.flow.scalar t (Phi x).val.val)
        (Iic (T + v / Q)) (T + v / Q)| ≤
      C * G.flow.scalar (T + v / Q) (Phi x).val.val ^ 2 := by
  have heq := H.scalar_eventually_eq_backwardSurvivorIncomingDomain_of_incoming_slab
    first last hle G gflow L hlast ht (Phi x)
  have hb := S.abs_derivWithin_scalar_le_of_parabolic_localPullMetric hS gflow Phi hPhi
    hQ hmetric hcarrier hv x hbound
  rwa [heq.derivWithin_eq_of_nhds, heq.eq_of_nhds] at hb

end

theorem scalar_eventually_eq_backwardSurvivorIncomingDomain_of_closed_slab_endpoint
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {s : ℝ} (A : (H.stage last).ClosedSlab (H.time last) s)
    (gflow : ℝ → SmoothRiemannianMetric ThreeModel
      (H.backwardSurvivorIncomingDomain first last hle
        (A.restrictIncoming le_rfl A.lt le_rfl)))
    (hlast : ∀ t ∈ Icc (H.time last) s,
      gflow t = H.backwardSurvivorIncomingMetric first last hle
        (A.restrictIncoming le_rfl A.lt le_rfl) (A.endpointTerminalLimitMetric (H.stage last)) t)
    (x : H.backwardSurvivorIncomingDomain first last hle
      (A.restrictIncoming le_rfl A.lt le_rfl)) :
    (fun v => metricScalarAt (gflow v) x) =ᶠ[𝓝[Iic s] s]
      (fun v => A.flow.scalar v x.val.val) := by
  filter_upwards [Icc_mem_nhdsLE_of_mem (show s ∈ Ioc (H.time last) s from ⟨A.lt, le_rfl⟩)]
    with t ht
  rw [hlast t ht, backwardSurvivorIncomingMetric, metricScalarAt_localPull,
    A.endpointTerminalLimitMetric_extendedMetric_of_le ht.2,
    CheegerGromovCompactness.metricScalarAt_restrictOpen]
  rfl

theorem abs_derivWithin_scalar_closed_slab_endpoint_le_of_parabolic_backwardSurvivorIncomingDomain
    {E J M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace J] {I : ModelWithCorners ℝ E J}
    [I.Boundaryless] [TopologicalSpace M] [ChartedSpace J M]
    [IsManifold I ∞ M] [T2Space M]
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {s : ℝ} (A : (H.stage last).ClosedSlab (H.time last) s)
    (gflow : ℝ → SmoothRiemannianMetric ThreeModel
      (H.backwardSurvivorIncomingDomain first last hle
        (A.restrictIncoming le_rfl A.lt le_rfl)))
    (hlast : ∀ t ∈ Icc (H.time last) s,
      gflow t = H.backwardSurvivorIncomingMetric first last hle
        (A.restrictIncoming le_rfl A.lt le_rfl) (A.endpointTerminalLimitMetric (H.stage last)) t)
    (Phi : M → H.backwardSurvivorIncomingDomain first last hle
      (A.restrictIncoming le_rfl A.lt le_rfl))
    (hPhi : IsLocalDiffeomorph I ThreeModel ∞ Phi)
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {T Q a b v C : ℝ} (hQ : 0 < Q)
    (hmetric : ∀ u ∈ Icc a b, S.base.metric u =
      localPullMetric (scaleMetric Q hQ (gflow (T + u / Q))) Phi hPhi)
    (hcarrier : Icc a b ⊆ D.carrier) (hv : v ∈ Ioc a b) (hclock : T + v / Q = s)
    (x : M)
    (hbound : |derivWithin (fun u => S.scalar u x) (Iic v) v| ≤ C * S.scalar v x ^ 2) :
    |derivWithin (fun t => A.flow.scalar t (Phi x).val.val) (Iic s) s| ≤
      C * A.flow.scalar s (Phi x).val.val ^ 2 := by
  have heq := H.scalar_eventually_eq_backwardSurvivorIncomingDomain_of_closed_slab_endpoint
    first last hle A gflow hlast (Phi x)
  have hb := S.abs_derivWithin_scalar_le_of_parabolic_localPullMetric hS gflow Phi hPhi
    hQ hmetric hcarrier hv x hbound
  rw [hclock] at hb
  rwa [heq.derivWithin_eq_of_mem (mem_Iic.mpr le_rfl),
    heq.eq_of_nhdsWithin (mem_Iic.mpr le_rfl)] at hb

theorem scalar_gradient_bound_closed_slab_endpoint_of_backwardSurvivorIncomingMetric
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {s : ℝ} (A : (H.stage last).ClosedSlab (H.time last) s)
    (g : SmoothRiemannianMetric ThreeModel
      (H.backwardSurvivorIncomingDomain first last hle
        (A.restrictIncoming le_rfl A.lt le_rfl)))
    (hg : g = H.backwardSurvivorIncomingMetric first last hle
      (A.restrictIncoming le_rfl A.lt le_rfl) (A.endpointTerminalLimitMetric (H.stage last)) s)
    (x : H.backwardSurvivorIncomingDomain first last hle
      (A.restrictIncoming le_rfl A.lt le_rfl)) {C : ℝ}
    (hbound : ∀ v : TangentSpace ThreeModel x,
      |(show ℝ from mfderiv ThreeModel 𝓘(ℝ, ℝ) (metricScalarAt g) x v)| ≤
        C * metricScalarAt g x * Real.sqrt (metricScalarAt g x) * Real.sqrt (g.inner x v v)) :
    ∀ w : TangentSpace ThreeModel x.val.val,
      |(show ℝ from mfderiv ThreeModel 𝓘(ℝ, ℝ) (A.flow.scalar s) x.val.val w)| ≤
        C * A.flow.scalar s x.val.val * Real.sqrt (A.flow.scalar s x.val.val) *
          Real.sqrt ((A.flow.base.metric s).inner x.val.val w w) := by
  let G := A.restrictIncoming le_rfl A.lt le_rfl
  let V := H.backwardSurvivorIncomingDomain first last hle G
  let f : V → (H.stage last).Carrier := fun y => y.val.val
  have hf : IsLocalDiffeomorph ThreeModel ThreeModel ∞ f :=
    isLocalDiffeomorph_comp (isLocalDiffeomorph_subtype_val (H.backwardSurvivorDomain first last hle))
      (isLocalDiffeomorph_subtype_val V)
  have hmetric : g = localPullMetric (scaleMetric 1 zero_lt_one (A.flow.base.metric s)) f hf := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    rw [hg, backwardSurvivorIncomingMetric, localPullMetric_inner,
      A.endpointTerminalLimitMetric_extendedMetric_of_le le_rfl,
      SmoothRiemannianMetric.restrictOpen_inner, H.backwardSurvivorIncomingMap_mfderiv,
      localPullMetric_inner, scaleMetric_inner, one_mul]
    have hd : mfderiv ThreeModel ThreeModel f y = ContinuousLinearMap.id ℝ ThreeSpace := by
      change mfderiv ThreeModel ThreeModel (fun z : V => z.val.val) y = _
      rw [mfderiv_subtypeVal_comp, mfderiv_subtype_val]
    rw [hd]
    rfl
  have hb := hbound
  rw [hmetric] at hb
  exact scalar_gradient_bound_of_localPull_scaleMetric (A.flow.base.metric s) f hf zero_lt_one x hb

end DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory
