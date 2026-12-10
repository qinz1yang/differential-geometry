module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RecordHypFar
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.CutoffRecordConcatenation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodContinuationLeaves
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.PresentedStaticCapRestrictionPort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffRecordGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.LinkedCanonicalWindow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ReservedCanonical
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodInduction

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff NNReal ENNReal
namespace DifferentialGeometry.RicciFlow.Surgery
universe u

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

def PreparedGeometricObservationExtension
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (B ε κ : ℝ)
    (p₀ : CutoffParameters) (δb ρb : ℝ) : Prop :=
    ∀ (H : RetainedCoreHistory.{u}) (IH : InitialIdentification P g H.toHistory)
      (p : CutoffParameters)
      (old : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p),
      H.horizon < B → H.IsCanonicalCutoffRecordFamily p₀ δb ρb old →
      HistoryEventControl H →
    ∃ εK κK κJ : ℝ, 0 < εK ∧ εK < 1 / 11 ∧ 0 < κK ∧ 0 < κJ ∧
    ∀ (δcut ρcut εcut Dcut : ℝ) (mcut : ℕ),
      0 < δcut → 0 < ρcut → 0 < εcut → 0 < Dcut →
    ∃ (K : RetainedCoreHistory.{u})
      (IK : InitialIdentification (H.stage (Fin.last H.eventCount))
        (H.initialMetric (Fin.last H.eventCount)) K.toHistory)
      (pB pF : CutoffParameters) (δbound ρbound v : ℝ)
      (fine : ∀ i : Fin K.eventCount, GeometricCutoffRecord K.toHistory i pF),
      K.horizon = B - H.time (Fin.last H.eventCount) ∧
      (InitialIdentification.atZero (H.stage (Fin.last H.eventCount))
        (H.initialMetric (Fin.last H.eventCount))).IsPrefixOf IK ∧
      HistoryEventControl K ∧ K.NoncollapsedBefore κK εK K.horizon ∧
      pF.fixed = p.fixed ∧ pF.recenterConstant = p.recenterConstant ∧
      pF.modelAccuracy ≤ εcut ∧ Dcut ≤ pF.modelRadius ∧ mcut ≤ pF.modelOrder ∧
      0 < δbound ∧ δbound ≤ δcut ∧ 0 < ρbound ∧ ρbound ≤ ρcut ∧
      pB.recenterConstant * δbound ≤ 1 / 2 ∧ 0 < v ∧
      K.IsCanonicalCutoffRecordFamily pB δbound ρbound fine ∧
      (∀ i : Fin K.eventCount,
        ∃ F : Set (K.coreEvent i).incoming.terminalRegularOpen, IsCompact F ∧
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.stage i.succ).Carrier
              (K.coreEvent i).outputMetric univ +
            ENNReal.ofReal ((Nat.card (K.coreEvent i).transition.trace.tubes.Index : ℝ) * v) ≤
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.coreEvent i).incoming.terminalRegularOpen
            (K.coreEvent i).terminal.metric F) ∧
      ∃ (hwin : ∀ i b, ((fine i).static b).hasLinkedCanonicalWindow)
        (_hrecK : RecordHypFar (5 / 4) K fine)
        (hD : p.modelRadius ≤ pF.modelRadius)
        (hm : p.modelOrder ≤ pF.modelOrder)
        (hacc : pF.modelAccuracy ≤ p.modelAccuracy),
        let c := H.time (Fin.last H.eventCount)
        let pC := pF.withModelWindow p.modelRadius p.modelOrder p.modelAccuracy
          p.modelRadius_pos (pF.modelAccuracy_pos.trans_le hacc)
        let coarse : ∀ i : Fin K.eventCount, GeometricCutoffRecord K.toHistory i pC :=
          fun i => (fine i).restrictModelWindow (fun b => (hwin i b).hasCanonicalWindow)
              p.modelRadius_pos hD hm hacc
        let q := p.spliceAfter (translateCutoffParameters pC c) H.horizon
        ∃ (J : RetainedCoreHistory.{u})
          (A : AffineEventPrefix K J c H.eventCount (Fin.last K.eventCount))
          (_I : RawInitialPrefix H J)
          (hn : H.eventCount ≤ J.eventCount)
          (records : ∀ i : Fin J.eventCount, GeometricCutoffRecord J.toHistory i q)
          (_hp : H.toHistory.IsPrefixOf J.toHistory)
          (IJ : InitialIdentification P g J.toHistory),
          IH.IsPrefixOf IJ ∧ J.horizon = B ∧ HistoryEventControl J ∧
          J.NoncollapsedBefore κJ ε B ∧
          J.IsCanonicalCutoffRecordFamily p₀ δb ρb records ∧
          J.NoncollapsedBefore κ ε B ∧
          (q.fixed = p.fixed ∧ q.modelRadius = p.modelRadius ∧
            q.modelOrder = p.modelOrder ∧ q.modelAccuracy = p.modelAccuracy ∧
            q.recenterConstant = p.recenterConstant) ∧
          (∀ t : ℝ, HEq (J.toHistory.stageMetric (Fin.last J.eventCount) (t + c))
            (K.toHistory.stageMetric (Fin.last K.eventCount) t)) ∧
          (∀ t : ℝ, t ≤ H.horizon → q.delta t = p.delta t ∧
            q.neckRadius t = p.neckRadius t ∧ q.protectedRadius t = p.protectedRadius t) ∧
          (∀ i b, ((records i).static b).hasCanonicalWindow) ∧
          (∀ i : Fin H.eventCount,
            HEq (records (i.castLE hn)).nominalRadius (old i).nominalRadius ∧
            HEq (records (i.castLE hn)).delta (old i).delta ∧
            HEq (records (i.castLE hn)).order (old i).order ∧
            HEq (records (i.castLE hn)).neck (old i).neck ∧
            HEq (records (i.castLE hn)).static (old i).static) ∧
          ∀ i : Fin K.eventCount,
            HEq (records (A.eventIndex i)).nominalRadius (fine i).nominalRadius ∧
            HEq (records (A.eventIndex i)).delta (fine i).delta ∧
            HEq (records (A.eventIndex i)).order (fine i).order ∧
            HEq (records (A.eventIndex i)).neck (fine i).neck ∧
            HEq (records (A.eventIndex i)).static
              (fun b => translatePresentedStaticCap (K.coreEvent i) c ((coarse i).static b))

abbrev NativeEstimates (K : RetainedCoreHistory.{u})
    (ε C1 C2 C1s C2s qcan qs τmin : ℝ) (Ctime Cgrad : ℝ≥0) : Prop :=
  (∀ j : Fin K.eventCount,
    (K.toHistory.event j).incoming.DerivativeBoundBefore Ctime qcan (K.time j.succ) ∧
    (K.toHistory.event j).incoming.GradientBoundBefore Cgrad qcan (K.time j.succ) ∧
    (K.toHistory.event j).incoming.CanonicalBefore ε C1 C2 qcan τmin (K.time j.succ) ∧
    (K.toHistory.event j).incoming.SpatiallyCanonicalBefore ε C1s C2s qs (K.time j.succ)) ∧
  ∀ hfinal : K.time (Fin.last K.eventCount) < K.horizon,
    let G := (K.finalSlab hfinal).restrictIncoming le_rfl hfinal le_rfl
    G.DerivativeBoundBefore Ctime qcan K.horizon ∧
    G.GradientBoundBefore Cgrad qcan K.horizon ∧
    G.CanonicalBefore ε C1 C2 qcan τmin K.horizon ∧
    G.SpatiallyCanonicalBefore ε C1s C2s qs K.horizon

end DifferentialGeometry.RicciFlow.Surgery

section ReserveContinuationMerge

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff NNReal
namespace DifferentialGeometry.RicciFlow.Surgery
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
universe u
variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s)

def ReservedBefore (ε C1 C2 ν q t₀ : ℝ) : Prop :=
  ∀ (y : P.Carrier) (t : ℝ), t ∈ Ioo a t₀ → q < G.flow.scalar t y →
    Nonempty (ReservedCanonicalWitness (G.flow.metric t) ε C1 C2 ν y)

def ReservedOn (ε C1 C2 ν q t₀ η : ℝ) : Prop :=
  ∀ (y : P.Carrier) (t : ℝ), a < t → t₀ ≤ t → t < t₀+η → t < s →
    q < G.flow.scalar t y →
    Nonempty (ReservedCanonicalWitness (G.flow.metric t) ε C1 C2 ν y)

theorem reservedBefore_start (ε C1 C2 ν q : ℝ) : ReservedBefore G ε C1 C2 ν q a := by
  intro y t ht
  exact (not_lt_of_ge ht.1.le ht.2).elim

theorem reservedBefore_forget {ε C1 C2 ν q t₀ : ℝ}
    (h : ReservedBefore G ε C1 C2 ν q t₀) : G.SpatiallyCanonicalBefore ε C1 C2 q t₀ := by
  intro y t ht hq
  obtain ⟨V⟩ := h y t ht hq
  exact ⟨V.witness,V.cap_neck⟩

theorem canonicalBefore_end_of_continuation_reserved {ε C1 C2 C1s C2s qcan qs τmin : ℝ}
    {ν : ℝ} {Ctime Cgrad : ℝ≥0} (N : ℝ → Prop)
    (hN : ∀ t₀ ∈ Ioo a s, G.CanonicalBefore ε C1 C2 qcan τmin t₀ →
      G.DerivativeBoundBefore Ctime qcan t₀ → G.GradientBoundBefore Cgrad qcan t₀ →
      ReservedBefore G ε C1s C2s ν qs t₀ → N t₀)
    (hNa : N a)
    (hcont : ∀ t₀ ∈ Ico a s, G.CanonicalBefore ε C1 C2 qcan τmin t₀ →
      G.DerivativeBoundBefore Ctime qcan t₀ → G.GradientBoundBefore Cgrad qcan t₀ →
      ReservedBefore G ε C1s C2s ν qs t₀ → N t₀ →
      ∃ η : ℝ, 0 < η ∧ G.DerivativeBoundOn Ctime qcan t₀ η ∧ G.GradientBoundOn Cgrad qcan t₀ η ∧
        G.CanonicalOn ε C1 C2 qcan τmin t₀ η ∧ ReservedOn G ε C1s C2s ν qs t₀ η) :
    G.CanonicalBefore ε C1 C2 qcan τmin s ∧ G.DerivativeBoundBefore Ctime qcan s ∧
      G.GradientBoundBefore Cgrad qcan s ∧ ReservedBefore G ε C1s C2s ν qs s := by
  let Q : ℝ → Prop := fun t =>
    G.CanonicalBefore ε C1 C2 qcan τmin t ∧
    G.DerivativeBoundBefore Ctime qcan t ∧
    G.GradientBoundBefore Cgrad qcan t ∧
    ReservedBefore G ε C1s C2s ν qs t
  have hQa : Q a :=
    ⟨G.canonicalBefore_start ε C1 C2 qcan τmin,
      G.derivativeBoundBefore_start Ctime qcan,
      G.gradientBoundBefore_start Cgrad qcan,
      reservedBefore_start G ε C1s C2s ν qs⟩
  have hleft : ∀ t ∈ Icc a s, (∀ u, a ≤ u → u < t → Q u) → Q t := by
    intro t ht hprev
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro y q hq hqcan hτ
      obtain ⟨v, hqv, hvt⟩ := exists_between hq.2
      exact (hprev v (hq.1.trans hqv).le hvt).1 y q ⟨hq.1, hqv⟩ hqcan hτ
    · intro y q hq hqcan
      obtain ⟨v, hqv, hvt⟩ := exists_between hq.2
      exact (hprev v (hq.1.trans hqv).le hvt).2.1 y q ⟨hq.1, hqv⟩ hqcan
    · intro y q hq hqcan
      obtain ⟨v, hqv, hvt⟩ := exists_between hq.2
      exact (hprev v (hq.1.trans hqv).le hvt).2.2.1 y q ⟨hq.1, hqv⟩ hqcan
    · intro y q hq hqcan
      obtain ⟨v, hqv, hvt⟩ := exists_between hq.2
      exact (hprev v (hq.1.trans hqv).le hvt).2.2.2 y q ⟨hq.1, hqv⟩ hqcan
  have hstep : ∀ t ∈ Ico a s, Q t →
      ∃ η, 0 < η ∧ ∀ r ∈ Icc t (min (t + η) s), Q r := by
    intro t ht hQt
    have hNt : N t := by
      rcases ht.1.eq_or_lt with rfl | hat
      · exact hNa
      · exact hN t ⟨hat, ht.2⟩ hQt.1 hQt.2.1 hQt.2.2.1 hQt.2.2.2
    obtain ⟨η, hη, hder, hgrad, hcan, hres⟩ :=
      hcont t ht hQt.1 hQt.2.1 hQt.2.2.1 hQt.2.2.2 hNt
    refine ⟨η, hη, ?_⟩
    intro r hr
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro y q hq hqcan hτ
      by_cases hqt : q < t
      · exact hQt.1 y q ⟨hq.1, hqt⟩ hqcan hτ
      · exact hcan y q hq.1 (le_of_not_gt hqt)
          (lt_of_lt_of_le hq.2 (hr.2.trans (min_le_left _ _)))
          (lt_of_lt_of_le hq.2 (hr.2.trans (min_le_right _ _))) hqcan hτ
    · intro y q hq hqcan
      by_cases hqt : q < t
      · exact hQt.2.1 y q ⟨hq.1, hqt⟩ hqcan
      · exact hder y q hq.1 (le_of_not_gt hqt)
          (lt_of_lt_of_le hq.2 (hr.2.trans (min_le_left _ _)))
          (lt_of_lt_of_le hq.2 (hr.2.trans (min_le_right _ _))) hqcan
    · intro y q hq hqcan
      by_cases hqt : q < t
      · exact hQt.2.2.1 y q ⟨hq.1, hqt⟩ hqcan
      · exact hgrad y q hq.1 (le_of_not_gt hqt)
          (lt_of_lt_of_le hq.2 (hr.2.trans (min_le_left _ _)))
          (lt_of_lt_of_le hq.2 (hr.2.trans (min_le_right _ _))) hqcan
    · intro y q hq hqcan
      by_cases hqt : q < t
      · exact hQt.2.2.2 y q ⟨hq.1, hqt⟩ hqcan
      · exact hres y q hq.1 (le_of_not_gt hqt)
          (lt_of_lt_of_le hq.2 (hr.2.trans (min_le_left _ _)))
          (lt_of_lt_of_le hq.2 (hr.2.trans (min_le_right _ _))) hqcan
  simpa only [Q] using
    (Set.forall_mem_Icc_of_local_forward_propagation hQa hleft hstep s
      ⟨G.lt.le, le_rfl⟩)

theorem reservedContinuation_ball_volume_lower_bound {ε C1 C2 C1s C2s qcan qs τmin : ℝ}
    {ν : ℝ} {Ctime Cgrad : ℝ≥0} (hν : 0 < ν) (N : ℝ → Prop)
    (hN : ∀ t₀ ∈ Ioo a s, G.CanonicalBefore ε C1 C2 qcan τmin t₀ →
      G.DerivativeBoundBefore Ctime qcan t₀ → G.GradientBoundBefore Cgrad qcan t₀ →
      ReservedBefore G ε C1s C2s ν qs t₀ → N t₀)
    (hNa : N a)
    (hcont : ∀ t₀ ∈ Ico a s, G.CanonicalBefore ε C1 C2 qcan τmin t₀ →
      G.DerivativeBoundBefore Ctime qcan t₀ → G.GradientBoundBefore Cgrad qcan t₀ →
      ReservedBefore G ε C1s C2s ν qs t₀ → N t₀ →
      ∃ η : ℝ, 0 < η ∧ G.DerivativeBoundOn Ctime qcan t₀ η ∧ G.GradientBoundOn Cgrad qcan t₀ η ∧
        G.CanonicalOn ε C1 C2 qcan τmin t₀ η ∧ ReservedOn G ε C1s C2s ν qs t₀ η) :
    ∃ k : ℝ, 0 < k ∧ ∀ (y : P.Carrier) (t : ℝ), t ∈ Ioo a s →
      qs < G.flow.scalar t y → ∀ r : ℝ, 0 < r →
      r^4 * normSq0S (G.flow.metric t) y 4
        (metricRm04At (G.flow.metric t) y) ≤ 1 →
      ENNReal.ofReal (k*r^3) ≤ riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.Carrier
        (G.flow.metric t) (riemannianBallOf (G.flow.metric t) y r) := by
  have hend := canonicalBefore_end_of_continuation_reserved G N hN hNa hcont
  obtain ⟨k,hk,hball⟩ := exists_ball_volume_of_reservedCanonicalWitness.{u} ε C1s C2s ν hν
  refine ⟨k,hk,?_⟩
  intro y t ht hq r hr hcurv
  obtain ⟨V⟩ := hend.2.2.2 y t ht hq
  exact hball V r hr hcurv

end DifferentialGeometry.RicciFlow.Surgery
end
end ReserveContinuationMerge
