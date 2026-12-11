module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalCapCollar
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalCapWindows
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryParabolicBall
public import DifferentialGeometry.Analysis.ODE.Continuation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabPointPicking
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.UniformKappaCanonicalThreshold

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace OrientedThreeStage.IncomingSlab

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s)

def _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.CanonicalBefore (ε C1 C2 qcan τmin t₀ : ℝ) : Prop :=
  ∀ (y : P.Carrier) (t : ℝ), t ∈ Ioo a t₀ → qcan < G.flow.scalar t y →
    τmin ≤ G.flow.scalar t y * (t - a) →
    ∃ W : CanonicalWitness G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) ε C1 C2 y t, W.capTubeHasNeckChart ε

def _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.DerivativeBoundBefore (Ctime : ℝ≥0) (qcan t₀ : ℝ) : Prop :=
  ∀ (y : P.Carrier) (t : ℝ), t ∈ Ioo a t₀ → qcan < G.flow.scalar t y →
    |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤ Ctime * G.flow.scalar t y ^ 2

def _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.GradientBoundBefore (Cgrad : ℝ≥0) (qcan t₀ : ℝ) : Prop :=
  ∀ (y : P.Carrier) (t : ℝ), t ∈ Ioo a t₀ → qcan < G.flow.scalar t y →
    ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y, |Evolution.Curvature.scalarDifferential G.flow t y v| ≤
      Cgrad * G.flow.scalar t y * Real.sqrt (G.flow.scalar t y) *
        Real.sqrt ((G.flow.metric t).inner y v v)

def _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.SpatiallyCanonicalBefore (ε C1 C2 qcan t₀ : ℝ) : Prop :=
  ∀ (y : P.Carrier) (t : ℝ), t ∈ Ioo a t₀ → qcan < G.flow.scalar t y →
    ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (G.flow.metric t) ε C1 C2 y, W.capTubeHasNeckChart ε

def _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.CanonicalOn (ε C1 C2 qcan τmin t₀ η : ℝ) : Prop :=
  ∀ (y : P.Carrier) (t : ℝ), a < t → t₀ ≤ t → t < t₀ + η → t < s → qcan < G.flow.scalar t y →
    τmin ≤ G.flow.scalar t y * (t - a) →
    ∃ W : CanonicalWitness G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) ε C1 C2 y t, W.capTubeHasNeckChart ε

def _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.DerivativeBoundOn (Ctime : ℝ≥0) (qcan t₀ η : ℝ) : Prop :=
  ∀ (y : P.Carrier) (t : ℝ), a < t → t₀ ≤ t → t < t₀ + η → t < s → qcan < G.flow.scalar t y →
    |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤ Ctime * G.flow.scalar t y ^ 2

def _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.GradientBoundOn (Cgrad : ℝ≥0) (qcan t₀ η : ℝ) : Prop :=
  ∀ (y : P.Carrier) (t : ℝ), a < t → t₀ ≤ t → t < t₀ + η → t < s → qcan < G.flow.scalar t y →
    ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y, |Evolution.Curvature.scalarDifferential G.flow t y v| ≤
      Cgrad * G.flow.scalar t y * Real.sqrt (G.flow.scalar t y) *
        Real.sqrt ((G.flow.metric t).inner y v v)

def _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.SpatiallyCanonicalOn (ε C1 C2 qcan t₀ η : ℝ) : Prop :=
  ∀ (y : P.Carrier) (t : ℝ), a < t → t₀ ≤ t → t < t₀ + η → t < s → qcan < G.flow.scalar t y →
    ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (G.flow.metric t) ε C1 C2 y, W.capTubeHasNeckChart ε

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.canonicalBefore_mono {ε C1 C2 qcan τmin t₀ t₁ : ℝ} (h : t₀ ≤ t₁)
    (hG : G.CanonicalBefore ε C1 C2 qcan τmin t₁) : G.CanonicalBefore ε C1 C2 qcan τmin t₀ :=
  fun y t ht hR hτ => hG y t ⟨ht.1, ht.2.trans_le h⟩ hR hτ

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.derivativeBoundBefore_mono {Ctime : ℝ≥0} {qcan t₀ t₁ : ℝ} (h : t₀ ≤ t₁)
    (hG : G.DerivativeBoundBefore Ctime qcan t₁) : G.DerivativeBoundBefore Ctime qcan t₀ :=
  fun y t ht hR => hG y t ⟨ht.1, ht.2.trans_le h⟩ hR

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.gradientBoundBefore_mono {Cgrad : ℝ≥0} {qcan t₀ t₁ : ℝ} (h : t₀ ≤ t₁)
    (hG : G.GradientBoundBefore Cgrad qcan t₁) : G.GradientBoundBefore Cgrad qcan t₀ :=
  fun y t ht hR => hG y t ⟨ht.1, ht.2.trans_le h⟩ hR

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.spatiallyCanonicalBefore_mono {ε C1 C2 qcan t₀ t₁ : ℝ} (h : t₀ ≤ t₁)
    (hG : G.SpatiallyCanonicalBefore ε C1 C2 qcan t₁) :
    G.SpatiallyCanonicalBefore ε C1 C2 qcan t₀ :=
  fun y t ht hR => hG y t ⟨ht.1, ht.2.trans_le h⟩ hR

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.canonicalBefore_start (ε C1 C2 qcan τmin : ℝ) :
    G.CanonicalBefore ε C1 C2 qcan τmin a :=
  fun _ _ ht _ _ => absurd ht.1 (not_lt.mpr ht.2.le)

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.derivativeBoundBefore_start (Ctime : ℝ≥0) (qcan : ℝ) :
    G.DerivativeBoundBefore Ctime qcan a :=
  fun _ _ ht _ => absurd ht.1 (not_lt.mpr ht.2.le)

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.gradientBoundBefore_start (Cgrad : ℝ≥0) (qcan : ℝ) :
    G.GradientBoundBefore Cgrad qcan a :=
  fun _ _ ht _ => absurd ht.1 (not_lt.mpr ht.2.le)

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.spatiallyCanonicalBefore_start (ε C1 C2 qcan : ℝ) :
    G.SpatiallyCanonicalBefore ε C1 C2 qcan a :=
  fun _ _ ht _ => absurd ht.1 (not_lt.mpr ht.2.le)

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.canonicalBefore_end_of_continuation {ε C1 C2 qcan τmin : ℝ} {Ctime Cgrad : ℝ≥0}
    (N : ℝ → Prop)
    (hN : ∀ t₀ ∈ Ioo a s, G.CanonicalBefore ε C1 C2 qcan τmin t₀ →
      G.DerivativeBoundBefore Ctime qcan t₀ → G.GradientBoundBefore Cgrad qcan t₀ → N t₀)
    (hNa : N a)
    (hcont : ∀ t₀ ∈ Ico a s, G.CanonicalBefore ε C1 C2 qcan τmin t₀ →
      G.DerivativeBoundBefore Ctime qcan t₀ → G.GradientBoundBefore Cgrad qcan t₀ → N t₀ →
      ∃ η : ℝ, 0 < η ∧ G.DerivativeBoundOn Ctime qcan t₀ η ∧ G.GradientBoundOn Cgrad qcan t₀ η ∧
        G.CanonicalOn ε C1 C2 qcan τmin t₀ η) :
    G.CanonicalBefore ε C1 C2 qcan τmin s ∧ G.DerivativeBoundBefore Ctime qcan s ∧
      G.GradientBoundBefore Cgrad qcan s := by
  let P : ℝ → Prop := fun t =>
    G.CanonicalBefore ε C1 C2 qcan τmin t ∧
      G.DerivativeBoundBefore Ctime qcan t ∧ G.GradientBoundBefore Cgrad qcan t
  let N' : ℝ → Prop := fun t => if t = a then N a else N t
  have hmono : ∀ ⦃t u⦄, a ≤ t → t ≤ u → P u → P t := by
    intro t u hat htu hu
    exact ⟨G.canonicalBefore_mono htu hu.1,
      G.derivativeBoundBefore_mono htu hu.2.1,
      G.gradientBoundBefore_mono htu hu.2.2⟩
  have hN' : ∀ t, a ≤ t → t < s → P t → N' t := by
    intro t hat hts ht
    by_cases h : t = a
    · simp [N', h, hNa]
    · have hat' : a < t := lt_of_le_of_ne hat (Ne.symm h)
      have hNt := hN t ⟨hat', hts⟩ ht.1 ht.2.1 ht.2.2
      simp [N', h, hNt]
  have hlimit : ∀ T, a ≤ T → T ≤ s → (∀ t, a ≤ t → t < T → P t) → P T := by
    intro T haT hTs hbefore
    refine ⟨?_, ?_, ?_⟩
    · intro y t ht hR hτ
      obtain ⟨u, htu, huT⟩ := exists_between ht.2
      exact (hbefore u (ht.1.le.trans htu.le) huT).1 y t ⟨ht.1, htu⟩ hR hτ
    · intro y t ht hR
      obtain ⟨u, htu, huT⟩ := exists_between ht.2
      exact (hbefore u (ht.1.le.trans htu.le) huT).2.1 y t ⟨ht.1, htu⟩ hR
    · intro y t ht hR
      obtain ⟨u, htu, huT⟩ := exists_between ht.2
      exact (hbefore u (ht.1.le.trans htu.le) huT).2.2 y t ⟨ht.1, htu⟩ hR
  have hstep : ∀ t, a ≤ t → t < s → P t → N' t →
      ∃ u, t < u ∧ u ≤ s ∧ P u := by
    intro t hat hts ht hNt
    have hNt' : N t := by
      by_cases h : t = a
      · subst t
        exact hNa
      · simpa [N', h] using hNt
    obtain ⟨η, hη, hder, hgrad, hcan⟩ :=
      hcont t ⟨hat, hts⟩ ht.1 ht.2.1 ht.2.2 hNt'
    let u := min (t + η) s
    have htu : t < u := lt_min (by linarith) hts
    have hus : u ≤ s := min_le_right _ _
    refine ⟨u, htu, hus, ?_, ?_, ?_⟩
    · intro y v hv hR hτ
      by_cases hvt : v < t
      · exact ht.1 y v ⟨hv.1, hvt⟩ hR hτ
      · exact hcan y v hv.1 (le_of_not_gt hvt)
          (lt_of_lt_of_le hv.2 (min_le_left _ _))
          (lt_of_lt_of_le hv.2 (min_le_right _ _)) hR hτ
    · intro y v hv hR
      by_cases hvt : v < t
      · exact ht.2.1 y v ⟨hv.1, hvt⟩ hR
      · exact hder y v hv.1 (le_of_not_gt hvt)
          (lt_of_lt_of_le hv.2 (min_le_left _ _))
          (lt_of_lt_of_le hv.2 (min_le_right _ _)) hR
    · intro y v hv hR
      by_cases hvt : v < t
      · exact ht.2.2 y v ⟨hv.1, hvt⟩ hR
      · exact hgrad y v hv.1 (le_of_not_gt hvt)
          (lt_of_lt_of_le hv.2 (min_le_left _ _))
          (lt_of_lt_of_le hv.2 (min_le_right _ _)) hR
  have hPa : P a :=
    ⟨G.canonicalBefore_start ε C1 C2 qcan τmin,
      G.derivativeBoundBefore_start Ctime qcan,
      G.gradientBoundBefore_start Cgrad qcan⟩
  exact DifferentialGeometry.Analysis.property_at_endpoint_of_local_step G.lt.le
    hmono hPa hN' hlimit hstep

end OrientedThreeStage.IncomingSlab

namespace RetainedCoreHistory

variable {P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (H : RetainedCoreHistory.{u})

def InCutoffClass (g₀ : P₀.Metric) (B : ℝ) (p₀ : CutoffParameters) (δbound ρbound : ℝ) : Prop :=
  Nonempty (InitialIdentification P₀ g₀ H.toHistory) ∧
    H.time (Fin.last H.eventCount) = H.horizon ∧ H.horizon < B ∧
    H.hasCanonicalCutoffRecords p₀ δbound ρbound ∧ p₀.recenterConstant * δbound ≤ 1 / 2

def IsContinuationSlab (B : ℝ) (k : Fin (H.eventCount + 1)) {s : ℝ}
    (G : (H.stage k).IncomingSlab (H.time k) s) : Prop :=
  s ≤ B ∧ G.flow.metric (H.time k) = H.initialMetric k

def NoncollapsedBefore (κ ρ t₀ : ℝ) : Prop :=
  ∀ (t : Icc (0 : ℝ) H.toHistory.horizon) (p : (H.toHistory.stageAt t).Carrier) (r : ℝ),
    (t : ℝ) ≤ t₀ → r ≤ ρ → H.toHistory.isParabolicallyRmControlledBall t p r →
    ENNReal.ofReal κ * ENNReal.ofReal r ^ 3 ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.toHistory.stageAt t).Carrier
        (H.toHistory.stageMetric (H.toHistory.activeStage t) t)
        (riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t) p r)

theorem noncollapsedBefore_mono {κ ρ t₀ t₁ : ℝ} (h : t₀ ≤ t₁)
    (hH : H.NoncollapsedBefore κ ρ t₁) : H.NoncollapsedBefore κ ρ t₀ :=
  fun t p r ht hr hball => hH t p r (ht.trans h) hr hball

theorem noncollapsedBefore_zero (κ ρ : ℝ) : H.NoncollapsedBefore κ ρ 0 := by
  intro t p r ht _ hball
  exfalso
  have hr := hball.1
  have hsq := hball.radius_sq_le_time
  have h0 : (0 : ℝ) ≤ (t : ℝ) := t.property.1
  have ht0 : (t : ℝ) = 0 := le_antisymm ht h0
  rw [ht0] at hsq
  exact absurd hsq (not_le.mpr (pow_pos hr 2))

def TerminalNoncollapsedBefore (hend : H.time (Fin.last H.eventCount) = H.horizon) {s : ℝ}
    (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
    (hG : G.flow.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) (κ ρ t₀ : ℝ) : Prop :=
  ∀ (T : ℝ) (hT : H.time (Fin.last H.eventCount) < T) (hTs : T < s), T ≤ t₀ →
    (H.extendHorizon T (hend ▸ hT.le) (G.closedPrefix T hT hTs) hG).NoncollapsedBefore κ ρ T

theorem terminalNoncollapsedBefore_start (hend : H.time (Fin.last H.eventCount) = H.horizon)
    {s : ℝ}
    (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
    (hG : G.flow.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) (κ ρ : ℝ) :
    H.TerminalNoncollapsedBefore hend G hG κ ρ (H.time (Fin.last H.eventCount)) :=
  fun _ hT _ hTle => absurd (hT.trans_le hTle) (lt_irrefl _)

def EventSlabsPinched (phi : ℝ → ℝ) : Prop :=
  ∀ j : Fin H.eventCount,
    Perelman.PhiAlmostNonnegative (H.toHistory.event j).incoming.flow
      (Ico (H.time j.castSucc) (H.time j.succ)) phi

def EventSlabsCanonical (ε C1 C2 qcan τmin : ℝ) (k : Fin (H.eventCount + 1)) : Prop :=
  ∀ j : Fin H.eventCount, j.castSucc < k →
    (H.toHistory.event j).incoming.CanonicalBefore ε C1 C2 qcan τmin (H.time j.succ)

def EventSlabsDerivative (Ctime : ℝ≥0) (qcan : ℝ) (k : Fin (H.eventCount + 1)) : Prop :=
  ∀ j : Fin H.eventCount, j.castSucc < k →
    (H.toHistory.event j).incoming.DerivativeBoundBefore Ctime qcan (H.time j.succ)

def EventSlabsGradient (Cgrad : ℝ≥0) (qcan : ℝ) (k : Fin (H.eventCount + 1)) : Prop :=
  ∀ j : Fin H.eventCount, j.castSucc < k →
    (H.toHistory.event j).incoming.GradientBoundBefore Cgrad qcan (H.time j.succ)

def EventSlabsSpatiallyCanonical (ε C1 C2 qcan : ℝ) (k : Fin (H.eventCount + 1)) : Prop :=
  ∀ j : Fin H.eventCount, j.castSucc < k →
    (H.toHistory.event j).incoming.SpatiallyCanonicalBefore ε C1 C2 qcan (H.time j.succ)

theorem isContinuationSlab_event {B : ℝ} (hB : H.horizon < B) (j : Fin H.eventCount) :
    H.IsContinuationSlab B j.castSucc (H.toHistory.event j).incoming := by
  refine And.intro ?_ (H.event_initial j)
  exact (show H.time j.succ < B from
    lt_of_le_of_lt (H.time_strictMono.monotone (Fin.le_last j.succ))
      (H.time_le_horizon.trans_lt hB)).le

end RetainedCoreHistory

def PinchingThroughSurgery (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric) : Prop :=
  ∀ B : ℝ, 0 < B →
  ∃ (phi : ℝ → ℝ) (δmax ρmax εcap : ℝ),
    DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi ∧ 0 < δmax ∧ 0 < ρmax ∧ 0 < εcap ∧
    ∀ (p₀ : CutoffParameters) (δbound ρbound : ℝ),
      p₀.modelAccuracy ≤ εcap → δbound ≤ δmax → ρbound ≤ ρmax →
    ∀ H : RetainedCoreHistory.{u}, H.InCutoffClass (P₀ := P₀) g₀ B p₀ δbound ρbound →
    ∀ (k : Fin (H.eventCount + 1)) (s : ℝ) (G : (H.stage k).IncomingSlab (H.time k) s),
      H.IsContinuationSlab B k G →
      Perelman.PhiAlmostNonnegative G.flow (Ico (H.time k) s) phi

def NoncollapsingThroughSurgery (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric) : Prop :=
  ∀ (B ε C1 C2 C1s C2s τmin : ℝ) (Ctime Cgrad : ℝ≥0) (phi : ℝ → ℝ),
    0 < B → 0 < ε → ε < 1 / 11 → 1 ≤ C1 → 1 ≤ C2 → 1 ≤ C1s → 1 ≤ C2s → 0 < τmin →
    DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi →
  ∃ κ : ℝ, 0 < κ ∧
  ∀ qcan qs : ℝ, 0 < qcan → qcan ≤ qs →
  ∃ (δmax ρmax εcap Dcap : ℝ) (mcap : ℕ), 0 < δmax ∧ 0 < ρmax ∧ 0 < εcap ∧ 0 < Dcap ∧
    ∀ (p₀ : CutoffParameters) (δbound ρbound : ℝ),
      p₀.modelAccuracy ≤ εcap → Dcap ≤ p₀.modelRadius → mcap ≤ p₀.modelOrder →
      δbound ≤ δmax → ρbound ≤ ρmax →
    ∀ (H : RetainedCoreHistory.{u}) (hH : H.InCutoffClass (P₀ := P₀) g₀ B p₀ δbound ρbound),
      H.EventSlabsPinched phi →
      (∀ j : Fin H.eventCount,
        H.EventSlabsCanonical ε C1 C2 qcan τmin j.castSucc →
        H.EventSlabsDerivative Ctime qcan j.castSucc →
        H.EventSlabsGradient Cgrad qcan j.castSucc →
        H.EventSlabsSpatiallyCanonical ε C1s C2s qs j.castSucc →
        ∀ t₀ : ℝ, t₀ ∈ Ioc (H.time j.castSucc) (H.time j.succ) →
          (H.toHistory.event j).incoming.CanonicalBefore ε C1 C2 qcan τmin t₀ →
          (H.toHistory.event j).incoming.DerivativeBoundBefore Ctime qcan t₀ →
          (H.toHistory.event j).incoming.GradientBoundBefore Cgrad qcan t₀ →
          (H.toHistory.event j).incoming.SpatiallyCanonicalBefore ε C1s C2s qs t₀ →
          H.NoncollapsedBefore κ ε t₀) ∧
      ∀ (s : ℝ)
        (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
        (hG : H.IsContinuationSlab B (Fin.last H.eventCount) G),
        Perelman.PhiAlmostNonnegative G.flow (Ico (H.time (Fin.last H.eventCount)) s) phi →
        H.EventSlabsCanonical ε C1 C2 qcan τmin (Fin.last H.eventCount) →
        H.EventSlabsDerivative Ctime qcan (Fin.last H.eventCount) →
        H.EventSlabsGradient Cgrad qcan (Fin.last H.eventCount) →
        H.EventSlabsSpatiallyCanonical ε C1s C2s qs (Fin.last H.eventCount) →
        ∀ t₀ : ℝ, t₀ ∈ Ioo (H.time (Fin.last H.eventCount)) s →
          G.CanonicalBefore ε C1 C2 qcan τmin t₀ → G.DerivativeBoundBefore Ctime qcan t₀ →
          G.GradientBoundBefore Cgrad qcan t₀ → G.SpatiallyCanonicalBefore ε C1s C2s qs t₀ →
          H.TerminalNoncollapsedBefore hH.2.1 G hG.2 κ ε t₀

def CanonicalNeighborhoodContinuation (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric) : Prop :=
  ∃ εbar : ℝ, 0 < εbar ∧
  ∀ (B ε : ℝ), 0 < B → 0 < ε → ε < 1 / 11 → ε ≤ εbar →
  ∃ (C1 C2 τmin : ℝ) (Ctime Cgrad : ℝ≥0), 1 ≤ C1 ∧ 1 ≤ C2 ∧ 0 < τmin ∧
  ∀ (C1s C2s Cs : ℝ), 1 ≤ C1s → 1 ≤ C2s → 1 ≤ Cs →
  ∀ (κ : ℝ) (phi : ℝ → ℝ), 0 < κ → DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi →
  ∀ qfloor : ℝ,
  ∃ (qcan δmax ρmax εcap Dcap : ℝ) (mcap : ℕ),
    qfloor ≤ qcan ∧ 0 < qcan ∧ 0 < δmax ∧ 0 < ρmax ∧ 0 < εcap ∧ 0 < Dcap ∧
  ∀ qs : ℝ, qcan ≤ qs → qs ≤ Cs * qcan →
    ∀ (p₀ : CutoffParameters) (δbound ρbound : ℝ),
      p₀.modelAccuracy ≤ εcap → Dcap ≤ p₀.modelRadius → mcap ≤ p₀.modelOrder →
      δbound ≤ δmax → ρbound ≤ ρmax →
    ∀ (H : RetainedCoreHistory.{u}) (hH : H.InCutoffClass (P₀ := P₀) g₀ B p₀ δbound ρbound),
      H.EventSlabsPinched phi →
      (∀ j : Fin H.eventCount,
        H.EventSlabsCanonical ε C1 C2 qcan τmin j.castSucc →
        H.EventSlabsDerivative Ctime qcan j.castSucc →
        H.EventSlabsGradient Cgrad qcan j.castSucc →
        H.EventSlabsSpatiallyCanonical ε C1s C2s qs j.castSucc →
        ∀ t₀ : ℝ, t₀ ∈ Ico (H.time j.castSucc) (H.time j.succ) →
          (H.toHistory.event j).incoming.CanonicalBefore ε C1 C2 qcan τmin t₀ →
          (H.toHistory.event j).incoming.DerivativeBoundBefore Ctime qcan t₀ →
          (H.toHistory.event j).incoming.GradientBoundBefore Cgrad qcan t₀ →
          (H.toHistory.event j).incoming.SpatiallyCanonicalBefore ε C1s C2s qs t₀ →
          H.NoncollapsedBefore κ ε t₀ →
          ∃ η : ℝ, 0 < η ∧
            (H.toHistory.event j).incoming.DerivativeBoundOn Ctime qcan t₀ η ∧
            (H.toHistory.event j).incoming.GradientBoundOn Cgrad qcan t₀ η ∧
            (H.toHistory.event j).incoming.CanonicalOn ε C1 C2 qcan τmin t₀ η) ∧
      ∀ (s : ℝ)
        (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
        (hG : H.IsContinuationSlab B (Fin.last H.eventCount) G),
        Perelman.PhiAlmostNonnegative G.flow (Ico (H.time (Fin.last H.eventCount)) s) phi →
        H.EventSlabsCanonical ε C1 C2 qcan τmin (Fin.last H.eventCount) →
        H.EventSlabsDerivative Ctime qcan (Fin.last H.eventCount) →
        H.EventSlabsGradient Cgrad qcan (Fin.last H.eventCount) →
        H.EventSlabsSpatiallyCanonical ε C1s C2s qs (Fin.last H.eventCount) →
        H.NoncollapsedBefore κ ε (H.time (Fin.last H.eventCount)) →
        ∀ t₀ : ℝ, t₀ ∈ Ico (H.time (Fin.last H.eventCount)) s →
          G.CanonicalBefore ε C1 C2 qcan τmin t₀ → G.DerivativeBoundBefore Ctime qcan t₀ →
          G.GradientBoundBefore Cgrad qcan t₀ → G.SpatiallyCanonicalBefore ε C1s C2s qs t₀ →
          H.TerminalNoncollapsedBefore hH.2.1 G hG.2 κ ε t₀ →
          ∃ η : ℝ, 0 < η ∧ G.DerivativeBoundOn Ctime qcan t₀ η ∧
            G.GradientBoundOn Cgrad qcan t₀ η ∧ G.CanonicalOn ε C1 C2 qcan τmin t₀ η

end DifferentialGeometry.RicciFlow.Surgery.Topology

end
set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s)

theorem exists_bad_point_with_good_above_double {Good : P.Carrier → ℝ → Prop} {q T η : ℝ}
    (hq : 0 ≤ q) (hT : a ≤ T)
    (hbad : ∃ (x : P.Carrier) (t : ℝ), T ≤ t ∧ t < T + η ∧ t < s ∧ q < G.flow.scalar t x ∧
      ¬ Good x t) :
    ∃ (x' : P.Carrier) (t' : ℝ), T ≤ t' ∧ t' < T + η ∧ t' < s ∧ q < G.flow.scalar t' x' ∧
      ¬ Good x' t' ∧
      ∀ (y : P.Carrier) (t : ℝ), T ≤ t → t ≤ t' →
        2 * G.flow.scalar t' x' ≤ G.flow.scalar t y → Good y t := by
  obtain ⟨x₀, t₀, hT₀, hη₀, hs₀, hq₀, hbad₀⟩ := hbad
  let B := (t₀ + min (T + η) s) / 2
  have ht₀B : t₀ < B := by
    have hmin : t₀ < min (T + η) s := lt_min hη₀ hs₀
    dsimp only [B]
    linarith
  have hBs : B < s := by
    have hmin : min (T + η) s ≤ s := min_le_right _ _
    dsimp only [B]
    linarith
  have hBη : B ≤ T + η := by
    have hmin : min (T + η) s ≤ T + η := min_le_left _ _
    dsimp only [B]
    linarith
  obtain ⟨K, hK⟩ := G.exists_forall_Icc_scalar_le hBs
  have hbound : ∀ t ∈ Icc T (T + (B - T)), ∀ x : P.Carrier, G.flow.scalar t x ≤ K := by
    intro t ht x
    exact hK t ⟨hT.trans ht.1, by linarith [ht.2]⟩ x
  obtain ⟨x', t', hTt', ht'B, hq', hbad', habove⟩ :=
    DifferentialGeometry.Analysis.Calculus.exists_maximal_bad_point_good_above_double
      (u := fun x t => G.flow.scalar t x) (Good := Good)
      (q := q) (T := T) (η := B - T) (K := K) hq hbound
      ⟨x₀, t₀, hT₀, by linarith [ht₀B], hq₀, hbad₀⟩
  refine ⟨x', t', hTt', ?_, ?_, hq', hbad', habove⟩
  · have h₁ : t' < B := by linarith [ht'B]
    linarith [hBη]
  · have h₁ : t' < B := by linarith [ht'B]
    linarith [hBs]


theorem exists_bad_point_scaled_elapsed_lt_with_good_above_double
    {Good : P.Carrier → ℝ → Prop} {q T β η : ℝ} (hq : 0 ≤ q) (hT : a ≤ T) (hTs : T < s)
    (hβ : 0 < β) (hη : 0 < η)
    (hbad : ∀ η' : ℝ, 0 < η' → ∃ (x : P.Carrier) (t : ℝ), T ≤ t ∧ t < T + η' ∧ t < s ∧
      q < G.flow.scalar t x ∧ ¬ Good x t) :
    ∃ (x' : P.Carrier) (t' : ℝ), T ≤ t' ∧ t' < T + η ∧ t' < s ∧ q < G.flow.scalar t' x' ∧
      ¬ Good x' t' ∧ G.flow.scalar t' x' * (t' - T) < β ∧
      ∀ (y : P.Carrier) (t : ℝ), T ≤ t → t ≤ t' →
        2 * G.flow.scalar t' x' ≤ G.flow.scalar t y → Good y t := by
  have hb : (T + s) / 2 < s := by linarith
  obtain ⟨K, hK⟩ := G.exists_forall_Icc_scalar_le hb
  have hK' : 0 < max K 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hη' : 0 < min η (min ((T + s) / 2 - T) (β / max K 1)) :=
    lt_min hη (lt_min (by linarith) (div_pos hβ hK'))
  obtain ⟨x', t', hTt', ht', hs', hq', hbad', habove⟩ :=
    G.exists_bad_point_with_good_above_double hq hT (hbad _ hη')
  have h1 := min_le_left η (min ((T + s) / 2 - T) (β / max K 1))
  have h2 := min_le_right η (min ((T + s) / 2 - T) (β / max K 1))
  have h3 := min_le_left ((T + s) / 2 - T) (β / max K 1)
  have h4 := min_le_right ((T + s) / 2 - T) (β / max K 1)
  have hR : G.flow.scalar t' x' ≤ max K 1 :=
    (hK t' ⟨hT.trans hTt', by linarith⟩ x').trans (le_max_left _ _)
  refine ⟨x', t', hTt', by linarith, hs', hq', hbad', ?_, habove⟩
  calc G.flow.scalar t' x' * (t' - T) ≤ max K 1 * (t' - T) :=
        mul_le_mul_of_nonneg_right hR (sub_nonneg.2 hTt')
    _ < max K 1 * (β / max K 1) := mul_lt_mul_of_pos_left (by linarith) hK'
    _ = β := mul_div_cancel₀ β hK'.ne'

theorem exists_noncanonical_point_scaled_elapsed_lt {ε C1 C2 q T β η : ℝ} (hq : 0 ≤ q)
    (hT : a ≤ T) (hTs : T < s) (hβ : 0 < β) (hη : 0 < η)
    (hbad : ∀ η' : ℝ, 0 < η' → ∃ (x : P.Carrier) (t : ℝ), T ≤ t ∧ t < T + η' ∧ t < s ∧
      q < G.flow.scalar t x ∧ ¬ ∃ W : CanonicalWitness G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) ε C1 C2 x t,
        W.capTubeHasNeckChart ε) :
    ∃ (x' : P.Carrier) (t' : ℝ), T ≤ t' ∧ t' < T + η ∧ t' < s ∧ q < G.flow.scalar t' x' ∧
      (¬ ∃ W : CanonicalWitness G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) ε C1 C2 x' t', W.capTubeHasNeckChart ε) ∧
      G.flow.scalar t' x' * (t' - T) < β ∧
      ∀ (y : P.Carrier) (t : ℝ), T ≤ t → t ≤ t' →
        2 * G.flow.scalar t' x' ≤ G.flow.scalar t y →
          ∃ W : CanonicalWitness G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) ε C1 C2 y t, W.capTubeHasNeckChart ε :=
  G.exists_bad_point_scaled_elapsed_lt_with_good_above_double
    (Good := fun x t => ∃ W : CanonicalWitness G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) ε C1 C2 x t, W.capTubeHasNeckChart ε)
    hq hT hTs hβ hη hbad

theorem exists_aged_noncanonical_point_scaled_elapsed_lt {ε C1 C2 q τmin T β η : ℝ}
    (hq : 0 ≤ q) (hT : a ≤ T) (hTs : T < s) (hβ : 0 < β) (hη : 0 < η)
    (hbad : ∀ η' : ℝ, 0 < η' → ∃ (x : P.Carrier) (t : ℝ), T ≤ t ∧ t < T + η' ∧ t < s ∧
      q < G.flow.scalar t x ∧ τmin ≤ G.flow.scalar t x * (t - a) ∧
      ¬ ∃ W : CanonicalWitness G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) ε C1 C2 x t, W.capTubeHasNeckChart ε) :
    ∃ (x' : P.Carrier) (t' : ℝ), T ≤ t' ∧ t' < T + η ∧ t' < s ∧ q < G.flow.scalar t' x' ∧
      τmin ≤ G.flow.scalar t' x' * (t' - a) ∧
      (¬ ∃ W : CanonicalWitness G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) ε C1 C2 x' t', W.capTubeHasNeckChart ε) ∧
      G.flow.scalar t' x' * (t' - T) < β ∧
      ∀ (y : P.Carrier) (t : ℝ), T ≤ t → t ≤ t' →
        2 * G.flow.scalar t' x' ≤ G.flow.scalar t y → τmin ≤ G.flow.scalar t y * (t - a) →
          ∃ W : CanonicalWitness G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) ε C1 C2 y t, W.capTubeHasNeckChart ε := by
  obtain ⟨x', t', hTt', ht', hs', hq', hbad', hβ', habove⟩ :=
    G.exists_bad_point_scaled_elapsed_lt_with_good_above_double
      (Good := fun x t => τmin ≤ G.flow.scalar t x * (t - a) →
        ∃ W : CanonicalWitness G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) ε C1 C2 x t, W.capTubeHasNeckChart ε)
      hq hT hTs hβ hη (fun η' hη' => by
        obtain ⟨x, t, h1, h2, h3, h4, h5, h6⟩ := hbad η' hη'
        exact ⟨x, t, h1, h2, h3, h4, fun h => h6 (h h5)⟩)
  have hage : τmin ≤ G.flow.scalar t' x' * (t' - a) := by
    by_contra h
    exact hbad' fun h' => absurd h' h
  exact ⟨x', t', hTt', ht', hs', hq', hage, fun h => hbad' fun _ => h, hβ', habove⟩

theorem exists_uniform_canonicalOn_of_parabolically_noncollapsed {eps : ℝ} (heps : 0 < eps)
    (hsmall : eps < 1 / 11) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ kappa : ℝ, 0 < kappa → ∀ rho : ℝ, 0 < rho → ∀ Phi : ℝ → ℝ,
        DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
        ∃ Q₀ theta : ℝ, 0 < Q₀ ∧ 0 < theta ∧
          ∀ (P : OrientedThreeStage.{u}) (a s : ℝ) (G : P.IncomingSlab a s)
            (qcan τmin t₀ η : ℝ), Q₀ ≤ qcan →
            RicciFlow.Perelman.PhiAlmostNonnegative G.flow (Ico a s) Phi →
            (∀ (τ : (Analysis.TimeInterval.RealTimeInterval.closedOpen a s G.lt).FlowTime)
              (B : RicciFlow.Noncollapsing.FlowMetricBall G.flow τ), (τ : ℝ) < t₀ + η → B.radius ≤ rho →
                B.IsParabolicallyRmControlled → B.IsKappaNoncollapsed kappa) →
            (∀ (x : P.Carrier) (t : ℝ), t₀ ≤ t → t < t₀ + η → t < s →
              qcan < G.flow.scalar t x → τmin ≤ G.flow.scalar t x * (t - a) →
                a ≤ t - theta / G.flow.scalar t x) →
            G.CanonicalOn eps C C qcan τmin t₀ η := by
  obtain ⟨C, hC, -, hU⟩ :=
    exists_uniform_canonical_threshold_of_parabolically_noncollapsed.{u} heps hsmall
  refine ⟨C, hC, fun kappa hk rho hr Phi hPhi => ?_⟩
  obtain ⟨Q₀, theta, hQ, hθ, h⟩ := hU kappa hk rho hr Phi hPhi
  refine ⟨Q₀, theta, hQ, hθ, fun P a s G qcan τmin t₀ η hq hpinch hnc hwin => ?_⟩
  intro y t _ ht₀ htη hts hR hage
  have hw := hwin y t ht₀ htη hts hR hage
  exact h P a s G y t hts (hq.trans hR.le) hw
    (fun v hv z => hpinch v ⟨hw.trans hv.1, hv.2.trans_lt hts⟩ z)
    (fun τ B _ h2 h3 h4 => hnc τ B (h2.trans_lt htη) h3 h4)

theorem exists_uniform_canonicalOn_of_parabolically_noncollapsed_of_le_age {eps : ℝ}
    (heps : 0 < eps) (hsmall : eps < 1 / 11) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ kappa : ℝ, 0 < kappa → ∀ rho : ℝ, 0 < rho → ∀ Phi : ℝ → ℝ,
        DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
        ∃ Q₀ theta : ℝ, 0 < Q₀ ∧ 0 < theta ∧
          ∀ (P : OrientedThreeStage.{u}) (a s : ℝ) (G : P.IncomingSlab a s)
            (qcan τmin t₀ η : ℝ), Q₀ ≤ qcan → theta ≤ τmin →
            RicciFlow.Perelman.PhiAlmostNonnegative G.flow (Ico a s) Phi →
            (∀ (τ : (Analysis.TimeInterval.RealTimeInterval.closedOpen a s G.lt).FlowTime)
              (B : RicciFlow.Noncollapsing.FlowMetricBall G.flow τ), (τ : ℝ) < t₀ + η → B.radius ≤ rho →
                B.IsParabolicallyRmControlled → B.IsKappaNoncollapsed kappa) →
            G.CanonicalOn eps C C qcan τmin t₀ η := by
  obtain ⟨C, hC, hmain⟩ := exists_uniform_canonicalOn_of_parabolically_noncollapsed.{u} heps hsmall
  refine ⟨C, hC, fun kappa hk rho hr Phi hPhi => ?_⟩
  obtain ⟨Q₀, theta, hQ, hθ, h⟩ := hmain kappa hk rho hr Phi hPhi
  refine ⟨Q₀, theta, hQ, hθ, fun P a s G qcan τmin t₀ η hq hθτ hpinch hnc => ?_⟩
  refine h P a s G qcan τmin t₀ η hq hpinch hnc fun x t _ _ _ hR hage => ?_
  have hRpos : 0 < G.flow.scalar t x := hQ.trans_le (hq.trans hR.le)
  have h1 : theta / G.flow.scalar t x ≤ τmin / G.flow.scalar t x :=
    div_le_div_of_nonneg_right hθτ hRpos.le
  have h2 : τmin / G.flow.scalar t x ≤ t - a := by
    rw [div_le_iff₀ hRpos]
    linarith
  linarith

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
end
