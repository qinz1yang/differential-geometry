module

public import DifferentialGeometry.Analysis.Order.FinitePositive
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.NeckBandShift
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.SurgerySepWindow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.TransportedNonneg
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.NeckWideBand
public import DifferentialGeometry.Geometry.MinimalSurface.NeckExclusion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.WindowMetricExtension
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StageLift
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.IncomingSliceBandEstimates

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Manifold Filter
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

section SliceBandPost

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff _root_.Topology

section Cast

def castChart {A X : ThreeManifold.EventData.OrientedThreeStage.{u}} {Y : Type*} [TopologicalSpace Y] (h : X = A)
    (c : C(Y, A.Carrier)) : C(Y, X.Carrier) :=
  ⟨fun y => carrierHomeo h.symm (c y), (carrierHomeo h.symm).continuous.comp c.continuous⟩

def castHeight {A X : ThreeManifold.EventData.OrientedThreeStage.{u}} (h : X = A) (Z : A.Carrier → ℝ) :
    X.Carrier → ℝ :=
  fun x => Z (carrierHomeo h x)

theorem carrierHomeo_symm_cancel {A X : ThreeManifold.EventData.OrientedThreeStage.{u}} (h : X = A) (x : X.Carrier) :
    carrierHomeo h.symm (carrierHomeo h x) = x := by
  subst h
  rfl

theorem carrierHomeo_cancel {A X : ThreeManifold.EventData.OrientedThreeStage.{u}} (h : X = A) (a : A.Carrier) :
    carrierHomeo h (carrierHomeo h.symm a) = a := by
  subst h
  rfl

theorem inner_eq_of_heq_homeo {A X : ThreeManifold.EventData.OrientedThreeStage.{u}} (h : X = A) {gX : X.Metric}
    {gA : A.Metric} (hg : HEq gX gA) (p : X.Carrier) (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel p) :
    gX.inner p v w = gA.inner (carrierHomeo h p) v w := by
  subst h
  rw [eq_of_heq hg]
  rfl

private theorem scaleMetric_heq {A X : ThreeManifold.EventData.OrientedThreeStage.{u}} (h : X = A) {gX : X.Metric}
    {gA : A.Metric} (hg : HEq gX gA) (c : ℝ) (hc : 0 < c) :
    HEq (scaleMetric c hc gX) (scaleMetric c hc gA) := by
  subst h
  rw [eq_of_heq hg]

theorem band_transport {A X : ThreeManifold.EventData.OrientedThreeStage.{u}} (h : X = A) {gA : A.Metric}
    {gX : X.Metric} (hg : HEq gX gA) {δ a C : ℝ} {c : C(Neck.StaticCap.neckBuffer δ, A.Carrier)}
    {Z : A.Carrier → ℝ} (h1 : IsOpen (Set.range c))
    (h2 : ContMDiffOn DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) ∞ Z (Set.range c))
    (h3 : closure {p : A.Carrier | p ∈ Set.range c ∧ |Z p| < 20} ⊆ Set.range c)
    (h4 : ∀ p ∈ Set.range c, |Z p| < 20 → a ≤ metricScalarAt gA p)
    (h5 : ∀ p ∈ Set.range c, |Z p| < 20 → ∀ w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel p,
      (show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) Z p w) ^ 2 ≤ C * gA.inner p w w) :
    IsOpen (Set.range (castChart h c)) ∧
      ContMDiffOn DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) ∞ (castHeight h Z) (Set.range (castChart h c)) ∧
      closure {p : X.Carrier | p ∈ Set.range (castChart h c) ∧
          |castHeight h Z p| < 20} ⊆ Set.range (castChart h c) ∧
      (∀ p ∈ Set.range (castChart h c), |castHeight h Z p| < 20 →
        a ≤ metricScalarAt gX p) ∧
      (∀ p ∈ Set.range (castChart h c), |castHeight h Z p| < 20 →
        ∀ w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel p,
          (show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) (castHeight h Z) p w) ^ 2 ≤
            C * gX.inner p w w) := by
  subst h
  rw [eq_of_heq hg]
  exact ⟨h1, h2, h3, h4, h5⟩

end Cast

section Stage

variable {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (n : ℕ)

theorem activeStage_eq_castSucc (H : EventData.ObservedHistory.{u}) (i : Fin H.eventCount) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) H.horizon) (h0 : H.time i.castSucc ≤ s) (h1 : s < H.time i.succ) :
    H.activeStage ⟨s, hs⟩ = i.castSucc := by
  refine H.activeStage_eq_of_maximal ⟨s, hs⟩ i.castSucc h0 (fun k hk => ?_)
  by_contra hlt
  have hsk : i.succ ≤ k := Fin.castSucc_lt_iff_succ_le.mp (not_le.mp hlt)
  exact absurd (lt_of_lt_of_le h1 ((H.time_strictMono.monotone hsk).trans hk)) (lt_irrefl _)

theorem postStage_eq_castSucc (i : Fin (F.tower.history n).toHistory.eventCount) {s : ℝ}
    (h0 : (F.tower.history n).toHistory.time i.castSucc ≤ s)
    (h1 : s < (F.tower.history n).toHistory.time i.succ) :
    postStage F.observation s = (F.tower.history n).toHistory.stage i.castSucc := by
  have hs : s ∈ Icc (0 : ℝ) (F.tower.history n).toHistory.horizon :=
    ⟨(EventData.ObservedHistory.time_nonneg _ _).trans h0,
      (h1.trans_le (EventData.ObservedHistory.time_le_horizon_at _ _)).le⟩
  refine (postStage_eq_stageAt_tower F n ⟨s, hs⟩).trans ?_
  exact congrArg (F.tower.history n).toHistory.stage
    (activeStage_eq_castSucc _ i hs h0 h1)

theorem postMetric_heq_event_incoming_flow (i : Fin (F.tower.history n).toHistory.eventCount) {s : ℝ}
    (h0 : (F.tower.history n).toHistory.time i.castSucc ≤ s)
    (h1 : s < (F.tower.history n).toHistory.time i.succ) :
    HEq (postMetric F.observation s)
      (((F.tower.history n).toHistory.event i).incoming.flow.metric s) := by
  have hs : s ∈ Icc (0 : ℝ) (F.tower.history n).toHistory.horizon :=
    ⟨(EventData.ObservedHistory.time_nonneg _ _).trans h0,
      (h1.trans_le (EventData.ObservedHistory.time_le_horizon_at _ _)).le⟩
  refine (postMetric_heq_stageMetric_tower F n ⟨s, hs⟩).trans ?_
  have hact := activeStage_eq_castSucc (F.tower.history n).toHistory i hs h0 h1
  have key : ∀ j j' : Fin ((F.tower.history n).toHistory.eventCount + 1), j = j' →
      HEq ((F.tower.history n).toHistory.stageMetric j s)
        ((F.tower.history n).toHistory.stageMetric j' s) := by
    intro j j' hjj
    subst hjj
    exact HEq.rfl
  refine (key _ _ hact).trans ?_
  simp only [EventData.ObservedHistory.stageMetric, Fin.lastCases_castSucc]
  exact HEq.rfl

end Stage

section Band

variable {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (n : ℕ)
  {i : Fin (F.tower.history n).toHistory.eventCount} {δ : ℝ} {k : ℕ}
  {neck : Neck.StaticCap.NormalizedNeck ((F.tower.history n).toHistory.event i).terminal.metric δ k} {r : ℝ}
  (B : IncomingBackwardNeck (F.tower.history n).toHistory i neck r)

def postSliceChart {s : ℝ} (h0 : (F.tower.history n).toHistory.time i.castSucc ≤ s)
    (h1 : s < (F.tower.history n).toHistory.time i.succ) :
    C(Neck.StaticCap.neckBuffer δ, (postStage F.observation s).Carrier) :=
  castChart (postStage_eq_castSucc F n i h0 h1) B.sliceChart

def postSliceHeight {s : ℝ} (h0 : (F.tower.history n).toHistory.time i.castSucc ≤ s)
    (h1 : s < (F.tower.history n).toHistory.time i.succ) :
    (postStage F.observation s).Carrier → ℝ :=
  castHeight (postStage_eq_castSucc F n i h0 h1) B.sliceHeight

def postSliceMetric (s : ℝ) :
    SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (postStage F.observation s).Carrier :=
  scaleMetric (r ^ 2)⁻¹ (inv_pos.mpr (pow_pos B.radius_pos 2)) (postMetric F.observation s)

theorem postSliceMetric_heq {s : ℝ} (h0 : (F.tower.history n).toHistory.time i.castSucc ≤ s)
    (h1 : s < (F.tower.history n).toHistory.time i.succ) :
    HEq (postSliceMetric F n B s) (B.sliceMetric s) :=
  scaleMetric_heq (postStage_eq_castSucc F n i h0 h1) (postMetric_heq_event_incoming_flow F n i h0 h1)
    _ _

theorem range_postSliceChart {s : ℝ}
    (h0 : (F.tower.history n).toHistory.time i.castSucc ≤ s)
    (h1 : s < (F.tower.history n).toHistory.time i.succ) :
    Set.range (postSliceChart F n B h0 h1) =
      carrierHomeo (postStage_eq_castSucc F n i h0 h1) ⁻¹' Set.range B.sliceChart := by
  ext p
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, (carrierHomeo_cancel _ _).symm⟩
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    change carrierHomeo (postStage_eq_castSucc F n i h0 h1).symm (B.sliceChart y) = p
    rw [hy]
    exact carrierHomeo_symm_cancel _ _

theorem postSliceHeight_apply {s : ℝ} (h0 : (F.tower.history n).toHistory.time i.castSucc ≤ s)
    (h1 : s < (F.tower.history n).toHistory.time i.succ)
    (p : (postStage F.observation s).Carrier) :
    postSliceHeight F n B h0 h1 p =
      B.sliceHeight (carrierHomeo (postStage_eq_castSucc F n i h0 h1) p) := rfl

theorem postSliceMetric_inner (s : ℝ) (p : (postStage F.observation s).Carrier)
    (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel p) :
    (postSliceMetric F n B s).inner p v w =
      (r ^ 2)⁻¹ * (postMetric F.observation s).inner p v w :=
  scaleMetric_inner _ _ _ _ _ _

theorem postSliceMetric_inner_eq {s : ℝ}
    (h0 : (F.tower.history n).toHistory.time i.castSucc ≤ s)
    (h1 : s < (F.tower.history n).toHistory.time i.succ) (p : (postStage F.observation s).Carrier)
    (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel p) :
    (postSliceMetric F n B s).inner p v w =
      (B.sliceMetric s).inner (carrierHomeo (postStage_eq_castSucc F n i h0 h1) p)
        v w :=
  inner_eq_of_heq_homeo (postStage_eq_castSucc F n i h0 h1)
    (postSliceMetric_heq F n B h0 h1) p v w

theorem slice_band_estimates_post (hk : 2 ≤ k) (hδ : δ ≤ 1 / 40000) :
    ∃ d : ℝ, 0 < d ∧ ∀ (s : ℝ) (h0 : (F.tower.history n).toHistory.time i.castSucc ≤ s),
      (F.tower.history n).toHistory.time i.succ - d ≤ s →
      ∀ h1 : s < (F.tower.history n).toHistory.time i.succ,
      IsOpen (Set.range (postSliceChart F n B h0 h1)) ∧
      ContMDiffOn DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) ∞ (postSliceHeight F n B h0 h1)
        (Set.range (postSliceChart F n B h0 h1)) ∧
      closure {p : (postStage F.observation s).Carrier |
          p ∈ Set.range (postSliceChart F n B h0 h1) ∧
            |postSliceHeight F n B h0 h1 p| < 20} ⊆
        Set.range (postSliceChart F n B h0 h1) ∧
      (∀ p ∈ Set.range (postSliceChart F n B h0 h1), |postSliceHeight F n B h0 h1 p| < 20 →
        3 / 5 ≤ metricScalarAt (postSliceMetric F n B s) p) ∧
      (∀ p ∈ Set.range (postSliceChart F n B h0 h1), |postSliceHeight F n B h0 h1 p| < 20 →
        ∀ w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel p,
          (show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) (postSliceHeight F n B h0 h1) p w) ^ 2 ≤
            2 * (postSliceMetric F n B s).inner p w w) := by
  obtain ⟨d, hd, h⟩ := B.slice_band_estimates hk hδ
  refine ⟨d, hd, fun s h0 hs1 h1 => ?_⟩
  obtain ⟨h1', h2', h3', h4', h5'⟩ := h s hs1 h1
  exact band_transport (postStage_eq_castSucc F n i h0 h1)
    (postSliceMetric_heq F n B h0 h1) h1' h2' h3' h4' h5'

theorem not_mem_middle_sphere_of_slice_post (hk : 2 ≤ k) (hδ : δ ≤ 1 / 40000) :
    ∃ d : ℝ, 0 < d ∧ ∀ (s : ℝ) (h0 : (F.tower.history n).toHistory.time i.castSucc ≤ s),
      (F.tower.history n).toHistory.time i.succ - d ≤ s →
      ∀ h1 : s < (F.tower.history n).toHistory.time i.succ,
      ∀ q : C(closedDisk, (postStage F.observation s).Carrier),
        DiskSmoothInterior (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) q →
        (∀ θ : loopCircle, diskTrace q θ ∉
          closure {p : (postStage F.observation s).Carrier |
            p ∈ Set.range (postSliceChart F n B h0 h1) ∧
              |postSliceHeight F n B h0 h1 p| < 20}) →
        (∀ (z₀ : ℂ) (ρ : ℝ), z₀ ∈ Metric.ball (0 : ℂ) 1 → 0 < ρ →
          IsCompact {z : ℂ | z ∈ Metric.ball (0 : ℂ) 1 ∧
            MinimalSurface.diskEDist (postSliceMetric F n B s) q z₀ z ≤ ENNReal.ofReal ρ} →
          (∃ z ∈ Metric.ball (0 : ℂ) 1,
            MinimalSurface.diskEDist (postSliceMetric F n B s) q z₀ z = ENNReal.ofReal ρ) →
          (∀ z ∈ Metric.ball (0 : ℂ) 1,
            MinimalSurface.diskEDist (postSliceMetric F n B s) q z₀ z ≤ ENNReal.ofReal ρ →
            ∀ᶠ w in 𝓝 z, 1 / 2 ≤
              metricScalarAt (postSliceMetric F n B s) (diskExtension q w)) →
          ρ ≤ 2 * Real.pi * Real.sqrt (2 / (3 * (1 / 2)))) →
        ∀ ζ : closedDisk, ¬ (q ζ ∈ Set.range (postSliceChart F n B h0 h1) ∧
          postSliceHeight F n B h0 h1 (q ζ) = 0) := by
  obtain ⟨d, hd, h⟩ := slice_band_estimates_post F n B hk hδ
  refine ⟨d, hd, fun s h0 hs1 h1 q hq htrace hIMS05 => ?_⟩
  obtain ⟨hN, hZ, hcl, hR, hdz⟩ := h s h0 hs1 h1
  refine MinimalSurface.not_mem_middle_sphere_of_stability_bound (postSliceMetric F n B s) hq hN
    (hZ.of_le (by exact_mod_cast le_top)) hcl ?_ ?_ htrace hIMS05
  · exact fun p hp hz w => by
      have h5 := hdz p hp hz w
      have h0' := metric_inner_self_nonneg (postSliceMetric F n B s) p w
      linarith
  · exact fun p hp hz => (by norm_num : (1 : ℝ) / 2 ≤ 3 / 5).trans (hR p hp hz)

end Band

end SliceBandPost

section Transport

theorem band_transport_wide {A X : ThreeManifold.EventData.OrientedThreeStage.{u}} (h : X = A) {gA : A.Metric}
    {gX : X.Metric} (hg : HEq gX gA) {δ a C : ℝ} {c : C(Neck.StaticCap.neckBuffer δ, A.Carrier)}
    {Z : A.Carrier → ℝ} {T : Set ℝ} (h1 : IsOpen (Set.range c))
    (h2 : ContMDiffOn DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) ∞ Z (Set.range c))
    (h3 : closure {p : A.Carrier | p ∈ Set.range c ∧ Z p ∈ T} ⊆ Set.range c)
    (h4 : ∀ p ∈ Set.range c, Z p ∈ T → a ≤ metricScalarAt gA p)
    (h5 : ∀ p ∈ Set.range c, Z p ∈ T → ∀ w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel p,
      (show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) Z p w) ^ 2 ≤ C * gA.inner p w w) :
    IsOpen (Set.range (castChart h c)) ∧
      ContMDiffOn DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) ∞ (castHeight h Z) (Set.range (castChart h c)) ∧
      closure {p : X.Carrier | p ∈ Set.range (castChart h c) ∧
          castHeight h Z p ∈ T} ⊆ Set.range (castChart h c) ∧
      (∀ p ∈ Set.range (castChart h c), castHeight h Z p ∈ T →
        a ≤ metricScalarAt gX p) ∧
      (∀ p ∈ Set.range (castChart h c), castHeight h Z p ∈ T →
        ∀ w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel p,
          (show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) (castHeight h Z) p w) ^ 2 ≤
            C * gX.inner p w w) := by
  subst h
  rw [eq_of_heq hg]
  exact ⟨h1, h2, h3, h4, h5⟩

end Transport

section Post

variable {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (n : ℕ)
  {i : Fin (F.tower.history n).toHistory.eventCount} {δ : ℝ} {k : ℕ}
  {neck : Neck.StaticCap.NormalizedNeck ((F.tower.history n).toHistory.event i).terminal.metric δ k} {r : ℝ}
  (B : IncomingBackwardNeck (F.tower.history n).toHistory i neck r)

theorem slice_band_estimates_wide_post (hk : 2 ≤ k) (hδ : δ ≤ 1 / 40000) :
    ∃ d : ℝ, 0 < d ∧ ∀ (s : ℝ) (h0 : (F.tower.history n).toHistory.time i.castSucc ≤ s),
      (F.tower.history n).toHistory.time i.succ - d ≤ s →
      ∀ h1 : s < (F.tower.history n).toHistory.time i.succ,
      IsOpen (Set.range (postSliceChart F n B h0 h1)) ∧
      ContMDiffOn DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) ∞ (postSliceHeight F n B h0 h1)
        (Set.range (postSliceChart F n B h0 h1)) ∧
      ∀ T : Set ℝ, (∀ z ∈ T, |z| ≤ δ⁻¹) →
        closure {p : (postStage F.observation s).Carrier |
            p ∈ Set.range (postSliceChart F n B h0 h1) ∧
              postSliceHeight F n B h0 h1 p ∈ T} ⊆
          Set.range (postSliceChart F n B h0 h1) ∧
        (∀ p ∈ Set.range (postSliceChart F n B h0 h1),
          postSliceHeight F n B h0 h1 p ∈ T →
          3 / 5 ≤ metricScalarAt (postSliceMetric F n B s) p) ∧
        (∀ p ∈ Set.range (postSliceChart F n B h0 h1),
          postSliceHeight F n B h0 h1 p ∈ T → ∀ w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel p,
          (show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) (postSliceHeight F n B h0 h1) p w) ^ 2 ≤
            2 * (postSliceMetric F n B s).inner p w w) := by
  obtain ⟨d, hd, h⟩ := B.slice_band_estimates_wide hk hδ
  refine ⟨d, hd, fun s h0 hs1 h1 => ?_⟩
  obtain ⟨h1', h2', h3'⟩ := h s hs1 h1
  have hT := fun T hT => band_transport_wide (postStage_eq_castSucc F n i h0 h1)
    (postSliceMetric_heq F n B h0 h1) h1' h2' (h3' T hT).1 (h3' T hT).2.1 (h3' T hT).2.2
  obtain ⟨hA, hB, -⟩ := hT {0} (fun z hz => by
    rw [mem_singleton_iff.mp hz, abs_zero]
    exact inv_nonneg.mpr (neck.delta_pos.le))
  exact ⟨hA, hB, fun T hTT => (hT T hTT).2.2⟩

theorem slice_band_estimates_center_post (hk : 2 ≤ k) (hδ : δ ≤ 1 / 40000) :
    ∃ d : ℝ, 0 < d ∧ ∀ (s : ℝ) (h0 : (F.tower.history n).toHistory.time i.castSucc ≤ s),
      (F.tower.history n).toHistory.time i.succ - d ≤ s →
      ∀ h1 : s < (F.tower.history n).toHistory.time i.succ,
      IsOpen (Set.range (postSliceChart F n B h0 h1)) ∧
      ContMDiffOn DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) ∞ (postSliceHeight F n B h0 h1)
        (Set.range (postSliceChart F n B h0 h1)) ∧
      ∀ c₀ w : ℝ, |c₀| + w ≤ δ⁻¹ →
        closure {p : (postStage F.observation s).Carrier |
            p ∈ Set.range (postSliceChart F n B h0 h1) ∧
              |postSliceHeight F n B h0 h1 p - c₀| < w} ⊆
          Set.range (postSliceChart F n B h0 h1) ∧
        (∀ p ∈ Set.range (postSliceChart F n B h0 h1),
          |postSliceHeight F n B h0 h1 p - c₀| < w →
          3 / 5 ≤ metricScalarAt (postSliceMetric F n B s) p) ∧
        (∀ p ∈ Set.range (postSliceChart F n B h0 h1),
          |postSliceHeight F n B h0 h1 p - c₀| < w → ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel p,
          (show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) (postSliceHeight F n B h0 h1) p v) ^ 2 ≤
            2 * (postSliceMetric F n B s).inner p v v) := by
  obtain ⟨d, hd, h⟩ := slice_band_estimates_wide_post F n B hk hδ
  refine ⟨d, hd, fun s h0 hs1 h1 => ?_⟩
  obtain ⟨hA, hB, hC⟩ := h s h0 hs1 h1
  refine ⟨hA, hB, fun c₀ w hcw => ?_⟩
  have hT : ∀ z ∈ {z : ℝ | |z - c₀| < w}, |z| ≤ δ⁻¹ := fun z hz => by
    have h1 : |z| ≤ |c₀| + |z - c₀| := by
      calc |z| = |c₀ + (z - c₀)| := by rw [add_sub_cancel]
        _ ≤ |c₀| + |z - c₀| := abs_add_le _ _
    exact (h1.trans (by linarith [(show |z - c₀| < w from hz)]))
  exact hC {z : ℝ | |z - c₀| < w} hT

end Post

section Flow

variable {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {p : CutoffParameters}

theorem scalar_lower_on_neckSlab_flow (R : GeometricCutoffRecord H i p)
    (hδ : ∀ b : (H.event i).RetainedBoundaryIndex, R.delta b.1.1 ≤ 1 / 40000) :
    ∃ d : ℝ, 0 < d ∧ ∀ s : ℝ, H.time i.succ - d ≤ s → s < H.time i.succ →
      ∀ b : (H.event i).RetainedBoundaryIndex, ∀ x ∈ neckSlab R b (Icc 0 50),
        3 / (5 * (R.nominalRadius ⟨b.1.1⟩) ^ 2) ≤
          metricScalarAt ((H.event i).incoming.flow.metric s) x := by
  have hex : ∀ b : (H.event i).RetainedBoundaryIndex, ∃ d : ℝ, 0 < d ∧
      ∀ s : ℝ, H.time i.succ - d ≤ s → s < H.time i.succ →
      ∀ c₀ w : ℝ, |c₀| + w ≤ (R.delta b.1.1)⁻¹ →
        closure {x : (H.stage i.castSucc).Carrier |
            x ∈ Set.range (R.backward b.1.1).sliceChart ∧
              |(R.backward b.1.1).sliceHeight x - c₀| < w} ⊆
          Set.range (R.backward b.1.1).sliceChart ∧
        (∀ x ∈ Set.range (R.backward b.1.1).sliceChart,
          |(R.backward b.1.1).sliceHeight x - c₀| < w →
          3 / 5 ≤ metricScalarAt ((R.backward b.1.1).sliceMetric s) x) ∧
        (∀ x ∈ Set.range (R.backward b.1.1).sliceChart,
          |(R.backward b.1.1).sliceHeight x - c₀| < w → ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
            (show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) (R.backward b.1.1).sliceHeight x v) ^ 2 ≤
              2 * ((R.backward b.1.1).sliceMetric s).inner x v v) :=
    fun b => (R.backward b.1.1).slice_band_estimates_center (R.two_le_order b.1.1) (hδ b)
  choose d hd hband using hex
  obtain ⟨d₀, hd₀, hle⟩ := DifferentialGeometry.Analysis.Order.exists_pos_forall_le_of_finite d hd
  refine ⟨d₀, hd₀, fun s hs1 hs2 b x hx => ?_⟩
  have hsb : H.time i.succ - d b ≤ s := by linarith [hle b]
  have hδb : (40000 : ℝ) ≤ (R.delta b.1.1)⁻¹ := by
    have hpos := R.delta_pos b.1.1
    rw [le_inv_comm₀ (by norm_num) hpos]
    simpa using hδ b
  have hc : |retainedSign b * (1 + 25)| + 26 ≤ (R.delta b.1.1)⁻¹ := by
    rw [abs_mul, abs_retainedSign, one_mul, abs_of_pos (by norm_num)]
    linarith
  have hmem := neckSlab_subset_center_band R b (S := Icc 0 50) (m := 25) (w := 26)
    (fun z hz => by
      rw [abs_lt]
      constructor <;> linarith [hz.1, hz.2]) hx
  have h35 := (hband b s hsb hs2 _ 26 hc).2.1 x hmem.1 hmem.2
  have hr2 : 0 < (R.nominalRadius ⟨b.1.1⟩) ^ 2 := pow_pos (R.backward b.1.1).radius_pos 2
  change 3 / 5 ≤ metricScalarAt (scaleMetric _ _ _) x at h35
  rw [metricScalarAt_scaleMetric, inv_inv] at h35
  rw [div_le_iff₀ (by positivity)]
  nlinarith

end Flow

section Retained

variable {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (T : ObservationTower P g) (N : ℕ)
  (i : Fin (T.history N).eventCount) {p : CutoffParameters}

theorem metricScalarAt_eq_of_heq_homeo {A X : ThreeManifold.EventData.OrientedThreeStage.{u}} (h : X = A)
    {gX : X.Metric} {gA : A.Metric} (hg : HEq gX gA) (x : X.Carrier) :
    metricScalarAt gX x = metricScalarAt gA (carrierHomeo h x) := by
  subst h
  rw [eq_of_heq hg]
  rfl

theorem postMetric_heq_flow (s : ℝ) (hs0 : 0 ≤ s) (hsh : s ≤ (T.history N).horizon)
    (hact : (T.history N).activeStage ⟨s, hs0, hsh⟩ = i.castSucc) :
    HEq (postMetric T s) (((T.history N).event i).incoming.flow.metric s) := by
  refine (DifferentialGeometry.RicciFlow.LongTime.postMetric_heq_stageMetric T N ⟨s, hs0, hsh⟩).trans ?_
  have key : ∀ j j' : Fin ((T.history N).eventCount + 1), j = j' →
      HEq ((T.history N).stageMetric j s) ((T.history N).stageMetric j' s) := by
    intro j j' hjj
    subst hjj
    exact HEq.rfl
  refine (key _ _ hact).trans ?_
  simp only [EventData.ObservedHistory.stageMetric, Fin.lastCases_castSucc]
  exact HEq.rfl

theorem metricScalarAt_postMetric_sliceHomeo (s : ℝ) (hs0 : 0 ≤ s)
    (hsh : s ≤ (T.history N).horizon)
    (hact : (T.history N).activeStage ⟨s, hs0, hsh⟩ = i.castSucc)
    (x : ((T.history N).stage i.castSucc).Carrier) :
    metricScalarAt (postMetric T s) (sliceHomeo T N i s hs0 hsh hact x) =
      metricScalarAt (((T.history N).event i).incoming.flow.metric s) x := by
  have h : postStage T s = (T.history N).stage i.castSucc :=
    (postStage_eq_stage_active T N ⟨s, hs0, hsh⟩).trans
      (congrArg (T.history N).stage hact)
  have hx : sliceHomeo T N i s hs0 hsh hact x = carrierHomeo h.symm x := rfl
  rw [hx, metricScalarAt_eq_of_heq_homeo h (postMetric_heq_flow T N i s hs0 hsh hact),
    carrierHomeo_cancel h x]

theorem scalar_lower_on_retained_slab (R : GeometricCutoffRecord (T.history N) i p)
    (hδ : ∀ b : ((T.history N).event i).RetainedBoundaryIndex,
      R.delta b.1.1 ≤ 1 / 40000) :
    ∃ d : ℝ, 0 < d ∧ ∀ (s : ℝ) (hs0 : 0 ≤ s) (hsh : s ≤ (T.history N).horizon)
      (hact : (T.history N).activeStage ⟨s, hs0, hsh⟩ = i.castSucc),
      (T.history N).time i.succ - d ≤ s → s < (T.history N).time i.succ →
      ∀ b : ((T.history N).event i).RetainedBoundaryIndex,
        ∀ x ∈ sliceHomeo T N i s hs0 hsh hact '' neckSlab R b (Icc 0 50),
          3 / (5 * (R.nominalRadius ⟨b.1.1⟩) ^ 2) ≤ metricScalarAt (postMetric T s) x := by
  obtain ⟨d, hd, h⟩ := scalar_lower_on_neckSlab_flow R hδ
  refine ⟨d, hd, fun s hs0 hsh hact hs1 hs2 b x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := hx
  rw [metricScalarAt_postMetric_sliceHomeo]
  exact h s hs1 hs2 b y hy

theorem scalar_nonneg_on_retained_slab (R : GeometricCutoffRecord (T.history N) i p)
    (hδ : ∀ b : ((T.history N).event i).RetainedBoundaryIndex,
      R.delta b.1.1 ≤ 1 / 40000) :
    ∃ d : ℝ, 0 < d ∧ ∀ (s : ℝ) (hs0 : 0 ≤ s) (hsh : s ≤ (T.history N).horizon)
      (hact : (T.history N).activeStage ⟨s, hs0, hsh⟩ = i.castSucc),
      (T.history N).time i.succ - d ≤ s → s < (T.history N).time i.succ →
      ∀ b : ((T.history N).event i).RetainedBoundaryIndex,
        ∀ x ∈ sliceHomeo T N i s hs0 hsh hact '' neckSlab R b (Icc 0 50),
          0 ≤ metricScalarAt (postMetric T s) x := by
  obtain ⟨d, hd, h⟩ := scalar_lower_on_retained_slab T N i R hδ
  refine ⟨d, hd, fun s hs0 hsh hact hs1 hs2 b x hx => ?_⟩
  have hr2 : 0 < (R.nominalRadius ⟨b.1.1⟩) ^ 2 := pow_pos (R.backward b.1.1).radius_pos 2
  exact (div_nonneg (by norm_num) (by positivity)).trans (h s hs0 hsh hact hs1 hs2 b x hx)

end Retained

section Consumer

variable {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
  {cores : PersistentHyperbolicCores F K} (N : ℕ) (i : Fin (F.observation.history N).eventCount)
  {p : CutoffParameters}

theorem transported_not_mem_retained_slab
    (R : GeometricCutoffRecord (F.observation.history N) i p)
    (hδ : ∀ b : ((F.observation.history N).event i).RetainedBoundaryIndex,
      R.delta b.1.1 ≤ 1 / 40000) (M : PrescribedCuspMeridianTop cores) :
    ∃ d : ℝ, 0 < d ∧ ∀ (s : ℝ) (hs0 : 0 ≤ s) (hsh : s ≤ (F.observation.history N).horizon)
      (hact : (F.observation.history N).activeStage ⟨s, hs0, hsh⟩ = i.castSucc),
      (F.observation.history N).time i.succ - d ≤ s → s < (F.observation.history N).time i.succ →
      ∀ hs : M.exterior.start ≤ s,
      (∀ q ∈ cores.map M.model s (M.exterior.after_cores.trans hs) ''
        riemannianBallOf (cores.model M.model).metric (cores.model M.model).basepoint
          (cores.accuracy s)⁻¹, metricScalarAt (postMetric F.observation s) q < 0) →
      ∀ θ : loopCircle, ∀ b : ((F.observation.history N).event i).RetainedBoundaryIndex,
        M.transported s hs θ ∉
          sliceHomeo F.observation N i s hs0 hsh hact '' neckSlab R b (Icc 0 50) := by
  obtain ⟨d, hd, h⟩ := scalar_nonneg_on_retained_slab F.observation N i R hδ
  refine ⟨d, hd, fun s hs0 hsh hact hs1 hs2 hs hneg θ => ?_⟩
  exact transported_not_mem_of_scalar_nonneg M hs hneg
    (fun b => sliceHomeo F.observation N i s hs0 hsh hact '' neckSlab R b (Icc 0 50))
    (fun b => h s hs0 hsh hact hs1 hs2 b) θ

end Consumer

end DifferentialGeometry.RicciFlow.LongTime
