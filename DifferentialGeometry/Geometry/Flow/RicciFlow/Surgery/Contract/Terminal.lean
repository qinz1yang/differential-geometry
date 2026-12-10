module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import DifferentialGeometry.Topology.ThreeManifold.ClosedOrientedStage
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EmptyHistory
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryExtension
public import DifferentialGeometry.Topology.Manifold.SmoothTwoSidedCollar
public import DifferentialGeometry.Topology.ThreeManifold.PoincareStandardDiscarded

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Function Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Contract
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

structure OneStepIncoming where
  stage : ThreeManifold.EventData.OrientedThreeStage.{u}
  startTime : ℝ
  endTime : ℝ
  startTime_nonneg : 0 ≤ startTime
  startTime_lt_endTime : startTime < endTime
  slab : stage.IncomingSlab startTime endTime
  terminal : slab.TerminalLimitMetric
  singular : slab.SingularEndpoint
  parameters : Surgery.Topology.CutoffParameters

namespace OneStepIncoming
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

def ofRecord {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {p : Surgery.Topology.CutoffParameters}
    (R : Surgery.Topology.GeometricCutoffRecord H i p) : OneStepIncoming.{u} where
  stage := H.stage i.castSucc
  startTime := H.time i.castSucc
  endTime := H.time i.succ
  startTime_nonneg := by
    simpa [H.time_zero] using H.time_strictMono.le_iff_le.mpr (Fin.zero_le i.castSucc)
  startTime_lt_endTime := H.time_strictMono i.castSucc_lt_succ
  slab := (H.event i).incoming
  terminal := (H.event i).terminal
  singular := R.singular
  parameters := p

end OneStepIncoming

abbrev HalfNeckCylinder := {p : DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder // 0 ≤ p.2}

structure TerminalCorePresentation (D : OneStepIncoming.{u}) (ε Λ : ℝ) where
  epsilon_pos : 0 < ε
  Lambda_ge_one : 1 ≤ Λ
  coreRadius : ℝ
  coreRadius_pos : 0 < coreRadius
  coreRadius_eq : coreRadius =
    D.parameters.delta D.endTime * D.parameters.neckRadius D.endTime
  component : Set (ConnectedComponents ↥D.slab.terminalRegularOpen)
  component_finite : component.Finite
  core : ConnectedComponents ↥D.slab.terminalRegularOpen →
    Set ↥D.slab.terminalRegularOpen
  core_isCompact : ∀ c ∈ component, IsCompact (core c)
  core_isConnected : ∀ c ∈ component, IsConnected (core c)
  core_empty : ∀ c, c ∉ component → core c = ∅
  coreCharts : ∀ c, c ∈ component → ChartedSpace (EuclideanHalfSpace 3) (core c)
  core_smooth : ∀ c (hc : c ∈ component),
    letI := coreCharts c hc
    IsManifold (𝓡∂ 3) ∞ (core c)
  core_induced : ∀ c (hc : c ∈ component),
    letI := coreCharts c hc
    IsSmoothEmbedding (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
      (Subtype.val : core c → ↥D.slab.terminalRegularOpen)
  core_interior_eq : ∀ c (hc : c ∈ component),
    letI := coreCharts c hc
    (Subtype.val : core c → ↥D.slab.terminalRegularOpen) ''
      (𝓡∂ 3).interior (core c) = interior (core c)
  core_boundary_eq : ∀ c (hc : c ∈ component),
    letI := coreCharts c hc
    (Subtype.val : core c → ↥D.slab.terminalRegularOpen) ''
      (𝓡∂ 3).boundary (core c) = frontier (core c)
  component_iff_meets_low : ∀ c : ConnectedComponents ↥D.slab.terminalRegularOpen,
    c ∈ component ↔ ∃ x : ↥D.slab.terminalRegularOpen, ConnectedComponents.mk x = c ∧
      metricScalarAt D.terminal.metric x ≤ (coreRadius ^ 2)⁻¹
  low_mem_interior_core : ∀ c ∈ component, ∀ x : ↥D.slab.terminalRegularOpen,
    ConnectedComponents.mk x = c →
    metricScalarAt D.terminal.metric x ≤ (coreRadius ^ 2)⁻¹ →
      x ∈ interior (core c)
  hornIndex : ConnectedComponents ↥D.slab.terminalRegularOpen → Type u
  hornIndex_finite : ∀ c, Finite (hornIndex c)
  hornIndex_empty : ∀ c, c ∉ component → IsEmpty (hornIndex c)
  horn : ∀ c, hornIndex c → DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder → ↥D.slab.terminalRegularOpen
  horn_smooth : ∀ c e, ContMDiffOn DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (horn c e)
    (Set.univ ×ˢ Set.Ici (0 : ℝ))
  horn_interior_embedding : ∀ c e,
    let U : TopologicalSpace.Opens DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder :=
      ⟨Set.univ ×ˢ Set.Ioi (0 : ℝ), isOpen_univ.prod isOpen_Ioi⟩
    IsSmoothEmbedding DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (fun p : U => horn c e p)
  horn_injOn : ∀ c e, Set.InjOn (horn c e) (Set.univ ×ˢ Set.Ici (0 : ℝ))
  horn_proper : ∀ c e, IsProperMap fun p : HalfNeckCylinder => horn c e p.1
  horn_range_disjoint : ∀ c e e', e ≠ e' →
    Disjoint (Set.range fun p : HalfNeckCylinder => horn c e p.1)
      (Set.range fun p : HalfNeckCylinder => horn c e' p.1)
  horn_meets_core : ∀ c e,
    (Set.range fun p : HalfNeckCylinder => horn c e p.1) ∩ core c =
      Set.range fun y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => horn c e (y, 0)
  horn_base_covers_boundary : ∀ c ∈ component,
    frontier (core c) = ⋃ e : hornIndex c, Set.range fun y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => horn c e (y, 0)
  hornCollar : ∀ c (e : hornIndex c),
    SmoothTwoSidedCollar (𝓡 2) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => horn c e (y, 0))
  horn_collar_core_side : ∀ c e (p : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × symmetricOpenInterval (hornCollar c e).radius),
    (hornCollar c e).toFun p ∈ core c ↔ (p.2 : ℝ) ≤ 0
  horn_collar_eq : ∀ c e (p : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × symmetricOpenInterval (hornCollar c e).radius),
    0 ≤ (p.2 : ℝ) → (hornCollar c e).toFun p = horn c e (p.1, p.2)
  horn_covers_component : ∀ c ∈ component,
    {x : ↥D.slab.terminalRegularOpen | ConnectedComponents.mk x = c} =
      core c ∪ ⋃ e : hornIndex c, Set.range fun p : HalfNeckCylinder => horn c e p.1
  horn_scalar_large : ∀ c e y u, 0 ≤ u →
    (coreRadius ^ 2)⁻¹ < metricScalarAt D.terminal.metric (horn c e (y, u))
  horn_base_scalar : ∀ c e y,
    metricScalarAt D.terminal.metric (horn c e (y, 0)) ≤ Λ * (coreRadius ^ 2)⁻¹
  horn_scalar_diverges : ∀ (c : ConnectedComponents ↥D.slab.terminalRegularOpen)
    (e : hornIndex c) (L : ℝ), ∃ u_L : ℝ, ∀ y u, u_L ≤ u →
    L < metricScalarAt D.terminal.metric (horn c e (y, u))
  horn_spatial_neck : ∀ (c : ConnectedComponents ↥D.slab.terminalRegularOpen)
    (e : hornIndex c) (x : ↥D.slab.terminalRegularOpen),
    x ∈ interior (Set.range fun p : HalfNeckCylinder => horn c e p.1) →
    ∃ (δ : ℝ) (k : ℕ) (neck : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck D.terminal.metric δ k),
      neck.center = x ∧ δ ≤ ε ∧ ⌊ε⁻¹⌋₊ + 1 ≤ k

namespace TerminalCorePresentation
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ)

theorem core_subset_component (c : ConnectedComponents ↥D.slab.terminalRegularOpen)
    (hc : c ∈ P.component) :
    P.core c ⊆ {x | ConnectedComponents.mk x = c} := by
  intro x hx
  have h : x ∈ P.core c ∪ ⋃ e : P.hornIndex c,
      Set.range fun p : HalfNeckCylinder => P.horn c e p.1 := Or.inl hx
  rw [← P.horn_covers_component c hc] at h
  exact h

theorem horn_base_mem_core (c : ConnectedComponents ↥D.slab.terminalRegularOpen)
    (e : P.hornIndex c) (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) : P.horn c e (y, 0) ∈ P.core c := by
  have h : P.horn c e (y, 0) ∈
      (Set.range fun p : HalfNeckCylinder => P.horn c e p.1) ∩ P.core c := by
    rw [P.horn_meets_core]
    exact ⟨y, rfl⟩
  exact h.2

theorem horn_pos_notMem_core (c : ConnectedComponents ↥D.slab.terminalRegularOpen)
    (e : P.hornIndex c) (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) {t : ℝ} (ht : 0 < t) :
    P.horn c e (y, t) ∉ P.core c := by
  intro hx
  have h : P.horn c e (y, t) ∈
      (Set.range fun p : HalfNeckCylinder => P.horn c e p.1) ∩ P.core c :=
    ⟨⟨⟨(y, t), ht.le⟩, rfl⟩, hx⟩
  rw [P.horn_meets_core] at h
  obtain ⟨z, hz⟩ := h
  have hzmem : (z, (0 : ℝ)) ∈ Set.univ ×ˢ Set.Ici (0 : ℝ) :=
    ⟨Set.mem_univ _, show (0 : ℝ) ≤ 0 from le_rfl⟩
  have hymem : (y, t) ∈ Set.univ ×ˢ Set.Ici (0 : ℝ) := ⟨Set.mem_univ _, ht.le⟩
  have he := P.horn_injOn c e hzmem hymem hz
  exact (ne_of_gt ht) (congrArg Prod.snd he).symm

theorem frontier_scalar_le (c : ConnectedComponents ↥D.slab.terminalRegularOpen)
    (hc : c ∈ P.component) {x : ↥D.slab.terminalRegularOpen}
    (hx : x ∈ frontier (P.core c)) :
    metricScalarAt D.terminal.metric x ≤ Λ * (P.coreRadius ^ 2)⁻¹ := by
  rw [P.horn_base_covers_boundary c hc] at hx
  obtain ⟨e, y, rfl⟩ := Set.mem_iUnion.mp hx
  exact P.horn_base_scalar c e y

theorem nonempty_hornIndex_of_not_isCompact_component
    (c : ConnectedComponents ↥D.slab.terminalRegularOpen) (hc : c ∈ P.component)
    (h : ¬ IsCompact {x : ↥D.slab.terminalRegularOpen | ConnectedComponents.mk x = c}) :
    Nonempty (P.hornIndex c) := by
  by_contra he
  let : IsEmpty (P.hornIndex c) := not_nonempty_iff.mp he
  apply h
  rw [P.horn_covers_component c hc, Set.iUnion_of_empty, Set.union_empty]
  exact P.core_isCompact c hc

end TerminalCorePresentation

structure TerminalCorePresentationInput (τ ε : ℝ) where
  tau_pos : 0 < τ
  epsilon_pos : 0 < ε
  epsilon_lt_one : ε < 1
  lambda : ℝ
  one_le_lambda : 1 ≤ lambda
  presentation : ∀ D : OneStepIncoming.{u}, τ ≤ D.endTime →
    Nonempty (TerminalCorePresentation D ε lambda)

structure AdaptedHistoricalNeck (D : OneStepIncoming.{u})
    (horn : DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder → ↥D.slab.terminalRegularOpen) (d h : ℝ) (k : ℕ) where
  d_pos : 0 < d
  d_lt_quarter : d < 1 / 4
  h_pos : 0 < h
  order_lower : 2 * ⌊d⁻¹⌋₊ + 4 ≤ k
  depth_ge : D.startTime ≤ D.endTime - 2 * h ^ 2
  chart : DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder → ↥D.slab.terminalRegularOpen
  chart_agrees_horn : ∃ W : Set DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder,
    IsOpen W ∧ Set.range (fun y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => (y, (0 : ℝ))) ⊆ W ∧ Set.EqOn chart horn W
  shift : ℝ
  shift_lower : d⁻¹ + 1 < shift
  neck : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck D.terminal.metric d k
  chart_eq_neck : ∀ p : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer d, chart (p.1.1, shift - p.1.2) = neck.chart p
  scale_eq : neck.scale = (h ^ 2)⁻¹
  pastMetric : ℝ → SmoothRiemannianMetric DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer d)
  pastMetric_inner : ∀ t ∈ Set.Icc (D.endTime - 2 * h ^ 2) D.endTime,
    ∀ (x : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer d) (V W : TangentSpace DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel x),
      (pastMetric t).inner x V W = neck.scale *
        (D.slab.flow.metric t).inner (neck.chart x).1
          (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
            (fun y : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer d => (neck.chart y).1) x V)
          (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
            (fun y : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer d => (neck.chart y).1) x W)
  past_closeness : ∀ t ∈ Set.Icc (D.endTime - 2 * h ^ 2) D.endTime, ∀ m : ℕ, m ≤ k →
    metricDerivNormSupOn (DifferentialGeometry.Geometry.Neck.StaticCap.neckClosedTest d) m (pastMetric t)
      (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer d))
      (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer d)) < d

def historicalNeckRecognition (τ ε d : ℝ) (k : ℕ) (Λ : ℝ) : Prop :=
  0 < d ∧ d < 1 / 4 ∧ 2 * ⌊d⁻¹⌋₊ + 4 ≤ k ∧
    ∃ H : ℝ, 0 < H ∧
      ∀ (D : OneStepIncoming.{u}) (P : TerminalCorePresentation D ε Λ)
        (c : ConnectedComponents ↥D.slab.terminalRegularOpen) (e : P.hornIndex c)
        (h : ℝ),
        0 < h → h ≤ H → 2 * h ^ 2 < τ → Λ * (P.coreRadius ^ 2)⁻¹ < (h ^ 2)⁻¹ →
          Nonempty (AdaptedHistoricalNeck D (P.horn c e) d h k)

def cylinderSlab (N : ℝ) : TopologicalSpace.Opens DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder :=
  ⟨{x : DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder | x.2 ∈ Set.Ioo (-N) N},
    isOpen_Ioo.preimage continuous_snd⟩

def backwardCylinderMetric (N : ℝ) (v : Set.Icc (-1 : ℝ) 0) :
    SmoothRiemannianMetric DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel (↥(cylinderSlab N)) :=
  (DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric ⟨(v : ℝ), Set.mem_Iio.mpr (by
      have hv : (v : ℝ) ≤ 0 := v.2.2
      linarith)⟩).restrictOpen
    (cylinderSlab N)

def normalizedFlowMetricAt (D : OneStepIncoming.{u}) (Q v : ℝ) :
    SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel ↥D.slab.terminalRegularOpen :=
  if v = 0 then D.terminal.metric
  else (D.slab.flow.metric (D.endTime + v / Q)).restrictOpen
    D.slab.terminalRegularOpen

def hornCylinderLimit (ε Λ : ℝ) : Prop :=
  ∀ (D : OneStepIncoming.{u}) (P : TerminalCorePresentation D ε Λ)
    (c : ConnectedComponents ↥D.slab.terminalRegularOpen) (e : P.hornIndex c)
    (x : ℕ → ↥D.slab.terminalRegularOpen),
    (∀ n, x n ∈ Set.range fun p : HalfNeckCylinder => P.horn c e p.1) →
    Tendsto (fun n => metricScalarAt D.terminal.metric (x n)) atTop atTop →
    ∃ block : ℕ → ℕ, StrictMono block ∧
      ∀ (N : ℝ) (_hN : 0 < N) (order : ℕ) (η : ℝ), 0 < η →
        ∀ᶠ n in atTop,
          ∃ (chart : C(↥(cylinderSlab N), ↥D.slab.terminalRegularOpen))
            (scaled : Set.Icc (-1 : ℝ) 0 →
              SmoothRiemannianMetric DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel (↥(cylinderSlab N))),
            (∀ (v : Set.Icc (-1 : ℝ) 0) (z : ↥(cylinderSlab N))
                (V W : TangentSpace DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel z),
              (scaled v).inner z V W = metricScalarAt D.terminal.metric (x (block n)) *
                (normalizedFlowMetricAt D (metricScalarAt D.terminal.metric (x (block n)))
                  (z.1.2)).inner (chart z)
                  (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel chart z V)
                  (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel chart z W)) ∧
            (∀ v : Set.Icc (-1 : ℝ) 0,
              metricDerivNormSupOn (Set.univ : Set ↥(cylinderSlab N)) order (scaled v)
                (backwardCylinderMetric N v) (backwardCylinderMetric N v) < η)

structure ProtectedIncomingWitness (D : OneStepIncoming.{u})
    (X : Set ↥D.slab.terminalRegularOpen) (x : ↥D.slab.terminalRegularOpen) where
  region : Set ↥D.slab.terminalRegularOpen
  region_open : IsOpen region
  x_mem : x ∈ region
  radius : ℝ
  radius_pos : 0 < radius
  buffer : Set ↥D.slab.terminalRegularOpen
  buffer_open : IsOpen buffer
  region_subset_buffer : region ⊆ buffer
  buffer_subset_core : buffer ⊆ interior X
  bufferRadius : ℝ
  bufferRadius_gt : 2 * radius < bufferRadius
  ball_compact : IsCompact (riemannianClosedBallOf D.terminal.metric x bufferRadius)
  ball_subset_buffer : riemannianClosedBallOf D.terminal.metric x bufferRadius ⊆ buffer
  scale_pos : 0 < metricScalarAt D.terminal.metric x
  scalar_comparable : ∀ y ∈ region,
    metricScalarAt D.terminal.metric x / 2 ≤ metricScalarAt D.terminal.metric y ∧
      metricScalarAt D.terminal.metric y ≤ 2 * metricScalarAt D.terminal.metric x
  neckCount : ℕ
  neckPrecision : Fin neckCount → ℝ
  neckOrder : Fin neckCount → ℕ
  neckChart : (i : Fin neckCount) → C(DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (neckPrecision i),
    ↥D.slab.terminalRegularOpen)
  neckChart_smooth : ∀ i, IsSmoothEmbedding DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (neckChart i)
  neck_range_subset : ∀ i, Set.range (neckChart i) ⊆ buffer
  neck_backward : ∀ i, ∃ (θ : DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder → ↥D.slab.terminalRegularOpen) (h : ℝ),
    0 < h ∧ Set.range θ ⊆ buffer ∧
      Nonempty (AdaptedHistoricalNeck D θ (neckPrecision i) h (neckOrder i))

def precutCanonicalCoverage (D : OneStepIncoming.{u})
    (X : Set ↥D.slab.terminalRegularOpen) (rTest : ℝ)
    (ι : Type u) (collar : ι → Set ↥D.slab.terminalRegularOpen) : Prop :=
  ∀ x ∈ X, (rTest ^ 2)⁻¹ ≤ metricScalarAt D.terminal.metric x →
    (∃ i, x ∈ collar i) ∨ Nonempty (ProtectedIncomingWitness D X x)

def protectionInput (τ ε Λ : ℝ) : Prop :=
  ∀ (D : OneStepIncoming.{u}) (P : TerminalCorePresentation D ε Λ)
    (X : Set ↥D.slab.terminalRegularOpen) (rTest : ℝ)
    (collar : (c : ConnectedComponents ↥D.slab.terminalRegularOpen) →
      P.hornIndex c → Set ↥D.slab.terminalRegularOpen),
    τ ≤ D.endTime → 0 < rTest → IsCompact X →
    (∀ c, c ∈ P.component → P.core c ⊆ X) →
    (∀ x ∈ X, (∀ c, c ∈ P.component → x ∉ P.core c) →
      ∃ (c : ConnectedComponents ↥D.slab.terminalRegularOpen) (e : P.hornIndex c),
        x ∈ collar c e) →
    (∀ c e, collar c e ⊆ P.core c) →
    precutCanonicalCoverage D X rTest
      ((c : ConnectedComponents ↥D.slab.terminalRegularOpen) × P.hornIndex c)
      (fun ie => collar ie.1 ie.2)

structure OneStepPrecision (p : Surgery.Topology.CutoffParameters) (B dCap glob : ℝ) where
  precision : ℝ
  order : ℕ
  precision_pos : 0 < precision
  precision_shorter : precision < min (1 / 4) (min (p.delta B) (min dCap glob))
  order_lower : max (p.modelOrder + 6) (2 * ⌊precision⁻¹⌋₊ + 4) ≤ order

structure GlobalStepInputs (p : Surgery.Topology.CutoffParameters) (τ ε d : ℝ) (k : ℕ)
    (DiscardedCutOpen : Type u → Prop) where
  endInput : TerminalCorePresentationInput.{u} τ ε
  neckInput : historicalNeckRecognition.{u} τ ε d k endInput.lambda
  pieceInput : ∀ (H : EventData.ObservedHistory.{u}) (i : Fin H.eventCount),
    Surgery.Topology.GeometricCutoffRecord H i p → DiscardedCutOpen (H.event i).discarded.Carrier →
    (H.event i).discarded.toClosedOrientedManifold.componentwiseConnectedSumStandardFactor
  cylinderInput : hornCylinderLimit.{u} ε endInput.lambda
  protectInput : protectionInput.{u} τ ε endInput.lambda

theorem GlobalStepInputs.component_isPoincareStandard
    {p : Surgery.Topology.CutoffParameters} {τ ε d : ℝ} {k : ℕ} {DiscardedCutOpen : Type u → Prop}
    (G : GlobalStepInputs.{u} p τ ε d k DiscardedCutOpen)
    (H : EventData.ObservedHistory.{u}) (i : Fin H.eventCount) (R : Surgery.Topology.GeometricCutoffRecord H i p)
    (hD : DiscardedCutOpen (H.event i).discarded.Carrier)
    (C : ConnectedComponents (H.event i).discarded.Carrier) :
    componentIsPoincareStandard (H.event i).discarded.toClosedOrientedManifold C :=
  componentwise_isPoincareStandard_of_componentwiseConnectedSumStandardFactor
    (H.event i).discarded.toClosedOrientedManifold (G.pieceInput H i R hD) C

theorem nonempty_globalStepInputs_of_endInput
    (p : Surgery.Topology.CutoffParameters) (τ ε d : ℝ) (k : ℕ) (DiscardedCutOpen : Type u → Prop)
    (endInput : TerminalCorePresentationInput.{u} τ ε)
    (neckInput : historicalNeckRecognition.{u} τ ε d k endInput.lambda)
    (pieceInput : ∀ (H : EventData.ObservedHistory.{u}) (i : Fin H.eventCount),
      Surgery.Topology.GeometricCutoffRecord H i p → DiscardedCutOpen (H.event i).discarded.Carrier →
      (H.event i).discarded.toClosedOrientedManifold.componentwiseConnectedSumStandardFactor)
    (cylinderInput : hornCylinderLimit.{u} ε endInput.lambda)
    (protectInput : protectionInput.{u} τ ε endInput.lambda) :
    Nonempty (GlobalStepInputs.{u} p τ ε d k DiscardedCutOpen) :=
  ⟨{ endInput := endInput
     neckInput := neckInput
     pieceInput := pieceInput
     cylinderInput := cylinderInput
     protectInput := protectInput }⟩

theorem not_nonempty_globalStepInputs_of_not_endInput
    (p : Surgery.Topology.CutoffParameters) (τ ε : ℝ)
    (h : ¬ Nonempty (TerminalCorePresentationInput.{u} τ ε)) :
    ∀ (d : ℝ) (k : ℕ) (DiscardedCutOpen : Type u → Prop),
      ¬ Nonempty (GlobalStepInputs.{u} p τ ε d k DiscardedCutOpen) := by
  intro d k DiscardedCutOpen hF
  obtain ⟨G⟩ := hF
  exact h ⟨G.endInput⟩

def GlobalStepConclusion (p : Surgery.Topology.CutoffParameters) (τ ε d : ℝ) (k : ℕ) (a₀ : ℝ)
    (DiscardedCutOpen : Type u → Prop)
    (inputs : GlobalStepInputs.{u} p τ ε d k DiscardedCutOpen) : Prop :=
  ∃ hstar : ℝ, 0 < hstar ∧ 2 * hstar ^ 2 < τ ∧
    ∀ (H : EventData.ObservedHistory.{u}) (i : Fin H.eventCount),
      τ ≤ H.time i.succ →
      Nonempty (Surgery.Topology.GeometricCutoffRecord H i p) →
      ∃ (K : EventData.ObservedHistory.{u}) (j : Fin K.eventCount) (R : Surgery.Topology.GeometricCutoffRecord K j p),
        j.val = H.eventCount ∧ EventData.ObservedHistory.IsPrefixOf H K ∧
        K.eventCount = H.eventCount + 1 ∧
        τ ≤ K.time (Fin.succ j) ∧
        Nonempty (TerminalCorePresentation (OneStepIncoming.ofRecord R) ε
          inputs.endInput.lambda) ∧
        (∀ α : (K.event j).transition.trace.tubes.Index,
          R.nominalRadius ⟨α⟩ = hstar) ∧
        DiscardedCutOpen (K.event j).discarded.Carrier ∧
        (∀ C : ConnectedComponents (K.event j).discarded.Carrier,
          componentIsPoincareStandard (K.event j).discarded.toClosedOrientedManifold C) ∧
        (∀ x : (K.stage (Fin.succ j)).Carrier,
          -3 / (a₀ + 2 * K.time (Fin.succ j)) ≤ metricScalarAt (K.event j).outputMetric x)

theorem GlobalStepConclusion.scale_positive
    (p : Surgery.Topology.CutoffParameters) (τ ε d : ℝ) (k : ℕ) (a₀ : ℝ)
    (DiscardedCutOpen : Type u → Prop)
    (inputs : GlobalStepInputs.{u} p τ ε d k DiscardedCutOpen)
    (h : GlobalStepConclusion p τ ε d k a₀ DiscardedCutOpen inputs) :
    ∃ hstar : ℝ, 0 < hstar ∧ 2 * hstar ^ 2 < τ := by
  obtain ⟨hstar, hpos, hlt, _⟩ := h
  exact ⟨hstar, hpos, hlt⟩

theorem nonempty_globalStepInputs_falseDiscard_iff (p : Surgery.Topology.CutoffParameters) (τ ε d : ℝ)
    (k : ℕ) :
    Nonempty (GlobalStepInputs.{u} p τ ε d k fun _ => False) ↔
      ∃ endInput : TerminalCorePresentationInput.{u} τ ε,
        historicalNeckRecognition.{u} τ ε d k endInput.lambda ∧
          hornCylinderLimit.{u} ε endInput.lambda ∧
            protectionInput.{u} τ ε endInput.lambda := by
  constructor
  · rintro ⟨G⟩
    exact ⟨G.endInput, G.neckInput, G.cylinderInput, G.protectInput⟩
  · rintro ⟨endInput, hneck, hcylinder, hprotect⟩
    exact ⟨{ endInput := endInput
             neckInput := hneck
             pieceInput := fun _ _ _ h => h.elim
             cylinderInput := hcylinder
             protectInput := hprotect }⟩

end DifferentialGeometry.RicciFlow.Surgery.Contract

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Contract
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem not_globalStepConclusion_of_empty
    (p : Surgery.Topology.CutoffParameters) (τ ε d : ℝ) (k : ℕ) (a₀ : ℝ)
    (DiscardedCutOpen : Type u → Prop)
    (inputs : GlobalStepInputs.{u} p τ ε d k DiscardedCutOpen)
    (H : EventData.ObservedHistory.{u}) (i : Fin H.eventCount)
    (htime : τ ≤ H.time i.succ)
    [IsEmpty (H.stage (Fin.last H.eventCount)).Carrier]
    (hrecord : Nonempty (Surgery.Topology.GeometricCutoffRecord H i p)) :
    ¬ GlobalStepConclusion p τ ε d k a₀ DiscardedCutOpen inputs := by
  intro h
  obtain ⟨hstar, hstar_pos, hstar_time, hstep⟩ := h
  obtain ⟨K, j, R, hj, hprefix, hcount, hτ, hpres, hradius, hdiscard, hpoincare,
      hscalar⟩ := hstep H i htime hrecord
  have hcount_empty := hprefix.eventCount_eq_of_empty
  omega

end DifferentialGeometry.RicciFlow.Surgery.Contract

namespace DifferentialGeometry.RicciFlow.Surgery.Contract
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem not_globalStepConclusion_of_false_discard
    (p : Surgery.Topology.CutoffParameters) (τ ε d : ℝ) (k : ℕ) (a₀ : ℝ)
    (inputs : GlobalStepInputs.{u} p τ ε d k (fun _ => False))
    (H : EventData.ObservedHistory.{u}) (i : Fin H.eventCount)
    (htime : τ ≤ H.time i.succ)
    (hrecord : Nonempty (Surgery.Topology.GeometricCutoffRecord H i p)) :
    ¬ GlobalStepConclusion p τ ε d k a₀ (fun _ => False) inputs := by
  intro h
  obtain ⟨hstar, hstar_pos, hstar_time, hstep⟩ := h
  obtain ⟨K, j, R, hj, hprefix, hcount, hτ, hpres, hradius, hdiscard, hpoincare,
      hscalar⟩ := hstep H i htime hrecord
  exact hdiscard

end DifferentialGeometry.RicciFlow.Surgery.Contract

namespace DifferentialGeometry.RicciFlow.Surgery.Contract
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem nonempty_stage_of_globalStepConclusion
    (p : Surgery.Topology.CutoffParameters) (τ ε d : ℝ) (k : ℕ) (a₀ : ℝ)
    (DiscardedCutOpen : Type u → Prop)
    (inputs : GlobalStepInputs.{u} p τ ε d k DiscardedCutOpen)
    (h : GlobalStepConclusion p τ ε d k a₀ DiscardedCutOpen inputs)
    (H : EventData.ObservedHistory.{u}) (i : Fin H.eventCount)
    (htime : τ ≤ H.time i.succ)
    (hrecord : Nonempty (Surgery.Topology.GeometricCutoffRecord H i p)) :
    Nonempty (H.stage (Fin.last H.eventCount)).Carrier := by
  apply not_isEmpty_iff.mp
  intro hempty
  exact @not_globalStepConclusion_of_empty p τ ε d k a₀ DiscardedCutOpen inputs H i
    htime hempty hrecord h

end DifferentialGeometry.RicciFlow.Surgery.Contract
end
