module

public import Batteries.Tactic.OpenPrivate
public import DifferentialGeometry.Geometry.Neck.HighOrderDatum
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.HornCutoffRecordWithRadialCoordinates
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.HornFineCutNecks
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.FiniteMetricEventDebitRecentering
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.FiniteOutputDistanceScalarPort
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.HornCutoffRecord
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.HornFineCutNecks
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.HornMetricEvent
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.FinitePresentedStaticCap
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.HornCutoffRecordWithRadialCoordinates

@[expose] public section

open DifferentialGeometry.RicciFlow.Surgery.Contract (PreparedCutoffEventGeometry orientedRotatedNeck_eq_datum_chart cutoffParametersOfFiniteCap sqrt_inv_lt_of_inv_sq_lt exists_scalar_upper_bound_on_cores range_oldOutput_eq_of_buffered_trace_stage finite_presented_static_cap_inclusion_cap_stage presented_static_cap_scale_of_terminal_neck_heq hasCanonicalWindow_of_finite_metric_stage exists_preparedCutoffEventGeometry_of_static_family_stage original_neck_data_of_terminal_heq exists_append_metricCutCapEvent)
open DifferentialGeometry.RicciFlow.Surgery.Contract.PreparedCutoffEventGeometry (neck static protected_interior retained_meets_protected)

open DifferentialGeometry.RicciFlow.Surgery.Contract (exists_finite_first_hit_oriented_horn_neck_data_of_fineCutNecks)

open DifferentialGeometry.RicciFlow.Surgery.Contract (exists_precision_order_compatible precision_order_compatible_of_le)

set_option autoImplicit false

noncomputable section

open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.ThreeManifold.Surgery
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Manifold
open DifferentialGeometry.RicciFlow.Surgery.StandardCap DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff Topology ENNReal NNReal
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Surgery.Contract
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

section

universe u

attribute [local instance] threeBallChartedSpace threeBall_isManifold

open DifferentialGeometry.RicciFlow.Surgery.Topology (terminal_data_transport)

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

private theorem exists_fine_cutoff_precision {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (m : ℕ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ εc : ℝ, 0 < εc → εc ≤ ε₀ →
      (2 * εc ≤ η ∧ 2 * εc ≤ δ ∧ 2 * εc ≤ 1 / 8646 ∧
        δ⁻¹ + 2 < (2 * εc)⁻¹ ∧ m + 6 ≤ ⌊(2 * εc)⁻¹⌋₊ + 1) ∧
      m + 6 ≤ ⌊εc⁻¹⌋₊ + 1 ∧ 2 * ⌊δ⁻¹⌋₊ + 4 ≤ ⌊εc⁻¹⌋₊ + 1 := by
  obtain ⟨εbase, hεbase, hεeta, hεδ, hεsmall, hwidth, horderBase⟩ :=
    exists_precision_order_compatible hδ hη m
  let ε₀ := min (εbase / 2) (((2 * ⌊δ⁻¹⌋₊ + 4 : ℕ) : ℝ))⁻¹
  have hε₀ : 0 < ε₀ := lt_min (half_pos hεbase) (by positivity)
  have hεorder : 2 * ⌊δ⁻¹⌋₊ + 4 ≤ ⌊ε₀⁻¹⌋₊ + 1 := by
    have hle : ((2 * ⌊δ⁻¹⌋₊ + 4 : ℕ) : ℝ) ≤ ε₀⁻¹ := by
      simpa only [inv_inv] using inv_anti₀ hε₀ (min_le_right (εbase / 2)
        (((2 * ⌊δ⁻¹⌋₊ + 4 : ℕ) : ℝ))⁻¹)
    exact (Nat.le_floor hle).trans (Nat.le_succ _)
  refine ⟨ε₀, hε₀, ?_⟩
  intro εc hεc hεc₀
  have hεdouble : 2 * εc ≤ εbase := by
    have hh := hεc₀.trans (min_le_left _ _)
    linarith only [hh]
  have hcompat := precision_order_compatible_of_le (mul_pos (by norm_num) hεc)
    hεdouble hεeta hεδ hεsmall hwidth horderBase
  have hm : m + 6 ≤ ⌊εc⁻¹⌋₊ + 1 := hcompat.2.2.2.2.trans
    (Nat.add_le_add_right (Nat.floor_mono (inv_anti₀ hεc
      (by linarith only [hεc] : εc ≤ 2 * εc))) 1)
  exact ⟨hcompat, hm, hεorder.trans
    (Nat.add_le_add_right (Nat.floor_mono (inv_anti₀ hεc hεc₀)) 1)⟩

private theorem hasLinkedCanonicalWindow_of_high_order_finite_metric_stage
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u})
    {ι : Type} [Finite ι] {precision : ι → ℝ}
    (hδ : ∀ j, 0 < precision j)
    (f : ∀ j : ι, bufferedCylinder (precision j) → P.Carrier)
    (hf : ∀ j, _root_.Topology.IsOpenEmbedding (f j))
    (hdisj : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
    (hs : ∀ j, IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) Background.ThreeModel ∞ (f j))
    (R : Set (ConnectedComponents (cutCore f)))
    {t₀ t₁ : ℝ} {fixed : StaticCap.StaticCapScaffold} {D ε : ℝ} {m : ℕ} (hD : 0 < D) :
    letI : LocallyPathConnectedSpace P.Carrier :=
      originalModel_locallyPathConnected Background.ThreeModel finrank_threeSpace_eq_three
    let Q := FiniteCapQuotient transitionEnd_pos hδ f
      (fun j => (hf j).injective) hdisj
    let Ret := finiteCapRetained transitionEnd_pos hδ f hf hdisj R
    let Bidx := {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}
    letI : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Q :=
      finiteCapChartedSpace Background.ThreeModel finrank_threeSpace_eq_three transitionEnd_pos hδ f hf hdisj
    letI : IsManifold Background.ThreeModel ∞ Q :=
      finiteCapQuotient_isManifold finrank_threeSpace_eq_three transitionEnd_pos hδ f hf hdisj hs
    letI : T2Space Q := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
    letI : CompactSpace Q := finiteCapQuotient_compactSpace transitionEnd_pos hδ f hf hdisj
    letI : CompactSpace Ret :=
      (finiteCapRetained_discarded_compactSpace transitionEnd_pos hδ f hf hdisj R).1
    ∀ (oRet : SmoothOrientation Background.ThreeModel Ret)
      (G : P.IncomingSlab t₀ t₁)
      (L : G.TerminalLimitMetric)
      (E : EventData.MetricCutCapEvent P
        (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Ret oRet) t₀ t₁),
      E.incoming = G → HEq E.terminal L →
      ∀ (hRet : MapsTo (Subtype.val : cutCore f → P.Carrier) (retainedCore f R)
          {x : P.Carrier | x ∈ G.terminalRegularRegion})
        (c : ℝ) (hc : 4 ≤ c) (x₀ : ι → G.terminalRegularOpen) (order : ι → ℕ)
        (d₀ : ∀ i, normalizedDatum L.metric (x₀ i) (precision i) (order i))
        (hOriginal : ∀ i, f i = neckAmbientMap G.terminalRegularOpen (d₀ i))
        (k' : Bidx → ℕ)
        (hrec : ∀ b : Bidx, (c * precision b.val.1)⁻¹ + 1 ≤ (precision b.val.1)⁻¹)
        (d : ∀ b : Bidx, normalizedDatum L.metric
          ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2)) (c * precision b.val.1) (k' b))
        (hmap : ∀ b : Bidx, (d b).map =
          (d₀ b.val.1).recenteringMap (cuttingSign_sq b.val.2) (hrec b))
        (hside : ∀ b : Bidx, (d b).retainedSide = true)
        (w : ∀ b : Bidx,
          CanonicalStaticInsertionWitness (d b) fixed.collarLength fixed.collar_pos D m ε)
        (K : ι → ℕ),
        (∀ i, ∃ dH : normalizedDatum L.metric (x₀ i) (precision i) (K i),
          dH.map = (d₀ i).map ∧ dH.retainedSide = (d₀ i).retainedSide) →
        (∀ i (dH : normalizedDatum L.metric (x₀ i) (precision i) (K i))
          (σ : ℝ) (hσ : σ ^ 2 = 1),
          ∃ hfit : (c * precision i)⁻¹ + 1 ≤ (precision i)⁻¹,
            ∃ dR : normalizedDatum L.metric (dH.offsetPoint hσ) (c * precision i) (K i),
              dR.map = dH.recenteringMap hσ hfit ∧ dR.retainedSide = true ∧
              |metricScalarAt L.metric (dH.offsetPoint hσ) /
                metricScalarAt L.metric (x₀ i) - 1| ≤ c * precision i) →
        (∀ b : Bidx, k' b ≤ K b.val.1) →
        (∀ b : Bidx, 2 * ⌊(c * precision b.val.1)⁻¹⌋₊ ≤ K b.val.1) →
        E.outputMetric = finiteFullPreparedMetric Background.ThreeModel hδ f hf hdisj hs
          G.terminalRegularOpen L.metric R hRet c hc x₀ order d₀
          hOriginal hrec d hmap hside w →
        ∀ (e : E.RetainedBoundaryIndex ≃ Bidx)
          (S : ∀ b : E.RetainedBoundaryIndex, E.PresentedStaticCap fixed D m ε b),
          (∀ b, c * precision (e b).val.1 ≤ (S b).delta) →
          (∀ b, (S b).neck.scale = metricScalarAt L.metric
            ((d₀ (e b).val.1).offsetPoint (cuttingSign_sq (e b).val.2))) →
          (∀ b z, (S b).window z =
            finiteFullWitnessMap Background.ThreeModel finrank_threeSpace_eq_three transitionEnd_pos
              hδ f hf hdisj hs R c hc (e b) ((w (e b)).window z)) →
          (∀ b (z : ThreeBall), ∃ u : StaticCap.standardCapWindow D, ‖u.val‖ ≤ transitionEnd ∧
            (S b).window u = (S b).inclusion ((S b).witness.cap z)) →
          ∀ b, (S b).hasLinkedCanonicalWindow := by
  classical
  intro Q Ret Bidx oRet G L E hG hL hRet c hc x₀ order d₀ hOriginal k' hrec d hmap hside
    w K hhigh hrecenter hkK hK hOutput e S hSδ hscale hwindow hcap
  choose dH hdH _ using hhigh
  choose hfitR dR hRmap hRside _ using fun j (side : Bool) =>
    hrecenter j (dH j) (Topology.boolSign side) (cuttingSign_sq side)
  choose dU wU hwU using fun b : Bidx =>
    Surgery.Topology.exists_linked_upgrade (d₀ b.val.1) (dH b.val.1) (hdH b.val.1) (cuttingSign_sq b.val.2)
      (hrec b) (d b) (hmap b) (hside b) (hkK b)
      (dR b.val.1 b.val.2) (hRmap b.val.1 b.val.2) (hRside b.val.1 b.val.2) hD (w b)
  exact Surgery.Topology.hasLinkedCanonicalWindow_of_finite_metric_stage P hδ f hf hdisj hs R oRet G L E
    hG hL hRet c hc x₀ order d₀ hOriginal k' hrec d hmap hside w
    (fun b => K b.val.1) dU wU hwU hK hOutput e S hSδ hscale hwindow hcap

private theorem hasUniformDistanceScalar_of_terminal_window_data
    {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} (E : EventData.MetricCutCapEvent P Q a s)
    (G : P.IncomingSlab a s) (L : G.TerminalLimitMetric)
    (hG : E.incoming = G) (hL : HEq E.terminal L)
    {Bidx : Type} {precision : ℝ} (hprecision : 0 < precision)
    {fixed : StaticCap.StaticCapScaffold} {D accuracy : ℝ} {m : ℕ} {Cdist : ℝ≥0}
    (W : Bidx → InsertionQuotient (inv_pos.mpr hprecision) → Q.Carrier)
    (S : ∀ b : E.RetainedBoundaryIndex, E.PresentedStaticCap fixed D m accuracy b)
    (oldRange : Set Q.Carrier)
    (hfactory :
      ∀ (xB : Bidx → E.incoming.terminalRegularOpen) (kB : Bidx → ℕ)
        (dB : ∀ b, normalizedDatum E.terminal.metric (xB b) precision (kB b))
        (wB : ∀ b, CanonicalStaticInsertionWitness (dB b)
          fixed.collarLength fixed.collar_pos D m accuracy)
        (eB : E.RetainedBoundaryIndex ≃ Bidx),
      range E.oldOutput = oldRange →
      (∀ b (z : StaticCap.standardCapWindow D), (S b).window z = W (eB b) ((wB (eB b)).window z)) →
      E.HasUniformDistanceScalar Cdist)
    (xB : Bidx → G.terminalRegularOpen) (kB : Bidx → ℕ)
    (dB : ∀ b, normalizedDatum L.metric (xB b) precision (kB b))
    (wB : ∀ b, CanonicalStaticInsertionWitness (dB b)
      fixed.collarLength fixed.collar_pos D m accuracy)
    (eB : E.RetainedBoundaryIndex ≃ Bidx)
    (hOld : range E.oldOutput = oldRange)
    (hwindow : ∀ b (z : StaticCap.standardCapWindow D),
      (S b).window z = W (eB b) ((wB (eB b)).window z)) :
    E.HasUniformDistanceScalar Cdist := by
  cases hG
  cases eq_of_heq hL
  exact hfactory xB kB dB wB eB hOld hwindow

section

variable (Cdist : ℝ≥0)

private abbrev distanceFactoryContract : Prop :=
  ∀ (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) {ι : Type} [Fintype ι] {precision : ι → ℝ}
    (hδ : ∀ j, 0 < precision j)
    (f : ∀ j : ι, bufferedCylinder (precision j) → P.Carrier)
    (hf : ∀ j, _root_.Topology.IsOpenEmbedding (f j))
    (hdisj : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
    (hs : ∀ j, IsLocalDiffeomorph StaticCap.NeckCylinderModel Background.ThreeModel ∞ (f j))
    (R : Set (ConnectedComponents (cutCore f))) (c : ℝ) (hc : 4 ≤ c),
  letI : LocallyPathConnectedSpace P.Carrier :=
    originalModel_locallyPathConnected Background.ThreeModel finrank_threeSpace_eq_three
  let Qcap := FiniteCapQuotient DifferentialGeometry.Geometry.Neck.transitionEnd_pos hδ f
    (fun j => (hf j).injective) hdisj
  let Ret := finiteCapRetained DifferentialGeometry.Geometry.Neck.transitionEnd_pos hδ f hf hdisj R
  let Bidx := {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}
  letI : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Qcap := finiteCapChartedSpace Background.ThreeModel
    finrank_threeSpace_eq_three DifferentialGeometry.Geometry.Neck.transitionEnd_pos hδ f hf hdisj
  letI : IsManifold Background.ThreeModel ∞ Qcap := finiteCapQuotient_isManifold
    finrank_threeSpace_eq_three DifferentialGeometry.Geometry.Neck.transitionEnd_pos hδ f hf hdisj hs
  letI : T2Space Qcap := finiteCapQuotient_t2Space
    DifferentialGeometry.Geometry.Neck.transitionEnd_pos hδ f hf hdisj
  letI : CompactSpace Ret := (finiteCapRetained_discarded_compactSpace
    DifferentialGeometry.Geometry.Neck.transitionEnd_pos hδ f hf hdisj R).1
  ∀ (oRet : SmoothOrientation Background.ThreeModel Ret) {a s : ℝ}
    (E : EventData.MetricCutCapEvent P (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Ret oRet) a s)
    {fixed : StaticCap.StaticCapScaffold} {D η : ℝ} {m : ℕ}
    (S : ∀ b : E.RetainedBoundaryIndex, E.PresentedStaticCap fixed D m η b),
  E.old = E.transition.trace.retainedCore →
  (∀ b, (S b).witness.HasRadialCoordinates) →
  (∀ b, (S b).hasCanonicalWindow) → η ≤ 1 / 2 → DifferentialGeometry.Geometry.Neck.standardCapL + 1 ≤ D →
  ∀ (xB : Bidx → E.incoming.terminalRegularOpen) (kB : Bidx → ℕ)
    (d : ∀ b : Bidx, normalizedDatum E.terminal.metric (xB b)
      (c * precision b.val.1) (kB b))
    (w : ∀ b : Bidx, StandardCap.CanonicalStaticInsertionWitness (d b)
      fixed.collarLength fixed.collar_pos D m η)
    (eB : E.RetainedBoundaryIndex ≃ Bidx),
  range E.oldOutput = range (finiteRetainedCoreInclusion
    DifferentialGeometry.Geometry.Neck.transitionEnd_pos hδ f hf hdisj R) →
  (∀ (b : E.RetainedBoundaryIndex) (x : StaticCap.standardCapWindow D),
    (S b).window x = finiteFullWitnessMap Background.ThreeModel finrank_threeSpace_eq_three
      DifferentialGeometry.Geometry.Neck.transitionEnd_pos hδ f hf hdisj hs R c hc (eB b) ((w (eB b)).window x)) →
  E.HasUniformDistanceScalar Cdist

variable (c : ℝ)

variable (δrec : ℝ)

variable (hc : 4 ≤ c)

private abbrev recenteringContract : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
    (H : Type) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric I M) (x₀ : M) (δ : ℝ) (k : ℕ)
    (d : normalizedDatum g x₀ δ k), 2 ≤ k → δ ≤ δrec →
    ∀ (σ : ℝ) (hσ : σ ^ 2 = 1),
      ∃ hfit : (c * δ)⁻¹ + 1 ≤ δ⁻¹,
        ∃ d' : normalizedDatum g (d.offsetPoint hσ) (c * δ) k,
          d'.map = d.recenteringMap hσ hfit ∧ d'.retainedSide = true ∧
          |metricScalarAt g (d.offsetPoint hσ) / metricScalarAt g x₀ - 1| ≤ c * δ

variable (C : ℕ → ℝ)

variable (hC : ∀ (j : ℕ), 0 < C j)

variable (A : ℝ)

variable (hA : 0 < A)

variable (δcap : ℝ)

private abbrev capScalarFactoryContract : Prop :=
    ∀ {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}},
    ∀ {ι : Type} [Fintype ι] {precision : ι → ℝ}
      (hδ : ∀ i, 0 < precision i) (hδ1 : ∀ i, precision i < 1)
      (f : ∀ i : ι, bufferedCylinder (precision i) → P.Carrier)
      (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
      (hdisj : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
      (hs : ∀ i, IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) Background.ThreeModel ∞ (f i))
      (R : Set (ConnectedComponents (cutCore f)))
      (hnontrivial : Nonempty ι ∨ Nonempty (retainedCore f Rᶜ))
      {t₀ t₁ D ε : ℝ} {m : ℕ},
    let Bidx := {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}
    let Q := FiniteCapQuotient transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj
    letI : LocallyPathConnectedSpace P.Carrier :=
      originalModel_locallyPathConnected Background.ThreeModel finrank_threeSpace_eq_three
    let Ret := finiteCapRetained transitionEnd_pos hδ f hf hdisj R
    let Disc := finiteCapDiscarded transitionEnd_pos hδ f hf hdisj R
  letI : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Q :=
    finiteCapChartedSpace Background.ThreeModel finrank_threeSpace_eq_three transitionEnd_pos hδ f hf hdisj
  letI : IsManifold Background.ThreeModel ∞ Q :=
    finiteCapQuotient_isManifold finrank_threeSpace_eq_three transitionEnd_pos hδ f hf hdisj hs
  letI : T2Space Q := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
  letI : CompactSpace Q := finiteCapQuotient_compactSpace transitionEnd_pos hδ f hf hdisj
  letI : CompactSpace Ret :=
    (finiteCapRetained_discarded_compactSpace transitionEnd_pos hδ f hf hdisj R).1
  letI : CompactSpace Disc :=
    (finiteCapRetained_discarded_compactSpace transitionEnd_pos hδ f hf hdisj R).2
  ∀ (oQ : SmoothOrientation Background.ThreeModel Q) (oRet : SmoothOrientation Background.ThreeModel Ret)
    (oDisc : SmoothOrientation Background.ThreeModel Disc)
    (E : EventData.MetricCutCapEvent P
      (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Ret oRet) t₀ t₁)
    (B : (ι × Bool) → ThreeBall ≃ₜ ThreeBall)
    (a : (ι × Bool) → DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 ≃ₜ DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2)
    (hboundary : ∀ b y, B b (sphereToThreeBall y) = sphereToThreeBall (a b y)),
    E.discarded = DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Disc oDisc →
    E.capped = DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Q oQ →
    HEq E.transition.trace
      ((DifferentialGeometry.Topology.ThreeManifold.CutCapTopology.ofBufferedFiniteCaps transitionEnd_pos hδ hδ1 f hf hdisj R
        hnontrivial).reparametrizeCaps B a hboundary) →
    ∀ (U : Opens P.Carrier) (g : SmoothRiemannianMetric Background.ThreeModel U)
      (hRet : MapsTo (Subtype.val : cutCore f → P.Carrier) (retainedCore f R)
        U)
      (c : ℝ) (hc : 4 ≤ c) (x₀ : ι → U) (order : ι → ℕ)
      (d₀ : ∀ i, normalizedDatum g (x₀ i) (precision i) (order i))
      (hOriginal : ∀ i, f i = neckAmbientMap U (d₀ i))
      (k' : Bidx → ℕ)
      (hrec : ∀ b : Bidx, (c * precision b.val.1)⁻¹ + 1 ≤ (precision b.val.1)⁻¹)
      (d : ∀ b : Bidx, normalizedDatum g
        ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2)) (c * precision b.val.1) (k' b))
      (hmap : ∀ b : Bidx, (d b).map =
        (d₀ b.val.1).recenteringMap (cuttingSign_sq b.val.2) (hrec b))
      (hside : ∀ b : Bidx, (d b).retainedSide = true)
      (w : ∀ b : Bidx,
        CanonicalStaticInsertionWitness (d b) A hA D m ε),
      (∀ b : Bidx, c * precision b.val.1 ≤ δcap) →
      (∀ b : Bidx, 2 ≤ k' b) →
      ∀ Qmin : ℝ,
      (∀ b : Bidx, Qmin ≤ metricScalarAt g ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2))) →
      E.outputMetric = finiteFullPreparedMetric Background.ThreeModel hδ f hf hdisj hs
        U g R hRet c hc x₀ order d₀
        hOriginal hrec d hmap hside w →
      ∀ q ∈ E.capRegion, Qmin / 2 ≤ metricScalarAt E.outputMetric q

variable (Dcap : ℝ)

variable (hDcap : 0 < Dcap)

variable (m : ℕ)

variable (accuracy : ℝ)

variable (haccuracy : 0 < accuracy)

variable (δ : ℝ)

variable (hδ : 0 < δ)

variable (hδ1 : δ < 1)

variable (hδrec : δ ≤ δrec)

variable {D : OneStepIncoming.{u}}

variable {ε : ℝ}

variable {Λ : ℝ}

variable (P : TerminalCorePresentation D ε Λ)

variable {εc : ℝ}

variable (hεorder : 2 * ⌊δ⁻¹⌋₊ + 4 ≤ ⌊εc⁻¹⌋₊ + 1)

variable (coreBound : ℝ)

variable (hρ : 0 < D.parameters.neckRadius D.endTime)

variable (Q : ℝ)

variable (hQ : 0 < Q)

variable (hr : Real.sqrt Q⁻¹ < δ ^ 2 * D.parameters.neckRadius D.endTime)

variable (n : ℕ)

variable (x₀ : Fin n → D.slab.terminalRegularOpen)

variable (d : ∀ j : Fin n, normalizedDatum D.terminal.metric (x₀ j) δ (m + 6))

variable (hscaleOrig : ∀ j, metricScalarAt D.terminal.metric (x₀ j) = Q)

variable (f : Fin n → bufferedCylinder δ → D.stage.Carrier)

variable (hOriginal : ∀ j, f j = neckAmbientMap D.slab.terminalRegularOpen (d j))

variable (hf : ∀ j, _root_.Topology.IsOpenEmbedding (f j))

variable (hd : Pairwise fun i j => Disjoint (range (f i)) (range
    (f j)))

variable (hlocal : ∀ j, IsLocalDiffeomorph StaticCap.NeckCylinderModel Background.ThreeModel ∞ (f j))

variable (R : Set (ConnectedComponents (cutCore f)))

variable (hRet : MapsTo (Subtype.val : cutCore f → D.stage.Carrier) (retainedCore
    f R) D.slab.terminalRegularOpen)

variable (hsublevel : R ⊆ scalarSublevelComponents D.slab.terminalRegularOpen D.terminal.metric
    f (P.coreRadius ^ 2)⁻¹)

variable (hboundRet : ∀ p : retainedCore f R, metricScalarAt D.terminal.metric
    (retainedCoreDomainMap f R D.slab.terminalRegularOpen hRet p) ≤ max coreBound
    (3 * Q))

variable (horiginal :
  ∃ (δOriginal : Fin n → ℝ)
    (kOriginal : Fin n → ℕ)
    (NOriginal : ∀ j, StaticCap.NormalizedNeck D.terminal.metric
      (δOriginal j) (kOriginal j))
    (hδOriginal : ∀ j, δOriginal j ≤ δ)
    (rotation : Fin n →
      DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗᵢ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
    (hmark : ∀ j,
      DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) (rotation j) spherePoint =
      ((NOriginal j).monoDelta (hδOriginal j) hδ1).sphereMark)
    (side : Fin n → Bool)
    (horder : ∀ j, m + 6 ≤ kOriginal j),
    (∀ j, (NOriginal j).center = x₀ j ∧
      (NOriginal j).scale = Q ∧ δOriginal j ≤ 2 * εc ∧
      ⌊εc⁻¹⌋₊ + 1 ≤ kOriginal j) ∧
    (∀ j, LinearMap.det (rotation j).toLinearMap = 1) ∧
    ∀ j, HEq (d j)
      ((((NOriginal j).monoDelta (hδOriginal j) hδ1).rotatedDatum
        (rotation j) (hmark j) (side j)).oriented.lowerOrder (horder j)))

variable (hone : ∀ j, cuttingSphereComponent (fun j => (d j).precision_pos) f hf
    hd (j, true) ∈ R ∧ cuttingSphereComponent (fun j => (d j).precision_pos) f hf
    hd (j, false) ∉ R)

variable (hprotected : ∀ x : D.slab.terminalRegularOpen, metricScalarAt D.terminal.metric x ≤
    (P.coreRadius ^ 2)⁻¹ → x.val ∈ interior ((Subtype.val : cutCore f →
    D.stage.Carrier) '' retainedCore f R))

private abbrev finiteMetricEventResult : Prop :=
  let precision : Fin n → ℝ := fun _ => δ
  let hδall : ∀ j, 0 < precision j := fun _ => hδ
  let hnontrivial := D.slab.nonempty_cut_or_discardedCore_of_singularEndpoint D.singular f R hRet
  let Bidx := {b : Fin n × Bool // cuttingSphereComponent hδall f hf hd b ∈ R}
  let Qcap := FiniteCapQuotient transitionEnd_pos hδall f (fun i => (hf i).injective) hd
  letI : SecondCountableTopology D.stage.Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace D.stage.Carrier
  letI : SigmaCompactSpace D.slab.terminalRegularOpen := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen Background.ThreeModel
      D.slab.terminalRegularOpen.isOpen)
  letI : LocallyPathConnectedSpace D.stage.Carrier :=
    originalModel_locallyPathConnected Background.ThreeModel finrank_threeSpace_eq_three
  let Ret := finiteCapRetained transitionEnd_pos hδall f hf hd R
  let Disc := finiteCapDiscarded transitionEnd_pos hδall f hf hd R
  letI : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Qcap :=
    finiteCapChartedSpace Background.ThreeModel finrank_threeSpace_eq_three transitionEnd_pos hδall f hf hd
  letI : IsManifold Background.ThreeModel ∞ Qcap :=
    finiteCapQuotient_isManifold finrank_threeSpace_eq_three transitionEnd_pos hδall f hf hd hlocal
  letI : T2Space Qcap := finiteCapQuotient_t2Space transitionEnd_pos hδall f hf hd
  letI : CompactSpace Qcap := finiteCapQuotient_compactSpace transitionEnd_pos hδall f hf hd
  letI : CompactSpace Ret :=
    (finiteCapRetained_discarded_compactSpace transitionEnd_pos hδall f hf hd R).1
  letI : CompactSpace Disc :=
    (finiteCapRetained_discarded_compactSpace transitionEnd_pos hδall f hf hd R).2
  ∃ (oQ : SmoothOrientation Background.ThreeModel Qcap) (oRet : SmoothOrientation Background.ThreeModel Ret)
    (oDisc : SmoothOrientation Background.ThreeModel Disc)
    (F : (Fin n × Bool) → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗᵢ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
    (B : (Fin n × Bool) → ThreeBall ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ThreeBall)
    (aCap : (Fin n × Bool) → DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2)
    (hboundary : ∀ b y, B b (sphereToThreeBall y) = sphereToThreeBall (aCap b y)),
    (∀ b, F b = LinearIsometryEquiv.refl ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ∨ F b = LinearIsometryEquiv.neg ℝ) ∧
    (∀ b x, (B b x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) = F b x) ∧
  ∃ E : EventData.MetricCutCapEvent D.stage
    (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Ret oRet) D.startTime D.endTime,
    E.discarded = DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Disc oDisc ∧
    E.capped = DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Qcap oQ ∧
    HEq E.transition.trace
      ((DifferentialGeometry.Topology.ThreeManifold.CutCapTopology.ofBufferedFiniteCaps transitionEnd_pos hδall
        (fun i => (d i).precision_lt_one) f hf hd R hnontrivial).reparametrizeCaps
          (fun b => (B b).toHomeomorph) (fun b => (aCap b).toHomeomorph) hboundary) ∧
    E.transition.trace.tubes = DifferentialGeometry.Topology.ThreeManifold.TubeSystem.ofBufferedCharts hδall
      (fun i => (d i).precision_lt_one) f hf hd ∧
    E.incoming = D.slab ∧ HEq E.terminal D.terminal ∧
    E.old = E.transition.trace.retainedCore ∧ E.transition.boundaryFrameReversing ∧
    (∀ a : ℝ, 0 < a →
      (∀ x : E.incoming.terminalRegularOpen, Surgery.Topology.InFixedHamiltonIveyRegion E.terminal.metric a x) →
      ∀ x : Ret, Surgery.Topology.InFixedHamiltonIveyRegion E.outputMetric a x) ∧
    (∀ L₀ : ℝ, L₀ ≤ 0 →
      (∀ x : E.incoming.terminalRegularOpen, L₀ ≤ metricScalarAt E.terminal.metric x) →
      ∀ x : Ret, L₀ ≤ metricScalarAt E.outputMetric x) ∧
    (∃ K : Set D.slab.terminalRegularOpen, IsCompact K ∧
      riemannianVolumeMeasure Background.ThreeModel
        (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Ret oRet).Carrier
        E.outputMetric univ + ENNReal.ofReal
          ((Nat.card E.transition.trace.tubes.Index : ℝ) * Q ^ (-3 / 2 : ℝ)) ≤
      riemannianVolumeMeasure Background.ThreeModel D.slab.terminalRegularOpen D.terminal.metric K) ∧
  ∃ hrec : ∀ b : Bidx, (c * precision b.val.1)⁻¹ + 1 ≤ (precision b.val.1)⁻¹,
  ∃ dCap : ∀ b : Bidx, normalizedDatum D.terminal.metric
    ((d b.val.1).offsetPoint (cuttingSign_sq b.val.2)) (c * precision b.val.1) (m + 4),
  ∃ hmap : ∀ b : Bidx, (dCap b).map =
    (d b.val.1).recenteringMap (cuttingSign_sq b.val.2) (hrec b),
  ∃ hside : ∀ b : Bidx, (dCap b).retainedSide = true,
  ∃ w : ∀ b : Bidx, CanonicalStaticInsertionWitness (dCap b) A hA Dcap m accuracy,
    E.outputMetric = finiteFullPreparedMetric Background.ThreeModel hδall f hf hd hlocal
      D.slab.terminalRegularOpen D.terminal.metric R hRet c hc x₀ (fun _ => m + 6) d
      hOriginal hrec dCap hmap hside w ∧
    (∀ b : Bidx, |metricScalarAt D.terminal.metric ((d b.val.1).offsetPoint (cuttingSign_sq b.val.2)) /
      metricScalarAt D.terminal.metric (x₀ b.val.1) - 1| ≤ c * precision b.val.1) ∧
    (∀ b : Bidx, DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticInsertionAdditionalProperties C (w b)) ∧
    (∀ b : Bidx, c * precision b.val.1 ≤ δcap) ∧
    ∀ b : Bidx, Q / 2 ≤
      metricScalarAt D.terminal.metric ((d b.val.1).offsetPoint (cuttingSign_sq b.val.2))

include Cdist c δrec hc C hC A hA δcap Dcap hDcap m accuracy haccuracy δ hδ hδ1 hδrec D ε Λ P εc
    hεorder coreBound hρ Q hQ hr n x₀ d hscaleOrig f hOriginal hf hd hlocal R hRet hsublevel
    hboundRet horiginal hone hprotected

private theorem exists_prepared_event_of_finite_data
    (distanceFactory : distanceFactoryContract.{u} (Cdist := Cdist))
    (hrecAll : recenteringContract.{u} (c := c) (δrec := δrec))
    (hcapScalar : capScalarFactoryContract.{u} (A := A) (hA := hA) (δcap := δcap))
    (hevent : finiteMetricEventResult.{u} (c := c) (hc := hc) (C := C) (A := A) (hA := hA) (δcap := δcap) (Dcap := Dcap) (m := m) (accuracy := accuracy) (δ := δ) (hδ := hδ) (D := D) (Q := Q) (n := n) (x₀ := x₀) (d := d) (hOriginal := hOriginal) (hf := hf) (hd := hd) (hlocal := hlocal) (R := R) (hRet := hRet) (f := f)) :
  ∃ (Qout : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u})
    (E : EventData.MetricCutCapEvent D.stage Qout D.startTime D.endTime)
    (p : Surgery.Topology.CutoffParameters)
    (N : E.transition.trace.tubes.Index → StaticCap.NormalizedNeck E.terminal.metric δ
      (max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4))),
    0 < Q ∧ E.incoming = D.slab ∧ HEq E.terminal D.terminal ∧
    E.old = E.transition.trace.retainedCore ∧ E.transition.boundaryFrameReversing ∧
    p.delta = (fun _ => δ) ∧ p.protectedRadius = (fun _ => P.coreRadius) ∧
    p.neckRadius = (fun _ => D.parameters.neckRadius D.endTime) ∧
    p.fixed = StaticCap.StaticCapScaffold.ofCollarLength A hA ∧ p.modelOrder = m ∧
    p.modelRadius = Dcap ∧ p.modelAccuracy = accuracy ∧ p.recenterConstant = c ∧
    Real.sqrt Q⁻¹ < (p.delta D.endTime)^2 * p.neckRadius D.endTime ∧
    (∃ Kvol : Set D.slab.terminalRegularOpen, IsCompact Kvol ∧
      riemannianVolumeMeasure Background.ThreeModel Qout.Carrier E.outputMetric univ + ENNReal.ofReal
        ((Nat.card E.transition.trace.tubes.Index : ℝ) * Q ^ (-3 / 2 : ℝ)) ≤
      riemannianVolumeMeasure Background.ThreeModel D.slab.terminalRegularOpen D.terminal.metric Kvol) ∧
    (p.modelAccuracy ≤ 1 / 2 → DifferentialGeometry.Geometry.Neck.standardCapL + 1 ≤ p.modelRadius →
      E.HasUniformDistanceScalar Cdist) ∧
    (∀ q ∈ E.capRegion, Q / 4 ≤ metricScalarAt E.outputMetric q) ∧
    (∀ q, metricScalarAt E.outputMetric q ≤ max coreBound ((max 3 (2 * C 0)) * Q)) ∧
    ∃ F : PreparedCutoffEventGeometry E p δ (Real.sqrt Q⁻¹)
      (max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4)), PreparedCutoffEventGeometry.neck F = N ∧
      (transitionEnd < p.modelRadius + 1 →
        ∀ b, (PreparedCutoffEventGeometry.static F b).hasLinkedCanonicalWindow) ∧
      (∀ b, (PreparedCutoffEventGeometry.static F b).witness.HasRadialCoordinates) ∧
      ∃ (n : ℕ) (δOriginal : Fin n → ℝ) (kOriginal : Fin n → ℕ)
        (NOriginal : ∀ j, StaticCap.NormalizedNeck E.terminal.metric (δOriginal j) (kOriginal j))
        (hδOriginal : ∀ j, δOriginal j ≤ δ)
        (rotation : Fin n → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗᵢ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
        (hmark : ∀ j, DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) (rotation j)
          spherePoint = (NOriginal j).sphereMark)
        (side : Fin n → Bool)
        (horder : ∀ j, max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4) ≤ kOriginal j)
        (hδ1 : δ < 1) (e : Fin n ≃ E.transition.trace.tubes.Index),
        (∀ j, (NOriginal j).scale = Q) ∧
        (∀ j, δOriginal j ≤ 2 * εc ∧ ⌊εc⁻¹⌋₊ + 1 ≤ kOriginal j) ∧
        (∃ (x₀ : Fin n → D.slab.terminalRegularOpen)
          (d₀ : ∀ j, normalizedDatum D.terminal.metric (x₀ j) δ (p.modelOrder + 6)),
          let hδ := fun j => (d₀ j).precision_pos
          let f := fun j => neckAmbientMap D.slab.terminalRegularOpen (d₀ j)
          ∃ (hf : ∀ j, _root_.Topology.IsOpenEmbedding (f j))
            (hd : Pairwise fun j k => Disjoint (range (f j)) (range (f k)))
            (hs : ∀ j, IsLocalDiffeomorph StaticCap.NeckCylinderModel Background.ThreeModel ∞ (f j))
            (R : Set (ConnectedComponents (cutCore f)))
            (hRet : MapsTo (Subtype.val : cutCore f → D.stage.Carrier)
              (retainedCore f R) D.slab.terminalRegularOpen),
            let Bidx := {b : Fin n × Bool // cuttingSphereComponent hδ f hf hd b ∈ R}
            ∃ (hrec : ∀ _ : Bidx, (p.recenterConstant * δ)⁻¹ + 1 ≤ δ⁻¹)
              (dCap : ∀ b : Bidx, normalizedDatum D.terminal.metric
                ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2))
                (p.recenterConstant * δ) (p.modelOrder + 4))
              (hmap : ∀ b, (dCap b).map =
                (d₀ b.val.1).recenteringMap (cuttingSign_sq b.val.2) (hrec b))
              (hside : ∀ b, (dCap b).retainedSide = true)
              (w : ∀ b, CanonicalStaticInsertionWitness (dCap b)
                p.fixed.collarLength p.fixed.collar_pos p.modelRadius
                p.modelOrder p.modelAccuracy),
              let Qcap := FiniteCapQuotient transitionEnd_pos hδ f
                (fun j => (hf j).injective) hd
              letI : LocallyPathConnectedSpace D.stage.Carrier :=
                originalModel_locallyPathConnected Background.ThreeModel finrank_threeSpace_eq_three
              let Ret := finiteCapRetained transitionEnd_pos hδ f hf hd R
              letI : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Qcap := finiteCapChartedSpace Background.ThreeModel
                finrank_threeSpace_eq_three transitionEnd_pos hδ f hf hd
              letI : IsManifold Background.ThreeModel ∞ Qcap := finiteCapQuotient_isManifold
                finrank_threeSpace_eq_three transitionEnd_pos hδ f hf hd hs
              letI : T2Space Qcap := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hd
              letI : CompactSpace Qcap := finiteCapQuotient_compactSpace
                transitionEnd_pos hδ f hf hd
              letI : CompactSpace Ret :=
                (finiteCapRetained_discarded_compactSpace transitionEnd_pos hδ f hf hd R).1
              ∃ oRet : SmoothOrientation Background.ThreeModel Ret,
                Qout = DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Ret oRet ∧
              (∀ j, metricScalarAt D.terminal.metric (x₀ j) = Q) ∧
              (∀ b : Bidx,
                |metricScalarAt D.terminal.metric
                  ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2)) /
                    metricScalarAt D.terminal.metric (x₀ b.val.1) - 1| ≤
                  p.recenterConstant * δ) ∧
              HEq E.outputMetric
                (finiteFullPreparedMetric Background.ThreeModel hδ f hf hd hs
                  D.slab.terminalRegularOpen D.terminal.metric R hRet
                  p.recenterConstant p.recenterConstant_ge_four x₀
                  (fun _ => p.modelOrder + 6) d₀ (fun _ => rfl)
                  hrec dCap hmap hside w) ∧
              HEq (range E.oldOutput)
                (range (finiteRetainedCoreInclusion transitionEnd_pos hδ f hf hd R)) ∧
              ∃ (S : ∀ b : E.RetainedBoundaryIndex,
                  E.PresentedStaticCap p.fixed p.modelRadius p.modelOrder p.modelAccuracy b)
                (eB : E.RetainedBoundaryIndex ≃ Bidx),
                PreparedCutoffEventGeometry.static F = S ∧ (∀ b, HEq b.val (eB b).val) ∧
                (∀ b, HEq (S b).neck
                  (dCap (eB b)).oriented.toNormalizedNeck) ∧
                (∀ b, (S b).neck.scale =
                  metricScalarAt D.terminal.metric
                    ((d₀ (eB b).val.1).offsetPoint (cuttingSign_sq (eB b).val.2))) ∧
                (∀ b (z : StaticCap.standardCapWindow p.modelRadius),
                  HEq ((S b).inclusion ((S b).witness.window z))
                    (finiteFullWitnessMap Background.ThreeModel finrank_threeSpace_eq_three
                      transitionEnd_pos hδ f hf hd hs R p.recenterConstant
                      p.recenterConstant_ge_four (eB b) ((w (eB b)).window z))) ∧
                (∀ b, (S b).witness.HasRadialCoordinates) ∧
                (transitionEnd < p.modelRadius + 1 → ∀ b (z : ThreeBall),
                  ∃ u : StaticCap.standardCapWindow p.modelRadius, ‖u.val‖ ≤ transitionEnd ∧
                    HEq (finiteFullWitnessMap Background.ThreeModel finrank_threeSpace_eq_three
                      transitionEnd_pos hδ f hf hd hs R p.recenterConstant
                      p.recenterConstant_ge_four (eB b) ((w (eB b)).window u))
                      ((S b).inclusion ((S b).witness.cap z)))) ∧
        ∀ j, PreparedCutoffEventGeometry.neck F (e j) =
          ((((NOriginal j).monoDelta (hδOriginal j) hδ1).rotatedDatum (rotation j) (hmark j)
            (side j)).oriented).toNormalizedNeck.lowerOrder (horder j) := by
  refine Classical.byContradiction fun hcon => ?_
  obtain rfl : f = _ := funext hOriginal
  obtain ⟨oQ, oRet, oDisc, rotationCap, B, aCap, hboundary, hchoice, hB, E,
    hDisc, hCap, htrace, htubes, hG, hL, hOld, hBoundary, hpin, hfloor, hvol,
    hrec, dCap, hcapMap, hcapSide, w, hOutput, hratio, hw, hcapPrecision, hlow⟩ := hevent
  obtain ⟨δOrig, kOrig, NOrig, hδOrig, rotation, hmark, side, horder, hdata, hdet, hdatum⟩ :=
    horiginal
  have hk := fun j => max_le (horder j) (hεorder.trans (hdata j).2.2.2)
  let Nhigh := fun j => orientedRotatedNeck (NOrig j) (hδOrig j) hδ1 (rotation j) (hmark j) (side j) (hk j)
  have hNdata (j) := orientedRotatedNeck_eq_datum_chart (NOrig j) (hδOrig j) hδ1
    (rotation j) (hmark j) (side j) (hk j) (horder j) (hdata j).1 (d j) (hdatum j)
  let p : Surgery.Topology.CutoffParameters := cutoffParametersOfFiniteCap δ hδ hδ1 _ hρ P.coreRadius P.coreRadius_pos
    (StaticCap.StaticCapScaffold.ofCollarLength A hA) Dcap hDcap m accuracy haccuracy c hc
  have hQsq :=
    (inv_inv Q).symm.trans (congrArg Inv.inv (Real.sq_sqrt (inv_nonneg.mpr hQ.le)).symm)
  have hscale := fun j => (hscaleOrig j).trans hQsq
  have hNchart := fun j q => DFunLike.congr_fun (hNdata j).1 q
  have hNmark := fun j => (hNdata j).2.2.1
  have hNscale := fun j => (hNdata j).2.2.2.trans ((hdata j).2.1.trans (hscaleOrig j).symm)
  let Bh := fun b => (B b).toHomeomorph
  have hcapBound := hcapScalar (fun _ => hδ) (fun _ => hδ1)
    _ hf hd hlocal R _ oQ oRet oDisc E Bh
    (fun b => (aCap b).toHomeomorph) hboundary hDisc hCap htrace
    _ _ hRet c hc x₀ (fun _ => m + 6) d
    hOriginal (fun _ => m + 4) hrec dCap hcapMap hcapSide w
    hcapPrecision (fun _ => _root_.le_add_left (Nat.le_add_left 2 2)) _ hlow hOutput
  have h4 : Q / 4 = Q / 2 / 2 := by ring
  have hbound := fun q hq => h4.trans_le (hcapBound q hq)
  have hupper :=
    letI := originalModel_locallyPathConnected (M := D.stage.Carrier) Background.ThreeModel
      finrank_threeSpace_eq_three
    letI := (finiteCapRetained_discarded_compactSpace transitionEnd_pos
      (fun _ => hδ) _ hf hd R).1
    EventData.MetricCutCapEvent.scalar_le_of_finiteFullPreparedMetric Background.ThreeModel
      (fun _ => hδ) _ hf hd hlocal D.slab.terminalRegularOpen
      D.terminal.metric R hRet c hc x₀ (fun _ => m + 6) d hOriginal
      hrec dCap hcapMap hcapSide w hw (hC 0).le hratio _ _ hQ.le
      hboundRet (fun b => (hscaleOrig b.val.1).le) oRet E hOutput
  have hmax := (max_assoc coreBound (3 * Q) (2 * C 0 * Q)).trans
    (congrArg (max coreBound) (max_mul_of_nonneg 3 (2 * C 0) hQ.le).symm)
  have hreset := fun q => (hupper q).trans_eq hmax
  have hpreserve :=
    letI : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
        [IsManifold Background.ThreeModel ((⊤ : ℕ∞) : WithTop ℕ∞) M], IsManifold Background.ThreeModel 1 M :=
      fun _ _ _ _ => IsManifold.of_le ENat.LEInfty.out
    terminal_data_transport E D.slab D.terminal hG hL
    (F := fun G L =>
      (∀ z : ℝ, 0 < z → (∀ x, Surgery.Topology.InFixedHamiltonIveyRegion L.metric z x) →
        ∀ x, Surgery.Topology.InFixedHamiltonIveyRegion E.outputMetric z x) ∧
      (∀ z : ℝ, z ≤ 0 → (∀ x, z ≤ metricScalarAt L.metric x) →
        ∀ x, z ≤ metricScalarAt E.outputMetric x)) ⟨hpin, hfloor⟩
  have hobt1 :=
    finitePresentedStaticCapsOfStageWithRadialCoordinates
      (fixed := StaticCap.StaticCapScaffold.ofCollarLength A hA) (D := Dcap) (m := m) (ε := accuracy) _
      (fun _ => hδ) (fun _ => hδ1)
      _ hf hd hlocal R _ hDcap oQ oRet oDisc
      D.slab D.terminal E rotationCap Bh aCap
      hboundary hB hDisc hCap htrace hG hL hRet c
      hc x₀ (fun _ => m + 6) d hOriginal
      (fun _ => m + 4) hrec dCap hcapMap hcapSide w hOutput
  obtain ⟨eBoundary, S, hBoundaryLabel, hCaps⟩ := hobt1
  have hSδ := fun b => (hCaps b).1
  have hSk := fun b => (hCaps b).2.1
  have hSN := fun b => (hCaps b).2.2.1
  have hScoordinates := fun b => (hCaps b).2.2.2.1
  have hSwindow := fun b => (hCaps b).2.2.2.2
  have hSscale := fun b =>
    presented_static_cap_scale_of_terminal_neck_heq (S b) D.slab D.terminal hG hL
      (dCap (eBoundary b)) (hSδ b) (hSk b) (hSN b)
  have hmarkWindow := fun (hfit : transitionEnd < Dcap + 1) (b : E.RetainedBoundaryIndex)
      (z : ThreeBall) =>
    ((w (eBoundary b)).exists_window_preimage_cap hfit (B (eBoundary b).val z)).imp fun u hu =>
      And.intro hu.1 ((hSwindow b u).trans
        ((congrArg (finiteFullWitnessMap Background.ThreeModel finrank_threeSpace_eq_three transitionEnd_pos
          (fun _ => hδ) _ hf hd hlocal R c hc (eBoundary b)) hu.2).trans
            (finite_presented_static_cap_inclusion_cap_stage
              (fixed := StaticCap.StaticCapScaffold.ofCollarLength A hA) (D := Dcap) (m := m) (ε := accuracy)
              _ (fun _ => hδ) (fun _ => hδ1)
              _ hf hd hlocal R _ hDcap oQ oRet oDisc D.slab D.terminal E
              Bh aCap hboundary hDisc hCap htrace hG hL
              c hc x₀ (fun _ => m + 6) d
              (fun _ => m + 4) dCap w eBoundary hBoundaryLabel b (S b) z).symm))
  have hlinked : transitionEnd < Dcap + 1 →
      ∀ b, (S b).hasLinkedCanonicalWindow := by
    intro hfit
    exact hasLinkedCanonicalWindow_of_high_order_finite_metric_stage
      (fixed := StaticCap.StaticCapScaffold.ofCollarLength A hA) (D := Dcap) (m := m) (ε := accuracy)
      _ (fun _ => hδ) _ hf hd hlocal R hDcap oRet
      D.slab D.terminal E hG hL hRet c hc x₀ (fun _ => m + 6) d hOriginal
      (fun _ => m + 4) hrec dCap hcapMap hcapSide w kOrig
      (fun j => normalizedDatum.exists_highOrder_of_heq_lowerOrder
        (hdata j).1 _ (horder j) (d j) (hdatum j))
      (fun j dH σ hσ =>
        hrecAll DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Background.ThreeModel _ D.terminal.metric
          (x₀ j) δ (kOrig j) dH
          ((_root_.le_add_left (Nat.le_add_left 2 4)).trans (horder j)) hδrec σ hσ)
      (fun b => (Nat.add_le_add_left (Nat.le_add_left 4 2) m).trans (horder b.val.1))
      (fun b => Surgery.Topology.two_floor_inv_mul_le (Nat.one_le_ofNat.trans hc) hδ
        ((le_max_right _ _).trans (hk b.val.1)))
      hOutput eBoundary S (fun b => (hSδ b).ge) hSscale hSwindow (hmarkWindow hfit)
  have hobt2 :=
    exists_preparedCutoffEventGeometry_of_static_family_stage _
      (fun _ => hδ) (fun _ => hδ1)
      _ hf hd hlocal R _ p oQ oRet oDisc D.slab D.terminal E rotationCap
      Bh aCap hboundary hB hDisc hCap htrace hG hL D.singular hOld
      x₀ d hOriginal Nhigh hNchart hNmark hNscale hscale hprotected
      hsublevel hone hrec dCap hcapMap hcapSide eBoundary hBoundaryLabel
      S hSδ hSk hSN hratio hpreserve.1 hpreserve.2
  obtain ⟨eEvent, geometry, hgeometry, hStatic⟩ := hobt2
  have hOldRange := range_oldOutput_eq_of_buffered_trace_stage _
    (fun _ => hδ) (fun _ => hδ1)
    _ hf hd hlocal R _ oQ oRet oDisc B aCap hboundary E
    hDisc hCap htrace hOld
  have hDistance : p.modelAccuracy ≤ 1 / 2 → DifferentialGeometry.Geometry.Neck.standardCapL + 1 ≤ p.modelRadius →
      E.HasUniformDistanceScalar Cdist := fun haccuracy hmodel =>
    hasUniformDistanceScalar_of_terminal_window_data E D.slab D.terminal hG hL
      (mul_pos (zero_lt_four.trans_le hc) hδ)
      (fun b => finiteFullWitnessMap Background.ThreeModel finrank_threeSpace_eq_three
        transitionEnd_pos (fun _ => hδ) _ hf hd hlocal R c hc b) S _
      (distanceFactory _ (fun _ => hδ) _ hf hd hlocal R
        c hc oRet E S hOld hScoordinates
        (fun b => (hlinked (((lt_add_one transitionEnd).trans_le
          ((congrArg (· + 1) DifferentialGeometry.Geometry.Neck.standardCapL_eq_transitionEnd).symm.trans_le hmodel)).trans
            (lt_add_one _)) b).hasCanonicalWindow) haccuracy hmodel)
      _ _ dCap w eBoundary hOldRange hSwindow
  have hobt3 := original_neck_data_of_terminal_heq
    E D.slab D.terminal hG hL hδ1 δOrig kOrig NOrig hδOrig rotation hmark side hk
  obtain ⟨NOrigE, hmarkE, hNE, hNEpoint, hNEscale, hNEhigh⟩ := hobt3
  have hEscale := fun j => (hNEscale j).trans (hdata j).2.1
  subst hStatic
  refine hcon ⟨_, E, p, _, hQ, hG, hL, hOld, hBoundary,
    rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, hr, hvol, hDistance, hbound, hreset, geometry, rfl,
    hlinked, hScoordinates,
    _, δOrig, kOrig, NOrigE, hδOrig, rotation, hmarkE, side, hk, hδ1, eEvent, hEscale,
    (fun j => (hdata j).2.2), ?_, ?_⟩
  · exact funext fun _ => rfl
  · refine ⟨x₀, d, hf, hd, hlocal, R, hRet, hrec, dCap,
      hcapMap, hcapSide, w, oRet, rfl, hscaleOrig, hratio, heq_of_eq hOutput, heq_of_eq hOldRange,
      _, eBoundary, rfl, hBoundaryLabel, hSN, hSscale,
      (fun b z => heq_of_eq (hSwindow b z)), hScoordinates, ?_⟩
    intro hfit b z
    exact (hmarkWindow hfit b z).imp fun u hu =>
      ⟨hu.1, heq_of_eq ((hSwindow b u).symm.trans hu.2)⟩
  · intro j
    exact eq_of_heq ((hgeometry j).trans (hNEhigh j).symm)

end

private theorem exists_prepared_horn_cutoff_event_with_original_neck_bounds_of_fineCutNecks_with_distance_scalars :
    ∃ Cdist : ℝ≥0, 1 ≤ Cdist ∧
    ∃ (c : ℝ) (_ : 4 ≤ c) (A : ℝ) (hA : 0 < A) (Kreset : ℝ),
      (3 ≤ Kreset ∧ StaticCollarAdmits.{0, 0, u} A hA) ∧
      ∃ εcoarse : ℝ, 0 < εcoarse ∧
      ∀ Dcap : ℝ, 0 < Dcap → ∀ m : ℕ, ∀ accuracy : ℝ, 0 < accuracy →
      ∀ η : ℝ, 0 < η →
      ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ δ ≤ η ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ),
      ε ≤ εcoarse → ∀ {εc Qc : ℝ}, 0 < εc → εc ≤ ε → εc ≤ ε₀ → P.FineCutNecks εc Qc →
      ∃ coreBound : ℝ, 0 ≤ coreBound ∧
      ∀ Q : ℝ, 2 * Λ * (P.coreRadius ^ 2)⁻¹ < Q →
      (((δ ^ 2 * D.parameters.neckRadius D.endTime) ^ 2)⁻¹) < Q → Qc ≤ Q →
      ∃ (Qout : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u})
        (E : EventData.MetricCutCapEvent D.stage Qout D.startTime D.endTime)
        (p : Surgery.Topology.CutoffParameters)
        (N : E.transition.trace.tubes.Index → StaticCap.NormalizedNeck E.terminal.metric δ
          (max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4))),
        0 < Q ∧ E.incoming = D.slab ∧ HEq E.terminal D.terminal ∧
        E.old = E.transition.trace.retainedCore ∧ E.transition.boundaryFrameReversing ∧
        p.delta = (fun _ => δ) ∧ p.protectedRadius = (fun _ => P.coreRadius) ∧
        p.neckRadius = (fun _ => D.parameters.neckRadius D.endTime) ∧
        p.fixed = StaticCap.StaticCapScaffold.ofCollarLength A hA ∧ p.modelOrder = m ∧
        p.modelRadius = Dcap ∧ p.modelAccuracy = accuracy ∧ p.recenterConstant = c ∧
        Real.sqrt Q⁻¹ < (p.delta D.endTime)^2 * p.neckRadius D.endTime ∧
        (∃ Kvol : Set D.slab.terminalRegularOpen, IsCompact Kvol ∧
          riemannianVolumeMeasure Background.ThreeModel Qout.Carrier E.outputMetric univ + ENNReal.ofReal
            ((Nat.card E.transition.trace.tubes.Index : ℝ) * Q ^ (-3 / 2 : ℝ)) ≤
          riemannianVolumeMeasure Background.ThreeModel D.slab.terminalRegularOpen D.terminal.metric Kvol) ∧
        (p.modelAccuracy ≤ 1 / 2 → DifferentialGeometry.Geometry.Neck.standardCapL + 1 ≤ p.modelRadius →
          E.HasUniformDistanceScalar Cdist) ∧
        (∀ q ∈ E.capRegion, Q / 4 ≤ metricScalarAt E.outputMetric q) ∧
        (∀ q, metricScalarAt E.outputMetric q ≤ max coreBound (Kreset * Q)) ∧
        ∃ F : PreparedCutoffEventGeometry E p δ (Real.sqrt Q⁻¹)
          (max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4)), PreparedCutoffEventGeometry.neck F = N ∧
          (transitionEnd < p.modelRadius + 1 →
            ∀ b, (PreparedCutoffEventGeometry.static F b).hasLinkedCanonicalWindow) ∧
          (∀ b, (PreparedCutoffEventGeometry.static F b).witness.HasRadialCoordinates) ∧
          ∃ (n : ℕ) (δOriginal : Fin n → ℝ) (kOriginal : Fin n → ℕ)
            (NOriginal : ∀ j, StaticCap.NormalizedNeck E.terminal.metric (δOriginal j) (kOriginal j))
            (hδOriginal : ∀ j, δOriginal j ≤ δ)
            (rotation : Fin n → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗᵢ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
            (hmark : ∀ j, DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) (rotation j)
              spherePoint = (NOriginal j).sphereMark)
            (side : Fin n → Bool)
            (horder : ∀ j, max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4) ≤ kOriginal j)
            (hδ1 : δ < 1) (e : Fin n ≃ E.transition.trace.tubes.Index),
            (∀ j, (NOriginal j).scale = Q) ∧
            (∀ j, δOriginal j ≤ 2 * εc ∧ ⌊εc⁻¹⌋₊ + 1 ≤ kOriginal j) ∧
            (∃ (x₀ : Fin n → D.slab.terminalRegularOpen)
              (d₀ : ∀ j, normalizedDatum D.terminal.metric (x₀ j) δ (p.modelOrder + 6)),
              let hδ := fun j => (d₀ j).precision_pos
              let f := fun j => neckAmbientMap D.slab.terminalRegularOpen (d₀ j)
              ∃ (hf : ∀ j, _root_.Topology.IsOpenEmbedding (f j))
                (hd : Pairwise fun j k => Disjoint (range (f j)) (range (f k)))
                (hs : ∀ j, IsLocalDiffeomorph StaticCap.NeckCylinderModel Background.ThreeModel ∞ (f j))
                (R : Set (ConnectedComponents (cutCore f)))
                (hRet : MapsTo (Subtype.val : cutCore f → D.stage.Carrier)
                  (retainedCore f R) D.slab.terminalRegularOpen),
                let Bidx := {b : Fin n × Bool // cuttingSphereComponent hδ f hf hd b ∈ R}
                ∃ (hrec : ∀ _ : Bidx, (p.recenterConstant * δ)⁻¹ + 1 ≤ δ⁻¹)
                  (dCap : ∀ b : Bidx, normalizedDatum D.terminal.metric
                    ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2))
                    (p.recenterConstant * δ) (p.modelOrder + 4))
                  (hmap : ∀ b, (dCap b).map =
                    (d₀ b.val.1).recenteringMap (cuttingSign_sq b.val.2) (hrec b))
                  (hside : ∀ b, (dCap b).retainedSide = true)
                  (w : ∀ b, CanonicalStaticInsertionWitness (dCap b)
                    p.fixed.collarLength p.fixed.collar_pos p.modelRadius
                    p.modelOrder p.modelAccuracy),
                  let Qcap := FiniteCapQuotient transitionEnd_pos hδ f
                    (fun j => (hf j).injective) hd
                  letI : LocallyPathConnectedSpace D.stage.Carrier :=
                    originalModel_locallyPathConnected Background.ThreeModel finrank_threeSpace_eq_three
                  let Ret := finiteCapRetained transitionEnd_pos hδ f hf hd R
                  letI : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Qcap := finiteCapChartedSpace Background.ThreeModel
                    finrank_threeSpace_eq_three transitionEnd_pos hδ f hf hd
                  letI : IsManifold Background.ThreeModel ∞ Qcap := finiteCapQuotient_isManifold
                    finrank_threeSpace_eq_three transitionEnd_pos hδ f hf hd hs
                  letI : T2Space Qcap := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hd
                  letI : CompactSpace Qcap := finiteCapQuotient_compactSpace
                    transitionEnd_pos hδ f hf hd
                  letI : CompactSpace Ret :=
                    (finiteCapRetained_discarded_compactSpace transitionEnd_pos hδ f hf hd R).1
                  ∃ oRet : SmoothOrientation Background.ThreeModel Ret,
                    Qout = DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Ret oRet ∧
                  (∀ j, metricScalarAt D.terminal.metric (x₀ j) = Q) ∧
                  (∀ b : Bidx,
                    |metricScalarAt D.terminal.metric
                      ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2)) /
                        metricScalarAt D.terminal.metric (x₀ b.val.1) - 1| ≤
                      p.recenterConstant * δ) ∧
                  HEq E.outputMetric
                    (finiteFullPreparedMetric Background.ThreeModel hδ f hf hd hs
                      D.slab.terminalRegularOpen D.terminal.metric R hRet
                      p.recenterConstant p.recenterConstant_ge_four x₀
                      (fun _ => p.modelOrder + 6) d₀ (fun _ => rfl)
                      hrec dCap hmap hside w) ∧
                  HEq (range E.oldOutput)
                    (range (finiteRetainedCoreInclusion transitionEnd_pos hδ f hf hd R)) ∧
                  ∃ (S : ∀ b : E.RetainedBoundaryIndex,
                      E.PresentedStaticCap p.fixed p.modelRadius p.modelOrder p.modelAccuracy b)
                    (eB : E.RetainedBoundaryIndex ≃ Bidx),
                    PreparedCutoffEventGeometry.static F = S ∧ (∀ b, HEq b.val (eB b).val) ∧
                    (∀ b, HEq (S b).neck
                      (dCap (eB b)).oriented.toNormalizedNeck) ∧
                    (∀ b, (S b).neck.scale =
                      metricScalarAt D.terminal.metric
                        ((d₀ (eB b).val.1).offsetPoint (cuttingSign_sq (eB b).val.2))) ∧
                    (∀ b (z : StaticCap.standardCapWindow p.modelRadius),
                      HEq ((S b).inclusion ((S b).witness.window z))
                        (finiteFullWitnessMap Background.ThreeModel finrank_threeSpace_eq_three
                          transitionEnd_pos hδ f hf hd hs R p.recenterConstant
                          p.recenterConstant_ge_four (eB b) ((w (eB b)).window z))) ∧
                    (∀ b, (S b).witness.HasRadialCoordinates) ∧
                    (transitionEnd < p.modelRadius + 1 → ∀ b (z : ThreeBall),
                      ∃ u : StaticCap.standardCapWindow p.modelRadius, ‖u.val‖ ≤ transitionEnd ∧
                        HEq (finiteFullWitnessMap Background.ThreeModel finrank_threeSpace_eq_three
                          transitionEnd_pos hδ f hf hd hs R p.recenterConstant
                          p.recenterConstant_ge_four (eB b) ((w (eB b)).window u))
                          ((S b).inclusion ((S b).witness.cap z)))) ∧
            ∀ j, PreparedCutoffEventGeometry.neck F (e j) =
              ((((NOriginal j).monoDelta (hδOriginal j) hδ1).rotatedDatum (rotation j) (hmark j)
                (side j)).oriented).toNormalizedNeck.lowerOrder (horder j) := by
  classical
  obtain ⟨Cdist, hCdist, distanceFactory⟩ :=
    Surgery.Topology.exists_uniform_finite_output_distance_scalar.{u}
  obtain ⟨c, δrec, hc, hδrec, hrecAll⟩ := exists_fixed_offset_recentering.{0, 0, u}
  obtain ⟨C, hC, A, hA, hsmall, hfactory⟩ :=
    Surgery.Topology.exists_uniform_metricCutCapEvent_volume_debit_with_recenter_data_of_recentering.{u} c δrec hc hδrec
      hrecAll
  obtain ⟨eta, heta, hchoose⟩ := exists_finite_first_hit_oriented_horn_neck_data_of_fineCutNecks.{u}
  choose δcap hδcap hcapHalf hcapScalar using
    Surgery.Topology.exists_metricCutCapEvent_capRegion_scalar_lower.{u} A hA
  let Kreset := max 3 (2 * C 0)
  have hKreset : 3 ≤ Kreset := le_max_left _ _
  refine ⟨Cdist, hCdist, c, hc, A, hA, Kreset, ⟨hKreset, hsmall.2⟩, eta, heta, ?_⟩
  intro Dcap hDcap m accuracy haccuracy η hη
  obtain ⟨δ₀, hδ₀, hquarter₀, hδ₀rec, hmake⟩ := hfactory Dcap hDcap m accuracy haccuracy δcap hδcap
  let δ := min δ₀ η
  have hδ : 0 < δ := lt_min hδ₀ hη
  have hδη : δ ≤ η := min_le_right _ _
  have hδle : δ ≤ δ₀ := min_le_left _ _
  have hquarter : δ < 1 / 4 := hδle.trans_lt hquarter₀
  have hδ1 : δ < 1 := hquarter.trans (by norm_num)
  obtain ⟨ε₀, hε₀, hprecision⟩ := exists_fine_cutoff_precision hδ heta m
  refine ⟨δ, hδ, hδ1, hδη, ε₀, hε₀, ?_⟩
  intro D ε Λ P hε εc Qc hεc hεcε hεc₀ hfine
  obtain ⟨hcompat, hm, hεorder⟩ := hprecision εc hεc hεc₀
  let _ : SigmaCompactSpace D.slab.terminalRegularOpen :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen Background.ThreeModel
        D.slab.terminalRegularOpen.isOpen)
  obtain ⟨coreBound, hcoreNonneg, hcoreBound⟩ := exists_scalar_upper_bound_on_cores P
  let ρ := D.parameters.neckRadius D.endTime
  have ht : 0 ≤ D.endTime := D.startTime_nonneg.trans D.startTime_lt_endTime.le
  have hρ : 0 < ρ := D.parameters.neckRadius_pos _ ht
  refine ⟨coreBound, hcoreNonneg, ?_⟩
  intro Q hQscale hQnominal hQc
  have hQ : 0 < Q :=
    (inv_pos.mpr (sq_pos_of_pos (mul_pos (pow_pos hδ 2) hρ))).trans hQnominal
  have hr : Real.sqrt Q⁻¹ < δ^2 * ρ :=
    sqrt_inv_lt_of_inv_sq_lt hQ (mul_pos (pow_pos hδ 2) hρ) hQnominal
  choose r hrc hle lambda hlambda hQpos Fhorn Khorn hK hfix hF hcore
    e a ν x₀ d hscaleOrig htrunc ha hside hmap hf hd hlocal hRet
    hfaces hboundRet horiginal using
    hchoose P hε hεc hεcε hfine hcompat.2.1 hδ1 hcompat.2.2.2.1 m hm Q coreBound hQscale hQc
      hcoreBound
  let Padapt := (P.restrictHornCollars r hrc hle).rescaleHornParameters lambda hlambda
  let P' := Padapt.reparametrizeHornsOfCompactSupport Fhorn hfix Khorn hK hF
  let f := fun j => neckAmbientMap D.slab.terminalRegularOpen (d j)
  let R :=
    scalarSublevelComponents D.slab.terminalRegularOpen D.terminal.metric f (P'.coreRadius^2)⁻¹
  have hone (j) : cuttingSphereComponent (fun j => (d j).precision_pos) f hf hd (j, true) ∈ R ∧
      cuttingSphereComponent (fun j => (d j).precision_pos) f hf hd (j, false) ∉ R :=
    ⟨(hfaces j true).mpr rfl, fun h => Bool.false_ne_true ((hfaces j false).mp h)⟩
  have hevent := hmake D.slab D.terminal (fun _ => δ) (fun j => (d j).precision_pos)
    (fun _ => hδle) x₀ d f hf hd hlocal (fun _ => rfl) R hRet D.singular hone Q hQpos hscaleOrig
  have hprotected : ∀ x : D.slab.terminalRegularOpen,
      metricScalarAt D.terminal.metric x ≤ (P.coreRadius ^ 2)⁻¹ →
      x.val ∈ interior ((Subtype.val : cutCore f → D.stage.Carrier) '' retainedCore f R) := by
    intro x hx
    exact P'.retainedCore_protected_of_central_horn_matching (fun _ => δ) e
      (fun j => a (e j).1.val (e j).2)
      (fun j => by linarith only [ha (e j).1.val (e j).2, inv_pos.mpr hδ]) f (fun j => ν j)
      (fun j q _ => congrArg Subtype.val (hmap j q)) x hx
  exact exists_prepared_event_of_finite_data (Cdist := Cdist) (distanceFactory := distanceFactory)
    (c := c) (δrec := δrec) (hc := hc) (hrecAll := hrecAll) (C := C) (hC := hC) (A := A) (hA := hA)
    (δcap := δcap) (hcapScalar := hcapScalar) (Dcap := Dcap) (hDcap := hDcap) (m := m) (accuracy :=
    accuracy) (haccuracy := haccuracy) (δ := δ) (hδ := hδ) (hδ1 := hδ1) (hδrec := ((min_le_left _
    _).trans hδ₀rec)) (D := D) (ε := ε) (Λ := Λ) (P := P) (εc := εc) (hεorder := hεorder) (coreBound
    := coreBound) (hρ := hρ) (Q := Q) (hQ := hQ) (hr := hr) (n := (Nat.card P'.HornCutIndex)) (x₀ :=
    x₀) (d := d) (hscaleOrig := hscaleOrig) (f := f) (hOriginal := (fun _ => rfl)) (hf := hf) (hd :=
    hd) (hlocal := hlocal) (R := R) (hRet := hRet) (hsublevel := Subset.rfl) (hboundRet :=
    hboundRet) (horiginal := horiginal) (hone := hone) (hprotected := hprotected) (hevent := hevent)

end

section

universe u

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem exists_horn_cutoff_history_extension_with_canonical_windows_of_fineCutNecks_with_radial_coordinates_with_distance_scalars :
    ∃ Cdist : ℝ≥0, 1 ≤ Cdist ∧
    ∃ (fixed : StaticCap.StaticCapScaffold) (recenterConstant : ℝ),
      (4 ≤ recenterConstant ∧ ∃ (A : ℝ) (hA : 0 < A),
        fixed = StaticCap.StaticCapScaffold.ofCollarLength A hA ∧ StaticCollarAdmits.{0, 0, u} A hA) ∧
      ∃ εcoarse : ℝ, 0 < εcoarse ∧
    ∀ Dcap : ℝ, 0 < Dcap → transitionEnd < Dcap + 1 → ∀ m : ℕ, ∀ accuracy : ℝ, 0 < accuracy →
    ∀ η : ℝ, 0 < η →
    ∃ δ ε₀ : ℝ, 0 < δ ∧ δ < 1 ∧ δ ≤ η ∧ 0 < ε₀ ∧
    ∀ {P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g₀ : P₀.Metric}
      (H : Surgery.Topology.RetainedCoreHistory.{u}) (initial : Surgery.Topology.InitialIdentification P₀ g₀ H.toHistory),
      H.time (Fin.last H.eventCount) = H.horizon →
      ∀ (D : OneStepIncoming.{u}), H.stage (Fin.last H.eventCount) = D.stage →
      H.time (Fin.last H.eventCount) = D.startTime →
      HEq (D.slab.flow.metric D.startTime) (H.initialMetric (Fin.last H.eventCount)) →
      ∀ {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ), ε ≤ εcoarse →
      ∀ {εc Qc : ℝ}, 0 < εc → εc ≤ ε → εc ≤ ε₀ → P.FineCutNecks εc Qc →
      ∀ Q : ℝ, 2 * Λ * (P.coreRadius ^ 2)⁻¹ < Q →
      (((δ ^ 2 * D.parameters.neckRadius D.endTime) ^ 2)⁻¹) < Q → Qc ≤ Q →
      ∃ (Qout : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (E : EventData.MetricCutCapEvent D.stage Qout D.startTime D.endTime)
        (hOld : E.old = E.transition.trace.retainedCore)
        (K : Surgery.Topology.RetainedCoreHistory.{u}) (initialK : Surgery.Topology.InitialIdentification P₀ g₀ K.toHistory)
        (i : Fin K.eventCount) (parameters : Surgery.Topology.CutoffParameters)
        (n : ℕ) (δOriginal : Fin n → ℝ) (kOriginal : Fin n → ℕ)
        (NOriginal : ∀ j, StaticCap.NormalizedNeck (K.toHistory.event i).terminal.metric
          (δOriginal j) (kOriginal j))
        (hδOriginal : ∀ j, δOriginal j ≤ δ)
        (rotation : Fin n → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗᵢ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
        (hmark : ∀ j, DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) (rotation j)
          spherePoint = (NOriginal j).sphereMark)
        (side : Fin n → Bool)
        (horder : ∀ j, max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4) ≤ kOriginal j)
        (hδ1 : δ < 1)
        (Nrecord : (K.toHistory.event i).transition.trace.tubes.Index →
          StaticCap.NormalizedNeck (K.toHistory.event i).terminal.metric δ
            (max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4)))
        (eOriginal : Fin n ≃ (K.toHistory.event i).transition.trace.tubes.Index),
        0 < Q ∧ E.incoming = D.slab ∧ HEq E.terminal D.terminal ∧
        E.transition.boundaryFrameReversing ∧
        initial.IsPrefixOf initialK ∧ K.horizon = D.endTime ∧ K.eventCount = H.eventCount + 1 ∧
        K.time (Fin.last K.eventCount) = D.endTime ∧ K.stage (Fin.last K.eventCount) = Qout ∧
        HEq (K.initialMetric (Fin.last K.eventCount)) E.outputMetric ∧
        i.val = H.eventCount ∧ K.stage i.castSucc = D.stage ∧ K.time i.castSucc = D.startTime ∧
        K.stage i.succ = Qout ∧ K.time i.succ = D.endTime ∧
        HEq (K.coreEvent i) (E.toRetainedCoreEvent hOld) ∧
        (∃ (Eappend : EventData.MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Qout
            (H.time (Fin.last H.eventCount)) D.endTime)
          (hOldAppend : Eappend.old = Eappend.transition.trace.retainedCore)
          (hInitial : Eappend.incoming.flow.metric (H.time (Fin.last H.eventCount)) =
            H.initialMetric (Fin.last H.eventCount)),
          HEq Eappend E ∧ K = H.appendEvent Eappend.incoming.lt
            (Eappend.toRetainedCoreEvent hOldAppend) hInitial) ∧
        parameters.delta = (fun _ => δ) ∧ parameters.protectedRadius = (fun _ => P.coreRadius) ∧
        parameters.neckRadius = (fun _ => D.parameters.neckRadius D.endTime) ∧
        parameters.fixed = fixed ∧ parameters.recenterConstant = recenterConstant ∧
        parameters.modelOrder = m ∧ parameters.modelRadius = Dcap ∧
        parameters.modelAccuracy = accuracy ∧
        (∀ x : E.incoming.terminalRegularOpen,
          metricScalarAt E.terminal.metric x ≤ ((parameters.protectedRadius D.endTime) ^ 2)⁻¹ →
          x.val ∈ interior (Subtype.val '' E.old)) ∧
        (∀ c : ConnectedComponents E.transition.trace.tubes.core,
          (∃ x : E.transition.trace.tubes.core,
            ConnectedComponents.mk x = c ∧ x ∈ E.transition.trace.retainedCore) →
          ∃ x : E.incoming.terminalRegularOpen,
            ∃ hx : x.val ∈ E.transition.trace.tubes.core,
              ConnectedComponents.mk ⟨x.val, hx⟩ = c ∧ metricScalarAt E.terminal.metric x ≤
                ((parameters.protectedRadius D.endTime) ^ 2)⁻¹) ∧
        (∀ j, (NOriginal j).scale = Q) ∧
        (∀ j, δOriginal j ≤ 2 * εc ∧ ⌊εc⁻¹⌋₊ + 1 ≤ kOriginal j) ∧
        (∀ j, Nrecord (eOriginal j) =
          (((NOriginal j).monoDelta (hδOriginal j) hδ1).rotatedDatum
            (rotation j) (hmark j) (side j)).oriented.toNormalizedNeck.lowerOrder (horder j)) ∧
        (∀ j (z : DifferentialGeometry.Topology.ThreeManifold.TubeDomain) (hz : (z.1, z.2.val) ∈ StaticCap.neckBuffer δ),
          (K.toHistory.event i).transition.trace.tubes.tube j z =
            ((Nrecord j).chart ⟨(z.1, z.2.val), hz⟩).val) ∧
        ((∀ j, Nonempty (Surgery.Topology.IncomingBackwardNeck K.toHistory i (Nrecord j) (Real.sqrt Q⁻¹))) →
          ∃ G : Surgery.Topology.GeometricCutoffRecord K.toHistory i parameters,
            G.delta = (fun _ => δ) ∧
            G.order = (fun _ => max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4)) ∧
            HEq G.neck Nrecord ∧ (∀ j, (G.neck j).scale = Q) ∧
            (∀ b, (G.static b).hasLinkedCanonicalWindow) ∧
            (∀ b, (G.static b).witness.HasRadialCoordinates)) ∧
        (∃ Kvol : Set D.slab.terminalRegularOpen, IsCompact Kvol ∧
          riemannianVolumeMeasure Background.ThreeModel Qout.Carrier E.outputMetric univ + ENNReal.ofReal
            ((Nat.card E.transition.trace.tubes.Index : ℝ) * Q ^ (-3 / 2 : ℝ)) ≤
          riemannianVolumeMeasure Background.ThreeModel D.slab.terminalRegularOpen D.terminal.metric Kvol) ∧
        (∀ q ∈ E.capRegion, Q / 4 ≤ metricScalarAt E.outputMetric q) ∧
        (parameters.modelAccuracy ≤ 1 / 2 → DifferentialGeometry.Geometry.Neck.standardCapL + 1 ≤ parameters.modelRadius →
          E.HasUniformDistanceScalar Cdist ∧
          (K.toHistory.event i).HasUniformDistanceScalar Cdist) := by
  classical
  obtain ⟨Cdist, hCdist, c, hc, A, hA, Kreset, hKreset, εcoarse, hεcoarse, hfamily⟩ :=
    exists_prepared_horn_cutoff_event_with_original_neck_bounds_of_fineCutNecks_with_distance_scalars.{u}
  refine ⟨Cdist, hCdist, StaticCap.StaticCapScaffold.ofCollarLength A hA, c,
    ⟨hc, A, hA, rfl, hKreset.2⟩, εcoarse, hεcoarse, ?_⟩
  intro Dcap hDcap hDfit m accuracy haccuracy η hη
  obtain ⟨δ, hδ, hδ1, hδη, ε₀, hε₀, hmake⟩ := hfamily Dcap hDcap m accuracy haccuracy η hη
  refine ⟨δ, ε₀, hδ, hδ1, hδη, hε₀, ?_⟩
  intro P₀ g₀ H initial htime D hstage hstart hinit ε Λ P hε εc Qc hεc hεcε hεc₀ hfine
    Q hQscale hQnominal hQc
  obtain ⟨coreBound, hcoreNonneg, hproduce⟩ := hmake P hε hεc hεcε hεc₀ hfine
  obtain ⟨Qout, E, p, N, hQ, hG, hL, hOld, hBoundary,
    hpδ, hpR, hpρ, hpFixed, hpM, hpD, hpAcc, hpC, hr, hvol, hDistance, hcap, hreset,
    geometry, hgeometry, hcanonical, hcoordinates, n, δOrig, kOrig, NOrig, hδOrig, rotation, hmark,
    side, horder, hδ1', e, hscale, hsource, hrecipe, hneck⟩ := hproduce Q hQscale hQnominal hQc
  have hext : ∃ (K : Surgery.Topology.RetainedCoreHistory.{u}) (B : Surgery.Topology.InitialIdentification P₀ g₀ K.toHistory),
      initial.IsPrefixOf B ∧ K.horizon = D.endTime ∧ K.eventCount = H.eventCount + 1 ∧
      K.time (Fin.last K.eventCount) = D.endTime ∧ K.stage (Fin.last K.eventCount) = Qout ∧
      HEq (K.initialMetric (Fin.last K.eventCount)) E.outputMetric ∧
      ∃ i : Fin K.eventCount, i.val = H.eventCount ∧
        K.stage i.castSucc = D.stage ∧ K.time i.castSucc = D.startTime ∧
        K.stage i.succ = Qout ∧ K.time i.succ = D.endTime ∧
        HEq (K.coreEvent i) (E.toRetainedCoreEvent hOld) ∧
        ∃ (Eappend : EventData.MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Qout
            (H.time (Fin.last H.eventCount)) D.endTime)
          (hOldAppend : Eappend.old = Eappend.transition.trace.retainedCore)
          (hInitial : Eappend.incoming.flow.metric (H.time (Fin.last H.eventCount)) =
            H.initialMetric (Fin.last H.eventCount)),
          HEq Eappend E ∧ K = H.appendEvent Eappend.incoming.lt
            (Eappend.toRetainedCoreEvent hOldAppend) hInitial := by
    cases D with
    | mk stage startTime endTime hnonneg hlt slab terminal singular params =>
      cases hstage
      cases hstart
      have hinitE : E.incoming.flow.metric (H.time (Fin.last H.eventCount)) =
          H.initialMetric (Fin.last H.eventCount) := by
        rw [hG]
        exact eq_of_heq hinit
      obtain ⟨K, B, hpref, hhor, hcount, htimeLast, hstageLast, hmetricLast,
        i, hi, hsource, hsourceTime, htarget, htargetTime, hEvent, hK⟩ :=
        exists_append_metricCutCapEvent H initial htime E hOld hinitE
      exact ⟨K, B, hpref, hhor, hcount, htimeLast, hstageLast, hmetricLast,
        i, hi, hsource, hsourceTime, htarget, htargetTime, hEvent,
        E, hOld, hinitE, HEq.rfl, hK⟩
  obtain ⟨K, B, hprefix, hhor, hcount, hlasttime, hlaststage, hlastmetric,
    i, hi, hsrc, hsrcTime, hout, houtTime, hEvent, happend⟩ := hext
  have hDistanceK : p.modelAccuracy ≤ 1 / 2 → DifferentialGeometry.Geometry.Neck.standardCapL + 1 ≤ p.modelRadius →
      E.HasUniformDistanceScalar Cdist ∧
        (K.toHistory.event i).HasUniformDistanceScalar Cdist := by
    intro hacc hD
    have hE := hDistance hacc hD
    exact ⟨hE, EventData.MetricCutCapEvent.HasUniformDistanceScalar.of_coreEvent_heq
      E hOld hsrc hout hsrcTime houtTime hEvent hE⟩
  have hdelta : δ ≤ p.delta D.endTime := by rw [hpδ]
  have hk : max (p.modelOrder + 6) (2 * ⌊δ⁻¹⌋₊ + 4) ≤
      max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4) := by rw [hpM]
  obtain ⟨NOrigH, hmarkH, Nrecord, eOriginal, hNOrigH, hscaleH, hNrecord, hTube, hrecord⟩ :=
    exists_geometricCutoffRecord_of_original_backward_necks_with_radial_coordinates
    E hsrc hout hsrcTime houtTime geometry hEvent hdelta hk hr
    δOrig kOrig NOrig hδOrig hδ1' rotation hmark side horder e hneck
  refine ⟨Qout, E, hOld, K, B, i, p, n, δOrig, kOrig, NOrigH,
    hδOrig, rotation, hmarkH, side, horder, hδ1', Nrecord, eOriginal,
    hQ, hG, hL, hBoundary, hprefix, hhor, hcount, hlasttime, hlaststage, hlastmetric,
    hi, hsrc, hsrcTime, hout, houtTime, hEvent, happend, hpδ, hpR, hpρ, hpFixed, hpC, hpM,
    hpD, hpAcc,
    (by simpa only [hOld] using PreparedCutoffEventGeometry.protected_interior geometry),
    PreparedCutoffEventGeometry.retained_meets_protected geometry,
    (fun j => (hscaleH j).trans (hscale j)), hsource,
    hNrecord, hTube, ?_, hvol, hcap, hDistanceK⟩
  intro hB
  obtain ⟨G, hδG, hkG, hNG, hscaleG, -, -, -, -, -, -, -, -, hcanon, hcoordinatesG⟩ := hrecord hB
  refine ⟨G, hδG, hkG, hNG, ?_, hcanon.2 (hcanonical (by simpa only [hpD] using hDfit)),
    hcoordinatesG hcoordinates⟩
  intro j
  exact (hscaleG j).trans (by rw [Real.sq_sqrt (inv_nonneg.mpr hQ.le), inv_inv])

end

end DifferentialGeometry.RicciFlow.Surgery.Contract
