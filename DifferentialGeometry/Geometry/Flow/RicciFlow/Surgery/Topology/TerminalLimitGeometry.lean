module

public import Mathlib.Topology.Order.IntermediateValue
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.Comparison
public import DifferentialGeometry.Geometry.Measure.Area.ManifoldEuclidean
public import DifferentialGeometry.Geometry.Metric.Restriction
public import DifferentialGeometry.Geometry.Metric.Distance.RestrictOpen
public import DifferentialGeometry.Analysis.LinearAlgebra.LinearFunctional
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.CollapseMapDistance
public import DifferentialGeometry.Geometry.Metric.CurveVariation.Comparison
public import DifferentialGeometry.Geometry.Metric.Distance.PointwiseComparison
public import DifferentialGeometry.Topology.Homology.InfiniteCyclicDegree
public import DifferentialGeometry.Topology.Homology.SquareBoundaryDegree
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.Terminal
public import DifferentialGeometry.Topology.Embedding.CompactFrontier
public import DifferentialGeometry.Topology.Manifold.LocallyPathConnected
public import DifferentialGeometry.Topology.ProperMap.HalfCylinderTruncation
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperator.Convergence
public import DifferentialGeometry.Geometry.Curvature.MetricDifference
public import DifferentialGeometry.Geometry.Curvature.OperatorNaturality
public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData
public import DifferentialGeometry.Geometry.Metric.Convergence.Metric.UniformEquivalence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialNeckLocalTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.StrongNeckSourceBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalCanonicalCapture
public import DifferentialGeometry.Geometry.Neck.SpatialNormalization
public import DifferentialGeometry.Geometry.Neck.SpatialCylindricalChart
public import DifferentialGeometry.Geometry.Metric.Convergence.Metric.NormalizedPullback
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.Convex.Exposed
public import DifferentialGeometry.Geometry.Curvature.RicciRestriction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SurvivorChartMetric
public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.PullbackCross
public import DifferentialGeometry.Topology.SigmaCompactOpen
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabTimeWindowContinuity
public import DifferentialGeometry.Geometry.Metric.ForwardTransfer
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Monoid.NatCast
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Real.Star
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

section TerminalRegionConvexitySource

noncomputable section
open Set Bundle Manifold MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

def OpenEDistDomination (g : SmoothRiemannianMetric I M)
    (A B : TopologicalSpace.Opens M) : Prop :=
  ∀ (x : M) (y : M) (hxA : x ∈ A) (hyA : y ∈ A) (hxB : x ∈ B) (hyB : y ∈ B),
    riemannianEDistOf (g.restrictOpen A) ⟨x, hxA⟩ ⟨y, hyA⟩ ≤
      riemannianEDistOf (g.restrictOpen B) ⟨x, hxB⟩ ⟨y, hyB⟩

theorem openEDistDomination_of_subset (g : SmoothRiemannianMetric I M)
    {A B : TopologicalSpace.Opens M} (hBA : B ≤ A) : OpenEDistDomination g A B :=
  fun x y _ _ hxB hyB =>
    riemannianEDistOf_restrictOpen_le_of_subset g hBA ⟨x, hxB⟩ ⟨y, hyB⟩

def puncturedRealLineOpen : TopologicalSpace.Opens ℝ :=
  ⟨{x : ℝ | x ≠ 0}, isOpen_compl_singleton⟩

def puncturedRealLineNeg : ↥puncturedRealLineOpen :=
  ⟨-1, by exact (by norm_num : (-1 : ℝ) ≠ 0)⟩

def puncturedRealLinePos : ↥puncturedRealLineOpen :=
  ⟨1, by exact (by norm_num : (1 : ℝ) ≠ 0)⟩

theorem puncturedRealLine_isEmpty_path :
    IsEmpty (Path puncturedRealLineNeg puncturedRealLinePos) := by
  refine ⟨?_⟩
  rintro γ
  have hcont : Continuous fun t : unitInterval => ((γ t : ↥puncturedRealLineOpen) : ℝ) :=
    continuous_subtype_val.comp γ.continuous
  have h0 : ((γ (0 : unitInterval) : ↥puncturedRealLineOpen) : ℝ) = -1 := by
    rw [γ.source, puncturedRealLineNeg]
  have h1 : ((γ (1 : unitInterval) : ↥puncturedRealLineOpen) : ℝ) = 1 := by
    rw [γ.target, puncturedRealLinePos]
  have hmem : (0 : ℝ) ∈ Icc
      (((fun t : unitInterval => ((γ t : ↥puncturedRealLineOpen) : ℝ))
        (0 : unitInterval)))
      (((fun t : unitInterval => ((γ t : ↥puncturedRealLineOpen) : ℝ)) 1)) := by
    simp only [h0, h1]
    norm_num
  obtain ⟨c, -, hcv⟩ := intermediate_value_Icc (show (0 : unitInterval) ≤ 1 from zero_le_one)
    hcont.continuousOn hmem
  exact (γ c).2 hcv

theorem not_openEDistDomination_puncturedRealLine :
    ¬ OpenEDistDomination (Geometry.standardEuclideanMetric ℝ) puncturedRealLineOpen ⊤ := by
  intro h
  have htop : riemannianEDistOf
      ((Geometry.standardEuclideanMetric ℝ).restrictOpen puncturedRealLineOpen)
      puncturedRealLineNeg puncturedRealLinePos = ⊤ := by
    rw [edistOf_iInf]
    exact le_antisymm le_top
      (le_iInf fun γ => (puncturedRealLine_isEmpty_path.false γ).elim)
  have hbase : riemannianEDistOf
      ((Geometry.standardEuclideanMetric ℝ).restrictOpen (⊤ : TopologicalSpace.Opens ℝ))
      (⟨(-1 : ℝ), trivial⟩ : ↥(⊤ : TopologicalSpace.Opens ℝ))
      ⟨(1 : ℝ), trivial⟩ = ENNReal.ofReal 2 := by
    rw [DifferentialGeometry.riemannianEDistOf_restrictOpen_of_isClosed _ _
      (show IsClosed (↑(⊤ : TopologicalSpace.Opens ℝ) : Set ℝ) from isClosed_univ)]
    rw [Geometry.riemannianEDistOf_standardEuclideanMetric, edist_dist, Real.dist_eq]
    norm_num
  have hle := h (-1) 1 puncturedRealLineNeg.2 puncturedRealLinePos.2 trivial trivial
  change riemannianEDistOf
      ((Geometry.standardEuclideanMetric ℝ).restrictOpen puncturedRealLineOpen)
      puncturedRealLineNeg puncturedRealLinePos ≤
    riemannianEDistOf
      ((Geometry.standardEuclideanMetric ℝ).restrictOpen (⊤ : TopologicalSpace.Opens ℝ))
      (⟨(-1 : ℝ), trivial⟩ : ↥(⊤ : TopologicalSpace.Opens ℝ))
      ⟨(1 : ℝ), trivial⟩ at hle
  rw [htop, hbase] at hle
  exact absurd hle (by simp)

theorem puncturedRealLine_quadBound_and_not_openEDistDomination :
    (∀ x : ↥puncturedRealLineOpen, ∀ v : TangentSpace (𝓘(ℝ, ℝ)) x,
      ((Geometry.standardEuclideanMetric ℝ).restrictOpen puncturedRealLineOpen).inner x v v ≤
        (1 : ℝ) ^ 2 *
          ((Geometry.standardEuclideanMetric ℝ).restrictOpen puncturedRealLineOpen).inner x v v) ∧
      ¬ OpenEDistDomination (Geometry.standardEuclideanMetric ℝ) puncturedRealLineOpen ⊤ :=
  ⟨fun _ _ => by rw [one_pow, one_mul], not_openEDistDomination_puncturedRealLine⟩

theorem openEDistDomination_top (g : SmoothRiemannianMetric I M)
    (A : TopologicalSpace.Opens M) : OpenEDistDomination g ⊤ A :=
  openEDistDomination_of_subset g le_top

theorem openEDistDomination_puncturedRealLine_top :
    OpenEDistDomination (Geometry.standardEuclideanMetric ℝ) ⊤ puncturedRealLineOpen :=
  openEDistDomination_top _ _

end DifferentialGeometry.Geometry.Metric

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}

namespace OrientedThreeStage

variable (P : OrientedThreeStage.{u})

theorem componentOpen_isClosed (c : ConnectedComponents P.Carrier) :
    IsClosed (P.componentOpen c : Set P.Carrier) := by
  obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
  have hset : (P.componentOpen (ConnectedComponents.mk p) : Set P.Carrier) =
      connectedComponent p := by
    ext z
    exact ConnectedComponents.coe_eq_coe'
  rw [hset]
  exact isClosed_connectedComponent

theorem edistOf_componentMetric (g : P.Metric) (c : ConnectedComponents P.Carrier)
    (x y : (P.component c).Carrier) :
    riemannianEDistOf (P.componentMetric g c) x y = riemannianEDistOf g x.1 y.1 :=
  DifferentialGeometry.riemannianEDistOf_restrictOpen_of_isClosed g (P.componentOpen c)
    (P.componentOpen_isClosed c) x y

end OrientedThreeStage

namespace GeometricCutoffRecord

def TerminalParentRegionContainment (G : GeometricCutoffRecord H i parameters) : Prop :=
  ∀ c : ConnectedComponents (H.stage i.succ).Carrier,
    (H.stage i.castSucc).componentOpen (G.transition.childParent c) ≤
      (H.event i).incoming.terminalRegularOpen

def TerminalParentRegionRetainedContainment (G : GeometricCutoffRecord H i parameters) : Prop :=
  ∀ c : ConnectedComponents (H.stage i.succ).Carrier, ∀ x : (G.Parent c).Carrier,
    x.1 ∈ Subtype.val '' (H.event i).transition.trace.retainedCore

theorem terminalParentRegionContainment_of_retained
    (G : GeometricCutoffRecord H i parameters)
    (h : G.TerminalParentRegionRetainedContainment) : G.TerminalParentRegionContainment := by
  intro c x hx
  obtain ⟨y, hy, hyx⟩ := h c ⟨x, hx⟩
  have hxy : x = (y : (H.stage i.castSucc).Carrier) := hyx.symm
  rw [hxy]
  exact G.retained_terminal y hy

def TerminalParentRegionNoShortcut (G : GeometricCutoffRecord H i parameters)
    (Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c)
    (s₀ : ℝ) : Prop :=
  ∀ c, ∀ s ∈ Ioo s₀ (H.time i.succ), ∀ x ∈ (Kc c).support.region, ∃ U ∈ 𝓝 x,
    (∀ y ∈ U, y.1 ∈ (H.event i).incoming.terminalRegularRegion) ∧
    ∀ y ∈ U, ∀ z ∈ U,
      ∀ hy : y.1 ∈ (H.event i).incoming.terminalRegularRegion,
      ∀ hz : z.1 ∈ (H.event i).incoming.terminalRegularRegion,
      riemannianEDistOf (((H.event i).incoming.flow.base.metric s).restrictOpen
          (H.event i).incoming.terminalRegularOpen) ⟨y.1, hy⟩ ⟨z.1, hz⟩ ≤
      riemannianEDistOf ((H.stage i.castSucc).componentMetric
        ((H.event i).incoming.flow.base.metric s) (G.transition.childParent c)) y z

def TerminalParentRegionAmbientConvexity (G : GeometricCutoffRecord H i parameters)
    (Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c)
    (s₀ : ℝ) : Prop :=
  ∀ c, ∀ s ∈ Ioo s₀ (H.time i.succ), ∀ x ∈ (Kc c).support.region, ∃ U ∈ 𝓝 x,
    (∀ y ∈ U, y.1 ∈ (H.event i).incoming.terminalRegularRegion) ∧
    ∀ y ∈ U, ∀ z ∈ U,
      ∀ hy : y.1 ∈ (H.event i).incoming.terminalRegularRegion,
      ∀ hz : z.1 ∈ (H.event i).incoming.terminalRegularRegion,
      riemannianEDistOf (((H.event i).incoming.flow.base.metric s).restrictOpen
          (H.event i).incoming.terminalRegularOpen) ⟨y.1, hy⟩ ⟨z.1, hz⟩ =
      riemannianEDistOf ((H.event i).incoming.flow.base.metric s) y.1 z.1

theorem terminalParentRegionEDistComparison_of_containment
    (G : GeometricCutoffRecord H i parameters) (hregion : G.TerminalParentRegionContainment)
    (c : ConnectedComponents (H.stage i.succ).Carrier) (s : ℝ) (y z : (G.Parent c).Carrier)
    (hy : y.1 ∈ (H.event i).incoming.terminalRegularRegion)
    (hz : z.1 ∈ (H.event i).incoming.terminalRegularRegion) :
    riemannianEDistOf (((H.event i).incoming.flow.base.metric s).restrictOpen
        (H.event i).incoming.terminalRegularOpen) ⟨y.1, hy⟩ ⟨z.1, hz⟩ ≤
      riemannianEDistOf ((H.stage i.castSucc).componentMetric
        ((H.event i).incoming.flow.base.metric s) (G.transition.childParent c)) y z := by
  have hle := DifferentialGeometry.Geometry.Metric.riemannianEDistOf_restrictOpen_le_of_subset
    ((H.event i).incoming.flow.base.metric s) (hregion c) y z
  have hy' : (⟨y.1, hy⟩ : ↥(H.event i).incoming.terminalRegularOpen) =
      TopologicalSpace.Opens.inclusion (hregion c) y := Subtype.ext rfl
  have hz' : (⟨z.1, hz⟩ : ↥(H.event i).incoming.terminalRegularOpen) =
      TopologicalSpace.Opens.inclusion (hregion c) z := Subtype.ext rfl
  rw [hy', hz']
  exact hle

theorem terminalParentRegionNoShortcut_of_containment
    (G : GeometricCutoffRecord H i parameters) (hregion : G.TerminalParentRegionContainment)
    (Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c)
    (s₀ : ℝ) : G.TerminalParentRegionNoShortcut Kc s₀ := by
  intro c s _ x _
  exact ⟨univ, Filter.univ_mem, fun y _ => hregion c y.2,
    fun y _ z _ hy hz =>
      G.terminalParentRegionEDistComparison_of_containment hregion c s y z hy hz⟩

theorem terminalParentRegionNoShortcut_iff_ambientConvexity
    (G : GeometricCutoffRecord H i parameters)
    (Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c)
    (s₀ : ℝ) :
    G.TerminalParentRegionNoShortcut Kc s₀ ↔ G.TerminalParentRegionAmbientConvexity Kc s₀ := by
  constructor
  · intro h c s hs x hx
    obtain ⟨U, hU, hreg, hle⟩ := h c s hs x hx
    refine ⟨U, hU, hreg, fun y hy z hz hyr hzr => le_antisymm ?_ ?_⟩
    · exact (hle y hy z hz hyr hzr).trans_eq
        (OrientedThreeStage.edistOf_componentMetric (H.stage i.castSucc)
          ((H.event i).incoming.flow.base.metric s) (G.transition.childParent c) y z)
    · exact DifferentialGeometry.riemannianEDistOf_le_restrictOpen
        ((H.event i).incoming.flow.base.metric s) (H.event i).incoming.terminalRegularOpen
        ⟨y.1, hyr⟩ ⟨z.1, hzr⟩
  · intro h c s hs x hx
    obtain ⟨U, hU, hreg, heq⟩ := h c s hs x hx
    refine ⟨U, hU, hreg, fun y hy z hz hyr hzr => ?_⟩
    rw [heq y hy z hz hyr hzr]
    exact (OrientedThreeStage.edistOf_componentMetric (H.stage i.castSucc)
      ((H.event i).incoming.flow.base.metric s) (G.transition.childParent c) y z).ge

end GeometricCutoffRecord

end DifferentialGeometry.RicciFlow.Surgery.Topology
end
end TerminalRegionConvexitySource

section TerminalCoreTruncationSource

set_option autoImplicit false
noncomputable section

open Set Function TopologicalSpace Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace TerminalCorePresentation

variable {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ)

def truncatedCore (c : ConnectedComponents D.slab.terminalRegularOpen)
    (t : P.hornIndex c → ℝ) : Set D.slab.terminalRegularOpen :=
  P.core c ∪ ⋃ e, P.horn c e '' (univ ×ˢ Icc (0 : ℝ) (t e))

def hornTail (c : ConnectedComponents D.slab.terminalRegularOpen)
    (e : P.hornIndex c) (a : ℝ) : Set D.slab.terminalRegularOpen :=
  P.horn c e '' (univ ×ˢ Ici a)

theorem truncatedCore_isCompact
    (c : ConnectedComponents D.slab.terminalRegularOpen) (hc : c ∈ P.component)
    (t : P.hornIndex c → ℝ) : IsCompact (P.truncatedCore c t) := by
  let : Finite (P.hornIndex c) := P.hornIndex_finite c
  simpa only [TerminalCorePresentation.truncatedCore] using
    DifferentialGeometry.Topology.isCompact_union_halfCylinderTruncations (K := P.core c) (h := fun e => P.horn c e)
      (P.core_isCompact c hc) (fun e => P.horn_proper c e) t

theorem hornTail_isClosed
    (c : ConnectedComponents D.slab.terminalRegularOpen)
    (e : P.hornIndex c) (a : ℝ) (ha : 0 ≤ a) : IsClosed (P.hornTail c e a) := by
  have heq : P.hornTail c e a =
      (fun p : HalfNeckCylinder => P.horn c e p.val) '' {p : HalfNeckCylinder | a ≤ p.val.2} := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, ha.trans hp.2⟩, hp.2, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.val, ⟨mem_univ _, hp⟩, rfl⟩
  rw [heq]
  exact (P.horn_proper c e).isClosedMap _
    (isClosed_le continuous_const continuous_subtype_val.snd)

theorem truncatedCore_subset_component
    (c : ConnectedComponents D.slab.terminalRegularOpen) (hc : c ∈ P.component)
    (t : P.hornIndex c → ℝ) :
    P.truncatedCore c t ⊆ {x | ConnectedComponents.mk x = c} := by
  intro x hx
  rw [P.horn_covers_component c hc]
  rcases hx with hx | hx
  · exact Or.inl hx
  · obtain ⟨e, p, hp, rfl⟩ := mem_iUnion.mp hx
    exact Or.inr (mem_iUnion.mpr ⟨e, ⟨⟨p, hp.2.1⟩, rfl⟩⟩)

theorem component_subset_truncatedCore_union_tails
    (c : ConnectedComponents D.slab.terminalRegularOpen) (hc : c ∈ P.component)
    (t : P.hornIndex c → ℝ) :
    {x | ConnectedComponents.mk x = c} ⊆ P.truncatedCore c t ∪ ⋃ e, P.hornTail c e (t e) := by
  intro x hx
  rw [P.horn_covers_component c hc] at hx
  rcases hx with hx | hx
  · exact Or.inl (Or.inl hx)
  · obtain ⟨e, p, rfl⟩ := mem_iUnion.mp hx
    by_cases hp : p.val.2 ≤ t e
    · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨e, p.val, ⟨mem_univ _, p.property, hp⟩, rfl⟩))
    · exact Or.inr (mem_iUnion.mpr ⟨e, p.val, ⟨mem_univ _, (lt_of_not_ge hp).le⟩, rfl⟩)

theorem truncatedCore_inter_tail_subset_slice
    (c : ConnectedComponents D.slab.terminalRegularOpen)
    (t : P.hornIndex c → ℝ) (ht : ∀ e, 0 < t e) (e : P.hornIndex c) :
    P.truncatedCore c t ∩ P.hornTail c e (t e) ⊆
      range (fun y : Sphere 2 => P.horn c e (y, t e)) := by
  rintro x ⟨hx, p, hp, hpx⟩
  rcases hx with hx | hx
  · have hpos : 0 < p.2 := lt_of_lt_of_le (ht e) hp.2
    exact False.elim (P.horn_pos_notMem_core c e p.1 hpos (hpx.symm ▸ hx))
  · obtain ⟨e', q, hq, hqx⟩ := mem_iUnion.mp hx
    have he : e' = e := by
      by_contra hne
      exact Set.disjoint_left.mp (P.horn_range_disjoint c e' e hne)
        ⟨⟨q, hq.2.1⟩, hqx⟩ ⟨⟨p, (ht e).le.trans hp.2⟩, hpx⟩
    subst e'
    have hqp : q = p := P.horn_injOn c e ⟨hq.1, hq.2.1⟩
      ⟨hp.1, (ht e).le.trans hp.2⟩ (hqx.trans hpx.symm)
    have htq : p.2 = t e := le_antisymm (hqp ▸ hq.2.2) hp.2
    refine ⟨p.1, ?_⟩
    simpa only [← htq] using hpx

theorem truncatedCore_frontier_subset_slices
    (c : ConnectedComponents D.slab.terminalRegularOpen) (hc : c ∈ P.component)
    (t : P.hornIndex c → ℝ) (ht : ∀ e, 0 < t e) :
    frontier (P.truncatedCore c t) ⊆
      ⋃ e, range (fun y : Sphere 2 => P.horn c e (y, t e)) := by
  let : Finite (P.hornIndex c) := P.hornIndex_finite c
  let : LocallyPathConnectedSpace D.slab.terminalRegularOpen :=
    DifferentialGeometry.Topology.Manifold.locallyPathConnectedSpace_of_modelWithCorners ThreeModel
  let C : Set D.slab.terminalRegularOpen := {x | ConnectedComponents.mk x = c}
  have hopen : IsOpen C :=
    (isOpen_discrete ({c} : Set (ConnectedComponents D.slab.terminalRegularOpen))).preimage
      ConnectedComponents.continuous_coe
  have hclosed : IsClosed C :=
    (isClosed_discrete ({c} : Set (ConnectedComponents D.slab.terminalRegularOpen))).preimage
      ConnectedComponents.continuous_coe
  have hgen := DifferentialGeometry.Topology.isCompact_union_halfCylinderTruncation
    (C := C) (K := P.core c) (h := fun e => P.horn c e) ⟨hclosed, hopen⟩
    (P.core_isCompact c hc) (fun e => P.horn_proper c e) (fun e => P.horn_injOn c e)
    (fun e e' hne => P.horn_range_disjoint c e e' hne) (fun e => P.horn_meets_core c e)
    (P.horn_covers_component c hc) t ht
  have hslice : (⋃ e, P.horn c e '' (univ ×ˢ ({t e} : Set ℝ))) =
      ⋃ e, range (fun y : Sphere 2 => P.horn c e (y, t e)) := by
    ext x
    simp
  simpa only [TerminalCorePresentation.truncatedCore, C, hslice] using hgen.2

end TerminalCorePresentation

end DifferentialGeometry.RicciFlow.Surgery.Topology

end

set_option autoImplicit false
noncomputable section

open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.TerminalCorePresentation

universe u

variable {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ)

def truncatedRegion (t : ∀ c, P.hornIndex c → ℝ) : Set D.slab.terminalRegularOpen :=
  ⋃ c ∈ P.component, P.truncatedCore c (t c)

theorem truncatedRegion_isCompact (t : ∀ c, P.hornIndex c → ℝ) :
    IsCompact (P.truncatedRegion t) :=
  P.component_finite.isCompact_biUnion (fun c hc => P.truncatedCore_isCompact c hc (t c))

theorem truncatedRegion_frontier_subset_slices (t : ∀ c, P.hornIndex c → ℝ)
    (ht : ∀ c e, 0 < t c e) :
    frontier (P.truncatedRegion t) ⊆
      ⋃ c ∈ P.component, ⋃ e, range (fun y : Sphere 2 => P.horn c e (y, t c e)) := by
  intro x hx
  have hxK := (P.truncatedRegion_isCompact t).isClosed.frontier_subset hx
  obtain ⟨c, hc, hxC⟩ := mem_iUnion₂.mp hxK
  have hxF : x ∈ frontier (P.truncatedCore c (t c)) := by
    refine ⟨subset_closure hxC, ?_⟩
    intro hxc
    have hsub : P.truncatedCore c (t c) ⊆ P.truncatedRegion t :=
      fun y hy => mem_iUnion₂.mpr ⟨c, hc, hy⟩
    exact hx.2 (interior_mono hsub hxc)
  exact mem_iUnion₂.mpr ⟨c, hc, P.truncatedCore_frontier_subset_slices c hc (t c) (ht c) hxF⟩

theorem low_subset_truncatedRegion (t : ∀ c, P.hornIndex c → ℝ) :
    {x : D.slab.terminalRegularOpen | metricScalarAt D.terminal.metric x ≤ (P.coreRadius ^ 2)⁻¹} ⊆
      P.truncatedRegion t := by
  intro x hx
  have hc : ConnectedComponents.mk x ∈ P.component :=
    (P.component_iff_meets_low _).mpr ⟨x, rfl, hx⟩
  exact mem_iUnion₂.mpr ⟨ConnectedComponents.mk x, hc,
    Or.inl (interior_subset (P.low_mem_interior_core _ hc x rfl hx))⟩

theorem ambient_truncatedRegion_frontier_subset_slices
    (t : ∀ c, P.hornIndex c → ℝ) (ht : ∀ c e, 0 < t c e) :
    frontier ((Subtype.val : D.slab.terminalRegularOpen → D.stage.Carrier) '' P.truncatedRegion t) ⊆
      ⋃ c ∈ P.component, ⋃ e, range (fun y : Sphere 2 => (P.horn c e (y, t c e)).val) := by
  erw [← DifferentialGeometry.Topology.Embedding.image_frontier_of_isOpenEmbedding_of_isCompact
    D.slab.terminalRegularOpen.isOpen.isOpenEmbedding_subtypeVal (P.truncatedRegion_isCompact t)]
  rintro x ⟨y, hy, rfl⟩
  obtain ⟨c, hc, e, z, hz⟩ := by
    simpa only [mem_iUnion, mem_range] using P.truncatedRegion_frontier_subset_slices t ht hy
  exact mem_iUnion₂.mpr ⟨c, hc, mem_iUnion.mpr ⟨e, z, congrArg Subtype.val hz⟩⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology.TerminalCorePresentation

end
end TerminalCoreTruncationSource

section TerminalCurvatureConvergenceSource


open Bundle Manifold Filter Set
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

universe u
variable {P : OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}

theorem TerminalLimitMetric.tendsto_inner (L : G.TerminalLimitMetric)
    (x : G.terminalRegularOpen) (v w : TangentSpace ThreeModel x) :
    Tendsto (fun t => ((G.flow.base.metric t).restrictOpen G.terminalRegularOpen).inner x v w)
      (𝓝[<] s) (𝓝 (L.metric.inner x v w)) := by
  let A := Real.sqrt (L.metric.inner x v v) * Real.sqrt (L.metric.inner x w w)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨d, hd, hbound⟩ := L.converges {x} isCompact_singleton 0 (ε / (A + 1))
    (div_pos hε (by linarith))
  filter_upwards [Ioo_mem_nhdsLT hd.2] with t ht
  have hdiff := metricDifference_abs_le
    ((G.flow.base.metric t).restrictOpen G.terminalRegularOpen) L.metric L.metric x v w
  have hb := (hbound t ht x (mem_singleton x)).le
  have hmul := mul_le_mul_of_nonneg_right hb hA
  have hh : ε / (A + 1) * A < ε := by
    have h := (div_mul_cancel₀ ε (by linarith : A + 1 ≠ 0))
    have hp : 0 < ε / (A + 1) := div_pos hε (by linarith)
    nlinarith
  rw [Real.dist_eq]
  exact hdiff.trans_lt (by simpa only [mul_assoc, A] using hmul.trans_lt hh)

private theorem terminalCurvature_delta_bounds {A ε : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) :
    let δ := min (1 / 6) (ε / (A + 1))
    0 < δ ∧ δ ≤ 1 / 6 ∧ δ * A < ε := by
  dsimp only
  have hpos : 0 < A + 1 := lt_add_of_le_of_pos hA zero_lt_one
  have hδ : 0 < min (1 / 6) (ε / (A + 1)) :=
    lt_min (by norm_num) (div_pos hε hpos)
  refine ⟨hδ, min_le_left _ _, ?_⟩
  have hm := (le_div_iff₀ hpos).mp (min_le_right (1 / 6) (ε / (A + 1)))
  exact (mul_lt_mul_of_pos_left (lt_add_one A) hδ).trans_le hm

theorem TerminalLimitMetric.tendsto_metricRm04StandardAt (L : G.TerminalLimitMetric)
    (x : G.terminalRegularOpen) (v w u z : TangentSpace ThreeModel x) :
    Tendsto (fun t => metricRm04StandardAt
      ((G.flow.base.metric t).restrictOpen G.terminalRegularOpen) x v w u z)
      (𝓝[<] s) (𝓝 (metricRm04StandardAt L.metric x v w u z)) := by
  have : CovariantDerivative.ContMDiffCovariantDerivative
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := ThreeModel) (L.metric)) ∞ := by
    exact
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection_contMDiffCovariantDerivative (I := ThreeModel) (L.metric))
  let A := Real.sqrt (L.metric.inner x z z) *
      Real.sqrt (L.metric.inner x (riemannOp (cov := leviCivitaConnection L.metric) x v w u)
        (riemannOp (cov := leviCivitaConnection L.metric) x v w u)) +
      864 * Real.sqrt (L.metric.inner x v v) * Real.sqrt (L.metric.inner x w w) *
        Real.sqrt (L.metric.inner x u u) * Real.sqrt (L.metric.inner x z z)
  have hA : 0 ≤ A :=
    add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (mul_nonneg (mul_nonneg (mul_nonneg
        (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := min (1 / 6) (ε / (A + 1))
  obtain ⟨hδ, hδ6, hδA⟩ := terminalCurvature_delta_bounds hA hε
  obtain ⟨d0, hd0, hb0⟩ := L.converges {x} isCompact_singleton 0 δ hδ
  obtain ⟨d1, hd1, hb1⟩ := L.converges {x} isCompact_singleton 1 δ hδ
  obtain ⟨d2, hd2, hb2⟩ := L.converges {x} isCompact_singleton 2 δ hδ
  filter_upwards [Ioo_mem_nhdsLT (max_lt hd0.2 (max_lt hd1.2 hd2.2))] with t ht
  have hjet : ∀ k ≤ 2, metricDerivNorm k
      ((G.flow.base.metric t).restrictOpen G.terminalRegularOpen) L.metric L.metric x ≤ δ := by
    intro k hk
    cases k with
    | zero =>
      exact (hb0 t ⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩ x (mem_singleton x)).le
    | succ k =>
      cases k with
      | zero =>
        exact (hb1 t ⟨((le_max_left _ _).trans (le_max_right _ _)).trans_lt ht.1, ht.2⟩ x (mem_singleton x)).le
      | succ k =>
        have hk0 : k = 0 := Nat.eq_zero_of_le_zero
          (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hk))
        subst k
        exact (hb2 t ⟨((le_max_right _ _).trans (le_max_right _ _)).trans_lt ht.1, ht.2⟩ x (mem_singleton x)).le
  have hn : (Module.finrank ℝ ThreeSpace : ℝ) * δ ≤ 1 / 2 := by
    simp only [ThreeSpace, finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat]
    linarith only [hδ6]
  have hb := metricRm04_difference_le_of_metricDerivNorm_le L.metric
    ((G.flow.base.metric t).restrictOpen G.terminalRegularOpen) x hδ.le
    (by linarith only [hδ6]) hn hjet v w u z
  rw [Real.dist_eq]
  exact hb.trans_lt hδA

end DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

open DifferentialGeometry.Geometry.Curvature.DimensionThree

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

universe u
variable {P : OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}

theorem TerminalLimitMetric.tendsto_leastCurvatureOperatorEigenvalueAt
    (L : G.TerminalLimitMetric) (x : G.terminalRegularOpen) :
    Tendsto (fun t => leastCurvatureOperatorEigenvalueAt (G.flow.base.metric t) x.1
      (metricAlgebraicCurvatureTensorAt (G.flow.base.metric t) x.1)) (𝓝[<] s)
      (𝓝 (leastCurvatureOperatorEigenvalueAt L.metric x (metricAlgebraicCurvatureTensorAt L.metric x))) := by
  let : SecondCountableTopology P.Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact ThreeSpace P.Carrier
  let : LocallyCompactSpace G.terminalRegularOpen :=
    ChartedSpace.locallyCompactSpace ThreeSpace G.terminalRegularOpen
  let : SigmaCompactSpace G.terminalRegularOpen := inferInstance
  let g (t : ℝ) := (G.flow.base.metric t).restrictOpen G.terminalRegularOpen
  have hg : ∀ v w : TangentSpace ThreeModel x,
      Tendsto (fun t => (g t).inner x v w) (𝓝[<] s) (𝓝 (L.metric.inner x v w)) :=
    L.tendsto_inner x
  have hA : ∀ v w u z : TangentSpace ThreeModel x,
      Tendsto (fun t => tensor04StandardAt (metricAlgebraicCurvatureTensorAt (g t) x).1 v w u z)
        (𝓝[<] s) (𝓝 (tensor04StandardAt (metricAlgebraicCurvatureTensorAt L.metric x).1 v w u z)) :=
    L.tendsto_metricRm04StandardAt x
  have h := leastCurvatureOperatorEigenvalueAt_tendsto_of_components
    (I := ThreeModel) (g := g) (A := fun t => metricAlgebraicCurvatureTensorAt (g t) x)
    (by simp [ThreeSpace]) L.metric x (metricAlgebraicCurvatureTensorAt L.metric x) hg hA
  simpa only [g, leastCurvatureOperatorEigenvalueAt_restrictOpen] using h

end DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab
end TerminalCurvatureConvergenceSource

section TerminalMetricCompactComparisonSource

set_option autoImplicit false

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace OrientedThreeStage.IncomingSlab

variable {P : OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}

theorem TerminalLimitMetric.exists_compact_relative_quad_bound (L : G.TerminalLimitMetric)
    {K : Set G.terminalRegularOpen} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ d ∈ Ico a s, ∀ t ∈ Ioo d s, ∀ x ∈ K, ∀ v : TangentSpace ThreeModel x,
      |((G.flow.base.metric t).restrictOpen G.terminalRegularOpen).inner x v v -
        L.metric.inner x v v| ≤ ε *
        ((G.flow.base.metric t).restrictOpen G.terminalRegularOpen).inner x v v := by
  let : SecondCountableTopology P.Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact ThreeSpace P.Carrier
  let : LocallyCompactSpace G.terminalRegularOpen :=
    ChartedSpace.locallyCompactSpace ThreeSpace G.terminalRegularOpen
  have he : 0 < 1 + ε := by linarith
  obtain ⟨d, hd, hbound⟩ := L.converges K hK 0 (ε / (1 + ε)) (div_pos hε he)
  refine ⟨d, hd, ?_⟩
  intro t ht x hx v
  let gt := (G.flow.base.metric t).restrictOpen G.terminalRegularOpen
  have herr := DifferentialGeometry.CheegerGromovCompactness.metricDifference_abs_le
    gt L.metric L.metric x v v
  rw [mul_assoc, Real.mul_self_sqrt (DifferentialGeometry.metric_inner_self_nonneg
    L.metric x v)] at herr
  have herr' := herr.trans (mul_le_mul_of_nonneg_right (hbound t ht x hx).le
    (DifferentialGeometry.metric_inner_self_nonneg L.metric x v))
  have heq : (1 + ε) * (ε / (1 + ε)) = ε := by
    field_simp
  have hnorm : |gt.inner x v v - L.metric.inner x v v| ≤ ε * gt.inner x v v := by
    have habs : 0 ≤ |gt.inner x v v - L.metric.inner x v v| := abs_nonneg _
    have hscaled := mul_le_mul_of_nonneg_left herr' he.le
    rw [← mul_assoc, heq] at hscaled
    have hless : L.metric.inner x v v - gt.inner x v v ≤
        |gt.inner x v v - L.metric.inner x v v| := by
      linarith [neg_abs_le (gt.inner x v v - L.metric.inner x v v)]
    nlinarith
  exact hnorm

theorem TerminalLimitMetric.exists_compact_quad_bound (L : G.TerminalLimitMetric)
    {K : Set G.terminalRegularOpen} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ d ∈ Ico a s, ∀ t ∈ Ioo d s, ∀ x ∈ K, ∀ v : TangentSpace ThreeModel x,
      L.metric.inner x v v ≤ (1 + ε) *
        ((G.flow.base.metric t).restrictOpen G.terminalRegularOpen).inner x v v := by
  obtain ⟨d, hd, hbound⟩ := L.exists_compact_relative_quad_bound hK hε
  refine ⟨d, hd, ?_⟩
  intro t ht x hx v
  have h := (abs_le.mp (hbound t ht x hx v)).1
  linarith

end OrientedThreeStage.IncomingSlab

end DifferentialGeometry.RicciFlow.Surgery.Topology
end TerminalMetricCompactComparisonSource

section TerminalNeckNormalizationSource
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Topology.Manifold

noncomputable section

open Set Filter Manifold
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology BigOperators NNReal
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Surgery.Topology

section Scalar

open DifferentialGeometry.Geometry.Curvature

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeSpaceModel ∞ M] [T2Space M]
  {D : RealTimeInterval} {S : SolutionOn (I := ThreeSpaceModel) (M := M) D}
  {eps δ t : ℝ} {x : M}

theorem StrongNeck.scalar_upper_bound_neckBuffer (nk : StrongNeck S eps x t)
    (hfit : δ⁻¹ + 1 ≤ eps⁻¹) (z : neckBuffer δ) :
    S.scalar t (nk.map z.val) ≤ (1 + 4323 * eps) * S.scalar t x := by
  obtain ⟨V, Φ, hmap, hbound⟩ := nk.exists_neckBuffer_pullback_bound hfit
  let C : Geometry.Neck.cylindricalChart ThreeSpaceModel (M := M) :=
    { domain := neckBuffer δ
      target := V
      chart := Φ
      scale := S.scalar t x
      scale_pos := nk.Q_pos }
  have hinv : (2 : ℝ) ≤ eps⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ nk.eps_pos).2
    linarith [nk.eps_small]
  have hceil : 2 ≤ Nat.ceil eps⁻¹ := by
    exact_mod_cast hinv.trans (Nat.le_ceil eps⁻¹)
  have hclose : C.metricCloseOn (S.base.metric t) eps Set.univ := by
    intro y _ j hj
    change metricDerivNorm j
      (Diffeomorph.pullbackMetricCross
        (scaleMetric (S.scalar t x) nk.Q_pos ((S.base.metric t).restrictOpen V)) Φ)
      _ _ y ≤ eps
    rw [Diffeomorph.pullbackMetricCross_scaleMetric,
      ← roundCylinderMetric_eq_geometry]
    exact hbound j (hj.trans hceil) y
  have hscalar := C.scalar_comparison_of_metricCloseOn (S.base.metric t) eps
    (by linarith [nk.eps_small]) hclose (Φ z : M)
    ⟨Φ z, ⟨z, Set.mem_univ _, rfl⟩, rfl⟩
  have hu := (abs_le.mp hscalar).2
  change metricScalarAt (S.base.metric t) (Φ z : M) / S.scalar t x - 1 ≤
    4323 * eps at hu
  rw [hmap] at hu
  apply (div_le_iff₀ nk.Q_pos).mp
  change metricScalarAt (S.base.metric t) (nk.map z.val) / S.scalar t x ≤ _
  linarith

end Scalar

universe u

variable {P : OrientedThreeStage.{u}} {a s : ℝ}

theorem _root_.DifferentialGeometry.Geometry.Neck.SpatialNeck.exists_terminal_neckBuffer_pullback_bound
    (G : P.IncomingSlab a s) {eps δ t : ℝ} {x : G.terminalRegularOpen}
    (nk : SpatialNeck (G.flow.base.metric t) eps x.val) (hfit : δ⁻¹ + 1 ≤ eps⁻¹)
    (hregular : ∀ z : neckBuffer δ, nk.map z.val ∈ G.terminalRegularRegion) :
    ∃ (V : TopologicalSpace.Opens G.terminalRegularOpen)
      (Φ : neckBuffer δ ≃ₘ⟮Geometry.Neck.CylinderModel, ThreeSpaceModel⟯ V),
      (∀ z : neckBuffer δ, (Φ z).val.val = nk.map z.val) ∧
      ∀ j ≤ ⌈eps⁻¹⌉₊, ∀ z : neckBuffer δ,
        metricDerivNorm j
          (DifferentialGeometry.scaleMetric (G.flow.scalar t x.val) nk.Q_pos
            (Diffeomorph.pullbackMetricCross
              (((G.flow.base.metric t).restrictOpen G.terminalRegularOpen).restrictOpen V) Φ))
          (Surgery.Topology.roundCylinderMetric.restrictOpen (neckBuffer δ))
          (Surgery.Topology.roundCylinderMetric.restrictOpen (neckBuffer δ)) z ≤ eps := by
  obtain ⟨W, Ψ, hmap, hbound⟩ := nk.exists_neckBuffer_pullback_bound hfit
  have hW : W ≤ G.terminalRegularOpen := by
    intro y hy
    obtain ⟨z, hz⟩ := Ψ.surjective ⟨y, hy⟩
    have hzy : (Ψ z : P.Carrier) = y := congrArg Subtype.val hz
    rw [← hzy, hmap]
    exact hregular z
  let V : TopologicalSpace.Opens G.terminalRegularOpen :=
    nestedOpen (U := G.terminalRegularOpen) (V := W)
  let Φ : neckBuffer δ ≃ₘ⟮Geometry.Neck.CylinderModel, ThreeSpaceModel⟯ V := Ψ.trans (flatNestedDiffeo (I := ThreeSpaceModel) hW)
  have hderiv (z : neckBuffer δ) : mfderiv Geometry.Neck.CylinderModel ThreeSpaceModel Φ z = mfderiv Geometry.Neck.CylinderModel ThreeSpaceModel Ψ z := by
    have h₁ := DifferentialGeometry.mfderiv_subtypeVal_comp (I := Geometry.Neck.CylinderModel) (J := ThreeSpaceModel) Φ z
    have h₂ := DifferentialGeometry.mfderiv_subtypeVal_comp (I := Geometry.Neck.CylinderModel) (J := ThreeSpaceModel)
      (fun q => (Φ q).val) z
    have h₃ := DifferentialGeometry.mfderiv_subtypeVal_comp (I := Geometry.Neck.CylinderModel) (J := ThreeSpaceModel) Ψ z
    rw [← h₁, ← h₂]
    exact h₃
  have hmetric : Diffeomorph.pullbackMetricCross
      (((G.flow.base.metric t).restrictOpen G.terminalRegularOpen).restrictOpen V) Φ =
      Diffeomorph.pullbackMetricCross ((G.flow.base.metric t).restrictOpen W) Ψ := by
    apply SmoothRiemannianMetric.ext_inner
    intro z v w
    simp only [Diffeomorph.pullbackMetricCross_inner,
      SmoothRiemannianMetric.restrictOpen_inner, hderiv]
    rfl
  refine ⟨V, Φ, hmap, ?_⟩
  rw [hmetric]
  exact hbound

theorem StrongNeck.exists_terminal_neckBuffer_pullback_bound
    (G : P.IncomingSlab a s) {eps δ t : ℝ} {x : G.terminalRegularOpen}
    (nk : StrongNeck G.flow eps x.val t) (hfit : δ⁻¹ + 1 ≤ eps⁻¹)
    (hregular : ∀ z : neckBuffer δ, nk.map z.val ∈ G.terminalRegularRegion) :
    ∃ (V : TopologicalSpace.Opens G.terminalRegularOpen)
      (Φ : neckBuffer δ ≃ₘ⟮Geometry.Neck.CylinderModel, ThreeSpaceModel⟯ V),
      (∀ z : neckBuffer δ, (Φ z).val.val = nk.map z.val) ∧
      ∀ j ≤ ⌈eps⁻¹⌉₊, ∀ z : neckBuffer δ,
        metricDerivNorm j
          (scaleMetric (G.flow.scalar t x.val) nk.Q_pos
            (Diffeomorph.pullbackMetricCross
              (((G.flow.base.metric t).restrictOpen G.terminalRegularOpen).restrictOpen V) Φ))
          (Surgery.Topology.roundCylinderMetric.restrictOpen (neckBuffer δ))
          (Surgery.Topology.roundCylinderMetric.restrictOpen (neckBuffer δ)) z ≤ eps := by
  exact DifferentialGeometry.Geometry.Neck.SpatialNeck.exists_terminal_neckBuffer_pullback_bound G nk.toSpatialNeck hfit hregular

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

universe u
variable {P : OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem TerminalLimitMetric.eventually_moving_scalar_normalized_pullback_difference
    (L : G.TerminalLimitMetric) {τ : ℕ → ℝ}
    (hτ : Tendsto τ atTop (𝓝[<] s))
    {K : Set G.terminalRegularOpen} (hK : IsCompact K)
    {Q Q' : ℕ → ℝ} (hQ : ∀ n, 0 < Q n) (hQ' : ∀ n, 0 < Q' n)
    {qmin qmax : ℝ} (hqmin : 0 < qmin)
    (hrange : ∀ᶠ n in atTop, qmin ≤ Q n ∧ Q n ≤ qmax)
    (hscale : Tendsto (fun n => Q' n - Q n) atTop (𝓝 0))
    {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
    (V : ℕ → TopologicalSpace.Opens G.terminalRegularOpen)
    (Φ : ∀ n, X ≃ₘ⟮I, ThreeModel⟯ V n)
    (T : Set X) (hT : IsCompact T) (U : ℕ → Set X) (hU : ∀ n, IsOpen (U n))
    (hTU : ∀ n, T ⊆ U n)
    (himage : ∀ᶠ n in atTop, ∀ x ∈ T,
      (Φ n x).1 ∈ K)
    (gRef : SmoothRiemannianMetric I X) (p : ℕ) :
    let gSource := fun n => Diffeomorph.pullbackMetricCross
      (((G.flow.base.metric (τ n)).restrictOpen G.terminalRegularOpen).restrictOpen (V n))
      (Φ n)
    (∀ᶠ n in atTop, ∀ x ∈ U n, ∀ j ≤ p,
      metricDerivNorm j (scaleMetric (Q n) (hQ n) (gSource n))
        gRef gRef x ≤ 1 / 4) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      metricDerivNormSupOn T p
        (scaleMetric (Q n) (hQ n) (gSource n))
        (scaleMetric (Q' n) (hQ' n)
          (Diffeomorph.pullbackMetricCross (L.metric.restrictOpen (V n)) (Φ n))) gRef < ε := by
  intro gSource hclose ε hε
  let : SecondCountableTopology G.terminalRegularOpen :=
    ChartedSpace.secondCountable_of_sigmaCompact ThreeSpace G.terminalRegularOpen
  let : LocallyCompactSpace G.terminalRegularOpen :=
    ChartedSpace.locallyCompactSpace ThreeSpace G.terminalRegularOpen
  let : SigmaCompactSpace X := (Φ 0).toHomeomorph.isClosedEmbedding.sigmaCompactSpace
  let : IsManifold I 1 X := IsManifold.of_le (n := ∞) (by decide)
  let : IsManifold I 2 X := IsManifold.of_le (n := ∞) (by decide)
  let gSeq : ℕ → SmoothRiemannianMetric ThreeModel G.terminalRegularOpen :=
    fun n => (G.flow.base.metric (τ n)).restrictOpen G.terminalRegularOpen
  obtain ⟨K', hK', hKK'⟩ := exists_compact_superset hK
  have hconv : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ j ≤ p, ∀ y ∈ K',
      metricDerivNorm j (gSeq n) L.metric L.metric y < δ := by
    intro δ hδ
    have hpoint (j : Fin (p + 1)) : ∀ᶠ n in atTop, ∀ y ∈ K',
        metricDerivNorm j.val (gSeq n) L.metric L.metric y < δ := by
      obtain ⟨d, hd, hb⟩ := L.converges K' hK' j.val δ hδ
      filter_upwards [hτ.eventually (Ioo_mem_nhdsLT hd.2)] with n hn
      intro y hy
      exact hb (τ n) hn y hy
    filter_upwards [eventually_all.mpr hpoint] with n hn
    intro j hj y hy
    exact hn ⟨j, Nat.lt_succ_of_le hj⟩ y hy
  have himage' : ∀ᶠ n in atTop, ∀ x ∈ T, (Φ n x).1 ∈ interior K' := by
    filter_upwards [himage] with n hn x hx
    exact hKK' (hn x hx)
  exact eventually_metricDerivNormSupOn_scale_pullback_lt
    (I := I) p gSeq L.metric hconv V Φ T hT U hU hTU himage'
    gSource (fun n => Diffeomorph.pullbackMetricCross (L.metric.restrictOpen (V n)) (Φ n))
    (fun n => rfl) (fun n => rfl) gRef hQ hQ' hqmin hrange hscale hclose ε hε

theorem TerminalLimitMetric.eventually_scalar_normalized_pullback_difference
    (L : G.TerminalLimitMetric) {τ : ℕ → ℝ}
    (hτ : Tendsto τ atTop (𝓝[<] s))
    {K : Set G.terminalRegularOpen} (hK : IsCompact K)
    {Q : ℕ → ℝ} (hQ : ∀ n, 0 < Q n) {Qlim : ℝ}
    (hQlim : 0 < Qlim) (hscale : Tendsto Q atTop (𝓝 Qlim))
    {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
    (V : ℕ → TopologicalSpace.Opens G.terminalRegularOpen)
    (Φ : ∀ n, X ≃ₘ⟮I, ThreeModel⟯ V n)
    (T : Set X) (hT : IsCompact T) (U : ℕ → Set X) (hU : ∀ n, IsOpen (U n))
    (hTU : ∀ n, T ⊆ U n)
    (himage : ∀ᶠ n in atTop, ∀ x ∈ T,
      (Φ n x).1 ∈ K)
    (gRef : SmoothRiemannianMetric I X) (p : ℕ) :
    let gSource := fun n => Diffeomorph.pullbackMetricCross
      (((G.flow.base.metric (τ n)).restrictOpen G.terminalRegularOpen).restrictOpen (V n))
      (Φ n)
    (∀ᶠ n in atTop, ∀ x ∈ U n, ∀ j ≤ p,
      metricDerivNorm j (scaleMetric (Q n) (hQ n) (gSource n))
        gRef gRef x ≤ 1 / 4) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      metricDerivNormSupOn T p
        (scaleMetric (Q n) (hQ n) (gSource n))
        (scaleMetric (Qlim) hQlim
          (Diffeomorph.pullbackMetricCross (L.metric.restrictOpen (V n)) (Φ n))) gRef < ε := by
  have hrange : ∀ᶠ n in atTop, Qlim / 2 ≤ Q n ∧ Q n ≤ Qlim + 1 := by
    filter_upwards [hscale.eventually (Ioo_mem_nhds
      (show Qlim / 2 < Qlim by linarith) (lt_add_one Qlim))] with n hn
    exact ⟨hn.1.le, hn.2.le⟩
  have hdifference : Tendsto (fun n => Qlim - Q n) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := Qlim)).sub hscale
  exact L.eventually_moving_scalar_normalized_pullback_difference hτ hK hQ
    (fun _ => hQlim) (half_pos hQlim) hrange hdifference V Φ T hT U hU hTU himage gRef p

private local instance neckSigmaCompact (δ : ℝ) : SigmaCompactSpace (neckBuffer δ) :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen NeckCylinderModel
      (neckBuffer δ).isOpen)

private theorem scalar_difference_tendsto_zero
    (L : G.TerminalLimitMetric) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝[<] s))
    {K : Set G.terminalRegularOpen} (hK : IsCompact K)
    (x : ℕ → G.terminalRegularOpen) (hx : ∀ᶠ n in atTop, x n ∈ K) :
    Tendsto (fun n => metricScalarAt L.metric (x n) - G.flow.scalar (τ n) (x n).val)
      atTop (𝓝 0) := by
  apply _root_.Metric.tendsto_nhds.mpr
  intro eta heta
  filter_upwards [hx, hτ.eventually (L.eventually_scalar_close_on_compact hK heta)] with n hn hc
  rw [Real.dist_eq, sub_zero, abs_sub_comm]
  exact hc (x n) hn

private theorem center_mem_compact
    {τ : ℕ → ℝ} (x : ℕ → G.terminalRegularOpen)
    {eps δ : ℝ} (hδ : 0 < δ)
    (neck : ∀ n, SpatialNeck (G.flow.base.metric (τ n)) eps (x n).val)
    {K : Set G.terminalRegularOpen}
    (hcapture : ∀ᶠ n in atTop, ∀ z ∈ neckClosedTest δ,
      (neck n).map z.1 ∈ Subtype.val '' K) :
    ∀ᶠ n in atTop, x n ∈ K := by
  filter_upwards [hcapture] with n hn
  let z : neckBuffer δ := ⟨((neck n).center, 0), by
    have := inv_pos.mpr hδ
    constructor <;> linarith⟩
  have hz : z ∈ neckClosedTest δ := by
    change -δ⁻¹ ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ δ⁻¹
    constructor <;> linarith [inv_pos.mpr hδ]
  obtain ⟨y, hy, heq⟩ := hn z hz
  have he : y = x n := Subtype.ext (heq.trans (neck n).center_eq)
  exact he ▸ hy

theorem TerminalLimitMetric.eventually_normalizedNeck_of_moving_spatialNecks
    (L : G.TerminalLimitMetric) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝[<] s))
    (x : ℕ → G.terminalRegularOpen) (hx : ∀ n, 0 < metricScalarAt L.metric (x n))
    {eps δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hepsδ : eps < δ)
    (hfit : δ⁻¹ + 1 ≤ eps⁻¹) (k : ℕ) (hk : k ≤ ⌈eps⁻¹⌉₊)
    (neck : ∀ n, SpatialNeck (G.flow.base.metric (τ n)) eps (x n).1)
    (hregular : ∀ n, ∀ z : neckBuffer δ,
      (neck n).map z.1 ∈ G.terminalRegularRegion)
    {K : Set G.terminalRegularOpen} (hK : IsCompact K)
    (hcapture : ∀ᶠ n in atTop, ∀ z ∈ neckClosedTest δ,
      (neck n).map z.1 ∈ Subtype.val '' K)
    {qmin qmax : ℝ} (hqmin : 0 < qmin)
    (hrange : ∀ᶠ n in atTop,
      qmin ≤ G.flow.scalar (τ n) (x n).val ∧ G.flow.scalar (τ n) (x n).val ≤ qmax) :
    ∀ᶠ n in atTop, ∃ N : NormalizedNeck L.metric δ k,
      N.center = x n ∧ N.sphereMark = (neck n).center ∧
        ∀ z, (N.chart z).1 = (neck n).map z.1 := by
  classical
  have hcharts := fun n => DifferentialGeometry.Geometry.Neck.SpatialNeck.exists_terminal_neckBuffer_pullback_bound
    G (neck n) hfit (hregular n)
  choose V Φ hmap hsource using hcharts
  let gC := Surgery.Topology.roundCylinderMetric.restrictOpen (neckBuffer δ)
  let gSource := fun n => Diffeomorph.pullbackMetricCross
    (((G.flow.base.metric (τ n)).restrictOpen G.terminalRegularOpen).restrictOpen (V n))
    (Φ n)
  let Q := fun n => G.flow.scalar (τ n) (x n).1
  have hQ : ∀ n, 0 < Q n := fun n => (neck n).Q_pos
  let Qterm := fun n => metricScalarAt L.metric (x n)
  have hxK : ∀ᶠ n in atTop, x n ∈ K := center_mem_compact x hδ neck hcapture
  have hscale : Tendsto (fun n => Qterm n - Q n) atTop (𝓝 0) :=
    scalar_difference_tendsto_zero L hτ hK x hxK
  have himage : ∀ᶠ n in atTop, ∀ z ∈ neckClosedTest δ, (Φ n z).1 ∈ K := by
    filter_upwards [hcapture] with n hn
    intro z hz
    obtain ⟨y, hy, heq⟩ := hn z hz
    have hyΦ : (Φ n z).1 = y := Subtype.ext ((hmap n z).trans heq.symm)
    exact hyΦ.symm ▸ hy
  have heps : eps ≤ 1 / 4 := (neck 0).eps_small.le.trans (by norm_num)
  have hclose : ∀ᶠ n in atTop, ∀ z ∈ (univ : Set (neckBuffer δ)), ∀ j ≤ k,
      metricDerivNorm j (scaleMetric (Q n) (hQ n) (gSource n)) gC gC z ≤ 1 / 4 :=
    Eventually.of_forall fun n z _ j hj => (hsource n j (hj.trans hk) z).trans heps
  have hnorm := L.eventually_moving_scalar_normalized_pullback_difference
    hτ hK hQ hx hqmin hrange hscale
    V Φ (neckClosedTest δ) (isCompact_neckClosedTest δ) (fun _ => univ)
    (fun _ => isOpen_univ) (fun _ => subset_univ _) himage gC k hclose
    ((δ - eps) / 2) (half_pos (sub_pos.mpr hepsδ))
  filter_upwards [hnorm] with n hn
  let gN := scaleMetric (Qterm n) (hx n)
    (Diffeomorph.pullbackMetricCross (L.metric.restrictOpen (V n)) (Φ n))
  have hterminal : metricDerivNormSupOn (neckClosedTest δ) k gN gC gC < δ := by
    apply lt_of_le_of_lt (metricDerivNormSupOn_le_of_forall (neckClosedTest δ) k
      gN gC gC (eps + (δ - eps) / 2)
      (add_nonneg (neck n).eps_pos.le (half_pos (sub_pos.mpr hepsδ)).le) ?_)
      (by linarith only [hepsδ])
    intro j hj z hz
    have ha := (derivNorm_le_sup (isCompact_neckClosedTest δ) hj
      (scaleMetric (Q n) (hQ n) (gSource n)) gN gC hz).trans hn.le
    have hb := hsource n j (hj.trans hk) z
    have ht := metricDerivNorm_triangle j gN
      (scaleMetric (Q n) (hQ n) (gSource n)) gC gC z
    rw [metricDerivNorm_symm j gN (scaleMetric (Q n) (hQ n) (gSource n)) gC z] at ht
    exact ht.trans ((add_le_add ha hb).trans_eq (add_comm _ _))
  let chart : C(neckBuffer δ, G.terminalRegularOpen) :=
    ⟨fun z => (Φ n z).1, continuous_subtype_val.comp (Φ n).continuous⟩
  have hchart : IsSmoothEmbedding NeckCylinderModel ThreeModel ∞ chart := by
    apply DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_of_injective_mfderiv
      (contMDiff_subtype_val.comp (Φ n).contMDiff)
      (Subtype.val_injective.comp (Φ n).injective)
    · intro z
      change Function.Injective (mfderiv NeckCylinderModel ThreeModel
        (fun q => (Φ n q).1) z)
      rw [DifferentialGeometry.mfderiv_subtypeVal_comp]
      exact ((Φ n).isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) z).injective
    · simp [ThreeSpace]
  have hmarked : chart ⟨((neck n).center, 0), by
      constructor <;> linarith only [inv_pos.mpr hδ]⟩ = x n := by
    apply Subtype.ext
    exact (hmap n _).trans (neck n).center_eq
  let N : NormalizedNeck L.metric δ k :=
    { delta_pos := hδ
      delta_lt_one := hδ1
      sphereMark := (neck n).center
      center := x n
      chart := chart
      chart_smooth := hchart
      marked := hmarked
      scale := Qterm n
      scale_pos := hx n
      scale_scalar := rfl
      normalizedMetric := gN
      normalized_inner := by
        intro z A B
        rw [scaleMetric_inner, Diffeomorph.pullbackMetricCross_inner,
          SmoothRiemannianMetric.restrictOpen_inner]
        change Qterm n * L.metric.inner (Φ n z).1
          (mfderiv NeckCylinderModel ThreeModel (Φ n) z A)
          (mfderiv NeckCylinderModel ThreeModel (Φ n) z B) = _
        change _ = Qterm n * L.metric.inner (Φ n z).1
          (mfderiv NeckCylinderModel ThreeModel (fun q => (Φ n q).1) z A)
          (mfderiv NeckCylinderModel ThreeModel (fun q => (Φ n q).1) z B)
        rw [DifferentialGeometry.mfderiv_subtypeVal_comp]
        rfl
      closeness := hterminal }
  exact ⟨N, rfl, rfl, hmap n⟩

theorem TerminalLimitMetric.eventually_normalizedNeck_of_moving_strongNecks
    (L : G.TerminalLimitMetric) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝[<] s))
    (x : ℕ → G.terminalRegularOpen) (hx : ∀ n, 0 < metricScalarAt L.metric (x n))
    {eps δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hepsδ : eps < δ)
    (hfit : δ⁻¹ + 1 ≤ eps⁻¹) (k : ℕ) (hk : k ≤ ⌈eps⁻¹⌉₊)
    (neck : ∀ n, Perelman.CanonicalNeighborhood.StrongNeck G.flow eps (x n).1 (τ n))
    (hregular : ∀ n, ∀ z : neckBuffer δ,
      (neck n).map z.1 ∈ G.terminalRegularRegion)
    {K : Set G.terminalRegularOpen} (hK : IsCompact K)
    (hcapture : ∀ᶠ n in atTop, ∀ z ∈ neckClosedTest δ,
      (neck n).map z.1 ∈ Subtype.val '' K)
    {qmin qmax : ℝ} (hqmin : 0 < qmin)
    (hrange : ∀ᶠ n in atTop,
      qmin ≤ G.flow.scalar (τ n) (x n).val ∧ G.flow.scalar (τ n) (x n).val ≤ qmax) :
    ∀ᶠ n in atTop, ∃ N : NormalizedNeck L.metric δ k,
      N.center = x n ∧ N.sphereMark = (neck n).center ∧
        ∀ z, (N.chart z).1 = (neck n).map z.1 := by
  exact L.eventually_normalizedNeck_of_moving_spatialNecks hτ x hx hδ hδ1 hepsδ hfit k hk
    (fun n => (neck n).toSpatialNeck) hregular hK hcapture hqmin hrange

theorem TerminalLimitMetric.eventually_normalizedNeck_of_spatialNecks
    (L : G.TerminalLimitMetric) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝[<] s))
    (x : G.terminalRegularOpen) (hx : 0 < metricScalarAt L.metric x)
    {eps δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hepsδ : eps < δ)
    (hfit : δ⁻¹ + 1 ≤ eps⁻¹) (k : ℕ) (hk : k ≤ ⌈eps⁻¹⌉₊)
    (neck : ∀ n, SpatialNeck (G.flow.base.metric (τ n)) eps x.1)
    (hregular : ∀ n, ∀ z : neckBuffer δ,
      (neck n).map z.1 ∈ G.terminalRegularRegion)
    {K : Set G.terminalRegularOpen} (hK : IsCompact K)
    (hcapture : ∀ᶠ n in atTop, ∀ z ∈ neckClosedTest δ,
      (neck n).map z.1 ∈ Subtype.val '' K) :
    ∀ᶠ n in atTop, ∃ N : NormalizedNeck L.metric δ k,
      N.center = x ∧ N.sphereMark = (neck n).center ∧
        ∀ z, (N.chart z).1 = (neck n).map z.1 := by
  have hrange : ∀ᶠ n in atTop,
      metricScalarAt L.metric x / 2 ≤ G.flow.scalar (τ n) x.val ∧
        G.flow.scalar (τ n) x.val ≤ metricScalarAt L.metric x + 1 := by
    have hscale := (L.tendsto_metricScalarAt x).comp hτ
    filter_upwards [hscale.eventually (Ioo_mem_nhds
      (half_lt_self hx) (lt_add_one (metricScalarAt L.metric x)))] with n hn
    exact ⟨hn.1.le, hn.2.le⟩
  exact L.eventually_normalizedNeck_of_moving_spatialNecks hτ
    (fun _ => x) (fun _ => hx) hδ hδ1 hepsδ hfit k hk neck hregular hK hcapture
    (half_pos hx) hrange

theorem TerminalLimitMetric.eventually_normalizedNeck_of_strongNecks
    (L : G.TerminalLimitMetric) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝[<] s))
    (x : G.terminalRegularOpen) (hx : 0 < metricScalarAt L.metric x)
    {eps δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hepsδ : eps < δ)
    (hfit : δ⁻¹ + 1 ≤ eps⁻¹) (k : ℕ) (hk : k ≤ ⌈eps⁻¹⌉₊)
    (neck : ∀ n, Perelman.CanonicalNeighborhood.StrongNeck G.flow eps x.1 (τ n))
    (hregular : ∀ n, ∀ z : neckBuffer δ,
      (neck n).map z.1 ∈ G.terminalRegularRegion)
    {K : Set G.terminalRegularOpen} (hK : IsCompact K)
    (hcapture : ∀ᶠ n in atTop, ∀ z ∈ neckClosedTest δ,
      (neck n).map z.1 ∈ Subtype.val '' K) :
    ∀ᶠ n in atTop, ∃ N : NormalizedNeck L.metric δ k,
      N.center = x ∧ N.sphereMark = (neck n).center ∧
        ∀ z, (N.chart z).1 = (neck n).map z.1 := by
  exact L.eventually_normalizedNeck_of_spatialNecks hτ x hx hδ hδ1 hepsδ hfit k hk
    (fun n => (neck n).toSpatialNeck) hregular hK hcapture

private theorem TerminalLimitMetric.eventually_normalizedNeck_of_spatialNecks_of_scalar_control_of_pinching
    (L : G.TerminalLimitMetric) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝[<] s))
    {q : ℝ} {C : ℝ≥0} (hq : 0 < q)
    (hbound : ∀ y : P.Carrier, ∀ t ∈ Ioo a s, q < G.flow.scalar t y →
      |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤ C * G.flow.scalar t y ^ 2)
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hpinch : Perelman.PhiAlmostNonnegative G.flow (Ico a s) Phi)
    (x : G.terminalRegularOpen) (hx : 0 < metricScalarAt L.metric x)
    {eps δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hepsδ : eps < δ)
    (hfit : δ⁻¹ + 1 ≤ eps⁻¹) (k : ℕ) (hk : k ≤ ⌈eps⁻¹⌉₊)
    (neck : ∀ n, SpatialNeck
      (G.flow.base.metric (τ n)) eps x.1) :
    ∀ᶠ n in atTop, ∃ N : NormalizedNeck L.metric δ k,
      N.center = x ∧ N.sphereMark = (neck n).center ∧
        ∀ z, (N.chart z).1 = (neck n).map z.1 := by
  classical
  let A := (1 + 4323 * eps) * (metricScalarAt L.metric x + 1)
  obtain ⟨Kold, hKold, hKregular, d, hd, hcapture⟩ :=
    G.exists_compact_subset_terminalRegularRegion_containing_scalar_sublevels
      hq hbound hPhi hpinch A
  let K : Set G.terminalRegularOpen := Subtype.val ⁻¹' Kold
  have himage : Subtype.val '' K = Kold := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro hy
      exact ⟨⟨y, hKregular hy⟩, hy, rfl⟩
  have hK : IsCompact K := by
    rw [_root_.Topology.IsEmbedding.isCompact_iff
      (_root_.Topology.IsEmbedding.subtypeVal (p := fun y => y ∈ G.terminalRegularOpen))]
    exact himage ▸ hKold
  have hcenter : ∀ᶠ n in atTop,
      G.flow.scalar (τ n) x.1 < metricScalarAt L.metric x + 1 :=
    ((L.tendsto_metricScalarAt x).comp hτ).eventually_lt_const (lt_add_one _)
  have hlate : ∀ᶠ n in atTop, ∀ z : neckBuffer δ, (neck n).map z.1 ∈ Kold := by
    filter_upwards [hcenter, hτ.eventually (Ioo_mem_nhdsLT hd.2)] with n hn ht
    intro z
    apply hcapture (τ n) ht
    have hz : z.val ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹ := by
      have hz' : -δ⁻¹ - 1 < z.val.2 ∧ z.val.2 < δ⁻¹ + 1 := z.property
      exact ⟨mem_univ _, by linarith [hz'.1], hz'.2.trans_le hfit⟩
    have hb := ((neck n).scalar_bounds_on_image_window ⟨z.val, hz, rfl⟩).2
    exact hb.trans (mul_le_mul_of_nonneg_left hn.le
      (by have := (neck n).eps_pos; positivity))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hlate
  have htail := L.eventually_normalizedNeck_of_spatialNecks
    (hτ.comp (tendsto_add_atTop_nat n₀)) x hx hδ hδ1 hepsδ hfit k hk
    (fun n => neck (n + n₀))
    (fun n z => hKregular (hn₀ (n + n₀) (by omega) z)) hK
    (Eventually.of_forall fun n z _ => by
      rw [himage]
      exact hn₀ (n + n₀) (by omega) z)
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp htail
  apply eventually_atTop.mpr
  refine ⟨n₀ + n₁, fun n hn => ?_⟩
  have heq : n - n₀ + n₀ = n := Nat.sub_add_cancel (by omega)
  have hresult := hn₁ (n - n₀) (by omega)
  have hresult' : ∃ N : NormalizedNeck L.metric δ k, N.center = x ∧ N.sphereMark = (neck n).center ∧
      ∀ z, (N.chart z).1 = (neck n).map z.1 := by
    obtain ⟨N, hN, hm, hc⟩ := hresult
    refine ⟨N, hN, ?_, ?_⟩
    · exact hm.trans (congrArg (fun i => (neck i).center) heq)
    · intro z
      exact (hc z).trans (congrArg (fun i => (neck i).map z.1) heq)
  exact hresult'

theorem TerminalLimitMetric.eventually_normalizedNeck_of_spatialNecks_of_scalar_control
    (L : G.TerminalLimitMetric) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝[<] s))
    {q : ℝ} {C : ℝ≥0} (hq : 0 < q)
    (hbound : ∀ y : P.Carrier, ∀ t ∈ Ioo a s, q < G.flow.scalar t y →
      |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤ C * G.flow.scalar t y ^ 2)
    (x : G.terminalRegularOpen) (hx : 0 < metricScalarAt L.metric x)
    {eps δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hepsδ : eps < δ)
    (hfit : δ⁻¹ + 1 ≤ eps⁻¹) (k : ℕ) (hk : k ≤ ⌈eps⁻¹⌉₊)
    (neck : ∀ n, SpatialNeck
      (G.flow.base.metric (τ n)) eps x.1) :
    ∀ᶠ n in atTop, ∃ N : NormalizedNeck L.metric δ k,
      N.center = x ∧ N.sphereMark = (neck n).center ∧
        ∀ z, (N.chart z).1 = (neck n).map z.1 := by
  obtain ⟨Phi, hPhi, hpinch⟩ :=
    Perelman.exists_admissiblePinchingFunction_phiAlmostNonnegative_closedOpen
      G.lt G.flow G.equation (by simp [ThreeSpace])
  exact L.eventually_normalizedNeck_of_spatialNecks_of_scalar_control_of_pinching
    hτ hq hbound hPhi hpinch x hx hδ hδ1 hepsδ hfit k hk neck

theorem TerminalLimitMetric.eventually_normalizedNeck_of_strongNecks_of_scalar_control
    (L : G.TerminalLimitMetric) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝[<] s))
    {q : ℝ} {C : ℝ≥0} (hq : 0 < q)
    (hbound : ∀ y : P.Carrier, ∀ t ∈ Ioo a s, q < G.flow.scalar t y →
      |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤ C * G.flow.scalar t y ^ 2)
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hpinch : Perelman.PhiAlmostNonnegative G.flow (Ico a s) Phi)
    (x : G.terminalRegularOpen) (hx : 0 < metricScalarAt L.metric x)
    {eps δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hepsδ : eps < δ)
    (hfit : δ⁻¹ + 1 ≤ eps⁻¹) (k : ℕ) (hk : k ≤ ⌈eps⁻¹⌉₊)
    (neck : ∀ n, Perelman.CanonicalNeighborhood.StrongNeck
      G.flow eps x.1 (τ n)) :
    ∀ᶠ n in atTop, ∃ N : NormalizedNeck L.metric δ k,
      N.center = x ∧ N.sphereMark = (neck n).center ∧
        ∀ z, (N.chart z).1 = (neck n).map z.1 := by
  exact L.eventually_normalizedNeck_of_spatialNecks_of_scalar_control_of_pinching hτ hq hbound hPhi hpinch x hx hδ hδ1 hepsδ hfit k hk
    (fun n => (neck n).toSpatialNeck)

theorem TerminalLimitMetric.eventually_normalizedNeck_of_canonical_neighborhoods
    (L : G.TerminalLimitMetric) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝[<] s))
    {q epsCanonical C1 C2 : ℝ} (hq : 0 < q)
    (hcanonical : ∀ y : P.Carrier, ∀ t ∈ Ioo a s, q < G.flow.scalar t y →
      Nonempty (Perelman.CanonicalNeighborhood.CanonicalWitness
        G.flow epsCanonical C1 C2 y t))
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hpinch : Perelman.PhiAlmostNonnegative G.flow (Ico a s) Phi)
    (x : G.terminalRegularOpen) (hx : 0 < metricScalarAt L.metric x)
    {eps δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hepsδ : eps < δ)
    (hfit : δ⁻¹ + 1 ≤ eps⁻¹) (k : ℕ) (hk : k ≤ ⌈eps⁻¹⌉₊)
    (neck : ∀ n, Perelman.CanonicalNeighborhood.StrongNeck
      G.flow eps x.1 (τ n)) :
    ∀ᶠ n in atTop, ∃ N : NormalizedNeck L.metric δ k,
      N.center = x ∧ N.sphereMark = (neck n).center ∧
        ∀ z, (N.chart z).1 = (neck n).map z.1 := by
  let C : ℝ≥0 := ⟨max C2 0, le_max_right _ _⟩
  have hbound : ∀ y : P.Carrier, ∀ t ∈ Ioo a s, q < G.flow.scalar t y →
      |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤ C * G.flow.scalar t y ^ 2 := by
    intro y t ht hy
    exact ((hcanonical y t ht hy).some.time_derivative).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  exact L.eventually_normalizedNeck_of_strongNecks_of_scalar_control hτ hq hbound
    hPhi hpinch x hx hδ hδ1 hepsδ hfit k hk neck

theorem TerminalLimitMetric.eventually_normalizedNeck_of_moving_spatialNecks_of_scalar_control
    (L : G.TerminalLimitMetric) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝[<] s))
    {q : ℝ} {C : ℝ≥0} (hq : 0 < q)
    (hbound : ∀ y : P.Carrier, ∀ t ∈ Ioo a s, q < G.flow.scalar t y →
      |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤ C * G.flow.scalar t y ^ 2)
    (x : ℕ → P.Carrier)
    {eps δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hepsδ : eps < δ)
    (hfit : δ⁻¹ + 1 ≤ eps⁻¹) (k : ℕ) (hk : k ≤ ⌈eps⁻¹⌉₊)
    (neck : ∀ n, SpatialNeck (G.flow.base.metric (τ n)) eps (x n))
    {qmin qmax : ℝ} (hqmin : 0 < qmin)
    (hrange : ∀ᶠ n in atTop,
      qmin ≤ G.flow.scalar (τ n) (x n) ∧ G.flow.scalar (τ n) (x n) ≤ qmax) :
    ∀ᶠ n in atTop, ∃ N : NormalizedNeck L.metric δ k,
      N.center.val = x n ∧ N.sphereMark = (neck n).center ∧
        ∀ z, (N.chart z).val = (neck n).map z.val := by
  classical
  obtain ⟨Phi,hPhi,hpinch⟩ :=
    Perelman.exists_admissiblePinchingFunction_phiAlmostNonnegative_closedOpen
      G.lt G.flow G.equation (by simp [ThreeSpace])
  let A := (1 + 4323 * eps) * max qmax 0
  have heps : 0 < eps := (neck 0).eps_pos
  have hqmaxA : qmax ≤ A :=
    (le_max_left _ _).trans
      (le_mul_of_one_le_left (le_max_right _ _) (by linarith))
  obtain ⟨Kold,hKold,hKreg,d,hd,hcapture⟩ :=
    G.exists_compact_subset_terminalRegularRegion_containing_scalar_sublevels
      hq hbound hPhi hpinch A
  let K : Set G.terminalRegularOpen := Subtype.val ⁻¹' Kold
  have himage : Subtype.val '' K = Kold := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact hz
    · intro hy
      exact ⟨⟨y,hKreg hy⟩,hy,rfl⟩
  have hK : IsCompact K := by
    rw [_root_.Topology.IsEmbedding.isCompact_iff
      (_root_.Topology.IsEmbedding.subtypeVal (p := fun y => y ∈ G.terminalRegularOpen))]
    exact himage ▸ hKold
  have hlate : ∀ᶠ n in atTop,
      x n ∈ Kold ∧ ∀ z : neckBuffer δ, (neck n).map z.val ∈ Kold := by
    filter_upwards [hrange,hτ.eventually (Ioo_mem_nhdsLT hd.2)] with n hn ht
    refine ⟨hcapture (τ n) ht (x n) (hn.2.trans hqmaxA),?_⟩
    intro z
    apply hcapture (τ n) ht
    have hz : z.val ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹ := by
      have hz' : -δ⁻¹ - 1 < z.val.2 ∧ z.val.2 < δ⁻¹ + 1 := z.property
      exact ⟨mem_univ _,by linarith [hz'.1],hz'.2.trans_le hfit⟩
    have hb := ((neck n).scalar_bounds_on_image_window ⟨z.val,hz,rfl⟩).2
    exact hb.trans (mul_le_mul_of_nonneg_left (hn.2.trans (le_max_left _ _)) (by positivity))
  have hclose := hτ.eventually (L.eventually_scalar_close_on_compact hK (half_pos hqmin))
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp (hlate.and (hrange.and hclose))
  let x' : ℕ → G.terminalRegularOpen :=
    fun n => ⟨x (n+n₀),hKreg (hn₀ (n+n₀) (by omega)).1.1⟩
  have hxK (n : ℕ) : x' n ∈ K := (hn₀ (n+n₀) (by omega)).1.1
  have hxpos (n : ℕ) : 0 < metricScalarAt L.metric (x' n) := by
    have hlo := (hn₀ (n+n₀) (by omega)).2.1.1
    have hdiff := abs_lt.mp ((hn₀ (n+n₀) (by omega)).2.2 (x' n) (hxK n))
    change qmin ≤ metricScalarAt (G.flow.base.metric (τ (n+n₀))) (x' n).val at hlo
    linarith [hdiff.2]
  have hregular (n : ℕ) (z : neckBuffer δ) :
      (neck (n+n₀)).map z.val ∈ G.terminalRegularRegion :=
    hKreg ((hn₀ (n+n₀) (by omega)).1.2 z)
  have hout := L.eventually_normalizedNeck_of_moving_spatialNecks
    (hτ.comp (tendsto_add_atTop_nat n₀)) x' hxpos hδ hδ1 hepsδ hfit k hk
    (fun n => neck (n+n₀)) hregular hK
    (Eventually.of_forall fun n z _ => by
      rw [himage]
      exact (hn₀ (n+n₀) (by omega)).1.2 z) hqmin
    (Eventually.of_forall fun n => (hn₀ (n+n₀) (by omega)).2.1)
  obtain ⟨n₁,hn₁⟩ := eventually_atTop.mp hout
  apply eventually_atTop.mpr
  refine ⟨n₀+n₁,?_⟩
  intro n hn
  have heq : n-n₀+n₀ = n := Nat.sub_add_cancel (by omega)
  obtain ⟨N,hcenter,hmark,hmap⟩ := hn₁ (n-n₀) (by omega)
  refine ⟨N,?_,?_,?_⟩
  · exact (congrArg Subtype.val hcenter).trans (congrArg x heq)
  · exact hmark.trans (congrArg (fun i => (neck i).center) heq)
  · intro z
    exact (hmap z).trans (congrArg (fun i => (neck i).map z.val) heq)

end DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab
end
end TerminalNeckNormalizationSource

section CrossingScalarSource

set_option autoImplicit false
noncomputable section
open Set Manifold TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.MetricCutCapEvent

universe u
variable {P Q : OrientedThreeStage.{u}} {a s : ℝ} (E : MetricCutCapEvent P Q a s)

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem RegularCrossing.scalar_eq
    {p : E.incoming.terminalRegularOpen} {q : Q.Carrier}
    (h : E.RegularCrossing p.val q) :
    metricScalarAt E.terminal.metric p = metricScalarAt E.outputMetric q := by
  obtain ⟨F, _, hp, heq, _, _, hmetric⟩ := h.exists_survivor_partialDiffeomorph E
  let U : Opens E.incoming.terminalRegularOpen := ⟨F.source, F.open_source⟩
  let V : Opens Q.Carrier :=
    ⟨(F : E.incoming.terminalRegularOpen → Q.Carrier) ''
      (U : Set E.incoming.terminalRegularOpen),
      DifferentialGeometry.image_opens_isOpen F Subset.rfl⟩
  let e : U ≃ₘ⟮ThreeModel, ThreeModel⟯ V :=
    DifferentialGeometry.PartialDiffeomorph.toOpensDiffeo F Subset.rfl
  have hmet : Diffeomorph.pullbackMetricCross (E.outputMetric.restrictOpen V) e =
      E.terminal.metric.restrictOpen U := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [Diffeomorph.pullbackMetricCross_inner, SmoothRiemannianMetric.restrictOpen_inner,
      SmoothRiemannianMetric.restrictOpen_inner]
    have hd := DifferentialGeometry.PartialDiffeomorph.mfderiv_toOpensDiffeo
      F (show (U : Set E.incoming.terminalRegularOpen) ⊆ F.source from Subset.rfl) x
    change E.outputMetric.inner (F x.val) (mfderiv ThreeModel ThreeModel e x v)
      (mfderiv ThreeModel ThreeModel e x w) = _
    rw [hd v, hd w]
    exact hmetric x.val x.property v w
  have hscalar := metricScalar_cross (E.outputMetric.restrictOpen V) e ⟨p, hp⟩
  rw [hmet, metricScalarAt_restrictOpen, metricScalarAt_restrictOpen] at hscalar
  change metricScalarAt E.terminal.metric p = metricScalarAt E.outputMetric (F p) at hscalar
  simpa only [heq] using hscalar

end DifferentialGeometry.RicciFlow.Surgery.Topology.MetricCutCapEvent
end
end CrossingScalarSource

section SliceBallBoundTransferSource

set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

universe u

variable {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s)

theorem exists_mem_Ioo_scalar_metric_close {t₀ ζ d : ℝ} (ht₀ : t₀ ∈ Ioo a s) (hζ : 0 < ζ)
    (hd : 0 < d) :
    ∃ σ : ℝ, σ ∈ Ioo a t₀ ∧ t₀ - d ≤ σ ∧ ∀ x : P.Carrier,
      |G.flow.scalar σ x - G.flow.scalar t₀ x| ≤ ζ ∧
      ∀ v : TangentSpace ThreeModel x,
        (G.flow.base.metric σ).inner x v v ≤ (1 + ζ) * (G.flow.base.metric t₀).inner x v v := by
  obtain ⟨δ, hδ, -, h⟩ := G.exists_forall_Icc_scalar_riemannNorm_metric_close
    ⟨ht₀.1.le, ht₀.2⟩ hζ
  set e : ℝ := min (min δ d) ((t₀ - a) / 2) with hedef
  have he : 0 < e := lt_min (lt_min hδ hd) (by linarith [ht₀.1])
  have heδ : e ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hed : e ≤ d := (min_le_left _ _).trans (min_le_right _ _)
  have hea : e ≤ (t₀ - a) / 2 := min_le_right _ _
  have hσ : t₀ - e ∈ Icc (max a (t₀ - δ)) (t₀ + δ) :=
    ⟨max_le (by linarith) (by linarith), by linarith⟩
  have h₀ : t₀ ∈ Icc (max a (t₀ - δ)) (t₀ + δ) :=
    ⟨max_le ht₀.1.le (by linarith), by linarith⟩
  refine ⟨t₀ - e, ⟨by linarith, by linarith⟩, by linarith, fun x => ?_⟩
  obtain ⟨h1, -, h3⟩ := h (t₀ - e) hσ t₀ h₀ x
  exact ⟨h1, h3⟩

theorem exists_earlier_slice_scalar_ball_transfer {t₀ t q ρ Cq Λ A θ S : ℝ} (y : P.Carrier)
    (hat₀ : a < t₀) (ht₀t : t₀ ≤ t) (hts : t < s) (hq : 0 < q)
    (hqy : q ≤ Cq * G.flow.scalar t y) (hΛ : 0 < Λ) (hΛR : Λ ≤ G.flow.scalar t y)
    (hΛt : Λ ≤ G.flow.scalar t y * t₀)
    (hclose : ∀ x, |G.flow.scalar t x - G.flow.scalar t₀ x| ≤ G.flow.scalar t y / 4)
    (hmet : ∀ x (v : TangentSpace ThreeModel x),
      (G.flow.base.metric t₀).inner x v v ≤ Real.exp 1 * (G.flow.base.metric t).inner x v v)
    (hρ : Λ ≤ ρ * Real.sqrt (G.flow.scalar t y)) (hA : 0 < A) (hθ : 0 < θ) (hS : 0 < S) :
    ∃ σ : ℝ, a < σ ∧ σ < t₀ ∧ S * (t₀ - σ) ≤ θ / 2 ∧
      q ≤ 2 * Cq * G.flow.scalar σ y ∧ Λ / 4 ≤ G.flow.scalar σ y ∧
      Λ / 4 ≤ G.flow.scalar σ y * σ ∧ Λ / 4 ≤ ρ * Real.sqrt (G.flow.scalar σ y) ∧
      ∀ Q : ℝ, 0 ≤ Q →
        (∀ z ∈ riemannianBallOf (G.flow.base.metric σ) y
          (2 * Real.sqrt (Real.exp 1) * A / Real.sqrt (G.flow.scalar σ y)),
          G.flow.scalar σ z ≤ Q * G.flow.scalar σ y) →
        ∀ z ∈ riemannianBallOf (G.flow.base.metric t) y (A / Real.sqrt (G.flow.scalar t y)),
          G.flow.scalar t z ≤ (2 * Q + 1) * G.flow.scalar t y := by
  set R := G.flow.scalar t y with hRdef
  have hR : 0 < R := hΛ.trans_le hΛR
  have ht₀pos : 0 < t₀ := by
    by_contra hneg
    have : R * t₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hR.le (not_lt.mp hneg)
    linarith only [hΛ, hΛt, this]
  have hCq : 0 ≤ Cq := by
    by_contra hneg
    have : Cq * R < 0 := mul_neg_of_neg_of_pos (not_le.mp hneg) hR
    linarith only [hq, hqy, this]
  have hρpos : 0 < ρ := by
    by_contra hneg
    have : ρ * Real.sqrt R ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hneg) (Real.sqrt_nonneg _)
    linarith only [hΛ, hρ, this]
  obtain ⟨σ, hσ, hσd, hσx⟩ := G.exists_mem_Ioo_scalar_metric_close ⟨hat₀, ht₀t.trans_lt hts⟩
    (lt_min (by linarith only [hR] : 0 < R / 4) one_pos) (lt_min (half_pos ht₀pos) (div_pos hθ
      (mul_pos two_pos hS)))
  have hζR : min (R / 4) 1 ≤ R / 4 := min_le_left _ _
  have hζ1 : min (R / 4) 1 ≤ 1 := min_le_right _ _
  have hσ2 : t₀ / 2 ≤ σ := by
    linarith only [hσd, min_le_left (t₀ / 2) (θ / (2 * S))]
  have hσS : S * (t₀ - σ) ≤ θ / 2 := by
    have h1 : t₀ - σ ≤ θ / (2 * S) := by
      linarith only [hσd, min_le_right (t₀ / 2) (θ / (2 * S))]
    rw [le_div_iff₀ (mul_pos two_pos hS)] at h1
    linarith only [h1]
  have hdiff : ∀ x, |G.flow.scalar σ x - G.flow.scalar t x| ≤ R / 2 := by
    intro x
    have h1 := (hσx x).1
    have h2 := hclose x
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, hζR]
  have hy := abs_le.mp (hdiff y)
  have hRσl : R / 2 ≤ G.flow.scalar σ y := by linarith only [hy.1]
  have hRσu : G.flow.scalar σ y ≤ 3 * R / 2 := by linarith only [hy.2]
  set Rσ := G.flow.scalar σ y with hRσdef
  have hRσ : 0 < Rσ := by linarith only [hR, hRσl]
  have hmetσ : ∀ x (v : TangentSpace ThreeModel x),
      (G.flow.base.metric σ).inner x v v ≤ 2 * (G.flow.base.metric t₀).inner x v v := by
    intro x v
    have hnn := metric_inner_self_nonneg (G.flow.base.metric t₀) x v
    have := (hσx x).2 v
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith only [hζ1]) hnn)
  have hsqrtR : Real.sqrt R / 2 ≤ Real.sqrt Rσ := by
    have h4 : Real.sqrt (R / 4) = Real.sqrt R / 2 := by
      rw [Real.sqrt_div' R (by norm_num : (0 : ℝ) ≤ 4),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [← h4]
    exact Real.sqrt_le_sqrt (by linarith only [hR.le, hRσl])
  refine ⟨σ, hσ.1, hσ.2, hσS, ?_, by linarith only [hΛR, hRσl, hR.le], ?_, ?_,
    fun Q hQ hball z hz => ?_⟩
  · calc q ≤ Cq * R := hqy
      _ ≤ Cq * (2 * Rσ) := mul_le_mul_of_nonneg_left (by linarith only [hRσl]) hCq
      _ = 2 * Cq * Rσ := by ring
  · have h1 : R / 2 * (t₀ / 2) ≤ Rσ * σ :=
      mul_le_mul hRσl hσ2 (by linarith only [ht₀pos]) hRσ.le
    nlinarith only [hΛt, h1]
  · have h1 : ρ * (Real.sqrt R / 2) ≤ ρ * Real.sqrt Rσ :=
      mul_le_mul_of_nonneg_left hsqrtR hρpos.le
    nlinarith only [hΛ, hρ, h1]
  · have hsub1 := Geometry.Metric.riemannianBallOf_subset_of_inner_le_mul
      (G.flow.base.metric t) (G.flow.base.metric t₀) y (r := A / Real.sqrt R) (Real.exp_pos 1)
      (fun x _ v => hmet x v)
    have hsub2 := Geometry.Metric.riemannianBallOf_subset_of_inner_le_mul
      (G.flow.base.metric t₀) (G.flow.base.metric σ) y
      (r := Real.sqrt (Real.exp 1) * (A / Real.sqrt R)) two_pos (fun x _ v => hmetσ x v)
    have hz' := hsub2 (hsub1 hz)
    have hsR : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
    have hsRσ : 0 < Real.sqrt Rσ := Real.sqrt_pos.mpr hRσ
    have hs2 : Real.sqrt 2 * Real.sqrt Rσ ≤ 2 * Real.sqrt R := by
      rw [← Real.sqrt_mul (by norm_num), show (2 : ℝ) * Real.sqrt R = Real.sqrt (4 * R) by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]]
      exact Real.sqrt_le_sqrt (by linarith only [hRσu, hR.le])
    have hrad : Real.sqrt 2 * (Real.sqrt (Real.exp 1) * (A / Real.sqrt R)) ≤
        2 * Real.sqrt (Real.exp 1) * A / Real.sqrt Rσ := by
      rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ hsR hsRσ]
      have hk : 0 < Real.sqrt (Real.exp 1) * A := mul_pos (Real.sqrt_pos.mpr (Real.exp_pos 1)) hA
      nlinarith only [mul_le_mul_of_nonneg_left hs2 hk.le]
    have hzσ := hball z (DifferentialGeometry.riemannianBallOf_mono _ _ hrad hz')
    have hzd := abs_le.mp (hdiff z)
    nlinarith only [hzσ, hzd.1, hRσu, hQ, hR.le]

end DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab
end
end SliceBallBoundTransferSource

