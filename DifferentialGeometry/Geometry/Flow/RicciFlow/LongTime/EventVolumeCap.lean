module

public import DifferentialGeometry.Analysis.Integration.Measure.Nonexpanding
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ComparisonDefs
public import DifferentialGeometry.Geometry.Neck.StaticCapDistance
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.MulAction
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Countable.Defs
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.Immersion
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.RingTheory.TotallySplit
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
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Order.Compact
import all Mathlib.Topology.Order.IntermediateValue
import all Mathlib.Topology.Separation.CompletelyRegular
import all Mathlib.Topology.Separation.Regular

@[expose] public section


set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory TopologicalSpace Manifold
open DifferentialGeometry DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {E : EventData.MetricCutCapEvent P Q a s}
  {fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold} {D : ℝ} {m : ℕ} {η : ℝ} {b : E.RetainedBoundaryIndex}

theorem inclusion_edist_le (S : E.PresentedStaticCap fixed D m η b)
    (u v : S.witness.Output) :
    riemannianEDistOf E.outputMetric (S.inclusion u) (S.inclusion v) ≤
      riemannianEDistOf S.witness.metric u v := by
  have hld : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
      (S.inclusion : S.witness.Output → Q.Carrier) := by
    obtain ⟨Q', hQng, hQns, hQimm⟩ := S.inclusion_smooth.isImmersion
    refine DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv _
      S.inclusion_smooth.contMDiff (fun x => ?_) (by simp)
    exact DifferentialGeometry.Topology.Manifold.injective_mfderiv_of_isImmersionAt
      DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel _ x ⟨Q', hQng, hQns, hQimm x⟩
  have h := DifferentialGeometry.Geometry.Metric.edistOf_le_of_quad_of_localDiffeomorph
    S.witness.metric E.outputMetric (S.inclusion : S.witness.Output → Q.Carrier) hld
    (c := 1) one_pos (fun x v => by
      simpa only [one_mul] using (S.inclusion_metric x v v).ge) u v
  simpa using h

def capBandBuf (S : E.PresentedStaticCap fixed D m η b) : Set (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer S.delta) :=
  {x | S.witness.tipCoordinate ≤ x.1.2 ∧ x.1.2 ≤ 1}

theorem one_lt_inv_delta (S : E.PresentedStaticCap fixed D m η b) : 1 < S.delta⁻¹ := by
  have h0 := S.neck.delta_pos
  have h1 := S.neck.delta_lt_one
  rw [lt_inv_comm₀ one_pos h0]
  simpa using h1

theorem capBandBuf_subset_central (S : E.PresentedStaticCap fixed D m η b) :
    capBandBuf S ⊆ DifferentialGeometry.Geometry.Neck.StaticCap.neckCentralDomain S.delta := by
  intro x hx
  exact ⟨lt_of_lt_of_le S.witness.tipCoordinate_lower hx.1,
    lt_of_le_of_lt hx.2 (one_lt_inv_delta S)⟩

theorem isCompact_capBandBuf (S : E.PresentedStaticCap fixed D m η b) :
    IsCompact (capBandBuf S) := by
  have hT : IsCompact ((univ : Set (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2)) ×ˢ Icc S.witness.tipCoordinate 1) :=
    isCompact_univ.prod isCompact_Icc
  have hsub : ((univ : Set (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2)) ×ˢ Icc S.witness.tipCoordinate 1) ⊆
      (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer S.delta : Set DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder) := by
    intro x hx
    have h1 := S.witness.tipCoordinate_lower
    have h2 := one_lt_inv_delta S
    exact ⟨by have := hx.2.1; linarith, by have := hx.2.2; linarith⟩
  have himg : (Subtype.val : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer S.delta → DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder) '' capBandBuf S =
      (univ : Set (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2)) ×ˢ Icc S.witness.tipCoordinate 1 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨mem_univ _, hy.1, hy.2⟩
    · intro hx
      exact ⟨⟨x, hsub hx⟩, ⟨hx.2.1, hx.2.2⟩, rfl⟩
  exact (Topology.IsInducing.subtypeVal.isCompact_iff).mpr (himg ▸ hT)

def capBandDom (S : E.PresentedStaticCap fixed D m η b) :
    Set (DifferentialGeometry.Geometry.Neck.StaticCap.neckCentralDomain S.delta) :=
  {x | x.1 ∈ capBandBuf S}

def centralPt {δ : ℝ} (hδ : 0 < δ) (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) (z : ℝ) (h1 : -δ⁻¹ < z) (h2 : z < δ⁻¹) :
    DifferentialGeometry.Geometry.Neck.StaticCap.neckCentralDomain δ :=
  ⟨⟨(y, z), by
    have := inv_pos.mpr hδ
    exact ⟨by linarith, by linarith⟩⟩, h1, h2⟩

theorem retained_mem_collapse_image (S : E.PresentedStaticCap fixed D m η b)
    (x : DifferentialGeometry.Geometry.Neck.StaticCap.neckRetainedCollar S.delta) (hx : x.1.2 ≤ 1) :
    S.witness.retained x ∈ S.witness.collapse '' capBandDom S := by
  have hδ := S.neck.delta_pos
  have hpos := inv_pos.mpr hδ
  have h1 : -S.delta⁻¹ < x.1.2 := by have := x.2.1; linarith
  let y := centralPt hδ x.1.1 x.1.2 h1 x.2.2
  have hy : y ∈ capBandDom S := ⟨by
    have := S.witness.tipCoordinate_lower
    have := x.2.1
    change S.witness.tipCoordinate ≤ x.1.2
    linarith [S.witness.tipCoordinate_upper, S.witness.radius_pos, fixed.collar_pos,
      DifferentialGeometry.Geometry.Neck.standardCapL_pos], hx⟩
  refine ⟨y, hy, ?_⟩
  rw [S.witness.collapse_retained y x.2.1]
  rfl

theorem range_cap_subset_collapse_image (S : E.PresentedStaticCap fixed D m η b) :
    range S.witness.cap ⊆ S.witness.collapse '' capBandDom S := by
  have hδ := S.neck.delta_pos
  have hpos := inv_pos.mpr hδ
  have hL := DifferentialGeometry.Geometry.Neck.standardCapL_pos
  have htip0 : S.witness.tipCoordinate ≤ 0 := by
    have := S.witness.tipCoordinate_upper
    have := fixed.collar_pos
    linarith
  have hbandOK : ∀ z : ℝ, S.witness.tipCoordinate ≤ z → z ≤ 0 → -S.delta⁻¹ < z ∧ z < S.delta⁻¹ := by
    intro z h1 h2
    exact ⟨lt_of_lt_of_le S.witness.tipCoordinate_lower h1, by linarith⟩
  rw [← S.witness.capChart_range]
  rintro _ ⟨p, rfl⟩
  by_cases hp0 : p.1 = 0
  · obtain ⟨y⟩ : Nonempty (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) := ⟨S.neck.sphereMark⟩
    have hz := hbandOK _ le_rfl htip0
    let x := centralPt hδ y S.witness.tipCoordinate hz.1 hz.2
    refine ⟨x, ⟨le_rfl, (htip0.trans zero_le_one : S.witness.tipCoordinate ≤ 1)⟩, ?_⟩
    rw [S.witness.collapse_tip x le_rfl]
    have hmem : (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∈ DifferentialGeometry.Geometry.Neck.StaticCap.standardCapClosedCore := by
      simp [DifferentialGeometry.Geometry.Neck.StaticCap.standardCapClosedCore, hL.le]
    rw [← S.witness.capChart_tip hmem]
    congr 1
    exact Subtype.ext hp0.symm
  · have hr : 0 < ‖p.1‖ := norm_pos_iff.mpr hp0
    have hrL : ‖p.1‖ ≤ DifferentialGeometry.Geometry.Neck.standardCapL := by
      have := p.2
      simpa [DifferentialGeometry.Geometry.Neck.StaticCap.standardCapClosedCore] using this
    have hivt := intermediate_value_Icc htip0 S.witness.radial_continuous
    have hmem : ‖p.1‖ ∈ Icc (S.witness.radial S.witness.tipCoordinate) (S.witness.radial 0) := by
      rw [S.witness.radial_tip, S.witness.radial_boundary]
      exact ⟨hr.le, hrL⟩
    obtain ⟨z, hzI, hz⟩ := hivt hmem
    have hzne : S.witness.tipCoordinate < z := by
      rcases hzI.1.eq_or_lt with h | h
      · exfalso
        rw [← h, S.witness.radial_tip] at hz
        exact hr.ne hz
      · exact h
    have hz' := hbandOK z hzI.1 hzI.2
    have hy : ‖‖p.1‖⁻¹ • p.1‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
    let yS : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 := ⟨‖p.1‖⁻¹ • p.1, by simpa using hy⟩
    let x := centralPt hδ yS z hz'.1 hz'.2
    refine ⟨x, ⟨hzI.1, hzI.2.trans (by linarith)⟩, ?_⟩
    have hxmem : S.witness.radial z • yS.1 ∈ DifferentialGeometry.Geometry.Neck.StaticCap.standardCapClosedCore := by
      have : S.witness.radial z • yS.1 = p.1 := by
        simp only [yS, hz, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      rw [this]; exact p.2
    rw [S.witness.collapse_radial x hzne hzI.2 hxmem]
    congr 1
    apply Subtype.ext
    change S.witness.radial z • yS.1 = p.1
    simp only [yS, hz, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

private local instance secondCountableTRO_S14 {a s : ℝ} (G : P.IncomingSlab a s) :
    SecondCountableTopology G.terminalRegularOpen :=
  have : SecondCountableTopology P.Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace P.Carrier
  inferInstance

theorem isOpenEmbedding_neckChartCentral (S : E.PresentedStaticCap fixed D m η b) :
    _root_.Topology.IsOpenEmbedding
      (fun x : DifferentialGeometry.Geometry.Neck.StaticCap.neckCentralDomain S.delta => S.neck.chart x.1) := by
  have hchart : _root_.Topology.IsOpenEmbedding (S.neck.chart : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer S.delta →
      E.incoming.terminalRegularOpen) :=
    DifferentialGeometry.Topology.Manifold.isOpenEmbedding_of_injective_immersion
      S.neck.chart S.neck.chart_smooth.contMDiff S.neck.chart_smooth.isEmbedding.injective
      (fun z => DifferentialGeometry.Topology.Manifold.injective_mfderiv_of_isImmersionAt
        DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel S.neck.chart z (S.neck.chart_smooth.isImmersion.isImmersionAt z))
      (by simp [Module.finrank_prod, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace])
  exact hchart.comp (DifferentialGeometry.Geometry.Neck.isOpen_neckCentralDomain S.delta).isOpenEmbedding_subtypeVal

theorem collapse_volume_le_band (S : E.PresentedStaticCap fixed D m η b) :
    riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel Q.Carrier E.outputMetric
        (S.inclusion '' (S.witness.collapse '' capBandDom S)) ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel E.incoming.terminalRegularOpen E.terminal.metric
        (S.neck.chart '' capBandBuf S) := by
  have hδ := S.neck.delta_pos
  let Φ : DifferentialGeometry.Geometry.Neck.StaticCap.neckCentralDomain S.delta → E.incoming.terminalRegularOpen :=
    fun x => S.neck.chart x.1
  have hΦ : _root_.Topology.IsOpenEmbedding Φ := isOpenEmbedding_neckChartCentral S
  have hne : Nonempty (DifferentialGeometry.Geometry.Neck.StaticCap.neckCentralDomain S.delta) :=
    ⟨centralPt hδ S.neck.sphereMark 0 (by simpa using inv_pos.mpr hδ)
      (by simpa using inv_pos.mpr hδ)⟩
  let f : E.incoming.terminalRegularOpen → Q.Carrier :=
    fun x => S.inclusion (S.witness.collapse (Function.invFun Φ x))
  have himg : S.inclusion '' (S.witness.collapse '' capBandDom S) = f '' (Φ '' capBandDom S) := by
    rw [image_image, image_image]
    apply image_congr
    intro x _
    simp only [f, Function.leftInverse_invFun hΦ.injective x]
  have hcomp : IsCompact (S.neck.chart '' capBandBuf S) :=
    (isCompact_capBandBuf S).image S.neck.chart.continuous
  have hset : S.neck.chart '' capBandBuf S = Φ '' capBandDom S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, capBandBuf_subset_central S hy⟩, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.1, hy, rfl⟩
  rw [himg, ← hset]
  let : MeasurableSpace E.incoming.terminalRegularOpen := borel _
  have : BorelSpace E.incoming.terminalRegularOpen := ⟨rfl⟩
  refine Analysis.Integration.Measure.riemannianVolumeMeasure_image_le_of_local_edist_le (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (J := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
    (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]) (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]) E.terminal.metric E.outputMetric f
    (hcomp.isClosed.measurableSet) ?_
  intro x hx
  rw [hset] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨U, hU, hUle⟩ := S.witness.exists_mem_nhds_collapse_riemannianEDistOf_le p
  refine ⟨Φ '' U, hΦ.isOpenMap.image_mem_nhds hU, ?_⟩
  rintro _ ⟨y1, hy1, rfl⟩ _ ⟨y2, hy2, rfl⟩
  simp only [f, Function.leftInverse_invFun hΦ.injective y1, Function.leftInverse_invFun hΦ.injective y2]
  exact (inclusion_edist_le S _ _).trans (hUle y1 hy1 y2 hy2)

end DifferentialGeometry.RicciFlow.LongTime
