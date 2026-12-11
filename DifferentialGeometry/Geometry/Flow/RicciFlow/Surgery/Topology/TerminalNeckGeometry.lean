module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.EndNeckFields
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalCapSideExclusion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalSpatialCanonicalAlternatives
public import DifferentialGeometry.Geometry.Neck.SpatialFixedRecentering
public import DifferentialGeometry.Topology.Connected.InteriorCollar
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.Metrizable
public import DifferentialGeometry.Analysis.Calculus.AffineTimeReparametrization
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoricalNeckTimeWindow
public import DifferentialGeometry.Geometry.Neck.NeckTensorPullback
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalTimeExtension
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.Parameter
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.NhdsWithin
import all Mathlib.Topology.Order.Compact
import all Mathlib.Topology.Order.OrderClosed
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalSphericalBarrier
public import DifferentialGeometry.Topology.EMetricSpace.FiniteDistanceLipschitz
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.Terminal
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalScalarSublevel
public import DifferentialGeometry.Geometry.Neck.SmoothSavedEnd
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HornChainBackwardTraces
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalCoreFrontierDistance

public section

section TerminalHornCanonicalNeckSource

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Contract.TerminalCorePresentation
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

universe u

theorem eventually_neck_alternative_of_mem_hornHalfRange :
    ∃ eta : ℝ, 0 < eta ∧
    ∀ {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ), ε ≤ eta →
    ∀ (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c)
      (x : D.slab.terminalRegularOpen), x ∈ P.hornHalfRange c e →
    ∀ {epsCan eps C1 C2 : ℝ}, 0 < eps → eps ≤ eta →
      4 * C2 * (Λ * (P.coreRadius ^ 2)⁻¹) < metricScalarAt D.terminal.metric x →
      ∀ᶠ t in 𝓝[<] D.endTime,
        ∀ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (D.slab.flow.metric t) epsCan C1 C2 x.val,
          W.capTubeHasNeckChart eps →
            ∃ neck : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalNeck (D.slab.flow.metric t) epsCan x.val W.domain.carrier,
              W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck neck := by
  obtain ⟨eta₁, heta₁, hT1⟩ := false_of_terminal_capSide.{u}
  set α : ℝ := min (eta₁ / 2) (1 / 20) with hαdef
  have hα : 0 < α := lt_min (by linarith) (by norm_num)
  have hα11 : α < 1 / 11 := (min_le_right _ _).trans_lt (by norm_num)
  have hα2 : 2 * α ≤ eta₁ := by
    have := min_le_left (eta₁ / 2) (1 / 20)
    linarith
  set δ : ℝ := α / 13000 with hδdef
  have hδ : 0 < δ := by positivity
  have hδsmall : δ < 1 / 20000 := by
    rw [hδdef]
    linarith
  have h13 : 13000 * δ ≤ α := by
    rw [hδdef]
    linarith
  refine ⟨min eta₁ (δ / 2), lt_min heta₁ (half_pos hδ), ?_⟩
  intro D ε Λ P hε c e x hx epsCan eps C1 C2 heps hepsη hscalar
  have hεT : ε ≤ eta₁ := hε.trans (min_le_left _ _)
  have hepsδ2 : eps ≤ δ / 2 := hepsη.trans (min_le_right _ _)
  have hepsδ : eps < δ := by linarith
  have hfit : δ⁻¹ + 1 ≤ eps⁻¹ := by
    have h1 : (δ / 2)⁻¹ ≤ eps⁻¹ := inv_anti₀ heps hepsδ2
    have h2 : (δ / 2)⁻¹ = 2 * δ⁻¹ := by rw [inv_div, div_eq_mul_inv]
    have h3 : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).mpr (by linarith)
    linarith
  have hc : c ∈ P.component := by
    by_contra hnot
    exact (P.hornIndex_empty c hnot).false e
  set ℓ := Λ * (P.coreRadius ^ 2)⁻¹ with hℓdef
  have hℓ : 0 < ℓ := by
    have := P.Lambda_ge_one
    have := P.coreRadius_pos
    positivity
  obtain ⟨⟨⟨y₀, u₀⟩, hu₀⟩, hpx⟩ := hx
  change P.horn c e (y₀, u₀) = x at hpx
  change (0 : ℝ) ≤ u₀ at hu₀
  have hRx : 0 < metricScalarAt D.terminal.metric x := by
    have h := P.horn_scalar_large c e y₀ u₀ hu₀
    rw [hpx] at h
    have : (0 : ℝ) < (P.coreRadius ^ 2)⁻¹ := by
      have := P.coreRadius_pos
      positivity
    linarith
  have hmk : ∀ q : HalfNeckCylinder, ConnectedComponents.mk (P.horn c e q.1) = c := by
    intro q
    have h : P.horn c e q.1 ∈ P.core c ∪
        ⋃ e, range (fun p : HalfNeckCylinder => P.horn c e p.1) :=
      Or.inr (mem_iUnion.mpr ⟨e, q, rfl⟩)
    rw [← P.horn_covers_component c hc] at h
    exact h
  have hmkx : ConnectedComponents.mk x = c := hpx ▸ hmk ⟨(y₀, u₀), hu₀⟩
  set b := P.horn c e (y₀, 0) with hbdef
  have hmkb : ConnectedComponents.mk b = c := hmk ⟨(y₀, 0), le_rfl⟩
  have hRb : metricScalarAt D.terminal.metric b ≤ ℓ := P.horn_base_scalar c e y₀
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  obtain ⟨τ, hτ, hfreq⟩ := Filter.frequently_iff_seq_frequently.mp hnot
  obtain ⟨φ, hφ, hφP⟩ := extraction_of_frequently_atTop hfreq
  have hbad : ∀ n, ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (D.slab.flow.metric (τ (φ n))) epsCan C1 C2
      x.val, W.capTubeHasNeckChart eps ∧
        ∀ neck : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalNeck (D.slab.flow.metric (τ (φ n))) epsCan x.val
          W.domain.carrier, W.alternative ≠ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck neck := by
    intro n
    have h := hφP n
    push Not at h
    exact h
  have hC2 : 1 ≤ C2 := (hbad 0).choose.one_le_comparison_constant
  have hbR : C2 * metricScalarAt D.terminal.metric b < metricScalarAt D.terminal.metric x := by
    have := mul_le_mul_of_nonneg_left hRb (zero_le_one.trans hC2)
    nlinarith
  have hbcomp : b.val ∈ connectedComponent x.val :=
    continuous_subtype_val.mapsTo_connectedComponent x
      (ConnectedComponents.coe_eq_coe'.mp (hmkb.trans hmkx.symm))
  have hτφ : Tendsto (fun n => τ (φ n)) atTop (𝓝[<] D.endTime) := hτ.comp hφ.tendsto_atTop
  have hnc := hτφ.eventually
    (D.terminal.eventually_spatial_neck_or_cap (eps := epsCan) (C1 := C1) x b hbcomp hbR)
  have hcapev : ∀ᶠ n in atTop, ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (D.slab.flow.metric (τ (φ n)))
      epsCan C1 C2 x.val, W.capTubeHasNeckChart eps ∧
        ∃ cap : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalCap (D.slab.flow.metric (τ (φ n))) epsCan x.val W.domain.carrier,
          ∃ depth, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.cap cap depth := by
    filter_upwards [hnc] with n hn
    obtain ⟨W, hW, hne⟩ := hbad n
    refine ⟨W, hW, (hn W).resolve_left ?_⟩
    rintro ⟨neck, hneck⟩
    exact hne neck hneck
  obtain ⟨ψ, hψ, hψP⟩ := extraction_of_eventually_atTop hcapev
  choose W hW cap depth hcap using hψP
  have hτψ : Tendsto (fun n => τ (φ (ψ n))) atTop (𝓝[<] D.endTime) :=
    hτφ.comp hψ.tendsto_atTop
  obtain ⟨n, v, nk, K, -, hxK, -, hKscalar, -, hfrK, -, -, -, col, -, hcol⟩ :=
    (D.terminal.eventually_spatial_cap_spherical_barrier hτψ x hRx hδ hδsmall hepsδ hfit
      W hW cap depth hcap).exists
  obtain ⟨out, -, houtmap⟩ := nk.exists_at_coordinate (a := 1 / 2) hα11 h13 nk.center
    (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; norm_num)
  obtain ⟨N, hNc, -, hNchart⟩ := out.exists_normalizedNeck_of_two_mul_le hα2
  have hNmap : ∀ z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (2 * α), N.chart z = nk.map (z.val.1, 1 / 2 + z.val.2) :=
    fun z => (hNchart z).trans (nk.translated_map_apply nk.center out houtmap z.val.1 z.val.2)
  have hC2pos : 0 < C2 := zero_lt_one.trans_le hC2
  have hcQ : 2 * ℓ < metricScalarAt D.terminal.metric x / (2 * C2) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hKhigh : ∀ w ∈ K.carrier, 2 * ℓ < metricScalarAt D.terminal.metric w :=
    fun w hw => hcQ.trans (hKscalar w hw).1
  have hxcore : x ∉ P.core c := by
    rcases hu₀.lt_or_eq with hpos | hzero
    · rw [← hpx]
      exact P.horn_pos_notMem_core c e y₀ hpos
    · have h := P.horn_base_scalar c e y₀
      rw [hzero, hpx] at h
      nlinarith
  have hcoreClosed : IsClosed (P.core c) := (P.core_isCompact c hc).isClosed
  have hKcore : K.carrier ⊆ (P.core c)ᶜ := by
    have hsub : K.carrier ⊆ (P.core c)ᶜ ∪ interior (P.core c) := by
      intro w hw
      by_cases hwc : w ∈ P.core c
      · right
        by_contra hwi
        have hwf : w ∈ frontier (P.core c) := by
          rw [hcoreClosed.frontier_eq]
          exact ⟨hwc, hwi⟩
        have := P.frontier_scalar_le c hc hwf
        linarith [hKhigh w hw]
      · exact Or.inl hwc
    exact K.connected.isPreconnected.subset_left_of_subset_union hcoreClosed.isOpen_compl
      isOpen_interior (disjoint_compl_left.mono_right interior_subset) hsub
      ⟨x, interior_subset hxK, hxcore⟩
  have hKcomp : ∀ w ∈ K.carrier, ConnectedComponents.mk w = c := fun w hw =>
    (ConnectedComponents.coe_eq_coe'.mpr
      (K.connected.isPreconnected.subset_connectedComponent (interior_subset hxK) hw)).trans hmkx
  obtain ⟨e', he'⟩ := P.exists_hornHalfRange_superset_of_isPreconnected hc
    K.connected.isPreconnected ⟨x, interior_subset hxK⟩ hKcomp hKcore
  have hee : e' = e := P.hornHalfRange_unique (he' (interior_subset hxK))
    ⟨⟨(y₀, u₀), hu₀⟩, hpx⟩
  subst hee
  have hKclosed : IsClosed K.carrier := K.compact.isClosed
  have hfrKsub : frontier K.carrier ⊆ K.carrier := hKclosed.frontier_subset
  have hNcenter : N.center ∈ P.hornHalfRange c e' := by
    rw [hNc]
    exact he' (hfrKsub (hfrK ▸ ⟨nk.center, rfl⟩))
  have hfrint : frontier (interior K.carrier) = N.chart '' {z | z.val.2 = 0} := by
    have h1 : frontier (interior K.carrier) = frontier K.carrier := by
      rw [frontier, interior_interior, K.regular_closed, hKclosed.frontier_eq]
    rw [h1, hfrK]
    have hN0 : (0 : ℝ) < (2 * α)⁻¹ := by positivity
    ext w
    constructor
    · rintro ⟨q, rfl⟩
      refine ⟨⟨(q, 0), ?_⟩, rfl, ?_⟩
      · change -(2 * α)⁻¹ - 1 < 0 ∧ 0 < (2 * α)⁻¹ + 1
        constructor <;> linarith
      · rw [hNmap]
        norm_num
    · rintro ⟨z, hz, rfl⟩
      refine ⟨z.val.1, ?_⟩
      rw [hNmap]
      change z.val.2 = 0 at hz
      rw [hz, add_zero]
  let _ : ConnectedSpace (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num) (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
      (by norm_num : (0 : ℝ) ≤ 1))
  have hr := col.radius_pos
  let zero : DifferentialGeometry.Topology.symmetricOpenInterval col.radius :=
    ⟨0, neg_lt_zero.mpr hr, hr⟩
  have hcol0 : ∀ q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2, col.toFun (q, zero) = nk.map (q, 1 / 2) := by
    intro q
    rw [(hcol (q, zero)).1]
    change nk.map (q, 1 / 2 + 0) = _
    rw [add_zero]
  have hinj := col.isOpenEmbedding_toFun.injective
  have hfrcol : ∀ q, col.toFun q ∈ frontier K.carrier → (q.2 : ℝ) = 0 := by
    intro q hq
    rw [hfrK] at hq
    obtain ⟨q', hq'⟩ := hq
    have := hinj ((hcol0 q').trans hq')
    rw [← this]
  set Cset := col.toFun '' {q | (q.2 : ℝ) < 0} with hCsetdef
  have hCpre : IsPreconnected Cset := by
    apply IsPreconnected.image _ _ col.isOpenEmbedding_toFun.continuous.continuousOn
    have hT : IsPreconnected
        {t : DifferentialGeometry.Topology.symmetricOpenInterval col.radius | (t : ℝ) < 0} := by
      have hind : Topology.IsInducing (Subtype.val :
          DifferentialGeometry.Topology.symmetricOpenInterval col.radius → ℝ) :=
        Topology.IsEmbedding.subtypeVal.isInducing
      apply hind.isPreconnected_image.mp
      convert (isPreconnected_Ioo : IsPreconnected (Ioo (-col.radius) (0 : ℝ))) using 1
      ext r
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨t.property.1, ht⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨r, h1, by linarith⟩, h2, rfl⟩
    have hprod := (isPreconnected_univ (α := DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2)).prod hT
    convert hprod using 1
    ext q
    simp
  have hCK : Cset ⊆ interior K.carrier := by
    rintro _ ⟨q, hq, rfl⟩
    have hmem : col.toFun q ∈ K.carrier := (hcol q).2.mpr (le_of_lt hq)
    by_contra hint
    have hfr : col.toFun q ∈ frontier K.carrier := by
      rw [hKclosed.frontier_eq]
      exact ⟨hmem, hint⟩
    have := hfrcol q hfr
    change (q.2 : ℝ) < 0 at hq
    linarith
  have hloc : ∀ p ∈ frontier K.carrier, ∃ U : Set D.slab.terminalRegularOpen,
      IsOpen U ∧ p ∈ U ∧ U ∩ interior K.carrier ⊆ Cset := by
    intro p hp
    refine ⟨range col.toFun, col.isOpenEmbedding_toFun.isOpen_range, ?_, ?_⟩
    · have hp' := hp
      rw [hfrK] at hp'
      obtain ⟨q', rfl⟩ := hp'
      exact ⟨(q', zero), hcol0 q'⟩
    · rintro _ ⟨⟨q, rfl⟩, hqint⟩
      refine ⟨q, ?_, rfl⟩
      have hle := (hcol q).2.mp (interior_subset hqint)
      rcases hle.lt_or_eq with hlt | heq
      · exact hlt
      · exfalso
        have hq0 : q = (q.1, zero) := Prod.ext rfl (Subtype.ext heq)
        have hfr : col.toFun q ∈ frontier K.carrier := by
          rw [hq0, hcol0, hfrK]
          exact ⟨q.1, rfl⟩
        rw [hKclosed.frontier_eq] at hfr
        exact hfr.2 hqint
  have hconn : IsConnected (interior K.carrier) :=
    ⟨⟨x, hxK⟩, DifferentialGeometry.Topology.isPreconnected_interior_of_frontier_nhds
      K.connected.isPreconnected K.regular_closed hCpre hCK hloc⟩
  exact hT1 (P.monoEpsilon hεT) le_rfl c hc e' N hα2 le_rfl hNcenter (interior K.carrier)
    isOpen_interior hconn hfrint hcQ (U := 2 * C2 * metricScalarAt D.terminal.metric x)
    (fun z hz => by
      rw [K.regular_closed] at hz
      exact ⟨(hKscalar z hz).1.le, (hKscalar z hz).2.le⟩)

end DifferentialGeometry.RicciFlow.Surgery.Contract.TerminalCorePresentation
end
end TerminalHornCanonicalNeckSource

section TerminalNeckMixedJetsSource

noncomputable section
open Bundle Set Filter Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open DifferentialGeometry.Geometry.Coordinates.Frame
open scoped Manifold ContDiff Topology BigOperators

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {P : OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

section TimeJetContinuity

private theorem time_derivative_field_chart_component
    (L : G.TerminalLimitMetric) {c : ℝ} (hac : a ≤ c) (hcs : c < s)
    (B : ℕ → ℝ → DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := G.terminalRegularOpen) ∞ 2)
    (hB : ∀ q t, t ∈ Icc c s → ∀ x,
      B q t x = iteratedDerivWithin q (fun u => metricTensorField (L.extendedMetric u) x)
        (Icc c s) t)
    (q : ℕ) {t : ℝ} (ht : t ∈ Icc c s) (p : G.terminalRegularOpen)
    (slots : Fin 2 → Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace))
    (y : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) :
    B q t ((extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel p).symm y)
        (fun j => chartBasisVecFiber (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) p (slots j)
          ((extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel p).symm y)) =
      iteratedDerivWithin q (fun u => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (L.extendedMetric u) p
        (slots 0) (slots 1) y) (Icc c s) t := by
  let x := (extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel p).symm y
  let v := fun j => chartBasisVecFiber (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) p (slots j) x
  have hh := (tensor0SEvalCLM (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) v).iteratedFDerivWithin_comp_left
    (L.metricTensor_contDiffOn_time hac hcs x t ht)
    (uniqueDiffOn_Icc hcs) ht (show (q : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
  have he := congrArg (fun A : ContinuousMultilinearMap ℝ (fun _ : Fin q => ℝ) ℝ =>
    A (fun _ => 1)) hh
  rw [hB q t ht]
  exact he.symm

theorem TerminalLimitMetric.exists_time_derivative_fields_norm_continuous
    (L : G.TerminalLimitMetric) {c : ℝ} (hac : a ≤ c) (hcs : c < s) :
    ∃ B : ℕ → ℝ → DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := G.terminalRegularOpen) ∞ 2,
      (∀ t, B 0 t = metricTensorField (L.extendedMetric t)) ∧
      (∀ q t, t ∈ Icc c s → ∀ x,
        B q t x = iteratedDerivWithin q
          (fun u => metricTensorField (L.extendedMetric u) x) (Icc c s) t ∧
        HasDerivWithinAt (fun u => B q u x) (B (q + 1) t x) (Icc c s) t) ∧
      ∀ q r : ℕ, ContinuousOn (fun z : (ℝ × ℝ) × G.terminalRegularOpen =>
        tensor02CovDerivNormWith r (B q z.1.1 - B q z.1.2) L.metric L.metric z.2)
        ((Icc c s ×ˢ Icc c s) ×ˢ univ) := by
  obtain ⟨B, hzero, hB⟩ := L.exists_time_derivative_fields hac hcs
  refine ⟨B, hzero, hB, ?_⟩
  intro q r
  refine DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.tensor02CovDerivNormWith_joint_continuousOn (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) L.metric
    (fun z : ℝ × ℝ => B q z.1 - B q z.2)
    (S := Icc c s ×ˢ Icc c s) (U := univ) ?_ r
  intro x _
  refine ⟨(extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel x).target, isOpen_extChartAt_target x,
    (extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel x).map_source (mem_extChartAt_source x), Subset.rfl, ?_⟩
  intro slots
  let f := fun z : ℝ × DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace => iteratedDerivWithin q
    (fun t => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (L.extendedMetric t) x (slots 0) (slots 1) z.2)
    (Icc c s) z.1
  have hf := L.chartGram_timeJets_contDiffOn_closed hac hcs x (slots 0) (slots 1) q
  have hfst : ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ) × DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace => f (z.1.1, z.2))
      ((Icc c s ×ˢ Icc c s) ×ˢ (extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel x).target) :=
    hf.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun z hz => ⟨hz.1.1, hz.2⟩)
  have hsnd : ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ) × DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace => f (z.1.2, z.2))
      ((Icc c s ×ˢ Icc c s) ×ˢ (extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel x).target) :=
    hf.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun z hz => ⟨hz.1.2, hz.2⟩)
  apply (hfst.sub hsnd).congr
  intro z hz
  change B q z.1.1 ((extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel x).symm z.2)
      (fun j => chartBasisVecFiber (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) x (slots j)
        ((extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel x).symm z.2)) -
    B q z.1.2 ((extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel x).symm z.2)
      (fun j => chartBasisVecFiber (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) x (slots j)
        ((extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel x).symm z.2)) = _
  rw [time_derivative_field_chart_component L hac hcs B (fun q t ht x => (hB q t ht x).1)
      q hz.1.1 x slots z.2,
    time_derivative_field_chart_component L hac hcs B (fun q t ht x => (hB q t ht x).1)
      q hz.1.2 x slots z.2]

private theorem tensor02CovDerivNormWith_zero
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel G.terminalRegularOpen) (r : ℕ)
    (x : G.terminalRegularOpen) : tensor02CovDerivNormWith r 0 g g x = 0 := by
  rw [tensor02CovDerivNormWith, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.tensor02_cov_deriv_eq_cov_deriv_of_field,
    DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covDerivOfField_zero_tensor]
  simp only [ContMDiffSection.coe_zero, Pi.zero_apply, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S,
    DifferentialGeometry.Geometry.Metric.MetricFiberData.inner, map_zero, Real.sqrt_zero]

theorem TerminalLimitMetric.exists_time_derivative_fields_clipped_convergence
    (L : G.TerminalLimitMetric) {c : ℝ} (hac : a ≤ c)
    {τ Q : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝[<] s))
    (hQpos : ∀ n, 0 < Q n) {Qlim : ℝ} (hQlim : 0 < Qlim)
    (hQ : Tendsto Q atTop (𝓝 Qlim)) (hmargin : c < s - Qlim⁻¹) :
    ∃ B : ℕ → ℝ → DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := G.terminalRegularOpen) ∞ 2,
      (∀ t, B 0 t = metricTensorField (L.extendedMetric t)) ∧
      (∀ q t, t ∈ Icc c s → ∀ x,
        B q t x = iteratedDerivWithin q
          (fun u => metricTensorField (L.extendedMetric u) x) (Icc c s) t ∧
        HasDerivWithinAt (fun u => B q u x) (B (q + 1) t x) (Icc c s) t) ∧
      ∀ q r : ℕ, ∀ K : Set G.terminalRegularOpen, IsCompact K →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ v ∈ Icc (-1 : ℝ) 0, ∀ x ∈ K,
          tensor02CovDerivNormWith r
            (B q (Real.clippedAffineTime s (τ n) (Q n) Qlim v) -
              B q (s + v / Qlim)) L.metric L.metric x < ε := by
  have hcs : c < s := hmargin.trans (sub_lt_self s (inv_pos.mpr hQlim))
  obtain ⟨B, hzero, hB, hcont⟩ := L.exists_time_derivative_fields_norm_continuous hac hcs
  refine ⟨B, hzero, hB, ?_⟩
  let _ : TopologicalSpace.MetrizableSpace G.terminalRegularOpen :=
    Manifold.metrizableSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel G.terminalRegularOpen
  let _ : MetricSpace G.terminalRegularOpen :=
    TopologicalSpace.metrizableSpaceMetric G.terminalRegularOpen
  have hτ' := hτ.mono_right nhdsWithin_le_nhds
  have hleft := hτ'.sub (hQ.inv₀ hQlim.ne')
  have hsource : ∀ᶠ n in atTop,
      Icc (τ n - (Q n)⁻¹) (τ n) ⊆ Icc c s := by
    filter_upwards [hleft.eventually (Ioi_mem_nhds hmargin),
      hτ.eventually self_mem_nhdsWithin] with n hn hns
    exact fun t ht => ⟨hn.le.trans ht.1, ht.2.trans hns.le⟩
  have htarget : MapsTo (fun v => s + v / Qlim) (Icc (-1 : ℝ) 0) (Icc c s) := by
    intro v hv
    have hlo := div_le_div_of_nonneg_right hv.1 hQlim.le
    simp only [neg_div, one_div] at hlo
    have hhi := div_nonpos_of_nonpos_of_nonneg hv.2 hQlim.le
    constructor <;> linarith
  have htime := Real.tendstoUniformlyOn_clippedAffineTime hQ hτ' hQlim hQpos
  intro q r K hK ε hε
  let F := fun z : (ℝ × ℝ) × G.terminalRegularOpen =>
    tensor02CovDerivNormWith r (B q z.1.1 - B q z.1.2) L.metric L.metric z.2
  have hF : ContinuousOn F ((Icc c s ×ˢ Icc c s) ×ˢ K) :=
    (hcont q r).mono (prod_mono_right (subset_univ K))
  have hUC := ((isCompact_Icc.prod isCompact_Icc).prod hK).uniformContinuousOn_of_continuous hF
  obtain ⟨δ, hδ, hc⟩ := Metric.uniformContinuousOn_iff.mp hUC ε hε
  have hnear := Metric.tendstoUniformlyOn_iff.mp htime δ hδ
  filter_upwards [hsource, hnear] with n hn ht
  intro v hv x hx
  have h1 : Real.clippedAffineTime s (τ n) (Q n) Qlim v ∈ Icc c s :=
    hn (Real.clippedAffineTime_mem_source (hQpos n))
  have h2 := htarget hv
  have hdist : dist ((Real.clippedAffineTime s (τ n) (Q n) Qlim v, s + v / Qlim), x)
      ((s + v / Qlim, s + v / Qlim), x) < δ := by
    simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm] using ht v hv
  have hh := hc _ ⟨⟨h1, h2⟩, hx⟩ _ ⟨⟨h2, h2⟩, hx⟩ hdist
  have hz : F ((s + v / Qlim, s + v / Qlim), x) = 0 := by
    dsimp [F]
    rw [sub_self, tensor02CovDerivNormWith_zero]
  rw [hz, Real.dist_eq, sub_zero] at hh
  exact lt_of_le_of_lt (le_abs_self _) hh

theorem TerminalLimitMetric.exists_time_derivative_fields_clipped_convergence_of_strongNecks
    (L : G.TerminalLimitMetric) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝[<] s))
    (x : G.terminalRegularOpen) (hx : 0 < metricScalarAt L.metric x)
    {eps : ℝ} (neck : ∀ n, RicciFlow.Perelman.CanonicalNeighborhood.StrongNeck
      G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) eps x.1 (τ n)) :
    ∃ B : ℕ → ℝ → DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := G.terminalRegularOpen) ∞ 2,
      (∀ t, B 0 t = metricTensorField (L.extendedMetric t)) ∧
      (∀ q t, t ∈ Icc a s → ∀ y,
        B q t y = iteratedDerivWithin q
          (fun u => metricTensorField (L.extendedMetric u) y) (Icc a s) t ∧
        HasDerivWithinAt (fun u => B q u y) (B (q + 1) t y) (Icc a s) t) ∧
      ∀ q r : ℕ, ∀ K : Set G.terminalRegularOpen, IsCompact K →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ v ∈ Icc (-1 : ℝ) 0, ∀ y ∈ K,
          tensor02CovDerivNormWith r
            (B q (Real.clippedAffineTime s (τ n) (G.flow.scalar (τ n) x.1)
              (metricScalarAt L.metric x) v) -
              B q (s + v / metricScalarAt L.metric x)) L.metric L.metric y < ε := by
  let Q := fun n => G.flow.scalar (τ n) x.1
  let Qlim := metricScalarAt L.metric x
  have hQpos : ∀ n, 0 < Q n := fun n => (neck n).Q_pos
  have hQ : Tendsto Q atTop (𝓝 Qlim) := (L.tendsto_metricScalarAt x).comp hτ
  obtain ⟨B, hzero, hB, hcont⟩ := L.exists_time_derivative_fields_norm_continuous le_rfl G.lt
  refine ⟨B, hzero, hB, ?_⟩
  let _ : TopologicalSpace.MetrizableSpace G.terminalRegularOpen :=
    Manifold.metrizableSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel G.terminalRegularOpen
  let _ : MetricSpace G.terminalRegularOpen :=
    TopologicalSpace.metrizableSpaceMetric G.terminalRegularOpen
  have hτ' := hτ.mono_right nhdsWithin_le_nhds
  have hsource : ∀ᶠ n in atTop,
      Icc (τ n - (Q n)⁻¹) (τ n) ⊆ Icc a s :=
    Eventually.of_forall fun n t ht =>
      ⟨((neck n).time_domain ht).1, ((neck n).time_domain ht).2.le⟩
  have hleft := L.inv_scalar_le_time_length_of_strongNecks hτ x hx neck
  have htarget : MapsTo (fun v => s + v / Qlim) (Icc (-1 : ℝ) 0) (Icc a s) := by
    intro v hv
    have hlo := div_le_div_of_nonneg_right hv.1 hx.le
    simp only [neg_div, one_div] at hlo
    have hhi := div_nonpos_of_nonpos_of_nonneg hv.2 hx.le
    constructor <;> linarith
  have htime := Real.tendstoUniformlyOn_clippedAffineTime hQ hτ' hx hQpos
  intro q r K hK ε hε
  let F := fun z : (ℝ × ℝ) × G.terminalRegularOpen =>
    tensor02CovDerivNormWith r (B q z.1.1 - B q z.1.2) L.metric L.metric z.2
  have hF : ContinuousOn F ((Icc a s ×ˢ Icc a s) ×ˢ K) :=
    (hcont q r).mono (prod_mono_right (subset_univ K))
  have hUC := ((isCompact_Icc.prod isCompact_Icc).prod hK).uniformContinuousOn_of_continuous hF
  obtain ⟨δ, hδ, hc⟩ := Metric.uniformContinuousOn_iff.mp hUC ε hε
  have hnear := Metric.tendstoUniformlyOn_iff.mp htime δ hδ
  filter_upwards [hsource, hnear] with n hn ht
  intro v hv x hx
  have h1 : Real.clippedAffineTime s (τ n) (Q n) Qlim v ∈ Icc a s :=
    hn (Real.clippedAffineTime_mem_source (hQpos n))
  have h2 := htarget hv
  have hdist : dist ((Real.clippedAffineTime s (τ n) (Q n) Qlim v, s + v / Qlim), x)
      ((s + v / Qlim, s + v / Qlim), x) < δ := by
    simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm] using ht v hv
  have hh := hc _ ⟨⟨h1, h2⟩, hx⟩ _ ⟨⟨h2, h2⟩, hx⟩ hdist
  have hz : F ((s + v / Qlim, s + v / Qlim), x) = 0 := by
    dsimp [F]
    rw [sub_self, tensor02CovDerivNormWith_zero]
  rw [hz, Real.dist_eq, sub_zero] at hh
  exact lt_of_le_of_lt (le_abs_self _) hh

end TimeJetContinuity

section NeckPullback

theorem TerminalLimitMetric.exists_time_fields_clipped_neck_pullback_convergence
    (L : G.TerminalLimitMetric) {c : ℝ} (hac : a ≤ c)
    {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝[<] s))
    (x : G.terminalRegularOpen) (hx : 0 < metricScalarAt L.metric x)
    (hQ : ∀ n, 0 < G.flow.scalar (τ n) x.1)
    (hmargin : c < s - (metricScalarAt L.metric x)⁻¹)
    {δ : ℝ} (hδ : δ < 1 / 4) (k : ℕ)
    (N : ℕ → DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck L.metric δ k) (hcenter : ∀ n, (N n).center = x)
    {K : Set G.terminalRegularOpen} (hK : IsCompact K)
    (hcapture : ∀ᶠ n in atTop, ∀ z ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckClosedTest δ, (N n).chart z ∈ K) :
    ∃ B : ℕ → ℝ → DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := G.terminalRegularOpen) ∞ 2,
      (∀ t, B 0 t = metricTensorField (L.extendedMetric t)) ∧
      (∀ q t, t ∈ Icc c s → ∀ y,
        B q t y = iteratedDerivWithin q
          (fun u => metricTensorField (L.extendedMetric u) y) (Icc c s) t ∧
        HasDerivWithinAt (fun u => B q u y) (B (q + 1) t y) (Icc c s) t) ∧
      ∀ q : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        ∀ v ∈ Icc (-1 : ℝ) 0, ∀ r ≤ k, ∀ z ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckClosedTest δ,
          tensor02CovDerivNormWith r
            (Geometry.Metric.Convergence.pullbackTensor02FieldCross (N n).cylindricalChart.chart
              (restrictOpen0S 2 (V := (N n).cylindricalChart.target)
                (B q (Real.clippedAffineTime s (τ n) (G.flow.scalar (τ n) x.1)
                    (metricScalarAt L.metric x) v) -
                  B q (s + v / metricScalarAt L.metric x))))
            (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ))
            (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)) z < ε := by
  let Q := fun n => G.flow.scalar (τ n) x.1
  let Qlim := metricScalarAt L.metric x
  have hscale : Tendsto Q atTop (𝓝 Qlim) := (L.tendsto_metricScalarAt x).comp hτ
  obtain ⟨B, hzero, hB, hconv⟩ :=
    L.exists_time_derivative_fields_clipped_convergence hac hτ hQ hx hscale hmargin
  refine ⟨B, hzero, hB, ?_⟩
  obtain ⟨D, hD, hbound⟩ := DifferentialGeometry.Geometry.Neck.exists_normalizedNeck_tensor_pullback_bound
    (M := G.terminalRegularOpen) (qmax := Qlim) hδ k hx
  have hsc (n : ℕ) : (N n).scale = Qlim := by rw [(N n).scale_scalar, hcenter n]
  intro q ε hε
  let η := ε / (2 * (D + 1) * ((k : ℝ) + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  have herr (j : Fin (k + 1)) := hconv q j K hK η hη
  have hall := eventually_all.mpr herr
  filter_upwards [hall, hcapture] with n hn hc
  intro v hv r hr z hz
  let A := B q (Real.clippedAffineTime s (τ n) (Q n) Qlim v) - B q (s + v / Qlim)
  have hsum : (∑ j ∈ Finset.range (k + 1),
      tensor02CovDerivNormWith j A L.metric L.metric ((N n).chart z)) ≤
      ((k : ℝ) + 1) * η := by
    calc
      _ ≤ ∑ _j ∈ Finset.range (k + 1), η := Finset.sum_le_sum fun j hj =>
        (hn ⟨j, Finset.mem_range.mp hj⟩ v hv ((N n).chart z) (hc z hz)).le
      _ = _ := by simp
  have hpull := hbound L.metric (N n) (hsc n).symm.le (hsc n).le A r hr z hz
  have hsmall : D * (((k : ℝ) + 1) * η) < ε := by
    have hden : 0 < 2 * (D + 1) * ((k : ℝ) + 1) := by positivity
    have hhalf : D * (((k : ℝ) + 1) * η) ≤ ε / 2 := by
      dsimp [η]
      rw [← mul_div_assoc, ← mul_div_assoc]
      apply (div_le_iff₀ hden).mpr
      nlinarith [mul_nonneg (show 0 ≤ (k : ℝ) by positivity) hε.le]
    linarith
  exact hpull.trans_lt ((mul_le_mul_of_nonneg_left hsum hD).trans_lt hsmall)

theorem TerminalLimitMetric.exists_time_fields_clipped_neck_pullback_convergence_of_strongNecks
    (L : G.TerminalLimitMetric)
    {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝[<] s))
    (x : G.terminalRegularOpen) (hx : 0 < metricScalarAt L.metric x)
    {eps : ℝ} (neck : ∀ n, RicciFlow.Perelman.CanonicalNeighborhood.StrongNeck
      G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) eps x.1 (τ n))
    {δ : ℝ} (hδ : δ < 1 / 4) (k : ℕ)
    (N : ℕ → DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck L.metric δ k) (hcenter : ∀ n, (N n).center = x)
    {K : Set G.terminalRegularOpen} (hK : IsCompact K)
    (hcapture : ∀ᶠ n in atTop, ∀ z ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckClosedTest δ, (N n).chart z ∈ K) :
    ∃ B : ℕ → ℝ → DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := G.terminalRegularOpen) ∞ 2,
      (∀ t, B 0 t = metricTensorField (L.extendedMetric t)) ∧
      (∀ q t, t ∈ Icc a s → ∀ y,
        B q t y = iteratedDerivWithin q
          (fun u => metricTensorField (L.extendedMetric u) y) (Icc a s) t ∧
        HasDerivWithinAt (fun u => B q u y) (B (q + 1) t y) (Icc a s) t) ∧
      ∀ q : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        ∀ v ∈ Icc (-1 : ℝ) 0, ∀ r ≤ k, ∀ z ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckClosedTest δ,
          tensor02CovDerivNormWith r
            (Geometry.Metric.Convergence.pullbackTensor02FieldCross (N n).cylindricalChart.chart
              (restrictOpen0S 2 (V := (N n).cylindricalChart.target)
                (B q (Real.clippedAffineTime s (τ n) (G.flow.scalar (τ n) x.1)
                    (metricScalarAt L.metric x) v) -
                  B q (s + v / metricScalarAt L.metric x))))
            (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ))
            (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)) z < ε := by
  let Q := fun n => G.flow.scalar (τ n) x.1
  let Qlim := metricScalarAt L.metric x
  obtain ⟨B, hzero, hB, hconv⟩ :=
    L.exists_time_derivative_fields_clipped_convergence_of_strongNecks hτ x hx neck
  refine ⟨B, hzero, hB, ?_⟩
  obtain ⟨D, hD, hbound⟩ := DifferentialGeometry.Geometry.Neck.exists_normalizedNeck_tensor_pullback_bound
    (M := G.terminalRegularOpen) (qmax := Qlim) hδ k hx
  have hsc (n : ℕ) : (N n).scale = Qlim := by rw [(N n).scale_scalar, hcenter n]
  intro q ε hε
  let η := ε / (2 * (D + 1) * ((k : ℝ) + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  have herr (j : Fin (k + 1)) := hconv q j K hK η hη
  have hall := eventually_all.mpr herr
  filter_upwards [hall, hcapture] with n hn hc
  intro v hv r hr z hz
  let A := B q (Real.clippedAffineTime s (τ n) (Q n) Qlim v) - B q (s + v / Qlim)
  have hsum : (∑ j ∈ Finset.range (k + 1),
      tensor02CovDerivNormWith j A L.metric L.metric ((N n).chart z)) ≤
      ((k : ℝ) + 1) * η := by
    calc
      _ ≤ ∑ _j ∈ Finset.range (k + 1), η := Finset.sum_le_sum fun j hj =>
        (hn ⟨j, Finset.mem_range.mp hj⟩ v hv ((N n).chart z) (hc z hz)).le
      _ = _ := by simp
  have hpull := hbound L.metric (N n) (hsc n).symm.le (hsc n).le A r hr z hz
  have hsmall : D * (((k : ℝ) + 1) * η) < ε := by
    have hden : 0 < 2 * (D + 1) * ((k : ℝ) + 1) := by positivity
    have hhalf : D * (((k : ℝ) + 1) * η) ≤ ε / 2 := by
      dsimp [η]
      rw [← mul_div_assoc, ← mul_div_assoc]
      apply (div_le_iff₀ hden).mpr
      nlinarith [mul_nonneg (show 0 ≤ (k : ℝ) by positivity) hε.le]
    linarith
  exact hpull.trans_lt ((mul_le_mul_of_nonneg_left hsum hD).trans_lt hsmall)

end NeckPullback

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
end
end TerminalNeckMixedJetsSource

section TerminalNeckRecenteringSource

noncomputable section
open Set Filter Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {P : OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}

private theorem neck_recentering_self_band {R C : ℝ} (hR : 0 < R) (hC : 1 ≤ C) :
    R / (2 * C) < R ∧ R < 2 * C * R := by
  have hupper : R < 2 * C * R := by
    nlinarith only [hR, mul_le_mul_of_nonneg_right hC hR.le]
  refine ⟨(div_lt_iff₀ (by positivity : 0 < 2 * C)).mpr ?_, hupper⟩
  simpa only [mul_comm] using hupper

private theorem neck_recentering_fiber_bound {δ C R S : ℝ}
    (hδsmall : δ < 1 / 20000) (hC : 1 ≤ C) (hS : 0 < S)
    (hband : R / (2 * C) < S) :
    Real.sqrt (1 + δ) * (1 / 2 : ℝ) * Real.sqrt R ≤ 2 * C * Real.sqrt S := by
  have hsqrt : Real.sqrt (1 + δ) ≤ 2 := by
    apply (Real.sqrt_le_iff).mpr
    constructor <;> linarith only [hδsmall]
  have hmul : R < 2 * C * S := by
    simpa only [mul_comm] using
      (div_lt_iff₀ (show 0 < 2 * C by positivity)).mp hband
  have hpower : 2 * C * S ≤ (2 * C) ^ 2 * S := by
    apply mul_le_mul_of_nonneg_right _ hS.le
    nlinarith only [hC]
  have hroots : Real.sqrt R ≤ 2 * C * Real.sqrt S := by
    calc
      _ ≤ Real.sqrt ((2 * C) ^ 2 * S) := Real.sqrt_le_sqrt (hmul.le.trans hpower)
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  nlinarith only [hroots, mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg R)]

private theorem neck_recentering_distance_sum {C1 C2 R : ℝ}
    (hC1 : 0 < C1) (hC2 : 0 < C2) (hR : 0 < R) :
    ENNReal.ofReal ((8 * C1 + 56 * C2) / Real.sqrt R) +
        ENNReal.ofReal (2 * C2 / Real.sqrt R) =
      ENNReal.ofReal ((8 * C1 + 58 * C2) / Real.sqrt R) := by
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

theorem TerminalLimitMetric.exists_spatial_neck_near_high_point_of_canonical_neighborhoods
    (L : G.TerminalLimitMetric) {eps δ q C1 C2 : ℝ}
    (hδ : 0 < δ) (hδsmall : δ < 1 / 20000)
    (hepsδ : eps < δ) (hfit : δ⁻¹ + 1 ≤ eps⁻¹) (hq : 0 < q)
    (x y : G.terminalRegularOpen)
    (hcanonical : ∀ t ∈ Ioo a s, q < G.flow.scalar t x.val →
      ∃ W : CanonicalWitness G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) eps C1 C2 x.val t, W.capTubeHasNeckChart eps)
    (hx : q < metricScalarAt L.metric x)
    (hy : y.val ∈ connectedComponent x.val)
    (hscalar : C2 * metricScalarAt L.metric y < metricScalarAt L.metric x) :
    ∃ (v : G.terminalRegularOpen) (_ : Geometry.Neck.SpatialNeck L.metric δ v),
      metricScalarAt L.metric x / (2 * C2) < metricScalarAt L.metric v ∧
      metricScalarAt L.metric v < 2 * C2 * metricScalarAt L.metric x ∧
      riemannianEDistOf L.metric x v <
        ENNReal.ofReal ((8 * C1 + 58 * C2) / Real.sqrt (metricScalarAt L.metric x)) := by
  have hxpos := hq.trans hx
  have hhigh : ∀ᶠ t in 𝓝[<] s, q < G.flow.scalar t x.val :=
    (L.tendsto_metricScalarAt x).eventually (Ioi_mem_nhds hx)
  have htime : ∀ᶠ t in 𝓝[<] s, t ∈ Ioo a s := Ioo_mem_nhdsLT G.lt
  obtain ⟨t, ht, hqt⟩ := (htime.and hhigh).exists
  obtain ⟨W, _⟩ := hcanonical t ht hqt
  have hC2 : 1 ≤ C2 := W.one_le_comparison_constant
  have hC2pos : 0 < C2 := zero_lt_one.trans_le hC2
  have hC1pos : 0 < C1 := by
    have hr := (inv_pos.mpr (Real.sqrt_pos.mpr W.Q_pos)).trans_le W.radius_lower
    exact ((div_pos_iff.mp (hr.trans_le W.radius_upper)).resolve_right
      (fun h => (Real.sqrt_pos.mpr W.Q_pos).not_gt h.2)).1
  rcases L.spatial_neck_or_cap_of_canonical_neighborhoods hδ hδsmall hepsδ hfit hq
      x y hcanonical hx hy hscalar with hneck | hcap
  · obtain ⟨nk⟩ := hneck
    have hband := neck_recentering_self_band hxpos hC2
    refine ⟨x, nk, hband.1, hband.2, ?_⟩
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  · obtain ⟨v, nk, K, _, _, _, hupper, _, hband, hfront, _⟩ := hcap
    have hRv := nk.Q_pos
    have hRvband : metricScalarAt L.metric x / (2 * C2) < metricScalarAt L.metric v ∧
        metricScalarAt L.metric v < 2 * C2 * metricScalarAt L.metric x := by
      simpa only [nk.center_eq] using hband (nk.center, 0) ⟨mem_univ _, by norm_num⟩
    let z := nk.map (nk.center, (1 / 2 : ℝ))
    have hzK : z ∈ K.carrier := by
      apply K.compact.isClosed.frontier_subset
      rw [hfront]
      exact ⟨nk.center, rfl⟩
    have hdist := hupper hzK
    have hlen : (1 : ℝ) < δ⁻¹ := by
      apply (lt_inv_comm₀ zero_lt_one hδ).mpr
      simpa using hδsmall.trans (by norm_num : (1 : ℝ) / 20000 < 1)
    have hzv := nk.edist_same_fiber_le nk.center
      (a := (1 / 2 : ℝ)) (b := 0) (by constructor <;> linarith only [hlen])
      (by constructor <;> linarith only [hlen])
    rw [nk.center_eq] at hzv
    have hrootx := Real.sqrt_pos.mpr hxpos
    have hrootv := Real.sqrt_pos.mpr hRv
    have hzv' : riemannianEDistOf L.metric z v ≤
        ENNReal.ofReal (2 * C2 / Real.sqrt (metricScalarAt L.metric x)) := by
      apply hzv.trans (ENNReal.ofReal_le_ofReal ?_)
      norm_num
      apply (div_le_div_iff₀ hrootv hrootx).mpr
      nlinarith only [neck_recentering_fiber_bound hδsmall hC2 hRv hRvband.1]
    refine ⟨v, nk, hRvband.1, hRvband.2, ?_⟩
    calc
      _ ≤ riemannianEDistOf L.metric x z + riemannianEDistOf L.metric z v :=
        riemannianEDistOf_triangle L.metric _ _ _
      _ < ENNReal.ofReal ((8 * C1 + 56 * C2) / Real.sqrt (metricScalarAt L.metric x)) +
          ENNReal.ofReal (2 * C2 / Real.sqrt (metricScalarAt L.metric x)) :=
        ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hzv') hdist hzv'
      _ = _ := neck_recentering_distance_sum hC1pos hC2pos hxpos

theorem exists_spatial_neck_centers_of_terminal_scalar_divergence
    (P : ℕ → OrientedThreeStage.{u}) (a s : ℕ → ℝ)
    (G : ∀ n, (P n).IncomingSlab (a n) (s n))
    (L : ∀ n, (G n).TerminalLimitMetric)
    (x y : ∀ n, (G n).terminalRegularOpen)
    {eps δ C1 C2 : ℝ} (hδ : 0 < δ) (hδsmall : δ < 1 / 20000)
    (hepsδ : eps < δ) (hfit : δ⁻¹ + 1 ≤ eps⁻¹)
    (q Q : ℕ → ℝ) (hq : ∀ n, 0 < q n) (hQ : ∀ n, 0 < Q n)
    (hcanonical : ∀ n, ∀ t ∈ Ioo (a n) (s n), q n < (G n).flow.scalar t (x n).val →
      ∃ W : CanonicalWitness (G n).flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ (G n).lt) eps C1 C2 (x n).val t, W.capTubeHasNeckChart eps)
    (hx : ∀ n, q n < metricScalarAt (L n).metric (x n))
    (hy : ∀ n, (y n).val ∈ connectedComponent (x n).val)
    (hgap : ∀ n, C2 * metricScalarAt (L n).metric (y n) < metricScalarAt (L n).metric (x n))
    (hlarge : Tendsto (fun n => metricScalarAt (L n).metric (x n) / Q n) atTop atTop) :
    ∃ (v : ∀ n, (G n).terminalRegularOpen)
      (_ : ∀ n, Geometry.Neck.SpatialNeck (L n).metric δ (v n)),
      (∀ n, metricScalarAt (L n).metric (x n) / (2 * C2) < metricScalarAt (L n).metric (v n) ∧
        metricScalarAt (L n).metric (v n) < 2 * C2 * metricScalarAt (L n).metric (x n)) ∧
      Tendsto (fun n => metricScalarAt (L n).metric (v n) / Q n) atTop atTop ∧
      (∀ n, riemannianEDistOf (scaleMetric (Q n) (hQ n) (L n).metric) (x n) (v n) ≠ ⊤) ∧
      Tendsto (fun n => riemannianEDistOf (scaleMetric (Q n) (hQ n) (L n).metric)
        (x n) (v n)) atTop (𝓝 0) := by
  classical
  choose v nk hlo hhi hd using fun n =>
    (L n).exists_spatial_neck_near_high_point_of_canonical_neighborhoods hδ hδsmall hepsδ hfit
      (hq n) (x n) (y n) (hcanonical n) (hx n) (hy n) (hgap n)
  have hRx (n) : 0 < metricScalarAt (L n).metric (x n) := (hq n).trans (hx n)
  have hC2pos : 0 < C2 := by
    have hRv := (nk 0).Q_pos
    have hprod : 0 < 2 * C2 * metricScalarAt (L 0).metric (x 0) := hRv.trans (hhi 0)
    nlinarith [hRx 0]
  have hblowup : Tendsto (fun n => metricScalarAt (L n).metric (v n) / Q n) atTop atTop := by
    apply tendsto_atTop_mono (f := fun n => (metricScalarAt (L n).metric (x n) / Q n) / (2 * C2))
    · intro n
      have h := div_le_div_of_nonneg_right (hlo n).le (hQ n).le
      convert h using 1
      ring
    · exact (tendsto_div_const_atTop_of_pos (by positivity : 0 < 2 * C2)).mpr hlarge
  let A := 8 * C1 + 58 * C2
  have hbound (n) : riemannianEDistOf (scaleMetric (Q n) (hQ n) (L n).metric) (x n) (v n) ≤
      ENNReal.ofReal (A / Real.sqrt (metricScalarAt (L n).metric (x n) / Q n)) := by
    rw [edistOf_scale]
    apply (mul_le_mul_right (hd n).le _).trans_eq
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    congr 1
    rw [Real.sqrt_div (hRx n).le]
    dsimp only [A]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr (hQ n)), ne_of_gt (Real.sqrt_pos.mpr (hRx n))]
  have hlimit : Tendsto (fun n => A / Real.sqrt (metricScalarAt (L n).metric (x n) / Q n))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hlarge)
  have hlim' : Tendsto (fun n => ENNReal.ofReal
      (A / Real.sqrt (metricScalarAt (L n).metric (x n) / Q n))) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlimit
  refine ⟨v, nk, fun n => ⟨hlo n, hhi n⟩, hblowup,
    fun n => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound n), ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim'
    (fun n => bot_le) hbound

private theorem metric_distance_limit_of_nearby_points
    {M : ℕ → Type*} [∀ n, TopologicalSpace (M n)] [∀ n, ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (M n)] [∀ n, IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (M n)]
    (g : ∀ n, SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (M n)) (p x v : ∀ n, M n)
    (hfinite : ∀ n, riemannianEDistOf (g n) (p n) (x n) ≠ ⊤)
    (hnear : ∀ n, riemannianEDistOf (g n) (x n) (v n) ≠ ⊤)
    (hzero : Tendsto (fun n => riemannianEDistOf (g n) (x n) (v n)) atTop (𝓝 0))
    {R : ℝ} (hdistance : Tendsto (fun n => (riemannianEDistOf (g n) (p n) (x n)).toReal)
      atTop (𝓝 R)) :
    (∀ n, riemannianEDistOf (g n) (p n) (v n) ≠ ⊤) ∧
    Tendsto (fun n => (riemannianEDistOf (g n) (p n) (v n)).toReal) atTop (𝓝 R) := by
  have hfinite' (n) : riemannianEDistOf (g n) (p n) (v n) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfinite n, hnear n⟩)
      (riemannianEDistOf_triangle (g n) (p n) (x n) (v n))
  let instM : ∀ n, PseudoEMetricSpace (M n) := fun n =>
    { edist := fun a b => riemannianEDistOf (g n) a b
      edist_self := riemannianEDistOf_self (g n)
      edist_comm := riemannianEDistOf_comm (g n)
      edist_triangle := riemannianEDistOf_triangle (g n) }
  refine ⟨hfinite', ?_⟩
  have hmain := @EMetric.tendsto_toReal_edist_of_tendsto_toReal_edist_of_tendsto_edist_zero
    M instM p x v R hfinite hnear hdistance hzero
  exact hmain

theorem exists_spatial_neck_centers_at_escape_radius
    (P : ℕ → OrientedThreeStage.{u}) (a s : ℕ → ℝ)
    (G : ∀ n, (P n).IncomingSlab (a n) (s n))
    (L : ∀ n, (G n).TerminalLimitMetric)
    (x y : ∀ n, (G n).terminalRegularOpen)
    {eps δ C1 C2 : ℝ} (hδ : 0 < δ) (hδsmall : δ < 1 / 20000)
    (hepsδ : eps < δ) (hfit : δ⁻¹ + 1 ≤ eps⁻¹)
    (q Q : ℕ → ℝ) (hq : ∀ n, 0 < q n) (hQ : ∀ n, 0 < Q n)
    (hcanonical : ∀ n, ∀ t ∈ Ioo (a n) (s n), q n < (G n).flow.scalar t (x n).val →
      ∃ W : CanonicalWitness (G n).flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ (G n).lt) eps C1 C2 (x n).val t, W.capTubeHasNeckChart eps)
    (hx : ∀ n, q n < metricScalarAt (L n).metric (x n))
    (hy : ∀ n, (y n).val ∈ connectedComponent (x n).val)
    (hgap : ∀ n, C2 * metricScalarAt (L n).metric (y n) < metricScalarAt (L n).metric (x n))
    (hlarge : Tendsto (fun n => metricScalarAt (L n).metric (x n) / Q n) atTop atTop)
    (p : ∀ n, (G n).terminalRegularOpen)
    (hfinite : ∀ n, riemannianEDistOf (scaleMetric (Q n) (hQ n) (L n).metric) (p n) (x n) ≠ ⊤)
    {R : ℝ} (hdistance : Tendsto (fun n => (riemannianEDistOf
      (scaleMetric (Q n) (hQ n) (L n).metric) (p n) (x n)).toReal) atTop (𝓝 R)) :
    ∃ (v : ∀ n, (G n).terminalRegularOpen)
      (_ : ∀ n, Geometry.Neck.SpatialNeck (L n).metric δ (v n)),
      (∀ n, metricScalarAt (L n).metric (x n) / (2 * C2) < metricScalarAt (L n).metric (v n) ∧
        metricScalarAt (L n).metric (v n) < 2 * C2 * metricScalarAt (L n).metric (x n)) ∧
      Tendsto (fun n => metricScalarAt (L n).metric (v n) / Q n) atTop atTop ∧
      (∀ n, riemannianEDistOf (scaleMetric (Q n) (hQ n) (L n).metric) (p n) (v n) ≠ ⊤) ∧
      Tendsto (fun n => (riemannianEDistOf (scaleMetric (Q n) (hQ n) (L n).metric)
        (p n) (v n)).toReal) atTop (𝓝 R) := by
  obtain ⟨v, nk, hscalar, hblowup, hnear, hzero⟩ :=
    exists_spatial_neck_centers_of_terminal_scalar_divergence P a s G L x y
      hδ hδsmall hepsδ hfit q Q hq hQ hcanonical hx hy hgap hlarge
  obtain ⟨hfinite', hlimit⟩ := metric_distance_limit_of_nearby_points
    (fun n => scaleMetric (Q n) (hQ n) (L n).metric) p x v hfinite hnear hzero hdistance
  exact ⟨v, nk, hscalar, hblowup, hfinite', hlimit⟩

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
end
end TerminalNeckRecenteringSource

section TerminalComponentEndsSource

noncomputable section
open Set Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Topology (SmoothTwoSidedCollar symmetricOpenInterval)
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Contract.OneStepIncoming
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u v

theorem exists_smooth_saved_end_decomposition_on_noncompact_component :
    ∃ η : ℝ, 0 < η ∧ ∀ (D : OneStepIncoming.{u}) (δ ε A C Λ : ℝ),
      δ ≤ η → 26000 * δ ≤ ε → 0 ≤ A → 1 ≤ C →
      ∀ y : D.slab.terminalRegularOpen, metricScalarAt D.terminal.metric y ≤ A →
        ¬ IsCompact (connectedComponent y) →
      let U := connectedComponentOpen (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) y
      let g := D.terminal.metric.restrictOpen U
      ∀ (ι : Type v) [Finite ι] (point : ι → U) (neck : ∀ i, Geometry.Neck.SpatialNeck g δ (point i))
        (level : ι → ℝ) (W : Set U),
        IsCompact W → closure (interior W) = W →
        {x : U | metricScalarAt g x ≤ C * A} ⊆ interior W →
        {x : U | metricScalarAt g x ≤ ((D.parameters.protectedRadius D.endTime)^2)⁻¹}
          ⊆ interior W →
        (∀ x ∈ W, metricScalarAt g x ≤ Λ * A) →
        (∀ i, |level i| ≤ 4) →
        Pairwise (fun i j => Disjoint (range (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => (neck i).map (z, level i)))
          (range (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => (neck j).map (z, level j)))) →
        frontier W = ⋃ i, range (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => (neck i).map (z, level i)) →
        (∀ V : Set U, W ⊆ V → ∀ x : U, x ∉ interior V →
          C * A < metricScalarAt g x ∧
          ∀ (p : U) (nk : Geometry.Neck.SpatialNeck g δ p) (z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) (level : ℝ),
            |level| ≤ 4 → nk.map (z, level) = x →
            Nonempty (Geometry.Neck.SpatialNeck g δ x) ∨
            ∃ K : Geometry.Neck.CompactDomain U, Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore K.carrier) ∧
              nk.map '' (univ ×ˢ Icc (-4 : ℝ) 4) ⊆ interior K.carrier ∧
              (∀ w ∈ K.carrier, A < metricScalarAt g w ∧
                metricScalarAt g x / C < metricScalarAt g w ∧
                metricScalarAt g w < C * metricScalarAt g x)) →
        ∃ (K : Set U) (m : ℕ) (origin : Fin m → ι) (Θ : Fin m → Geometry.Neck.Cylinder → U)
          (charts : ChartedSpace (EuclideanHalfSpace 3) K)
          (collar : ∀ i, SmoothTwoSidedCollar DifferentialGeometry.Geometry.Neck.SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (fun z => Θ i (z, 0))),
          W ⊆ K ∧ IsCompact K ∧ IsConnected K ∧ closure (interior K) = K ∧ 0 < m ∧
          Function.Injective origin ∧ frontier K ⊆ frontier W ∧
          (∀ i z, Θ i (z, 0) = (neck (origin i)).map (z, level (origin i))) ∧
          {x : U | metricScalarAt g x ≤ A} ⊆ interior K ∧
          {x : U | metricScalarAt g x ≤ ((D.parameters.protectedRadius D.endTime)^2)⁻¹}
            ⊆ interior K ∧
          (∀ i, ContMDiffOn Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (Θ i) (univ ×ˢ Ici (0 : ℝ)) ∧
            InjOn (Θ i) (univ ×ˢ Ici (0 : ℝ)) ∧
            IsProperMap (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × ℝ≥0 => Θ i (z.1, z.2.val)) ∧
            (let V : TopologicalSpace.Opens Geometry.Neck.Cylinder :=
              ⟨univ ×ˢ Ioi (0 : ℝ), isOpen_univ.prod isOpen_Ioi⟩
             IsSmoothEmbedding Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (fun z : V => Θ i z)) ∧
            Θ i '' (univ ×ˢ Ici (0 : ℝ)) ∩ K = range (fun z => Θ i (z, 0)) ∧
            (∀ B : ℝ, ∃ T : ℝ≥0, ∀ (z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) (t : ℝ≥0),
              T ≤ t → B < metricScalarAt g (Θ i (z, t.val))) ∧
            (∀ z t, 0 ≤ t → A < metricScalarAt g (Θ i (z, t))) ∧
            (∀ z, metricScalarAt g (Θ i (z, 0)) ≤ Λ * A) ∧
            ∀ x, x ∈ Θ i '' (univ ×ˢ Ici (0 : ℝ)) →
              ∃ (α : ℝ) (k : ℕ) (N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck g α k),
                N.center = x ∧ α ≤ ε ∧ ⌊ε⁻¹⌋₊ + 1 ≤ k) ∧
          Pairwise (fun i j => Disjoint (Θ i '' (univ ×ˢ Ici (0 : ℝ)))
            (Θ j '' (univ ×ˢ Ici (0 : ℝ)))) ∧
          frontier K = ⋃ i, range (fun z => Θ i (z, 0)) ∧
          K ∪ (⋃ i, Θ i '' (univ ×ˢ Ici (0 : ℝ))) = univ ∧
          (let _ := charts
           IsManifold (𝓡∂ 3) ∞ K ∧
             IsSmoothEmbedding (𝓡∂ 3) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (Subtype.val : K → U) ∧
             (∀ x : K, (𝓡∂ 3).IsBoundaryPoint x ↔ x.val ∈ frontier K) ∧
             (∀ x : K, (𝓡∂ 3).IsInteriorPoint x ↔ x.val ∈ interior K) ∧
             Subtype.val '' ((𝓡∂ 3).boundary K) = frontier K ∧
             Subtype.val '' ((𝓡∂ 3).interior K) = interior K) ∧
          ∀ i, (collar i).radius < 1 ∧
            (∀ z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × symmetricOpenInterval (collar i).radius,
              (collar i).toFun z ∈ K ↔ z.2.val ≤ 0) ∧
            (∀ z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × symmetricOpenInterval (collar i).radius,
              z.2.val < 0 → (collar i).toFun z ∈ interior K) ∧
            ∀ z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × symmetricOpenInterval (collar i).radius,
              0 ≤ z.2.val → (collar i).toFun z = Θ i (z.1, z.2.val) := by
  obtain ⟨η, hη, hproduce⟩ :=
    Geometry.Neck.exists_spatial_neck_smooth_saved_end_decomposition_covering_scalar_sublevel_tolerance.{u, v}
  refine ⟨η, hη, ?_⟩
  intro D δ ε A C Λ hδη hδε hA hC y hy hnoncompact U g ι _ point neck level W
    hW hreg hlow hprotected hupper hlevel hpair hfront hexterior
  let _ : ConnectedSpace U := connectedComponentOpen_connectedSpace (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) y
  let _ : NoncompactSpace U :=
    ⟨fun hcompact => hnoncompact (isCompact_iff_isCompact_univ.mpr hcompact)⟩
  have hclosed : IsClosed (U : Set D.slab.terminalRegularOpen) := isClosed_connectedComponent
  have hscalar (B : ℝ) : IsCompact {x : U | metricScalarAt g x ≤ B} := by
    dsimp only [g]
    simp only [DifferentialGeometry.Geometry.Curvature.RicciRestriction.metricScalarAt_restrictOpen]
    change IsCompact ((Subtype.val : U → D.slab.terminalRegularOpen) ⁻¹'
      {x : D.slab.terminalRegularOpen | metricScalarAt D.terminal.metric x ≤ B})
    exact hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage (D.terminal.isCompact_scalar_sublevel B)
  have hAle : A ≤ C * A := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hC hA
  have hlowA : {x : U | metricScalarAt g x ≤ A} ⊆ interior W :=
    fun x hx => hlow (hx.trans hAle)
  have hlowne : {x : U | metricScalarAt g x ≤ A}.Nonempty := by
    refine ⟨⟨y, mem_connectedComponent⟩, ?_⟩
    change metricScalarAt (D.terminal.metric.restrictOpen U) ⟨y, mem_connectedComponent⟩ ≤ A
    simpa only [DifferentialGeometry.Geometry.Curvature.RicciRestriction.metricScalarAt_restrictOpen] using hy
  have hmodels (p : U) (nk : Geometry.Neck.SpatialNeck g δ p) (s : ℝ) (hs : |s| ≤ 4)
      (hout : nk.map (nk.center, s) ∉ interior W) :
      Nonempty (Geometry.Neck.SpatialNeck g δ (nk.map (nk.center, s))) ∨
      ∃ V : Geometry.Neck.CompactDomain U, Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore V.carrier) ∧
        range (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => nk.map (z, s)) ⊆ interior V.carrier ∧
        ∀ a ∈ V.carrier, A < metricScalarAt g a := by
    rcases (hexterior W subset_rfl _ hout).2 p nk nk.center s hs rfl with hn | hc
    · exact Or.inl hn
    · obtain ⟨V, hcap, hinside, hbounds⟩ := hc
      refine Or.inr ⟨V, hcap, ?_, fun a ha => (hbounds a ha).1⟩
      rintro x ⟨z, rfl⟩
      exact hinside ⟨(z, s), ⟨mem_univ _, abs_le.mp hs⟩, rfl⟩
  obtain ⟨K, m, origin, Θ, charts, collar, hWK, hK, hKconn, hKreg, hm, horigin,
    hfrontW, hzero, hends, hdisjoint, hfrontK, hcover, hcharts, hcollar⟩ :=
    hproduce δ hδη U g W hW hreg ι point neck level hlevel hpair hfront A hlowA hlowne
      hmodels hscalar
  refine ⟨K, m, origin, Θ, charts, collar, hWK, hK, hKconn, hKreg, hm, horigin,
    hfrontW, hzero, hlowA.trans (interior_mono hWK),
    hprotected.trans (interior_mono hWK), ?_, hdisjoint, hfrontK, hcover, hcharts, ?_⟩
  · intro i
    obtain ⟨hsm, hinj, hproper, hembed, hinter, hdiverge, _⟩ := hends i
    refine ⟨hsm, hinj, hproper, hembed, hinter, hdiverge, ?_, ?_, ?_⟩
    · intro z t ht
      apply lt_of_not_ge
      intro hs
      have hi : Θ i (z, t) ∈ interior K := interior_mono hWK (hlowA hs)
      have hb : Θ i (z, t) ∈ range (fun z => Θ i (z, 0)) := by
        rw [← hinter]
        exact ⟨⟨(z, t), ⟨mem_univ _, ht⟩, rfl⟩, interior_subset hi⟩
      have hf : Θ i (z, t) ∈ frontier K := by
        rw [hfrontK]
        exact mem_iUnion.mpr ⟨i, hb⟩
      exact hf.2 hi
    · intro z
      apply hupper
      apply hW.isClosed.frontier_subset
      apply hfrontW
      rw [hfrontK]
      exact mem_iUnion.mpr ⟨i, mem_range_self z⟩
    · exact (hcollar i).2.2.2.2.2 ε hδε
  · intro i
    obtain ⟨hr, hside, hnegative, hpositive, _, _⟩ := hcollar i
    exact ⟨hr, hside, hnegative, hpositive⟩

end DifferentialGeometry.RicciFlow.Surgery.Contract.OneStepIncoming
end
end TerminalComponentEndsSource

section HornPointSliceGeometrySource

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

private theorem false_of_inv_sqrt_quarter_bound {R C a : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (ha : 0 ≤ a)
    (h : (Real.sqrt (R / (4 * (1 + C * a) ^ 2)))⁻¹ - (Real.sqrt R)⁻¹ ≤
      C / 2 * (a / Real.sqrt R)) : False := by
  have hCa : 0 ≤ C * a := mul_nonneg hC ha
  have hsR : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  have hsq : Real.sqrt (R / (4 * (1 + C * a) ^ 2)) = Real.sqrt R / (2 * (1 + C * a)) := by
    rw [Real.sqrt_div hR.le, show (4 * (1 + C * a) ^ 2) = (2 * (1 + C * a)) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  rw [hsq, inv_div] at h
  have h2 : (2 * (1 + C * a) / Real.sqrt R - (Real.sqrt R)⁻¹) * Real.sqrt R ≤
      C / 2 * (a / Real.sqrt R) * Real.sqrt R := mul_le_mul_of_nonneg_right h hsR.le
  rw [sub_mul, div_mul_cancel₀ _ hsR.ne', inv_mul_cancel₀ hsR.ne', mul_assoc,
    div_mul_cancel₀ _ hsR.ne'] at h2
  nlinarith

namespace OrientedThreeStage.IncomingSlab

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.quarter_scalar_le_on_closedBall_of_gradientBoundBefore {Cgrad : ℝ≥0} {q ρ τ : ℝ}
    (hgrad : G.GradientBoundBefore Cgrad q s) (hτ : τ ∈ Ioo a s) (hq0 : 0 < q) (hρ : 0 ≤ ρ)
    (x : P.Carrier) (hq : q < G.flow.scalar τ x / (4 * (1 + Cgrad * ρ) ^ 2)) :
    ∀ w ∈ riemannianClosedBallOf (G.flow.metric τ) x
      (ρ / Real.sqrt (G.flow.scalar τ x)),
      G.flow.scalar τ x / (4 * (1 + Cgrad * ρ) ^ 2) ≤ G.flow.scalar τ w := by
  intro w hw
  have hCρ : 0 ≤ (Cgrad : ℝ) * ρ := mul_nonneg Cgrad.coe_nonneg hρ
  have hpos : 0 < G.flow.scalar τ x / (4 * (1 + Cgrad * ρ) ^ 2) := hq0.trans hq
  have hR : 0 < G.flow.scalar τ x := by
    by_contra hneg
    have : G.flow.scalar τ x / (4 * (1 + Cgrad * ρ) ^ 2) ≤ 0 :=
      div_nonpos_iff.mpr (Or.inr ⟨not_lt.mp hneg, by positivity⟩)
    linarith
  by_contra hlt
  have hkey :=
    DifferentialGeometry.inv_sqrt_sub_inv_sqrt_le_of_gradient_bound
      (g := G.flow.metric τ) (f := G.flow.scalar τ)
      ((scalarSmoothOfSolution G.flow τ).of_le (by simp))
      Cgrad.coe_nonneg hq (fun z hz v => hgrad z τ hτ hz v)
      (div_le_self hR.le (by nlinarith)) (not_le.mp hlt).le (by positivity) hw
  exact false_of_inv_sqrt_quarter_bound hR Cgrad.coe_nonneg hρ hkey

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.TerminalLimitMetric.quarter_scalar_le_on_ball_of_gradientBoundBefore
    (L : G.TerminalLimitMetric) {Cgrad : ℝ≥0} {q ρ : ℝ} (hgrad : G.GradientBoundBefore Cgrad q s)
    (hq0 : 0 < q) (hρ : 0 ≤ ρ) (x : G.terminalRegularOpen)
    (hq : q < metricScalarAt L.metric x / (4 * (1 + Cgrad * ρ) ^ 2)) :
    ∀ w : G.terminalRegularOpen,
      riemannianEDistOf L.metric x w <
        ENNReal.ofReal (ρ / Real.sqrt (metricScalarAt L.metric x)) →
      metricScalarAt L.metric x / (4 * (1 + Cgrad * ρ) ^ 2) ≤ metricScalarAt L.metric w := by
  intro w hw
  have hCρ : 0 ≤ (Cgrad : ℝ) * ρ := mul_nonneg Cgrad.coe_nonneg hρ
  have hpos : 0 < metricScalarAt L.metric x / (4 * (1 + Cgrad * ρ) ^ 2) := hq0.trans hq
  have hR : 0 < metricScalarAt L.metric x := by
    by_contra hneg
    have : metricScalarAt L.metric x / (4 * (1 + Cgrad * ρ) ^ 2) ≤ 0 :=
      div_nonpos_iff.mpr (Or.inr ⟨not_lt.mp hneg, by positivity⟩)
    linarith
  by_contra hlt
  have hkey := L.inv_sqrt_sub_inv_sqrt_scalar_le_of_gradientBoundBefore hgrad hq
    (div_lt_self hR (by nlinarith)) (not_le.mp hlt) hw
  exact false_of_inv_sqrt_quarter_bound hR Cgrad.coe_nonneg hρ hkey

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.TerminalLimitMetric.scalar_le_on_slice_ball_of_image_closedBall
    (L : G.TerminalLimitMetric) (x : G.terminalRegularOpen) {r Q η τ : ℝ} (hr : 0 < r)
    (hL : ∀ w : G.terminalRegularOpen,
      riemannianEDistOf L.metric x w < ENNReal.ofReal (2 * r) → metricScalarAt L.metric w ≤ Q)
    (hsub : riemannianBallOf (G.flow.metric τ) x.val (16 * r / 17) ⊆
      Subtype.val '' riemannianClosedBallOf L.metric x r)
    (hclose : ∀ w ∈ riemannianClosedBallOf L.metric x r,
      |metricScalarAt (G.flow.metric τ) w.val - metricScalarAt L.metric w| < η) :
    ∀ z ∈ riemannianBallOf (G.flow.metric τ) x.val (16 * r / 17),
      G.flow.scalar τ z ≤ Q + η := by
  intro z hz
  obtain ⟨w, hw, rfl⟩ := hsub hz
  have h1 := abs_lt.mp (hclose w hw)
  have h2 := hL w (lt_of_le_of_lt hw ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    (by linarith)))
  change metricScalarAt (G.flow.metric τ) w.val ≤ Q + η
  linarith [h1.2]

end OrientedThreeStage.IncomingSlab

namespace TerminalCorePresentation

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Contract.TerminalCorePresentation.riemannianBallOf_subset_hornHalfRange {D : Contract.OneStepIncoming.{u}} {ε Λ : ℝ}
    (P : Contract.TerminalCorePresentation D ε Λ) {c : ConnectedComponents D.slab.terminalRegularOpen}
    (hc : c ∈ P.component) {e : P.hornIndex c} {x : D.slab.terminalRegularOpen}
    (hx : x ∈ P.hornHalfRange c e) {r : ℝ} (hr : 0 < r)
    (hscal : ∀ y ∈ riemannianBallOf D.terminal.metric x r,
      Λ * (P.coreRadius ^ 2)⁻¹ < metricScalarAt D.terminal.metric y) :
    riemannianBallOf D.terminal.metric x r ⊆ P.hornHalfRange c e :=
  P.subset_hornHalfRange_of_isPreconnected_of_scalar_gt hc hx
    (IsPathConnected.isConnected
      (DifferentialGeometry.isPathConnected_riemannianBallOf D.terminal.metric x hr)).isPreconnected
    (by
      change riemannianEDistOf _ x x < _
      rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.mpr hr) hscal

end TerminalCorePresentation

end DifferentialGeometry.RicciFlow.Surgery.Topology

end
end HornPointSliceGeometrySource

