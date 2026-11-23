module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalScalarSublevel
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.TerminalCoreTruncation
public import DifferentialGeometry.Geometry.Neck.StaticCap
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ChartTailHornBridge
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Embedding
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingComposition
public import DifferentialGeometry.Topology.Connected.FiniteCover
public import DifferentialGeometry.Topology.Homotopy.LoopModel
public import Batteries.Tactic.OpenPrivate
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.CutoffRecordConcatenation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.PresentedStaticCapRadialCoordinates
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.CutoffRecordConcatenation

@[expose] public section

section TerminalScalarBallSource

noncomputable section

open DifferentialGeometry.CheegerGromovCompactness

open Filter Set Bundle Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood (CanonicalWitness)
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

universe u

variable {P : OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}

theorem TerminalLimitMetric.eventually_riemannianEDistOf_lt
    (L : G.TerminalLimitMetric) (x y : G.terminalRegularOpen) {R : ℝ}
    (hxy : riemannianEDistOf L.metric x y < ENNReal.ofReal R) :
    ∀ᶠ t in 𝓝[<] s, riemannianEDistOf (G.flow.base.metric t)
      (x : P.Carrier) (y : P.Carrier) < ENNReal.ofReal R := by
  have hupper : ∀ K : Set G.terminalRegularOpen, IsCompact K → ∀ B : ℝ, 1 < B →
      ∀ᶠ t in 𝓝[<] s, ∀ z ∈ K, ∀ v : TangentSpace ThreeModel z,
        ((G.flow.base.metric t).restrictOpen G.terminalRegularOpen).inner z v v ≤
          B ^ 2 * L.metric.inner z v v := by
    intro K hK B hB
    obtain ⟨d, hd, hb⟩ := L.converges K hK 0 (B ^ 2 - 1) (by nlinarith)
    filter_upwards [Ioo_mem_nhdsLT hd.2] with t ht
    intro z hz v
    have hbound := (Geometry.Metric.inner_bounds_of_metricDerivNorm_le L.metric
      ((G.flow.base.metric t).restrictOpen G.terminalRegularOpen) z (hb t ht z hz).le v).2
    convert hbound using 1; ring
  have h := Geometry.Riemannian.eventually_riemannianEDistOf_lt_of_compact_metric_upper
    L.metric (fun t => (G.flow.base.metric t).restrictOpen G.terminalRegularOpen)
    hupper x y hxy
  filter_upwards [h] with t ht
  exact (riemannianEDistOf_le_restrictOpen (G.flow.base.metric t)
    G.terminalRegularOpen x y).trans_lt ht

theorem TerminalLimitMetric.scalar_le_on_small_ball_of_gradient_bound_on_time_window
    {P : OrientedThreeStage.{u}} {a s c : ℝ} {G : P.IncomingSlab a s}
    (L : G.TerminalLimitMetric) {q Q : ℝ} (C : ℝ≥0)
    (hQ : 0 < Q) (hqQ : q ≤ Q) (hcs : c < s)
    (hgradient : ∀ x : P.Carrier, ∀ t ∈ Ioo a s, c ≤ t → q < G.flow.scalar t x →
      ∀ v : TangentSpace ThreeModel x,
        |scalarDifferential G.flow t x v| ≤ C * G.flow.scalar t x *
          Real.sqrt (G.flow.scalar t x) * Real.sqrt ((G.flow.base.metric t).inner x v v))
    (x : G.terminalRegularOpen) (hx : metricScalarAt L.metric x ≤ Q)
    (y : G.terminalRegularOpen)
    (hy : y ∈ riemannianClosedBallOf L.metric x
      (localPropagationRadius C / (2 * Real.sqrt (2 * Q)))) :
    metricScalarAt L.metric y ≤ 6 * Q := by
  have hdouble (z : ℝ) (hz : 0 ≤ z) : z ≤ 2 * z := by
    simpa only [two_mul] using (le_add_of_nonneg_right hz : z ≤ z + z)
  have htwoQ : 0 < 2 * Q := by positivity
  have hrad : 0 < localPropagationRadius C / Real.sqrt (2 * Q) :=
    div_pos (localPropagationRadius_pos C.coe_nonneg) (Real.sqrt_pos.mpr htwoQ)
  have hdist : riemannianEDistOf L.metric x y <
      ENNReal.ofReal (localPropagationRadius C / Real.sqrt (2 * Q)) := by
    apply hy.trans_lt
    apply (ENNReal.ofReal_lt_ofReal_iff hrad).mpr
    have heq : localPropagationRadius C / (2 * Real.sqrt (2 * Q)) =
        (localPropagationRadius C / Real.sqrt (2 * Q)) / 2 := by
      rw [div_div, mul_comm (Real.sqrt (2 * Q)) 2]
    rw [heq]
    exact half_lt_self hrad
  have hbase : ∀ᶠ t in 𝓝[<] s, G.flow.scalar t x.val < 2 * Q :=
    (L.tendsto_metricScalarAt x).eventually_lt_const (by linarith only [hx, hQ])
  apply le_of_tendsto (L.tendsto_metricScalarAt y)
  filter_upwards [Ioo_mem_nhdsLT G.lt, Ioo_mem_nhdsLT hcs, hbase, L.eventually_riemannianEDistOf_lt x y hdist] with t ht hct hb hd
  have hgrad (w : P.Carrier) (hw : 2 * (2 * Q) ≤ G.flow.scalar t w)
      (v : TangentSpace ThreeModel w) :
      |scalarDifferential G.flow t w v| ≤
        2 * C * (G.flow.scalar t w * Real.sqrt (G.flow.scalar t w)) *
          Real.sqrt ((G.flow.base.metric t).inner w v v) := by
    have hhigh : q < G.flow.scalar t w := by linarith only [hQ, hqQ, hw]
    have hpos : 0 ≤ G.flow.scalar t w := by linarith only [hQ, hw]
    have hbound := hgradient w t ht hct.1.le hhigh v
    have hterm : 0 ≤ (C : ℝ) * G.flow.scalar t w * Real.sqrt (G.flow.scalar t w) *
        Real.sqrt ((G.flow.base.metric t).inner w v v) :=
      mul_nonneg (mul_nonneg (mul_nonneg C.coe_nonneg hpos) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)
    simpa only [mul_assoc] using hbound.trans (hdouble _ hterm)
  have hh := scalar_le_on_ball_of_gradient_bound G.flow C.coe_nonneg htwoQ hgrad hb.le hd.le
  change G.flow.scalar t y.val ≤ 6 * Q
  simpa only [show (3 : ℝ) * (2 * Q) = 6 * Q by ring] using hh

theorem TerminalLimitMetric.isCompact_small_ball_of_gradient_bound_on_time_window
    {P : OrientedThreeStage.{u}} {a s c : ℝ} {G : P.IncomingSlab a s}
    (L : G.TerminalLimitMetric) {q Q : ℝ} (C : ℝ≥0)
    (hQ : 0 < Q) (hqQ : q ≤ Q) (hcs : c < s)
    (hgradient : ∀ x : P.Carrier, ∀ t ∈ Ioo a s, c ≤ t → q < G.flow.scalar t x →
      ∀ v : TangentSpace ThreeModel x,
        |scalarDifferential G.flow t x v| ≤ C * G.flow.scalar t x *
          Real.sqrt (G.flow.scalar t x) * Real.sqrt ((G.flow.base.metric t).inner x v v))
    (x : G.terminalRegularOpen) (hx : metricScalarAt L.metric x ≤ Q) :
    IsCompact (riemannianClosedBallOf L.metric x
      (localPropagationRadius C / (2 * Real.sqrt (2 * Q)))) := by
  apply (L.isCompact_scalar_sublevel (6 * Q)).of_isClosed_subset
  · exact isClosed_le (by
      unfold riemannianEDistOf
      exact DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist L.metric x)
      continuous_const
  · exact fun y hy => L.scalar_le_on_small_ball_of_gradient_bound_on_time_window C hQ hqQ hcs
      hgradient x hx y hy

theorem TerminalLimitMetric.scalar_le_on_small_ball_of_gradient_bound
    {P : OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}
    (L : G.TerminalLimitMetric) {q Q : ℝ} (C : ℝ≥0)
    (hQ : 0 < Q) (hqQ : q ≤ Q)
    (hgradient : ∀ x : P.Carrier, ∀ t ∈ Ioo a s, q < G.flow.scalar t x →
      ∀ v : TangentSpace ThreeModel x,
        |scalarDifferential G.flow t x v| ≤ C * G.flow.scalar t x *
          Real.sqrt (G.flow.scalar t x) * Real.sqrt ((G.flow.base.metric t).inner x v v))
    (x : G.terminalRegularOpen) (hx : metricScalarAt L.metric x ≤ Q)
    (y : G.terminalRegularOpen)
    (hy : y ∈ riemannianClosedBallOf L.metric x
      (localPropagationRadius C / (2 * Real.sqrt (2 * Q)))) :
    metricScalarAt L.metric y ≤ 6 * Q := by
  exact L.scalar_le_on_small_ball_of_gradient_bound_on_time_window C hQ hqQ G.lt
    (fun x t ht _ => hgradient x t ht) x hx y hy

theorem TerminalLimitMetric.isCompact_small_ball_of_scalar_derivative_bounds
    {P : OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}
    (L : G.TerminalLimitMetric) {q Q : ℝ} (C D : ℝ≥0)
    (hQ : 0 < Q) (hqQ : q ≤ Q)
    (hgradient : ∀ x : P.Carrier, ∀ t ∈ Ioo a s, q < G.flow.scalar t x →
      ∀ v : TangentSpace ThreeModel x,
        |scalarDifferential G.flow t x v| ≤ C * G.flow.scalar t x *
          Real.sqrt (G.flow.scalar t x) * Real.sqrt ((G.flow.base.metric t).inner x v v))
    (htime : ∀ x : P.Carrier, ∀ t ∈ Ioo a s, q < G.flow.scalar t x →
      |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| ≤ D * G.flow.scalar t x ^ 2)
    (x : G.terminalRegularOpen) (hx : metricScalarAt L.metric x ≤ Q) :
    IsCompact (riemannianClosedBallOf L.metric x
      (localPropagationRadius C / (2 * Real.sqrt (2 * Q)))) := by
  have hderiv : ∀ y : P.Carrier, ∀ t ∈ Ioo a s, Q < G.flow.scalar t y →
      |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤ D * G.flow.scalar t y ^ 2 := by
    intro y t ht hy
    exact htime y t ht (hqQ.trans_lt hy)
  obtain ⟨Phi, hPhi, hpinch⟩ :=
    Perelman.exists_admissiblePinchingFunction_phiAlmostNonnegative_closedOpen
      G.lt G.flow G.equation (by simp [ThreeSpace])
  apply (L.isCompact_scalar_sublevel_of_time_derivative_bound
    hQ hderiv hPhi hpinch (6 * Q)).of_isClosed_subset
  · exact isClosed_le (by
      unfold riemannianEDistOf
      exact DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist L.metric x)
      continuous_const
  · exact fun y hy => L.scalar_le_on_small_ball_of_gradient_bound C hQ hqQ hgradient x hx y hy

theorem TerminalLimitMetric.scalar_le_on_small_ball_of_canonical
    {P : OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}
    (L : G.TerminalLimitMetric) {eps C1 q Q : ℝ} (C : ℝ≥0)
    (hQ : 0 < Q) (hqQ : q ≤ Q)
    (hcanonical : ∀ x : P.Carrier, ∀ t ∈ Ioo a s, q < G.flow.scalar t x →
      Nonempty (CanonicalWitness G.flow eps C1 C x t))
    (x : G.terminalRegularOpen) (hx : metricScalarAt L.metric x ≤ Q)
    (y : G.terminalRegularOpen)
    (hy : y ∈ riemannianClosedBallOf L.metric x
      (localPropagationRadius C / (2 * Real.sqrt (2 * Q)))) :
    metricScalarAt L.metric y ≤ 6 * Q := by
  exact L.scalar_le_on_small_ball_of_gradient_bound C hQ hqQ
    (fun z t ht hz v => (hcanonical z t ht hz).some.gradient v) x hx y hy

theorem TerminalLimitMetric.isCompact_small_ball_of_canonical
    {P : OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}
    (L : G.TerminalLimitMetric) {eps C1 q Q : ℝ} (C : ℝ≥0)
    (hQ : 0 < Q) (hqQ : q ≤ Q)
    (hcanonical : ∀ x : P.Carrier, ∀ t ∈ Ioo a s, q < G.flow.scalar t x →
      Nonempty (CanonicalWitness G.flow eps C1 C x t))
    (x : G.terminalRegularOpen) (hx : metricScalarAt L.metric x ≤ Q) :
    IsCompact (riemannianClosedBallOf L.metric x
      (localPropagationRadius C / (2 * Real.sqrt (2 * Q)))) := by
  exact L.isCompact_small_ball_of_scalar_derivative_bounds C C hQ hqQ
    (fun z t ht hz v => (hcanonical z t ht hz).some.gradient v)
    (fun z t ht hz => (hcanonical z t ht hz).some.time_derivative) x hx

end DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab
end
end TerminalScalarBallSource

section HornNeckCoordinatesSource

set_option autoImplicit false
noncomputable section

open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace TerminalCorePresentation

variable {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ)

theorem exists_scalar_upper_core
    (c : ConnectedComponents D.slab.terminalRegularOpen) (hc : c ∈ P.component) :
    ∃ C : ℝ, ∀ x ∈ P.core c, metricScalarAt D.terminal.metric x ≤ C := by
  obtain ⟨C, hC⟩ := (P.core_isCompact c hc).bddAbove_image
    (metricScalar_smooth D.terminal.metric).continuous.continuousOn
  exact ⟨C, fun x hx => hC (mem_image_of_mem _ hx)⟩

theorem neckCentralDomain_subset_horn_of_scalar_high
    (c : ConnectedComponents D.slab.terminalRegularOpen) (hc : c ∈ P.component)
    (e : P.hornIndex c) {δ : ℝ} {k : ℕ}
    (N : NormalizedNeck D.terminal.metric δ k)
    (hk : 2 ≤ k) (hδ : δ ≤ 1 / 2)
    (hcenter : N.center ∈ hornHalfRange P c e)
    (C : ℝ) (hC : ∀ x ∈ P.core c, metricScalarAt D.terminal.metric x ≤ C)
    (hhigh : C < (1 - 4323 * δ) * N.scale) :
    N.chart '' neckCentralDomain δ ⊆ hornHalfRange P c e := by
  let z : neckBuffer δ := ⟨(N.sphereMark, 0), by
    change -δ⁻¹ - 1 < 0 ∧ 0 < δ⁻¹ + 1
    constructor <;> linarith [inv_pos.mpr N.delta_pos]⟩
  have hz : z ∈ neckCentralDomain δ := by
    change -δ⁻¹ < 0 ∧ 0 < δ⁻¹
    constructor <;> linarith [inv_pos.mpr N.delta_pos]
  have hmark : N.chart z = N.center := N.marked
  let S := N.chart '' neckCentralDomain δ
  have hS : IsPreconnected S :=
    (DifferentialGeometry.Geometry.Neck.isPreconnected_neckCentralDomain δ).image _
      N.chart.continuous.continuousOn
  have hne : S.Nonempty := ⟨N.chart z, ⟨z, hz, rfl⟩⟩
  have hcenterS : N.center ∈ S := hmark ▸ mem_image_of_mem N.chart hz
  have hcenterc : ConnectedComponents.mk N.center = c := by
    have hmem : N.center ∈ P.core c ∪ ⋃ e, hornHalfRange P c e :=
      Or.inr (mem_iUnion.mpr ⟨e, hcenter⟩)
    change N.center ∈ P.core c ∪ ⋃ e, range (fun p : HalfNeckCylinder => P.horn c e p.val) at hmem
    rw [← P.horn_covers_component c hc] at hmem
    exact hmem
  have hcomp : ∀ y ∈ S, ConnectedComponents.mk y = c := by
    intro y hy
    exact (ConnectedComponents.coe_eq_coe'.mpr
      (hS.subset_connectedComponent hcenterS hy)).trans hcenterc
  have hcore : ∀ y ∈ S, y ∉ P.core c := by
    rintro y ⟨q, hq, rfl⟩ hy
    have hratio := (abs_le.mp (N.abs_scalar_ratio_sub_one_le hk hδ q ⟨hq.1.le, hq.2.le⟩)).1
    have hlower : (1 - 4323 * δ) * N.scale ≤ metricScalarAt D.terminal.metric (N.chart q) :=
      (le_div_iff₀ N.scale_pos).mp (by linarith)
    exact (not_lt_of_ge (hlower.trans (hC _ hy))) hhigh
  let X := S
  let F : P.hornIndex c → Set X := fun e' =>
    {x : X | x.1 ∈ Set.range fun p : HalfNeckCylinder => P.horn c e' p.1}
  let C : Set X := (⋃ e', F e')ᶜ
  let _ : PreconnectedSpace X := Subtype.preconnectedSpace hS
  let _ : Nonempty X := ⟨⟨Classical.choose hne, Classical.choose_spec hne⟩⟩
  have hFclosed : ∀ e', IsClosed (F e') := by
    intro e'
    change IsClosed (Subtype.val ⁻¹' Set.range fun p : HalfNeckCylinder => P.horn c e' p.1)
    exact (P.horn_proper c e').isClosed_range.preimage continuous_subtype_val
  have hFdisj : Pairwise fun e' e'' => Disjoint (F e') (F e'') := by
    intro e' e'' he'
    rw [Set.disjoint_left]
    rintro x hx hx'
    exact (P.horn_range_disjoint c e' e'' he').le_bot ⟨hx, hx'⟩
  have hcover : (⋃ e', F e') = Cᶜ := by ext x; simp [C]
  have hSC : (univ : Set X) ⊆ Cᶜ := by
    intro x _
    rw [← hcover]
    have hmk : ConnectedComponents.mk x.1 = c := hcomp x.1 x.2
    have hy : x.1 ∈ ({y : ↥D.slab.terminalRegularOpen | ConnectedComponents.mk y = c} : Set _) :=
      hmk
    rw [P.horn_covers_component c hc] at hy
    rcases hy with hcore' | hhorn
    · exact absurd hcore' (hcore x.1 x.2)
    · obtain ⟨e₀, he₀⟩ := mem_iUnion.mp hhorn
      exact mem_iUnion.mpr ⟨e₀, he₀⟩
  let _ : Finite (P.hornIndex c) := P.hornIndex_finite c
  let _ : Nonempty (P.hornIndex c) := ⟨e⟩
  obtain ⟨e', he'⟩ :=
    DifferentialGeometry.Topology.IsPreconnected.subset_of_finite_disjoint_closed_cover
      hFclosed hFdisj hcover isPreconnected_univ ⟨⟨Classical.choose hne, Classical.choose_spec hne⟩,
        mem_univ _⟩ hSC
  have hee : S ⊆ hornHalfRange P c e' := by
    intro y hy
    exact he' (mem_univ ⟨y, hy⟩)
  have heq : e' = e := P.hornHalfRange_unique (hee hcenterS) hcenter
  exact heq ▸ hee

end TerminalCorePresentation

end DifferentialGeometry.RicciFlow.Surgery.Topology

end

set_option autoImplicit false
noncomputable section

open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

def positiveHornDomain : Opens NeckCylinder :=
  ⟨univ ×ˢ Ioi (0 : ℝ), isOpen_univ.prod isOpen_Ioi⟩

def neckCentralOpen (δ : ℝ) : Opens NeckCylinder :=
  ⟨univ ×ˢ Ioo (-δ⁻¹) δ⁻¹, isOpen_univ.prod isOpen_Ioo⟩

theorem neckCentralOpen_le_buffer (δ : ℝ) : neckCentralOpen δ ≤ neckBuffer δ := by
  rintro x ⟨_, hx⟩
  change -δ⁻¹ - 1 < x.2 ∧ x.2 < δ⁻¹ + 1
  constructor <;> linarith [hx.1, hx.2]

namespace TerminalCorePresentation

variable {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ)

def positiveHornMap (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c) :
    positiveHornDomain → D.slab.terminalRegularOpen := fun q => P.horn c e q.val

theorem positiveHornMap_local (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c) :
    IsLocalDiffeomorph NeckCylinderModel ThreeModel ∞ (P.positiveHornMap c e) :=
  isLocalDiffeomorph_of_injective_mfderiv _ (P.horn_interior_embedding c e).contMDiff
    (fun q => injective_mfderiv_of_isImmersionAt _ _ _ q
      ((P.horn_interior_embedding c e).isImmersion.isImmersionAt q)) (by simp [ThreeSpace])

def positiveHornDiffeomorph (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c) :
    positiveHornDomain ≃ₘ⟮NeckCylinderModel, ThreeModel⟯ (P.positiveHornMap_local c e).image :=
  diffeomorphOntoImage (P.positiveHornMap c e) (P.positiveHornMap_local c e)
    (P.horn_interior_embedding c e).isEmbedding.injective

theorem neckCentralOpen_mem_positiveHorn_image
    (c : ConnectedComponents D.slab.terminalRegularOpen) (hc : c ∈ P.component)
    (e : P.hornIndex c) {δ : ℝ} {k : ℕ}
    (N : NormalizedNeck D.terminal.metric δ k)
    (hk : 2 ≤ k) (hδ : δ ≤ 1 / 2) (hcenter : N.center ∈ hornHalfRange P c e)
    (C : ℝ) (hC : ∀ x ∈ P.core c, metricScalarAt D.terminal.metric x ≤ C)
    (hhigh : C < (1 - 4323 * δ) * N.scale) (q : neckCentralOpen δ) :
    N.chart (Opens.inclusion (neckCentralOpen_le_buffer δ) q) ∈ (P.positiveHornMap_local c e).image := by
  let z := Opens.inclusion (neckCentralOpen_le_buffer δ) q
  have hz : z ∈ neckCentralDomain δ := q.property.2
  have hmem := P.neckCentralDomain_subset_horn_of_scalar_high c hc e N hk hδ hcenter C hC hhigh
    (mem_image_of_mem N.chart hz)
  obtain ⟨p, hp⟩ := hmem
  have hcore : N.chart z ∉ P.core c := by
    intro hcore
    have hratio := (abs_le.mp (N.abs_scalar_ratio_sub_one_le hk hδ z ⟨hz.1.le, hz.2.le⟩)).1
    have hlower : (1 - 4323 * δ) * N.scale ≤ metricScalarAt D.terminal.metric (N.chart z) :=
      (le_div_iff₀ N.scale_pos).mp (by linarith)
    exact (not_lt_of_ge (hlower.trans (hC _ hcore))) hhigh
  have hpos : 0 < p.val.2 := by
    by_contra hn
    have hzero : p.val.2 = 0 := le_antisymm (le_of_not_gt hn) p.property
    have hp0 : P.horn c e p.val ∈ P.core c := by
      convert P.horn_base_mem_core c e p.val.1 using 1
      exact congrArg (P.horn c e) (Prod.ext rfl hzero)
    exact hcore (hp ▸ hp0)
  exact ⟨⟨p.val, mem_univ _, hpos⟩, hp⟩

theorem exists_neck_coordinates_in_horn
    (c : ConnectedComponents D.slab.terminalRegularOpen) (hc : c ∈ P.component)
    (e : P.hornIndex c) {δ : ℝ} {k : ℕ}
    (N : NormalizedNeck D.terminal.metric δ k)
    (hk : 2 ≤ k) (hδ : δ ≤ 1 / 2) (hcenter : N.center ∈ hornHalfRange P c e)
    (C : ℝ) (hC : ∀ x ∈ P.core c, metricScalarAt D.terminal.metric x ≤ C)
    (hhigh : C < (1 - 4323 * δ) * N.scale) :
    ∃ Θ : neckCentralOpen δ → positiveHornDomain,
      IsSmoothEmbedding NeckCylinderModel NeckCylinderModel ∞ Θ ∧
      ∀ q : neckCentralOpen δ,
        P.horn c e (Θ q).val = N.chart (Opens.inclusion (neckCentralOpen_le_buffer δ) q) := by
  let F : neckCentralOpen δ → (P.positiveHornMap_local c e).image :=
    fun q => ⟨N.chart (Opens.inclusion (neckCentralOpen_le_buffer δ) q),
      P.neckCentralOpen_mem_positiveHorn_image c hc e N hk hδ hcenter C hC hhigh q⟩
  let Θ := (P.positiveHornDiffeomorph c e).symm ∘ F
  have hinc : IsSmoothEmbedding NeckCylinderModel NeckCylinderModel ∞
      (Opens.inclusion (neckCentralOpen_le_buffer δ)) := by
    apply isSmoothEmbedding_intoOpen NeckCylinderModel NeckCylinderModel (neckBuffer δ)
    exact IsSmoothEmbedding.of_opens (I := NeckCylinderModel) (neckCentralOpen δ)
  have hcomp : IsSmoothEmbedding NeckCylinderModel ThreeModel ∞
      ((N.chart : neckBuffer δ → D.slab.terminalRegularOpen) ∘ Opens.inclusion (neckCentralOpen_le_buffer δ)) :=
    IsSmoothEmbedding.comp N.chart_smooth hinc (by simp)
  have hF : IsSmoothEmbedding NeckCylinderModel ThreeModel ∞ F :=
    isSmoothEmbedding_intoOpen NeckCylinderModel ThreeModel _ F hcomp
  have hΘ : IsSmoothEmbedding NeckCylinderModel NeckCylinderModel ∞ Θ :=
    IsSmoothEmbedding.comp (Topology.Manifold.diffeomorph_isSmoothEmbedding (P.positiveHornDiffeomorph c e).symm) hF (by simp)
  refine ⟨Θ, hΘ, ?_⟩
  intro q
  exact Equiv.apply_ofInjective_symm (P.horn_interior_embedding c e).isEmbedding.injective (F q)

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

theorem exists_scale_threshold_neck_coordinates_beyond_depth
    (c : ConnectedComponents D.slab.terminalRegularOpen) (hc : c ∈ P.component)
    (e : P.hornIndex c) (r : ℝ) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ {δ : ℝ} {k : ℕ}
      (N : NormalizedNeck D.terminal.metric δ k),
      2 ≤ k → δ ≤ 1 / 8646 → N.center ∈ hornHalfRange P c e → Q < N.scale →
      ∃ Θ : neckCentralOpen δ → positiveHornDomain,
        IsSmoothEmbedding NeckCylinderModel NeckCylinderModel ∞ Θ ∧
        (∀ q : neckCentralOpen δ,
          P.horn c e (Θ q).val = N.chart (Opens.inclusion (neckCentralOpen_le_buffer δ) q)) ∧
        ∀ q : neckCentralOpen δ, r < (Θ q).val.2 := by
  let K := P.truncatedCore c (fun _ => max r 0)
  obtain ⟨C, hC⟩ := (P.truncatedCore_isCompact c hc (fun _ => max r 0)).bddAbove_image
    (metricScalar_smooth D.terminal.metric).continuous.continuousOn
  let Q := 2 * (max C 0 + 1)
  refine ⟨Q, by dsimp only [Q]; positivity, ?_⟩
  intro δ k N hk hδ hcenter hscale
  have hδhalf : δ ≤ 1 / 2 := hδ.trans (by norm_num)
  have hfactor : (1 / 2 : ℝ) ≤ 1 - 4323 * δ := by linarith
  have hhigh : C < (1 - 4323 * δ) * N.scale := by
    have hC0 : C ≤ max C 0 := le_max_left _ _
    have hmul := mul_le_mul_of_nonneg_right hfactor N.scale_pos.le
    change 2 * (max C 0 + 1) < N.scale at hscale
    linarith
  have hcore : ∀ x ∈ P.core c, metricScalarAt D.terminal.metric x ≤ C :=
    fun x hx => hC (mem_image_of_mem _ (Or.inl hx))
  obtain ⟨Θ, hΘ, heq⟩ := P.exists_neck_coordinates_in_horn c hc e N hk hδhalf hcenter C hcore hhigh
  refine ⟨Θ, hΘ, heq, ?_⟩
  intro q
  by_contra hnot
  have hqr : (Θ q).val.2 ≤ max r 0 := (le_of_not_gt hnot).trans (le_max_left _ _)
  have hxK : P.horn c e (Θ q).val ∈ K :=
    Or.inr (mem_iUnion.mpr ⟨e, (Θ q).val, ⟨mem_univ _, (Θ q).property.2.le, hqr⟩, rfl⟩)
  have hscalar : metricScalarAt D.terminal.metric
      (N.chart (Opens.inclusion (neckCentralOpen_le_buffer δ) q)) ≤ C := by
    rw [← heq q]
    exact hC (mem_image_of_mem _ hxK)
  have hratio := (abs_le.mp (N.abs_scalar_ratio_sub_one_le hk hδhalf
    (Opens.inclusion (neckCentralOpen_le_buffer δ) q) ⟨q.property.2.1.le, q.property.2.2.le⟩)).1
  have hlower : (1 - 4323 * δ) * N.scale ≤ metricScalarAt D.terminal.metric
      (N.chart (Opens.inclusion (neckCentralOpen_le_buffer δ) q)) :=
    (le_div_iff₀ N.scale_pos).mp (by linarith)
  exact (not_lt_of_ge (hlower.trans hscalar)) hhigh

end DifferentialGeometry.RicciFlow.Surgery.Topology.TerminalCorePresentation

end
end HornNeckCoordinatesSource

section RadialWindowTransportSource

open DifferentialGeometry.RicciFlow.Surgery (TerminalStaticPresentation TerminalStaticPresentation.ofPresented TerminalStaticPresentation.toPresented TerminalStaticPresentation.castOpen TerminalStaticPresentation.witness)
open DifferentialGeometry.RicciFlow.Surgery (metricCutCapEvent_heq_of_retainedCoreEvent_heq)

set_option autoImplicit false

noncomputable section

open Set Function Manifold DifferentialGeometry
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace MetricCutCapEvent.PresentedStaticCap

variable {P Q : OrientedThreeStage.{u}} {a s : ℝ} {E : MetricCutCapEvent P Q a s}
  {fixed : StaticCapScaffold} {D D' ε ε' : ℝ} {m m' : ℕ}
  {b : E.RetainedBoundaryIndex}

end MetricCutCapEvent.PresentedStaticCap

namespace GeometricCutoffRecord

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {p : CutoffParameters}
  {D ε : ℝ} {m : ℕ}

end GeometricCutoffRecord

theorem radial_of_record_static_heq {H : ObservedHistory.{u}} {i : Fin H.eventCount}
    {p p' : CutoffParameters} (R : GeometricCutoffRecord H i p) (R' : GeometricCutoffRecord H i p')
    (hf : p'.fixed = p.fixed) (hD : p'.modelRadius = p.modelRadius)
    (hm : p'.modelOrder = p.modelOrder) (hε : p'.modelAccuracy = p.modelAccuracy)
    (hS : HEq R'.static R.static) (h : ∀ b, (R.static b).witness.HasRadialCoordinates) :
    ∀ b, (R'.static b).witness.HasRadialCoordinates :=
  MetricCutCapEvent.PresentedStaticCap.hasRadialCoordinates_of_family_heq
    rfl rfl rfl rfl HEq.rfl hf hD hm hε R.static R'.static hS h

end DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.Surgery

open DifferentialGeometry.RicciFlow.Surgery.Topology

universe v

end DifferentialGeometry.RicciFlow.Surgery

end
end RadialWindowTransportSource
