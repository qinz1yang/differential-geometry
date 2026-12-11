module

public import DifferentialGeometry.Analysis.Integration.Measure.PullbackCross
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.NeckBandShift
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EventVolumeCap
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventSurvivorMap
public import DifferentialGeometry.Topology.Compactness.SigmaCompactOpen
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapSelectedManifolds

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory TopologicalSpace Manifold
open DifferentialGeometry DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal Topology

section EventVolumeTopologySource

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory TopologicalSpace Manifold
open DifferentialGeometry DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} (E : EventData.MetricCutCapEvent P Q a s)

def retainedPts : Set P.Carrier := Subtype.val '' E.transition.trace.retainedCore

def tubeClosure : Set P.Carrier := ⋃ α, Set.range (E.transition.trace.tubes.tube α)

theorem isClosed_tubeClosure : IsClosed (tubeClosure E) := by
  have : Finite E.transition.trace.tubes.Index := inferInstance
  exact isClosed_iUnion_of_finite fun α =>
    (isCompact_range (E.transition.trace.tubes.tube α).continuous).isClosed

theorem tubeClosure_compl_subset_core :
    (tubeClosure E)ᶜ ⊆ E.transition.trace.tubes.core := by
  intro p hp hpb
  apply hp
  simp only [mem_iUnion] at hpb
  obtain ⟨α, hα⟩ := hpb
  obtain ⟨z, _, rfl⟩ := hα
  exact mem_iUnion.mpr ⟨α, mem_range_self z⟩

theorem conn_retained {T : Set P.Carrier} (hT : IsPreconnected T)
    (hTc : T ⊆ E.transition.trace.tubes.core) {x y : P.Carrier} (hx : x ∈ T) (hy : y ∈ T)
    (hxr : x ∈ retainedPts E) : y ∈ retainedPts E := by
  have hpc : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp hT
  let g : T → Q.Carrier ⊕ E.discarded.Carrier := fun p =>
    E.transition.trace.presentation (E.transition.trace.capping.coreInclusion ⟨p.1, hTc p.2⟩)
  have hg : Continuous g :=
    E.transition.trace.presentation.continuous.comp
      (E.transition.trace.capping.coreInclusion.continuous.comp
        (continuous_subtype_val.subtype_mk _))
  have hrange : IsPreconnected (range g) := isPreconnected_range hg
  have hcases := hrange.subset_or_subset isOpen_range_inl isOpen_range_inr
    (Set.disjoint_left.mpr (by rintro _ ⟨a, rfl⟩ ⟨b, hb⟩; cases hb)) (by rw [Set.range_inl_union_range_inr]; exact subset_univ _)
  obtain ⟨xx, hxx, rfl⟩ := hxr
  obtain ⟨q, hq⟩ := hxx
  have hgx : g ⟨xx.1, hx⟩ = Sum.inl q := by
    simpa only [g] using hq
  have hleft : range g ⊆ range (Sum.inl : Q.Carrier → _) := by
    rcases hcases with h | h
    · exact h
    · exfalso
      obtain ⟨q', hq'⟩ := h (mem_range_self (⟨xx.1, hx⟩ : T))
      rw [hgx] at hq'
      cases hq'
  obtain ⟨q', hq'⟩ := hleft (mem_range_self (⟨y, hy⟩ : T))
  exact ⟨⟨y, hTc hy⟩, ⟨q', hq'.symm⟩, rfl⟩

def offTubeRetained : Set P.Carrier := (tubeClosure E)ᶜ ∩ retainedPts E

theorem isOpen_offTubeRetained [LocallyConnectedSpace P.Carrier] :
    IsOpen (offTubeRetained E) := by
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨hpU, hpR⟩
  have hU : (tubeClosure E)ᶜ ∈ 𝓝 p :=
    (isClosed_tubeClosure E).isOpen_compl.mem_nhds hpU
  obtain ⟨V, ⟨hVo, hpV, hVc⟩, hVU⟩ := (LocallyConnectedSpace.open_connected_basis p).mem_iff.mp hU
  refine Filter.mem_of_superset (hVo.mem_nhds hpV) fun y hy => ?_
  exact ⟨hVU hy, conn_retained E hVc.isPreconnected
    (hVU.trans (tubeClosure_compl_subset_core E)) hpV hy hpR⟩

theorem offTubeRetained_subset_old :
    offTubeRetained E ⊆ Subtype.val '' E.old := by
  rintro p ⟨hpU, xx, hxx, rfl⟩
  refine ⟨xx, E.old_contains_outside xx hxx fun α hα => hpU ?_, rfl⟩
  exact mem_iUnion.mpr ⟨α, hα.choose, by rw [hα.choose_spec.2]⟩

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem offTube_image [LocallyConnectedSpace P.Carrier] : ∃ T : Set Q.Carrier,
    riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel Q.Carrier E.outputMetric T ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel E.incoming.terminalRegularOpen E.terminal.metric
        {y | y.1 ∈ offTubeRetained E} ∧
    ∀ z : E.old, z.1.1 ∉ tubeClosure E → E.oldOutput z ∈ T := by
  let W : TopologicalSpace.Opens E.incoming.terminalRegularOpen :=
    ⟨{y | y.1 ∈ offTubeRetained E},
      (isOpen_offTubeRetained E).preimage continuous_subtype_val⟩
  have hzW : ∀ z : E.old, z.1.1 ∉ tubeClosure E → E.oldTerminal z ∈ W := by
    intro z hz
    change (E.oldTerminal z).1 ∈ offTubeRetained E
    rw [E.oldTerminal_eq]
    exact ⟨hz, z.1, E.old_retained z.2, rfl⟩
  by_cases hne : Nonempty W
  · obtain ⟨x₀⟩ := hne
    have hW : ∀ x ∈ W, x.val ∈ interior (Subtype.val '' E.old) := by
      intro x hx
      exact interior_maximal (offTubeRetained_subset_old E) (isOpen_offTubeRetained E) hx
    obtain ⟨F, hsource, _, hold, hmetric⟩ := E.exists_survivor_partialDiffeomorph W x₀ hW
    let F₁ : PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel E.incoming.terminalRegularOpen Q.Carrier 1 :=
      { F.toPartialEquiv with
        open_source := F.open_source
        open_target := F.open_target
        contMDiffOn_toFun := F.contMDiffOn_toFun.of_le (by norm_num)
        contMDiffOn_invFun := F.contMDiffOn_invFun.of_le (by norm_num) }
    let : MeasurableSpace E.incoming.terminalRegularOpen := borel _
    have : BorelSpace E.incoming.terminalRegularOpen := ⟨rfl⟩
    have hvol := Analysis.Integration.Measure.riemannianVolumeMeasure_image_of_partialIsometry E.terminal.metric E.outputMetric F₁
      (A := (W : Set E.incoming.terminalRegularOpen))
      (fun x hx v w => by
        change x ∈ F.source at hx
        rw [hsource] at hx
        exact (hmetric x hx v w).symm)
      W.isOpen.measurableSet (by change _ ⊆ F.source; rw [hsource])
    refine ⟨F₁ '' (W : Set E.incoming.terminalRegularOpen), hvol.symm.le, ?_⟩
    intro z hz
    refine ⟨E.oldTerminal z, hzW z hz, ?_⟩
    exact hold z (hzW z hz)
  · refine ⟨∅, by simp, fun z hz => ?_⟩
    exact absurd ⟨E.oldTerminal z, hzW z hz⟩ hne

end DifferentialGeometry.RicciFlow.LongTime

end
end EventVolumeTopologySource

section EventVolumeRecordSource

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory TopologicalSpace Manifold
open DifferentialGeometry DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

variable {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  (R : GeometricCutoffRecord H i parameters)

def chartPt (α : (H.event i).transition.trace.tubes.Index) (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) (z : ℝ)
    (h : (y, z) ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (R.delta α)) : (H.stage i.castSucc).Carrier :=
  ((R.neck α).chart ⟨(y, z), h⟩).1

theorem tube_eq_chartPt (α : (H.event i).transition.trace.tubes.Index) (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2)
    (z : ℝ) (hz : z ∈ Icc (-2 : ℝ) 2) :
    (H.event i).transition.trace.tubes.tube α (y, ⟨z, hz⟩) =
      chartPt R α y z (R.tube_in_buffer α (y, ⟨z, hz⟩)) :=
  R.tube_eq α _ _

theorem chartPt_injective (α : (H.event i).transition.trace.tubes.Index) {y y' : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2}
    {z z' : ℝ} {h : (y, z) ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (R.delta α)} {h' : (y', z') ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (R.delta α)}
    (he : chartPt R α y z h = chartPt R α y' z' h') : y = y' ∧ z = z' := by
  have h1 : (R.neck α).chart ⟨(y, z), h⟩ = (R.neck α).chart ⟨(y', z'), h'⟩ := Subtype.ext he
  have h2 := (R.neck α).chart_smooth.isEmbedding.injective h1
  have h3 := congrArg Subtype.val h2
  exact ⟨congrArg Prod.fst h3, congrArg Prod.snd h3⟩

theorem chartPt_ne_of_ne {α β : (H.event i).transition.trace.tubes.Index} (hαβ : α ≠ β)
    {y y' : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2} {z z' : ℝ} {h : (y, z) ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (R.delta α)}
    {h' : (y', z') ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (R.delta β)} :
    chartPt R α y z h ≠ chartPt R β y' z' h' := by
  intro he
  have h1 : (R.neck α).chart ⟨(y, z), h⟩ = (R.neck β).chart ⟨(y', z'), h'⟩ := Subtype.ext he
  exact Set.disjoint_left.mp (R.buffer_disjoint hαβ) ⟨_, rfl⟩ ⟨_, h1.symm⟩

theorem chartPt_mem_core (α : (H.event i).transition.trace.tubes.Index) (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2)
    (z : ℝ) (h : (y, z) ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (R.delta α)) (hz : 1 ≤ |z|) :
    chartPt R α y z h ∈ (H.event i).transition.trace.tubes.core := by
  intro hmem
  have hmem' := mem_iUnion.mp hmem
  obtain ⟨β, x, hx, hxe⟩ := hmem'
  have hxe' : chartPt R β x.1 x.2.1 (R.tube_in_buffer β x) =
      chartPt R α y z h := by
    rw [← hxe]
    exact (R.tube_eq β x (R.tube_in_buffer β x)).symm
  by_cases hβα : β = α
  · subst hβα
    obtain ⟨_, hzz⟩ := chartPt_injective R β hxe'
    have h1 : -1 < z := hzz ▸ hx.1
    have h2 : z < 1 := hzz ▸ hx.2
    rcases le_or_gt 0 z with hz0 | hz0
    · rw [abs_of_nonneg hz0] at hz; linarith
    · rw [abs_of_neg hz0] at hz; linarith
  · exact chartPt_ne_of_ne R hβα hxe'

theorem seg (α : (H.event i).transition.trace.tubes.Index) (σ : Bool) (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2)
    (z : ℝ) (h : (y, z) ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (R.delta α))
    (hσ : σ = true → 1 ≤ z) (hσ' : σ = false → z ≤ -1) :
    chartPt R α y z h ∈ (H.event i).transition.trace.tubes.core ∧
    (chartPt R α y z h ∈ retainedPts (H.event i) →
      (H.event i).RetainedBoundary (α, σ)) := by
  have hδ := inv_pos.mpr (R.delta_pos α)
  let lvl : ℝ := if σ then 1 else -1
  have hseg : ∀ w ∈ uIcc lvl z, 1 ≤ |w| ∧ (σ = true → 1 ≤ w) ∧ (σ = false → w ≤ -1) := by
    intro w hw
    cases σ
    · have h1 := hσ' rfl
      have : lvl = -1 := by simp [lvl]
      rw [this, mem_uIcc] at hw
      have hw' : w ≤ -1 := by rcases hw with hw | hw <;> linarith [hw.1, hw.2]
      exact ⟨by rw [abs_of_neg (by linarith)]; linarith, by simp, fun _ => hw'⟩
    · have h1 := hσ rfl
      have : lvl = 1 := by simp [lvl]
      rw [this, mem_uIcc] at hw
      have hw' : 1 ≤ w := by rcases hw with hw | hw <;> linarith [hw.1, hw.2]
      exact ⟨by rw [abs_of_pos (by linarith)]; exact hw', fun _ => hw', by simp⟩
  have hbuf : ∀ w ∈ uIcc lvl z, (y, w) ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (R.delta α) := by
    intro w hw
    have hl : |lvl| = 1 := by by_cases hs : σ <;> simp [lvl, hs]
    have h1 : -(R.delta α)⁻¹ - 1 < z := h.1
    have h2 : z < (R.delta α)⁻¹ + 1 := h.2
    have hl1 : -1 ≤ lvl := by by_cases hs : σ <;> simp [lvl, hs]
    have hl2 : lvl ≤ 1 := by by_cases hs : σ <;> simp [lvl, hs]
    rw [mem_uIcc] at hw
    constructor <;> rcases hw with hw | hw <;> linarith [hw.1, hw.2]
  let φ : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × uIcc lvl z → (H.stage i.castSucc).Carrier := fun w =>
    chartPt R α w.1 w.2.1 (hbuf w.2.1 w.2.2)
  have hφ : Continuous φ := by
    have : Continuous fun w : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × uIcc lvl z =>
        (⟨(w.1, w.2.1), hbuf w.2.1 w.2.2⟩ : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (R.delta α)) :=
      Continuous.subtype_mk (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)) _
    exact continuous_subtype_val.comp ((R.neck α).chart.continuous.comp this)
  have : ConnectedSpace (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num)
      (0 : EuclideanSpace ℝ (Fin 3)) (by norm_num : (0 : ℝ) ≤ 1))
  have : PreconnectedSpace (uIcc lvl z) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_uIcc
  have hT : IsPreconnected (range φ) := isPreconnected_range hφ
  have hTc : range φ ⊆ (H.event i).transition.trace.tubes.core := by
    rintro _ ⟨w, rfl⟩
    exact chartPt_mem_core R α w.1 w.2.1 _ (hseg w.2.1 w.2.2).1
  have hzmem : z ∈ uIcc lvl z := right_mem_uIcc
  have hx0 : chartPt R α y z h = φ (y, ⟨z, hzmem⟩) := rfl
  refine ⟨hTc ⟨(y, ⟨z, hzmem⟩), hx0.symm⟩, fun hret y' => ?_⟩
  have hlmem : lvl ∈ uIcc lvl z := left_mem_uIcc
  have hb : ((H.event i).transition.trace.tubes.coreBoundarySphere (α, σ) y').1 =
      φ (y', ⟨lvl, hlmem⟩) := by
    have hlev : ((DifferentialGeometry.Topology.ThreeManifold.TubeSystem.boundaryLevel σ : Icc (-2 : ℝ) 2) : ℝ) = lvl := by
      cases σ <;> simp [DifferentialGeometry.Topology.ThreeManifold.TubeSystem.boundaryLevel, lvl]
    change (H.event i).transition.trace.tubes.tube α (y', DifferentialGeometry.Topology.ThreeManifold.TubeSystem.boundaryLevel σ) = _
    rw [tube_eq_chartPt R α y' _ (DifferentialGeometry.Topology.ThreeManifold.TubeSystem.boundaryLevel σ).2]
    simp only [φ, hlev]
  have hrt := conn_retained (H.event i) hT hTc (x := chartPt R α y z h)
    (y := φ (y', ⟨lvl, hlmem⟩)) ⟨(y, ⟨z, hzmem⟩), hx0.symm⟩ ⟨(y', ⟨lvl, hlmem⟩), rfl⟩ hret
  obtain ⟨xx, hxx, hxe⟩ := hrt
  have : xx = (H.event i).transition.trace.tubes.coreBoundarySphere (α, σ) y' :=
    Subtype.ext (hxe.trans hb.symm)
  rw [← this]
  exact hxx



theorem inv_static_delta (b : (H.event i).RetainedBoundaryIndex) :
    (R.delta b.1.1)⁻¹ ≥ ((R.static b).delta)⁻¹ + 3 := by
  have hc := parameters.recenterConstant_ge_four
  have hd := R.recenter_delta b
  have hα := R.delta_pos b.1.1
  have hb1 := (R.static b).neck.delta_lt_one
  have hbpos := (R.static b).neck.delta_pos
  have h1 : 1 < ((R.static b).delta)⁻¹ := by
    rw [lt_inv_comm₀ one_pos hbpos]; simpa using hb1
  have hm : (R.delta b.1.1)⁻¹ = parameters.recenterConstant * ((R.static b).delta)⁻¹ := by
    rw [hd, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul]
  rw [hm]
  nlinarith

theorem recenter_buf (b : (H.event i).RetainedBoundaryIndex)
    (q : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (R.static b).delta) :
    (q.1.1, retainedSign b * (1 + q.1.2)) ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (R.delta b.1.1) := by
  have h3 := inv_static_delta R b
  have h1 : -((R.static b).delta)⁻¹ - 1 < q.1.2 := q.2.1
  have h2 : q.1.2 < ((R.static b).delta)⁻¹ + 1 := q.2.2
  have hl : |retainedSign b| = 1 := abs_retainedSign b
  have hab : |retainedSign b * (1 + q.1.2)| < ((R.static b).delta)⁻¹ + 2 := by
    rw [abs_mul, hl, one_mul]
    rw [abs_lt]; constructor <;> linarith
  rw [abs_lt] at hab
  constructor <;> linarith [hab.1, hab.2]

theorem static_chart_eq (b : (H.event i).RetainedBoundaryIndex)
    (q : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (R.static b).delta) :
    (((R.static b).neck.chart q) : (H.event i).incoming.terminalRegularOpen).1 =
      chartPt R b.1.1 q.1.1 (retainedSign b * (1 + q.1.2)) (recenter_buf R b q) := by
  have := R.recenter_chart b q (recenter_buf R b q)
  unfold chartPt
  rw [this]
  rfl

theorem band_not_offTube (b : (H.event i).RetainedBoundaryIndex)
    (q : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (R.static b).delta) (hq : q ∈ capBandBuf (R.static b)) :
    ((R.static b).neck.chart q : (H.event i).incoming.terminalRegularOpen).1 ∉
      offTubeRetained (H.event i) := by
  rintro ⟨hnt, hret⟩
  rw [static_chart_eq R b q] at hnt hret
  set za : ℝ := retainedSign b * (1 + q.1.2) with hza
  have hq1 : q.1.2 ≤ 1 := hq.2
  have hbq := b.2
  have hb' : (H.event i).RetainedBoundary (b.1.1, b.1.2) := b.2
  have hos := R.one_retained_side b.1.1
  have hxbuf := recenter_buf R b q
  by_cases h2 : |za| ≤ 2
  · apply hnt
    have hz : za ∈ Icc (-2 : ℝ) 2 := abs_le.mp h2
    exact mem_iUnion.mpr ⟨b.1.1, ⟨(q.1.1, ⟨za, hz⟩), tube_eq_chartPt R b.1.1 q.1.1 za hz⟩⟩
  · rw [not_le] at h2
    cases hσ : b.1.2
    · have hl : retainedSign b = -1 := by simp [retainedSign, hσ]
      have hza2 : 2 < za := by
        rcases lt_abs.mp h2 with h | h
        · exact h
        · exfalso; rw [hza, hl] at h; linarith
      have := (seg R b.1.1 true q.1.1 za hxbuf (fun _ => by linarith) (by simp)).2 hret
      rw [hσ] at hb'
      exact (hos.mp this) hb'
    · have hl : retainedSign b = 1 := by simp [retainedSign, hσ]
      have hza2 : za < -2 := by
        rcases lt_abs.mp h2 with h | h
        · exfalso; rw [hza, hl] at h; linarith
        · linarith
      have := (seg R b.1.1 false q.1.1 za hxbuf (by simp) (fun _ => by linarith)).2 hret
      rw [hσ] at hb'
      exact (hos.mp hb') this

def band (b : (H.event i).RetainedBoundaryIndex) :
    Set (H.event i).incoming.terminalRegularOpen :=
  (R.static b).neck.chart '' capBandBuf (R.static b)

include R in
theorem retained_boundary_unique (b b' : (H.event i).RetainedBoundaryIndex)
    (h : b.1.1 = b'.1.1) : b = b' := by
  obtain ⟨⟨α, σ⟩, hb⟩ := b
  obtain ⟨⟨α', σ'⟩, hb'⟩ := b'
  simp only at h
  subst h
  have hos := R.one_retained_side α
  have : σ = σ' := by
    cases σ <;> cases σ'
    · rfl
    · exact absurd hb (hos.mp hb')
    · exact absurd hb' (hos.mp hb)
    · rfl
  subst this
  rfl

theorem band_disjoint {b b' : (H.event i).RetainedBoundaryIndex} (hne : b ≠ b') :
    Disjoint (band R b) (band R b') := by
  rw [Set.disjoint_left]
  rintro _ ⟨q, _, rfl⟩ ⟨q', _, he⟩
  have hv := congrArg Subtype.val he
  rw [static_chart_eq R b q, static_chart_eq R b' q'] at hv
  by_cases hα : b.1.1 = b'.1.1
  · exact hne (retained_boundary_unique R b b' hα)
  · exact chartPt_ne_of_ne R hα hv.symm

theorem isCompact_band (b : (H.event i).RetainedBoundaryIndex) :
    IsCompact (band R b) :=
  (isCompact_capBandBuf (R.static b)).image (R.static b).neck.chart.continuous

theorem chartPt_congr (α : (H.event i).transition.trace.tubes.Index) (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) {z z' : ℝ}
    (h : (y, z) ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (R.delta α)) (h' : (y, z') ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (R.delta α)) (hz : z = z') :
    chartPt R α y z h = chartPt R α y z' h' := by
  subst hz; rfl

theorem cover (q : (H.stage i.succ).Carrier) :
    (∃ z : (H.event i).old, z.1.1 ∉ tubeClosure (H.event i) ∧ (H.event i).oldOutput z = q) ∨
    ∃ b : (H.event i).RetainedBoundaryIndex,
      q ∈ (R.static b).inclusion '' ((R.static b).witness.collapse '' capBandDom (R.static b)) := by
  classical
  let tr := (H.event i).transition.trace
  have hex := tr.capping.exhaustive
  have hn : tr.capping.coreInclusion.1 = tr.capping.coreInclusion.1 := rfl
  have hmem : tr.presentation.symm (Sum.inl q) ∈ range tr.capping.coreInclusion ∪
      ⋃ b, range (tr.capping.cap b) := by rw [hex]; trivial
  have hpres : ∀ n, tr.presentation.symm (Sum.inl q) = n → tr.presentation n = Sum.inl q := by
    rintro n rfl; exact tr.presentation.apply_symm_apply _
  rcases hmem with ⟨x, hx⟩ | hmem
  · have hxq : tr.presentation (tr.capping.coreInclusion x) = Sum.inl q := hpres _ hx.symm
    have hxret : x ∈ tr.retainedCore := ⟨q, hxq⟩
    by_cases ht : x.1 ∈ tubeClosure (H.event i)
    · right
      obtain ⟨α, ⟨y, ⟨zz, hz⟩⟩, hxe⟩ := mem_iUnion.mp ht
      have hxe' : x.1 = chartPt R α y zz (R.tube_in_buffer α (y, ⟨zz, hz⟩)) := by
        rw [← tube_eq_chartPt R α y zz hz]; exact hxe.symm
      have h1 : 1 ≤ |zz| := by
        by_contra hlt
        rw [not_le, abs_lt] at hlt
        apply x.2
        exact mem_iUnion.mpr ⟨α, ⟨(y, ⟨zz, hz⟩), hlt, hxe⟩⟩
      have hretP : x.1 ∈ retainedPts (H.event i) := ⟨x, hxret, rfl⟩
      let σ : Bool := decide (1 ≤ zz)
      have hσ1 : σ = true → 1 ≤ zz := fun h => by simpa [σ] using h
      have hσ2 : σ = false → zz ≤ -1 := by
        intro h
        have : ¬ 1 ≤ zz := by simpa [σ] using h
        rcases le_or_gt 0 zz with h0 | h0
        · rw [abs_of_nonneg h0] at h1; exact absurd h1 this
        · rw [abs_of_neg h0] at h1; linarith
      have hseg := seg R α σ y zz (R.tube_in_buffer α (y, ⟨zz, hz⟩)) hσ1 hσ2
      have hb : (H.event i).RetainedBoundary (α, σ) := hseg.2 (hxe' ▸ hretP)
      let b : (H.event i).RetainedBoundaryIndex := ⟨(α, σ), hb⟩
      have hlvl : retainedSign b * zz ≥ 1 := by
        by_cases hs : σ = true
        · have : retainedSign b = 1 := by simp [retainedSign, b, hs]
          rw [this]; linarith [hσ1 hs]
        · have hs' : σ = false := by simpa using hs
          have : retainedSign b = -1 := by simp [retainedSign, b, hs']
          rw [this]; linarith [hσ2 hs']
      have hlvl2 : retainedSign b * zz ≤ 2 := by
        have habs : |retainedSign b * zz| = |zz| := by rw [abs_mul, abs_retainedSign, one_mul]
        have : |zz| ≤ 2 := abs_le.mpr hz
        rw [← habs] at this
        exact (abs_le.mp this).2
      have hδ1 := one_lt_inv_delta (R.static b)
      let x' : DifferentialGeometry.Geometry.Neck.StaticCap.neckRetainedCollar (R.static b).delta :=
        ⟨(y, retainedSign b * zz - 1), by linarith, by linarith⟩
      have hx'buf : x'.1 ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (R.static b).delta := by
        have := inv_pos.mpr (R.static b).neck.delta_pos
        exact ⟨by have := x'.2.1; linarith, by have := x'.2.2; linarith⟩
      have hpt : ((R.static b).retainedPoint x').1.1 = x.1 := by
        rw [(R.static b).retained_point_eq x' hx'buf]
        have := static_chart_eq R b ⟨x'.1, hx'buf⟩
        rw [this, hxe']
        apply chartPt_congr
        have := retainedSign_mul_self b
        change retainedSign b * (1 + (retainedSign b * zz - 1)) = zz
        calc retainedSign b * (1 + (retainedSign b * zz - 1)) = (retainedSign b * retainedSign b) * zz := by ring
          _ = zz := by rw [this, one_mul]
      have hxx : ((R.static b).retainedPoint x').1 = x := Subtype.ext hpt
      have hre := (R.static b).retained_eq x'
      rw [hxx, hxq] at hre
      have hqe : q = (R.static b).inclusion ((R.static b).witness.retained x') :=
        Sum.inl.inj hre
      refine ⟨b, ?_⟩
      rw [hqe]
      exact ⟨_, retained_mem_collapse_image (R.static b) x' (by
        change retainedSign b * zz - 1 ≤ 1; linarith), rfl⟩
    · left
      have hxold : x ∈ (H.event i).old := (H.event i).old_contains_outside x hxret (fun α hα => by
        obtain ⟨w, _, hw⟩ := hα
        exact ht (mem_iUnion.mpr ⟨α, w, hw⟩))
      refine ⟨⟨x, hxold⟩, ht, ?_⟩
      have := (H.event i).oldOutput_eq ⟨x, hxold⟩
      rw [hxq] at this
      exact (Sum.inl.inj this).symm
  · obtain ⟨b', hb'⟩ := mem_iUnion.mp hmem
    obtain ⟨p, hp⟩ := hb'
    have hpq : tr.presentation (tr.capping.cap b' p) = Sum.inl q := hpres _ hp.symm
    have : ConnectedSpace Topology.Manifold.ThreeBall := isConnected_iff_connectedSpace.mp
      ((convex_closedBall (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) 1).isConnected ⟨0, by simp⟩)
    have hpc : IsPreconnected (tr.presentation '' range (tr.capping.cap b')) :=
      (isPreconnected_range (tr.capping.cap b').continuous).image _
        tr.presentation.continuous.continuousOn
    have hcases := hpc.subset_or_subset isOpen_range_inl isOpen_range_inr
      (Set.disjoint_left.mpr (by rintro _ ⟨a, rfl⟩ ⟨b, hb⟩; cases hb))
      (by rw [Set.range_inl_union_range_inr]; exact subset_univ _)
    have hleft : tr.presentation '' range (tr.capping.cap b') ⊆ range (Sum.inl : _ → _ ⊕ _) := by
      rcases hcases with h | h
      · exact h
      · exfalso
        obtain ⟨q', hq'⟩ := h ⟨_, ⟨p, rfl⟩, rfl⟩
        rw [hpq] at hq'; cases hq'
    have hb : (H.event i).RetainedBoundary b' := by
      intro y
      have hbd := tr.capping.boundary_eq b' ((tr.capping.attaching b').symm y)
      rw [Homeomorph.apply_symm_apply] at hbd
      have hm : tr.presentation (tr.capping.cap b'
          (Topology.Manifold.sphereToThreeBall ((tr.capping.attaching b').symm y))) ∈
          tr.presentation '' range (tr.capping.cap b') := ⟨_, mem_range_self _, rfl⟩
      obtain ⟨q', hq'⟩ := hleft hm
      exact ⟨q', by rw [← hbd]; exact hq'.symm⟩
    right
    refine ⟨⟨b', hb⟩, ?_⟩
    have hcap := (R.static ⟨b', hb⟩).cap_eq p
    change tr.presentation (tr.capping.cap b' p) = _ at hcap
    rw [hpq] at hcap
    have hqe : q = (R.static ⟨b', hb⟩).inclusion ((R.static ⟨b', hb⟩).witness.cap p) :=
      Sum.inl.inj hcap
    rw [hqe]
    exact ⟨_, range_cap_subset_collapse_image (R.static ⟨b', hb⟩) (mem_range_self p), rfl⟩

end DifferentialGeometry.RicciFlow.LongTime

end
end EventVolumeRecordSource

universe u

namespace DifferentialGeometry.RicciFlow.LongTime

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem event_volume_le_compact {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount}
    {parameters : CutoffParameters} (R : GeometricCutoffRecord H i parameters) :
    ∃ K : Set (H.event i).incoming.terminalRegularOpen, IsCompact K ∧
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage i.succ).Carrier (H.event i).outputMetric univ ≤
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.event i).incoming.terminalRegularOpen
          (H.event i).terminal.metric K := by
  classical
  have : Fact (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3) := ⟨by simp⟩
  have hLC : LocallyPathConnectedSpace (H.stage i.castSucc).Carrier :=
    DifferentialGeometry.Topology.ThreeManifold.Surgery.originalModel_locallyPathConnected DifferentialGeometry.Topology.Manifold.Background.ThreeModel (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace])
  obtain ⟨T, hTvol, hT⟩ := offTube_image (H.event i)
  let X := (H.event i).incoming.terminalRegularOpen
  let : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  have : Finite (H.event i).RetainedBoundaryIndex := by
    have : Finite (H.event i).transition.trace.tubes.Index := inferInstance
    infer_instance
  let W₁ : Set X := {y | y.1 ∈ offTubeRetained (H.event i)}
  let B : Set X := ⋃ b, band R b
  let K : Set X := range (H.event i).oldTerminal ∪ B
  have hold : CompactSpace (H.event i).old := isCompact_iff_compactSpace.mp (H.event i).old_compact
  have hKc : IsCompact K :=
    (isCompact_range (H.event i).oldTerminal.continuous).union
      (isCompact_iUnion fun b => isCompact_band R b)
  refine ⟨K, hKc, ?_⟩
  have hcov : (univ : Set (H.stage i.succ).Carrier) ⊆ T ∪ ⋃ b, (R.static b).inclusion ''
      ((R.static b).witness.collapse '' capBandDom (R.static b)) := by
    intro q _
    rcases cover R q with ⟨z, hz, rfl⟩ | ⟨b, hb⟩
    · exact Or.inl (hT z hz)
    · exact Or.inr (mem_iUnion.mpr ⟨b, hb⟩)
  have h1 : riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage i.succ).Carrier (H.event i).outputMetric univ ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage i.succ).Carrier (H.event i).outputMetric T +
        ∑' b : (H.event i).RetainedBoundaryIndex,
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage i.succ).Carrier (H.event i).outputMetric
            ((R.static b).inclusion '' ((R.static b).witness.collapse '' capBandDom (R.static b))) :=
    (measure_mono hcov).trans ((measure_union_le _ _).trans
      (add_le_add le_rfl (measure_iUnion_le _)))
  have h2 : ∑' b : (H.event i).RetainedBoundaryIndex,
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage i.succ).Carrier (H.event i).outputMetric
          ((R.static b).inclusion '' ((R.static b).witness.collapse '' capBandDom (R.static b))) ≤
      ∑' b : (H.event i).RetainedBoundaryIndex,
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel X (H.event i).terminal.metric (band R b) :=
    tsum_le_tsum fun b => collapse_volume_le_band (R.static b)
  have hBmeas : ∀ b, MeasurableSet (band R b) := fun b =>
    (isCompact_band R b).isClosed.measurableSet
  have hW₁ : MeasurableSet W₁ :=
    ((isOpen_offTubeRetained (H.event i)).preimage continuous_subtype_val).measurableSet
  have hdisj : Pairwise (Function.onFun Disjoint fun b => band R b) := fun b b' hne =>
    band_disjoint R hne
  have hBm : MeasurableSet B := MeasurableSet.iUnion hBmeas
  have hWB : Disjoint W₁ B := by
    rw [Set.disjoint_left]
    intro y hy hyB
    obtain ⟨b, q, hq, rfl⟩ := mem_iUnion.mp hyB
    exact band_not_offTube R b q hq hy
  have h3 : riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel X (H.event i).terminal.metric W₁ +
        ∑' b, riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel X (H.event i).terminal.metric (band R b) =
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel X (H.event i).terminal.metric (W₁ ∪ B) := by
    rw [measure_union hWB hBm, measure_iUnion hdisj hBmeas]
  have hsub : W₁ ∪ B ⊆ K := by
    refine union_subset_union_left _ ?_
    intro y hy
    obtain ⟨z, hz, hze⟩ := offTubeRetained_subset_old (H.event i) hy
    exact ⟨⟨z, hz⟩, Subtype.ext (by rw [(H.event i).oldTerminal_eq]; exact hze)⟩
  calc _ ≤ _ := h1
    _ ≤ riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel X (H.event i).terminal.metric W₁ +
        ∑' b, riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel X (H.event i).terminal.metric (band R b) :=
      add_le_add hTvol h2
    _ = _ := h3
    _ ≤ _ := measure_mono hsub

end DifferentialGeometry.RicciFlow.LongTime
