module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnhancedSurgeryProfileFromChain

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry
open DifferentialGeometry.RicciFlow.Surgery.Topology
open Set Filter TopologicalSpace
open scoped Topology NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

private theorem rfca_tube_mem_core {M : Type*} [TopologicalSpace M] (T : DifferentialGeometry.Topology.ThreeManifold.TubeSystem M)
    (α : T.Index) (w : DifferentialGeometry.Topology.ThreeManifold.TubeDomain) (hw : 1 ≤ |(w.2 : ℝ)|) : T.tube α w ∈ T.core := by
  intro hm
  obtain ⟨a, z, hz, heq⟩ := by
    simpa only [mem_iUnion, DifferentialGeometry.Topology.ThreeManifold.TubeSystem.removedBand, mem_image] using hm
  have ha : a = α := by
    by_contra hne
    exact Set.disjoint_left.mp (T.disjoint hne) (Set.mem_range_self z) ⟨w, heq.symm⟩
  subst ha
  have hcoord : (z.2 : ℝ) = w.2 := congrArg (fun z : DifferentialGeometry.Topology.ThreeManifold.TubeDomain => (z.2 : ℝ))
    ((T.embedding a).injective heq)
  rw [← hcoord] at hw
  exact absurd hw (not_le.mpr (abs_lt.mpr hz))

private theorem rfca_mem_interior {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}
    (E : EventData.MetricCutCapEvent P Q a s) (x : E.old)
    (hx : ∀ α w, E.transition.trace.tubes.tube α w ≠ x.1.1) :
    E.oldOutput x ∈ interior (range E.oldOutput) := by
  have : CompactSpace E.transition.trace.tubes.core := E.transition.core_compact
  have : CompactSpace Topology.Manifold.ThreeBall := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let K : Set E.transition.trace.tubes.core :=
    Subtype.val ⁻¹' ⋃ α, range (E.transition.trace.tubes.tube α)
  have hK : IsClosed K := by
    refine IsClosed.preimage continuous_subtype_val (isClosed_iUnion_of_finite fun α => ?_)
    exact (isCompact_range (E.transition.trace.tubes.tube α).continuous).isClosed
  let C : Set E.capped.Carrier := (⋃ b, range (E.transition.trace.capping.cap b)) ∪
    E.transition.trace.capping.coreInclusion '' K
  have hC : IsClosed C := by
    refine IsClosed.union (isClosed_iUnion_of_finite fun b => ?_) ?_
    · exact (isCompact_range (E.transition.trace.capping.cap b).continuous).isClosed
    · exact (hK.isCompact.image E.transition.trace.capping.coreInclusion.continuous).isClosed
  have hxC : E.transition.trace.capping.coreInclusion x.1 ∉ C := by
    rintro (hcap | ⟨z, hzK, hz⟩)
    · obtain ⟨b, hb⟩ := mem_iUnion.mp hcap
      have hmem : E.transition.trace.capping.coreInclusion x.1 ∈
          range E.transition.trace.capping.coreInclusion ∩
            range (E.transition.trace.capping.cap b) := ⟨mem_range_self _, hb⟩
      rw [E.transition.trace.capping.core_cap_intersection b] at hmem
      obtain ⟨y, hy⟩ := hmem
      have hy' : E.transition.trace.capping.coreInclusion
          (E.transition.trace.tubes.coreBoundarySphere b y) =
            E.transition.trace.capping.coreInclusion x.1 := hy
      exact hx b.1 _ (congrArg Subtype.val
        (E.transition.trace.capping.coreEmbedding.injective hy'))
    · have hzx : z = x.1 := E.transition.trace.capping.coreEmbedding.injective hz
      rw [hzx] at hzK
      obtain ⟨α, w, hw⟩ := mem_iUnion.mp hzK
      exact hx α w hw
  have hV : IsOpen (Sum.inl ⁻¹' (E.transition.trace.presentation '' Cᶜ) : Set Q.Carrier) :=
    (E.transition.trace.presentation.isOpenMap _ hC.isOpen_compl).preimage continuous_inl
  refine mem_interior.mpr ⟨_, ?_, hV, ⟨_, hxC, E.oldOutput_eq x⟩⟩
  rintro q ⟨n, hn, hnq⟩
  have hn' : n ∈ range E.transition.trace.capping.coreInclusion := by
    have hu : n ∈ range E.transition.trace.capping.coreInclusion ∪
        ⋃ b, range (E.transition.trace.capping.cap b) := by
      rw [E.transition.trace.capping.exhaustive]
      exact mem_univ n
    rcases hu with h | h
    · exact h
    · exact absurd (Or.inl h) hn
  obtain ⟨z, rfl⟩ := hn'
  have hzK : z ∉ K := fun h => hn (Or.inr ⟨z, h, rfl⟩)
  have hold : z ∈ E.old := E.old_contains_outside z ⟨q, hnq⟩
    fun α hα => hzK (mem_iUnion.mpr ⟨α, image_subset_range _ _ hα⟩)
  refine ⟨⟨z, hold⟩, ?_⟩
  have h := E.oldOutput_eq ⟨z, hold⟩
  rw [hnq] at h
  exact (Sum.inl_injective h).symm

section Record

variable {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {pp : CutoffParameters}

private theorem rfca_side (R : GeometricCutoffRecord H i pp) (x : (H.event i).old)
    (α : (H.event i).transition.trace.tubes.Index) (s : Bool) (u : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hz : (if s then (1 : ℝ) else -1) * (1 + t) ∈ Icc (-2 : ℝ) 2)
    (hw : (H.event i).transition.trace.tubes.tube α (u, ⟨_, hz⟩) = x.1.1) :
    ∃ (b : (H.event i).RetainedBoundaryIndex)
      (c : DifferentialGeometry.Geometry.Neck.StaticCap.neckRetainedCollar (R.static b).delta), c.1.2 ≤ 1 ∧
        (R.static b).inclusion ((R.static b).witness.retained c) = (H.event i).oldOutput x := by
  have hlev : ∀ r : Icc (0 : ℝ) 1, (if s then (1 : ℝ) else -1) * (1 + r) ∈ Icc (-2 : ℝ) 2 := by
    rintro ⟨r, hr0, hr1⟩
    cases s
    · change (-1 : ℝ) * (1 + r) ∈ Icc (-2 : ℝ) 2
      constructor <;> linarith
    · change (1 : ℝ) * (1 + r) ∈ Icc (-2 : ℝ) 2
      constructor <;> linarith
  have habs : ∀ r : Icc (0 : ℝ) 1, 1 ≤ |(if s then (1 : ℝ) else -1) * (1 + r)| := by
    rintro ⟨r, hr0, hr1⟩
    cases s
    · change 1 ≤ |(-1 : ℝ) * (1 + r)|
      rw [abs_of_nonpos (by linarith)]
      linarith
    · change 1 ≤ |(1 : ℝ) * (1 + r)|
      rw [abs_of_nonneg (by linarith)]
      linarith
  have hret : (H.event i).RetainedBoundary (α, s) := by
    intro y
    let φ : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × Icc (0 : ℝ) 1 → (H.event i).transition.trace.tubes.core := fun p =>
      ⟨(H.event i).transition.trace.tubes.tube α (p.1, ⟨_, hlev p.2⟩),
        rfca_tube_mem_core _ α _ (habs p.2)⟩
    have hφ : Continuous φ := by
      refine continuous_induced_rng.2 (((H.event i).transition.trace.tubes.tube α).continuous.comp'
        (continuous_fst.prodMk (Continuous.subtype_mk ?_ _)))
      exact continuous_const.mul (continuous_const.add (continuous_subtype_val.comp continuous_snd))
    have : ConnectedSpace (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) := isConnected_iff_connectedSpace.mp
      (isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num)
        (0 : EuclideanSpace ℝ (Fin 3)) (by norm_num : (0 : ℝ) ≤ 1))
    have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
    have hsub := (isPreconnected_range hφ).subset_isClopen
      (DifferentialGeometry.Topology.ThreeManifold.CutCapTopology.isClopen_retainedCore (H.event i).transition.trace)
      ⟨x.1, ⟨(u, ⟨t, ht0, ht1⟩), Subtype.ext hw⟩, (H.event i).old_retained x.2⟩
    have hy := hsub ⟨(y, ⟨0, le_rfl, zero_le_one⟩), rfl⟩
    have heq : (H.event i).transition.trace.tubes.coreBoundarySphere (α, s) y =
        φ (y, ⟨0, le_rfl, zero_le_one⟩) := by
      refine Subtype.ext (congrArg ((H.event i).transition.trace.tubes.tube α)
        (Prod.ext rfl (Subtype.ext ?_)))
      cases s <;> simp [DifferentialGeometry.Topology.ThreeManifold.TubeSystem.boundaryLevel]
    rw [heq]
    exact hy
  let b : (H.event i).RetainedBoundaryIndex := ⟨(α, s), hret⟩
  have hδ := (R.static b).neck.delta_pos
  have hinv : 1 < (R.static b).delta⁻¹ := (one_lt_inv₀ hδ).mpr (R.static b).neck.delta_lt_one
  let c : DifferentialGeometry.Geometry.Neck.StaticCap.neckRetainedCollar (R.static b).delta := ⟨(u, t), ht0, by linarith⟩
  have hc : c.1 ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (R.static b).delta := by
    change -(R.static b).delta⁻¹ - 1 < t ∧ t < (R.static b).delta⁻¹ + 1
    constructor <;> linarith
  have hx2 : (c.1.1, (if b.1.2 then (1 : ℝ) else -1) * (1 + c.1.2)) ∈
      DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (R.delta b.1.1) := R.tube_in_buffer α (u, ⟨_, hz⟩)
  have hpt : ((R.static b).retainedPoint c).1 = x.1 := by
    apply Subtype.ext
    rw [(R.static b).retained_point_eq c hc, R.recenter_chart b ⟨c.1, hc⟩ hx2]
    exact (R.tube_eq α (u, ⟨_, hz⟩) hx2).symm.trans hw
  refine ⟨b, c, ht1, ?_⟩
  have h1 := (R.static b).retained_eq c
  rw [hpt, (H.event i).oldOutput_eq x] at h1
  exact (Sum.inl_injective h1).symm

theorem frontierCollarClause (R : GeometricCutoffRecord H i pp) :
    FrontierCollarClause R := by
  intro y hy
  have : CompactSpace (H.event i).old := isCompact_iff_compactSpace.mp (H.event i).old_compact
  obtain ⟨x, rfl⟩ :=
    (isCompact_range (H.event i).oldOutput.continuous).isClosed.frontier_subset hy
  by_cases htube : ∃ (α : (H.event i).transition.trace.tubes.Index) (w : DifferentialGeometry.Topology.ThreeManifold.TubeDomain),
      (H.event i).transition.trace.tubes.tube α w = x.1.1
  · obtain ⟨α, ⟨u, z, hz⟩, hw⟩ := htube
    have hcore : ¬ ((-1 : ℝ) < z ∧ z < 1) := fun hlt =>
      x.1.2 (mem_iUnion.mpr ⟨α, (u, ⟨z, hz⟩), hlt, hw⟩)
    rcases le_or_gt 1 z with h1 | h1
    · have hz' : (if true then (1 : ℝ) else -1) * (1 + (z - 1)) ∈ Icc (-2 : ℝ) 2 := by
        change (1 : ℝ) * (1 + (z - 1)) ∈ Icc (-2 : ℝ) 2
        constructor <;> linarith [hz.1, hz.2]
      refine rfca_side R x α true u (z - 1) (by linarith) (by linarith [hz.2]) hz' ?_
      refine Eq.trans ?_ hw
      refine congrArg _ (Prod.ext rfl (Subtype.ext ?_))
      change (1 : ℝ) * (1 + (z - 1)) = z
      ring
    · have hz1 : z ≤ -1 := by
        by_contra h
        exact hcore ⟨by linarith, h1⟩
      have hz' : (if false then (1 : ℝ) else -1) * (1 + (-z - 1)) ∈ Icc (-2 : ℝ) 2 := by
        change (-1 : ℝ) * (1 + (-z - 1)) ∈ Icc (-2 : ℝ) 2
        constructor <;> linarith [hz.1, hz.2]
      refine rfca_side R x α false u (-z - 1) (by linarith) (by linarith [hz.1]) hz' ?_
      refine Eq.trans ?_ hw
      refine congrArg _ (Prod.ext rfl (Subtype.ext ?_))
      change (-1 : ℝ) * (1 + (-z - 1)) = z
      ring
  · exact absurd (rfca_mem_interior (H.event i) x fun α w h => htube ⟨α, w, h⟩) hy.2

end Record

theorem frontierCollarSupplyFull {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) :
    FrontierCollarSupplyFull F q :=
  fun _ _ _ _ _ _ _ _ _ _ R _ => frontierCollarClause R

theorem frontierCollarSupply {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) : FrontierCollarSupply F q :=
  frontierCollarSupply_of_full (frontierCollarSupplyFull F q)

theorem rfcaFull {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ) :
    hasFrontierCollarFull Hp :=
  frontierCollarSupplyFull F Hp.parameters

theorem hasEnhancedAdmissibilityFull_of_enhanced {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ}
    (h : hasEnhancedAdmissibility F δ) : hasEnhancedAdmissibilityFull F δ :=
  let ⟨E⟩ := h
  ⟨E.toFull (rfcaFull _)⟩

theorem hasEnhancedAdmissibilityFull_iff {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} :
    hasEnhancedAdmissibilityFull F δ ↔ hasEnhancedAdmissibility F δ :=
  ⟨hasEnhancedAdmissibility_of_full, hasEnhancedAdmissibilityFull_of_enhanced⟩

theorem enhanced_surgery_full_existence_iff {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} :
    enhancedSurgeryFullExistence P g ↔ enhancedSurgeryExistence P g :=
  ⟨a12EnhancedConclusion_of_full, fun ⟨δ, F, ha, hd, hE⟩ =>
    ⟨δ, F, ha, hd, hasEnhancedAdmissibilityFull_of_enhanced hE⟩⟩

theorem enhancedSurgeryFullExistence_of_preparedSpatialChain {pBase : CutoffParameters}
    {C : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants} {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (hP3 : CollarWindowSupply.{u} pBase)
    (hprof : ModelConstraintsSupply pBase εProf.{u})
    (hext : ∃ S : DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatialChain pBase C P g,
      ∃ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) (κ : ℝ → ℝ)
        (records : CutoffRecords F q) (ε C1 C2 : ℝ),
        F.tower = S.tower ∧ ε = C.epsilon ∧
        (q.fixed = pBase.fixed ∧ q.modelRadius = pBase.modelRadius ∧
          q.modelOrder = pBase.modelOrder ∧ q.modelAccuracy = pBase.modelAccuracy) ∧
        CanonicalConstantsSupply ε C1 C2 ∧ (∀ t : ℝ, 0 < κ t) ∧ Antitone κ ∧
        AntitoneOn q.delta (Ici 0) ∧ AntitoneOn q.neckRadius (Ici 0) ∧
        HistoryCanonicalSupply F q.neckRadius ε C1 C2 ∧
        (∀ (n : ℕ) (t : ℝ), t ∈ Icc (0 : ℝ) (n : ℝ) →
          (F.tower.history n).NoncollapsedBefore (κ t) ε t) ∧
        Tendsto q.delta atTop (𝓝 0) ∧ RecentCutoffSupply records ∧
        LargerBallScalarLargeSupply F q.delta (diagonalAccuracy q.delta) ∧
        LinkedWindowsSupply records ∧ TimeDerivativeSupply F q.neckRadius C.Ctime ∧
        LateLinkedRecordsSupply F q ∧ LargerBallCanonicalLateSupply F ε C1 C2 ∧
        strongCanonicalSupply F q.neckRadius ε C1 C2 ∧
        CompatibleCapsSupply F q records) :
    enhancedSurgeryFullExistence P g := by
  obtain ⟨S, F, q, κ, records, ε, C1, C2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    h13, h14, h15, h16, h17, h18, h19⟩ := hext
  exact enhanced_surgery_full_existence_of_chain hP3 hprof ⟨S, F, q, κ, records, ε, C1, C2, h1, h2, h3,
    h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    frontierCollarSupplyFull F q⟩

end DifferentialGeometry.RicciFlow.LongTime
