module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnhancedSuppliesFromAstra

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open Set Filter TopologicalSpace
open scoped Topology NNReal ContDiff Manifold

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

section StrongSupplyPack

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.RicciRestriction (metricScalarAt_restrictOpen)
open Set TopologicalSpace
open scoped _root_.Manifold ContDiff

variable {H : EventData.ObservedHistory.{u}} {first first' : Fin (H.eventCount + 1)}
  {hle : first ≤ Fin.last H.eventCount}

theorem regularOpenBackwardTrace_survivorDomain (hff : first ≤ first') :
    Nonempty (RegularOpenBackwardTrace H first'
      (H.backwardSurvivorDomain first (Fin.last H.eventCount) hle)) :=
  regularOpenBackwardTrace_iff_le_survivorDomain.2
    (H.backwardSurvivorDomain_mono_first hff)

theorem atStage_eq_backwardSurvivorMap (hff : first ≤ first')
    (E : RegularOpenBackwardTrace H first'
      (H.backwardSurvivorDomain first (Fin.last H.eventCount) hle))
    (j : Fin (H.eventCount + 1)) (hj : first' ≤ j) (hl : j ≤ Fin.last H.eventCount) :
    E.atStage j hj hl =
      H.backwardSurvivorMap first (Fin.last H.eventCount) hle j (hff.trans hj) hl := by
  funext x
  exact congrFun (H.backwardSurvivorMap_comp_inclusion_first (hfirst := hle)
    (hnext := Fin.le_last first') hff j hj hl) x

section flow

variable {s' : ℝ}
  {G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s'}
  {gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
    (H.backwardSurvivorDomain first (Fin.last H.eventCount) hle)}

private theorem s16c_pullback_at
    (hG : ∀ τ ∈ Icc (H.time (Fin.last H.eventCount)) H.horizon,
      G.flow.metric τ = H.stageMetric (Fin.last H.eventCount) τ)
    (hs' : H.horizon < s')
    (hslab : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc)
      (hl : j.succ ≤ Fin.last H.eventCount), ∀ τ ∈ Icc (H.time j.castSucc) (H.time j.succ),
        gflow τ = H.backwardSurvivorSlabMetric first (Fin.last H.eventCount) hle j hf hl τ)
    (hcur : ∀ τ ∈ Ico (H.time (Fin.last H.eventCount)) s',
      gflow τ = (G.flow.metric τ).restrictOpen
        (H.backwardSurvivorDomain first (Fin.last H.eventCount) hle))
    (m : Fin (H.eventCount + 1)) (hm : first ≤ m) {v : ℝ} (hmv : H.time m ≤ v)
    (hvh : v ≤ H.horizon) (hnext : ∀ i : Fin H.eventCount, m = i.castSucc → v < H.time i.succ) :
    gflow v = localPullMetric (H.stageMetric m v)
      (H.backwardSurvivorMap first (Fin.last H.eventCount) hle m hm (Fin.le_last _))
      (H.backwardSurvivorMap_isLocalDiffeomorph first _ hle m hm (Fin.le_last _)) := by
  rcases Fin.eq_castSucc_or_eq_last m with ⟨i, rfl⟩ | rfl
  · have hvi := hnext i rfl
    rw [hslab i hm (Fin.le_last _) v ⟨hmv, hvi.le⟩,
      H.backwardSurvivorSlabMetric_before first _ hle i hm (Fin.le_last _) hvi,
      EventData.ObservedHistory.stageMetric_castSucc_apply]
  · rw [hcur v ⟨hmv, hvh.trans_lt hs'⟩, hG v ⟨hmv, hvh⟩, ← localPullMetric_subtype_val]
    have hmap : H.backwardSurvivorMap first (Fin.last H.eventCount) hle (Fin.last H.eventCount)
        hm (Fin.le_last _) = Subtype.val :=
      funext fun z => H.backwardSurvivorMap_last first _ hle z
    apply SmoothRiemannianMetric.ext_inner
    intro z p q
    rw [localPullMetric_inner, localPullMetric_inner, hmap]

theorem survivorFlow_window
    (hG : ∀ τ ∈ Icc (H.time (Fin.last H.eventCount)) H.horizon,
      G.flow.metric τ = H.stageMetric (Fin.last H.eventCount) τ)
    (hs' : H.horizon < s')
    (hslab : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc)
      (hl : j.succ ≤ Fin.last H.eventCount), ∀ τ ∈ Icc (H.time j.castSucc) (H.time j.succ),
        gflow τ = H.backwardSurvivorSlabMetric first (Fin.last H.eventCount) hle j hf hl τ)
    (hcur : ∀ τ ∈ Ico (H.time (Fin.last H.eventCount)) s',
      gflow τ = (G.flow.metric τ).restrictOpen
        (H.backwardSurvivorDomain first (Fin.last H.eventCount) hle))
    (hff : first ≤ first')
    (E : RegularOpenBackwardTrace H first'
      (H.backwardSurvivorDomain first (Fin.last H.eventCount) hle))
    (v : Icc (0 : ℝ) H.horizon) (hv : first' ≤ H.activeStage v) :
    gflow v = localPullMetric (H.stageMetric (H.activeStage v) v)
      (E.atStage (H.activeStage v) hv (Fin.le_last _)) (E.atStage_isLocalDiffeomorph _ _ _) := by
  have hnext : ∀ i : Fin H.eventCount, H.activeStage v = i.castSucc →
      (v : ℝ) < H.time i.succ := by
    intro i hi
    have h1 : (H.activeStage v).val < H.eventCount := by
      rw [hi, Fin.val_castSucc]
      exact i.isLt
    have h2 := H.activeStage_before_next v h1
    have heq : (⟨(H.activeStage v).val + 1, by omega⟩ : Fin (H.eventCount + 1)) = i.succ :=
      Fin.ext (by simp [hi])
    rwa [heq] at h2
  rw [s16c_pullback_at hG hs' hslab hcur (H.activeStage v) (hff.trans hv)
    (H.activeStage_time_le v) v.2.2 hnext]
  apply SmoothRiemannianMetric.ext_inner
  intro z p q
  rw [localPullMetric_inner, localPullMetric_inner,
    atStage_eq_backwardSurvivorMap hff E (H.activeStage v) hv (Fin.le_last _)]

end flow

theorem strongNeckBranch_of_full (H : EventData.ObservedHistory.{u}) {s' : ℝ}
    {G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s'}
    {ε t : ℝ} {y : (H.stage (Fin.last H.eventCount)).Carrier}
    (hG : ∀ τ ∈ Icc (H.time (Fin.last H.eventCount)) t,
      G.flow.metric τ = H.stageMetric (Fin.last H.eventCount) τ)
    (ht : H.horizon = t)
    (hpos : 0 < metricScalarAt (H.stageMetric (Fin.last H.eventCount) t) y)
    (hfull : H.HistoryStrongNeckFull (Fin.last H.eventCount) G ε y t) :
    ∃ (U : Opens (H.stage (Fin.last H.eventCount)).Carrier) (hyU : y ∈ U)
      (a : Icc (0 : ℝ) H.horizon)
      (E : RegularOpenBackwardTrace H (H.activeStage a) U)
      (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := U)),
      (a : ℝ) = t - (metricScalarAt (H.stageMetric (Fin.last H.eventCount) t) y)⁻¹ ∧
      IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed
          (t - (metricScalarAt (H.stageMetric (Fin.last H.eventCount) t) y)⁻¹) t
          (sub_le_self _ (inv_nonneg.mpr hpos.le))) ∧
      (∀ v : Icc (0 : ℝ) H.horizon, ∀ hav : a ≤ v,
        S.metric v =
          localPullMetric (H.stageMetric (H.activeStage v) v)
            (E.atStage (H.activeStage v) (H.activeStage_mono hav) (Fin.le_last _))
            (E.atStage_isLocalDiffeomorph _ _ _)) ∧
      S.metric t = (H.stageMetric (Fin.last H.eventCount) t).restrictOpen U ∧
      Nonempty (StrongNeck S (Analysis.TimeInterval.RealTimeInterval.closed
          (t - (metricScalarAt (H.stageMetric (Fin.last H.eventCount) t) y)⁻¹) t
          (sub_le_self _ (inv_nonneg.mpr hpos.le))) ε ⟨y, hyU⟩ t) := by
  subst ht
  obtain ⟨first, hle, hts, gflow, htk, hfirst, hslab, hcur, hsol, z, rfl, ⟨nk⟩⟩ := hfull
  have hR0 := inv_nonneg.mpr nk.Q_pos.le
  have hs' : H.horizon < s' := (nk.time_domain ⟨sub_le_self _ hR0, le_rfl⟩).2
  have hGh : ∀ τ ∈ Icc (H.time (Fin.last H.eventCount)) H.horizon,
      G.flow.metric τ = H.stageMetric (Fin.last H.eventCount) τ := hG
  have hcurh : gflow H.horizon = (H.stageMetric (Fin.last H.eventCount) H.horizon).restrictOpen
      (H.backwardSurvivorDomain first (Fin.last H.eventCount) hle) := by
    rw [hcur _ ⟨htk, hs'⟩, hGh _ ⟨htk, le_rfl⟩]
  have hscal : metricScalarAt (gflow H.horizon) z =
      metricScalarAt (H.stageMetric (Fin.last H.eventCount) H.horizon) z.val := by
    rw [hcurh, metricScalarAt_restrictOpen]
  have hfirst' : H.time first ≤
      H.horizon - (metricScalarAt (H.stageMetric (Fin.last H.eventCount) H.horizon) z.val)⁻¹ := by
    have hG' : G.flow.scalar H.horizon z.val =
        metricScalarAt (H.stageMetric (Fin.last H.eventCount) H.horizon) z.val := by
      change metricScalarAt (G.flow.metric H.horizon) z.val = _
      rw [hGh _ ⟨htk, le_rfl⟩]
    rw [← hG']
    exact hfirst
  let a : Icc (0 : ℝ) H.horizon :=
    ⟨_, (H.time_nonneg first).trans hfirst', sub_le_self _ (inv_nonneg.mpr hpos.le)⟩
  have hfa : first ≤ H.activeStage a := H.le_activeStage a first hfirst'
  obtain ⟨E⟩ := regularOpenBackwardTrace_survivorDomain (hle := hle) hfa
  refine ⟨H.backwardSurvivorDomain first (Fin.last H.eventCount) hle, z.2, a, E,
    ⟨gflow⟩, rfl, ?_, fun v hav => survivorFlow_window hGh hs' hslab hcur hfa E v
      (H.activeStage_mono hav), hcurh, ⟨nk.ofMetricEq (fun _ => rfl) ?_⟩⟩
  · exact isSolutionOn_timeRestrict hsol
      (fun r hr => ⟨hfirst'.trans hr.1, hr.2.trans_lt hs'⟩)
      (fun r hr => ⟨hfirst'.trans_lt hr.1, hr.2.trans hs'⟩)
  · intro r hr
    change r ∈ Icc (H.horizon - (metricScalarAt (gflow H.horizon) z)⁻¹) H.horizon at hr
    rw [hscal] at hr
    exact hr

end StrongSupplyPack

theorem strongCanonicalSupply_of_pointwise_full {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ρ : ℝ → ℝ} {ε C1 C2 : ℝ}
    (hfull : ∃ T : ℝ, ∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ x : s.stage.Carrier, (ρ s.time ^ 2)⁻¹ < metricScalarAt s.metric x →
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness s.metric ε C1 C2 x,
        W.capTubeHasNeckChart ε ∧
        ∀ nk, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck nk →
          ∃ (s' : ℝ)
            (G : s.stage.IncomingSlab (s.history.time (Fin.last s.history.eventCount)) s'),
            (∀ τ ∈ Icc (s.history.time (Fin.last s.history.eventCount)) s.time,
              G.flow.metric τ = s.history.stageMetric (Fin.last s.history.eventCount) τ) ∧
            s.history.HistoryStrongNeckFull (Fin.last s.history.eventCount) G ε x s.time) :
    strongCanonicalSupply F ρ ε C1 C2 := by
  obtain ⟨T, hT⟩ := hfull
  refine ⟨T, fun s hs x hR => ?_⟩
  obtain ⟨W, hW, hneck⟩ := hT s hs x hR
  refine ⟨W, hW, fun nk hnk => ?_⟩
  obtain ⟨s', G, hG, hF⟩ := hneck nk hnk
  exact strongNeckBranch_of_full s.history hG rfl
    (lt_of_le_of_lt (inv_nonneg.mpr (sq_nonneg _)) hR) hF

theorem strongCanonicalSupply_of_towerFull {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ρ : ℝ → ℝ} {ε C1 C2 : ℝ}
    (hfull : ∃ T : ℝ, ∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ x : s.stage.Carrier, (ρ s.time ^ 2)⁻¹ < metricScalarAt s.metric x →
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness s.metric ε C1 C2 x,
        W.capTubeHasNeckChart ε ∧
        ∀ nk, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck nk →
          ∃ (s' : ℝ)
            (G : s.stage.IncomingSlab (s.history.time (Fin.last s.history.eventCount)) s'),
            (∀ τ ∈ Icc (s.history.time (Fin.last s.history.eventCount)) s.time,
              G.flow.metric τ = s.history.stageMetric (Fin.last s.history.eventCount) τ) ∧
            s.history.HistoryStrongNeckFull (Fin.last s.history.eventCount) G ε x s.time) :
    StrongCanonicalSupply F ρ ε C1 C2 :=
  strongCanonicalSupply_of_backwardTrace (strongCanonicalSupply_of_pointwise_full hfull)

theorem a12Enhanced_of_chain_towerFull {pBase : CutoffParameters}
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
        (∃ T : ℝ, ∀ s : RegularSlice F.observation, T ≤ s.time →
          ∀ x : s.stage.Carrier, (q.neckRadius s.time ^ 2)⁻¹ < metricScalarAt s.metric x →
          ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness s.metric ε C1 C2 x,
            W.capTubeHasNeckChart ε ∧
            ∀ nk, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck nk →
              ∃ (s' : ℝ)
                (G : s.stage.IncomingSlab (s.history.time (Fin.last s.history.eventCount)) s'),
                (∀ τ ∈ Icc (s.history.time (Fin.last s.history.eventCount)) s.time,
                  G.flow.metric τ =
                    s.history.stageMetric (Fin.last s.history.eventCount) τ) ∧
                s.history.HistoryStrongNeckFull (Fin.last s.history.eventCount) G ε x
                  s.time) ∧
        CompatibleCapsSupply F q records ∧ FrontierCollarSupply F q) :
    enhancedSurgeryExistence P g := by
  obtain ⟨S, F, q, κ, records, ε, C1, C2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    h13, h14, h15, h16, h17, hfull, h19, h20⟩ := hext
  exact a12Enhanced_of_chain hP3 hprof ⟨S, F, q, κ, records, ε, C1, C2, h1, h2, h3, h4,
    h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    strongCanonicalSupply_of_pointwise_full hfull, h19, h20⟩

end DifferentialGeometry.RicciFlow.LongTime
