import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.EnhancedSuppliesFromAstraC11P2
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.External.StrongNeckFullC12X
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorAction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.StrongNeckPullbackTransport

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness (metricScalarAt_restrictOpen)
open Set TopologicalSpace
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {H : ObservedHistory.{u}} {first first' : Fin (H.eventCount + 1)}
  {hle : first ≤ Fin.last H.eventCount}

theorem regularOpenBackwardTrace_survivorDomain_C12X (hff : first ≤ first') :
    Nonempty (RegularOpenBackwardTrace_C11E H first'
      (H.backwardSurvivorDomain first (Fin.last H.eventCount) hle)) :=
  regularOpenBackwardTrace_iff_le_survivorDomain_C11P2.2
    (H.backwardSurvivorDomain_mono_first hff)

theorem atStage_eq_backwardSurvivorMap_C12X (hff : first ≤ first')
    (E : RegularOpenBackwardTrace_C11E H first'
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
  {gflow : ℝ → SmoothRiemannianMetric ThreeModel
    (H.backwardSurvivorDomain first (Fin.last H.eventCount) hle)}

private theorem s16c_pullback_at
    (hG : ∀ τ ∈ Icc (H.time (Fin.last H.eventCount)) H.horizon,
      G.flow.base.metric τ = H.stageMetric (Fin.last H.eventCount) τ)
    (hs' : H.horizon < s')
    (hslab : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc)
      (hl : j.succ ≤ Fin.last H.eventCount), ∀ τ ∈ Icc (H.time j.castSucc) (H.time j.succ),
        gflow τ = H.backwardSurvivorSlabMetric first (Fin.last H.eventCount) hle j hf hl τ)
    (hcur : ∀ τ ∈ Ico (H.time (Fin.last H.eventCount)) s',
      gflow τ = (G.flow.base.metric τ).restrictOpen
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
      ObservedHistory.stageMetric_castSucc_apply]
  · rw [hcur v ⟨hmv, hvh.trans_lt hs'⟩, hG v ⟨hmv, hvh⟩, ← localPullMetric_subtype_val]
    have hmap : H.backwardSurvivorMap first (Fin.last H.eventCount) hle (Fin.last H.eventCount)
        hm (Fin.le_last _) = Subtype.val :=
      funext fun z => H.backwardSurvivorMap_last first _ hle z
    apply SmoothRiemannianMetric.ext_inner
    intro z p q
    rw [localPullMetric_inner, localPullMetric_inner, hmap]

theorem survivorFlow_window_C12X
    (hG : ∀ τ ∈ Icc (H.time (Fin.last H.eventCount)) H.horizon,
      G.flow.base.metric τ = H.stageMetric (Fin.last H.eventCount) τ)
    (hs' : H.horizon < s')
    (hslab : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc)
      (hl : j.succ ≤ Fin.last H.eventCount), ∀ τ ∈ Icc (H.time j.castSucc) (H.time j.succ),
        gflow τ = H.backwardSurvivorSlabMetric first (Fin.last H.eventCount) hle j hf hl τ)
    (hcur : ∀ τ ∈ Ico (H.time (Fin.last H.eventCount)) s',
      gflow τ = (G.flow.base.metric τ).restrictOpen
        (H.backwardSurvivorDomain first (Fin.last H.eventCount) hle))
    (hff : first ≤ first')
    (E : RegularOpenBackwardTrace_C11E H first'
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
    atStage_eq_backwardSurvivorMap_C12X hff E (H.activeStage v) hv (Fin.le_last _)]

end flow

theorem strongNeckV2Branch_of_full_C12X (H : ObservedHistory.{u}) {s' : ℝ}
    {G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s'}
    {ε t : ℝ} {y : (H.stage (Fin.last H.eventCount)).Carrier}
    (hG : ∀ τ ∈ Icc (H.time (Fin.last H.eventCount)) t,
      G.flow.base.metric τ = H.stageMetric (Fin.last H.eventCount) τ)
    (ht : H.horizon = t)
    (hpos : 0 < metricScalarAt (H.stageMetric (Fin.last H.eventCount) t) y)
    (hfull : H.HistoryStrongNeckFull_C12X (Fin.last H.eventCount) G ε y t) :
    ∃ (U : Opens (H.stage (Fin.last H.eventCount)).Carrier) (hyU : y ∈ U)
      (a : Icc (0 : ℝ) H.horizon)
      (E : RegularOpenBackwardTrace_C11E H (H.activeStage a) U)
      (S : SolutionOn (I := ThreeModel) (M := U)
        (RealTimeInterval.closed
          (t - (metricScalarAt (H.stageMetric (Fin.last H.eventCount) t) y)⁻¹) t
          (sub_le_self _ (inv_nonneg.mpr hpos.le)))),
      (a : ℝ) = t - (metricScalarAt (H.stageMetric (Fin.last H.eventCount) t) y)⁻¹ ∧
      IsSolutionOn S ∧
      (∀ v : Icc (0 : ℝ) H.horizon, ∀ hav : a ≤ v,
        S.base.metric v =
          localPullMetric (H.stageMetric (H.activeStage v) v)
            (E.atStage (H.activeStage v) (H.activeStage_mono hav) (Fin.le_last _))
            (E.atStage_isLocalDiffeomorph _ _ _)) ∧
      S.base.metric t = (H.stageMetric (Fin.last H.eventCount) t).restrictOpen U ∧
      Nonempty (StrongNeck S ε ⟨y, hyU⟩ t) := by
  subst ht
  obtain ⟨first, hle, hts, gflow, htk, hfirst, hslab, hcur, hsol, z, rfl, ⟨nk⟩⟩ := hfull
  have hR0 := inv_nonneg.mpr nk.Q_pos.le
  have hs' : H.horizon < s' := (nk.time_domain ⟨sub_le_self _ hR0, le_rfl⟩).2
  have hGh : ∀ τ ∈ Icc (H.time (Fin.last H.eventCount)) H.horizon,
      G.flow.base.metric τ = H.stageMetric (Fin.last H.eventCount) τ := hG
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
      change metricScalarAt (G.flow.base.metric H.horizon) z.val = _
      rw [hGh _ ⟨htk, le_rfl⟩]
    rw [← hG']
    exact hfirst
  let a : Icc (0 : ℝ) H.horizon :=
    ⟨_, (H.time_nonneg first).trans hfirst', sub_le_self _ (inv_nonneg.mpr hpos.le)⟩
  have hfa : first ≤ H.activeStage a := H.le_activeStage a first hfirst'
  obtain ⟨E⟩ := regularOpenBackwardTrace_survivorDomain_C12X (hle := hle) hfa
  refine ⟨H.backwardSurvivorDomain first (Fin.last H.eventCount) hle, z.2, a, E,
    ⟨⟨gflow⟩⟩, rfl, ?_, fun v hav => survivorFlow_window_C12X hGh hs' hslab hcur hfa E v
      (H.activeStage_mono hav), hcurh, ⟨nk.ofMetricEq (fun _ => rfl) ?_⟩⟩
  · exact isSolutionOn_timeRestrict hsol
      (fun r hr => ⟨hfirst'.trans hr.1, hr.2.trans_lt hs'⟩)
      (fun r hr => ⟨hfirst'.trans_lt hr.1, hr.2.trans hs'⟩)
  · intro r hr
    change r ∈ Icc (H.horizon - (metricScalarAt (gflow H.horizon) z)⁻¹) H.horizon at hr
    rw [hscal] at hr
    exact hr

end DifferentialGeometry.RicciFlow.LongTime
