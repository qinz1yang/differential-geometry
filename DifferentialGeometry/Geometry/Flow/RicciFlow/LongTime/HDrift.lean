module

public import DifferentialGeometry.Geometry.Collapse.InducedVolumeComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.FlowlineUnique
public import DifferentialGeometry.Analysis.Calculus.DyadicSmoothing
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.ExteriorWindowBasic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StageLift
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MetricPullbackErrorCore
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.NearIso
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.OpenStep
public import DifferentialGeometry.Topology.Order.IntervalInduction

public section
section x_descaf_design_110_21

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false

noncomputable section
open Set Filter Topology DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology
open Manifold DifferentialGeometry.RicciFlow.LongTime DifferentialGeometry.RicciFlow.LongTime DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
universe u

private theorem continuous_cast {A B : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (h : A = B) :
    Continuous (cast (congrArg DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.Carrier h)) := by
  subst h
  exact continuous_id

section Patch

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {Hold : FiniteVolumeHyperbolicModel.{u}} {start : ℝ} {α : ℝ → ℝ}
  {Ω : TopologicalSpace.Opens (ℝ × Hold.Carrier)}
  {mold : ∀ t : ℝ, start ≤ t → Hold.Carrier → (postStage F.observation t).Carrier}
  {t₀ : ℝ} {x₀ : Hold.Carrier}

theorem liftMap_map_eq_mold (p : PersistentModelPatch F Hold start α (sourceSlice Ω) mold t₀ x₀)
    (τ : Icc (0 : ℝ) (F.tower.history p.n).horizon) (hτ : (τ : ℝ) ∈ Ioo p.a p.b)
    (hT : start ≤ (τ : ℝ)) {x : Hold.Carrier} (hx : x ∈ p.neighborhood) :
    liftMap (F := F) p.n p.first p.last p.ordered τ (p.stages τ hτ).1 (p.stages τ hτ).2
      (p.map ((τ : ℝ), x)) = mold τ hT x :=
  eq_of_heq ((liftMap_heq (F := F) p.n p.first p.last p.ordered τ (p.stages τ hτ).1
    (p.stages τ hτ).2 (p.map ((τ : ℝ), x))).symm.trans (p.agrees τ hτ hT x hx))

theorem liftMap_continuous (p : PersistentModelPatch F Hold start α (sourceSlice Ω) mold t₀ x₀)
    (τ : Icc (0 : ℝ) (F.tower.history p.n).horizon) (hτ : (τ : ℝ) ∈ Ioo p.a p.b) :
    Continuous (liftMap (F := F) p.n p.first p.last p.ordered τ (p.stages τ hτ).1 (p.stages τ hτ).2) :=
  (continuous_cast (postStage_eq_stage_active F.observation p.n τ).symm).comp
    (contMDiff_survivorMap (F.tower.history p.n).toHistory p.first p.last p.ordered _ _ _).continuous

theorem patch_flowline2 (p : PersistentModelPatch F Hold start α (sourceSlice Ω) mold t₀ x₀)
    (y : (F.tower.history p.n).toHistory.backwardSurvivorDomain p.first p.last p.ordered)
    (W : Set ℝ) (w₀ : ∀ s : ℝ, s ∈ W → (postStage F.observation s).Carrier) :
    ∃ w₂ : ∀ s : ℝ, s ∈ W → (postStage F.observation s).Carrier,
      (∀ (τ : Icc (0 : ℝ) (F.tower.history p.n).horizon) (hτ : (τ : ℝ) ∈ Ioo p.a p.b)
        (hτW : (τ : ℝ) ∈ W),
        w₂ τ hτW = liftMap (F := F) p.n p.first p.last p.ordered τ (p.stages τ hτ).1
          (p.stages τ hτ).2 y) ∧
      (∀ s : ℝ, p.a < s → s < p.b → ∃ (n : ℕ) (first last : Fin ((F.tower.history n).eventCount + 1))
          (ordered : first ≤ last) (a b : ℝ) (_ : a < s) (_ : s < b)
          (_ : b ≤ (F.tower.history n).horizon)
          (stages : ∀ r : Icc (0 : ℝ) (F.tower.history n).horizon, (r : ℝ) ∈ Ioo a b →
            first ≤ (F.tower.history n).toHistory.activeStage r ∧
              (F.tower.history n).toHistory.activeStage r ≤ last)
          (y : (F.tower.history n).toHistory.backwardSurvivorDomain first last ordered),
          ∀ (r : Icc (0 : ℝ) (F.tower.history n).horizon) (hr : (r : ℝ) ∈ Ioo a b) (hrW : (r : ℝ) ∈ W),
            HEq ((F.tower.history n).toHistory.backwardSurvivorMap first last ordered
              ((F.tower.history n).toHistory.activeStage r) (stages r hr).1 (stages r hr).2 y)
              (w₂ r hrW)) := by
  classical
  let w₂ : ∀ s : ℝ, s ∈ W → (postStage F.observation s).Carrier := fun s hsW =>
    if h : s ∈ Ioo p.a p.b then
      liftMap (F := F) p.n p.first p.last p.ordered
        ⟨s, p.a_nonneg.trans h.1.le, h.2.le.trans p.horizon⟩
        (p.stages ⟨s, p.a_nonneg.trans h.1.le, h.2.le.trans p.horizon⟩ h).1
        (p.stages ⟨s, p.a_nonneg.trans h.1.le, h.2.le.trans p.horizon⟩ h).2 y
    else w₀ s hsW
  have hval : ∀ (τ : Icc (0 : ℝ) (F.tower.history p.n).horizon) (hτ : (τ : ℝ) ∈ Ioo p.a p.b)
      (hτW : (τ : ℝ) ∈ W), w₂ τ hτW = liftMap (F := F) p.n p.first p.last p.ordered τ
        (p.stages τ hτ).1 (p.stages τ hτ).2 y := by
    intro τ hτ hτW
    change (if h : (τ : ℝ) ∈ Ioo p.a p.b then _ else _) = _
    simp only [hτ, ↓reduceDIte]
  refine ⟨w₂, hval, ?_⟩
  intro s hsa hsb
  refine ⟨p.n, p.first, p.last, p.ordered, p.a, p.b, hsa, hsb, p.horizon, p.stages, y, ?_⟩
  intro r hr hrW
  rw [hval r hr hrW]
  exact liftMap_heq (F := F) p.n p.first p.last p.ordered r (p.stages r hr).1 (p.stages r hr).2 y

end Patch

theorem closed_step {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (Hold : FiniteVolumeHyperbolicModel.{u}) (start : ℝ) (hstart : 0 < start)
    (mold : ∀ t : ℝ, start ≤ t → Hold.Carrier → (postStage F.observation t).Carrier)
    (α : ℝ → ℝ) (Ω : TopologicalSpace.Opens (ℝ × Hold.Carrier))
    (hball : ∀ t, start ≤ t →
      riemannianBallOf Hold.metric Hold.basepoint (2 * (α t)⁻¹) ⊆ sourceSlice Ω t)
    (hpatch : ∀ t (_ : start ≤ t), ∀ x ∈ sourceSlice Ω t,
      Nonempty (PersistentModelPatch F Hold start α (sourceSlice Ω) mold t x))
    (R r : ℝ) (hr : start ≤ r) (hRα : ∀ s, r ≤ s → R < 2 * (α s)⁻¹)
    (t : ℝ) (W : Set ℝ) (w : ∀ s : ℝ, s ∈ W → (postStage F.observation s).Carrier) (hW : Icc r t ⊆ W)
    (hlift : ∀ s ∈ Icc r t, ∃ (n : ℕ) (first last : Fin ((F.tower.history n).eventCount + 1))
          (ordered : first ≤ last) (a b : ℝ) (_ : a < s) (_ : s < b)
          (_ : b ≤ (F.tower.history n).horizon)
          (stages : ∀ r : Icc (0 : ℝ) (F.tower.history n).horizon, (r : ℝ) ∈ Ioo a b →
            first ≤ (F.tower.history n).toHistory.activeStage r ∧
              (F.tower.history n).toHistory.activeStage r ≤ last)
          (y : (F.tower.history n).toHistory.backwardSurvivorDomain first last ordered),
          ∀ (r : Icc (0 : ℝ) (F.tower.history n).horizon) (hr : (r : ℝ) ∈ Ioo a b) (hrW : (r : ℝ) ∈ W),
            HEq ((F.tower.history n).toHistory.backwardSurvivorMap first last ordered
              ((F.tower.history n).toHistory.activeStage r) (stages r hr).1 (stages r hr).2 y)
              (w r hrW))
    {s : ℝ} (hs : s ∈ Icc r t) (q' : Hold.Carrier) (ρ : ℝ)
    (hρ : riemannianClosedBallOf Hold.metric q' ρ ⊆ riemannianBallOf Hold.metric Hold.basepoint R)
    (σ : ℕ → ℝ) (hσs : ∀ k, s < σ k) (hσt : ∀ k, σ k ≤ t) (hσlim : Tendsto σ atTop (nhds s))
    (x : ℕ → Hold.Carrier)
    (hxm : ∀ k, mold (σ k) (hr.trans (hs.1.trans (hσs k).le)) (x k) =
      w (σ k) (hW ⟨hs.1.trans (hσs k).le, hσt k⟩))
    (D : ℕ → ℝ) (D' : ℝ) (hD : Tendsto D atTop (nhds D')) (hDρ : ∀ k, D k ≤ ρ)
    (hxd : ∀ k, riemannianEDistOf Hold.metric q' (x k) ≤ ENNReal.ofReal (D k)) :
    ∃ x' : Hold.Carrier, mold s (hr.trans hs.1) x' = w s (hW hs) ∧
      riemannianEDistOf Hold.metric q' x' ≤ ENNReal.ofReal D' := by
  have hss : start ≤ s := hr.trans hs.1
  have hs0 : 0 < s := hstart.trans_le hss
  have hK := Hold.complete.closedEBall_isCompact q' ρ
  have hxK : ∀ k, x k ∈ riemannianClosedBallOf Hold.metric q' ρ := fun k =>
    (hxd k).trans (ENNReal.ofReal_le_ofReal (hDρ k))
  obtain ⟨a, haK, hxφ⟩ := hK.exists_mapClusterPt_of_frequently (l := atTop) (f := x)
    (Filter.Eventually.frequently (Filter.Eventually.of_forall hxK))
  have hda : riemannianEDistOf Hold.metric q' a ≤ ENNReal.ofReal D' := by
    by_contra hcon
    rw [not_le] at hcon
    obtain ⟨c, hc1, hc2⟩ := exists_between hcon
    have hctop : c ≠ ⊤ := ne_top_of_lt hc2
    have hcr : c = ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hctop).symm
    have hD'c : D' < c.toReal := by
      rw [hcr] at hc1
      exact (ENNReal.ofReal_lt_ofReal_iff'.1 hc1).1
    have hev : ∀ᶠ k in atTop, x k ∈ riemannianClosedBallOf Hold.metric q' c.toReal := by
      filter_upwards [hD.eventually (gt_mem_nhds hD'c)] with k hk
      exact (hxd k).trans (ENNReal.ofReal_le_ofReal hk.le)
    have hmem := (Geometry.Metric.isClosed_riemannianClosedBallOf Hold.metric q' c.toReal).mem_of_mapClusterPt
      hxφ hev
    have : riemannianEDistOf Hold.metric q' a ≤ c := by
      have h1 : riemannianEDistOf Hold.metric q' a ≤ ENNReal.ofReal c.toReal := hmem
      rwa [← hcr] at h1
    exact absurd (this.trans_lt hc2) (lt_irrefl _)
  have hB := DifferentialGeometry.riemannianBallOf_mono Hold.metric Hold.basepoint (hRα s hs.1).le (hρ haK)
  obtain ⟨p⟩ := hpatch s hss a (hball s hss hB)
  have hsab : s ∈ Ioo p.a p.b := ⟨p.before, p.after⟩
  let τs : Icc (0 : ℝ) (F.tower.history p.n).horizon :=
    ⟨s, p.a_nonneg.trans hsab.1.le, hsab.2.le.trans p.horizon⟩
  let Fm : ℝ × Hold.Carrier → (postStage F.observation s).Carrier := fun q =>
    liftMap (F := F) p.n p.first p.last p.ordered τs (p.stages τs hsab).1 (p.stages τs hsab).2 (p.map q)
  have hk3 : ∀ k, σ k ∈ Ioo p.a p.b → x k ∈ p.neighborhood → w s (hW hs) = Fm (σ k, x k) := by
    intro k hk1 hk2
    obtain ⟨w₂, hw₂val, hw₂lift⟩ := patch_flowline2 p (p.map (σ k, x k)) W w
    have hσk := hσs k
    have hIcc : Icc s (σ k) ⊆ W := fun u hu => hW ⟨hs.1.trans hu.1, hu.2.trans (hσt _)⟩
    have hab : ∀ u ∈ Icc s (σ k), u ∈ Ioo p.a p.b := fun u hu =>
      ⟨lt_of_lt_of_le p.before hu.1, lt_of_le_of_lt hu.2 hk1.2⟩
    have hfl := flowline_unique_Icc F W w w₂ s (σ k) hs0 hσk.le hIcc
      (fun u hu => hlift u ⟨hs.1.trans hu.1, hu.2.trans (hσt _)⟩)
      (fun u hu => hw₂lift u (hab u hu).1 (hab u hu).2)
      (by
        rw [hw₂val ⟨σ k, p.a_nonneg.trans hk1.1.le, hk1.2.le.trans p.horizon⟩ hk1 (hIcc ⟨hσk.le, le_rfl⟩)]
        rw [liftMap_map_eq_mold p ⟨σ k, p.a_nonneg.trans hk1.1.le, hk1.2.le.trans p.horizon⟩ hk1
          (hr.trans (hs.1.trans hσk.le)) hk2]
        exact (hxm k).symm)
    rw [hfl s ⟨le_rfl, hσk.le⟩, hw₂val τs hsab (hIcc ⟨le_rfl, hσk.le⟩)]
  have hmapc : ContinuousAt p.map (s, a) :=
    (p.smooth.contMDiffAt ((isOpen_Ioo.prod p.neighborhood.isOpen).mem_nhds
      ⟨hsab, p.mem_neighborhood⟩)).continuousAt
  have hFc : ContinuousAt Fm (s, a) :=
    ((liftMap_continuous p τs hsab).continuousAt).comp hmapc
  have hall : ∀ V ∈ nhds (Fm (s, a)), w s (hW hs) ∈ V := by
    intro V hV
    obtain ⟨U1, hU1, U2, hU2, hsub⟩ := mem_nhds_prod_iff.1 (hFc.preimage_mem_nhds hV)
    have hev1 : ∀ᶠ k in atTop, σ k ∈ U1 ∩ Ioo p.a p.b :=
      hσlim.eventually (inter_mem hU1 (isOpen_Ioo.mem_nhds hsab))
    have hfr : ∃ᶠ k in atTop, x k ∈ U2 ∩ (p.neighborhood : Set Hold.Carrier) :=
      mapClusterPt_iff_frequently.1 hxφ _ (inter_mem hU2 (p.neighborhood.isOpen.mem_nhds p.mem_neighborhood))
    obtain ⟨k, hk1, hk2⟩ := (hev1.and_frequently hfr).exists
    rw [hk3 k hk1.2 hk2.2]
    exact hsub ⟨hk1.1, hk2.1⟩
  have hz : Fm (s, a) = w s (hW hs) := by
    refine eq_of_nhds_neBot (Filter.neBot_of_le (le_inf ?_ (pure_le_nhds (w s (hW hs)))))
    exact (pure_le_iff.2 hall : pure (w s (hW hs)) ≤ nhds (Fm (s, a)))
  refine ⟨a, ?_, hda⟩
  rw [← hz]
  exact (liftMap_map_eq_mold p τs hsab hss p.mem_neighborhood).symm

end DifferentialGeometry.RicciFlow.LongTime
end
end x_descaf_design_110_21

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false

noncomputable section
open Set Filter Topology DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology
open Manifold DifferentialGeometry.RicciFlow.LongTime DifferentialGeometry.RicciFlow.LongTime DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
universe u

protected theorem ball_add (Hold : FiniteVolumeHyperbolicModel.{u}) (Rold : ℝ) {q' : Hold.Carrier}
    (hq' : q' ∈ riemannianBallOf Hold.metric Hold.basepoint Rold) {ρ : ℝ} (hρ : ρ ≤ 1 / 2) :
    riemannianClosedBallOf Hold.metric q' ρ ⊆ riemannianBallOf Hold.metric Hold.basepoint (Rold + 1 / 2) := by
  intro y hy
  have hR0 : 0 < Rold := ENNReal.ofReal_pos.mp (lt_of_le_of_lt (by simp) hq')
  have h1 := riemannianEDistOf_triangle Hold.metric Hold.basepoint q' y
  have h2 : riemannianEDistOf Hold.metric Hold.basepoint q' + riemannianEDistOf Hold.metric q' y <
      ENNReal.ofReal Rold + ENNReal.ofReal ρ :=
    ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hy) hq' hy
  have h3 : ENNReal.ofReal Rold + ENNReal.ofReal ρ ≤ ENNReal.ofReal (Rold + 1 / 2) :=
    calc ENNReal.ofReal Rold + ENNReal.ofReal ρ ≤ ENNReal.ofReal Rold + ENNReal.ofReal (1 / 2) :=
          add_le_add le_rfl (ENNReal.ofReal_le_ofReal hρ)
      _ = ENNReal.ofReal (Rold + 1 / 2) := (ENNReal.ofReal_add hR0.le (by norm_num)).symm
  exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)

theorem hdrift_one {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (Hold : FiniteVolumeHyperbolicModel.{u}) (start : ℝ) (hstart : 0 < start) (K : ℕ)
    (mold : ∀ t : ℝ, start ≤ t → Hold.Carrier → (postStage F.observation t).Carrier)
    (α : ℝ → ℝ) (Ω : TopologicalSpace.Opens (ℝ × Hold.Carrier))
    (hαpos : ∀ t, start ≤ t → 0 < α t) (hanti : AntitoneOn α (Ici start))
    (hαlim : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t, T ≤ t → α t < ε)
    (hsm : ∀ t (ht : start ≤ t), ContMDiffOn (𝓡 3) (𝓡 3) ∞ (mold t ht) (sourceSlice Ω t))
    (hemb : ∀ t (ht : start ≤ t),
      IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : sourceSlice Ω t => mold t ht x))
    (hball : ∀ t, start ≤ t →
      riemannianBallOf Hold.metric Hold.basepoint (2 * (α t)⁻¹) ⊆ sourceSlice Ω t)
    (hck : ∀ t (ht : start ≤ t), ∀ k : ℕ, k ≤ max K ⌈(α t)⁻¹⌉₊ →
      ∀ p ∈ riemannianBallOf Hold.metric Hold.basepoint (2 * (α t)⁻¹),
        Geometry.Hyperbolic.ckErr Hold (postMetric F.observation t) t⁻¹ (mold t ht) k p < α t)
    (hpatch : ∀ t (_ : start ≤ t), ∀ x ∈ sourceSlice Ω t,
      Nonempty (PersistentModelPatch F Hold start α (sourceSlice Ω) mold t x))
    (Rold : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ T0 : ℝ, ∀ (r t : ℝ) (hri : start ≤ r) (hti : start ≤ t),
        T0 ≤ r → ∀ (hrt : r ≤ t), t ≤ 2 * r →
        ∀ q' ∈ riemannianBallOf Hold.metric Hold.basepoint Rold,
        ∀ (W : Set ℝ) (w : ∀ s : ℝ, s ∈ W → (postStage F.observation s).Carrier) (hW : Icc r t ⊆ W),
        (∀ s ∈ Icc r t, ∃ (n : ℕ) (first last : Fin ((F.tower.history n).eventCount + 1))
          (ordered : first ≤ last) (a b : ℝ) (_ : a < s) (_ : s < b)
          (_ : b ≤ (F.tower.history n).horizon)
          (stages : ∀ r : Icc (0 : ℝ) (F.tower.history n).horizon, (r : ℝ) ∈ Ioo a b →
            first ≤ (F.tower.history n).toHistory.activeStage r ∧
              (F.tower.history n).toHistory.activeStage r ≤ last)
          (y : (F.tower.history n).toHistory.backwardSurvivorDomain first last ordered),
          ∀ (r : Icc (0 : ℝ) (F.tower.history n).horizon) (hr : (r : ℝ) ∈ Ioo a b) (hrW : (r : ℝ) ∈ W),
            HEq ((F.tower.history n).toHistory.backwardSurvivorMap first last ordered
              ((F.tower.history n).toHistory.activeStage r) (stages r hr).1 (stages r hr).2 y)
              (w r hrW)) →
        w t (hW ⟨hrt, le_rfl⟩) = mold t hti q' →
        riemannianEDistOf (scaleMetric r⁻¹ (inv_pos.mpr (hstart.trans_le hri)) (postMetric F.observation r))
          (mold r hri q') (w r (hW ⟨le_rfl, hrt⟩)) < ENNReal.ofReal ε := by
  obtain ⟨T1, hT1⟩ := nearIso F Hold K start hstart mold α Ω hαpos hαlim hsm hemb hball hck
    (Rold + 1 / 2) (1 / 2) (by norm_num)
  obtain ⟨Tα, hTα⟩ := hαlim (min (min (1 / 4) (ε / 4)) (1 / (|Rold| + 1))) (by positivity)
  refine ⟨max (max T1 Tα) start, ?_⟩
  intro r t hri hti hT0 hrt htr q' hq' W w hW hlift hwt
  have hT1r : T1 ≤ r := (le_max_left _ _).trans ((le_max_left _ _).trans hT0)
  have hTαr : Tα ≤ r := (le_max_right _ _).trans ((le_max_left _ _).trans hT0)
  have hαs : ∀ s, r ≤ s → α s < min (min (1 / 4) (ε / 4)) (1 / (|Rold| + 1)) := fun s hs =>
    hTα s (hTαr.trans hs)
  have hα14 : ∀ s, r ≤ s → α s < 1 / 4 := fun s hs =>
    (hαs s hs).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hα12 : ∀ s, r ≤ s → α s < 1 / 2 := fun s hs => (hα14 s hs).trans (by norm_num)
  have hRα : ∀ s, r ≤ s → Rold + 1 / 2 < 2 * (α s)⁻¹ := by
    intro s hs
    have hα0 := hαpos s (hri.trans hs)
    have hαR : α s < 1 / (|Rold| + 1) := (hαs s hs).trans_le (min_le_right _ _)
    have h1 : |Rold| + 1 < (α s)⁻¹ := by
      rw [lt_inv_comm₀ (by positivity) hα0]
      simpa [one_div] using hαR
    have := le_abs_self Rold
    have hpos : 0 < (α s)⁻¹ := inv_pos.mpr hα0
    linarith only [h1, this, hpos]
  have hck0 : ∀ t (ht : start ≤ t), ∀ q ∈ riemannianBallOf Hold.metric Hold.basepoint (2 * (α t)⁻¹),
      Geometry.Hyperbolic.ckErr Hold (postMetric F.observation t) t⁻¹ (mold t ht) 0 q < α t :=
    fun t ht q hq => hck t ht 0 (Nat.zero_le _) q hq
  have hrpos : 0 < r := hstart.trans_le hri
  have hαr0 := hαpos r hri
  have hαr14 := hα14 r le_rfl
  have hlog2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set ρ : ℝ := 2 * α r * Real.log 2 with hρdef
  have hρ12 : ρ < 1 / 2 := by
    calc
      ρ = 2 * α r * Real.log 2 := hρdef
      _ < 2 * α r * 1 := mul_lt_mul_of_pos_left hlog2 (mul_pos (by norm_num) hαr0)
      _ < 1 / 2 := by linarith only [hαr14]
  have hρ0 : 0 ≤ ρ := by positivity
  have hρR := LongTime.ball_add Hold Rold hq' hρ12.le
  let S : Set ℝ := {s | ∃ (hs : s ∈ Icc r t) (x : Hold.Carrier),
    mold s (hri.trans hs.1) x = w s (hW hs) ∧
    riemannianEDistOf Hold.metric q' x ≤ ENNReal.ofReal (2 * α r * Real.log (t / s))}
  have hlogle : ∀ s ∈ Icc r t, Real.log (t / s) ≤ Real.log 2 := fun s hs =>
    Real.log_le_log (div_pos (hrpos.trans_le (hs.1.trans hs.2)) (hrpos.trans_le hs.1))
      ((div_le_iff₀ (hrpos.trans_le hs.1)).2 (by linarith only [htr, hs.1]))
  have hlog0 : ∀ s ∈ Icc r t, 0 ≤ Real.log (t / s) := fun s hs =>
    Real.log_nonneg ((one_le_div (hrpos.trans_le hs.1)).2 hs.2)
  have hrIcc : r ∈ Icc r t := ⟨le_rfl, hrt⟩
  have htIcc : t ∈ Icc r t := ⟨hrt, le_rfl⟩
  have htS : t ∈ S := ⟨htIcc, q', hwt.symm, by rw [riemannianEDistOf_self]; exact zero_le⟩
  have hopen : ∀ s ∈ S, r < s → s ≤ t → ∃ δ : ℝ, 0 < δ ∧ ∀ σ ∈ Ioc (s - δ) s, r ≤ σ → σ ∈ S := by
    intro s hsS hrs hst
    obtain ⟨hsI, x, hxm, hxd⟩ := hsS
    have hxd' : x ∈ riemannianClosedBallOf Hold.metric q' ρ :=
      hxd.trans (ENNReal.ofReal_le_ofReal (by
        have := hlogle s hsI
        have h2 : 0 ≤ 2 * α r := by positivity
        exact mul_le_mul_of_nonneg_left this h2))
    obtain ⟨δ, hδ, hδS⟩ := open_step F Hold start hstart mold α Ω hαpos hanti hck0 hball hpatch
      (Rold + 1 / 2) r hri hα12 hRα t W w hW hlift (σ2 := s) ⟨hrs, hst⟩ (x2 := x) (hρR hxd') hxm
    refine ⟨δ, hδ, fun σ hσ hrσ => ?_⟩
    obtain ⟨x', hx'm, hx'd⟩ := hδS σ hσ hrσ
    have hσI : σ ∈ Icc r t := ⟨hrσ, hσ.2.trans hst⟩
    have hσ0 : 0 < σ := hrpos.trans_le hrσ
    have hs0 : 0 < s := hrpos.trans hrs
    refine ⟨hσI, x', hx'm, ?_⟩
    have htri := riemannianEDistOf_triangle Hold.metric q' x x'
    rw [riemannianEDistOf_comm Hold.metric x' x] at hx'd
    refine htri.trans ?_
    have hA : 0 ≤ 2 * α r * Real.log (t / s) := by have := hlog0 s hsI; positivity
    have hsq : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have hlsσ : 0 ≤ Real.log (s / σ) := Real.log_nonneg ((one_le_div hσ0).2 hσ.2)
    have hB : 0 ≤ Real.sqrt 2 * α r * Real.log (s / σ) := by positivity
    calc _ ≤ ENNReal.ofReal (2 * α r * Real.log (t / s)) +
          ENNReal.ofReal (Real.sqrt 2 * α r * Real.log (s / σ)) := add_le_add hxd hx'd
      _ = ENNReal.ofReal (2 * α r * Real.log (t / s) + Real.sqrt 2 * α r * Real.log (s / σ)) :=
          (ENNReal.ofReal_add hA hB).symm
      _ ≤ ENNReal.ofReal (2 * α r * Real.log (t / σ)) := by
          apply ENNReal.ofReal_le_ofReal
          have hlog : Real.log (t / σ) = Real.log (t / s) + Real.log (s / σ) := by
            rw [Real.log_div (hrpos.trans_le hrt).ne' hσ0.ne',
              Real.log_div (hrpos.trans_le hrt).ne' hs0.ne',
              Real.log_div hs0.ne' hσ0.ne']
            ring
          rw [hlog, mul_add]
          have : Real.sqrt 2 * α r * Real.log (s / σ) ≤ 2 * α r * Real.log (s / σ) := by
            simpa only [mul_assoc] using
              mul_le_mul_of_nonneg_right hsq (mul_nonneg hαr0.le hlsσ)
          exact add_le_add le_rfl this
  have hclosed : ∀ s ∈ Icc r t, (∀ σ ∈ Ioc s t, σ ∈ S) → s ∈ S := by
    intro s hsI hall
    rcases eq_or_lt_of_le hsI.2 with hst | hst
    · rw [hst]; exact htS
    have hs0 : 0 < s := hrpos.trans_le hsI.1
    let σ : ℕ → ℝ := fun k => s + (t - s) * (1 / ((k : ℝ) + 1))
    have hσk : ∀ k, σ k ∈ Ioc s t := fun k => by
      have hk1 : 0 < 1 / ((k : ℝ) + 1) := by positivity
      have hk2 : 1 / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith only [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      constructor
      · have := mul_pos (sub_pos.2 hst) hk1; simp only [σ]; linarith only [this]
      · have := mul_le_mul_of_nonneg_left hk2 (sub_pos.2 hst).le; simp only [σ]; linarith only [this]
    have hσlim : Tendsto σ atTop (nhds s) := by
      have := (tendsto_const_nhds (x := s)).add
        ((tendsto_const_nhds (x := t - s)).mul tendsto_one_div_add_atTop_nhds_zero_nat)
      rw [mul_zero, add_zero] at this
      exact this
    have hSk := fun k => hall (σ k) (hσk k)
    choose hsk x hxk using hSk
    refine (?_ : ∃ x' : Hold.Carrier, mold s (hri.trans hsI.1) x' = w s (hW hsI) ∧
      riemannianEDistOf Hold.metric q' x' ≤ ENNReal.ofReal (2 * α r * Real.log (t / s))).elim
      (fun x' hx' => ⟨hsI, x', hx'⟩)
    refine closed_step F Hold start hstart mold α Ω hball hpatch (Rold + 1 / 2) r hri hRα t W w hW
      hlift hsI q' ρ hρR (fun k => σ k) (fun k => (hσk k).1) (fun k => (hσk k).2) hσlim x
      (fun k => (hxk k).1) (fun k => 2 * α r * Real.log (t / σ k)) (2 * α r * Real.log (t / s))
      ?_ (fun k => ?_) (fun k => (hxk k).2)
    · have h1 : Tendsto (fun k => Real.log (t / σ k)) atTop (nhds (Real.log (t / s))) :=
        Filter.Tendsto.log (tendsto_const_nhds.div hσlim hs0.ne') (div_pos (hrpos.trans_le (hsI.1.trans hsI.2)) hs0).ne'
      exact h1.const_mul _
    · have hkI : σ k ∈ Icc r t := ⟨hsI.1.trans (hσk k).1.le, (hσk k).2⟩
      have := hlogle (σ k) hkI
      have h2 : 0 ≤ 2 * α r := by positivity
      exact mul_le_mul_of_nonneg_left this h2
  have hr_all := DifferentialGeometry.Topology.backward_induction r t hrt S htS hopen hclosed r hrIcc
  obtain ⟨_, x, hxm, hxd⟩ := hr_all
  have hxd' : riemannianEDistOf Hold.metric q' x ≤ ENNReal.ofReal ρ :=
    hxd.trans (ENNReal.ofReal_le_ofReal (by
      have := hlogle r hrIcc
      have h2 : 0 ≤ 2 * α r := by positivity
      exact mul_le_mul_of_nonneg_left this h2))
  have hxL : riemannianEDistOf Hold.metric q' x < ENNReal.ofReal (1 / 2) :=
    lt_of_le_of_lt hxd' ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hρ12)
  obtain ⟨-, -, hup⟩ := hT1 r hri hT1r
  have hq'' : q' ∈ riemannianBallOf Hold.metric Hold.basepoint (Rold + 1 / 2 - 1 / 2) := by
    rwa [add_sub_cancel_right]
  have hu := hup q' hq'' x hxL
  rw [← hxm]
  refine lt_of_le_of_lt hu ?_
  calc ENNReal.ofReal (Real.sqrt (1 + α r)) * riemannianEDistOf Hold.metric q' x
      ≤ ENNReal.ofReal (Real.sqrt (1 + α r)) * ENNReal.ofReal ρ := by gcongr
    _ = ENNReal.ofReal (Real.sqrt (1 + α r) * ρ) := (ENNReal.ofReal_mul (Real.sqrt_nonneg _)).symm
    _ < ENNReal.ofReal ε := by
        rw [ENNReal.ofReal_lt_ofReal_iff hε]
        have hsq : Real.sqrt (1 + α r) ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith only [hαr14]⟩
        have hεα : α r < ε / 4 := (hαs r le_rfl).trans_le
          ((min_le_left _ _).trans (min_le_right _ _))
        have hρle : ρ ≤ 2 * α r := by
          calc
            ρ = 2 * α r * Real.log 2 := hρdef
            _ ≤ 2 * α r * 1 :=
              mul_le_mul_of_nonneg_left hlog2.le (mul_nonneg (by norm_num) hαr0.le)
            _ = 2 * α r := mul_one _
        have := mul_le_mul hsq hρle hρ0 (by norm_num)
        linarith only [this, hεα]

theorem hdrift {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (old : ℕ) (Hold : Fin old → FiniteVolumeHyperbolicModel.{u}) (sold : Fin old → ℝ)
    (mold : ∀ i (t : ℝ), sold i ≤ t → (Hold i).Carrier → (postStage F.observation t).Carrier)
    (Rold : Fin old → ℝ) :
    ∀ i' : Fin old, ∀ (hs : 0 < sold i') (K : ℕ) (α : ℝ → ℝ)
        (Ω : TopologicalSpace.Opens (ℝ × (Hold i').Carrier)),
      ((∀ t, sold i' ≤ t → 0 < α t) ∧ AntitoneOn α (Ici (sold i')) ∧
      (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t, T ≤ t → α t < ε) ∧
      (∀ t (ht : sold i' ≤ t), ContMDiffOn (𝓡 3) (𝓡 3) ∞ (mold i' t ht) (sourceSlice Ω t)) ∧
      (∀ t (ht : sold i' ≤ t),
        IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : sourceSlice Ω t => mold i' t ht x)) ∧
      (∀ t, sold i' ≤ t →
        riemannianBallOf (Hold i').metric (Hold i').basepoint (2 * (α t)⁻¹) ⊆ sourceSlice Ω t) ∧
      (∀ t (ht : sold i' ≤ t), ∀ k : ℕ, k ≤ max K ⌈(α t)⁻¹⌉₊ →
        ∀ p ∈ riemannianBallOf (Hold i').metric (Hold i').basepoint (2 * (α t)⁻¹),
          Geometry.Hyperbolic.ckErr (Hold i') (postMetric F.observation t) t⁻¹ (mold i' t ht) k p < α t) ∧
      (∀ t (_ht : sold i' ≤ t), ∀ x ∈ sourceSlice Ω t,
        Nonempty (PersistentModelPatch F (Hold i') (sold i') α (sourceSlice Ω) (mold i') t x))) →
      ∀ ε : ℝ, 0 < ε → ∃ T0 : ℝ, ∀ (r t : ℝ) (hri : sold i' ≤ r) (hti : sold i' ≤ t),
        T0 ≤ r → ∀ (hrt : r ≤ t), t ≤ 2 * r →
        ∀ q' ∈ riemannianBallOf (Hold i').metric (Hold i').basepoint (Rold i'),
        ∀ (W : Set ℝ) (w : ∀ s : ℝ, s ∈ W → (postStage F.observation s).Carrier) (hW : Icc r t ⊆ W),
        (∀ s ∈ Icc r t, ∃ (n : ℕ) (first last : Fin ((F.tower.history n).eventCount + 1))
          (ordered : first ≤ last) (a b : ℝ) (_ : a < s) (_ : s < b)
          (_ : b ≤ (F.tower.history n).horizon)
          (stages : ∀ r : Icc (0 : ℝ) (F.tower.history n).horizon, (r : ℝ) ∈ Ioo a b →
            first ≤ (F.tower.history n).toHistory.activeStage r ∧
              (F.tower.history n).toHistory.activeStage r ≤ last)
          (y : (F.tower.history n).toHistory.backwardSurvivorDomain first last ordered),
          ∀ (r : Icc (0 : ℝ) (F.tower.history n).horizon) (hr : (r : ℝ) ∈ Ioo a b) (hrW : (r : ℝ) ∈ W),
            HEq ((F.tower.history n).toHistory.backwardSurvivorMap first last ordered
              ((F.tower.history n).toHistory.activeStage r) (stages r hr).1 (stages r hr).2 y)
              (w r hrW)) →
        w t (hW ⟨hrt, le_rfl⟩) = mold i' t hti q' →
        riemannianEDistOf (scaleMetric r⁻¹ (inv_pos.mpr (hs.trans_le hri)) (postMetric F.observation r))
          (mold i' r hri q') (w r (hW ⟨le_rfl, hrt⟩)) < ENNReal.ofReal ε := by
  intro i' hs K α Ω hb ε hε
  obtain ⟨hαpos, hanti, hαlim, hsm, hemb, hball, hck, hpat⟩ := hb
  exact hdrift_one F (Hold i') (sold i') hs K (mold i') α Ω hαpos hanti hαlim hsm hemb hball hck hpat
    (Rold i') ε hε

end DifferentialGeometry.RicciFlow.LongTime
