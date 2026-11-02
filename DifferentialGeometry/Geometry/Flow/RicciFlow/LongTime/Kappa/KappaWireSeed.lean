import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Kappa.KappaSeedReducedVolumeWide
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Kappa.KappaWire
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialChain
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Outer.RecordsCoarsen

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.RicciFlow.Surgery
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

protected theorem LocalKappaWideScaledSupply.congr {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ δ' : ℝ → ℝ} {α α' : ℝ → ℝ → ℝ} {nr nr' : ℝ → ℝ}
    (hδ : ∀ s, 0 ≤ s → δ s = δ' s) (hα : ∀ A s, 0 ≤ s → α A s = α' A s)
    (hnr : ∀ t, 0 ≤ t → nr t = nr' t) (h : LocalKappaWideScaledSupply F δ α nr) :
    LocalKappaWideScaledSupply F δ' α' nr' := by
  intro A L hA hL
  obtain ⟨κ, hκ, hW⟩ := h A L hA hL
  refine ⟨κ, hκ, ?_⟩
  intro n H t p r hr hacc hsmall hvol hscale x hx ρ' hlow hup hball
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2.1
  refine hW n t p r hr (fun s hs => ?_) hsmall hvol ?_ x hx ρ' ?_ hup hball
  · have hs0 : 0 ≤ s := by linarith [hs.1]
    rw [hδ s hs0, hα A s hs0]
    exact hacc s hs
  · rw [hnr t ht0]
    exact hscale
  · rw [hnr t ht0]
    exact hlow

theorem LocalKappaWideScaledSupply.of_tower_eq {P : OrientedThreeStage.{u}}
    {g : P.Metric} {F F' : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ}
    {nr : ℝ → ℝ} (h : F'.tower = F.tower) (hW : LocalKappaWideScaledSupply F' δ α nr) :
    LocalKappaWideScaledSupply F δ α nr := by
  obtain rfl := rawSurgery_ext h.symm
  exact hW

theorem seedReducedVolumeScaled_of_blocks {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    (N : CanonicalCurvatureHypotheses (fun n => (F.tower.history n).toHistory))
    (rad Df εf cap : ℕ → ℝ) (mf : ℕ → ℕ) (hrad : ∀ m, 0 < rad m)
    (hnr1 : ∀ s, 0 ≤ s → N.params.neckRadius s ≤ 1)
    (hev : ∀ n (j : Fin (F.tower.history n).toHistory.eventCount), ∃ m : ℕ,
      preparedSpatialHorizon m < (F.tower.history n).toHistory.time j.succ ∧
      (F.tower.history n).toHistory.time j.succ ≤ (3 : ℝ) ^ m ∧
      N.params.delta ((F.tower.history n).toHistory.time j.succ) ≤ cap m ∧
      (∀ T ∈ Icc ((F.tower.history n).toHistory.time j.succ)
          (2 * (F.tower.history n).toHistory.time j.succ),
        rad (m + 1) ≤ N.params.neckRadius T) ∧
      (∀ A : ℝ, 0 < A → N.params.delta ((F.tower.history n).toHistory.time j.succ) <
        diagonalAccuracy N.params.delta A ((F.tower.history n).toHistory.time j.succ) →
        A < 12 * (3 : ℝ) ^ m) ∧
      ∀ b', ∃ raw : ((F.tower.history n).toHistory.event j).PresentedStaticCap N.params.fixed
          (Df m) (mf m) (εf m) b',
        raw.hasCanonicalWindow ∧ raw.neck.scale = ((N.records n j).static b').neck.scale ∧
        ∀ z, raw.inclusion (raw.witness.cap z) =
          ((N.records n j).static b').inclusion (((N.records n j).static b').witness.cap z))
    (hdomK3 : ∀ m : ℕ,
      (k3BlockConsts P g N.params.recenterConstant N.Ctime m (rad (m + 1))).2.2.1 ≤ Df m ∧
      (k3BlockConsts P g N.params.recenterConstant N.Ctime m (rad (m + 1))).2.2.2 ≤ mf m ∧
      εf m ≤ (k3BlockConsts P g N.params.recenterConstant N.Ctime m (rad (m + 1))).2.1 ∧
      cap m ≤ (k3BlockConsts P g N.params.recenterConstant N.Ctime m (rad (m + 1))).1 ∧
      (k3BlockConsts P g N.params.recenterConstant N.Ctime m (rad (m + 1))).2.2.1 ≤
        Df (m + 1) ∧
      (k3BlockConsts P g N.params.recenterConstant N.Ctime m (rad (m + 1))).2.2.2 ≤
        mf (m + 1) ∧
      εf (m + 1) ≤
        (k3BlockConsts P g N.params.recenterConstant N.Ctime m (rad (m + 1))).2.1 ∧
      cap (m + 1) ≤
        (k3BlockConsts P g N.params.recenterConstant N.Ctime m (rad (m + 1))).1)
    (hdomE : ∀ m : ℕ,
      (eventBlockRequest P g N.params.recenterConstant N.Ctime m (rad (m + 1))).2.1 ≤ Df m ∧
      (eventBlockRequest P g N.params.recenterConstant N.Ctime m (rad (m + 1))).2.2.1 ≤ mf m ∧
      εf m ≤ (eventBlockRequest P g N.params.recenterConstant N.Ctime m (rad (m + 1))).1 ∧
      cap m ≤
        (eventBlockRequest P g N.params.recenterConstant N.Ctime m (rad (m + 1))).2.2.2)
    (hdomU : ∀ m : ℕ,
      (ureBlockRequest P g N.params.recenterConstant N.Ctime m (rad (m + 1))).2.1 ≤ Df m ∧
      (ureBlockRequest P g N.params.recenterConstant N.Ctime m (rad (m + 1))).2.2.1 ≤ mf m ∧
      εf m ≤ (ureBlockRequest P g N.params.recenterConstant N.Ctime m (rad (m + 1))).1 ∧
      cap m ≤
        (ureBlockRequest P g N.params.recenterConstant N.Ctime m (rad (m + 1))).2.2.2) :
    ∃ v : ℝ → ℝ, SeedReducedVolumeScaled F N.params.delta
      (diagonalAccuracy N.params.delta) N.params.neckRadius v := by
  obtain ⟨hK3, hnode, hure⟩ :=
    nodes_of_retention N rad Df εf cap mf hrad hnr1 hev hdomK3 hdomE hdomU
  have hK4 := boundedReducedLengthScaled_of_end
    (weightedMinBoundEndScaled_of_nodeData N.params N.records N.Ctime hnode) hK3
    (fun _ _ => le_rfl)
  exact ⟨_, seedReducedVolumeScaled_of_block (fun A _ => ureBlockKappa_pos A) hK4
    (seedRegularBlock_of_uniform_regular_block N.params N.records N.Ctime hure)⟩

theorem localKappaWideScaled_of_blocks {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    (N : CanonicalCurvatureHypotheses (fun n => (F.tower.history n).toHistory))
    (rad Df εf cap : ℕ → ℝ) (mf : ℕ → ℕ) (hrad : ∀ m, 0 < rad m)
    (hnr1 : ∀ s, 0 ≤ s → N.params.neckRadius s ≤ 1)
    (hev : ∀ n (j : Fin (F.tower.history n).toHistory.eventCount), ∃ m : ℕ,
      preparedSpatialHorizon m < (F.tower.history n).toHistory.time j.succ ∧
      (F.tower.history n).toHistory.time j.succ ≤ (3 : ℝ) ^ m ∧
      N.params.delta ((F.tower.history n).toHistory.time j.succ) ≤ cap m ∧
      (∀ T ∈ Icc ((F.tower.history n).toHistory.time j.succ)
          (2 * (F.tower.history n).toHistory.time j.succ),
        rad (m + 1) ≤ N.params.neckRadius T) ∧
      (∀ A : ℝ, 0 < A → N.params.delta ((F.tower.history n).toHistory.time j.succ) <
        diagonalAccuracy N.params.delta A ((F.tower.history n).toHistory.time j.succ) →
        A < 12 * (3 : ℝ) ^ m) ∧
      ∀ b', ∃ raw : ((F.tower.history n).toHistory.event j).PresentedStaticCap N.params.fixed
          (Df m) (mf m) (εf m) b',
        raw.hasCanonicalWindow ∧ raw.neck.scale = ((N.records n j).static b').neck.scale ∧
        ∀ z, raw.inclusion (raw.witness.cap z) =
          ((N.records n j).static b').inclusion (((N.records n j).static b').witness.cap z))
    (hdomK3 : ∀ m : ℕ,
      (k3BlockConsts P g N.params.recenterConstant N.Ctime m (rad (m + 1))).2.2.1 ≤ Df m ∧
      (k3BlockConsts P g N.params.recenterConstant N.Ctime m (rad (m + 1))).2.2.2 ≤ mf m ∧
      εf m ≤ (k3BlockConsts P g N.params.recenterConstant N.Ctime m (rad (m + 1))).2.1 ∧
      cap m ≤ (k3BlockConsts P g N.params.recenterConstant N.Ctime m (rad (m + 1))).1 ∧
      (k3BlockConsts P g N.params.recenterConstant N.Ctime m (rad (m + 1))).2.2.1 ≤
        Df (m + 1) ∧
      (k3BlockConsts P g N.params.recenterConstant N.Ctime m (rad (m + 1))).2.2.2 ≤
        mf (m + 1) ∧
      εf (m + 1) ≤
        (k3BlockConsts P g N.params.recenterConstant N.Ctime m (rad (m + 1))).2.1 ∧
      cap (m + 1) ≤
        (k3BlockConsts P g N.params.recenterConstant N.Ctime m (rad (m + 1))).1)
    (hdomE : ∀ m : ℕ,
      (eventBlockRequest P g N.params.recenterConstant N.Ctime m (rad (m + 1))).2.1 ≤ Df m ∧
      (eventBlockRequest P g N.params.recenterConstant N.Ctime m (rad (m + 1))).2.2.1 ≤ mf m ∧
      εf m ≤ (eventBlockRequest P g N.params.recenterConstant N.Ctime m (rad (m + 1))).1 ∧
      cap m ≤
        (eventBlockRequest P g N.params.recenterConstant N.Ctime m (rad (m + 1))).2.2.2)
    (hdomU : ∀ m : ℕ,
      (ureBlockRequest P g N.params.recenterConstant N.Ctime m (rad (m + 1))).2.1 ≤ Df m ∧
      (ureBlockRequest P g N.params.recenterConstant N.Ctime m (rad (m + 1))).2.2.1 ≤ mf m ∧
      εf m ≤ (ureBlockRequest P g N.params.recenterConstant N.Ctime m (rad (m + 1))).1 ∧
      cap m ≤
        (ureBlockRequest P g N.params.recenterConstant N.Ctime m (rad (m + 1))).2.2.2) :
    LocalKappaWideScaledSupply F N.params.delta (diagonalAccuracy N.params.delta)
      N.params.neckRadius := by
  obtain ⟨v, hK5⟩ := seedReducedVolumeScaled_of_blocks N rad Df εf cap mf hrad hnr1 hev
    hdomK3 hdomE hdomU
  exact localKappaWideScaled_of_reducedVolumeScaled hK5

theorem exists_localKappaWideScaledSupply (P : OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ εκ : ClosedBirthConstants → ℝ, (∀ Γ, 0 < εκ Γ) ∧
      ∀ {pB : CutoffParameters} {Γ : ClosedBirthConstants} (Cdist : ℝ≥0) (εReserve : ℝ)
        (T : BlockTower pB Γ P g Cdist 1 (capWindowRadius + 1) εReserve),
      (∀ j, BudgetCertificate pB.recenterConstant Γ.Ctime j (T.block j) (T.lookahead j)
        (T.request j)) →
      ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters), F.tower = T.toChain.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal T.toChain).delta t ∧
        q.neckRadius t = (chainDiagonal T.toChain).neckRadius t) →
      (∀ (m : ℕ) (i : Fin (T.toChain.state (m + 1)).native.eventCount) (A : ℝ), 0 < A →
        q.delta ((T.toChain.state (m + 1)).native.time i.succ + (T.toChain.state (m + 1)).shift) <
          diagonalAccuracy q.delta A
            ((T.toChain.state (m + 1)).native.time i.succ + (T.toChain.state (m + 1)).shift) →
        A < 12 * (3 : ℝ) ^ m) →
      pB.modelAccuracy ≤ εκ Γ → capWindowRadius + 1 ≤ pB.modelRadius → 2 ≤ pB.modelOrder →
      LocalKappaWideScaledSupply F q.delta (diagonalAccuracy q.delta) q.neckRadius := by
  refine ⟨fun _ => 1, fun _ => one_pos, ?_⟩
  intro pB Γ Cdist εReserve T hcert F q hTower hq _hguard _hacc _hrad _hord
  obtain ⟨F', hF', N, rad, Df, εf, cap, mf, hdiagN, hrad, hnr1, hev, hdomK3, hdomE, hdomU⟩ :=
    blockData_of_certifiedTower T hcert
  have hwide := localKappaWideScaled_of_blocks N rad Df εf cap mf hrad hnr1 hev hdomK3
    hdomE hdomU
  refine LocalKappaWideScaledSupply.of_tower_eq (hF'.trans hTower.symm) ?_
  refine hwide.congr (fun s hs => ?_) (fun A s hs => ?_) (fun t ht => ?_)
  · exact (hdiagN s hs).1.trans (hq s hs).1.symm
  · have hm : 0 ≤ max 0 (A / 4) := le_max_left _ _
    change 2 * N.params.delta (max 0 (A / 4)) = 2 * q.delta (max 0 (A / 4))
    rw [(hdiagN _ hm).1.trans (hq _ hm).1.symm]
  · exact (hdiagN t ht).2.trans (hq t ht).2.symm

theorem localKappaSupply_of_wide_scaled {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ} {nr : ℝ → ℝ}
    (h : LocalKappaWideScaledSupply F δ α nr) : LocalKappaSupply F δ α nr := by
  intro A hA
  obtain ⟨κ, hκ, hW⟩ := h A 1 hA one_pos
  refine ⟨κ, hκ, ?_⟩
  intro n H t p r hr hacc hsmall hvol x hx ρ' hlow hup hball
  exact hW n t p r hr hacc hsmall hvol (hlow.trans hup) x hx ρ' hlow (by rwa [one_mul]) hball

end DifferentialGeometry.RicciFlow.LongTime
