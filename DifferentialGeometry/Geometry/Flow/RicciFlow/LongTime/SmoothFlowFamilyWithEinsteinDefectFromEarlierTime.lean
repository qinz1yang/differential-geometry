module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LiftBridge
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MacroWholeBallFromBufferedTrace
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickLimitInterfaceProps

@[expose] public section
section x_descaf_design_110_13

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.RicciFlow.Surgery.Topology Set
open Manifold DifferentialGeometry.RicciFlow.LongTime DifferentialGeometry.RicciFlow.LongTime DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal
universe u

namespace DifferentialGeometry.RicciFlow.LongTime

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}

theorem exists_fs_of_global_lift_strong (H : FiniteVolumeHyperbolicModel.{u}) (R ε : ℝ) (k : ℕ)
    (t : ℝ) (ht0 : 0 < t) (f : H.Carrier → (postStage F.observation t).Carrier)
    (hinj : Set.InjOn f (riemannianBallOf H.metric H.basepoint R))
    (n : ℕ) (first last : Fin ((F.tower.history n).eventCount + 1)) (ordered : first ≤ last)
    (a b : ℝ) (hat : a ≤ t) (htb : 2 * t < b) (hbh : b ≤ (F.tower.history n).horizon)
    (stages : ∀ r : Icc (0 : ℝ) (F.tower.history n).horizon, (r : ℝ) ∈ Ico a b →
      first ≤ (F.tower.history n).toHistory.activeStage r ∧
        (F.tower.history n).toHistory.activeStage r ≤ last)
    (φ : H.Carrier → (F.tower.history n).toHistory.backwardSurvivorDomain first last ordered)
    (hφ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ (riemannianBallOf H.metric H.basepoint R))
    (hIC : ∀ (r : Icc (0 : ℝ) (F.tower.history n).horizon) (hr : (r : ℝ) ∈ Ico a b),
      (r : ℝ) = t → ∀ p ∈ riemannianBallOf H.metric H.basepoint R,
        HEq ((F.tower.history n).toHistory.backwardSurvivorMap first last ordered
          ((F.tower.history n).toHistory.activeStage r) (stages r hr).1 (stages r hr).2
          (φ p)) (f p))
    (herr : ∀ (r : Icc (0 : ℝ) (F.tower.history n).horizon) (hr : (r : ℝ) ∈ Ico a b),
      (r : ℝ) ∈ Icc t (2 * t) → ∀ j : ℕ, j ≤ k →
      ∀ p ∈ riemannianBallOf H.metric H.basepoint R,
        Geometry.Hyperbolic.ckErr H ((F.tower.history n).toHistory.stageMetric
          ((F.tower.history n).toHistory.activeStage r) r) r⁻¹
          (fun q => (F.tower.history n).toHistory.backwardSurvivorMap first last ordered
            ((F.tower.history n).toHistory.activeStage r) (stages r hr).1 (stages r hr).2
            (φ q)) j p < ε) :
    ∃ fs : (s : ℝ) → s ∈ Icc t (2 * t) → H.Carrier → (postStage F.observation s).Carrier,
      (∀ p ∈ riemannianBallOf H.metric H.basepoint R, fs t ⟨le_rfl, by linarith⟩ p = f p) ∧
      ∀ (s : ℝ) (hs : s ∈ Icc t (2 * t)),
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ (fs s hs) (riemannianBallOf H.metric H.basepoint R) ∧
        Set.InjOn (fs s hs) (riemannianBallOf H.metric H.basepoint R) ∧
        (∀ j : ℕ, j ≤ k → ∀ p ∈ riemannianBallOf H.metric H.basepoint R,
          Geometry.Hyperbolic.ckErr H (postMetric F.observation s) s⁻¹ (fs s hs) j p < ε) ∧
        ∃ (n : ℕ) (first last : Fin ((F.tower.history n).eventCount + 1))
          (ordered : first ≤ last) (a b : ℝ) (_ : a ≤ t) (_ : a ≤ s) (_ : s < b)
          (_ : b ≤ (F.tower.history n).horizon)
          (stages : ∀ r : Icc (0 : ℝ) (F.tower.history n).horizon, (r : ℝ) ∈ Ico a b →
            first ≤ (F.tower.history n).toHistory.activeStage r ∧
              (F.tower.history n).toHistory.activeStage r ≤ last)
          (φ : H.Carrier →
            (F.tower.history n).toHistory.backwardSurvivorDomain first last ordered),
          ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ (riemannianBallOf H.metric H.basepoint R) ∧
          ∀ (r : Icc (0 : ℝ) (F.tower.history n).horizon) (hr : (r : ℝ) ∈ Ico a b)
            (hrs : (r : ℝ) ∈ Icc t (2 * t)),
            ∀ p ∈ riemannianBallOf H.metric H.basepoint R,
              HEq ((F.tower.history n).toHistory.backwardSurvivorMap first last ordered
                ((F.tower.history n).toHistory.activeStage r) (stages r hr).1 (stages r hr).2
                (φ p)) (fs r hrs p) := by
  have hrt : ∀ s : ℝ, s ∈ Icc t (2 * t) → s ∈ Icc (0 : ℝ) (F.tower.history n).horizon :=
    fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hab : ∀ s : ℝ, s ∈ Icc t (2 * t) → s ∈ Ico a b :=
    fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  let fs : (s : ℝ) → s ∈ Icc t (2 * t) → H.Carrier → (postStage F.observation s).Carrier :=
    fun s hs p => liftMap (F := F) n first last ordered ⟨s, hrt s hs⟩
      (stages ⟨s, hrt s hs⟩ (hab s hs)).1 (stages ⟨s, hrt s hs⟩ (hab s hs)).2 (φ p)
  have hts : t ∈ Icc t (2 * t) := ⟨le_rfl, by linarith⟩
  have hfs_t : ∀ p ∈ riemannianBallOf H.metric H.basepoint R, fs t hts p = f p := by
    intro p hp
    exact eq_of_heq ((liftMap_heq (F := F) n first last ordered ⟨t, hrt t hts⟩ _ _ (φ p)).symm.trans
      (hIC ⟨t, hrt t hts⟩ (hab t hts) rfl p hp))
  refine ⟨fs, hfs_t, fun s hs => ?_⟩
  have hbsm_smooth : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (fun q => (F.tower.history n).toHistory.backwardSurvivorMap
      first last ordered ((F.tower.history n).toHistory.activeStage ⟨s, hrt s hs⟩)
      (stages ⟨s, hrt s hs⟩ (hab s hs)).1 (stages ⟨s, hrt s hs⟩ (hab s hs)).2 (φ q))
      (riemannianBallOf H.metric H.basepoint R) :=
    (((F.tower.history n).toHistory.backwardSurvivorMap_isLocalDiffeomorph first last ordered _
      (stages ⟨s, hrt s hs⟩ (hab s hs)).1 (stages ⟨s, hrt s hs⟩ (hab s hs)).2).contMDiff).comp_contMDiffOn hφ
  refine ⟨?_, ?_, ?_, n, first, last, ordered, a, b, hat, by linarith [hs.1], by linarith [hs.2, htb], hbh,
    stages, φ, hφ, ?_⟩
  · exact contMDiffOn_cast (postStage_eq_stage_active F.observation n ⟨s, hrt s hs⟩).symm _ _ hbsm_smooth
  · intro p hp q hq hpq
    have h1 : (F.tower.history n).toHistory.backwardSurvivorMap first last ordered
        ((F.tower.history n).toHistory.activeStage ⟨s, hrt s hs⟩)
        (stages ⟨s, hrt s hs⟩ (hab s hs)).1 (stages ⟨s, hrt s hs⟩ (hab s hs)).2 (φ p) =
      (F.tower.history n).toHistory.backwardSurvivorMap first last ordered
        ((F.tower.history n).toHistory.activeStage ⟨s, hrt s hs⟩)
        (stages ⟨s, hrt s hs⟩ (hab s hs)).1 (stages ⟨s, hrt s hs⟩ (hab s hs)).2 (φ q) :=
      cast_injective (postStage_eq_stage_active F.observation n ⟨s, hrt s hs⟩).symm hpq
    have h2 := (F.tower.history n).toHistory.backwardSurvivorMap_injective first last ordered _
      (stages ⟨s, hrt s hs⟩ (hab s hs)).1 (stages ⟨s, hrt s hs⟩ (hab s hs)).2 h1
    have h3 : (F.tower.history n).toHistory.backwardSurvivorMap first last ordered
        ((F.tower.history n).toHistory.activeStage ⟨t, hrt t hts⟩)
        (stages ⟨t, hrt t hts⟩ (hab t hts)).1 (stages ⟨t, hrt t hts⟩ (hab t hts)).2 (φ p) =
      (F.tower.history n).toHistory.backwardSurvivorMap first last ordered
        ((F.tower.history n).toHistory.activeStage ⟨t, hrt t hts⟩)
        (stages ⟨t, hrt t hts⟩ (hab t hts)).1 (stages ⟨t, hrt t hts⟩ (hab t hts)).2 (φ q) :=
      congrArg _ h2
    have h4 : f p = f q := eq_of_heq
      ((hIC ⟨t, hrt t hts⟩ (hab t hts) rfl p hp).symm.trans
        ((heq_of_eq h3).trans (hIC ⟨t, hrt t hts⟩ (hab t hts) rfl q hq)))
    exact hinj hp hq h4
  · intro j hj p hp
    have := herr ⟨s, hrt s hs⟩ (hab s hs) hs j hj p hp
    rw [← ckErr_liftMap (F := F) H n first last ordered ⟨s, hrt s hs⟩
      (stages ⟨s, hrt s hs⟩ (hab s hs)).1 (stages ⟨s, hrt s hs⟩ (hab s hs)).2 φ s⁻¹ j p] at this
    exact this
  · intro r hr hrs p hp
    exact liftMap_heq (F := F) n first last ordered r (stages r hr).1 (stages r hr).2 (φ p)

theorem exists_smooth_flow_family_from_earlier_time {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    (hWA :
  ∀ (H : FiniteVolumeHyperbolicModel.{u}) (R ε : ℝ), 0 < R → 0 < ε →
        ∃ δ' T : ℝ, 0 < δ' ∧ 0 < T ∧ ∀ (t : ℝ) (_ht0 : 0 < t) (_htT : T ≤ t)
          (U : TopologicalSpace.Opens H.Carrier)
          (f : H.Carrier → (postStage F.observation t).Carrier),
          riemannianBallOf H.metric H.basepoint (2 * R) ⊆ U →
          ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U →
          IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => f x) →
          (∀ j : ℕ, j ≤ 2 → ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * R),
            Geometry.Hyperbolic.ckErr H (postMetric F.observation t) t⁻¹ f j p < δ') →
          ∀ s ∈ Icc t (2 * t),
            ∃ (n : ℕ) (first last : Fin ((F.tower.history n).eventCount + 1))
              (ordered : first ≤ last) (a b : ℝ) (_ : a ≤ t) (_ : s < b)
              (_ : b ≤ (F.tower.history n).horizon)
              (stages : ∀ r : Icc (0 : ℝ) (F.tower.history n).horizon, (r : ℝ) ∈ Ico a b →
                first ≤ (F.tower.history n).toHistory.activeStage r ∧
                  (F.tower.history n).toHistory.activeStage r ≤ last)
              (φ : H.Carrier →
                (F.tower.history n).toHistory.backwardSurvivorDomain first last ordered),
              ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ (riemannianBallOf H.metric H.basepoint R) ∧
              (∀ (r : Icc (0 : ℝ) (F.tower.history n).horizon) (hr : (r : ℝ) ∈ Ico a b),
                (r : ℝ) = t → ∀ p ∈ riemannianBallOf H.metric H.basepoint R,
                  HEq ((F.tower.history n).toHistory.backwardSurvivorMap first last ordered
                    ((F.tower.history n).toHistory.activeStage r) (stages r hr).1 (stages r hr).2
                    (φ p)) (f p)) ∧
              ∀ (r : Icc (0 : ℝ) (F.tower.history n).horizon) (hr : (r : ℝ) ∈ Ico a b),
                (r : ℝ) ∈ Icc t (2 * t) →
                ∀ p ∈ riemannianBallOf H.metric H.basepoint R,
                  Geometry.Hyperbolic.ckErr H ((F.tower.history n).toHistory.stageMetric
                    ((F.tower.history n).toHistory.activeStage r) r) r⁻¹
                    (fun q => (F.tower.history n).toHistory.backwardSurvivorMap first last ordered
                      ((F.tower.history n).toHistory.activeStage r) (stages r hr).1 (stages r hr).2
                      (φ q)) 0 p < ε     )
    (hWB :
  ∀ (H : FiniteVolumeHyperbolicModel.{u}) (R ε : ℝ) (k : ℕ), 0 < R → 0 < ε →
        ∃ δ' T η₀ : ℝ, 0 < δ' ∧ 0 < T ∧ 0 < η₀ ∧ ∀ (t : ℝ) (_ht0 : 0 < t) (_htT : T ≤ t)
          (U : TopologicalSpace.Opens H.Carrier)
          (f : H.Carrier → (postStage F.observation t).Carrier),
          riemannianBallOf H.metric H.basepoint (2 * R) ⊆ U →
          ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U →
          IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => f x) →
          (∀ j : ℕ, j ≤ k + 3 → ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * R),
            Geometry.Hyperbolic.ckErr H (postMetric F.observation t) t⁻¹ f j p < δ') →
          ∀ (n : ℕ) (first last : Fin ((F.tower.history n).eventCount + 1))
            (ordered : first ≤ last) (a b : ℝ) (_ : a ≤ t) (_ : 2 * t < b)
            (_ : b ≤ (F.tower.history n).horizon)
            (stages : ∀ r : Icc (0 : ℝ) (F.tower.history n).horizon, (r : ℝ) ∈ Ico a b →
              first ≤ (F.tower.history n).toHistory.activeStage r ∧
                (F.tower.history n).toHistory.activeStage r ≤ last)
            (φ : H.Carrier →
              (F.tower.history n).toHistory.backwardSurvivorDomain first last ordered),
            ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ (riemannianBallOf H.metric H.basepoint R) →
            (∀ (r : Icc (0 : ℝ) (F.tower.history n).horizon) (hr : (r : ℝ) ∈ Ico a b),
              (r : ℝ) = t → ∀ p ∈ riemannianBallOf H.metric H.basepoint R,
                HEq ((F.tower.history n).toHistory.backwardSurvivorMap first last ordered
                  ((F.tower.history n).toHistory.activeStage r) (stages r hr).1 (stages r hr).2
                  (φ p)) (f p)) →
            (∀ (r : Icc (0 : ℝ) (F.tower.history n).horizon) (hr : (r : ℝ) ∈ Ico a b),
              (r : ℝ) ∈ Icc t (2 * t) →
              ∀ p ∈ riemannianBallOf H.metric H.basepoint R,
                Geometry.Hyperbolic.ckErr H ((F.tower.history n).toHistory.stageMetric
                  ((F.tower.history n).toHistory.activeStage r) r) r⁻¹
                  (fun q => (F.tower.history n).toHistory.backwardSurvivorMap first last ordered
                    ((F.tower.history n).toHistory.activeStage r) (stages r hr).1 (stages r hr).2
                    (φ q)) 0 p < η₀) →
            ∀ (r : Icc (0 : ℝ) (F.tower.history n).horizon) (hr : (r : ℝ) ∈ Ico a b),
              (r : ℝ) ∈ Icc t (2 * t) → ∀ j : ℕ, j ≤ k →
              ∀ p ∈ riemannianBallOf H.metric H.basepoint R,
                Geometry.Hyperbolic.ckErr H ((F.tower.history n).toHistory.stageMetric
                  ((F.tower.history n).toHistory.activeStage r) r) r⁻¹
                  (fun q => (F.tower.history n).toHistory.backwardSurvivorMap first last ordered
                    ((F.tower.history n).toHistory.activeStage r) (stages r hr).1 (stages r hr).2
                    (φ q)) j p < ε
    ) :
    ∀ (H : FiniteVolumeHyperbolicModel.{u}) (R ε : ℝ) (k : ℕ), 0 < R → 0 < ε →
      ∃ δ' T : ℝ, 0 < δ' ∧ 0 < T ∧ ∀ (t : ℝ) (_ht0 : 0 < t) (_htT : T ≤ t)
        (U : TopologicalSpace.Opens H.Carrier)
        (f : H.Carrier → (postStage F.observation t).Carrier),
        riemannianBallOf H.metric H.basepoint (2 * R) ⊆ U →
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U →
        IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => f x) →
        (∀ j : ℕ, j ≤ k + 3 → ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * R),
          Geometry.Hyperbolic.ckErr H (postMetric F.observation t) t⁻¹ f j p < δ') →
        ∃ fs : (s : ℝ) → s ∈ Icc t (2 * t) → H.Carrier → (postStage F.observation s).Carrier,
          (∀ p ∈ riemannianBallOf H.metric H.basepoint R, fs t ⟨le_rfl, by linarith⟩ p = f p) ∧
          ∀ (s : ℝ) (hs : s ∈ Icc t (2 * t)),
            ContMDiffOn (𝓡 3) (𝓡 3) ∞ (fs s hs) (riemannianBallOf H.metric H.basepoint R) ∧
            Set.InjOn (fs s hs) (riemannianBallOf H.metric H.basepoint R) ∧
            (∀ j : ℕ, j ≤ k → ∀ p ∈ riemannianBallOf H.metric H.basepoint R,
              Geometry.Hyperbolic.ckErr H (postMetric F.observation s) s⁻¹ (fs s hs) j p < ε) ∧
            ∃ (n : ℕ) (first last : Fin ((F.tower.history n).eventCount + 1))
              (ordered : first ≤ last) (a b : ℝ) (_ : a ≤ t) (_ : a ≤ s) (_ : s < b)
              (_ : b ≤ (F.tower.history n).horizon)
              (stages : ∀ r : Icc (0 : ℝ) (F.tower.history n).horizon, (r : ℝ) ∈ Ico a b →
                first ≤ (F.tower.history n).toHistory.activeStage r ∧
                  (F.tower.history n).toHistory.activeStage r ≤ last)
              (φ : H.Carrier →
                (F.tower.history n).toHistory.backwardSurvivorDomain first last ordered),
              ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ (riemannianBallOf H.metric H.basepoint R) ∧
              ∀ (r : Icc (0 : ℝ) (F.tower.history n).horizon) (hr : (r : ℝ) ∈ Ico a b)
                (hrs : (r : ℝ) ∈ Icc t (2 * t)),
                ∀ p ∈ riemannianBallOf H.metric H.basepoint R,
                  HEq ((F.tower.history n).toHistory.backwardSurvivorMap first last ordered
                    ((F.tower.history n).toHistory.activeStage r) (stages r hr).1 (stages r hr).2
                    (φ p)) (fs r hrs p) := by
  intro H R ε k hR hε
  obtain ⟨δB, TB, η₀, hδB, hTB, hη₀, hB⟩ := hWB H R ε k hR hε
  obtain ⟨δA, TA, hδA, hTA, hA⟩ := hWA H R η₀ hR hη₀
  refine ⟨min δA δB, max TA TB, lt_min hδA hδB, lt_max_of_lt_left hTA, ?_⟩
  intro t ht0 htT U f hU hsm hemb herr0
  have htA : TA ≤ t := le_trans (le_max_left _ _) htT
  have htB : TB ≤ t := le_trans (le_max_right _ _) htT
  have herrA : ∀ j : ℕ, j ≤ 2 → ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * R),
      Geometry.Hyperbolic.ckErr H (postMetric F.observation t) t⁻¹ f j p < δA :=
    fun j hj p hp => lt_of_lt_of_le (herr0 j (by omega) p hp) (min_le_left _ _)
  have herrB : ∀ j : ℕ, j ≤ k + 3 → ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * R),
      Geometry.Hyperbolic.ckErr H (postMetric F.observation t) t⁻¹ f j p < δB :=
    fun j hj p hp => lt_of_lt_of_le (herr0 j (by omega) p hp) (min_le_right _ _)
  obtain ⟨n, first, last, ordered, a, b, hat, htb, hbh, stages, φ, hφ, hIC, h0⟩ :=
    hA t ht0 htA U f hU hsm hemb herrA (2 * t) ⟨by linarith, le_rfl⟩
  have hk := hB t ht0 htB U f hU hsm hemb herrB n first last ordered a b hat htb hbh stages φ hφ hIC h0
  have hball : riemannianBallOf H.metric H.basepoint R ⊆ riemannianBallOf H.metric H.basepoint (2 * R) :=
    riemannianBallOf_mono H.metric H.basepoint (by linarith)
  have hinj : Set.InjOn f (riemannianBallOf H.metric H.basepoint R) := by
    intro p hp q hq hpq
    have := hemb.isEmbedding.injective (a₁ := (⟨p, hU (hball hp)⟩ : U)) (a₂ := ⟨q, hU (hball hq)⟩) hpq
    exact congrArg Subtype.val this
  exact exists_fs_of_global_lift_strong H R ε k t ht0 f hinj n first last ordered a b hat htb hbh
    stages φ hφ hIC hk

end DifferentialGeometry.RicciFlow.LongTime
end
end x_descaf_design_110_13

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.RicciFlow.Surgery.Topology Set
open Manifold DifferentialGeometry.RicciFlow.LongTime DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal
universe u

namespace DifferentialGeometry.RicciFlow.LongTime

theorem exists_smooth_flow_family_with_einsteinDefect_from_earlier_time {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    (hWA :
      ∀ (H : FiniteVolumeHyperbolicModel.{u}) (R ε η₀ : ℝ), 0 < R → 0 < ε → 0 < η₀ →
      ∃ δ' T : ℝ, 0 < δ' ∧ 0 < T ∧ ∀ (t : ℝ) (_ht0 : 0 < t) (_htT : T ≤ t)
        (U : TopologicalSpace.Opens H.Carrier)
        (f : H.Carrier → (postStage F.observation t).Carrier),
        riemannianBallOf H.metric H.basepoint (2 * R) ⊆ U →
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U →
        IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => f x) →
        (∀ j : ℕ, j ≤ 2 → ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * R),
          Geometry.Hyperbolic.ckErr H (postMetric F.observation t) t⁻¹ f j p < δ') →
        ∀ s ∈ Icc t (2 * t),
          ∃ (n : ℕ) (first last : Fin ((F.tower.history n).eventCount + 1))
            (ordered : first ≤ last) (a b : ℝ) (_ : a < t) (_ : s < b)
            (_ : b ≤ (F.tower.history n).horizon)
            (stages : ∀ r : Icc (0 : ℝ) (F.tower.history n).horizon, (r : ℝ) ∈ Ico a b →
              first ≤ (F.tower.history n).toHistory.activeStage r ∧
                (F.tower.history n).toHistory.activeStage r ≤ last)
            (φ : H.Carrier →
              (F.tower.history n).toHistory.backwardSurvivorDomain first last ordered),
            ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ (riemannianBallOf H.metric H.basepoint (2 * R)) ∧
            (∀ (r : Icc (0 : ℝ) (F.tower.history n).horizon) (hr : (r : ℝ) ∈ Ico a b),
              (r : ℝ) = t → ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * R),
                HEq ((F.tower.history n).toHistory.backwardSurvivorMap first last ordered
                  ((F.tower.history n).toHistory.activeStage r) (stages r hr).1 (stages r hr).2
                  (φ p)) (f p)) ∧
            (∀ (r : Icc (0 : ℝ) (F.tower.history n).horizon) (hr : (r : ℝ) ∈ Ico a b),
              (r : ℝ) ∈ Icc t (2 * t) →
              ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * R),
                Geometry.Hyperbolic.ckErr H ((F.tower.history n).toHistory.stageMetric
                  ((F.tower.history n).toHistory.activeStage r) r) r⁻¹
                  (fun q => (F.tower.history n).toHistory.backwardSurvivorMap first last ordered
                    ((F.tower.history n).toHistory.activeStage r) (stages r hr).1 (stages r hr).2
                    (φ q)) 0 p < ε) ∧
            ∀ (r : Icc (0 : ℝ) (F.tower.history n).horizon) (hr : (r : ℝ) ∈ Ico a b),
              (r : ℝ) ∈ Icc t (2 * t) →
              ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * R),
                ∀ V : TangentSpace ThreeModel
                    ((F.tower.history n).toHistory.backwardSurvivorMap first last ordered
                      ((F.tower.history n).toHistory.activeStage r) (stages r hr).1 (stages r hr).2
                      (φ p)),
                  |2 * (r : ℝ) * ricciTensor ((F.tower.history n).toHistory.stageMetric
                      ((F.tower.history n).toHistory.activeStage r) r)
                      ((F.tower.history n).toHistory.backwardSurvivorMap first last ordered
                        ((F.tower.history n).toHistory.activeStage r) (stages r hr).1 (stages r hr).2
                        (φ p)) V V +
                    ((F.tower.history n).toHistory.stageMetric
                      ((F.tower.history n).toHistory.activeStage r) r).inner
                      ((F.tower.history n).toHistory.backwardSurvivorMap first last ordered
                        ((F.tower.history n).toHistory.activeStage r) (stages r hr).1 (stages r hr).2
                        (φ p)) V V| ≤
                    η₀ * ((F.tower.history n).toHistory.stageMetric
                      ((F.tower.history n).toHistory.activeStage r) r).inner
                      ((F.tower.history n).toHistory.backwardSurvivorMap first last ordered
                        ((F.tower.history n).toHistory.activeStage r) (stages r hr).1 (stages r hr).2
                        (φ p)) V V)
    (hWB :
  ∀ (H : FiniteVolumeHyperbolicModel.{u}) (R ε : ℝ) (k : ℕ), 0 < R → 0 < ε →
        ∃ δ' T η₀ : ℝ, 0 < δ' ∧ 0 < T ∧ 0 < η₀ ∧ ∀ (t : ℝ) (_ht0 : 0 < t) (_htT : T ≤ t)
          (U : TopologicalSpace.Opens H.Carrier)
          (f : H.Carrier → (postStage F.observation t).Carrier),
          riemannianBallOf H.metric H.basepoint (2 * R) ⊆ U →
          ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U →
          IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => f x) →
          (∀ j : ℕ, j ≤ k + 3 → ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * R),
            Geometry.Hyperbolic.ckErr H (postMetric F.observation t) t⁻¹ f j p < δ') →
          ∀ (n : ℕ) (first last : Fin ((F.tower.history n).eventCount + 1))
            (ordered : first ≤ last) (a b : ℝ) (_ : a < t) (_ : 2 * t < b)
            (_ : b ≤ (F.tower.history n).horizon)
            (stages : ∀ r : Icc (0 : ℝ) (F.tower.history n).horizon, (r : ℝ) ∈ Ico a b →
              first ≤ (F.tower.history n).toHistory.activeStage r ∧
                (F.tower.history n).toHistory.activeStage r ≤ last)
            (φ : H.Carrier →
              (F.tower.history n).toHistory.backwardSurvivorDomain first last ordered),
            ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ (riemannianBallOf H.metric H.basepoint (2 * R)) →
            (∀ (r : Icc (0 : ℝ) (F.tower.history n).horizon) (hr : (r : ℝ) ∈ Ico a b),
              (r : ℝ) = t → ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * R),
                HEq ((F.tower.history n).toHistory.backwardSurvivorMap first last ordered
                  ((F.tower.history n).toHistory.activeStage r) (stages r hr).1 (stages r hr).2
                  (φ p)) (f p)) →
            (∀ (r : Icc (0 : ℝ) (F.tower.history n).horizon) (hr : (r : ℝ) ∈ Ico a b),
              (r : ℝ) ∈ Icc t (2 * t) →
              ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * R),
                Geometry.Hyperbolic.ckErr H ((F.tower.history n).toHistory.stageMetric
                  ((F.tower.history n).toHistory.activeStage r) r) r⁻¹
                  (fun q => (F.tower.history n).toHistory.backwardSurvivorMap first last ordered
                    ((F.tower.history n).toHistory.activeStage r) (stages r hr).1 (stages r hr).2
                    (φ q)) 0 p < η₀) →
            (∀ (r : Icc (0 : ℝ) (F.tower.history n).horizon) (hr : (r : ℝ) ∈ Ico a b),
              (r : ℝ) ∈ Icc t (2 * t) →
              ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * R),
                ∀ V : TangentSpace ThreeModel
                    ((F.tower.history n).toHistory.backwardSurvivorMap first last ordered
                      ((F.tower.history n).toHistory.activeStage r) (stages r hr).1 (stages r hr).2
                      (φ p)),
                  |2 * (r : ℝ) * ricciTensor ((F.tower.history n).toHistory.stageMetric
                      ((F.tower.history n).toHistory.activeStage r) r)
                      ((F.tower.history n).toHistory.backwardSurvivorMap first last ordered
                        ((F.tower.history n).toHistory.activeStage r) (stages r hr).1 (stages r hr).2
                        (φ p)) V V +
                    ((F.tower.history n).toHistory.stageMetric
                      ((F.tower.history n).toHistory.activeStage r) r).inner
                      ((F.tower.history n).toHistory.backwardSurvivorMap first last ordered
                        ((F.tower.history n).toHistory.activeStage r) (stages r hr).1 (stages r hr).2
                        (φ p)) V V| ≤
                    η₀ * ((F.tower.history n).toHistory.stageMetric
                      ((F.tower.history n).toHistory.activeStage r) r).inner
                      ((F.tower.history n).toHistory.backwardSurvivorMap first last ordered
                        ((F.tower.history n).toHistory.activeStage r) (stages r hr).1 (stages r hr).2
                        (φ p)) V V) →
            ∀ (r : Icc (0 : ℝ) (F.tower.history n).horizon) (hr : (r : ℝ) ∈ Ico a b),
              (r : ℝ) ∈ Icc t (2 * t) → ∀ j : ℕ, j ≤ k →
              ∀ p ∈ riemannianBallOf H.metric H.basepoint R,
                Geometry.Hyperbolic.ckErr H ((F.tower.history n).toHistory.stageMetric
                  ((F.tower.history n).toHistory.activeStage r) r) r⁻¹
                  (fun q => (F.tower.history n).toHistory.backwardSurvivorMap first last ordered
                    ((F.tower.history n).toHistory.activeStage r) (stages r hr).1 (stages r hr).2
                    (φ q)) j p < ε
    ) :
    ∀ (H : FiniteVolumeHyperbolicModel.{u}) (R ε : ℝ) (k : ℕ), 0 < R → 0 < ε →
      ∃ δ' T : ℝ, 0 < δ' ∧ 0 < T ∧ ∀ (t : ℝ) (_ht0 : 0 < t) (_htT : T ≤ t)
        (U : TopologicalSpace.Opens H.Carrier)
        (f : H.Carrier → (postStage F.observation t).Carrier),
        riemannianBallOf H.metric H.basepoint (2 * R) ⊆ U →
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U →
        IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => f x) →
        (∀ j : ℕ, j ≤ k + 3 → ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * R),
          Geometry.Hyperbolic.ckErr H (postMetric F.observation t) t⁻¹ f j p < δ') →
        ∃ fs : (s : ℝ) → s ∈ Icc t (2 * t) → H.Carrier → (postStage F.observation s).Carrier,
          (∀ p ∈ riemannianBallOf H.metric H.basepoint R, fs t ⟨le_rfl, by linarith⟩ p = f p) ∧
          ∀ (s : ℝ) (hs : s ∈ Icc t (2 * t)),
            ContMDiffOn (𝓡 3) (𝓡 3) ∞ (fs s hs) (riemannianBallOf H.metric H.basepoint R) ∧
            Set.InjOn (fs s hs) (riemannianBallOf H.metric H.basepoint R) ∧
            (∀ j : ℕ, j ≤ k → ∀ p ∈ riemannianBallOf H.metric H.basepoint R,
              Geometry.Hyperbolic.ckErr H (postMetric F.observation s) s⁻¹ (fs s hs) j p < ε) ∧
            ∃ (n : ℕ) (first last : Fin ((F.tower.history n).eventCount + 1))
              (ordered : first ≤ last) (a b : ℝ) (_ : a ≤ t) (_ : a ≤ s) (_ : s < b)
              (_ : b ≤ (F.tower.history n).horizon)
              (stages : ∀ r : Icc (0 : ℝ) (F.tower.history n).horizon, (r : ℝ) ∈ Ico a b →
                first ≤ (F.tower.history n).toHistory.activeStage r ∧
                  (F.tower.history n).toHistory.activeStage r ≤ last)
              (φ : H.Carrier →
                (F.tower.history n).toHistory.backwardSurvivorDomain first last ordered),
              ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ (riemannianBallOf H.metric H.basepoint R) ∧
              ∀ (r : Icc (0 : ℝ) (F.tower.history n).horizon) (hr : (r : ℝ) ∈ Ico a b)
                (hrs : (r : ℝ) ∈ Icc t (2 * t)),
                ∀ p ∈ riemannianBallOf H.metric H.basepoint R,
                  HEq ((F.tower.history n).toHistory.backwardSurvivorMap first last ordered
                    ((F.tower.history n).toHistory.activeStage r) (stages r hr).1 (stages r hr).2
                    (φ p)) (fs r hrs p) := by
  intro H R ε k hR hε
  obtain ⟨δB, TB, η₀, hδB, hTB, hη₀, hB⟩ := hWB H R ε k hR hε
  obtain ⟨δA, TA, hδA, hTA, hA⟩ := hWA H R η₀ η₀ hR hη₀ hη₀
  refine ⟨min δA δB, max TA TB, lt_min hδA hδB, lt_max_of_lt_left hTA, ?_⟩
  intro t ht0 htT U f hU hsm hemb herr0
  have htA : TA ≤ t := le_trans (le_max_left _ _) htT
  have htB : TB ≤ t := le_trans (le_max_right _ _) htT
  have herrA : ∀ j : ℕ, j ≤ 2 → ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * R),
      Geometry.Hyperbolic.ckErr H (postMetric F.observation t) t⁻¹ f j p < δA :=
    fun j hj p hp => lt_of_lt_of_le (herr0 j (by omega) p hp) (min_le_left _ _)
  have herrB : ∀ j : ℕ, j ≤ k + 3 → ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * R),
      Geometry.Hyperbolic.ckErr H (postMetric F.observation t) t⁻¹ f j p < δB :=
    fun j hj p hp => lt_of_lt_of_le (herr0 j (by omega) p hp) (min_le_right _ _)
  obtain ⟨n, first, last, ordered, a, b, hat, htb, hbh, stages, φ, hφ, hIC, h0, hdef⟩ :=
    hA t ht0 htA U f hU hsm hemb herrA (2 * t) ⟨by linarith, le_rfl⟩
  have hk := hB t ht0 htB U f hU hsm hemb herrB n first last ordered a b hat htb hbh stages φ hφ hIC h0 hdef
  have hball : riemannianBallOf H.metric H.basepoint R ⊆ riemannianBallOf H.metric H.basepoint (2 * R) :=
    riemannianBallOf_mono H.metric H.basepoint (by linarith)
  have hinj : Set.InjOn f (riemannianBallOf H.metric H.basepoint R) := by
    intro p hp q hq hpq
    have := hemb.isEmbedding.injective (a₁ := (⟨p, hU (hball hp)⟩ : U)) (a₂ := ⟨q, hU (hball hq)⟩) hpq
    exact congrArg Subtype.val this
  exact exists_fs_of_global_lift_strong H R ε k t ht0 f hinj n first last ordered a b hat.le htb hbh
    stages φ (hφ.mono hball) (fun r hr hrt p hp => hIC r hr hrt p (hball hp))
    (fun r hr hrs j hj p hp => hk r hr hrs j hj p hp)

end DifferentialGeometry.RicciFlow.LongTime

end
