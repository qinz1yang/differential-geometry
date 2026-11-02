import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.InteriorImmersion
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.MorreyAreaComparison
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false
noncomputable section

open Set Function Filter Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.MinimalSurface
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

section Window

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]

theorem tpw_of_window_compact {D : Type*} [TopologicalSpace D]
    (gX : SmoothRiemannianMetric 𝓘(ℝ, E) X) (gY : SmoothRiemannianMetric 𝓘(ℝ, E) Y)
    {ι : D → X} (hι : Topology.IsOpenEmbedding ι) {φ : X → Y}
    (hφ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ (range ι)) {W₀ : Set X} {W₁ : Set Y}
    (hW : MapsTo φ (W₀ ∩ range ι) W₁) {KD : Set D} {c : ℝ}
    (hmet : ∀ p ∈ ι '' KD, ∀ w : TangentSpace 𝓘(ℝ, E) p,
      gY.inner (φ p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ p w) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ p w) ≤
        c * gX.inner p w w) :
    IsOpen (ι '' interior KD) ∧ ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ (ι '' interior KD) ∧
      MapsTo φ (ι '' interior KD ∩ W₀) W₁ ∧
      ∀ p ∈ ι '' interior KD, ∀ w : TangentSpace 𝓘(ℝ, E) p,
        gY.inner (φ p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ p w) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ p w) ≤
          c * gX.inner p w w :=
  ⟨hι.isOpenMap _ isOpen_interior, hφ.mono (image_subset_range _ _),
    fun _ hp => hW ⟨hp.2, image_subset_range _ _ hp.1⟩,
    fun p hp => hmet p (image_mono interior_subset hp)⟩

end Window

section Top

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
  {cores : PersistentHyperbolicCores F K}

theorem ht_left_at_event (M : PrescribedCuspMeridianTop cores)
    (hpkt : ∃ T₁ : ℝ, M.exterior.start ≤ T₁ ∧
      ∀ (t₀ : ℝ) (ht₀ : M.exterior.start ≤ t₀), T₁ ≤ t₀ → t₀ ∈ F.observation.eventTimes →
      ∀ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∀ (s : ℝ) (hs : M.exterior.start ≤ s), T₁ ≤ s →
        t₀ - η < s → s < t₀ →
        ∃ (K₀ : Set (postStage F.observation s).Carrier)
          (φ : (postStage F.observation s).Carrier → (postStage F.observation t₀).Carrier),
          IsOpen K₀ ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ K₀ ∧
          MapsTo φ (K₀ ∩ M.exterior.region s) (M.exterior.region t₀) ∧
          (∀ θ, φ (M.transported s hs θ) = M.transported t₀ ht₀ θ) ∧
          (∀ p ∈ K₀, ∀ w : TangentSpace (𝓡 3) p,
            (postMetric F.observation t₀).inner (φ p) (mfderiv (𝓡 3) (𝓡 3) φ p w)
                (mfderiv (𝓡 3) (𝓡 3) φ p w) ≤
              Real.exp ε * (postMetric F.observation s).inner p w w) ∧
          ∀ (U : TopologicalSpace.Opens (postStage F.observation s).Carrier)
            (G : SmoothRiemannianMetric (𝓡 3) U) (γU : freeLoop U) (q : C(closedDisk, U)),
            IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γU →
            IsMorreyDisk G γU q →
            (∀ z : closedDisk, ∀ᶠ y : U in 𝓝 (q z),
              G.inner y = ((postMetric F.observation s).restrictOpen U).inner y) →
            DiskWeakJordanTrace (M.transported s hs)
              ((⟨Subtype.val, continuous_subtype_val⟩ :
                C(U, (postStage F.observation s).Carrier)).comp q) →
            range ((⟨Subtype.val, continuous_subtype_val⟩ :
              C(U, (postStage F.observation s).Carrier)).comp q) ⊆ M.exterior.region s →
            (∀ z : closedDisk, ‖(z : ℂ)‖ < 1 →
              ((⟨Subtype.val, continuous_subtype_val⟩ :
                C(U, (postStage F.observation s).Carrier)).comp q) z ∈
                interior (M.exterior.region s)) →
            (∀ Q : ℂ → U, SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Q →
              ∀ z ∈ Metric.ball (0 : ℂ) 1, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) Q z)) →
            range ((⟨Subtype.val, continuous_subtype_val⟩ :
              C(U, (postStage F.observation s).Carrier)).comp q) ⊆ K₀) :
    ∃ T₁ : ℝ, M.exterior.start ≤ T₁ ∧
      ∀ (t₀ : ℝ) (ht₀ : M.exterior.start ≤ t₀), T₁ ≤ t₀ → t₀ ∈ F.observation.eventTimes →
      ∀ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∀ (s : ℝ) (hs : M.exterior.start ≤ s), T₁ ≤ s →
        t₀ - η < s → s < t₀ →
        ∃ (v : C(closedDisk, (postStage F.observation s).Carrier))
          (K₀ : Set (postStage F.observation s).Carrier)
          (φ : (postStage F.observation s).Carrier → (postStage F.observation t₀).Carrier),
          DiskSmoothUpToBoundary (E := EuclideanSpace ℝ (Fin 3)) v ∧
          DiskWeakJordanTrace (M.transported s hs) v ∧ range v ⊆ M.exterior.region s ∧
          riemannianDiskArea (postMetric F.observation s) v ≤
            morreyLeastAreaS (postMetric F.observation s) (M.exterior.region s)
              (M.transported s hs) ∧
          range v ⊆ K₀ ∧ IsOpen K₀ ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ K₀ ∧
          MapsTo φ (K₀ ∩ M.exterior.region s) (M.exterior.region t₀) ∧
          (∀ θ, φ (M.transported s hs θ) = M.transported t₀ ht₀ θ) ∧
          ∀ p ∈ K₀, ∀ w : TangentSpace (𝓡 3) p,
            (postMetric F.observation t₀).inner (φ p) (mfderiv (𝓡 3) (𝓡 3) φ p w)
                (mfderiv (𝓡 3) (𝓡 3) φ p w) ≤
              Real.exp ε * (postMetric F.observation s).inner p w w := by
  obtain ⟨a, ha, T₀, h₀, -, -, hH⟩ :=
    M.exists_eventual_confined_morrey_disk_interior_immersion M.exterior.start
  obtain ⟨T₁, -, hP⟩ := hpkt
  refine ⟨max T₀ T₁, h₀.trans (le_max_left _ _), fun t₀ ht₀ hT hE ε hε => ?_⟩
  obtain ⟨η, hη, hd⟩ := hP t₀ ht₀ ((le_max_right _ _).trans hT) hE ε hε
  refine ⟨η, hη, fun s hs hTs hlo hhi => ?_⟩
  obtain ⟨K₀, φ, hK, hφ, hφW, hγφ, hmet, hconf⟩ :=
    hd s hs ((le_max_right _ _).trans hTs) hlo hhi
  have hT₀s : T₀ ≤ s := (le_max_left _ _).trans hTs
  obtain ⟨ρ, hρ, hreg, -, -, γU, q, hγ, hsm, hMor, hrange, hint, -, -, hweak, hloc, ⟨Q, hQ⟩,
    himm⟩ := hH T₀ le_rfl s hT₀s
  have h1 := morreyAreaS_eq_area F.observation M.exterior.region T₀
    (fun t ht => M.transported t (h₀.trans ht)) s hT₀s a ha ρ hρ hreg γU q hγ hsm hMor hrange
  have h2 := morreyAreaS_eq F.observation M.exterior.region T₀
    (fun t ht => M.transported t (h₀.trans ht)) s hT₀s
  refine ⟨(⟨Subtype.val, continuous_subtype_val⟩ :
      C(_, (postStage F.observation s).Carrier)).comp q, K₀, φ,
    (hQ.comp ⟨Subtype.val, continuous_subtype_val⟩ contMDiff_subtype_val).smoothUpToBoundary,
    hweak, hrange, (h1.symm.trans h2).le,
    hconf _ _ γU q hsm hMor (fun z => (hloc z).mono fun y hy => hy.1) hweak hrange hint himm,
    hK, hφ, hφW, hγφ, hmet⟩

end Top

end DifferentialGeometry.RicciFlow.LongTime
