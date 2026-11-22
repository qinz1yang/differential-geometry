module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.MeridianTop
public import DifferentialGeometry.Geometry.Metric.Pullback.Cross
public import DifferentialGeometry.Geometry.Metric.Family.WindowComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RightWindowMetricExtension
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.AnalyticAdmissibility
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateCutGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateDecomposition
public import DifferentialGeometry.Geometry.Metric.Conformal.CutoffProfileMetric
public import DifferentialGeometry.Geometry.Metric.Conformal.PositiveDomain
public import DifferentialGeometry.Geometry.MinimalSurface.MorreyLeastAreaSmooth

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Function Filter TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.MinimalSurface DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

section Discharge

variable {P : OrientedThreeStage.{u}} {g : P.Metric}

theorem hcmp_of_window (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) :
    ∀ (t₀ : ℝ)
      (G : ℝ → SmoothRiemannianMetric (𝓡 3) (postStage F.observation t₀).Carrier)
      (D : RealTimeInterval), MetricFamilySmoothOn D G → D.regular ∈ 𝓝 t₀ →
      ∀ (I : Set ℝ), IsOpen I → t₀ ∈ I →
      ∀ (Φ : ℝ → (postStage F.observation t₀).Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
        (postStage F.observation t₀).Carrier),
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
        (fun p : ℝ × (postStage F.observation t₀).Carrier => Φ p.1 p.2) (I ×ˢ univ) →
      Φ t₀ = Diffeomorph.refl (𝓡 3) (postStage F.observation t₀).Carrier ∞ →
      ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝 t₀, ∀ (p : (postStage F.observation t₀).Carrier)
        (w : TangentSpace (𝓡 3) p),
          (G t₀).inner p w w ≤ Real.exp ε *
            (G s).inner (Φ s p) (mfderiv (𝓡 3) (𝓡 3) (Φ s) p w)
              (mfderiv (𝓡 3) (𝓡 3) (Φ s) p w) := by
  intro t₀ G D hG hD I hI ht₀I Φ hΦ hΦ₀ ε hε
  have hJ : IsOpen (I ∩ D.regular) := hI.inter D.regular_isOpen
  have ht₀J : t₀ ∈ I ∩ D.regular := ⟨ht₀I, mem_of_mem_nhds hD⟩
  have h := Metric.Family.eventually_comparison_of_window G D hG hJ.uniqueDiffOn
    (fun t ht => D.regular_subset ht.2) ht₀J (fun p => Φ p.1 p.2)
    (hΦ.mono (prod_mono inter_subset_left subset_rfl)) (fun x => by rw [hΦ₀]; rfl) hε
  rw [hJ.nhdsWithin_eq ht₀J] at h
  filter_upwards [h] with s hs p w
  exact (hs p w).1

variable {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ} {cores : PersistentHyperbolicCores F K}

theorem hrightE_of_window (M : PrescribedCuspMeridianTop cores) :
    ∃ T₁ : ℝ, M.exterior.start ≤ T₁ ∧
      ∀ (t₀ : ℝ) (ht₀ : M.exterior.start ≤ t₀), T₁ ≤ t₀ → t₀ ∈ F.observation.eventTimes →
      ∀ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∀ (s : ℝ) (hs : M.exterior.start ≤ s),
        t₀ < s → s < t₀ + η →
        ∃ φ : (postStage F.observation t₀).Carrier → (postStage F.observation s).Carrier,
          ContMDiff (𝓡 3) (𝓡 3) ∞ φ ∧ MapsTo φ (M.exterior.region t₀) (M.exterior.region s) ∧
          (∀ θ, φ (M.transported t₀ ht₀ θ) = M.transported s hs θ) ∧
          ∀ (p : (postStage F.observation t₀).Carrier) (w : TangentSpace (𝓡 3) p),
            (postMetric F.observation s).inner (φ p) (mfderiv (𝓡 3) (𝓡 3) φ p w)
                (mfderiv (𝓡 3) (𝓡 3) φ p w) ≤
              Real.exp ε * (postMetric F.observation t₀).inner p w w := by
  refine ⟨M.exterior.start + 1, by linarith, fun t₀ ht₀ hT₁ _ ε hε => ?_⟩
  have hlt : M.exterior.start < t₀ := by linarith
  obtain ⟨b₁, hb₁, hno⟩ := exists_noEvent_right_interval F.observation t₀
  obtain ⟨b, D, G, Φ, htb, -, hG, hIcoD, -, hG₀, -, -, hΦ, hΦ₀, hι⟩ :=
    window_data_right_of_no_event cores M.exterior M.model M.port M.loop M.transported
      M.prescribed hlt hb₁ hno
  have hev := Metric.Family.eventually_comparison_of_window G D hG (uniqueDiffOn_Ico t₀ b) hIcoD
    (left_mem_Ico.2 htb) (fun p => Φ p.1 p.2) hΦ (fun x => by rw [hΦ₀]; rfl) hε
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  refine ⟨min η (b - t₀), lt_min hη (by linarith), fun s hs hlo hhi => ?_⟩
  have hsI : s ∈ Ico t₀ b := ⟨hlo.le, by linarith [min_le_right η (b - t₀)]⟩
  have hsB : s ∈ Metric.ball t₀ η := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [min_le_left η (b - t₀)]
  have hcs := hball ⟨hsB, hsI⟩
  obtain ⟨ι, hGι, hγι, hWι⟩ := hι s hsI hs
  refine ⟨(Φ s).trans ι, ((Φ s).trans ι).contMDiff, ?_, fun θ => hγι θ, ?_⟩
  · intro p hp
    rw [← hWι]
    exact ⟨p, hp, rfl⟩
  · intro p w
    have key : (Diffeomorph.pullbackMetricCross (postMetric F.observation s) ι).inner (Φ s p)
        (mfderiv (𝓡 3) (𝓡 3) (Φ s) p w) (mfderiv (𝓡 3) (𝓡 3) (Φ s) p w) ≤
          Real.exp ε * (postMetric F.observation t₀).inner p w w := by
      have h2 := (hcs p w).2
      rw [hGι, hG₀] at h2
      exact h2
    rw [← Diffeomorph.pullbackMetricCross_trans_inner, Diffeomorph.pullbackMetricCross_inner] at key
    exact key

end Discharge

end DifferentialGeometry.RicciFlow.LongTime
