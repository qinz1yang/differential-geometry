module

public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.MorreyDisk
public import DifferentialGeometry.Geometry.MinimalSurface.DiskConformal
public import DifferentialGeometry.Geometry.MinimalSurface.NeckExclusion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PersistentHyperbolicCores
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.DiskMetricLocality
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.OpenTargetDifferential
public import DifferentialGeometry.Geometry.MinimalSurface.SurvivorConfinement
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.SurgerySepWindow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.TransportedNonneg
public import DifferentialGeometry.Geometry.Metric.Distance.DiskDistanceScaling

public section

section SurvivorConfinementSource

set_option autoImplicit false
noncomputable section

open Set Filter Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.MinimalSurface
open DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X]

theorem disk_range_subset_of_neck_exclusion (g : SmoothRiemannianMetric 𝓘(ℝ, E) X)
    {U : TopologicalSpace.Opens X} (G : SmoothRiemannianMetric 𝓘(ℝ, E) U)
    {γU : freeLoop U} {q : C(closedDisk, U)} (hMor : IsMorreyDisk G γU q)
    (hloc : ∀ z : closedDisk, ∀ᶠ y : U in 𝓝 (q z), G.inner y = (g.restrictOpen U).inner y)
    (hlam : ∀ (d : ℂ → ℝ≥0∞) (z₀ : ℂ) (r : ℝ), z₀ ∈ Metric.ball (0 : ℂ) 1 → 0 < r →
      0 < (1 / 2 : ℝ) → d z₀ = 0 →
      (∀ x ∈ Metric.ball (0 : ℂ) 1, ∀ y ∈ Metric.ball (0 : ℂ) 1, d y ≤ d x +
        ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt (diskConformalFactor g
          ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) (x + t • (y - x))) *
            ‖y - x‖)) →
      IsCompact {z : ℂ | z ∈ Metric.ball (0 : ℂ) 1 ∧ d z ≤ ENNReal.ofReal r} →
      (∃ z ∈ Metric.ball (0 : ℂ) 1, d z = ENNReal.ofReal r) →
      (∀ z ∈ Metric.ball (0 : ℂ) 1, d z ≤ ENNReal.ofReal r →
        ∀ᶠ w in 𝓝 z, 1 / 2 ≤ metricScalarAt g (diskExtension
          ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) w)) →
      r ≤ 2 * Real.pi * Real.sqrt (2 / (3 * (1 / 2))))
    {ι : Type*} (N : ι → Set X) (Z : ι → X → ℝ)
    (hNECK : ∀ b, (∀ (z₀ : ℂ) (r : ℝ), z₀ ∈ Metric.ball (0 : ℂ) 1 → 0 < r →
        IsCompact {z : ℂ | z ∈ Metric.ball (0 : ℂ) 1 ∧ diskEDist g
          ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) z₀ z ≤ ENNReal.ofReal r} →
        (∃ z ∈ Metric.ball (0 : ℂ) 1, diskEDist g
          ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) z₀ z = ENNReal.ofReal r) →
        (∀ z ∈ Metric.ball (0 : ℂ) 1, diskEDist g
          ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) z₀ z ≤ ENNReal.ofReal r →
          ∀ᶠ w in 𝓝 z, 1 / 2 ≤ metricScalarAt g (diskExtension
            ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) w)) →
        r ≤ 2 * Real.pi * Real.sqrt (2 / (3 * (1 / 2)))) →
      ∀ ζ : closedDisk, ¬ (((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) ζ ∈ N b ∧
        Z b (((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) ζ) = 0))
    {Us V K₀ : Set X} {γ : freeLoop X} (hUs : IsOpen Us) (hV : IsOpen V) (hUV : Disjoint Us V)
    (hsep : ∀ x, (∀ b, ¬ (x ∈ N b ∧ Z b x = 0)) → x ∈ Us ∪ V) (hUK : Us ⊆ K₀)
    (hγ : ∀ θ, γ θ ∈ Us)
    (htr : DiskWeakJordanTrace γ ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q)) :
    range ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) ⊆ K₀ :=
  confined_in_survivor_of_neck_exclusion _ N Z hUs hV hUV hsep hUK hγ htr fun b =>
    hNECK b (radius_bound_of_conformal_open g G hMor hloc (by norm_num) hlam)

end DifferentialGeometry.RicciFlow.LongTime

end
end SurvivorConfinementSource

set_option autoImplicit false
noncomputable section

open Set Function Filter Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.MinimalSurface DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

section Top

variable {P : EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
  {cores : PersistentHyperbolicCores F K}

theorem range_subset_of_retained_bands (M : PrescribedCuspMeridianTop cores) {s : ℝ}
    (hs : M.exterior.start ≤ s) {ιb : Type*}
    (e : ιb → Set (postStage F.observation s).Carrier)
    (Nb : ιb → Set (postStage F.observation s).Carrier)
    (Zb : ιb → (postStage F.observation s).Carrier → ℝ)
    {Us V K₀ ι₀ : Set (postStage F.observation s).Carrier}
    (hUs : IsOpen Us) (hV : IsOpen V) (hUV : Disjoint Us V)
    (hsep : ∀ x, (∀ b, ¬ (x ∈ Nb b ∧ Zb b x = 0)) → x ∈ Us ∪ V) (hUK : Us ⊆ K₀)
    (hcrit : ∀ x ∈ ι₀, (∀ b, x ∉ e b) → x ∈ Us)
    (hγι : ∀ θ, M.transported s hs θ ∈ ι₀)
    (hneg : ∀ p ∈ cores.map M.model s (M.exterior.after_cores.trans hs) ''
      riemannianBallOf (cores.model M.model).metric (cores.model M.model).basepoint
        (cores.accuracy s)⁻¹, metricScalarAt (postMetric F.observation s) p < 0)
    (hslab : ∀ b, ∀ x ∈ e b, 0 ≤ metricScalarAt (postMetric F.observation s) x)
    (hband : ∀ b, ∃ c : ℝ, ∃ hc : 0 < c,
      IsOpen (Nb b) ∧ ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) 1 (Zb b) (Nb b) ∧
      closure {p | p ∈ Nb b ∧ |Zb b p| < 20} ⊆ Nb b ∧
      (∀ p ∈ Nb b, |Zb b p| < 20 → ∀ w : TangentSpace (𝓡 3) p,
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (Zb b) p w) ^ 2 ≤
          4 * (scaleMetric c hc (postMetric F.observation s)).inner p w w) ∧
      (∀ p ∈ Nb b, |Zb b p| < 20 →
        1 / 2 ≤ metricScalarAt (scaleMetric c hc (postMetric F.observation s)) p))
    (h6 : ∀ (U : TopologicalSpace.Opens (postStage F.observation s).Carrier)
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
      ∀ σ : ℝ, 0 < σ → ∀ (z₀ : ℂ) (r : ℝ), z₀ ∈ Metric.ball (0 : ℂ) 1 → 0 < r →
        IsCompact {z : ℂ | z ∈ Metric.ball (0 : ℂ) 1 ∧ diskEDist (postMetric F.observation s)
          ((⟨Subtype.val, continuous_subtype_val⟩ :
          C(U, (postStage F.observation s).Carrier)).comp q) z₀ z ≤ ENNReal.ofReal r} →
        (∃ z ∈ Metric.ball (0 : ℂ) 1, diskEDist (postMetric F.observation s)
          ((⟨Subtype.val, continuous_subtype_val⟩ :
          C(U, (postStage F.observation s).Carrier)).comp q) z₀ z = ENNReal.ofReal r) →
        (∀ z ∈ Metric.ball (0 : ℂ) 1, diskEDist (postMetric F.observation s)
          ((⟨Subtype.val, continuous_subtype_val⟩ :
          C(U, (postStage F.observation s).Carrier)).comp q) z₀ z ≤ ENNReal.ofReal r →
          ∀ᶠ w in 𝓝 z, σ ≤ metricScalarAt (postMetric F.observation s) (diskExtension
            ((⟨Subtype.val, continuous_subtype_val⟩ :
          C(U, (postStage F.observation s).Carrier)).comp q) w)) →
        r ≤ 2 * Real.pi * Real.sqrt (2 / (3 * σ))) :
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
        C(U, (postStage F.observation s).Carrier)).comp q) ⊆ K₀ := by
  intro U G γU q hsm hMor hloc htr hW hint himm
  have hg := h6 U G γU q hsm hMor hloc htr hW hint himm
  have hv := diskSmoothInterior_comp_val (E := EuclideanSpace ℝ (Fin 3)) hMor.smoothInterior
  refine confined_in_survivor_of_neck_exclusion _ Nb Zb hUs hV hUV hsep hUK
    (fun θ => hcrit _ (hγι θ) fun b =>
      transported_not_mem_of_scalar_nonneg M hs hneg e hslab θ b) htr fun b => ?_
  obtain ⟨c, hc, hN, hZ, hcl, hdz, hR⟩ := hband b
  have hS : ∀ p ∈ {p | p ∈ Nb b ∧ |Zb b p| < 20},
      0 ≤ metricScalarAt (postMetric F.observation s) p := by
    intro p hp
    have h1 := hR p hp.1 hp.2
    rw [metricScalarAt_scaleMetric] at h1
    exact (mul_nonneg_iff_of_pos_left (inv_pos.mpr hc)).1 (by linarith)
  exact not_mem_middle_sphere_of_stability_bound (scaleMetric c hc (postMetric F.observation s))
    hv hN hZ hcl hdz hR
    (diskTrace_not_mem_of_weakTrace htr fun θ =>
      transported_not_mem_closure_of_scalar_nonneg M hs hneg hS θ)
    (Metric.radius_bound_scale c hc _ hg (by norm_num))

theorem exists_retained_confinement (M : PrescribedCuspMeridianTop cores) (N : ℕ)
    (i : Fin (F.observation.history N).eventCount) {p : CutoffParameters}
    (R : GeometricCutoffRecord (F.observation.history N) i p)
    (hcol : ∀ b : ((F.observation.history N).event i).RetainedBoundaryIndex,
      100 < ((R.static b).delta)⁻¹)
    (hFL : i.castSucc ≤ i.succ) (J : Set ℝ)
    (hJh : ∀ t ∈ J, 0 ≤ t ∧ t ≤ (F.observation.history N).horizon)
    (hst : ∀ t (h0 : 0 ≤ t) (h1 : t ≤ (F.observation.history N).horizon), t ∈ J →
      i.castSucc ≤ (F.observation.history N).activeStage ⟨t, h0, h1⟩ ∧
        (F.observation.history N).activeStage ⟨t, h0, h1⟩ ≤ i.succ) :
    ∃ KD : Set ((F.observation.history N).backwardSurvivorDomain i.castSucc i.succ hFL),
      IsCompact KD ∧
      ∀ (s : ℝ) (hs : M.exterior.start ≤ s) (hsJ : s ∈ J)
        (hact : (F.observation.history N).activeStage ⟨s, (hJh s hsJ).1, (hJh s hsJ).2⟩ =
          i.castSucc),
        let e := sliceHomeo F.observation N i s (hJh s hsJ).1 (hJh s hsJ).2 hact
        (∀ θ, M.transported s hs θ ∈
          range (windowEmbed F.observation N i.castSucc i.succ hFL J hJh hst s hsJ)) →
        (∀ p ∈ cores.map M.model s (M.exterior.after_cores.trans hs) ''
          riemannianBallOf (cores.model M.model).metric (cores.model M.model).basepoint
            (cores.accuracy s)⁻¹, metricScalarAt (postMetric F.observation s) p < 0) →
        (∀ b : ((F.observation.history N).event i).RetainedBoundaryIndex,
          ∀ x ∈ e '' neckSlab R b (Icc 0 50),
            0 ≤ metricScalarAt (postMetric F.observation s) x) →
        (∀ b : ((F.observation.history N).event i).RetainedBoundaryIndex,
          ∃ (Nb : Set (postStage F.observation s).Carrier)
            (Zb : (postStage F.observation s).Carrier → ℝ) (c : ℝ) (hc : 0 < c),
          IsOpen Nb ∧ ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) 1 Zb Nb ∧
          closure {x | x ∈ Nb ∧ |Zb x| < 20} ⊆ Nb ∧
          (∀ x ∈ Nb, |Zb x| < 20 → ∀ w : TangentSpace (𝓡 3) x,
            (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) Zb x w) ^ 2 ≤
              4 * (scaleMetric c hc (postMetric F.observation s)).inner x w w) ∧
          (∀ x ∈ Nb, |Zb x| < 20 →
            1 / 2 ≤ metricScalarAt (scaleMetric c hc (postMetric F.observation s)) x) ∧
          e '' neckSlab R b {50} ⊆ {x | x ∈ Nb ∧ Zb x = 0}) →
        (∀ (U : TopologicalSpace.Opens (postStage F.observation s).Carrier)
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
          ∀ σ : ℝ, 0 < σ → ∀ (z₀ : ℂ) (r : ℝ), z₀ ∈ Metric.ball (0 : ℂ) 1 → 0 < r →
            IsCompact {z : ℂ | z ∈ Metric.ball (0 : ℂ) 1 ∧ diskEDist (postMetric F.observation s)
              ((⟨Subtype.val, continuous_subtype_val⟩ :
              C(U, (postStage F.observation s).Carrier)).comp q) z₀ z ≤ ENNReal.ofReal r} →
            (∃ z ∈ Metric.ball (0 : ℂ) 1, diskEDist (postMetric F.observation s)
              ((⟨Subtype.val, continuous_subtype_val⟩ :
              C(U, (postStage F.observation s).Carrier)).comp q) z₀ z = ENNReal.ofReal r) →
            (∀ z ∈ Metric.ball (0 : ℂ) 1, diskEDist (postMetric F.observation s)
              ((⟨Subtype.val, continuous_subtype_val⟩ :
              C(U, (postStage F.observation s).Carrier)).comp q) z₀ z ≤ ENNReal.ofReal r →
              ∀ᶠ w in 𝓝 z, σ ≤ metricScalarAt (postMetric F.observation s) (diskExtension
                ((⟨Subtype.val, continuous_subtype_val⟩ :
              C(U, (postStage F.observation s).Carrier)).comp q) w)) →
            r ≤ 2 * Real.pi * Real.sqrt (2 / (3 * σ))) →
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
            C(U, (postStage F.observation s).Carrier)).comp q) ⊆
            windowEmbed F.observation N i.castSucc i.succ hFL J hJh hst s hsJ ''
              interior KD := by
  obtain ⟨KD, hKD, h⟩ := exists_window_separation F.observation N i hFL J hJh hst R hcol
  refine ⟨KD, hKD, ?_⟩
  intro s hs hsJ hact e hγι hneg hslab hband h6
  obtain ⟨Us, V, hUo, hVo, hUV, hUK, hsep, hcrit⟩ := h s hsJ hact
  choose Nb Zb c hc hN hZ hcl hdz hR hcut using hband
  exact range_subset_of_retained_bands M hs (fun b => e '' neckSlab R b (Icc 0 50)) Nb Zb
    hUo hVo hUV (fun x hx => hsep x fun b hb => hx b (hcut b hb)) hUK hcrit hγι hneg hslab
    (fun b => ⟨c b, hc b, hN b, hZ b, hcl b, hdz b, hR b⟩) h6

end Top

end DifferentialGeometry.RicciFlow.LongTime
