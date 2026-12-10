module

public import DifferentialGeometry.Geometry.Measure.Area.ManifoldLipschitz
public import DifferentialGeometry.Geometry.Metric.ChartLipschitz
public import DifferentialGeometry.Geometry.Metric.CompactSourceLipschitz
public import DifferentialGeometry.Topology.MetricSpace.Lipschitz

public section

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set Filter Metric
open DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

section Disk

variable {Y : Type*} [PseudoEMetricSpace Y]

theorem lipschitz_of_local_closedDisk (f : closedDisk → Y)
    (hloc : ∀ z : closedDisk, ∃ s ∈ 𝓝 z, ∃ K : ℝ≥0, ∀ x ∈ s, ∀ y ∈ s,
      edist (f x) (f y) ≤ (K : ℝ≥0∞) * edist x y) :
    ∃ K : ℝ≥0, ∀ x y : closedDisk, edist (f x) (f y) ≤ (K : ℝ≥0∞) * edist x y := _root_.lipschitzOn_closedDisk_of_locallyLipschitzOn hloc

theorem lipschitzOn_glue_closedDisk {w f₁ f₂ : closedDisk → Y} {ψ : closedDisk → ℝ}
    (hψ : Continuous ψ) {c : ℝ} (hw₁ : ∀ x, ψ x ≤ c → w x = f₁ x)
    (hw₂ : ∀ x, c ≤ ψ x → w x = f₂ x) (z₀ : closedDisk) (r : ℝ) {K : ℝ≥0}
    (h₁ : ∀ x ∈ ball z₀ r, ∀ y ∈ ball z₀ r, ψ x ≤ c → ψ y ≤ c →
      edist (f₁ x) (f₁ y) ≤ (K : ℝ≥0∞) * edist x y)
    (h₂ : ∀ x ∈ ball z₀ r, ∀ y ∈ ball z₀ r, c ≤ ψ x → c ≤ ψ y →
      edist (f₂ x) (f₂ y) ≤ (K : ℝ≥0∞) * edist x y) :
    ∀ x ∈ ball z₀ r, ∀ y ∈ ball z₀ r, edist (w x) (w y) ≤ (K : ℝ≥0∞) * edist x y := by
  let s : Set ℂ := Metric.closedBall (0 : ℂ) 1 ∩ Metric.ball (z₀ : ℂ) r
  have hs : Convex ℝ s := (convex_closedBall (0 : ℂ) 1).inter (convex_ball (z₀ : ℂ) r)
  let W : s → Y := fun x => w ⟨x.1, x.2.1⟩
  let F1 : s → Y := fun x => f₁ ⟨x.1, x.2.1⟩
  let F2 : s → Y := fun x => f₂ ⟨x.1, x.2.1⟩
  let Ψ : s → ℝ := fun x => ψ ⟨x.1, x.2.1⟩
  have hsub : Continuous (fun x : s => (⟨x.1, x.2.1⟩ : closedDisk)) :=
    continuous_subtype_val.subtype_mk (fun x => x.2.1)
  have hΨ : Continuous Ψ := hψ.comp hsub
  have hw1 : ∀ x : s, Ψ x ≤ c → W x = F1 x := by
    intro x hx
    exact hw₁ ⟨x.1, x.2.1⟩ hx
  have hw2 : ∀ x : s, c ≤ Ψ x → W x = F2 x := by
    intro x hx
    exact hw₂ ⟨x.1, x.2.1⟩ hx
  have h1 : ∀ x : s, ∀ y : s, Ψ x ≤ c → Ψ y ≤ c →
      edist (F1 x) (F1 y) ≤ K * edist x y := by
    intro x y hx hy
    exact h₁ ⟨x.1, x.2.1⟩ x.2.2 ⟨y.1, y.2.1⟩ y.2.2 hx hy
  have h2 : ∀ x : s, ∀ y : s, c ≤ Ψ x → c ≤ Ψ y →
      edist (F2 x) (F2 y) ≤ K * edist x y := by
    intro x y hx hy
    exact h₂ ⟨x.1, x.2.1⟩ x.2.2 ⟨y.1, y.2.1⟩ y.2.2 hx hy
  have hpiece := _root_.lipschitzOn_piecewise_of_continuous_level (s := s) hs
    (w := W) (f₁ := F1) (f₂ := F2) (ψ := Ψ) hΨ hw1 hw2 h1 h2
  intro x hx y hy
  have h := hpiece ⟨(x : ℂ), ⟨x.2, hx⟩⟩ ⟨(y : ℂ), ⟨y.2, hy⟩⟩
  simpa only [W, Subtype.coe_eta, Subtype.edist_eq] using h

end Disk

section Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem exists_local_riemannianEDistOf_comparison [T3Space Y]
    (g₁ g₂ : SmoothRiemannianMetric 𝓘(ℝ, E) Y) (p : Y) :
    ∃ s ∈ 𝓝 p, ∃ K : ℝ≥0, ∀ y ∈ s, ∀ y' ∈ s,
      riemannianEDistOf g₂ y y' ≤ (K : ℝ≥0∞) * riemannianEDistOf g₁ y y' := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : Y → Type _) := ⟨g₁.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : Y → Type _) :=
    ⟨g₁.inner, g₁.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : PseudoEMetricSpace Y := .ofRiemannianMetric 𝓘(ℝ, E) Y
  obtain ⟨K₁, s₁, hs₁, hK₁⟩ := DifferentialGeometry.Geometry.Metric.exists_lipschitzOnWith_extChartAt (I := 𝓘(ℝ, E)) p
  obtain ⟨C, S, hS, hC⟩ := exists_local_source_riemannian_lipschitz g₂
    (isOpen_extChartAt_target p) (contMDiffOn_extChartAt_symm p) (mem_extChartAt_target p)
  refine ⟨s₁ ∩ (extChartAt 𝓘(ℝ, E) p).source ∩ (extChartAt 𝓘(ℝ, E) p) ⁻¹' S,
    inter_mem (inter_mem hs₁ (extChartAt_source_mem_nhds p))
      ((continuousAt_extChartAt p).preimage_mem_nhds hS), C * K₁, ?_⟩
  rintro y ⟨⟨hy₁, hysrc⟩, hyS⟩ y' ⟨⟨hy₁', hysrc'⟩, hyS'⟩
  have h1 := hC _ hyS _ hyS'
  rw [(extChartAt 𝓘(ℝ, E) p).left_inv hysrc, (extChartAt 𝓘(ℝ, E) p).left_inv hysrc'] at h1
  have h2 : edist (extChartAt 𝓘(ℝ, E) p y) (extChartAt 𝓘(ℝ, E) p y') ≤
      (K₁ : ℝ≥0∞) * riemannianEDistOf g₁ y y' := hK₁ hy₁ hy₁'
  refine h1.trans ?_
  rw [ENNReal.coe_mul, mul_assoc]
  gcongr

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem lipschitz_change_metric [T3Space Y] (g₁ g₂ : SmoothRiemannianMetric 𝓘(ℝ, E) Y)
    {w : closedDisk → Y} {L : ℝ≥0}
    (hw : ∀ z z', riemannianEDistOf g₁ (w z) (w z') ≤ (L : ℝ≥0∞) * edist z z') :
    ∃ K : ℝ≥0, ∀ z z', riemannianEDistOf g₂ (w z) (w z') ≤ (K : ℝ≥0∞) * edist z z' := by
  have hwc : Continuous w := continuous_of_riemannian_lipschitz g₁ hw
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : Y → Type _) := ⟨g₂.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : Y → Type _) :=
    ⟨g₂.inner, g₂.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : PseudoEMetricSpace Y := .ofRiemannianMetric 𝓘(ℝ, E) Y
  obtain ⟨K, hK⟩ := lipschitz_of_local_closedDisk w (fun z₀ => by
    obtain ⟨s, hs, K, hK⟩ := exists_local_riemannianEDistOf_comparison g₁ g₂ (w z₀)
    refine ⟨w ⁻¹' s, hwc.continuousAt.preimage_mem_nhds hs, K * L, fun x hx y hy => ?_⟩
    change riemannianEDistOf g₂ (w x) (w y) ≤ _
    refine (hK _ hx _ hy).trans ?_
    rw [ENNReal.coe_mul, mul_assoc]
    gcongr
    exact hw x y)
  exact ⟨K, fun z z' => hK z z'⟩

end Metric

end DifferentialGeometry.Geometry
