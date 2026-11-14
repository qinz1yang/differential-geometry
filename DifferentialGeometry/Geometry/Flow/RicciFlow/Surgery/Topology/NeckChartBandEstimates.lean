module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.NeckBandEstimates
public import DifferentialGeometry.Geometry.Neck.ChartHeight

@[expose] public section

open DifferentialGeometry.CheegerGromovCompactness

set_option autoImplicit false
noncomputable section
open Set Manifold Filter
open DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M]

omit [IsManifold ThreeModel ∞ M] in
theorem closure_band_chart {δ : ℝ} {c : neckBuffer δ → M}
    (hc : IsSmoothEmbedding NeckCylinderModel ThreeModel ∞ c) (h20 : 20 ≤ δ⁻¹) :
    closure {p : M | p ∈ Set.range c ∧ |Neck.chartHeight c p| < 20} ⊆ Set.range c := by
  have hK : IsCompact (c '' {y : neckBuffer δ | |y.1.2| ≤ 20}) :=
    (isCompact_neckHeightLe δ 20 h20).image hc.contMDiff.continuous
  have hsub : {p : M | p ∈ Set.range c ∧ |Neck.chartHeight c p| < 20} ⊆
      c '' {y : neckBuffer δ | |y.1.2| ≤ 20} := by
    rintro _ ⟨⟨y, rfl⟩, hy⟩
    rw [Neck.chartHeight_chart hc.isEmbedding.injective] at hy
    exact ⟨y, hy.le, rfl⟩
  exact (closure_minimal hsub hK.isClosed).trans (Set.image_subset_range _ _)

theorem chart_band_estimates {δ : ℝ} {c : neckBuffer δ → M}
    (hc : IsSmoothEmbedding NeckCylinderModel ThreeModel ∞ c) (h20 : 20 ≤ δ⁻¹)
    (gm : SmoothRiemannianMetric ThreeModel M)
    (ĝ : SmoothRiemannianMetric NeckCylinderModel (neckBuffer δ))
    (hĝ : ∀ x V W, ĝ.inner x V W = gm.inner (c x)
      (mfderiv NeckCylinderModel ThreeModel c x V) (mfderiv NeckCylinderModel ThreeModel c x W))
    {a C : ℝ}
    (hR : ∀ x : neckBuffer δ, |x.1.2| < 20 → a ≤ metricScalarAt ĝ x)
    (hdz : ∀ x : neckBuffer δ, |x.1.2| < 20 → ∀ w : TangentSpace NeckCylinderModel x,
      (show ℝ from mfderiv NeckCylinderModel 𝓘(ℝ, ℝ) (fun y : neckBuffer δ => y.1.2) x w) ^ 2 ≤
        C * ĝ.inner x w w) :
    IsOpen (Set.range c) ∧
    ContMDiffOn ThreeModel 𝓘(ℝ, ℝ) ∞ (Neck.chartHeight c) (Set.range c) ∧
    closure {p : M | p ∈ Set.range c ∧ |Neck.chartHeight c p| < 20} ⊆ Set.range c ∧
    (∀ p ∈ Set.range c, |Neck.chartHeight c p| < 20 → a ≤ metricScalarAt gm p) ∧
    (∀ p ∈ Set.range c, |Neck.chartHeight c p| < 20 → ∀ w : TangentSpace ThreeModel p,
      (show ℝ from mfderiv ThreeModel 𝓘(ℝ, ℝ) (Neck.chartHeight c) p w) ^ 2 ≤
        C * gm.inner p w w) := by
  have hlocal := Neck.isLocalDiffeomorph_of_embedding hc
  have hEq : ĝ = localPullMetric gm c hlocal := by
    apply SmoothRiemannianMetric.ext_inner
    intro y V W
    rw [localPullMetric_inner, hĝ]
  refine ⟨Neck.isOpen_range_chart_of_embedding hc, Neck.contMDiffOn_chartHeight hc,
    closure_band_chart hc h20, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩ hz
    rw [Neck.chartHeight_chart hc.isEmbedding.injective] at hz
    have := hR x hz
    rwa [hEq, metricScalarAt_localPull] at this
  · rintro _ ⟨x, rfl⟩ hz w
    rw [Neck.chartHeight_chart hc.isEmbedding.injective] at hz
    obtain ⟨v, hv⟩ := (hlocal.mfderivToContinuousLinearEquiv (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) x).surjective w
    have hv' : mfderiv NeckCylinderModel ThreeModel c x v = w := by
      rw [← hv]
      exact (hlocal.mfderivToContinuousLinearEquiv_coe (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) x ▸ rfl)
    have hZ : MDifferentiableAt ThreeModel 𝓘(ℝ, ℝ) (Neck.chartHeight c) (c x) :=
      (((Neck.contMDiffOn_chartHeight hc) _ ⟨x, rfl⟩).contMDiffAt
        ((Neck.isOpen_range_chart_of_embedding hc).mem_nhds ⟨x, rfl⟩)).mdifferentiableAt
        (by simp)
    have hC : MDifferentiableAt NeckCylinderModel ThreeModel c x :=
      hc.contMDiff.mdifferentiableAt (by simp)
    have hcomp : Neck.chartHeight c ∘ c = fun y : neckBuffer δ => y.1.2 :=
      funext (Neck.chartHeight_chart hc.isEmbedding.injective)
    have hchain := mfderiv_comp x hZ hC
    rw [hcomp] at hchain
    have hdz' : (show ℝ from mfderiv ThreeModel 𝓘(ℝ, ℝ) (Neck.chartHeight c) (c x) w) =
        (show ℝ from mfderiv NeckCylinderModel 𝓘(ℝ, ℝ) (fun y : neckBuffer δ => y.1.2) x v) := by
      rw [hchain]
      change _ = (mfderiv ThreeModel 𝓘(ℝ, ℝ) (Neck.chartHeight c) (c x))
        (mfderiv NeckCylinderModel ThreeModel c x v)
      rw [hv']
    rw [hdz', ← hv', ← hĝ]
    exact hdz x hz v

end DifferentialGeometry.RicciFlow.Surgery.Topology
