module

public import DifferentialGeometry.Geometry.Neck.StaticCap
public import DifferentialGeometry.Geometry.Neck.NeckBandEstimates
public import DifferentialGeometry.Geometry.Submanifold.EqualDimensionImmersion
public import DifferentialGeometry.Topology.Manifold.ImmersionDifferential
public import DifferentialGeometry.Topology.Manifold.OpenEmbedding
public import DifferentialGeometry.Topology.Manifold.OpenFunctionExtension

@[expose] public section


set_option autoImplicit false
noncomputable section
open Set Manifold Filter
open DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology
open scoped EuclideanSpace
open DifferentialGeometry.Geometry.Neck.StaticCap

namespace DifferentialGeometry.Geometry.Neck

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold Background.ThreeModel ∞ M] [T2Space M]

def chartHeight {δ : ℝ} (c : neckBuffer δ → M) : M → ℝ :=
  Function.extend c (fun y : neckBuffer δ => y.1.2) (fun _ => 0)

omit [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold Background.ThreeModel ∞ M] [T2Space M] in
theorem chartHeight_chart {δ : ℝ} {c : neckBuffer δ → M} (hc : Function.Injective c)
    (x : neckBuffer δ) : chartHeight c (c x) = x.1.2 :=
  hc.extend_apply _ _ x

omit [IsManifold Background.ThreeModel ∞ M] [T2Space M] in
theorem isLocalDiffeomorph_of_embedding {δ : ℝ} {c : neckBuffer δ → M}
    (hc : IsSmoothEmbedding NeckCylinderModel Background.ThreeModel ∞ c) :
    IsLocalDiffeomorph NeckCylinderModel Background.ThreeModel ∞ c := fun y =>
  DifferentialGeometry.Geometry.isLocalDiffeomorphAt_of_isImmersionAt_of_finrank_eq
    (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace, Module.finrank_prod]) (hc.isImmersion.isImmersionAt y)

omit [T2Space M] in
theorem exists_chart_diffeo {δ : ℝ} {c : neckBuffer δ → M}
    (hc : IsSmoothEmbedding NeckCylinderModel Background.ThreeModel ∞ c) :
    ∃ (V : TopologicalSpace.Opens M) (Φ : neckBuffer δ ≃ₘ⟮NeckCylinderModel, Background.ThreeModel⟯ V),
      (V : Set M) = Set.range c ∧ (∀ x, (Φ x : M) = c x) ∧ (∀ y : V, c (Φ.symm y) = (y : M)) := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) =
      Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace := by
    simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]
  have hinj : ∀ y : neckBuffer δ,
      Function.Injective (mfderiv NeckCylinderModel Background.ThreeModel c y) :=
    fun y => injective_mfderiv_of_isImmersionAt NeckCylinderModel Background.ThreeModel c y
      (hc.isImmersion.isImmersionAt y)
  exact exists_diffeomorph_onto_range_of_injective_immersion (I := NeckCylinderModel)
    (J := Background.ThreeModel) c hc.contMDiff hc.isEmbedding.injective hinj hdim

omit [T2Space M] in
theorem isOpen_range_chart_of_embedding {δ : ℝ} {c : neckBuffer δ → M}
    (hc : IsSmoothEmbedding NeckCylinderModel Background.ThreeModel ∞ c) : IsOpen (Set.range c) := by
  obtain ⟨V, Φ, hV, -, -⟩ := exists_chart_diffeo hc
  rw [← hV]
  exact V.isOpen

omit [T2Space M] in
theorem contMDiffOn_chartHeight {δ : ℝ} {c : neckBuffer δ → M}
    (hc : IsSmoothEmbedding NeckCylinderModel Background.ThreeModel ∞ c) :
    ContMDiffOn Background.ThreeModel 𝓘(ℝ, ℝ) ∞ (chartHeight c) (Set.range c) := by
  obtain ⟨V, Φ, hV, hΦ, hΦ'⟩ := exists_chart_diffeo hc
  have hq : ContMDiff NeckCylinderModel 𝓘(ℝ) ∞ (fun y : neckBuffer δ => y.1.2) :=
    contMDiff_snd.comp contMDiff_subtype_val
  have hf : ContMDiff Background.ThreeModel 𝓘(ℝ) ∞ (fun y : V => ((Φ.symm y : neckBuffer δ)).1.2) :=
    hq.comp Φ.symm.contMDiff
  have h := contMDiffOn_extend_from_open V (fun y : V => ((Φ.symm y : neckBuffer δ)).1.2)
    (fun _ => 0) (A := Set.univ) isOpen_univ hf.contMDiffOn
  rw [Set.image_univ, Subtype.range_coe, hV] at h
  refine h.congr ?_
  rintro _ ⟨x, rfl⟩
  rw [chartHeight_chart hc.isEmbedding.injective, ← hΦ x,
    Subtype.val_injective.extend_apply]
  exact congrArg (fun y : neckBuffer δ => y.1.2) (Φ.symm_apply_apply x).symm

omit [IsManifold Background.ThreeModel ∞ M] in
theorem closure_band_chart {δ : ℝ} {c : neckBuffer δ → M}
    (hc : IsSmoothEmbedding NeckCylinderModel Background.ThreeModel ∞ c) (h20 : 20 ≤ δ⁻¹) :
    closure {p : M | p ∈ Set.range c ∧ |chartHeight c p| < 20} ⊆ Set.range c := by
  have hK : IsCompact (c '' {y : neckBuffer δ | |y.1.2| ≤ 20}) :=
    (isCompact_neckHeightLe δ 20 h20).image hc.contMDiff.continuous
  have hsub : {p : M | p ∈ Set.range c ∧ |chartHeight c p| < 20} ⊆
      c '' {y : neckBuffer δ | |y.1.2| ≤ 20} := by
    rintro _ ⟨⟨y, rfl⟩, hy⟩
    rw [chartHeight_chart hc.isEmbedding.injective] at hy
    exact ⟨y, hy.le, rfl⟩
  exact (closure_minimal hsub hK.isClosed).trans (Set.image_subset_range _ _)

theorem chart_band_estimates {δ : ℝ} {c : neckBuffer δ → M}
    (hc : IsSmoothEmbedding NeckCylinderModel Background.ThreeModel ∞ c) (h20 : 20 ≤ δ⁻¹)
    (gm : SmoothRiemannianMetric Background.ThreeModel M)
    (ĝ : SmoothRiemannianMetric NeckCylinderModel (neckBuffer δ))
    (hĝ : ∀ x V W, ĝ.inner x V W = gm.inner (c x)
      (mfderiv NeckCylinderModel Background.ThreeModel c x V) (mfderiv NeckCylinderModel Background.ThreeModel c x W))
    {a C : ℝ}
    (hR : ∀ x : neckBuffer δ, |x.1.2| < 20 → a ≤ metricScalarAt ĝ x)
    (hdz : ∀ x : neckBuffer δ, |x.1.2| < 20 → ∀ w : TangentSpace NeckCylinderModel x,
      (show ℝ from mfderiv NeckCylinderModel 𝓘(ℝ, ℝ) (fun y : neckBuffer δ => y.1.2) x w) ^ 2 ≤
        C * ĝ.inner x w w) :
    IsOpen (Set.range c) ∧
    ContMDiffOn Background.ThreeModel 𝓘(ℝ, ℝ) ∞ (chartHeight c) (Set.range c) ∧
    closure {p : M | p ∈ Set.range c ∧ |chartHeight c p| < 20} ⊆ Set.range c ∧
    (∀ p ∈ Set.range c, |chartHeight c p| < 20 → a ≤ metricScalarAt gm p) ∧
    (∀ p ∈ Set.range c, |chartHeight c p| < 20 → ∀ w : TangentSpace Background.ThreeModel p,
      (show ℝ from mfderiv Background.ThreeModel 𝓘(ℝ, ℝ) (chartHeight c) p w) ^ 2 ≤
        C * gm.inner p w w) := by
  have hlocal := isLocalDiffeomorph_of_embedding hc
  have hEq : ĝ = localPullMetric gm c hlocal := by
    apply SmoothRiemannianMetric.ext_inner
    intro y V W
    rw [localPullMetric_inner, hĝ]
  refine ⟨isOpen_range_chart_of_embedding hc, contMDiffOn_chartHeight hc,
    closure_band_chart hc h20, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩ hz
    rw [chartHeight_chart hc.isEmbedding.injective] at hz
    have := hR x hz
    rwa [hEq, metricScalarAt_localPull] at this
  · rintro _ ⟨x, rfl⟩ hz w
    rw [chartHeight_chart hc.isEmbedding.injective] at hz
    obtain ⟨v, hv⟩ := (hlocal.mfderivToContinuousLinearEquiv (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) x).surjective w
    have hv' : mfderiv NeckCylinderModel Background.ThreeModel c x v = w := by
      rw [← hv]
      exact (hlocal.mfderivToContinuousLinearEquiv_coe (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) x ▸ rfl)
    have hZ : MDifferentiableAt Background.ThreeModel 𝓘(ℝ, ℝ) (chartHeight c) (c x) :=
      (((contMDiffOn_chartHeight hc) _ ⟨x, rfl⟩).contMDiffAt
        ((isOpen_range_chart_of_embedding hc).mem_nhds ⟨x, rfl⟩)).mdifferentiableAt
        (by simp)
    have hC : MDifferentiableAt NeckCylinderModel Background.ThreeModel c x :=
      hc.contMDiff.mdifferentiableAt (by simp)
    have hcomp : chartHeight c ∘ c = fun y : neckBuffer δ => y.1.2 :=
      funext (chartHeight_chart hc.isEmbedding.injective)
    have hchain := mfderiv_comp x hZ hC
    rw [hcomp] at hchain
    have hdz' : (show ℝ from mfderiv Background.ThreeModel 𝓘(ℝ, ℝ) (chartHeight c) (c x) w) =
        (show ℝ from mfderiv NeckCylinderModel 𝓘(ℝ, ℝ) (fun y : neckBuffer δ => y.1.2) x v) := by
      rw [hchain]
      change _ = (mfderiv Background.ThreeModel 𝓘(ℝ, ℝ) (chartHeight c) (c x))
        (mfderiv NeckCylinderModel Background.ThreeModel c x v)
      rw [hv']
    rw [hdz', ← hv', ← hĝ]
    exact hdz x hz v

omit [IsManifold Background.ThreeModel ∞ M] in
theorem closure_height_set_chart {δ : ℝ} {c : neckBuffer δ → M}
    (hc : IsSmoothEmbedding NeckCylinderModel Background.ThreeModel ∞ c) {T : Set ℝ}
    (hT : ∀ z ∈ T, |z| ≤ δ⁻¹) :
    closure {p : M | p ∈ Set.range c ∧ chartHeight c p ∈ T} ⊆ Set.range c := by
  have hK : IsCompact (c '' {y : neckBuffer δ | |y.1.2| ≤ δ⁻¹}) :=
    (isCompact_neckHeightLe δ δ⁻¹ le_rfl).image hc.contMDiff.continuous
  have hsub : {p : M | p ∈ Set.range c ∧ chartHeight c p ∈ T} ⊆
      c '' {y : neckBuffer δ | |y.1.2| ≤ δ⁻¹} := by
    rintro _ ⟨⟨y, rfl⟩, hy⟩
    rw [chartHeight_chart hc.isEmbedding.injective] at hy
    exact ⟨y, hT _ hy, rfl⟩
  exact (closure_minimal hsub hK.isClosed).trans (Set.image_subset_range _ _)

theorem chart_band_estimates_wide {δ : ℝ} {c : neckBuffer δ → M}
    (hc : IsSmoothEmbedding NeckCylinderModel Background.ThreeModel ∞ c)
    (gm : SmoothRiemannianMetric Background.ThreeModel M)
    (ĝ : SmoothRiemannianMetric NeckCylinderModel (neckBuffer δ))
    (hĝ : ∀ x V W, ĝ.inner x V W = gm.inner (c x)
      (mfderiv NeckCylinderModel Background.ThreeModel c x V) (mfderiv NeckCylinderModel Background.ThreeModel c x W))
    {a C : ℝ} {T : Set ℝ}
    (hR : ∀ x : neckBuffer δ, x.1.2 ∈ T → a ≤ metricScalarAt ĝ x)
    (hdz : ∀ x : neckBuffer δ, x.1.2 ∈ T → ∀ w : TangentSpace NeckCylinderModel x,
      (show ℝ from mfderiv NeckCylinderModel 𝓘(ℝ, ℝ) (fun y : neckBuffer δ => y.1.2) x w) ^ 2 ≤
        C * ĝ.inner x w w) :
    (∀ p ∈ Set.range c, chartHeight c p ∈ T → a ≤ metricScalarAt gm p) ∧
    (∀ p ∈ Set.range c, chartHeight c p ∈ T → ∀ w : TangentSpace Background.ThreeModel p,
      (show ℝ from mfderiv Background.ThreeModel 𝓘(ℝ, ℝ) (chartHeight c) p w) ^ 2 ≤
        C * gm.inner p w w) := by
  have hlocal := isLocalDiffeomorph_of_embedding hc
  have hEq : ĝ = localPullMetric gm c hlocal := by
    apply SmoothRiemannianMetric.ext_inner
    intro y V W
    rw [localPullMetric_inner, hĝ]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, rfl⟩ hz
    rw [chartHeight_chart hc.isEmbedding.injective] at hz
    have := hR x hz
    rwa [hEq, metricScalarAt_localPull] at this
  · rintro _ ⟨x, rfl⟩ hz w
    rw [chartHeight_chart hc.isEmbedding.injective] at hz
    obtain ⟨v, hv⟩ := (hlocal.mfderivToContinuousLinearEquiv (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) x).surjective w
    have hv' : mfderiv NeckCylinderModel Background.ThreeModel c x v = w := by
      rw [← hv]
      exact (hlocal.mfderivToContinuousLinearEquiv_coe (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) x ▸ rfl)
    have hZ : MDifferentiableAt Background.ThreeModel 𝓘(ℝ, ℝ) (chartHeight c) (c x) :=
      (((contMDiffOn_chartHeight hc) _ ⟨x, rfl⟩).contMDiffAt
        ((isOpen_range_chart_of_embedding hc).mem_nhds ⟨x, rfl⟩)).mdifferentiableAt
        (by simp)
    have hC : MDifferentiableAt NeckCylinderModel Background.ThreeModel c x :=
      hc.contMDiff.mdifferentiableAt (by simp)
    have hcomp : chartHeight c ∘ c = fun y : neckBuffer δ => y.1.2 :=
      funext (chartHeight_chart hc.isEmbedding.injective)
    have hchain := mfderiv_comp x hZ hC
    rw [hcomp] at hchain
    have hdz' : (show ℝ from mfderiv Background.ThreeModel 𝓘(ℝ, ℝ) (chartHeight c) (c x) w) =
        (show ℝ from mfderiv NeckCylinderModel 𝓘(ℝ, ℝ) (fun y : neckBuffer δ => y.1.2) x v) := by
      rw [hchain]
      change _ = (mfderiv Background.ThreeModel 𝓘(ℝ, ℝ) (chartHeight c) (c x))
        (mfderiv NeckCylinderModel Background.ThreeModel c x v)
      rw [hv']
    rw [hdz', ← hv', ← hĝ]
    exact hdz x hz v

end DifferentialGeometry.Geometry.Neck
