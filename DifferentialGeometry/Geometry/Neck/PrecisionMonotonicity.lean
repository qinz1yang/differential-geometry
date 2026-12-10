module

public import DifferentialGeometry.Geometry.Neck.RecenteringBounds
public import DifferentialGeometry.Geometry.Neck.GeometricCutoffRemainingFields
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingComposition

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Bundle Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Geometry.Neck

theorem neckBuffer_le_of_le {δ δ' : ℝ} (hδ : 0 < δ) (h : δ ≤ δ') :
    StaticCap.neckBuffer δ' ≤ StaticCap.neckBuffer δ := by
  intro x hx
  have hinv : δ'⁻¹ ≤ δ⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hδ h
  exact ⟨(sub_le_sub_right (neg_le_neg hinv) 1).trans_lt hx.1,
    hx.2.trans_le (add_le_add hinv (le_refl 1))⟩

end DifferentialGeometry.Geometry.Neck

namespace DifferentialGeometry.CheegerGromovCompactness

end DifferentialGeometry.CheegerGromovCompactness

namespace DifferentialGeometry.Geometry.Neck

def StaticCap.NormalizedNeck.monoDelta {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M]
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M} {δ δ' : ℝ} {k : ℕ}
    (N : NormalizedNeck g δ k) (h : δ ≤ δ') (h' : δ' < 1) :
    NormalizedNeck g δ' k := by
  have hle : neckBuffer δ' ≤ neckBuffer δ := neckBuffer_le_of_le N.delta_pos h
  have hincl : IsSmoothEmbedding NeckCylinderModel NeckCylinderModel ∞
      (TopologicalSpace.Opens.inclusion hle) :=
        _root_.DifferentialGeometry.Geometry.Neck.isSmoothEmbedding_opens_inclusion hle
  have hchart : IsSmoothEmbedding NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
      (fun x : neckBuffer δ' => N.chart (TopologicalSpace.Opens.inclusion hle x)) :=
    IsSmoothEmbedding.comp N.chart_smooth hincl (by decide)
  have hcont : Continuous
      (fun x : neckBuffer δ' => N.chart (TopologicalSpace.Opens.inclusion hle x)) :=
    N.chart.continuous.comp (contMDiff_inclusion (I := NeckCylinderModel) (n := ∞) hle).continuous
  have hsub : TopologicalSpace.Opens.inclusion hle '' neckClosedTest δ' ⊆ neckClosedTest δ := by
    rintro y ⟨x, hx, rfl⟩
    have hinv : δ'⁻¹ ≤ δ⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le N.delta_pos h
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine
    { delta_pos := lt_of_lt_of_le N.delta_pos h
      delta_lt_one := h'
      sphereMark := N.sphereMark
      center := N.center
      chart := ⟨fun x : neckBuffer δ' =>
        N.chart (TopologicalSpace.Opens.inclusion hle x), hcont⟩
      chart_smooth := hchart
      marked := ?_
      scale := N.scale
      scale_pos := N.scale_pos
      scale_scalar := N.scale_scalar
      normalizedMetric := N.normalizedMetric.restrictOpenOfSubset hle
      normalized_inner := ?_
      closeness := ?_ }
  · have hmem' : (N.sphereMark, (0 : ℝ)) ∈ neckBuffer δ' := by
      have h1 : 1 < δ'⁻¹ := (one_lt_inv₀ (lt_of_lt_of_le N.delta_pos h)).mpr h'
      change -δ'⁻¹ - 1 < (0 : ℝ) ∧ (0 : ℝ) < δ'⁻¹ + 1
      constructor <;> linarith
    change N.chart (TopologicalSpace.Opens.inclusion hle ⟨(N.sphereMark, 0), hmem'⟩) = N.center
    convert N.marked using 2
  · intro x V W
    change (N.normalizedMetric.restrictOpenOfSubset hle).inner x V W =
      N.scale * (g.inner (N.chart (TopologicalSpace.Opens.inclusion hle x))
        (mfderiv NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
          ((N.chart : neckBuffer δ → M) ∘ TopologicalSpace.Opens.inclusion hle) x V)
        (mfderiv NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
          ((N.chart : neckBuffer δ → M) ∘ TopologicalSpace.Opens.inclusion hle) x W))
    rw [SmoothRiemannianMetric.restrictSubset_inner]
    rw [N.normalized_inner (TopologicalSpace.Opens.inclusion hle x) V W]
    have hmd : MDifferentiableAt NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        (N.chart : neckBuffer δ → M) (TopologicalSpace.Opens.inclusion hle x) :=
      N.chart_smooth.contMDiff.mdifferentiableAt (by simp)
    have hmd' : MDifferentiableAt NeckCylinderModel NeckCylinderModel
        (TopologicalSpace.Opens.inclusion hle) x :=
      (contMDiff_inclusion (I := NeckCylinderModel) (n := ∞) hle).contMDiffAt.mdifferentiableAt
        (by decide : (∞ : WithTop ℕ∞) ≠ 0)
    rw [mfderiv_comp_apply x (f := TopologicalSpace.Opens.inclusion hle)
        (g := (N.chart : neckBuffer δ → M)) hmd hmd' V,
      mfderiv_comp_apply x (f := TopologicalSpace.Opens.inclusion hle)
        (g := (N.chart : neckBuffer δ → M)) hmd hmd' W]
    rw [mfderiv_opens_incl (I := NeckCylinderModel) hle x]
    rfl
  · have hsc : SigmaCompactSpace ↥(neckBuffer δ) :=
      isSigmaCompact_iff_sigmaCompactSpace.mp
        (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen NeckCylinderModel (neckBuffer δ).isOpen)
    rw [← SmoothRiemannianMetric.restrictOpen_flat roundCylinderMetric hle]
    rw [Neck.metricDerivNormSupOn_restrictOpenOfSubset hle N.normalizedMetric
      (roundCylinderMetric.restrictOpen (neckBuffer δ))
      (roundCylinderMetric.restrictOpen (neckBuffer δ)) (neckClosedTest δ') k]
    refine lt_of_le_of_lt ?_ (lt_of_lt_of_le N.closeness h)
    refine DifferentialGeometry.Geometry.Metric.Convergence.Time.metricDerivNormSupOn_le_of_forall
      (TopologicalSpace.Opens.inclusion hle '' neckClosedTest δ') k
      N.normalizedMetric (roundCylinderMetric.restrictOpen (neckBuffer δ))
      (roundCylinderMetric.restrictOpen (neckBuffer δ))
      (DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn (neckClosedTest δ) k N.normalizedMetric
        (roundCylinderMetric.restrictOpen (neckBuffer δ))
        (roundCylinderMetric.restrictOpen (neckBuffer δ)))
      (DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn_nonneg _ _ _ _ _) ?_
    intro a ha x hx
    exact DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.derivNorm_le_sup (isCompact_neckClosedTest δ) ha _ _ _
      (hsub hx)

theorem StaticCap.NormalizedNeck.nonempty_monoDelta {M : Type u} [TopologicalSpace M]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M]
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M} {δ δ' : ℝ} {k : ℕ}
    (h : δ ≤ δ') (h' : δ' < 1) (hn : Nonempty (NormalizedNeck g δ k)) :
    Nonempty (NormalizedNeck g δ' k) :=
  hn.map fun N => N.monoDelta h h'

end DifferentialGeometry.Geometry.Neck
