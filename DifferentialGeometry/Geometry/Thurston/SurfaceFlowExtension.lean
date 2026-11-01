import DifferentialGeometry.Geometry.Thurston.SurfaceFlowExtensionRestart
import DifferentialGeometry.Geometry.Thurston.SurfaceFlowExtensionSlice
import DifferentialGeometry.Geometry.Flow.RicciFlow.Thurston.SurfaceFlowExtensionProduct
import DifferentialGeometry.Geometry.Flow.RicciFlow.Thurston.SurfaceFlowExtensionSlice
import DifferentialGeometry.Analysis.TimeInterval
import DifferentialGeometry.Geometry.Metric.Basic
import DifferentialGeometry.Geometry.Metric.Family.Continuity
import DifferentialGeometry.Geometry.Thurston.SurfaceFlowExtensionProduct

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow
open Bundle Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]

theorem circleProductFlow_extendsPastEndpoint (hdim : Module.finrank ℝ E = 2) {Tm : ℝ}
    (hTm : 0 < Tm) (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 Tm hTm))
    (hS : IsSolutionOn S) (hbound : ∃ K : ℝ, ∀ t ∈ Ico 0 Tm, ∀ x, |S.scalar t x| ≤ K) :
    extendsPastTerminalTime (I := circleProductModel I hdim) hTm (circleProductFlow hdim S) := by
  obtain ⟨K, hK⟩ := hbound
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) := ⟨by simp⟩
  refine extends_of_rmBounded (by simp) (isSolutionOn_circleProductFlow hdim S hS)
    (rm04Realizes_metric _) ⟨K ^ 2, fun t p ht1 ht2 => ?_⟩
  rw [circleProductFlow_curvatureNormSq]
  have h := hK t ⟨ht1, ht2⟩ p.1
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

theorem surfaceFlow_exists_smooth_endpoint_family (hdim : Module.finrank ℝ E = 2) {Tm : ℝ}
    (hTm : 0 < Tm) (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 Tm hTm))
    (hS : IsSolutionOn S) (hbound : ∃ K : ℝ, ∀ t ∈ Ico 0 Tm, ∀ x, |S.scalar t x| ≤ K) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ k : ℝ → SmoothRiemannianMetric I M,
      (∀ t ∈ Ico 0 Tm, k t = S.family.metric t) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun p : ℝ × M => (⟨p.2, (k p.1).inner p.2⟩ :
          TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
            (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
        (Ioo 0 (Tm + ε) ×ˢ (univ : Set M)) := by
  obtain ⟨ε, hε, hwide, Shat, hShat, hagree⟩ :=
    circleProductFlow_extendsPastEndpoint hdim hTm S hS hbound
  refine ⟨ε, hε, fun t => sliceMetric hdim 0 (Shat.family.metric t), fun t ht => ?_, ?_⟩
  · change sliceMetric hdim 0 (Shat.family.metric t) = S.family.metric t
    rw [← (hagree t ht).1]
    exact sliceMetric_circleProductFlow hdim 0 S t
  · exact (metricFamilySmoothOn_sliceMetric hdim 0 hShat.smoothMetric).metricCLMSection_contMDiffOn
      subset_rfl

theorem surfaceFlow_extendsPastEndpoint_of_scalar_bounded (hdim : Module.finrank ℝ E = 2)
    {Tm : ℝ} (hTm : 0 < Tm)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 Tm hTm)) (hS : IsSolutionOn S)
    (hbound : ∃ K : ℝ, ∀ t ∈ Ico 0 Tm, ∀ x, |S.scalar t x| ≤ K) :
    extendsPastTerminalTime (I := I) hTm S := by
  obtain ⟨ε, hε, k, hk, hksmooth⟩ := surfaceFlow_exists_smooth_endpoint_family hdim hTm S hS hbound
  exact extendsPastEndpoint_of_smooth_endpoint_family hTm S hS hε k hk hksmooth

end DifferentialGeometry.Geometry
