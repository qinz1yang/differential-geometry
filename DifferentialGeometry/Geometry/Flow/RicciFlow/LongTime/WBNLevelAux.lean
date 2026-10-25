import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BallCompact
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CkErrBridge
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MetricWindow
import DifferentialGeometry.Topology.Manifold.OpenEmbedding
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PatchCore

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Topology.Manifold
open Set TopologicalSpace Manifold
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

def ballU (H : FiniteVolumeHyperbolicModel.{u}) (R : ℝ) : Opens H.Carrier :=
  ⟨riemannianBallOf H.metric H.basepoint (2 * R), DifferentialGeometry.RicciFlow.LongTime.isOpen_riemannianBallOf H (2 * R)⟩

theorem abs_pullback_sub_le (H : FiniteVolumeHyperbolicModel.{u}) {N : Type u}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (g' : SmoothRiemannianMetric (𝓡 3) N) (c : ℝ) (f : H.Carrier → N) (p : H.Carrier) {δ : ℝ}
    (h0 : metricPullbackError H g' c f 0 p < δ) (w : TangentSpace (𝓡 3) p) :
    |c * g'.inner (f p) (mfderiv (𝓡 3) (𝓡 3) f p w) (mfderiv (𝓡 3) (𝓡 3) f p w) -
      H.metric.inner p w w| ≤ δ * H.metric.inner p w w := by
  change tensor0SFiberNorm H.metric p 2 (scaledMetricError H g' c f p) < δ at h0
  obtain ⟨basis, hON⟩ := exists_orthonormal_basis (I := 𝓡 3) H.metric p
  have hb := abs_apply_le_sqrt_normSq0S (I := 𝓡 3) H.metric p 2 basis hON
    (scaledMetricError H g' c f p) (vec2 w w)
  rw [scaledMetricError_apply_vec2, Fin.prod_univ_two] at hb
  simp only [vec2, Fin.isValue, ↓reduceIte, one_ne_zero] at hb
  rw [Real.mul_self_sqrt (metric_inner_self_nonneg _ _ _)] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right h0.le (metric_inner_self_nonneg _ _ _))

theorem ricci_pullbackRestrict (H : FiniteVolumeHyperbolicModel.{u}) {N : Type u}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    [T2Space N] [SigmaCompactSpace N]
    (m : SmoothRiemannianMetric (𝓡 3) N) (f : H.Carrier → N) (U : Opens H.Carrier)
    (hF : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U)
    (hinj : ∀ y ∈ U, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f y)) (x : U)
    (w : TangentSpace (𝓡 3) x) :
    ricciTensor (pullbackRestrict H m f U hF hinj) x w w =
        ricciTensor m (f x) (mfderiv (𝓡 3) (𝓡 3) f x w) (mfderiv (𝓡 3) (𝓡 3) f x w) ∧
      (pullbackRestrict H m f U hF hinj).inner x w w =
        m.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x w) (mfderiv (𝓡 3) (𝓡 3) f x w) := by
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (fun z : U => f z) :=
    isLocalDiffeomorph_of_injective_mfderiv (fun z : U => f z) (contMDiff_restrict f U hF)
      (immersion_restrict_inj H f U hF hinj) rfl
  have hmet : pullbackRestrict H m f U hF hinj =
      localPullMetric (I := 𝓡 3) (J := 𝓡 3) m (fun z : U => f z) hloc := by
    apply SmoothRiemannianMetric.ext_inner
    intro y a b
    rw [localPullMetric_inner, pullbackRestrict, SmoothRiemannianMetric.pullbackOfImmersion_inner]
  have hd := mfderiv_comp_val f U hF x w
  refine ⟨?_, ?_⟩
  · rw [hmet, ricciTensor_localPull (I := 𝓡 3) (J := 𝓡 3) m _ hloc x w w, hd]
  · rw [hmet, localPullMetric_inner, hd]

end DifferentialGeometry.RicciFlow.LongTime
