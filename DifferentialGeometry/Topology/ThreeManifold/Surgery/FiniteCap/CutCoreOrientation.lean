module

public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CoreInclusionDifferential

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
abbrev CutCoreOrientation.CoreE2 := EuclideanSpace ℝ (Fin 2)
abbrev OrientationBoundaryModel := (𝓡 2).prod (𝓡∂ 1)
abbrev OrientationCollarModel := (𝓡 2).prod 𝓘(ℝ)
abbrev CutCoreOrientation.OrientationHalfSpace := ModelProd CutCoreOrientation.CoreE2 (EuclideanHalfSpace 1)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
variable (hs : ∀ i, IsLocalDiffeomorph OrientationCollarModel I ∞ (f i))

def cutCoreSmoothOrientation (o : SmoothOrientation I M) :
    let : ChartedSpace CutCoreOrientation.OrientationHalfSpace (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold OrientationBoundaryModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    SmoothOrientation OrientationBoundaryModel (cutCore f) := by
  let : ChartedSpace CutCoreOrientation.OrientationHalfSpace (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold OrientationBoundaryModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  exact pullbackSmoothOrientation OrientationBoundaryModel I (Subtype.val : cutCore f → M)
    (cutCore_ambientInclusion_isSmoothEmbedding I hdim hδ f hf hdisj hs).contMDiff
    (cutCore_ambientInclusion_mfderiv_bijective I hdim hδ f hf hdisj hs) o

theorem cutCoreSmoothOrientation_pushforward (o : SmoothOrientation I M) (p : cutCore f) :
    let : ChartedSpace CutCoreOrientation.OrientationHalfSpace (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold OrientationBoundaryModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    tangentOrientationEquiv (differentialEquivOfBijective OrientationBoundaryModel I (Subtype.val : cutCore f → M)
      (cutCore_ambientInclusion_mfderiv_bijective I hdim hδ f hf hdisj hs) p).toLinearEquiv
        ((cutCoreSmoothOrientation I hdim hδ f hf hdisj hs o).val p) = o.val p.val := by
  let : ChartedSpace CutCoreOrientation.OrientationHalfSpace (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold OrientationBoundaryModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  exact tangentOrientationEquiv_symm
    (differentialEquivOfBijective OrientationBoundaryModel I (Subtype.val : cutCore f → M)
      (cutCore_ambientInclusion_mfderiv_bijective I hdim hδ f hf hdisj hs) p).symm.toLinearEquiv
    (o.val p.val)
end DifferentialGeometry.Topology.ThreeManifold.Surgery
