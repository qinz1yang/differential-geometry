module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CircleCutFactsFromBundles
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusRegions

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusBall DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local instance circleCutCarrierCharts : ChartedSpace (EuclideanHalfSpace 3) Wc.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance

local instance circleCut_carrier_isManifold : IsManifold (𝓡∂ 3) ∞ Wc.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ solidTorusSet.{0}
  exact inferInstance

def circleC1Ambient : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | 5 / 8 ≤ ‖SolidTorus.modelPlaneComplex z‖ ^ 2 ∧ ‖SolidTorus.modelPlaneComplex z‖ ^ 2 ≤ 15 / 16 ∧
    (SolidTorus.modelPlaneComplex z).re ≤ 4 / 5}

theorem circleC1Ambient_compact : IsCompact circleC1Ambient := by
  have hcont : Continuous fun z : EuclideanSpace ℝ (Fin 2) => ‖SolidTorus.modelPlaneComplex z‖ ^ 2 :=
    SolidTorus.modelPlaneComplex.continuous.norm.pow 2
  have hre : Continuous fun z : EuclideanSpace ℝ (Fin 2) => (SolidTorus.modelPlaneComplex z).re :=
    Complex.continuous_re.comp SolidTorus.modelPlaneComplex.continuous
  have hc : IsClosed circleC1Ambient :=
    ((isClosed_le continuous_const hcont).inter
      ((isClosed_le hcont continuous_const).inter
        (isClosed_le hre continuous_const)))
  apply (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).of_isClosed_subset hc
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  have h1 : ‖SolidTorus.modelPlaneComplex z‖ ^ 2 ≤ 15 / 16 := hz.2.1
  rw [SolidTorus.modelPlaneComplex.norm_map] at h1
  nlinarith only [norm_nonneg z, h1]

theorem circleC1_image :
    (fun b : SolidTorusEdgeBase.circleStage.Base => b.val.val) '' SolidTorusEdgeBase.circleC1 = circleC1Ambient := by
  ext z
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact hb
  · intro hz
    have h1 : 5 / 8 ≤ ‖SolidTorus.modelPlaneComplex z‖ ^ 2 := hz.1
    have h2 : ‖SolidTorus.modelPlaneComplex z‖ ^ 2 ≤ 15 / 16 := hz.2.1
    rw [SolidTorus.modelPlaneComplex.norm_map] at h1 h2
    have hnorm : ‖z‖ < 1 := by nlinarith only [norm_nonneg z, h2]
    have hpos : (1 / 2 : ℝ) < ‖z‖ ^ 2 := by linarith only [h1]
    exact ⟨⟨⟨z, hnorm⟩, hpos⟩, hz, rfl⟩

theorem circleC1_compact : IsCompact SolidTorusEdgeBase.circleC1 := by
  have he : Topology.IsEmbedding (fun b : SolidTorusEdgeBase.circleStage.Base => b.val.val) :=
    Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
  apply he.isCompact_iff.mpr
  rw [circleC1_image]
  exact circleC1Ambient_compact

theorem circleCbase_compact (Z : ZeroDomains Wc) :
    IsCompact (Subtype.val ⁻¹' (SolidTorusEdgeBase.cutChoice Z).C₁ : Set (SolidTorusEdgeBase.cutChoice Z).circleBaseOpen) :=
  DifferentialGeometry.Topology.isCompact_preimage_top circleC1_compact

theorem circleRegion_eq (Z : ZeroDomains Wc) :
    (SolidTorusEdgeBase.cutChoice Z).circleRegion =
      {p | sphereSecondRe p ≤ 4 / 5 ∧ -(7 / 8 : ℝ) ≤ Models.height p ∧
        Models.height p ≤ -(1 / 4 : ℝ)} := by
  ext x
  constructor
  · rintro ⟨hx, hc⟩
    have hq : SolidTorus.modelPlaneComplex (Models.radialCircleProjection ⟨x, hx⟩).val.val =
        sphereSecond x.val := SolidTorus.modelPlaneComplex.apply_symm_apply _
    change 5 / 8 ≤ ‖SolidTorus.modelPlaneComplex (Models.radialCircleProjection ⟨x, hx⟩).val.val‖ ^ 2 ∧
      ‖SolidTorus.modelPlaneComplex (Models.radialCircleProjection ⟨x, hx⟩).val.val‖ ^ 2 ≤ 15 / 16 ∧
      (SolidTorus.modelPlaneComplex (Models.radialCircleProjection ⟨x, hx⟩).val.val).re ≤ 4 / 5 at hc
    obtain ⟨h1, h2, h3⟩ := hc
    rw [hq] at h1 h2 h3
    have hn := norm_second_sq x
    refine ⟨h3, ?_, ?_⟩ <;> linarith only [hn, h1, h2]
  · rintro ⟨hu, hl, hh⟩
    have hx : x ∈ Models.radialCircleDomain := by
      change -1 < Models.height x ∧ Models.height x < 0
      constructor <;> linarith only [hl, hh]
    refine ⟨hx, ?_⟩
    have hq : SolidTorus.modelPlaneComplex (Models.radialCircleProjection ⟨x, hx⟩).val.val =
        sphereSecond x.val := SolidTorus.modelPlaneComplex.apply_symm_apply _
    have hn := norm_second_sq x
    change 5 / 8 ≤ ‖SolidTorus.modelPlaneComplex (Models.radialCircleProjection ⟨x, hx⟩).val.val‖ ^ 2 ∧
      ‖SolidTorus.modelPlaneComplex (Models.radialCircleProjection ⟨x, hx⟩).val.val‖ ^ 2 ≤ 15 / 16 ∧
      (SolidTorus.modelPlaneComplex (Models.radialCircleProjection ⟨x, hx⟩).val.val).re ≤ 4 / 5
    rw [hq]
    refine ⟨?_, ?_, hu⟩ <;> linarith only [hn, hl, hh]

theorem saturation :
    (SolidTorusEdgeBase.cutChoice ballZeroDomainsL).M₃ = (SolidTorusEdgeBase.cutChoice ballZeroDomainsL).circleRegion :=
  regionThree_eq_sphereSecondRe_le_and_height_mem_Icc.trans (circleRegion_eq ballZeroDomainsL).symm

theorem circleProper (Z : ZeroDomains Wc) (K : Set (SolidTorusEdgeBase.cutChoice Z).circleBaseOpen)
    (hK : IsCompact K) :
    IsCompact (Subtype.val '' ((SolidTorusEdgeBase.stageGeometry Z).circle.restrictProj
      (SolidTorusEdgeBase.cutChoice Z).circleBaseOpen ⁻¹' K)) := by
  have hc : IsCompact (Subtype.val '' K : Set Models.radialCircleBundle.Base) :=
    hK.image continuous_subtype_val
  have h := Models.radialCircleBundle.proj_proper hc
  have heq := image_restrictTop SolidTorusEdgeBase.circleStage
    (fun y => Models.radialCircleBundle.proj y ∈ Subtype.val '' K)
  have hset : Subtype.val '' ((SolidTorusEdgeBase.stageGeometry Z).circle.restrictProj
      (SolidTorusEdgeBase.cutChoice Z).circleBaseOpen ⁻¹' K) =
      Subtype.val '' {x : Models.radialCircleBundle.domain |
        Models.radialCircleBundle.proj x ∈ Subtype.val '' K} := by
    refine Eq.trans ?_ heq
    congr 1
    ext x
    change ((SolidTorusEdgeBase.stageGeometry Z).circle.restrictProj (SolidTorusEdgeBase.cutChoice Z).circleBaseOpen x) ∈ K ↔
      ((SolidTorusEdgeBase.stageGeometry Z).circle.restrictProj (SolidTorusEdgeBase.cutChoice Z).circleBaseOpen x).val ∈
        Subtype.val '' K
    exact (Subtype.val_injective.mem_set_image).symm
  rw [hset]
  exact h

def circleFacts : CircleCutFacts (SolidTorusEdgeBase.stageGeometry ballZeroDomainsL)
    (SolidTorusEdgeBase.cutChoice ballZeroDomainsL) where
  neighborhood c := Models.radialCircleBundle.stageNeighborhood ⊤ c
  mem_neighborhood c := Models.radialCircleBundle.mem_stageNeighborhood ⊤ c
  trivialization c := Models.radialCircleBundle.stageTrivialization ⊤ c
  projection_trivialization c x :=
    Models.radialCircleBundle.stageProjection_trivialization ⊤ c x
  proper := circleProper ballZeroDomainsL
  cbase_compact := circleCbase_compact ballZeroDomainsL
  saturation := saturation

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models
