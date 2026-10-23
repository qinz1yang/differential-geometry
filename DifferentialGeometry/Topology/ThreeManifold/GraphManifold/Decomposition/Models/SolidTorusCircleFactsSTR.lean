import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageOfBundlesCircle74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusRegionsSTR

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0.SolidTorusSTR

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0.SolidTorusSTI DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

local instance carrierCharts_CircleFactsSTR : ChartedSpace (EuclideanHalfSpace 3) Wc.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance

local instance carrierSmooth_CircleFactsSTR : IsManifold (𝓡∂ 3) ∞ Wc.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ solidTorusSet.{0}
  exact inferInstance

def circleC1Ambient_STR : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | 5 / 8 ≤ ‖modelPlaneComplex z‖ ^ 2 ∧ ‖modelPlaneComplex z‖ ^ 2 ≤ 15 / 16 ∧
    (modelPlaneComplex z).re ≤ 4 / 5}

theorem circleC1Ambient_compact_STR : IsCompact circleC1Ambient_STR := by
  have hcont : Continuous fun z : EuclideanSpace ℝ (Fin 2) => ‖modelPlaneComplex z‖ ^ 2 :=
    modelPlaneComplex.continuous.norm.pow 2
  have hre : Continuous fun z : EuclideanSpace ℝ (Fin 2) => (modelPlaneComplex z).re :=
    Complex.continuous_re.comp modelPlaneComplex.continuous
  have hc : IsClosed circleC1Ambient_STR :=
    ((isClosed_le continuous_const hcont).inter
      ((isClosed_le hcont continuous_const).inter
        (isClosed_le hre continuous_const)))
  apply (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).of_isClosed_subset hc
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  have h1 : ‖modelPlaneComplex z‖ ^ 2 ≤ 15 / 16 := hz.2.1
  rw [modelPlaneComplex.norm_map] at h1
  nlinarith only [norm_nonneg z, h1]

theorem circleC1_image_STR :
    (fun b : circleStage_STR.Base => b.val.val) '' circleC1_STR = circleC1Ambient_STR := by
  ext z
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact hb
  · intro hz
    have h1 : 5 / 8 ≤ ‖modelPlaneComplex z‖ ^ 2 := hz.1
    have h2 : ‖modelPlaneComplex z‖ ^ 2 ≤ 15 / 16 := hz.2.1
    rw [modelPlaneComplex.norm_map] at h1 h2
    have hnorm : ‖z‖ < 1 := by nlinarith only [norm_nonneg z, h2]
    have hpos : (1 / 2 : ℝ) < ‖z‖ ^ 2 := by linarith only [h1]
    exact ⟨⟨⟨z, hnorm⟩, hpos⟩, hz, rfl⟩

theorem circleC1_compact_STR : IsCompact circleC1_STR := by
  have he : Topology.IsEmbedding (fun b : circleStage_STR.Base => b.val.val) :=
    Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
  apply he.isCompact_iff.mpr
  rw [circleC1_image_STR]
  exact circleC1Ambient_compact_STR

theorem circleCbase_compact_STR (Z : ZeroDomains Wc) :
    IsCompact (Subtype.val ⁻¹' (cutChoice_STR Z).C₁ : Set (cutChoice_STR Z).circleBaseOpen) :=
  isCompact_preimage_top_JN74 circleC1_compact_STR

theorem circleRegion_eq_STR (Z : ZeroDomains Wc) :
    (cutChoice_STR Z).circleRegion =
      {p | uW_STR p ≤ 4 / 5 ∧ -(7 / 8 : ℝ) ≤ X135Radial.height p ∧
        X135Radial.height p ≤ -(1 / 4 : ℝ)} := by
  ext x
  constructor
  · rintro ⟨hx, hc⟩
    have hq : modelPlaneComplex (X135Radial.radialCircleProjection ⟨x, hx⟩).val.val =
        sphereSecond x.val := X135Radial.radialCircleProjection_complex ⟨x, hx⟩
    change 5 / 8 ≤ ‖modelPlaneComplex (X135Radial.radialCircleProjection ⟨x, hx⟩).val.val‖ ^ 2 ∧
      ‖modelPlaneComplex (X135Radial.radialCircleProjection ⟨x, hx⟩).val.val‖ ^ 2 ≤ 15 / 16 ∧
      (modelPlaneComplex (X135Radial.radialCircleProjection ⟨x, hx⟩).val.val).re ≤ 4 / 5 at hc
    obtain ⟨h1, h2, h3⟩ := hc
    rw [hq] at h1 h2 h3
    have hn := norm_second_sq_STR x
    refine ⟨h3, ?_, ?_⟩ <;> linarith only [hn, h1, h2]
  · rintro ⟨hu, hl, hh⟩
    have hx : x ∈ X135Radial.radialCircleDomain := by
      change -1 < X135Radial.height x ∧ X135Radial.height x < 0
      constructor <;> linarith only [hl, hh]
    refine ⟨hx, ?_⟩
    have hq : modelPlaneComplex (X135Radial.radialCircleProjection ⟨x, hx⟩).val.val =
        sphereSecond x.val := X135Radial.radialCircleProjection_complex ⟨x, hx⟩
    have hn := norm_second_sq_STR x
    change 5 / 8 ≤ ‖modelPlaneComplex (X135Radial.radialCircleProjection ⟨x, hx⟩).val.val‖ ^ 2 ∧
      ‖modelPlaneComplex (X135Radial.radialCircleProjection ⟨x, hx⟩).val.val‖ ^ 2 ≤ 15 / 16 ∧
      (modelPlaneComplex (X135Radial.radialCircleProjection ⟨x, hx⟩).val.val).re ≤ 4 / 5
    rw [hq]
    refine ⟨?_, ?_, hu⟩ <;> linarith only [hn, hl, hh]

theorem saturation_STR :
    (cutChoice_STR ballZeroDomainsL_STR).M₃ = (cutChoice_STR ballZeroDomainsL_STR).circleRegion :=
  M3_eq_STR.trans (circleRegion_eq_STR ballZeroDomainsL_STR).symm

theorem circleProper_STR (Z : ZeroDomains Wc) (K : Set (cutChoice_STR Z).circleBaseOpen)
    (hK : IsCompact K) :
    IsCompact (Subtype.val '' ((stageGeometry_STR Z).circle.restrictProj
      (cutChoice_STR Z).circleBaseOpen ⁻¹' K)) := by
  have hc : IsCompact (Subtype.val '' K : Set X135Radial.radialCircleBundle.Base) :=
    hK.image continuous_subtype_val
  have h := X135Radial.radialCircleBundle.proj_proper_JN74 hc
  have heq := image_restrictTop_JN74 circleStage_STR
    (fun y => X135Radial.radialCircleBundle.proj y ∈ Subtype.val '' K)
  have hset : Subtype.val '' ((stageGeometry_STR Z).circle.restrictProj
      (cutChoice_STR Z).circleBaseOpen ⁻¹' K) =
      Subtype.val '' {x : X135Radial.radialCircleBundle.domain |
        X135Radial.radialCircleBundle.proj x ∈ Subtype.val '' K} := by
    refine Eq.trans ?_ heq
    congr 1
    ext x
    change ((stageGeometry_STR Z).circle.restrictProj (cutChoice_STR Z).circleBaseOpen x) ∈ K ↔
      ((stageGeometry_STR Z).circle.restrictProj (cutChoice_STR Z).circleBaseOpen x).val ∈
        Subtype.val '' K
    exact (Subtype.val_injective.mem_set_image).symm
  rw [hset]
  exact h

def circleFacts_STR : CircleCutFacts74 (stageGeometry_STR ballZeroDomainsL_STR)
    (cutChoice_STR ballZeroDomainsL_STR) where
  neighborhood c := X135Radial.radialCircleBundle.stageNeighborhood_JN74 ⊤ c
  mem_neighborhood c := X135Radial.radialCircleBundle.mem_stageNeighborhood_JN74 ⊤ c
  trivialization c := X135Radial.radialCircleBundle.stageTrivialization_JN74 ⊤ c
  projection_trivialization c x :=
    X135Radial.radialCircleBundle.stageProjection_trivialization_JN74 ⊤ c x
  proper := circleProper_STR ballZeroDomainsL_STR
  cbase_compact := circleCbase_compact_STR ballZeroDomainsL_STR
  saturation := saturation_STR

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0.SolidTorusSTR
