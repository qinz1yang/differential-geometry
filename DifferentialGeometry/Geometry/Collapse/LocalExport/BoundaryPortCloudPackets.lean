import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortBlockBudgets
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortChartFamilyBindings
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortRetainedMarkerCloud
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryReplacementStrict
import DifferentialGeometry.Geometry.Fibration.CloudPackets

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

section Generic

variable {M H I : Type*} [PseudoMetricSpace H]

end Generic

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}
  {Lmax τ γ vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

section Defs

variable (L : LocalPacketsOnB X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
    V vs U₁ U₂ Ue₁ Ue₂)
  (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂)

def isZeroSlimEdgeTag : BlockTag L Z → Bool
  | .inl _ => false
  | .inr (.inl _) => true
  | .inr (.inr (.inl _)) => true
  | .inr (.inr (.inr (.inl _))) => true
  | .inr (.inr (.inr (.inr _))) => false

def isZeroSlimTag : BlockTag L Z → Bool
  | .inl _ => false
  | .inr (.inl _) => true
  | .inr (.inr (.inl _)) => false
  | .inr (.inr (.inr (.inl _))) => true
  | .inr (.inr (.inr (.inr _))) => false

def zeroSlimEdgeTags : Finset (BlockTag L Z) :=
  Finset.univ.filter fun t => isZeroSlimEdgeTag L Z t = true

def zeroSlimTags : Finset (BlockTag L Z) :=
  Finset.univ.filter fun t => isZeroSlimTag L Z t = true

open Classical in
def projectedGlobalMap (t : Finset (BlockTag L Z)) (p : X) : BlockSpace (fun _ : BlockTag L Z
    => ℝ²) :=
  blockRestrict t (globalBlockMap L Z p)

def circleCoreSet (θ : ℝ) : Set X :=
  {p | ∃ j : L.circle.finite_centres.toFinset, p ∈ ball j.1 (200 * ρ j.1) ∧
    ‖blockCoord L Z (.inl j) p‖ ≤ θ}

def edgeCoreSet (θ : ℝ) : Set X :=
  {p | ∃ j : L.edgeB.finite_centres.toFinset, p ∈ ball j.1 (100 * Δ * ρ j.1) ∧
    |L.edgeB.coord j.1 p| ≤ θ * Δ ∧ edgeHeight L p ≤ θ * Δ}

def slimCoreSet (θ : ℝ) : Set X :=
  {p | ∃ j : L.slim.finite_centres.toFinset, p ∈ ball j.1 (10 ^ 6 * Δ * ρ j.1) ∧
    |(L.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| ≤ θ * 10 ^ 5 * Δ}

end Defs

section Proj

variable (L : LocalPacketsOnB X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
    V vs U₁ U₂ Ue₁ Ue₂)
  (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂)

theorem projectedGlobalMap_apply_of_mem {t : Finset (BlockTag L Z)} {a : BlockTag L Z} (ha :
    a ∈ t)
    (p : X) : projectedGlobalMap L Z t p a = globalBlockMap L Z p a := by
  simp only [projectedGlobalMap, blockRestrict_apply, ha, ite_true]

theorem marker_projectedGlobalMap {t : Finset (BlockTag L Z)} {i : CGPMarkerIndex_BAUGP L}
    (hi : cgpMarkerTag_BAUGP L Z i ∈ t) (p : X) :
    cgpMarker_BAUGP L Z i (projectedGlobalMap L Z t p) = cgpMarker_BAUGP L Z i (globalBlockMap L
        Z p) := by
  unfold cgpMarker_BAUGP
  rw [projectedGlobalMap_apply_of_mem L Z hi]

theorem edgeTag_mem_zeroSlimEdgeTags (j : L.edgeB.finite_centres.toFinset) :
    cgpMarkerTag_BAUGP L Z (.inr (.inr j)) ∈ zeroSlimEdgeTags L Z :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩

theorem slimTag_mem_zeroSlimTags (j : L.slim.finite_centres.toFinset) :
    cgpMarkerTag_BAUGP L Z (.inr (.inl j)) ∈ zeroSlimTags L Z :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩

end Proj

section Clouds

variable (L : LocalPacketsOnB X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
    V vs U₁ U₂ Ue₁ Ue₂)
  (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂)

theorem marker_scale_on_projected_cloud (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ)
    (hsmall : Λ * (1000000 * Δ) ≤ 1 / 4) {I : Type*} (ι : I → CGPMarkerIndex_BAUGP L)
    (t : Finset (BlockTag L Z)) (ht : ∀ i, cgpMarkerTag_BAUGP L Z (ι i) ∈ t) (core : I → Set X)
    (hcore : ∀ i, core i ⊆ ball (cgpMarkerCentre_BAUGP L (ι i))
      (cgpMarkerDomain_BAUGP L (ι i) * ρ (cgpMarkerCentre_BAUGP L (ι i))))
    (hplateau : ∀ i p, p ∈ core i → cgpMarkerCutoff_BAUGP L (ι i) p = 1) (cloud : Set X)
    (hcover : ∀ p ∈ cloud, ∃ i, p ∈ core i) :
    (∀ i p, 0 < cgpMarker_BAUGP L Z (ι i) (projectedGlobalMap L Z t p) →
      3 * ρ (cgpMarkerCentre_BAUGP L (ι i)) / 4 ≤ ρ p ∧ ρ p ≤ 5 * ρ (cgpMarkerCentre_BAUGP L (ι i))
          / 4) ∧
    (∀ x ∈ projectedGlobalMap L Z t '' cloud, ∃ i,
      cgpMarker_BAUGP L Z (ι i) x = ρ (cgpMarkerCentre_BAUGP L (ι i))) ∧
    (∀ sg : ℝ, 0 ≤ sg → sg ≤ 1 / 2 → ∀ p q : X, projectedGlobalMap L Z t p ∈ projectedGlobalMap L Z t
        '' cloud →
      projectedGlobalMap L Z t q ∈ projectedGlobalMap L Z t '' cloud →
      |sg * ρ q - sg * ρ p| ≤ 2 * (dist (projectedGlobalMap L Z t p) (projectedGlobalMap L Z t q) + sg
          * ρ p)) ∧
    ∀ sg L' : ℝ, 0 ≤ sg → 0 ≤ L' → L' * sg ≤ 1 / 5 → ∀ p q : X,
      projectedGlobalMap L Z t p ∈ projectedGlobalMap L Z t '' cloud →
      projectedGlobalMap L Z t q ∈ projectedGlobalMap L Z t '' cloud →
      dist (projectedGlobalMap L Z t q) (projectedGlobalMap L Z t p) ≤ L' * max (sg * ρ q) (sg * ρ p) →
      (3 / 5 : ℝ) * ρ p ≤ ρ q ∧ ρ q ≤ (5 / 3 : ℝ) * ρ p := by
  have hΔ0 : 0 < Δ := by linarith
  have hD : ∀ i, cgpMarkerDomain_BAUGP L (ι i) = 200 ∨ cgpMarkerDomain_BAUGP L (ι i) = 100 * Δ ∨
      cgpMarkerDomain_BAUGP L (ι i) = 1000000 * Δ := by
    intro i
    rcases ι i with j | j | j
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
  have hsmall' : ((Real.toNNReal Λ : NNReal) : ℝ) * (1000000 * Δ) ≤ 1 / 4 := by
    rw [Real.coe_toNNReal _ hΛ]
    exact hsmall
  have hmk : ∀ i p, cgpMarker_BAUGP L Z (ι i) (projectedGlobalMap L Z t p) =
      ρ (cgpMarkerCentre_BAUGP L (ι i)) *
        (Subtype.val : ball (cgpMarkerCentre_BAUGP L (ι i))
          (cgpMarkerDomain_BAUGP L (ι i) * ρ (cgpMarkerCentre_BAUGP L (ι i))) → X).extend
          (fun z => cgpMarkerCutoff_BAUGP L (ι i) z.1) 0 p := by
    intro i p
    rw [marker_projectedGlobalMap L Z (ht i), cgpMarker_globalMap_BAUGP L Z hΔ0]
  obtain ⟨hs, hf, -⟩ := original_packet_marker_scale_binding (projectedGlobalMap L Z t) ρ
    L.lipschitz_scale (fun i => cgpMarkerCentre_BAUGP L (ι i)) (fun i => cgpMarkerDomain_BAUGP L (ι
        i)) Δ hΔ
    hD hsmall' (fun i => hρ _) (fun i z => cgpMarkerCutoff_BAUGP L (ι i) z.1)
    (fun i => cgpMarker_BAUGP L Z (ι i)) hmk core hcore (fun i p hp => hplateau i p hp) cloud hcover
  have hfull : ∀ x ∈ projectedGlobalMap L Z t '' cloud, ∃ i,
      cgpMarker_BAUGP L Z (ι i) x = ρ (cgpMarkerCentre_BAUGP L (ι i)) := by
    rintro x ⟨p, hp, rfl⟩
    exact hf p hp
  refine ⟨hs, hfull, fun sg hsg hsg1 p q hp hq => ?_, fun sg L' hsg hL' hLsg p q hp hq hd => ?_⟩
  · exact radius_control_of_retained_markers
      (P := {z : X // projectedGlobalMap L Z t z ∈ projectedGlobalMap L Z t '' cloud})
      (fun z => projectedGlobalMap L Z t z.1) (fun z => ρ z.1) (fun i => cgpMarker_BAUGP L Z (ι i))
      (fun i => ρ (cgpMarkerCentre_BAUGP L (ι i))) (fun i => hρ _)
      (fun i => lipschitzWith_cgpMarker_BAUGP L Z (ι i)) (fun z => hfull _ z.2)
      (fun i z hz => hs i z.1 hz) hsg hsg1 ⟨p, hp⟩ ⟨q, hq⟩
  · obtain ⟨i, hi⟩ := hfull _ hp
    obtain ⟨j, hj⟩ := hfull _ hq
    exact scale_ratio_of_any_preimages (projectedGlobalMap L Z t) ρ (fun i => cgpMarker_BAUGP L Z
        (ι i))
      (fun i => ρ (cgpMarkerCentre_BAUGP L (ι i))) (fun i => hρ _)
      (fun i => lipschitzWith_cgpMarker_BAUGP L Z (ι i)) hs hsg hL' hLsg hi hj hd

theorem edge_marker_scale_on_projected_cloud (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ) (hsmall : Λ * (1000000 * Δ) ≤ 1 / 4) :
    (∀ (j : L.edgeB.finite_centres.toFinset) p,
      0 < cgpMarker_BAUGP L Z (.inr (.inr j)) (projectedGlobalMap L Z (zeroSlimEdgeTags L Z) p) →
      3 * ρ j.1 / 4 ≤ ρ p ∧ ρ p ≤ 5 * ρ j.1 / 4) ∧
    (∀ x ∈ projectedGlobalMap L Z (zeroSlimEdgeTags L Z) '' edgeCoreSet L 8,
      ∃ j : L.edgeB.finite_centres.toFinset, cgpMarker_BAUGP L Z (.inr (.inr j)) x = ρ j.1) ∧
    (∀ sg : ℝ, 0 ≤ sg → sg ≤ 1 / 2 → ∀ p q : X,
      projectedGlobalMap L Z (zeroSlimEdgeTags L Z) p ∈ projectedGlobalMap L Z (zeroSlimEdgeTags L Z) ''
          edgeCoreSet L 8 →
      projectedGlobalMap L Z (zeroSlimEdgeTags L Z) q ∈ projectedGlobalMap L Z (zeroSlimEdgeTags L Z) ''
          edgeCoreSet L 8 →
      |sg * ρ q - sg * ρ p| ≤ 2 * (dist (projectedGlobalMap L Z (zeroSlimEdgeTags L Z) p)
        (projectedGlobalMap L Z (zeroSlimEdgeTags L Z) q) + sg * ρ p)) ∧
    ∀ sg L' : ℝ, 0 ≤ sg → 0 ≤ L' → L' * sg ≤ 1 / 5 → ∀ p q : X,
      projectedGlobalMap L Z (zeroSlimEdgeTags L Z) p ∈ projectedGlobalMap L Z (zeroSlimEdgeTags L Z) ''
          edgeCoreSet L 8 →
      projectedGlobalMap L Z (zeroSlimEdgeTags L Z) q ∈ projectedGlobalMap L Z (zeroSlimEdgeTags L Z) ''
          edgeCoreSet L 8 →
      dist (projectedGlobalMap L Z (zeroSlimEdgeTags L Z) q) (projectedGlobalMap L Z (zeroSlimEdgeTags L
          Z) p) ≤
        L' * max (sg * ρ q) (sg * ρ p) →
      (3 / 5 : ℝ) * ρ p ≤ ρ q ∧ ρ q ≤ (5 / 3 : ℝ) * ρ p := by
  have hΔ0 : 0 < Δ := by linarith
  exact marker_scale_on_projected_cloud L Z hΔ hΛ hsmall
    (fun j : L.edgeB.finite_centres.toFinset => (.inr (.inr j) : CGPMarkerIndex_BAUGP L))
    (zeroSlimEdgeTags L Z) (fun j => edgeTag_mem_zeroSlimEdgeTags L Z j)
    (fun j => {p | p ∈ ball j.1 (100 * Δ * ρ j.1) ∧ |L.edgeB.coord j.1 p| ≤ 8 * Δ ∧
      edgeHeight L p ≤ 8 * Δ})
    (fun j p hp => hp.1)
    (fun j p hp => L.edgeB.cutoff_eq_one_of_le hΔ0 ((Set.Finite.mem_toFinset _).mp j.2) hp.1
      hp.2.1 hp.2.2)
    (edgeCoreSet L 8) (fun p hp => hp)

theorem slim_marker_scale_on_projected_cloud (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ) (hsmall : Λ * (1000000 * Δ) ≤ 1 / 4) :
    (∀ (j : L.slim.finite_centres.toFinset) p,
      0 < cgpMarker_BAUGP L Z (.inr (.inl j)) (projectedGlobalMap L Z (zeroSlimTags L Z) p) →
      3 * ρ j.1 / 4 ≤ ρ p ∧ ρ p ≤ 5 * ρ j.1 / 4) ∧
    (∀ x ∈ projectedGlobalMap L Z (zeroSlimTags L Z) '' slimCoreSet L 8,
      ∃ j : L.slim.finite_centres.toFinset, cgpMarker_BAUGP L Z (.inr (.inl j)) x = ρ j.1) ∧
    (∀ sg : ℝ, 0 ≤ sg → sg ≤ 1 / 2 → ∀ p q : X,
      projectedGlobalMap L Z (zeroSlimTags L Z) p ∈ projectedGlobalMap L Z (zeroSlimTags L Z) ''
          slimCoreSet L 8 →
      projectedGlobalMap L Z (zeroSlimTags L Z) q ∈ projectedGlobalMap L Z (zeroSlimTags L Z) ''
          slimCoreSet L 8 →
      |sg * ρ q - sg * ρ p| ≤ 2 * (dist (projectedGlobalMap L Z (zeroSlimTags L Z) p)
        (projectedGlobalMap L Z (zeroSlimTags L Z) q) + sg * ρ p)) ∧
    ∀ sg L' : ℝ, 0 ≤ sg → 0 ≤ L' → L' * sg ≤ 1 / 5 → ∀ p q : X,
      projectedGlobalMap L Z (zeroSlimTags L Z) p ∈ projectedGlobalMap L Z (zeroSlimTags L Z) ''
          slimCoreSet L 8 →
      projectedGlobalMap L Z (zeroSlimTags L Z) q ∈ projectedGlobalMap L Z (zeroSlimTags L Z) ''
          slimCoreSet L 8 →
      dist (projectedGlobalMap L Z (zeroSlimTags L Z) q) (projectedGlobalMap L Z (zeroSlimTags L
          Z) p) ≤
        L' * max (sg * ρ q) (sg * ρ p) →
      (3 / 5 : ℝ) * ρ p ≤ ρ q ∧ ρ q ≤ (5 / 3 : ℝ) * ρ p := by
  exact marker_scale_on_projected_cloud L Z hΔ hΛ hsmall
    (fun j : L.slim.finite_centres.toFinset => (.inr (.inl j) : CGPMarkerIndex_BAUGP L))
    (zeroSlimTags L Z) (fun j => slimTag_mem_zeroSlimTags L Z j)
    (fun j => {p | p ∈ ball j.1 (10 ^ 6 * Δ * ρ j.1) ∧
      |(L.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| ≤ 8 * 10 ^ 5 * Δ})
    (fun j p hp => by
      have h := hp.1
      change p ∈ ball j.1 (1000000 * Δ * ρ j.1)
      rw [mem_ball] at h ⊢
      norm_num at h ⊢
      exact h)
    (fun j p hp => by
      change L.slim.cutoff j.1 p = 1
      rw [slimFamily_cutoff_eq_KA2_BAUGP L ((Set.Finite.mem_toFinset _).mp j.2)]
      exact SlimCentreOn.cutoff_eq_one_of_abs_coord_le _ hp.1 hp.2)
    (slimCoreSet L 8) (fun p hp => hp)

theorem first_cloud_scale_control {L' sg : ℝ} (hsg : 0 ≤ sg) (hLsg : L' * sg ≤ 1 / 5) :
    (∀ p, scaleRadius (cgpScaleTag_BAUGP L Z) sg (globalBlockMap L Z p) = sg * ρ p) ∧
    (∀ x y : BlockSpace (fun _ : BlockTag L Z => ℝ²),
      |scaleRadius (cgpScaleTag_BAUGP L Z) sg x - scaleRadius (cgpScaleTag_BAUGP L Z) sg y| ≤ sg *
          dist x y) ∧
    ∀ x ∈ range (globalBlockMap L Z), ∀ y ∈ range (globalBlockMap L Z),
      dist y x ≤
        L' * max (scaleRadius (cgpScaleTag_BAUGP L Z) sg y) (scaleRadius (cgpScaleTag_BAUGP L Z) sg
            x) →
      scaleRadius (cgpScaleTag_BAUGP L Z) sg x / (5 / 3) ≤ scaleRadius (cgpScaleTag_BAUGP L Z) sg y
          ∧
        scaleRadius (cgpScaleTag_BAUGP L Z) sg y ≤ (5 / 3) * scaleRadius (cgpScaleTag_BAUGP L Z) sg
            x := by
  have hr : ∀ p, scaleRadius (cgpScaleTag_BAUGP L Z) sg (globalBlockMap L Z p) = sg * ρ p := by
    intro p
    rw [scaleRadius, cgpGlobalMap_scale_BAUGP]
  have hlip : ∀ x y : BlockSpace (fun _ : BlockTag L Z => ℝ²),
      |scaleRadius (cgpScaleTag_BAUGP L Z) sg x - scaleRadius (cgpScaleTag_BAUGP L Z) sg y| ≤
        sg * dist x y := by
    intro x y
    rw [dist_eq_norm]
    exact abs_scaleRadius_sub_le _ hsg x y
  refine ⟨hr, hlip, ?_⟩
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ hd
  rw [hr, hr] at hd ⊢
  have hp := mul_nonneg hsg (hρ p).le
  have hq := mul_nonneg hsg (hρ q).le
  have h1 := hlip (globalBlockMap L Z p) (globalBlockMap L Z q)
  rw [hr, hr, dist_comm] at h1
  have h2 : |sg * ρ p - sg * ρ q| ≤ max (sg * ρ q) (sg * ρ p) / 5 := by
    calc |sg * ρ p - sg * ρ q| ≤ sg * (L' * max (sg * ρ q) (sg * ρ p)) :=
          h1.trans (mul_le_mul_of_nonneg_left hd hsg)
      _ = (L' * sg) * max (sg * ρ q) (sg * ρ p) := by ring
      _ ≤ 1 / 5 * max (sg * ρ q) (sg * ρ p) :=
          mul_le_mul_of_nonneg_right hLsg (le_max_of_le_left hq)
      _ = max (sg * ρ q) (sg * ρ p) / 5 := by ring
  obtain ⟨hlo, hhi⟩ := abs_le.mp h2
  rcases le_total (sg * ρ q) (sg * ρ p) with hqp | hpq
  · rw [max_eq_right hqp] at hlo hhi
    constructor <;> linarith
  · rw [max_eq_left hpq] at hlo hhi
    constructor <;> linarith

end Clouds

end DifferentialGeometry.Geometry.Collapse
