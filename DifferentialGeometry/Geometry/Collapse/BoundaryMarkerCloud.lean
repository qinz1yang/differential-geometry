module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortBlockBudgets
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortChartFamilyBindings
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortRetainedMarkerCloud
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryReplacementStrict
public import DifferentialGeometry.Geometry.Metric.ProjectedMarkerCloud
public import DifferentialGeometry.Geometry.Collapse.Fibration.CloudProjectionScales

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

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

variable (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
    V vs U₁ U₂ Ue₁ Ue₂)
  (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁)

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
def projectedGlobalMap (t : Finset (BlockTag L Z)) (p : X) : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag L Z
    => ℝ²) :=
  DifferentialGeometry.Geometry.Metric.blockRestrict t (globalBlockMap L Z p)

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

variable (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
    V vs U₁ U₂ Ue₁ Ue₂)
  (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁)

theorem projectedGlobalMap_apply_of_mem {t : Finset (BlockTag L Z)} {a : BlockTag L Z} (ha :
    a ∈ t)
    (p : X) : projectedGlobalMap L Z t p a = globalBlockMap L Z p a := by
  simp only [projectedGlobalMap, DifferentialGeometry.Geometry.Metric.blockRestrict_apply, ha, ite_true]

theorem marker_projectedGlobalMap {t : Finset (BlockTag L Z)} {i : MarkerIndex L}
    (hi : markerTag L Z i ∈ t) (p : X) :
    markerValue L Z i (projectedGlobalMap L Z t p) = markerValue L Z i (globalBlockMap L
        Z p) := by
  unfold markerValue
  rw [projectedGlobalMap_apply_of_mem L Z hi]

theorem edgeTag_mem_zeroSlimEdgeTags (j : L.edgeB.finite_centres.toFinset) :
    markerTag L Z (.inr (.inr j)) ∈ zeroSlimEdgeTags L Z :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩

theorem slimTag_mem_zeroSlimTags (j : L.slim.finite_centres.toFinset) :
    markerTag L Z (.inr (.inl j)) ∈ zeroSlimTags L Z :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩

end Proj

section Clouds

variable (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
    V vs U₁ U₂ Ue₁ Ue₂)
  (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁)

theorem marker_scale_on_projected_cloud (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ)
    (hsmall : Λ * (1000000 * Δ) ≤ 1 / 4) {I : Type*} (ι : I → MarkerIndex L)
    (t : Finset (BlockTag L Z)) (ht : ∀ i, markerTag L Z (ι i) ∈ t) (core : I → Set X)
    (hcore : ∀ i, core i ⊆ ball (markerCentre L (ι i))
      (markerDomain L (ι i) * ρ (markerCentre L (ι i))))
    (hplateau : ∀ i p, p ∈ core i → markerCutoff L (ι i) p = 1) (cloud : Set X)
    (hcover : ∀ p ∈ cloud, ∃ i, p ∈ core i) :
    (∀ i p, 0 < markerValue L Z (ι i) (projectedGlobalMap L Z t p) →
      3 * ρ (markerCentre L (ι i)) / 4 ≤ ρ p ∧ ρ p ≤ 5 * ρ (markerCentre L (ι i))
          / 4) ∧
    (∀ x ∈ projectedGlobalMap L Z t '' cloud, ∃ i,
      markerValue L Z (ι i) x = ρ (markerCentre L (ι i))) ∧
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
  simpa only [dist_comm] using
    _root_.DifferentialGeometry.Geometry.Metric.marker_scale_on_projected_cloud
      (f := projectedGlobalMap L Z t) (ρ := ρ) (Λ := Real.toNNReal Λ)
      (hρ := L.lipschitz_scale) (center := fun i => markerCentre L (ι i))
      (D := fun i => markerDomain L (ι i)) (Δ := Δ) hΔ
      (hD := by
        intro i
        rcases ι i with j | j | j
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl))
      (hsmall := by simpa [Real.coe_toNNReal _ hΛ] using hsmall)
      (hpos := fun i => hρ _) (ζ := fun i z => markerCutoff L (ι i) z.1)
      (marker := fun i => markerValue L Z (ι i))
      (hmarker := by
        intro i p
        rw [marker_projectedGlobalMap L Z (ht i), markerValue_globalBlockMap L Z hΔ0])
      core hcore hplateau cloud hcover
      (hlip := fun i => lipschitzWith_markerValue L Z (ι i))

theorem edge_marker_scale_on_projected_cloud (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ) (hsmall : Λ * (1000000 * Δ) ≤ 1 / 4) :
    (∀ (j : L.edgeB.finite_centres.toFinset) p,
      0 < markerValue L Z (.inr (.inr j)) (projectedGlobalMap L Z (zeroSlimEdgeTags L Z) p) →
      3 * ρ j.1 / 4 ≤ ρ p ∧ ρ p ≤ 5 * ρ j.1 / 4) ∧
    (∀ x ∈ projectedGlobalMap L Z (zeroSlimEdgeTags L Z) '' edgeCoreSet L 8,
      ∃ j : L.edgeB.finite_centres.toFinset, markerValue L Z (.inr (.inr j)) x = ρ j.1) ∧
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
    (fun j : L.edgeB.finite_centres.toFinset => (.inr (.inr j) : MarkerIndex L))
    (zeroSlimEdgeTags L Z) (fun j => edgeTag_mem_zeroSlimEdgeTags L Z j)
    (fun j => {p | p ∈ ball j.1 (100 * Δ * ρ j.1) ∧ |L.edgeB.coord j.1 p| ≤ 8 * Δ ∧
      edgeHeight L p ≤ 8 * Δ})
    (fun j p hp => hp.1)
    (fun j p hp => L.edgeB.cutoff_eq_one_of_le hΔ0 ((Set.Finite.mem_toFinset _).mp j.2) hp.1
      hp.2.1 hp.2.2)
    (edgeCoreSet L 8) (fun p hp => hp)

theorem slim_marker_scale_on_projected_cloud (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ) (hsmall : Λ * (1000000 * Δ) ≤ 1 / 4) :
    (∀ (j : L.slim.finite_centres.toFinset) p,
      0 < markerValue L Z (.inr (.inl j)) (projectedGlobalMap L Z (zeroSlimTags L Z) p) →
      3 * ρ j.1 / 4 ≤ ρ p ∧ ρ p ≤ 5 * ρ j.1 / 4) ∧
    (∀ x ∈ projectedGlobalMap L Z (zeroSlimTags L Z) '' slimCoreSet L 8,
      ∃ j : L.slim.finite_centres.toFinset, markerValue L Z (.inr (.inl j)) x = ρ j.1) ∧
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
    (fun j : L.slim.finite_centres.toFinset => (.inr (.inl j) : MarkerIndex L))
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
      rw [slimFamilyOn_cutoff_eq L ((Set.Finite.mem_toFinset _).mp j.2)]
      exact SlimCentreOn.cutoff_eq_one_of_abs_coord_le _ hp.1 hp.2)
    (slimCoreSet L 8) (fun p hp => hp)

theorem first_cloud_scale_control {L' sg : ℝ} (hsg : 0 ≤ sg) (hLsg : L' * sg ≤ 1 / 5) :
    (∀ p, DifferentialGeometry.Geometry.Metric.scaleRadius (scaleBlockTag L Z) sg (globalBlockMap L Z p) = sg * ρ p) ∧
    (∀ x y : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag L Z => ℝ²),
      |DifferentialGeometry.Geometry.Metric.scaleRadius (scaleBlockTag L Z) sg x - DifferentialGeometry.Geometry.Metric.scaleRadius (scaleBlockTag L Z) sg y| ≤ sg *
          dist x y) ∧
    ∀ x ∈ range (globalBlockMap L Z), ∀ y ∈ range (globalBlockMap L Z),
      dist y x ≤
        L' * max (DifferentialGeometry.Geometry.Metric.scaleRadius (scaleBlockTag L Z) sg y) (DifferentialGeometry.Geometry.Metric.scaleRadius (scaleBlockTag L Z) sg
            x) →
      DifferentialGeometry.Geometry.Metric.scaleRadius (scaleBlockTag L Z) sg x / (5 / 3) ≤ DifferentialGeometry.Geometry.Metric.scaleRadius (scaleBlockTag L Z) sg y
          ∧
        DifferentialGeometry.Geometry.Metric.scaleRadius (scaleBlockTag L Z) sg y ≤ (5 / 3) * DifferentialGeometry.Geometry.Metric.scaleRadius (scaleBlockTag L Z) sg
            x := by
  have hr : ∀ p, DifferentialGeometry.Geometry.Metric.scaleRadius (scaleBlockTag L Z) sg (globalBlockMap L Z p) = sg * ρ p := by
    intro p
    rw [DifferentialGeometry.Geometry.Metric.scaleRadius, globalBlockMap_scaleBlockTag_snd]
  have hlip : ∀ x y : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag L Z => ℝ²),
      |DifferentialGeometry.Geometry.Metric.scaleRadius (scaleBlockTag L Z) sg x - DifferentialGeometry.Geometry.Metric.scaleRadius (scaleBlockTag L Z) sg y| ≤
        sg * dist x y := by
    intro x y
    rw [dist_eq_norm]
    exact DifferentialGeometry.Geometry.Metric.abs_scaleRadius_sub_le _ hsg x y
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
