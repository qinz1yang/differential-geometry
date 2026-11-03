module

public import DifferentialGeometry.Geometry.Fibration.CloudProjectionScales
public import DifferentialGeometry.Geometry.Metric.FullMarkerContributors

@[expose] public section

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

theorem dist_block_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : ℝ}
    (hR : 0 < R) (a b : E) (s t : ℝ) :
    dist (WithLp.toLp 2 ((R * s) • a, R * s)) (WithLp.toLp 2 ((R * t) • b, R * t)) =
      R * dist (WithLp.toLp 2 (s • a, s)) (WithLp.toLp 2 (t • b, t)) := by
  have h : ∀ (u : ℝ) (c : E),
      WithLp.toLp 2 ((R * u) • c, R * u) = R • WithLp.toLp 2 (u • c, u) := by
    intro u c
    rw [← WithLp.toLp_smul, Prod.smul_mk, smul_smul, smul_eq_mul]
  rw [h, h, dist_smul₀, Real.norm_eq_abs, abs_of_pos hR]

theorem fv_of_block_dist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R ℓ ζ : ℝ}
    (hR : 0 < R) (hℓ : 1 ≤ ℓ) {u v : E} (hu : ‖u‖ ≤ 7 * ℓ)
    (hd : dist (WithLp.toLp 2 ((R * ζ) • v, R * ζ)) (WithLp.toLp 2 ((R * 1) • u, R * 1)) <
      R / 50) :
    49 / 50 < ζ ∧ ‖v‖ < 351 / 49 * ℓ := by
  rw [dist_block_scale hR, one_smul] at hd
  have hd' : dist (WithLp.toLp 2 (ζ • v, ζ)) (WithLp.toLp 2 (u, (1 : ℝ))) < 1 / 50 :=
    lt_of_mul_lt_mul_left (by linarith) hR.le
  exact norm_coordinate_lt_of_block_near_full_marker hℓ hu hd'

end Generic

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}

section FD

variable (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
  (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V)

theorem fd_projected (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ) (hsmall : Λ * (1000000 * Δ) ≤ 1 / 4)
    {I : Type*} (ι : I → RetainedMarkerIndex L) (t : Finset (GlobalBlockIndex L Z))
    (ht : ∀ i, cgpMarkerTag L Z (ι i) ∈ t) (core : I → Set X)
    (hcore : ∀ i, core i ⊆ ball (cgpMarkerCentre L (ι i))
      (cgpMarkerDomain L (ι i) * ρ (cgpMarkerCentre L (ι i))))
    (hplateau : ∀ i p, p ∈ core i → cgpMarkerCutoff L (ι i) p = 1) (cloud : Set X)
    (hcover : ∀ p ∈ cloud, ∃ i, p ∈ core i) {εc σ : ℝ} (hε : 0 < εc) (hσ : 0 ≤ σ)
    (hσε : σ ≤ εc / 10000) {px pu : X} (hpx : px ∈ cloud) (hpu : pu ∈ cloud) (i : I)
    (hfullx : cgpMarker L Z (ι i) (cgpProjMap L Z t px) = ρ (cgpMarkerCentre L (ι i)))
    (hmeet : (closedBall (cgpProjMap L Z t pu) (80 * εc⁻¹ * (σ * ρ pu)) ∩
      ball (cgpProjMap L Z t px) (8 * εc⁻¹ * (σ * ρ px))).Nonempty) :
    dist (cgpProjMap L Z t pu) (cgpProjMap L Z t px) < ρ (cgpMarkerCentre L (ι i)) / 50 := by
  obtain ⟨hs, hfull, -, -⟩ :=
    projected_cloud_scale L Z hΔ hΛ hsmall ι t ht core hcore hplateau cloud hcover
  exact contributor_dist_lt_fiftieth_of_full_marker (P := cloud)
    (fun z => cgpProjMap L Z t z.1) (fun z => ρ z.1) (fun i => cgpMarker L Z (ι i))
    (fun i => ρ (cgpMarkerCentre L (ι i))) (fun _ => hρ _)
    (fun i => lipschitzWith_cgpMarker L Z (ι i)) (fun z => hfull _ ⟨z.1, z.2, rfl⟩)
    (fun i z hz => hs i z.1 hz) hε hσ hσε ⟨px, hpx⟩ ⟨pu, hpu⟩ i hfullx hmeet

theorem cgpProjMap_univ : cgpProjMap L Z Finset.univ = cgpGlobalMap L Z := by
  funext p
  refine PiLp.ext fun a => ?_
  simp only [cgpProjMap, blockRestrict_apply, Finset.mem_univ, ite_true]

theorem dist_block_le_projMap {t : Finset (GlobalBlockIndex L Z)} {a : GlobalBlockIndex L Z} (ha : a ∈ t)
    (p q : X) :
    dist (cgpGlobalMap L Z p a) (cgpGlobalMap L Z q a) ≤
      dist (cgpProjMap L Z t p) (cgpProjMap L Z t q) := by
  rw [← cgpProjMap_apply_of_mem L Z ha p, ← cgpProjMap_apply_of_mem L Z ha q]
  exact PiLp.dist_apply_le _ _ a

end FD

section Stages

theorem fullMarker_edge (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V)
    (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ) (hsmall : Λ * (1000000 * Δ) ≤ 1 / 4) {εc σ : ℝ} (hε : 0 < εc)
    (hσ : 0 ≤ σ) (hσε : σ ≤ εc / 10000) (i : L.edge.finite_centres.toFinset) {px pu : X}
    (hpxi : px ∈ ball i.1 (100 * Δ * ρ i.1)) (hηx : |L.edge.coord i.1 px| ≤ 7 * Δ)
    (htx : cgpHeight L px ≤ 7 * Δ) (hpu : pu ∈ edgeCloudSet L 8)
    (hmeet : (closedBall (cgpProjMap L Z (cgpEdgeProjectionTags L Z) pu) (80 * εc⁻¹ * (σ * ρ pu)) ∩
      ball (cgpProjMap L Z (cgpEdgeProjectionTags L Z) px) (8 * εc⁻¹ * (σ * ρ px))).Nonempty) :
    dist (cgpProjMap L Z (cgpEdgeProjectionTags L Z) pu) (cgpProjMap L Z (cgpEdgeProjectionTags L Z) px) < ρ i.1 / 50 ∧
      |L.edge.coord i.1 pu| < 351 / 49 * Δ ∧
      cgpMarker L Z (.inr (.inr i)) (cgpProjMap L Z (cgpEdgeProjectionTags L Z) pu) = ρ i.1 := by
  have hΔ0 : 0 < Δ := by linarith
  have hi := (Set.Finite.mem_toFinset _).mp i.2
  have hri := hρ i.1
  have hcutx : L.edge.cutoff i.1 px = 1 :=
    L.edge.cutoff_eq_one_of_le hΔ0 hi hpxi (by linarith) (by unfold cgpHeight at htx; linarith)
  have hpx : px ∈ edgeCloudSet L 8 := ⟨i, hpxi, by linarith, by linarith⟩
  have hfullx : cgpMarker L Z (.inr (.inr i)) (cgpProjMap L Z (cgpEdgeProjectionTags L Z) px) = ρ i.1 := by
    rw [cgpMarker_projMap L Z (edge_marker_mem_cgpEdgeProjectionTags L Z i)]
    change ρ i.1 * L.edge.cutoff i.1 px = ρ i.1
    rw [hcutx, mul_one]
  have hFD : dist (cgpProjMap L Z (cgpEdgeProjectionTags L Z) pu) (cgpProjMap L Z (cgpEdgeProjectionTags L Z) px) <
      ρ i.1 / 50 :=
    fd_projected L Z hΔ hΛ hsmall
      (fun j : L.edge.finite_centres.toFinset => (.inr (.inr j) : RetainedMarkerIndex L))
      (cgpEdgeProjectionTags L Z) (fun j => edge_marker_mem_cgpEdgeProjectionTags L Z j)
      (fun j => {p | p ∈ ball j.1 (100 * Δ * ρ j.1) ∧ |L.edge.coord j.1 p| ≤ 8 * Δ ∧
        cgpHeight L p ≤ 8 * Δ})
      (fun j p hp => hp.1)
      (fun j p hp => L.edge.cutoff_eq_one_of_le hΔ0 ((Set.Finite.mem_toFinset _).mp j.2) hp.1
        hp.2.1 hp.2.2)
      (edgeCloudSet L 8) (fun p hp => hp) hε hσ hσε hpx hpu i hfullx hmeet
  have hblk := dist_block_le_projMap L Z (edge_marker_mem_cgpEdgeProjectionTags L Z i) pu px
  have hblk' : dist (WithLp.toLp 2 ((ρ i.1 * L.edge.cutoff i.1 pu) •
      planeAxis (L.edge.coord i.1 pu), ρ i.1 * L.edge.cutoff i.1 pu))
      (WithLp.toLp 2 ((ρ i.1 * 1) • planeAxis (L.edge.coord i.1 px), ρ i.1 * 1)) < ρ i.1 / 50 := by
    rw [← hcutx]
    exact lt_of_le_of_lt hblk hFD
  obtain ⟨hζ, hv⟩ := fv_of_block_dist hri hΔ (by rw [norm_planeAxis]; exact hηx) hblk'
  rw [norm_planeAxis] at hv
  have hcutu_ne : L.edge.cutoff i.1 pu ≠ 0 := by
    intro h
    rw [h] at hζ
    norm_num at hζ
  have hdom := cgpMarkerCutoff_ne_zero L hΔ0 (.inr (.inr i)) pu hcutu_ne
  obtain ⟨j, -, -, htu⟩ := hpu
  have hcutu : L.edge.cutoff i.1 pu = 1 :=
    L.edge.cutoff_eq_one_of_le hΔ0 hi (by simpa [cgpMarkerCentre, cgpMarkerDomain] using hdom)
      (by nlinarith [abs_nonneg (L.edge.coord i.1 pu)]) (by unfold cgpHeight at htu; exact htu)
  refine ⟨hFD, hv, ?_⟩
  rw [cgpMarker_projMap L Z (edge_marker_mem_cgpEdgeProjectionTags L Z i)]
  change ρ i.1 * L.edge.cutoff i.1 pu = ρ i.1
  rw [hcutu, mul_one]

theorem circle_cutoff_eq_one_of_coord_le
    (L : LocalChartFamilyQ X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V)
    (j : L.circle.finite_centres.toFinset) {p : X} (hp : p ∈ ball j.1 (200 * ρ j.1))
    (hη : ‖cgpCoord L.toLocalChartFamily Z (.inl j) p‖ ≤ 8) : L.circle.cutoff j.1 p = 1 := by
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  have h := L.circle_cutoff_apply hj p
  simp only [mem_ball.mp hp, ↓reduceIte] at h
  rw [h]
  refine circleCutoffBump.one_of_mem_closedBall ?_
  rw [mem_closedBall, dist_zero_right]
  exact hη

theorem fullMarker_circle
    (L : LocalChartFamilyQ X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V)
    (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ) (hsmall : Λ * (1000000 * Δ) ≤ 1 / 4) {εc σ : ℝ} (hε : 0 < εc)
    (hσ : 0 ≤ σ) (hσε : σ ≤ εc / 10000) (i : L.circle.finite_centres.toFinset) {px pu : X}
    (hpxi : px ∈ ball i.1 (200 * ρ i.1))
    (hηx : ‖cgpCoord L.toLocalChartFamily Z (.inl i) px‖ ≤ 7)
    (hpu : pu ∈ circleCloudSet L.toLocalChartFamily Z 8)
    (hmeet : (closedBall (cgpGlobalMap L.toLocalChartFamily Z pu) (80 * εc⁻¹ * (σ * ρ pu)) ∩
      ball (cgpGlobalMap L.toLocalChartFamily Z px) (8 * εc⁻¹ * (σ * ρ px))).Nonempty) :
    dist (cgpGlobalMap L.toLocalChartFamily Z pu) (cgpGlobalMap L.toLocalChartFamily Z px) <
        ρ i.1 / 50 ∧
      ‖cgpCoord L.toLocalChartFamily Z (.inl i) pu‖ < 351 / 49 ∧
      cgpMarker L.toLocalChartFamily Z (.inl i) (cgpGlobalMap L.toLocalChartFamily Z pu) =
        ρ i.1 := by
  have hΔ0 : 0 < Δ := by linarith
  have hri := hρ i.1
  have hF := cgpProjMap_univ L.toLocalChartFamily Z
  have hcutx : L.circle.cutoff i.1 px = 1 :=
    circle_cutoff_eq_one_of_coord_le L Z i hpxi (by linarith)
  have hpx : px ∈ circleCloudSet L.toLocalChartFamily Z 8 := ⟨i, hpxi, by linarith⟩
  have hfullx : cgpMarker L.toLocalChartFamily Z (.inl i)
      (cgpGlobalMap L.toLocalChartFamily Z px) = ρ i.1 := by
    change ρ i.1 * L.circle.cutoff i.1 px = ρ i.1
    rw [hcutx, mul_one]
  have hFD : dist (cgpGlobalMap L.toLocalChartFamily Z pu)
      (cgpGlobalMap L.toLocalChartFamily Z px) < ρ i.1 / 50 := by
    have h := fd_projected L.toLocalChartFamily Z hΔ hΛ hsmall
      (fun j : L.circle.finite_centres.toFinset => (.inl j : RetainedMarkerIndex L.toLocalChartFamily))
      Finset.univ (fun _ => Finset.mem_univ _)
      (fun j => {p | p ∈ ball j.1 (200 * ρ j.1) ∧
        ‖cgpCoord L.toLocalChartFamily Z (.inl j) p‖ ≤ 8})
      (fun j p hp => hp.1)
      (fun j p hp => circle_cutoff_eq_one_of_coord_le L Z j hp.1 hp.2)
      (circleCloudSet L.toLocalChartFamily Z 8) (fun p hp => hp) hε hσ hσε hpx hpu i
      (by rw [hF]; exact hfullx) (by rw [hF]; exact hmeet)
    rwa [hF] at h
  have hblk : dist (cgpGlobalMap L.toLocalChartFamily Z pu (.inl i))
      (cgpGlobalMap L.toLocalChartFamily Z px (.inl i)) < ρ i.1 / 50 :=
    lt_of_le_of_lt (PiLp.dist_apply_le _ _ _) hFD
  have hblk' : dist (WithLp.toLp 2 ((ρ i.1 * L.circle.cutoff i.1 pu) •
      cgpCoord L.toLocalChartFamily Z (.inl i) pu, ρ i.1 * L.circle.cutoff i.1 pu))
      (WithLp.toLp 2 ((ρ i.1 * 1) • cgpCoord L.toLocalChartFamily Z (.inl i) px, ρ i.1 * 1)) <
        ρ i.1 / 50 := by
    rw [← hcutx]
    exact hblk
  obtain ⟨hζ, hv⟩ := fv_of_block_dist hri le_rfl (by linarith) hblk'
  have hcutu_ne : L.circle.cutoff i.1 pu ≠ 0 := by
    intro h
    rw [h] at hζ
    norm_num at hζ
  have hdom := cgpMarkerCutoff_ne_zero L.toLocalChartFamily hΔ0 (.inl i) pu hcutu_ne
  have hcutu : L.circle.cutoff i.1 pu = 1 :=
    circle_cutoff_eq_one_of_coord_le L Z i hdom (by linarith)
  refine ⟨hFD, by linarith, ?_⟩
  change ρ i.1 * L.circle.cutoff i.1 pu = ρ i.1
  rw [hcutu, mul_one]

theorem fullMarker_slim (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V)
    (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ) (hsmall : Λ * (1000000 * Δ) ≤ 1 / 4) {εc σ : ℝ} (hε : 0 < εc)
    (hσ : 0 ≤ σ) (hσε : σ ≤ εc / 10000) (i : L.slim.finite_centres.toFinset) {px pu : X}
    (hpxi : px ∈ ball i.1 (10 ^ 6 * Δ * ρ i.1))
    (hηx : |(L.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord px| ≤
      7 * 10 ^ 5 * Δ)
    (hpu : pu ∈ slimCloudSet L 8)
    (hmeet : (closedBall (cgpProjMap L Z (cgpSlimProjectionTags L Z) pu) (80 * εc⁻¹ * (σ * ρ pu)) ∩
      ball (cgpProjMap L Z (cgpSlimProjectionTags L Z) px) (8 * εc⁻¹ * (σ * ρ px))).Nonempty) :
    dist (cgpProjMap L Z (cgpSlimProjectionTags L Z) pu) (cgpProjMap L Z (cgpSlimProjectionTags L Z) px) < ρ i.1 / 50 ∧
      |(L.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord pu| <
        351 / 49 * (10 ^ 5 * Δ) ∧
      cgpMarker L Z (.inr (.inl i)) (cgpProjMap L Z (cgpSlimProjectionTags L Z) pu) = ρ i.1 := by
  have hΔ0 : 0 < Δ := by linarith
  have hi := (Set.Finite.mem_toFinset _).mp i.2
  have hri := hρ i.1
  have hcut : L.slim.cutoff i.1 = (L.slim.centre i.1 hi).cutoff := slimFamily_cutoff_eq L hi
  have hcutx : L.slim.cutoff i.1 px = 1 := by
    rw [hcut]
    exact SlimCentre.cutoff_eq_one_of_abs_coord_le _ hpxi (by linarith)
  have hpx : px ∈ slimCloudSet L 8 := ⟨i, hpxi, by linarith⟩
  have hfullx : cgpMarker L Z (.inr (.inl i)) (cgpProjMap L Z (cgpSlimProjectionTags L Z) px) = ρ i.1 := by
    rw [cgpMarker_projMap L Z (slim_marker_mem_cgpSlimProjectionTags L Z i)]
    change ρ i.1 * L.slim.cutoff i.1 px = ρ i.1
    rw [hcutx, mul_one]
  have hFD : dist (cgpProjMap L Z (cgpSlimProjectionTags L Z) pu) (cgpProjMap L Z (cgpSlimProjectionTags L Z) px) <
      ρ i.1 / 50 :=
    fd_projected L Z hΔ hΛ hsmall
      (fun j : L.slim.finite_centres.toFinset => (.inr (.inl j) : RetainedMarkerIndex L))
      (cgpSlimProjectionTags L Z) (fun j => slim_marker_mem_cgpSlimProjectionTags L Z j)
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
        rw [slimFamily_cutoff_eq L ((Set.Finite.mem_toFinset _).mp j.2)]
        exact SlimCentre.cutoff_eq_one_of_abs_coord_le _ hp.1 hp.2)
      (slimCloudSet L 8) (fun p hp => hp) hε hσ hσε hpx hpu i hfullx hmeet
  have hblk := dist_block_le_projMap L Z (slim_marker_mem_cgpSlimProjectionTags L Z i) pu px
  have hblk' : dist (WithLp.toLp 2 ((ρ i.1 * L.slim.cutoff i.1 pu) •
      planeAxis ((L.slim.centre i.1 hi).coord pu), ρ i.1 * L.slim.cutoff i.1 pu))
      (WithLp.toLp 2 ((ρ i.1 * 1) • planeAxis ((L.slim.centre i.1 hi).coord px), ρ i.1 * 1)) <
        ρ i.1 / 50 := by
    rw [← hcutx]
    exact lt_of_le_of_lt hblk hFD
  have hℓ : (1 : ℝ) ≤ 10 ^ 5 * Δ := by nlinarith
  obtain ⟨hζ, hv⟩ := fv_of_block_dist hri hℓ (by rw [norm_planeAxis]; linarith) hblk'
  rw [norm_planeAxis] at hv
  have hcutu_ne : L.slim.cutoff i.1 pu ≠ 0 := by
    intro h
    rw [h] at hζ
    norm_num at hζ
  have hdom := cgpMarkerCutoff_ne_zero L hΔ0 (.inr (.inl i)) pu hcutu_ne
  have hdom' : pu ∈ ball i.1 (10 ^ 6 * Δ * ρ i.1) := by
    change pu ∈ ball i.1 (1000000 * Δ * ρ i.1) at hdom
    rw [mem_ball] at hdom ⊢
    norm_num at hdom ⊢
    exact hdom
  have hcutu : L.slim.cutoff i.1 pu = 1 := by
    rw [hcut]
    exact SlimCentre.cutoff_eq_one_of_abs_coord_le _ hdom' (by nlinarith)
  refine ⟨hFD, hv, ?_⟩
  rw [cgpMarker_projMap L Z (slim_marker_mem_cgpSlimProjectionTags L Z i)]
  change ρ i.1 * L.slim.cutoff i.1 pu = ρ i.1
  rw [hcutu, mul_one]

end Stages

end DifferentialGeometry.Geometry.Collapse
