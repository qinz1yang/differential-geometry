module

public import DifferentialGeometry.Geometry.Fibration.BlockBudgets
public import DifferentialGeometry.Geometry.Metric.CloudSupportScale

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

section Marker

variable {κ : Type*} {V : κ → Type*} [∀ i, NormedAddCommGroup (V i)]

theorem lipschitzWith_blockSnd [Fintype κ] (t : κ) :
    LipschitzWith 1 (fun y : BlockSpace V => (y t).snd) :=
  LipschitzWith.of_dist_le_mul fun y y' => by
    rw [NNReal.coe_one, one_mul]
    exact (WithLp.dist_snd_le (y t) (y' t)).trans (PiLp.dist_apply_le y y' t)

theorem extend_val_restrict_eq {Y : Type*} {S : Set Y} {f : Y → ℝ}
    (hf : ∀ p, f p ≠ 0 → p ∈ S) (p : Y) :
    (Subtype.val : S → Y).extend (fun z => f z.1) 0 p = f p := by
  by_cases hp : p ∈ S
  · exact Subtype.val_injective.extend_apply (fun z => f z.1) 0 ⟨p, hp⟩
  · rw [Function.extend_apply' _ _ _ (fun ⟨z, hz⟩ => hp (hz ▸ z.2))]
    by_contra h
    exact hp (hf p (Ne.symm h))

end Marker

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}

abbrev RetainedMarkerIndex (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc) :
    Type :=
  L.circle.finite_centres.toFinset ⊕ L.slim.finite_centres.toFinset ⊕
    L.edge.finite_centres.toFinset

def cgpMarkerTag (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) :
    RetainedMarkerIndex L → GlobalBlockIndex L Z
  | .inl j => .inl j
  | .inr (.inl j) => .inr (.inl j)
  | .inr (.inr j) => .inr (.inr (.inl j))

def cgpMarkerCentre (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc) :
    RetainedMarkerIndex L → X
  | .inl j => j.1
  | .inr (.inl j) => j.1
  | .inr (.inr j) => j.1

def cgpMarkerDomain (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc) :
    RetainedMarkerIndex L → ℝ
  | .inl _ => 200
  | .inr (.inl _) => 1000000 * Δ
  | .inr (.inr _) => 100 * Δ

def cgpMarkerCore (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc) :
    RetainedMarkerIndex L → Set X
  | .inl j => ball j.1 (2 * ρ j.1)
  | .inr (.inl j) => ball j.1 (2 * (Δ * ρ j.1))
  | .inr (.inr j) => ball j.1 (3 * Δ * ρ j.1)

def cgpMarkerCutoff (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc) :
    RetainedMarkerIndex L → X → ℝ
  | .inl j => L.circle.cutoff j
  | .inr (.inl j) => L.slim.cutoff j
  | .inr (.inr j) => L.edge.cutoff j

def cgpMarker (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) (i : RetainedMarkerIndex L)
    (y : BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²)) : ℝ :=
  (y (cgpMarkerTag L Z i)).snd

def cgpRetainedCloud (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc) :
    Set X :=
  {p | ∃ i, p ∈ cgpMarkerCore L i}

theorem lipschitzWith_cgpMarker
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) (i : RetainedMarkerIndex L) :
    LipschitzWith 1 (cgpMarker L Z i) :=
  lipschitzWith_blockSnd (cgpMarkerTag L Z i)

theorem cgpMarkerCutoff_ne_zero
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc) (hΔ : 0 < Δ)
    (i : RetainedMarkerIndex L) (p : X) (hp : cgpMarkerCutoff L i p ≠ 0) :
    p ∈ ball (cgpMarkerCentre L i) (cgpMarkerDomain L i * ρ (cgpMarkerCentre L i)) := by
  rcases i with j | j | j
  · have hj := (Set.Finite.mem_toFinset _).mp j.2
    have h1 : (ρ j.1)⁻¹ * dist p j.1 < 200 := (L.circle.coord_lt_of_cutoff_ne_zero j.1 hj p hp).1
    rw [inv_mul_lt_iff₀ (hρ j.1)] at h1
    change dist p j.1 < 200 * ρ j.1
    linarith
  · have hj := (Set.Finite.mem_toFinset _).mp j.2
    obtain ⟨h1, h2, h3, -⟩ := slim_row L hΔ hj
    have h := h3 (h2 (h1 (subset_tsupport _ hp)))
    change p ∈ ball j.1 (1000000 * Δ * ρ j.1)
    convert h using 2
    norm_num
  · obtain ⟨-, hball, -, -⟩ := L.edge.mem_of_cutoff_ne_zero hΔ hp
    rw [inv_mul_lt_iff₀ (hρ j.1)] at hball
    change dist p j.1 < 100 * Δ * ρ j.1
    linarith

theorem cgpMarker_globalMap
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) (hΔ : 0 < Δ)
    (i : RetainedMarkerIndex L) (p : X) :
    cgpMarker L Z i (cgpGlobalMap L Z p) = ρ (cgpMarkerCentre L i) *
      (Subtype.val : ball (cgpMarkerCentre L i)
        (cgpMarkerDomain L i * ρ (cgpMarkerCentre L i)) → X).extend
        (fun z => cgpMarkerCutoff L i z.1) 0 p := by
  rw [extend_val_restrict_eq (cgpMarkerCutoff_ne_zero L hΔ i) p]
  rcases i with j | j | j <;> rfl

theorem cgpMarkerCutoff_core
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc) (hΔ : 0 < Δ)
    (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100) (i : RetainedMarkerIndex L) {p : X}
    (hp : p ∈ cgpMarkerCore L i) : cgpMarkerCutoff L i p = 1 := by
  rcases i with j | j | j
  · exact L.circle.plateau j.1 ((Set.Finite.mem_toFinset _).mp j.2) p hp
  · have hj := (Set.Finite.mem_toFinset _).mp j.2
    change L.slim.cutoff j.1 p = 1
    rw [slimFamily_cutoff_eq L hj]
    exact (L.slim.centre j.1 hj).cutoff_eq_one hΔ hσs hσs1 hp
  · exact L.edge.cutoff_eq_one ((Set.Finite.mem_toFinset _).mp j.2) (mem_ball.mp hp)

theorem cgpMarkerCore_subset
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc) (hΔ : 1 ≤ Δ)
    (i : RetainedMarkerIndex L) :
    cgpMarkerCore L i ⊆
      ball (cgpMarkerCentre L i) (cgpMarkerDomain L i * ρ (cgpMarkerCentre L i)) := by
  rcases i with j | j | j <;> refine _root_.Metric.ball_subset_ball ?_
  · change 2 * ρ j.1 ≤ 200 * ρ j.1
    linarith [hρ j.1]
  · change 2 * (Δ * ρ j.1) ≤ 1000000 * Δ * ρ j.1
    nlinarith [hρ j.1]
  · change 3 * Δ * ρ j.1 ≤ 100 * Δ * ρ j.1
    nlinarith [hρ j.1]

theorem exhaustion_cgpRetainedCloud
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc) (hΔ : 0 < Δ) {p : X}
    (hp : p ∉ scaledSplittingStratum.{0, 0} ρ hρ β 0) : p ∈ cgpRetainedCloud L := by
  rcases L.exhaustion p with h0 | ⟨j, hj, hpj⟩ | ⟨j, hj, hpj⟩ | ⟨j, hj, hpj⟩
  · exact absurd h0 hp
  · exact ⟨.inl ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩, hpj⟩
  · exact ⟨.inr (.inl ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩), hpj⟩
  · refine ⟨.inr (.inr ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩), ?_⟩
    change p ∈ ball j (3 * Δ * ρ j)
    rw [mem_ball]
    nlinarith [mul_pos hΔ (hρ j)]

theorem retained_cloud_marker_radius_bounds (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) (hΔ : 1 ≤ Δ) (hσs : 0 ≤ σs)
    (hσs1 : σs ≤ 1 / 100) (hΛ : 0 ≤ Λ) (hsmall : Λ * (1000000 * Δ) ≤ 1 / 4) :
    (∀ i p, 0 < cgpMarker L Z i (cgpGlobalMap L Z p) →
      3 * ρ (cgpMarkerCentre L i) / 4 ≤ ρ p ∧ ρ p ≤ 5 * ρ (cgpMarkerCentre L i) / 4) ∧
    (∀ p ∈ cgpRetainedCloud L, ∃ i,
      cgpMarker L Z i (cgpGlobalMap L Z p) = ρ (cgpMarkerCentre L i)) ∧
    ∀ sg : ℝ, 0 ≤ sg → sg ≤ 1 / 2 → ∀ p ∈ cgpRetainedCloud L, ∀ q ∈ cgpRetainedCloud L,
      |sg * ρ q - sg * ρ p| ≤ 2 * (dist (cgpGlobalMap L Z p) (cgpGlobalMap L Z q) + sg * ρ p) := by
  have hΔ0 : 0 < Δ := by linarith
  have hD : ∀ i, cgpMarkerDomain L i = 200 ∨ cgpMarkerDomain L i = 100 * Δ ∨
      cgpMarkerDomain L i = 1000000 * Δ := by
    rintro (j | j | j)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
  have hsmall' : ((Real.toNNReal Λ : NNReal) : ℝ) * (1000000 * Δ) ≤ 1 / 4 := by
    rw [Real.coe_toNNReal _ hΛ]
    exact hsmall
  obtain ⟨hs, hf, -⟩ := retained_marker_scale_binding (cgpGlobalMap L Z) ρ
    L.lipschitz_scale (cgpMarkerCentre L) (cgpMarkerDomain L) Δ hΔ hD hsmall'
    (fun i => hρ _) (fun i z => cgpMarkerCutoff L i z.1) (cgpMarker L Z)
    (cgpMarker_globalMap L Z hΔ0) (cgpMarkerCore L) (cgpMarkerCore_subset L hΔ)
    (fun i p hp => cgpMarkerCutoff_core L hΔ0 hσs hσs1 i hp) (cgpRetainedCloud L)
    (fun p hp => hp)
  refine ⟨hs, hf, fun sg hsg hsg1 p hp q hq => ?_⟩
  exact radius_control_of_retained_markers (P := cgpRetainedCloud L)
    (fun z => cgpGlobalMap L Z z.1) (fun z => ρ z.1) (cgpMarker L Z)
    (fun i => ρ (cgpMarkerCentre L i)) (fun i => hρ _) (lipschitzWith_cgpMarker L Z)
    (fun z => hf z.1 z.2) (fun i z hz => hs i z.1 hz) hsg hsg1 ⟨p, hp⟩ ⟨q, hq⟩

theorem retained_cloud_radius_comparison (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) (hΔ : 1 ≤ Δ) (hσs : 0 ≤ σs)
    (hσs1 : σs ≤ 1 / 100) (hΛ : 0 ≤ Λ) (hsmall : Λ * (1000000 * Δ) ≤ 1 / 4) {L' sg : ℝ}
    (hL' : 0 ≤ L') (hsg : 0 ≤ sg) (hLsg : L' * sg ≤ 1 / 5) :
    (∀ p ∈ cgpRetainedCloud L, ∀ q ∈ cgpRetainedCloud L,
      dist (cgpGlobalMap L Z p) (cgpGlobalMap L Z q) ≤ L' * max (sg * ρ p) (sg * ρ q) →
      (3 / 5 : ℝ) * ρ p ≤ ρ q ∧ ρ q ≤ (5 / 3 : ℝ) * ρ p) ∧
    (∀ select : BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²) → X,
      (∀ x ∈ cgpGlobalMap L Z '' cgpRetainedCloud L,
        select x ∈ cgpRetainedCloud L ∧ cgpGlobalMap L Z (select x) = x) →
      ∀ x ∈ cgpGlobalMap L Z '' cgpRetainedCloud L, ∀ y ∈ cgpGlobalMap L Z '' cgpRetainedCloud L,
        dist y x ≤ L' * max (sg * ρ (select y)) (sg * ρ (select x)) →
        sg * ρ (select x) / (5 / 3) ≤ sg * ρ (select y) ∧
          sg * ρ (select y) ≤ (5 / 3) * (sg * ρ (select x))) ∧
    (∀ p q : X, |ρ p - ρ q| ≤ dist (cgpGlobalMap L Z p) (cgpGlobalMap L Z q)) ∧
    (∀ p q : X, dist (cgpGlobalMap L Z p) (cgpGlobalMap L Z q) ≤ L' * max (sg * ρ p) (sg * ρ q) →
      (4 / 5 : ℝ) * ρ p ≤ ρ q ∧ ρ q ≤ (5 / 4 : ℝ) * ρ p) := by
  have hΔ0 : 0 < Δ := by linarith
  have hD : ∀ i, cgpMarkerDomain L i = 200 ∨ cgpMarkerDomain L i = 100 * Δ ∨
      cgpMarkerDomain L i = 1000000 * Δ := by
    rintro (j | j | j)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
  have hsmall' : ((Real.toNNReal Λ : NNReal) : ℝ) * (1000000 * Δ) ≤ 1 / 4 := by
    rw [Real.coe_toNNReal _ hΛ]
    exact hsmall
  obtain ⟨h1, h2⟩ := actualCloud_support_scale_all_preimages (cgpGlobalMap L Z) ρ
    L.lipschitz_scale (cgpMarkerCentre L) (cgpMarkerDomain L) Δ hΔ hD hsmall'
    (fun i => hρ _) (fun i z => cgpMarkerCutoff L i z.1) (cgpMarker L Z)
    (lipschitzWith_cgpMarker L Z) (cgpMarker_globalMap L Z hΔ0) (cgpMarkerCore L)
    (cgpMarkerCore_subset L hΔ) (fun i p hp => cgpMarkerCutoff_core L hΔ0 hσs hσs1 i hp)
    (cgpRetainedCloud L) (fun p hp => hp) hsg hL' hLsg
  have hscale : ∀ p q : X, |ρ p - ρ q| ≤ dist (cgpGlobalMap L Z p) (cgpGlobalMap L Z q) := by
    intro p q
    have h := (lipschitzWith_blockSnd (V := fun _ : GlobalBlockIndex L Z => ℝ²)
      (cgpScaleTag L Z)).dist_le_mul (cgpGlobalMap L Z p) (cgpGlobalMap L Z q)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, cgpGlobalMap_scale, cgpGlobalMap_scale] at h
    exact h
  refine ⟨h1, h2, hscale, fun p q hd => ?_⟩
  have hp := hρ p
  have hq := hρ q
  have hd' := (hscale p q).trans hd
  have hmax : max (sg * ρ p) (sg * ρ q) ≤ sg * max (ρ p) (ρ q) := by
    rw [mul_max_of_nonneg _ _ hsg]
  have hb : |ρ p - ρ q| ≤ L' * sg * max (ρ p) (ρ q) := by
    calc |ρ p - ρ q| ≤ L' * max (sg * ρ p) (sg * ρ q) := hd'
      _ ≤ L' * (sg * max (ρ p) (ρ q)) := mul_le_mul_of_nonneg_left hmax hL'
      _ = L' * sg * max (ρ p) (ρ q) := by ring
  have hb' : |ρ p - ρ q| ≤ max (ρ p) (ρ q) / 5 := by
    have := mul_le_mul_of_nonneg_right hLsg (le_max_of_le_left hp.le : 0 ≤ max (ρ p) (ρ q))
    linarith
  obtain ⟨hlo, hhi⟩ := abs_le.mp hb'
  rcases le_total (ρ p) (ρ q) with hpq | hqp
  · rw [max_eq_right hpq] at hlo hhi
    constructor <;> linarith
  · rw [max_eq_left hqp] at hlo hhi
    constructor <;> linarith

end DifferentialGeometry.Geometry.Collapse
