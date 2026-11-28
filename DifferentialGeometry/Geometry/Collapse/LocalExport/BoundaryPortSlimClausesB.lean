module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortGlobalBlockMapBridge
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortSlimMarkers
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortSlimModelFacts
public import DifferentialGeometry.Geometry.Metric.BlockMap
public import DifferentialGeometry.Geometry.Metric.L2Product

@[expose] public section

section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section SlimOn

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p}

theorem SlimCentreOn.Icc_subset_image_coord {β₁ Δ σs : ℝ} {K : ℕ} {j : X}
    (c : SlimCentreOn X g hmetric ρ hρ β₁ Δ σs K j) :
    Icc (-(905 * 10 ^ 3 * Δ)) (905 * 10 ^ 3 * Δ) ⊆ c.coord '' ball j (10 ^ 6 * Δ * ρ j) := by
  have hball : ∀ x, (ρ j)⁻¹ * dist x j < 10 ^ 6 * Δ → x ∈ ball j (10 ^ 6 * Δ * ρ j) := by
    intro x hx
    rw [inv_mul_lt_iff₀ (hρ j)] at hx
    rw [mem_ball]
    linarith
  intro t ht
  let P := c.zeroLevelChart
  let iZ := c.instZ
  let hMc : CompleteSpace X := ‹CompleteSpace X›
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let bR := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
  let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let kR : CompleteSpace X := (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
  obtain ⟨x, hx, hxt⟩ := P.surjective ht
  exact ⟨x, hball x hx, hxt⟩

end SlimOn

attribute [local instance] interiorCharted interiorManifold

theorem stageDomain_two (Δ : ℝ) : boundaryStageDomain Δ 2 = 950000 * Δ :=
  rfl

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundarySupply

variable (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
  θ W g δn n B oM)

theorem slimBlock_stageTwo (j : S.SlimIdx) (q : W.pieceInterior ⊤) :
    (actualSlots S).stageProj 2 (S.boundaryOriginalMap q.val) (Sum.inl (.inr (.inl j))) =
      WithLp.toLp 2 ((S.rho j.1 * (letI := inducedMetricSpace S.completion.metric
          letI := S.completion.complete
          S.family.slim.cutoff j.1 q)) • planeAxis (S.slimEta j.1 q),
        S.rho j.1 * (letI := inducedMetricSpace S.completion.metric
          letI := S.completion.complete
          S.family.slim.cutoff j.1 q)) := by
  rw [← S.slimVector_stageTwo j q, ← S.slimMarker_stageTwo j q]
  rfl

theorem slimEta_abs_le (j : S.SlimIdx) {q : W.pieceInterior ⊤}
    (hd : letI := inducedMetricSpace S.completion.metric; dist q j.1 < 1000000 * Δ * S.rho j.1)
    (hη : |S.slimEta j.1 q| ≤ 905 * 10 ^ 3 * Δ) :
    letI := inducedMetricSpace S.completion.metric
    dist q j.1 < 910000 * Δ * S.rho j.1 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  rw [S.slimEta_eq_coord] at hη
  have hd' : q ∈ ball j.1 (10 ^ 6 * Δ * S.rho j.1) := by
    rw [mem_ball]
    have h : (10 : ℝ) ^ 6 * Δ * S.rho j.1 = 1000000 * Δ * S.rho j.1 := by norm_num
    rw [h]
    exact hd
  have h := SlimCentreOn.dist_lt_of_abs_coord_le (S.family.slim.centre j.1 hj) hd' hη
  have he : 91 / 100 * (10 ^ 6 * Δ) * S.rho j.1 = 910000 * Δ * S.rho j.1 := by ring
  rw [he] at h
  exact h

theorem slim_preimage_mem_core (hΔ : 0 < Δ) (j : S.SlimIdx) {p q : W.pieceInterior ⊤}
    (hd : letI := inducedMetricSpace S.completion.metric; dist p j.1 < 1000000 * Δ * S.rho j.1)
    (hη : |S.slimEta j.1 p| ≤ 8 * (100000 * Δ))
    (hpq : (actualSlots S).stageProj 2 (S.boundaryOriginalMap q.val) =
      (actualSlots S).stageProj 2 (S.boundaryOriginalMap p.val)) :
    letI := inducedMetricSpace S.completion.metric
    ((dist q j.1 < 1000000 * Δ * S.rho j.1 ∧ |S.slimEta j.1 q| ≤ 8 * (100000 * Δ)) ∧
      dist q j.1 < boundaryStageDomain Δ 2 * S.rho j.1 ∧ S.slimEta j.1 q = S.slimEta j.1 p) ∧
      (letI := S.completion.complete; S.family.slim.cutoff j.1 q) = 1 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hrj := S.rho_pos j.1
  have hcp := S.slim_cutoff_eq_one j hd hη
  have hm := congrArg (S.slimMarker j) hpq
  rw [S.slimMarker_stageTwo j q, S.slimMarker_stageTwo j p, hcp, mul_one] at hm
  have hcq : S.family.slim.cutoff j.1 q = 1 := by
    have h := mul_left_cancel₀ hrj.ne' (hm.trans (mul_one _).symm)
    exact h
  have hv := congrArg (S.slimVector j) hpq
  rw [S.slimVector_stageTwo j q, S.slimVector_stageTwo j p, hcp, hcq, mul_one] at hv
  have hηq : S.slimEta j.1 q = S.slimEta j.1 p :=
    planeAxis_injective (smul_right_injective _ hrj.ne' hv)
  have hdq := S.slim_dist_le_of_cutoff_ne_zero j (q := q) (by rw [hcq]; exact one_ne_zero)
  have h1 : 910000 * Δ * S.rho j.1 < 950000 * Δ * S.rho j.1 := by
    nlinarith only [mul_pos hΔ hrj]
  have h2 : 950000 * Δ * S.rho j.1 < 1000000 * Δ * S.rho j.1 := by
    nlinarith only [mul_pos hΔ hrj]
  refine ⟨⟨⟨by linarith only [hdq, h1, h2], by rw [hηq]; exact hη⟩, ?_, hηq⟩, hcq⟩
  rw [stageDomain_two]
  linarith only [hdq, h1]

theorem slim_localization_of_projection_close (hΔ1 : 1 ≤ Δ) (j : S.SlimIdx) {p q : W.pieceInterior ⊤}
    (hd : letI := inducedMetricSpace S.completion.metric; dist p j.1 < 1000000 * Δ * S.rho j.1)
    (hη : |S.slimEta j.1 p| ≤ 7 * (100000 * Δ)) {R : ℝ} (hR : R < 1 / 100)
    (hpq : ‖augIntProjCLM ((actualSlots S).stageProj 2 (S.boundaryOriginalMap q.val) -
      (actualSlots S).stageProj 2 (S.boundaryOriginalMap p.val))‖ ≤ R * S.rho j.1) :
    letI := inducedMetricSpace S.completion.metric
    (dist q j.1 < 1000000 * Δ * S.rho j.1 ∧ |S.slimEta j.1 q| ≤ 8 * (100000 * Δ)) ∧
      dist q j.1 < boundaryStageDomain Δ 2 * S.rho j.1 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hΔ : 0 < Δ := by linarith only [hΔ1]
  have hrj := S.rho_pos j.1
  have hcp := S.slim_cutoff_eq_one j hd (by linarith only [hη, hΔ1])
  have hblk := norm_inl_sub_le_augIntProj
    ((actualSlots S).stageProj 2 (S.boundaryOriginalMap q.val))
    ((actualSlots S).stageProj 2 (S.boundaryOriginalMap p.val)) (.inr (.inl j))
  rw [S.slimBlock_stageTwo j q, S.slimBlock_stageTwo j p, hcp, ← dist_eq_norm,
    WithLp.prod_dist_smul hrj, one_smul] at hblk
  have hd1 : dist (WithLp.toLp 2 (S.family.slim.cutoff j.1 q • planeAxis (S.slimEta j.1 q),
      S.family.slim.cutoff j.1 q)) (WithLp.toLp 2 (planeAxis (S.slimEta j.1 p), (1 : ℝ))) <
        1 / 100 := by
    have h := hblk.trans hpq
    have h' : S.rho j.1 * dist (WithLp.toLp 2 (S.family.slim.cutoff j.1 q •
        planeAxis (S.slimEta j.1 q), S.family.slim.cutoff j.1 q))
        (WithLp.toLp 2 (planeAxis (S.slimEta j.1 p), (1 : ℝ))) < S.rho j.1 * (1 / 100) := by
      nlinarith only [h, hR, hrj]
    exact lt_of_mul_lt_mul_left h' hrj.le
  have hA : ‖planeAxis (S.slimEta j.1 p)‖ ≤ 7 * (100000 * Δ) := by
    rw [norm_planeAxis]; exact hη
  obtain ⟨hζ, hv⟩ := norm_coordinate_sub_lt_of_block_dist (by norm_num) (by norm_num) hA hd1
  rw [← map_sub, norm_planeAxis] at hv
  have hcq : S.family.slim.cutoff j.1 q ≠ 0 := by
    intro h
    rw [h] at hζ
    norm_num at hζ
  have hdq := S.slim_dist_le_of_cutoff_ne_zero j hcq
  have hηq : |S.slimEta j.1 q| ≤ 8 * (100000 * Δ) := by
    have h1 := abs_sub_abs_le_abs_sub (S.slimEta j.1 q) (S.slimEta j.1 p)
    have h2 : (1 + 7 * (100000 * Δ)) * (1 / 100) / (1 - 1 / 100) ≤ 100000 * Δ := by
      rw [div_le_iff₀ (by norm_num)]
      nlinarith only [hΔ1]
    linarith only [h1, h2, hv, hη]
  have h1 : 910000 * Δ * S.rho j.1 < 950000 * Δ * S.rho j.1 := by
    nlinarith only [mul_pos hΔ hrj]
  have h2 : 950000 * Δ * S.rho j.1 < 1000000 * Δ * S.rho j.1 := by
    nlinarith only [mul_pos hΔ hrj]
  refine ⟨⟨by linarith only [hdq, h1, h2], hηq⟩, ?_⟩
  rw [stageDomain_two]
  linarith only [hdq, h1]

theorem slim_coverage (hΔ1 : 1 ≤ Δ) (j : S.SlimIdx) {p : W.pieceInterior ⊤}
    (hη : |S.slimEta j.1 p| ≤ 7 * (100000 * Δ)) {u : ℝ}
    (hu : |u - S.slimEta j.1 p| ≤ 1 / 100) :
    letI := inducedMetricSpace S.completion.metric
    ∃ q : W.pieceInterior ⊤,
      (dist q j.1 < 1000000 * Δ * S.rho j.1 ∧ |S.slimEta j.1 q| ≤ 8 * (100000 * Δ)) ∧
      dist q j.1 < boundaryStageDomain Δ 2 * S.rho j.1 ∧ S.slimEta j.1 q = u ∧
      (actualSlots S).stageProj 2 (S.boundaryOriginalMap q.val) ∈
        (actualSlots S).stageCloudEnlarged 2 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hΔ : 0 < Δ := by linarith only [hΔ1]
  have hrj := S.rho_pos j.1
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  have hu8 : |u| ≤ 8 * (100000 * Δ) := by
    nlinarith only [abs_sub_abs_le_abs_sub u (S.slimEta j.1 p), hu, hη, hΔ1]
  have hmem : u ∈ Icc (-(905 * 10 ^ 3 * Δ)) (905 * 10 ^ 3 * Δ) := by
    rw [abs_le] at hu8
    constructor <;> nlinarith only [hu8.1, hu8.2, hΔ1]
  obtain ⟨q, hq, hqu⟩ := (S.family.slim.centre j.1 hj).Icc_subset_image_coord hmem
  have hqη : S.slimEta j.1 q = u := by rw [S.slimEta_eq_coord]; exact hqu
  have hqd : dist q j.1 < 1000000 * Δ * S.rho j.1 := by
    rw [mem_ball] at hq
    have h : (10 : ℝ) ^ 6 * Δ * S.rho j.1 = 1000000 * Δ * S.rho j.1 := by norm_num
    rw [h] at hq
    exact hq
  have hq91 := S.slimEta_abs_le j hqd (by rw [hqη]; linarith only [hu8, hΔ1])
  have hηq : |S.slimEta j.1 q| ≤ 8 * (100000 * Δ) := by rw [hqη]; exact hu8
  have h1 : 910000 * Δ * S.rho j.1 < 950000 * Δ * S.rho j.1 := by
    nlinarith only [mul_pos hΔ hrj]
  refine ⟨q, ⟨hqd, hηq⟩, ?_, hqη, S.stageProj_mem_stageCloudEnlarged_two j hqd hηq⟩
  rw [stageDomain_two]
  linarith only [hq91, h1]

end BoundarySupply

end DifferentialGeometry.Geometry.Collapse

end

end

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

section Generic

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem lt_of_le_support {d Δ r : ℝ} (hΔ : 0 < Δ) (hr : 0 < r) (h : d ≤ 910000 * Δ * r) :
    d < 1000000 * Δ * r := by
  nlinarith [mul_pos hΔ hr]

end Generic

section GenericModel

variable {τ : Type*} [Fintype τ]

theorem marker_fderiv_of_close {Φ : ℝ → BlockSpace (fun _ : τ => ℝ²)}
    (hΦ : Differentiable ℝ Φ) (t : τ) {y : BlockSpace (fun _ : τ => ℝ²)}
    {u η eg ra ri ℓ sg cc : ℝ} (hra : 0 < ra) (hri : 0 < ri) (heg0 : 0 ≤ eg) (heg : eg < 1 / 100)
    (hs : 99 / 100 ≤ ri / ra) (hη : |η| ≤ 351 / 49 * ℓ) (hℓ : 1 ≤ ℓ) (hTG : ‖ra⁻¹ • y - Φ u‖ < eg)
    (hy : y t = WithLp.toLp 2 ((ri * 1) • planeAxis η, ri * 1))
    (hmt : ∀ w, Φ w t = sgpBlockEmbed (sgpModelBlock ℓ (ri / ra) (sg * w + cc))) (v : ℝ) :
    ((fderiv ℝ Φ u v) t).snd = 0 := by
  have hnum := plateau_numbers hℓ (s := ri / ra) hs heg0 heg
  have hcl := embed_block_close t hTG hy (hmt u)
  have harg := scaledCutoffBlock_arg_norm_lt (div_pos hri hra) hnum.1
    (by rw [Real.norm_eq_abs]; exact hη) hcl hnum.2
  have hℓ0 : 0 < ℓ := by linarith
  have hev := scaledCutoffBlock_snd_eventuallyEq_const (s := ri / ra) (r := 8 * ℓ) (φ := sgpProfile ℓ)
    (fun z hz => sgpProfile_eq_one hℓ0 (by rwa [Real.norm_eq_abs] at hz))
    (u := fun w => sg * w + cc)
    ((continuous_const.mul continuous_id).add continuous_const).continuousAt harg
  have hloc : (fun w => (Φ w t).snd) =ᶠ[𝓝 u] fun _ => ri / ra := by
    filter_upwards [hev] with w hw
    rw [hmt w]
    exact hw
  exact blockMarkerCLM_fderiv_eq_zero t (hΦ u) hloc v

end GenericModel

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundarySupply

variable (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
  θ W g δn n B oM)

theorem slim_small_block (hΔ : 0 < Δ) (hΛ : 0 ≤ Λ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    ∀ (a : S.SlimIdx) (sgn c : W.pieceInterior ⊤ → ℝ)
      (Φ : ℝ → BlockSpace (fun _ : S.IntTag => ℝ²)),
      (∀ j w, Φ w (.inl j) = 0) → (∀ j w, Φ w (.inr (.inr (.inl j))) = 0) →
      (∀ j w, Φ w (.inr (.inl j)) = slimModelBlock S.family.toLocalChartFamilyWithEdgeFamilyOn a sgn c j w) →
      ∀ m : S.MarkerIdx, S.rho (S.markerCentre m) ≤ 99 / 100 * S.rho a.1 → ∀ u : ℝ,
        Φ u (S.markerTag m) = 0 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  intro a sgn c Φ hcirc hedge hslim m hm u
  rcases m with j | j | j
  · exact hcirc j u
  · change Φ u (.inr (.inl j)) = 0
    rw [hslim j u]
    exact sgpSlimModelBlock_eq_zero_of_small S.family.toLocalChartFamilyWithEdgeFamilyOn hΔ hΛ hΛΔ a sgn c j hm u
  · exact hedge j u

theorem slim_pp_point (hΔ1 : 1 ≤ Δ) (hΛ : 0 ≤ Λ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000)
    (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b) :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    ∀ (a : S.SlimIdx) (sgn c : W.pieceInterior ⊤ → ℝ)
      (Φ : ℝ → BlockSpace (fun _ : S.IntTag => ℝ²)),
      (∀ j w, Φ w (.inl j) = 0) → (∀ j w, Φ w (.inr (.inr (.inl j))) = 0) →
      (∀ j w, Φ w (.inr (.inl j)) = slimModelBlock S.family.toLocalChartFamilyWithEdgeFamilyOn a sgn c j w) →
      ∀ {p₀ q : W.pieceInterior ⊤},
      dist p₀ a.1 < 1000000 * Δ * S.rho a.1 → |S.slimEta a.1 p₀| ≤ 8 * (100000 * Δ) →
      (actualSlots S).stageProj 2 (S.boundaryOriginalMap q.val) =
        (actualSlots S).stageProj 2 (S.boundaryOriginalMap p₀.val) →
      ∀ m : S.MarkerIdx, S.rho (S.markerCentre m) < S.rho q / 5 → ∀ u v : ℝ,
        ((fderiv ℝ Φ u v) (S.markerTag m)).snd = 0 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  intro a sgn c Φ hcirc hedge hslim p₀ q hd hη hq m hm u v
  have hΔ : 0 < Δ := by linarith only [hΔ1]
  have hra := S.rho_pos a.1
  have hcp := S.slim_cutoff_eq_one a hd hη
  have hpos : 0 < S.slimMarker a
      ((actualSlots S).stageProj 2 (S.boundaryOriginalMap q.val)) := by
    rw [hq, S.slimMarker_stageTwo a p₀, hcp, mul_one]
    exact hra
  have hqa := (S.slim_marker_scale hΛ hΔ1 hΛΔ hV hβ1 hb a q hpos).2
  have hsmall : S.rho (S.markerCentre m) ≤ 99 / 100 * S.rho a.1 := by
    have h1 : S.rho q.val / 5 ≤ 99 / 100 * S.rho a.1 := by linarith only [hqa, hra]
    exact (hm.trans_le h1).le
  have h0 := S.slim_small_block hΔ hΛ hΛΔ a sgn c Φ hcirc hedge hslim m hsmall
  rw [BlockSpace.fderiv_eq_zero_of_eq_zero Φ _ h0 u v]
  rfl

theorem markerCLM_slim (j : S.SlimIdx) :
    S.markerCLM (.inr (.inl j)) = S.slimMarker j :=
  rfl

theorem markerTag_slim (j : S.SlimIdx) :
    S.markerTag (.inr (.inl j)) = .inr (.inl j) :=
  rfl

theorem interiorMapOn_slim_block (i : S.SlimIdx) {q : W.pieceInterior ⊤}
    (hq : (letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      S.family.slim.cutoff i.1 q) = 1) :
    blockRestrict (S.stageTags 2) (S.interiorMapOn q) (.inr (.inl i)) =
      WithLp.toLp 2 ((S.rho i.1 * 1) • planeAxis (S.slimEta i.1 q), S.rho i.1 * 1) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  rw [blockRestrict_apply, ite_eq_left (S.slimTag_mem_stageTags 2 i), ← hq,
    S.slimEta_eq_coord]
  rfl

theorem slim_full_marker_point (hΔ1 : 1 ≤ Δ) (hΛ : 0 ≤ Λ)
    (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b) {eg : ℝ}
    (heg0 : 0 ≤ eg) (heg : eg < 1 / 100) {εc σ' : ℝ} (hε : 0 < εc) (hσ : 0 ≤ σ')
    (hσε : σ' ≤ εc / 10000) :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    ∀ (i : S.SlimIdx) {p : W.pieceInterior ⊤}, dist p i.1 < 1000000 * Δ * S.rho i.1 →
      |S.slimEta i.1 p| ≤ 7 * (100000 * Δ) →
      ∀ (a : S.SlimIdx) (sgn c : W.pieceInterior ⊤ → ℝ)
        (Φ : ℝ → BlockSpace (fun _ : S.IntTag => ℝ²)), Differentiable ℝ Φ →
      (∀ w, Φ w (.inr (.inl i)) = slimModelBlock S.family.toLocalChartFamilyWithEdgeFamilyOn a sgn c i w) →
      ∀ {q ry rx : W.pieceInterior ⊤} {y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)},
      dist q a.1 < 1000000 * Δ * S.rho a.1 → |S.slimEta a.1 q| ≤ 7 * (100000 * Δ) →
      (actualSlots S).stageProj 2 (S.boundaryOriginalMap q.val) = y →
      (actualSlots S).stageProj 2 (S.boundaryOriginalMap ry.val) = y →
      (actualSlots S).stageProj 2 (S.boundaryOriginalMap rx.val) =
        (actualSlots S).stageProj 2 (S.boundaryOriginalMap p.val) →
      (closedBall y (80 * εc⁻¹ * (σ' * S.rho ry)) ∩
        ball ((actualSlots S).stageProj 2 (S.boundaryOriginalMap p.val))
          (8 * εc⁻¹ * (σ' * S.rho rx))).Nonempty →
      ‖(S.rho a.1)⁻¹ • blockRestrict (S.stageTags 2) (S.interiorMapOn q) -
          Φ (S.slimEta a.1 q)‖ < eg →
      S.markerCLM (.inr (.inl i)) y = S.rho i.1 ∧
        ∀ v : ℝ, ((fderiv ℝ Φ (S.slimEta a.1 q) v) (S.markerTag (.inr (.inl i)))).snd = 0 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  intro i p hpd hpη a sgn c Φ hΦd hslim q ry rx y hqd hqη hqy hry hrx hmeet hTG
  subst hqy
  have hΔ : 0 < Δ := by linarith
  have hri := S.rho_pos i.1
  have hra := S.rho_pos a.1
  have hℓ : (1 : ℝ) ≤ 100000 * Δ := by linarith only [hΔ1]
  have hcp := S.slim_cutoff_eq_one i hpd (by linarith only [hpη, hΔ])
  have hp8 := S.stageProj_mem_stageCloudEnlarged_two i hpd (by linarith only [hpη, hΔ])
  have hq8 := S.stageProj_mem_stageCloudEnlarged_two a hqd (by linarith only [hqη, hΔ])
  have hFD : dist ((actualSlots S).stageProj 2 (S.boundaryOriginalMap ry.val))
      ((actualSlots S).stageProj 2 (S.boundaryOriginalMap rx.val)) < S.rho i.1 / 50 :=
    contributor_dist_lt_fiftieth_of_full_marker
      (P := {z : W.pieceInterior ⊤ // (actualSlots S).stageProj 2
        (S.boundaryOriginalMap z.val) ∈ (actualSlots S).stageCloudEnlarged 2})
      (fun z => (actualSlots S).stageProj 2 (S.boundaryOriginalMap z.1.val))
      (fun z => S.rho z.1.val) (fun j : S.SlimIdx => S.slimMarker j)
      (fun j : S.SlimIdx => S.rho j.1) (fun j => S.rho_pos j.1)
      (fun j => S.lipschitzWith_slimMarker j) (fun z => S.slim_full_marker z.2)
      (fun j z h => S.slim_marker_scale hΛ hΔ1 hΛΔ hV hβ1 hb j z.1 h) hε hσ hσε
      ⟨rx, by rw [hrx]; exact hp8⟩ ⟨ry, by rw [hry]; exact hq8⟩ i
      (by
        change S.slimMarker i ((actualSlots S).stageProj 2
          (S.boundaryOriginalMap rx.val)) = S.rho i.1
        rw [hrx, S.slimMarker_stageTwo i p, hcp, mul_one])
      (by
        change (closedBall ((actualSlots S).stageProj 2
            (S.boundaryOriginalMap ry.val)) (80 * εc⁻¹ * (σ' * S.rho ry.val)) ∩
          ball ((actualSlots S).stageProj 2 (S.boundaryOriginalMap rx.val))
            (8 * εc⁻¹ * (σ' * S.rho rx.val))).Nonempty
        rw [hry, hrx]
        exact hmeet)
  rw [hry, hrx] at hFD
  have hxb : (actualSlots S).stageProj 2 (S.boundaryOriginalMap p.val)
      (Sum.inl (.inr (.inl i))) =
      WithLp.toLp 2 ((S.rho i.1 * 1) • planeAxis (S.slimEta i.1 p), S.rho i.1 * 1) := by
    rw [S.slimBlock_stageTwo i p, hcp]
  have hblk := BlockSpace.dist_lt_of_eq (S.slimBlock_stageTwo i q) hxb hFD
  have hfv := fv_of_block_dist hri hℓ (by rw [norm_planeAxis]; exact hpη) hblk
  have hζ := hfv.1
  have hv := hfv.2
  rw [norm_planeAxis] at hv
  have hcq0 : S.family.slim.cutoff i.1 q ≠ 0 := by
    intro h
    rw [h] at hζ
    norm_num at hζ
  have hdq := S.slim_dist_le_of_cutoff_ne_zero i hcq0
  have hqi : dist q i.1 < 1000000 * Δ * S.rho i.1 := lt_of_le_support hΔ hri hdq
  have hcq := S.slim_cutoff_eq_one i hqi (by linarith only [hv, hΔ])
  refine ⟨?_, fun v => ?_⟩
  · rw [S.markerCLM_slim i, S.slimMarker_stageTwo i q, hcq, mul_one]
  have hC : Λ * (1000000 * Δ) ≤ 1 / 200 := by linarith only [hΛΔ]
  have hratio := ratio_ge_of_common_point (ρ := fun x : W.pieceInterior ⊤ => S.rho x)
    S.family.lipschitz_scale hΛ hra hri hqd hqi hC hC
  have hs : 99 / 100 ≤ S.rho i.1 / S.rho a.1 := by rw [le_div_iff₀ hra]; exact hratio
  by_cases hia : i = a
  · have hc : ∀ w, (Φ w (.inr (.inl i))).snd = 1 := fun w => by
      rw [hslim w]
      unfold slimModelBlock
      rw [ite_eq_left hia]
      rfl
    exact BlockSpace.snd_fderiv_eq_zero_of_const Φ _ 1 hc _ v
  · by_cases hS : i.1 ∈ slimList (S.family.toLocalChartFamilyWithEdgeFamilyOn).slim a.1
    · have hmt : ∀ w, Φ w (.inr (.inl i)) = sgpBlockEmbed (sgpModelBlock (10 ^ 5 * Δ)
          (S.rho i.1 / S.rho a.1) (sgn i.1 * w + c i.1)) := fun w => by
        rw [hslim w]
        unfold slimModelBlock
        rw [ite_eq_right hia, ite_eq_left hS]
      exact marker_fderiv_of_close hΦd (.inr (.inl i)) hra hri heg0 heg hs
        (by linarith only [hv]) (by linarith only [hΔ1]) hTG (S.interiorMapOn_slim_block i hcq)
        hmt v
    · have hc : ∀ w, (Φ w (.inr (.inl i))).snd = 0 := fun w => by
        rw [hslim w]
        unfold slimModelBlock
        rw [ite_eq_right hia, ite_eq_right hS]
        rfl
      exact BlockSpace.snd_fderiv_eq_zero_of_const Φ _ 0 hc _ v

theorem stageTwo_inl_of_mem (q : W.pieceInterior ⊤) {t : S.IntTag}
    (ht : t ∈ S.stageTags 2) :
    (actualSlots S).stageProj 2 (S.boundaryOriginalMap q.val) (Sum.inl t) =
      S.interiorMapOn q t := by
  simp only [BoundaryInteriorSlots.stageProj, BoundaryInteriorSlots.stageTagsAug,
    blockRestrict_apply, Finset.inl_mem_disjSum, actualSlots_stageTags, ht, ite_true]
  exact S.boundaryOriginalMap_inl q t

theorem zeroBlockCLM_stageTwo (k : S.ZeroIdx) (q : W.pieceInterior ⊤) :
    S.zeroBlockCLM k ((actualSlots S).stageProj 2 (S.boundaryOriginalMap q.val)) =
      S.interiorMapOn q (S.zeroTag k) := by
  rw [BoundarySupplyCore.zeroBlockCLM, blockProjCLM_apply]
  exact S.stageTwo_inl_of_mem q (BoundarySupplyCore.mem_stageTags_two.mpr rfl)

theorem interiorMapOn_zero_eq_zero (hT : 0 < T) (he : e < 1 / 40) (k : S.ZeroIdx)
    {q : W.pieceInterior ⊤} (hρq : 20 * S.zeroRadius k / T < S.rho q.val) :
    S.interiorMapOn q (S.zeroTag k) = 0 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ := S.family.instMetricN
  let _ := S.family.instChartedN
  let _ := S.family.instMetricC
  have h := congrArg (fun F => F q (S.zeroTag k)) S.interiorMapOn_eq_cgpGlobalMap
  exact h.trans (globalBlockMap_zeroBlock_eq_zero_of_radius_div_lt_rho S.family.toLocalChartFamilyWithRankBoundOn.toLocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn hT he
    k hρq)

theorem not_sgpZeroMeets (hΛ : 0 ≤ Λ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) (hT : 0 < T)
    (he : e < 1 / 40) (a : S.SlimIdx) (k : S.ZeroIdx)
    (hρa : 80 / 3 * (S.zeroRadius k / T) < S.rho a.1) :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    letI := S.family.instMetricN
    letI := S.family.instChartedN
    letI := S.family.instMetricC
    ¬ zeroMeets S.family.zero (Δ := Δ) (ρ := fun x : W.pieceInterior ⊤ => S.rho x) a.1 k.1
      ((Set.Finite.mem_toFinset _).mp k.2) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ := S.family.instMetricN
  let _ := S.family.instChartedN
  let _ := S.family.instMetricC
  rintro ⟨z, hz, hza⟩
  have h1 := rho_le_zero_radius_ratio_of_cutoff_tsupport S.family.toLocalChartFamilyWithRankBoundOn.toLocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn hT he
    ((Set.Finite.mem_toFinset _).mp k.2) hz
  have hk : Λ * (95 / 100 * (1000000 * Δ)) ≤ 1 / 4 := by linarith only [hΛΔ]
  have h2 := (scale_mem_of_dist_lt (ρ := fun x : W.pieceInterior ⊤ => S.rho x)
    S.family.lipschitz_scale hΛ (S.rho_pos a.1) (mem_ball.mp hza) hk).1
  have h3 : 20 * S.zeroRadius k / T = 20 * (S.zeroRadius k / T) := by ring
  change S.rho z.val ≤ 20 * S.zeroRadius k / T at h1
  change 3 / 4 * S.rho a.1 ≤ S.rho z.val at h2
  linarith only [h1, h2, h3, hρa]

theorem slim_zero_block_point (hΔ1 : 1 ≤ Δ) (hΛ : 0 ≤ Λ)
    (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b)
    (hT : 1600 * (1000000 * Δ) ≤ T) (he : e < 1 / 40) {εc σ' : ℝ} (hε : 0 < εc)
    (hσε : σ' ≤ εc / 10000) :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    letI := S.family.instMetricN
    letI := S.family.instChartedN
    letI := S.family.instMetricC
    ∀ (k : S.ZeroIdx) {p : W.pieceInterior ⊤},
      (actualSlots S).stageProj 2 (S.boundaryOriginalMap p.val) ∈
        (actualSlots S).stageCloud 2 →
      200 * S.zeroRadius k / T < S.rho p →
      ∀ (a : S.SlimIdx) (zsgn zc : W.pieceInterior ⊤ → ℝ)
        (Φ : ℝ → BlockSpace (fun _ : S.IntTag => ℝ²)),
      (∀ w, Φ w (S.zeroTag k) =
        slimZeroModelBlock S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero a zsgn zc k w) →
      ∀ {q ry rx : W.pieceInterior ⊤} {y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)},
      dist q a.1 < 1000000 * Δ * S.rho a.1 → |S.slimEta a.1 q| ≤ 7 * (100000 * Δ) →
      (actualSlots S).stageProj 2 (S.boundaryOriginalMap q.val) = y →
      (actualSlots S).stageProj 2 (S.boundaryOriginalMap ry.val) = y →
      (actualSlots S).stageProj 2 (S.boundaryOriginalMap rx.val) =
        (actualSlots S).stageProj 2 (S.boundaryOriginalMap p.val) →
      (closedBall y (80 * εc⁻¹ * (σ' * S.rho ry)) ∩
        ball ((actualSlots S).stageProj 2 (S.boundaryOriginalMap p.val))
          (8 * εc⁻¹ * (σ' * S.rho rx))).Nonempty →
      S.zeroBlockCLM k y = 0 ∧
        ∀ v : ℝ, (fderiv ℝ Φ (S.slimEta a.1 q) v) (S.zeroTag k) = 0 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ := S.family.instMetricN
  let _ := S.family.instChartedN
  let _ := S.family.instMetricC
  intro k p hp hρp a zsgn zc Φ hzblk q ry rx y hqd hqη hqy hry hrx hmeet
  subst hqy
  have hΔ : 0 < Δ := by linarith only [hΔ1]
  have hT0 : 0 < T := by linarith only [hT, hΔ]
  have hR := (S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos
  have hRk : 0 < S.zeroRadius k := hR
  have hra := S.rho_pos a.1
  have hp8 : (actualSlots S).stageProj 2 (S.boundaryOriginalMap p.val) ∈
      (actualSlots S).stageCloudEnlarged 2 :=
    actualSlots_stageCloud_subset S hΔ.le 2 hp
  have hq8 := S.stageProj_mem_stageCloudEnlarged_two a hqd (by linarith only [hqη, hΔ])
  have hrx8 : (actualSlots S).stageProj 2 (S.boundaryOriginalMap rx.val) ∈
      (actualSlots S).stageCloudEnlarged 2 := by rw [hrx]; exact hp8
  have hry8 : (actualSlots S).stageProj 2 (S.boundaryOriginalMap ry.val) ∈
      (actualSlots S).stageCloudEnlarged 2 := by rw [hry]; exact hq8
  obtain ⟨z, hz1, hz2⟩ := hmeet
  have hεi : 0 < εc⁻¹ := inv_pos.mpr hε
  have hrxp := S.rho_pos rx.val
  have hryp := S.rho_pos ry.val
  have h1 := mem_closedBall.mp hz1
  have h2 := mem_ball.mp hz2
  have hσ : 0 < σ' := by
    by_contra hneg
    replace hneg := not_lt.mp hneg
    have h3 : σ' * S.rho rx.val ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg hrxp.le
    have h4 : 8 * εc⁻¹ * (σ' * S.rho rx.val) ≤ 0 := by
      have := mul_nonneg (by linarith only [hεi] : (0 : ℝ) ≤ 8 * εc⁻¹) (neg_nonneg.mpr h3)
      linarith only [this]
    linarith only [dist_nonneg (x := z) (y := (actualSlots S).stageProj 2
      (S.boundaryOriginalMap p.val)), h2, h4]
  have hd : dist ((actualSlots S).stageProj 2 (S.boundaryOriginalMap ry.val))
      ((actualSlots S).stageProj 2 (S.boundaryOriginalMap rx.val)) ≤
      88 * εc⁻¹ * max (σ' * S.rho ry.val) (σ' * S.rho rx.val) := by
    rw [hry, hrx]
    have h3 := dist_triangle_left ((actualSlots S).stageProj 2
      (S.boundaryOriginalMap q.val)) ((actualSlots S).stageProj 2
      (S.boundaryOriginalMap p.val)) z
    have hm1 : σ' * S.rho ry.val ≤ max (σ' * S.rho ry.val) (σ' * S.rho rx.val) := le_max_left _ _
    have hm2 : σ' * S.rho rx.val ≤ max (σ' * S.rho ry.val) (σ' * S.rho rx.val) := le_max_right _ _
    have h5 : 80 * εc⁻¹ * (σ' * S.rho ry.val) ≤
        80 * εc⁻¹ * max (σ' * S.rho ry.val) (σ' * S.rho rx.val) :=
      mul_le_mul_of_nonneg_left hm1 (by linarith only [hεi])
    have h6 : 8 * εc⁻¹ * (σ' * S.rho rx.val) ≤
        8 * εc⁻¹ * max (σ' * S.rho ry.val) (σ' * S.rho rx.val) :=
      mul_le_mul_of_nonneg_left hm2 (by linarith only [hεi])
    linarith only [h1, h2, h3, h5, h6]
  have hLs : 88 * εc⁻¹ * σ' ≤ 1 / 5 := by
    have h7 : εc⁻¹ * σ' ≤ 1 / 10000 := by
      rw [inv_mul_le_iff₀ hε]
      linarith only [hσε]
    linarith only [h7]
  have hm := (S.slim_scale_ratio hΛ hΔ1 hΛΔ hV hβ1 hb hσ.le (by positivity) hLs hrx8 hry8
    hd).1
  have hpr1 := (S.slim_scale_ratio hΛ hΔ1 hΛΔ hV hβ1 hb (σ := 0) (L' := 0) le_rfl le_rfl
    (by norm_num) hp8 hrx8 (by rw [hrx, dist_self]; simp)).1
  have hpr2 := (S.slim_scale_ratio hΛ hΔ1 hΛΔ hV hβ1 hb (σ := 0) (L' := 0) le_rfl le_rfl
    (by norm_num) hry8 hq8 (by rw [hry, dist_self]; simp)).1
  have hρq : 27 / 125 * S.rho p.val ≤ S.rho q.val := by
    have hrp := S.rho_pos p.val
    nlinarith only [hm, hpr1, hpr2, hrp, hrxp, hryp]
  have hρq20 : 20 * S.zeroRadius k / T < S.rho q.val := by
    have h8 : 20 * S.zeroRadius k / T < 27 / 125 * (200 * S.zeroRadius k / T) := by
      have := div_pos hRk hT0
      rw [mul_div_assoc, mul_div_assoc]
      nlinarith only [this]
    have h9 : 27 / 125 * (200 * S.zeroRadius k / T) < 27 / 125 * S.rho p.val :=
      mul_lt_mul_of_pos_left hρp (by norm_num)
    linarith only [h8, h9, hρq]
  refine ⟨?_, fun v => ?_⟩
  · rw [S.zeroBlockCLM_stageTwo k q]
    exact S.interiorMapOn_zero_eq_zero hT0 he k hρq20
  have hqa := (scale_mem_of_dist_lt (ρ := fun x : W.pieceInterior ⊤ => S.rho x)
    S.family.lipschitz_scale hΛ hra hqd (by linarith only [hΛΔ])).2
  change S.rho q.val ≤ 5 / 4 * S.rho a.1 at hqa
  have hρa : 80 / 3 * (S.zeroRadius k / T) < S.rho a.1 := by
    have h10 : 200 * S.zeroRadius k / T = 200 * (S.zeroRadius k / T) := by ring
    have h11 : 27 / 125 * (200 * S.zeroRadius k / T) < S.rho q.val :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_left hρp (by norm_num)) hρq
    linarith only [h11, hqa, h10, div_pos hRk hT0]
  have habs := S.not_sgpZeroMeets hΛ hΛΔ hT0 he a k hρa
  refine BlockSpace.fderiv_eq_zero_of_eq_zero Φ _ (fun w => ?_) _ v
  rw [hzblk w]
  unfold slimZeroModelBlock
  rw [ite_eq_right habs]

end BoundarySupply

end DifferentialGeometry.Geometry.Collapse
