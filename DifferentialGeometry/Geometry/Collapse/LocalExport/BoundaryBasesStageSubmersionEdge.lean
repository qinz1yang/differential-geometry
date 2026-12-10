module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortEdgeChartTests
public import DifferentialGeometry.Geometry.Collapse.Fibration.EdgeConstantComparison
public import DifferentialGeometry.Geometry.Metric.Approximation.EndpointProductLifts
public import DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottIsometryTransport
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesStageSubmersion
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeBufferSupply
public import DifferentialGeometry.Analysis.LinearAlgebra.Rank

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Analysis.Calculus.Cutoff
open DifferentialGeometry.Analysis
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold
open scoped ENNReal

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ¹" => EuclideanSpace ℝ (Fin 1)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

section EdgeLowerBBP

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p}
  {β : ℕ → ℝ} {Δ σc μ b s b' s' ε γc βc : ℝ} {U₁ U₂ : Set X}

theorem EdgeFamilyOn.lift (F : EdgeFamilyOn X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc U₁ U₂)
    {j : X} (hj : j ∈ F.centres) {x : X} {Rx t : ℝ} (hx : dist x j < Rx * ρ j)
    (ht : 0 ≤ t) (hroom : Rx + t + 2 * b ≤ b⁻¹) :
    ∃ y, |(ρ j)⁻¹ * dist x y - t| ≤ 3 * b ∧
      |edgeGraphCoordinate F j y - edgeGraphCoordinate F j x - t| < 2 * b ∧
        (ρ j)⁻¹ * dist y j < Rx + t + 4 * b := by
  have hrj := hρ j
  obtain ⟨Y, mY, q, f, hf⟩ := exists_kleinerLottApprox_edgeGraphCoordinate F hj
  obtain ⟨f', hf'⟩ := DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox.exists_finOne_split f
  have hxR : @dist X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hrj)).toDist x j < Rx := by
    rw [MetricSpace.rescale_dist, inv_mul_lt_iff₀ hrj]
    linarith
  have hξ : ‖(EuclideanSpace.single 0 1 : ℝ¹)‖ = 1 := by simp
  obtain ⟨y, -, h1, h2, h3⟩ := @DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox.exists_unit_product_lift X Y (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hrj)) mY 1 j q b
    f' x Rx t hxR _ hξ ht hroom
  rw [MetricSpace.rescale_dist] at h1 h3
  refine ⟨y, h1, ?_, h3⟩
  rw [hf' y, hf' x, hf y, hf x] at h2
  have he : EuclideanSpace.single (0 : Fin 1) (edgeGraphCoordinate F j y) -
      EuclideanSpace.single 0 (edgeGraphCoordinate F j x) - t • EuclideanSpace.single 0 (1 : ℝ) =
      EuclideanSpace.single 0 (edgeGraphCoordinate F j y - edgeGraphCoordinate F j x - t) := by
    ext k
    fin_cases k
    simp
  rw [he, PiLp.norm_single, Real.norm_eq_abs] at h2
  exact h2

theorem EdgeFamilyOn.unit_lower
    (F : EdgeFamilyOn X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc U₁ U₂)
    (hΔ : 1 ≤ Δ) (hb0 : 0 < b) (hb : b ≤ 1 / (1000 * Δ)) {j : X} (hj : j ∈ F.centres) {x : X}
    (hx : x ∈ ball j (100 * Δ * ρ j)) :
    ∃ v : TangentSpace 𝓘(ℝ, E3) x, (ρ j)⁻¹ ^ 2 * g.inner x v v = 1 ∧
      1 - (σc + b) ≤ mvfderiv 𝓘(ℝ, E3) (F.coord j) x v := by
  have hrj := hρ j
  have hb1 : b ≤ 1 / 1000 := by
    refine hb.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hΔ]
  have hbinv : 1000 * Δ ≤ b⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hb0]
    have : b ≤ (1000 * Δ)⁻¹ := by simpa [one_div] using hb
    exact this
  have hxj : dist x j < 100 * Δ * ρ j := mem_ball.mp hx
  obtain ⟨y, h1, h2, h3⟩ := F.lift hj (Rx := 100 * Δ) (t := 200 * Δ) hxj
    (by linarith only [hΔ]) (by linarith only [hbinv, hb1, hΔ])
  have hd1 : 200 * Δ - 3 * b ≤ (ρ j)⁻¹ * dist x y := by
    linarith only [(abs_le.mp h1).1]
  have hd2 : (ρ j)⁻¹ * dist x y ≤ 200 * Δ + 3 * b := by
    linarith only [(abs_le.mp h1).2]
  have hxy : 100 * Δ * ρ j < dist x y := by
    have h : 100 * Δ < (ρ j)⁻¹ * dist x y := by linarith only [hd1, hb1, hΔ]
    rwa [lt_inv_mul_iff₀ hrj, mul_comm] at h
  have hyj : y ∈ ball j (1000 * Δ * ρ j) := by
    rw [mem_ball]
    have h : (ρ j)⁻¹ * dist y j < 1000 * Δ := by linarith only [h3, hb1, hΔ]
    rwa [inv_mul_lt_iff₀ hrj, mul_comm] at h
  have hne : x ≠ y := fun h => by
    rw [h, dist_self] at hxy
    nlinarith only [hxy, mul_pos (by linarith only [hΔ] : (0 : ℝ) < Δ) hrj]
  obtain ⟨v, hv, hgeo⟩ := exists_unitTangent_geodesic_scaledMetric g hmetric hrj hne
  refine ⟨v, hv, ?_⟩
  have hT := F.test_at_scale hj hrj hx hyj hxy v hv hgeo
  rw [div_self hrj.ne', one_mul, one_mul] at hT
  have hDpos : 0 < (ρ j)⁻¹ * dist x y := by linarith only [hd1, hb1, hΔ]
  have hq : 1 / (200 * Δ + 3 * b) ≤ ((ρ j)⁻¹ * dist x y)⁻¹ := by
    rw [one_div]
    exact inv_anti₀ hDpos hd2
  have hT' : |mvfderiv 𝓘(ℝ, E3) (F.coord j) x v -
      ((ρ j)⁻¹ * dist x y)⁻¹ * (edgeGraphCoordinate F j y - edgeGraphCoordinate F j x)| < σc := by
    simpa only [div_eq_inv_mul] using hT
  exact long_test_scalar (by linarith only [hΔ]) hb0.le hb1 hq
    (by linarith only [hb0, (abs_lt.mp h2).1]) hT'

end EdgeLowerBBP


variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundarySupplyCore

variable (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
  ζ Λz W g δn n B oM)

def edgeKappa (j : S.EdgeIdx) :
    BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →L[ℝ] ℝ :=
  (S.rho j.1)⁻¹ • ((EuclideanSpace.proj (0 : Fin 2)).comp (S.edgeVector j))

theorem norm_edgeKappa_le (j : S.EdgeIdx) : ‖S.edgeKappa j‖ ≤ (S.rho j.1)⁻¹ := by
  have hr := S.rho_pos j.1
  unfold edgeKappa
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  have h1 : ‖(EuclideanSpace.proj (0 : Fin 2)).comp (S.edgeVector j)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
    rw [one_mul, ContinuousLinearMap.comp_apply]
    refine (PiLp.norm_apply_le (S.edgeVector j y) 0).trans ?_
    exact (S.edgeVector j).le_opNorm y |>.trans (by
      have h2 : ‖S.edgeVector j‖ ≤ 1 := norm_blockVectorCLM_le _
      nlinarith [norm_nonneg y])
  calc (S.rho j.1)⁻¹ * ‖(EuclideanSpace.proj (0 : Fin 2)).comp (S.edgeVector j)‖
      ≤ (S.rho j.1)⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hr).le
    _ = (S.rho j.1)⁻¹ := mul_one _

theorem edge_plateau_mem_nhds (j : S.EdgeIdx) {q : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace S.completion.metric;
      dist q j.1 < 100 * Δ * S.rho j.1)
    (hη : |S.edgeEta j.1 q| < 6 * Δ) (hh : S.edgeHeightRaw q < 6 * Δ) :
    letI := inducedMetricSpace S.completion.metric
    {q' : W.pieceInterior ⊤ | dist q' j.1 < 100 * Δ * S.rho j.1 ∧
      |S.edgeEta j.1 q'| < 6 * Δ ∧ S.edgeHeightRaw q' < 6 * Δ} ∈ 𝓝 q := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  have hball : ball j.1 (100 * Δ * S.rho j.1) ∈ 𝓝 q := isOpen_ball.mem_nhds hq
  have hcont : ContinuousAt (S.edgeEta j.1) q := by
    rw [S.edgeEta_fun_eq j]
    exact (S.family.edgeB.contMDiffOn_coord hj).continuousOn.continuousAt hball
  have hpre : S.edgeEta j.1 ⁻¹' {t | |t| < 6 * Δ} ∈ 𝓝 q :=
    hcont.preimage_mem_nhds ((isOpen_lt continuous_abs continuous_const).mem_nhds hη)
  have hρc : Continuous (fun q' : W.pieceInterior ⊤ => S.rho q'.val) :=
    S.scale_spec.1.continuous.comp continuous_subtype_val
  have hhc : ContinuousAt S.edgeHeightRaw q := by
    unfold edgeHeightRaw
    exact (S.family.edgeB.lipschitz_smoothing.continuous.continuousAt).div hρc.continuousAt
      (S.rho_pos q.val).ne'
  have hhpre : S.edgeHeightRaw ⁻¹' {t | t < 6 * Δ} ∈ 𝓝 q :=
    hhc.preimage_mem_nhds (isOpen_lt continuous_id continuous_const |>.mem_nhds hh)
  filter_upwards [hball, hpre, hhpre] with q' h1 h2 h3
  exact ⟨h1, h2, h3⟩

theorem edge_cutoff_eq_one (hΔ : 0 < Δ) (j : S.EdgeIdx) {q : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace S.completion.metric;
      dist q j.1 < 100 * Δ * S.rho j.1)
    (hη : |S.edgeEta j.1 q| < 6 * Δ) (hh : S.edgeHeightRaw q < 6 * Δ) :
    S.edgeCutoffW j q.val = 1 := by
  have hdom : q.val ∈ S.edgeDomW j := ⟨q, hq, rfl⟩
  have hη' : ‖S.edgeCoordW j q.val‖ < 8 * Δ := by
    rw [S.norm_edgeCoordW_val]
    linarith
  rw [S.edgeCutoffW_identity hΔ j q.val hdom hη', S.edgeHeightW_val]
  have h0 : cfsRamp edgeTransition 8 9 (S.edgeHeightRaw q / Δ) = 0 := by
    refine cfsRamp_eq_zero (fun y hy => edgeTransition_eq_zero hy) (by norm_num) ?_
    rw [div_le_iff₀ hΔ]
    linarith
  rw [h0, sub_zero]

theorem edgeKappa_boundaryOriginalMap_eventuallyEq (hΔ : 0 < Δ) (j : S.EdgeIdx)
    {q : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace S.completion.metric;
      dist q j.1 < 100 * Δ * S.rho j.1)
    (hη : |S.edgeEta j.1 q| < 6 * Δ) (hh : S.edgeHeightRaw q < 6 * Δ) :
    (fun q' : W.pieceInterior ⊤ => S.edgeKappa j (S.boundaryOriginalMap q'.val)) =ᶠ[𝓝 q]
      S.edgeEta j.1 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  filter_upwards [S.edge_plateau_mem_nhds j hq hη hh] with q' hq'
  have hcut := S.edge_cutoff_eq_one hΔ j hq'.1 hq'.2.1 hq'.2.2
  have hblk := (S.edgeBlock_boundaryOriginalMap j q'.val).1
  rw [hcut, mul_one, S.edgeCoordW_val] at hblk
  have hr := S.rho_pos j.1
  change (S.rho j.1)⁻¹ • (EuclideanSpace.proj (0 : Fin 2)) (S.edgeVector j
    (S.boundaryOriginalMap q'.val)) = _
  rw [hblk, map_smul, planeAxis_apply, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    S.edgeEta_eq_coord j q']
  have hp : (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ)
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 1 := by simp
  rw [hp]
  field_simp

theorem four_le_distanceToBoundary_of_edge_plateau (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ)
    (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100) (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (hV : 0 ≤ V)
    (hβ1 : 0 < β 1) (hb : 0 < b) (he : e ≤ 1 / 10) (j : S.EdgeIdx)
    {q : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace S.completion.metric;
      dist q j.1 < 100 * Δ * S.rho j.1)
    (hη : |S.edgeEta j.1 q| < 6 * Δ) (hh : S.edgeHeightRaw q < 6 * Δ) :
    ENNReal.ofReal 4 ≤ distanceToBoundary W g q.val := by
  have hne : (.inr (.inr (.inl j)) : S.IntTag) ≠ S.scaleTag := by
    simp [scaleTag]
  have hcut := S.edge_cutoff_eq_one hΔ j hq hη hh
  have hslot : S.boundaryOriginalMap q.val (Sum.inl (.inr (.inr (.inl j)))) =
      S.interiorMapOn q (.inr (.inr (.inl j))) := by
    change S.intSlotW (.inr (.inr (.inl j))) q.val = _
    simp only [intSlotW, hne, ↓reduceIte]
    exact Subtype.val_injective.extend_apply _ _ q
  have hmk := (S.edgeBlock_boundaryOriginalMap j q.val).2
  rw [hcut, mul_one] at hmk
  have hnz : S.interiorMapOn q (.inr (.inr (.inl j))) ≠ 0 := by
    intro h0
    have h1 : S.edgeMarker j (S.boundaryOriginalMap q.val) = 0 := by
      change (S.boundaryOriginalMap q.val (Sum.inl (.inr (.inr (.inl j))))).snd = 0
      rw [hslot, h0]
      rfl
    rw [hmk] at h1
    exact (S.rho_pos j.1).ne' h1
  exact (S.four_lt_distanceToBoundary_of_mem_tsupport_slot hΛ hΔ hμ hτ hΔΛ hV hβ1 hb he hne
    (subset_tsupport _ hnz)).le

theorem edge_unit_lower (hΔ1 : 1 ≤ Δ) (hb0 : 0 < b) (hb : b ≤ 1 / (1000 * Δ))
    (j : S.EdgeIdx) {q : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace S.completion.metric;
      dist q j.1 < 100 * Δ * S.rho j.1) :
    ∃ u : TangentSpace (𝓡 3) q, (S.rho j.1)⁻¹ ^ 2 * S.completion.metric.inner q u u = 1 ∧
      1 - (σc + b) ≤ mvfderiv (𝓡 3) (S.edgeEta j.1) q u := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  obtain ⟨u, hu1, hu2⟩ := S.family.edgeB.unit_lower hΔ1 hb0 hb hj (mem_ball.mpr hq)
  refine ⟨u, hu1, ?_⟩
  rw [S.edgeEta_fun_eq j]
  exact hu2

end BoundarySupplyCore

namespace BoundaryStageChainWithBounds

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem edge_plateau_mem_core (j : S.EdgeIdx) {q : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace S.completion.metric;
      dist q j.1 < 100 * Δ * S.rho j.1)
    (hη : |S.edgeEta j.1 q| < 6 * Δ) (hh : S.edgeHeightRaw q < 6 * Δ) (hΔ : 0 ≤ Δ) :
    q ∈ (actualSlots S).stageCore 1 := by
  rw [actualSlots_stageCore]
  refine Set.mem_biUnion (x := (.inr (.inr j) : S.MarkerIdx)) rfl ⟨hq, ?_, ?_⟩
  · linarith
  · linarith

theorem edge_plateau_cutoff (j : S.EdgeIdx) {q' : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace S.completion.metric;
      dist q' j.1 < 100 * Δ * S.rho j.1)
    (hη : |S.edgeEta j.1 q'| < 6 * Δ) (hh : S.edgeHeightRaw q' < 6 * Δ) :
    (actualSlots S).cutoff 1 (C.toChain.stage (1 : Fin 3).castSucc q'.val) = 1 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hj : j.1 ∈ S.family.edgeB.centres := (Set.Finite.mem_toFinset _).mp j.2
  have h := C.toChain.cutoff_bindings.2.1.2.2.1 q' ⟨j.1, hj, hq, hη, hh⟩
  have e1 : C.toChain.stage (1 : Fin 3).castSucc q'.val = C.toChain.g₁ q'.val := rfl
  exact (congrArg ((actualSlots S).cutoff 1)
    (e1.trans (C.toChain.g₁_apply_of_augmentedPlane q'.val))).trans h

include C in
theorem chain_c_zero_pos : 0 < c 0 := by
  have hN := C.toChain.numbers
  have h0 : 0 < 5 / 3 * Ξ 0 * Sg 0 := by
    have := (hN.1 0).1; have := (hN.1 0).2.1; positivity
  exact lt_trans h0 hN.2.1

theorem edge_stage_tube (j : S.EdgeIdx) {q : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace S.completion.metric;
      dist q j.1 < 100 * Δ * S.rho j.1)
    (hη : |S.edgeEta j.1 q| < 6 * Δ) (hh : S.edgeHeightRaw q < 6 * Δ) :
    (actualSlots S).stageProj 1 (C.toChain.stage (1 : Fin 3).castSucc q.val) ∈
      ball ((actualSlots S).stageProj 1 (S.boundaryOriginalMap q.val))
        (DP.stageRadius 1 (Sg 1)
          ((actualSlots S).stageProj 1 (S.boundaryOriginalMap q.val))) := by
  have hcore := edge_plateau_mem_core j hq hη hh C.std.2.1.le
  have hN := C.toChain.numbers
  have hyv : ‖C.toChain.stage (1 : Fin 3).castSucc q.val - S.boundaryOriginalMap q.val‖ ≤
      c 0 * S.rho q.val := (C.stage_error_lt 0 q.val).le
  exact C.stage_tube 1 hcore C.chain_c_zero_pos.le hN.2.2.2.2.2.1 hyv

theorem edgeKappa_stageProj (j : S.EdgeIdx)
    (y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    S.edgeKappa j ((actualSlots S).stageProj 1 y) = S.edgeKappa j y := by
  have ht : (.inr (.inr (.inl j)) : S.IntTag) ∈ S.stageTags 1 :=
    BoundarySupplyCore.mem_stageTags_one.mpr rfl
  unfold BoundarySupplyCore.edgeKappa
  simp only [smul_apply, ContinuousLinearMap.comp_apply]
  unfold BoundarySupplyCore.edgeVector
  rw [blockVector_stageProj S 1 ht]

include C in
theorem edgeKappa_mvfderiv_eq (j : S.EdgeIdx) {q : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace S.completion.metric;
      dist q j.1 < 100 * Δ * S.rho j.1)
    (hη : |S.edgeEta j.1 q| < 6 * Δ) (hh : S.edgeHeightRaw q < 6 * Δ)
    (u : TangentSpace (𝓡 3) q) :
    S.edgeKappa j (mvfderiv W.model S.boundaryOriginalMap q.val
        (mfderiv (𝓡 3) W.model Subtype.val q u)) =
      mvfderiv (𝓡 3) (S.edgeEta j.1) q u := by
  have hΔ := C.std.2.1
  have hFd : MDifferentiableAt W.model
      𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
      S.boundaryOriginalMap q.val :=
    ((C.stage_smooth 0) q.val).mdifferentiableAt (by simp)
  have hFv : MDifferentiableAt (𝓡 3)
      𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
      (fun q' : W.pieceInterior ⊤ => S.boundaryOriginalMap q'.val) q :=
    hFd.comp q (mdifferentiableAt_val W q)
  have f1 := mvfderiv_comp_val W _ q hFd u
  have f2 := DifferentialGeometry.Analysis.mvfderiv_clm_comp (S.edgeKappa j) hFv u
  have f3 := DifferentialGeometry.Analysis.mvfderiv_congr
    (S.edgeKappa_boundaryOriginalMap_eventuallyEq hΔ j hq hη hh) u
  exact (congrArg (S.edgeKappa j) f1).symm.trans (f2.symm.trans f3)

theorem edge_native_mvfderiv (j : S.EdgeIdx) {q : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace S.completion.metric;
      dist q j.1 < 100 * Δ * S.rho j.1)
    (hη : |S.edgeEta j.1 q| < 6 * Δ) (hh : S.edgeHeightRaw q < 6 * Δ)
    (u : TangentSpace (𝓡 3) q) :
    mvfderiv W.model (fun p => S.edgeKappa j (C.toChain.nativeStageMap 1 p)) q.val
        (mfderiv (𝓡 3) W.model Subtype.val q u) =
      S.edgeKappa j (fderiv ℝ (C.toChain.slot 1).map
          ((actualSlots S).stageProj 1
            (C.toChain.stage (1 : Fin 3).castSucc q.val))
        ((actualSlots S).stageProj 1
          (mvfderiv W.model (C.toChain.stage (1 : Fin 3).castSucc)
            q.val (mfderiv (𝓡 3) W.model Subtype.val q u)))) := by
  have hcore := edge_plateau_mem_core j hq hη hh C.std.2.1.le
  have hx : (actualSlots S).stageProj 1 (S.boundaryOriginalMap q.val) ∈
      (actualSlots S).stageCloud 1 := ⟨q, hcore, rfl⟩
  have hball := C.edge_stage_tube j hq hη hh
  have hda : DifferentiableAt ℝ (C.toChain.slot 1).map ((actualSlots S).stageProj 1
      (C.toChain.stage (1 : Fin 3).castSucc q.val)) :=
    ((C.toChain.slot 1).map_contDiffAt hx hball).differentiableAt (by simp)
  exact C.native_mvfderiv 1 (S.edgeKappa j) (edgeKappa_stageProj j)
    (S.edge_plateau_mem_nhds j hq hη hh)
    (fun q' hq' => C.edge_plateau_cutoff j hq'.1 hq'.2.1 hq'.2.2) hda u

include C in
theorem edge_budget {Hd : ℝ} (hHd : Hd < c 0) (q : W.Carrier) :
    Ξ 1 * (bder + Hd) + Hd + eg 1 < 1 / 512 := by
  have hN := C.toChain.numbers
  have hΞ1 := (hN.1 1).1
  have hbcut := C.bcut_nonneg q
  have hbder := C.bder_nonneg q
  have hc0 := C.chain_c_zero_pos
  have h1 : 0 ≤ (5 / 3 * Ξ 1 * Sg 1 + (1 + Ξ 1) * c 0) * bcut * (bder + c 0) := by
    have := (hN.1 1).2.1
    positivity
  have h2 : Ξ 1 * Hd ≤ Ξ 1 * c 0 := mul_le_mul_of_nonneg_left hHd.le hΞ1.le
  linarith [hN.2.2.2.2.2.2.2.1, hN.2.2.2.2.2.2.2.2.1]

theorem edge_deriv_close (j : S.EdgeIdx) {q : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace S.completion.metric;
      dist q j.1 < 100 * Δ * S.rho j.1)
    (hη : |S.edgeEta j.1 q| < 6 * Δ) (hh : S.edgeHeightRaw q < 6 * Δ)
    (v : TangentSpace W.model q.val) (hv : Real.sqrt (g.inner q.val v v) = S.rho j.1) :
    ‖S.edgeKappa j (fderiv ℝ (C.toChain.slot 1).map
          ((actualSlots S).stageProj 1 (C.toChain.stage (1 : Fin 3).castSucc q.val))
        ((actualSlots S).stageProj 1
          (mvfderiv W.model (C.toChain.stage (1 : Fin 3).castSucc) q.val v))) -
      S.edgeKappa j ((actualSlots S).stageProj 1
        (mvfderiv W.model S.boundaryOriginalMap q.val v))‖ ≤ 1 / 512 := by
  have hcore := edge_plateau_mem_core j hq hη hh C.std.2.1.le
  have hball := C.edge_stage_tube j hq hη hh
  obtain ⟨Hd, hHd, hHdb⟩ := C.stage_derivative_lt 0
  have hH : ∀ w : TangentSpace W.model q.val,
      ‖mvfderiv W.model (C.toChain.stage (1 : Fin 3).castSucc) q.val w -
        mvfderiv W.model S.boundaryOriginalMap q.val w‖ ≤ Hd * Real.sqrt (g.inner q.val w w) :=
    fun w => hHdb q.val w
  have hcl := C.stage_deriv_close 1 (S.edgeKappa j) (S.norm_edgeKappa_le j) hcore
    hball hH v
  have hbud := C.edge_budget hHd q.val
  have hr := S.rho_pos j.1
  have hcl' : (S.rho j.1)⁻¹ * ((Ξ 1 * (bder + Hd) + Hd + eg 1) *
      Real.sqrt (g.inner q.val v v)) = Ξ 1 * (bder + Hd) + Hd + eg 1 := by
    rw [hv]
    field_simp
  exact (hcl.trans (le_of_eq hcl')).trans hbud.le

include C in
theorem edge_unit_norm (j : S.EdgeIdx) {q : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace S.completion.metric;
      dist q j.1 < 100 * Δ * S.rho j.1)
    (hη : |S.edgeEta j.1 q| < 6 * Δ) (hh : S.edgeHeightRaw q < 6 * Δ)
    (u : TangentSpace (𝓡 3) q)
    (hu : (S.rho j.1)⁻¹ ^ 2 * S.completion.metric.inner q u u = 1) :
    Real.sqrt (g.inner q.val (mfderiv (𝓡 3) W.model Subtype.val q u)
      (mfderiv (𝓡 3) W.model Subtype.val q u)) = S.rho j.1 := by
  obtain ⟨hΛ, hΔ, hμ, hτ, hΔΛ, hV, hβ1, hb, he, -⟩ := C.std
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hD4 := S.four_le_distanceToBoundary_of_edge_plateau hΛ hΔ hμ hτ hΔΛ hV hβ1 hb he j
    hq hη hh
  have heq : ∀ y : W.pieceInterior ⊤, ENNReal.ofReal 4 ≤ distanceToBoundary W g y →
      S.completion.metric.inner y = (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner y := fun y hy =>
    S.completion.inner_eq_on_agree y (S.completion.far_subset_agree hy)
  have hr := S.rho_pos j.1
  have hgv := inner_mfderiv_val W g S.completion.metric heq q hD4 u u
  have hI : S.completion.metric.inner q u u = S.rho j.1 ^ 2 := by
    field_simp at hu
    linarith
  rw [hgv, hI, Real.sqrt_sq hr.le]

theorem stage_submersion_edge (hσ : σc ≤ 1 / 4) (hb' : b ≤ 1 / (1000 * Δ))
    (j : S.EdgeIdx) {q : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace S.completion.metric;
      dist q j.1 < 100 * Δ * S.rho j.1)
    (hη : |S.edgeEta j.1 q| < 6 * Δ) (hh : S.edgeHeightRaw q < 6 * Δ) :
    Surjective (mfderiv W.model 𝓘(ℝ, ℝ)
      (fun p => S.edgeKappa j (C.toChain.nativeStageMap 1 p)) q.val) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hΔ1 : 1 ≤ Δ := C.std.2.2.2.2.2.2.2.2.2.1
  have hb0 : 0 < b := C.std.2.2.2.2.2.2.2.1
  have hb1 : b ≤ 1 / 1000 := by
    refine hb'.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨u, hu1, hu2⟩ := S.edge_unit_lower hΔ1 hb0 hb' j hq
  have hsq := C.edge_unit_norm j hq hη hh u hu1
  have hcl := C.edge_deriv_close j hq hη hh (mfderiv (𝓡 3) W.model Subtype.val q u) hsq
  have hmain : S.edgeKappa j ((actualSlots S).stageProj 1
      (mvfderiv W.model S.boundaryOriginalMap q.val (mfderiv (𝓡 3) W.model Subtype.val q u))) =
      mvfderiv (𝓡 3) (S.edgeEta j.1) q u :=
    (edgeKappa_stageProj j _).trans (C.edgeKappa_mvfderiv_eq j hq hη hh u)
  have hval := C.edge_native_mvfderiv j hq hη hh u
  refine surjective_of_apply_ne_zero ((mvfderiv W.model
    (fun p => S.edgeKappa j (C.toChain.nativeStageMap 1 p)) q.val :
      TangentSpace W.model q.val →L[ℝ] ℝ) : TangentSpace W.model q.val →ₗ[ℝ] ℝ)
    (v := mfderiv (𝓡 3) W.model Subtype.val q u) ?_
  change mvfderiv W.model (fun p => S.edgeKappa j (C.toChain.nativeStageMap 1 p)) q.val
    (mfderiv (𝓡 3) W.model Subtype.val q u) ≠ 0
  rw [hval]
  rw [hmain] at hcl
  rw [Real.norm_eq_abs, abs_le] at hcl
  intro h0
  rw [h0] at hcl
  linarith [hcl.1]

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
