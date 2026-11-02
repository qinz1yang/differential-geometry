import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryChainBasesSplit
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesStageSubmersion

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

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

namespace LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn

theorem dist_lt_of_norm_coord_le {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompleteSpace X] [SigmaCompactSpace X]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ} {vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
    (L : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
      vs ζ Λz U₁ U₂ Ue₁ Ue₂)
    {j : X} (hj : j ∈ L.circle.centres) {x : X} (hx : dist x j < 200 * ρ j)
    (h8 : let c := L.circle.chart j hj
      letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
      ‖c.coord x‖ ≤ 8) :
    dist x j < 10 * ρ j := by
  have hres := L.circle_residual j hj
  have hx' : (ρ j)⁻¹ * dist x j < 200 := inv_mul_dist_lt_of_mem_ball (hρ j) hx
  have h10 : (ρ j)⁻¹ * dist x j < 10 := hres x hx' h8
  have h := (inv_mul_lt_iff₀ (hρ j)).mp h10
  linarith

end LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

theorem scaleBlend_hasFDerivAt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ℓ : H →L[ℝ] ℝ) (a : H → H) (ψ : H → ℝ) {y : H} (ha : DifferentiableAt ℝ a y)
    (hψ : DifferentiableAt ℝ ψ y) :
    DifferentiableAt ℝ (fun z => ℓ z + ψ z * (ℓ (a z) - ℓ z)) y ∧
      ∀ w, fderiv ℝ (fun z => ℓ z + ψ z * (ℓ (a z) - ℓ z)) y w =
        (1 - ψ y) * ℓ w + ψ y * ℓ (fderiv ℝ a y w) + fderiv ℝ ψ y w * (ℓ (a y) - ℓ y) := by
  have h1 : HasFDerivAt (fun z => ℓ (a z)) (ℓ.comp (fderiv ℝ a y)) y :=
    ℓ.hasFDerivAt.comp y ha.hasFDerivAt
  have h2 : HasFDerivAt (fun z => ℓ (a z) - ℓ z) (ℓ.comp (fderiv ℝ a y) - ℓ) y :=
    h1.sub ℓ.hasFDerivAt
  have h4 : HasFDerivAt (fun z => ℓ z + ψ z * (ℓ (a z) - ℓ z))
      (ℓ + (ψ y • (ℓ.comp (fderiv ℝ a y) - ℓ) + (ℓ (a y) - ℓ y) • fderiv ℝ ψ y)) y :=
    ℓ.hasFDerivAt.add (hψ.hasFDerivAt.mul h2)
  refine ⟨h4.differentiableAt, fun w => ?_⟩
  rw [h4.fderiv]
  simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    smul_eq_mul]
  ring

theorem scaleBlend_deriv_le {ψy Lw La Dψ dℓ Aw M N bψ β₀ : ℝ}
    (hψ : ψy ∈ Icc (0 : ℝ) 1) (hLw : |Lw| ≤ Aw) (hLa : |La| ≤ M * N)
    (hDψ : |Dψ| ≤ bψ * N) (hdℓ : |dℓ| ≤ β₀) :
    |(1 - ψy) * Lw + ψy * La + Dψ * dℓ| ≤ Aw + M * N + bψ * N * β₀ := by
  obtain ⟨h0, h1⟩ := hψ
  have hA := (abs_nonneg Lw).trans hLw
  have hM := (abs_nonneg La).trans hLa
  have e1 : |(1 - ψy) * Lw| ≤ Aw := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
    nlinarith [abs_nonneg Lw]
  have e2 : |ψy * La| ≤ M * N := by
    rw [abs_mul, abs_of_nonneg h0]
    nlinarith [abs_nonneg La]
  have e3 : |Dψ * dℓ| ≤ bψ * N * β₀ := by
    rw [abs_mul]
    exact mul_le_mul hDψ hdℓ (abs_nonneg _) ((abs_nonneg _).trans hDψ)
  calc _ ≤ |(1 - ψy) * Lw + ψy * La| + |Dψ * dℓ| := abs_add_le _ _
    _ ≤ |(1 - ψy) * Lw| + |ψy * La| + |Dψ * dℓ| := by gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith

theorem scaleMarker_adjust_zero {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε
    γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g δn n B oM}
    (a : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →
      BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
    (z : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    S.scaleMarker ((actualSlots S).adjust 0 a z) =
      S.scaleMarker z + (actualSlots S).cutoff 0 z *
        (S.scaleMarker (a z) - S.scaleMarker z) := by
  have hP : ∀ u, ((actualSlots S).stageQ 0).starProjection u = u := fun u =>
    (DFunLike.congr_fun (stageQ_starProjection (Φ := actualSlots S) 0) u).trans
      (stageProj_zero S u)
  simp only [BoundaryInteriorSlots.adjust, adjustmentMap_apply, hP, map_add, map_smul,
    map_sub, smul_eq_mul]

namespace BoundarySupplyCore

variable (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
  ζ Λz W g δn n B oM)

theorem rho_sub_le_circle (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ) (hV : 0 ≤ V) (hβ1 : 0 < β 1)
    (hb : 0 < b) (j : S.CircleIdx) (q : W.pieceInterior ⊤)
    (hq : letI := inducedMetricSpace S.completion.metric; dist q j.1 < 200 * S.rho j.1) :
    |S.rho q.val - S.rho j.1.val| ≤
      Λ * (letI := inducedMetricSpace S.completion.metric; dist q j.1) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  have hj1 : ENNReal.ofReal 10 < distanceToBoundary W g j.1 :=
    (S.family.circle.centres_subset hj).1
  have htr := (S.transport_spec.2.1 j.1 hj1).2
  have hK0 := baseConstant_le_augmentedConstant hΔ hV hβ1 hb
  have hrj := S.rho_pos j.1
  have hqK : q ∈ ball j.1 ((2010000 + 2000000 * Δ + 400 * V + (β 1)⁻¹ + b⁻¹) * S.rho j.1) :=
    _root_.Metric.ball_subset_ball (by nlinarith) (mem_ball.mpr hq)
  have hjK : j.1 ∈ ball j.1 ((2010000 + 2000000 * Δ + 400 * V + (β 1)⁻¹ + b⁻¹) * S.rho j.1) :=
    mem_ball_self (mul_pos (by nlinarith) hrj)
  have hdist : riemannianEDistOf g q.val j.1.val = edist q j.1 := htr q hqK j.1 hjK
  have hlip := S.scale_spec.2.1 q.val j.1.val
  have h1 : ENNReal.ofReal |S.rho q.val - S.rho j.1.val| ≤ ENNReal.ofReal (Λ * dist q j.1) := by
    refine hlip.trans ?_
    rw [hdist, ENNReal.ofReal_mul hΛ, edist_dist]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hΛ dist_nonneg)).mp h1

theorem circle_dist_lt_ten (j : S.CircleIdx) (q : W.pieceInterior ⊤)
    (hq : letI := inducedMetricSpace S.completion.metric; dist q j.1 < 200 * S.rho j.1)
    (h8 : ‖S.circleCoordW j q.val‖ ≤ 8) :
    letI := inducedMetricSpace S.completion.metric; dist q j.1 < 10 * S.rho j.1 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  rw [S.circleCoordW_val] at h8
  simp only [CircleFamilyOn.coord, hj, ↓reduceDIte] at h8
  exact S.family.toLocalChartFamilyWithRankBoundOn.toLocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn.dist_lt_of_norm_coord_le hj hq h8

theorem norm_circleVector_le (j : S.CircleIdx)
    (z : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    ‖S.circleVector j z‖ ≤ ‖z‖ := by
  simp only [circleVector, blockVectorCLM_apply]
  exact (WithLp.norm_fst_le (x := z _)).trans (PiLp.norm_apply_le z _)

end BoundarySupplyCore

theorem dist_le_of_window {H : Type*} [MetricSpace H] {i x : H} {ri rx Ξ₀ : ℝ}
    (hwin : (closedBall i (80 * Ξ₀⁻¹ * ri) ∩ ball x (8 * Ξ₀⁻¹ * rx)).Nonempty) :
    dist i x ≤ 80 * Ξ₀⁻¹ * ri + 8 * Ξ₀⁻¹ * rx := by
  obtain ⟨z, hz1, hz2⟩ := hwin
  have h1 : dist z i ≤ 80 * Ξ₀⁻¹ * ri := hz1
  have h2 : dist z x < 8 * Ξ₀⁻¹ * rx := hz2
  have h3 := dist_triangle i z x
  rw [dist_comm i z] at h3
  linarith

theorem window_arith {Ξ₀ sg ri rx ρi ρq R : ℝ} (hΞ : 0 < Ξ₀) (hsg : 0 ≤ sg)
    (hsgΞ : sg ≤ Ξ₀ / 10000) (hri : ri ≤ 5 / 3 * (sg * ρi)) (hrx : rx ≤ 5 / 3 * (sg * ρq))
    (hρi : ρi ≤ 5 / 4 * R) (hρq : ρq ≤ 5 / 4 * R) (hρi0 : 0 ≤ ρi) (hρq0 : 0 ≤ ρq) :
    80 * Ξ₀⁻¹ * ri + 8 * Ξ₀⁻¹ * rx ≤ R / 50 := by
  have ht : Ξ₀⁻¹ * sg ≤ 1 / 10000 := by
    rw [inv_mul_le_iff₀ hΞ]
    linarith
  have ht0 : 0 ≤ Ξ₀⁻¹ * sg := mul_nonneg (inv_nonneg.mpr hΞ.le) hsg
  have hi0 : 0 ≤ Ξ₀⁻¹ := inv_nonneg.mpr hΞ.le
  have e1 : 80 * Ξ₀⁻¹ * ri ≤ 80 * (5 / 3) * (Ξ₀⁻¹ * sg) * ρi := by
    have := mul_le_mul_of_nonneg_left hri (mul_nonneg (by norm_num : (0 : ℝ) ≤ 80) hi0)
    linarith
  have e2 : 8 * Ξ₀⁻¹ * rx ≤ 8 * (5 / 3) * (Ξ₀⁻¹ * sg) * ρq := by
    have := mul_le_mul_of_nonneg_left hrx (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hi0)
    linarith
  have e3 : (Ξ₀⁻¹ * sg) * ρi ≤ 1 / 10000 * (5 / 4 * R) :=
    mul_le_mul ht hρi hρi0 (by norm_num)
  have e4 : (Ξ₀⁻¹ * sg) * ρq ≤ 1 / 10000 * (5 / 4 * R) :=
    mul_le_mul ht hρq hρq0 (by norm_num)
  nlinarith

namespace BoundarySupplyCore

variable (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
  ζ Λz W g δn n B oM)

theorem circle_coord_close (j : S.CircleIdx) {q' q : W.Carrier}
    (h' : S.circleCutoffW j q' = 1) (h : S.circleCutoffW j q = 1) :
    S.rho j.1 * ‖S.circleCoordW j q' - S.circleCoordW j q‖ ≤
      ‖S.boundaryOriginalMap q' - S.boundaryOriginalMap q‖ := by
  have e' := (S.circleBlock_boundaryOriginalMap j q').1
  have e := (S.circleBlock_boundaryOriginalMap j q).1
  rw [h', mul_one] at e'
  rw [h, mul_one] at e
  have hsub : S.circleVector j (S.boundaryOriginalMap q' - S.boundaryOriginalMap q) =
      S.rho j.1 • (S.circleCoordW j q' - S.circleCoordW j q) := by
    rw [map_sub, e', e, smul_sub]
  have hn := S.norm_circleVector_le j (S.boundaryOriginalMap q' - S.boundaryOriginalMap q)
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (S.rho_pos j.1.val)] at hn
  exact hn

theorem circle_dist_lt_of_cutoff_pos (j : S.CircleIdx) (q : W.pieceInterior ⊤)
    (hpos : 0 < S.circleCutoffW j q.val) :
    letI := inducedMetricSpace S.completion.metric; dist q j.1 < 200 * S.rho j.1 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  rw [S.circleCutoffW_val] at hpos
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  exact mem_ball.mp (S.family.circle.tsupport_subset_ball j.1 hj (subset_tsupport _ hpos.ne'))

end BoundarySupplyCore

section Contributor

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}

theorem circle_cutoff_one_of_window
    (DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg) {Ξ₀ : ℝ} (hΞ : 0 < Ξ₀)
    (hsg : 0 ≤ Sg 0) (hsgΞ : Sg 0 ≤ Ξ₀ / 10000) (j : S.CircleIdx) (q : W.pieceInterior ⊤)
    (hq7 : q ∈ S.markerCore7 (.inl j))
    {i : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)}
    (hi : i ∈ (actualSlots S).stageCloud 0)
    (hwin : (closedBall i (80 * Ξ₀⁻¹ * DP.stageRadius 0 (Sg 0) i) ∩
      ball ((actualSlots S).stageProj 0 (S.boundaryOriginalMap q.val))
        (8 * Ξ₀⁻¹ * DP.stageRadius 0 (Sg 0)
          ((actualSlots S).stageProj 0 (S.boundaryOriginalMap q.val)))).Nonempty)
    (qi : W.pieceInterior ⊤)
    (hqi : (actualSlots S).stageProj 0 (S.boundaryOriginalMap qi.val) = i) :
    S.circleCutoffW j qi.val = 1 := by
  have h := (DP.circle_spec.full_marker Ξ₀ (Sg 0) hΞ hsg hsgΞ (Classical.arbitrary _) (.inl j) rfl
    q hq7 i hi hwin).1
  rw [← hqi, stageProj_zero S, S.markerCLM_boundaryOriginalMap] at h
  have hR := S.rho_pos (S.markerCentre (.inl j))
  have h2 : S.rho (S.markerCentre (.inl j)) * S.markerCutoffW (.inl j) qi.val =
      S.rho (S.markerCentre (.inl j)) * 1 := by rw [h, mul_one]
  exact mul_left_cancel₀ hR.ne' h2

private theorem contributor_cancel_radius_BAUGD (R x : ℝ) (hR : 0 < R)
    (hx : R * x ≤ R / 50) : x ≤ 1 / 50 := by
  have hx' : R * x ≤ R * (1 / 50) := by
    simpa only [div_eq_mul_inv, one_mul] using hx
  exact le_of_mul_le_mul_left hx' hR

private theorem contributor_norm_bound_BAUGD {H : Type} [NormedAddCommGroup H] (a b : H)
    (hab : ‖a - b‖ ≤ (1 / 50 : ℝ)) (hb : ‖b‖ ≤ (13 / 2 : ℝ)) : ‖a‖ ≤ (8 : ℝ) := by
  have htri := norm_le_insert' a b
  linarith only [htri, hab, hb]

private theorem contributor_scale_bound_BAUGD (a b R d di dq L : ℝ) (hL : 0 ≤ L)
    (hR : 3 / 4 * R ≤ b) (hab : |a - b| ≤ L * d) (htri : d ≤ di + dq)
    (hdi : di ≤ 10 * R) (hdq : dq ≤ 10 * R) : |a - b| ≤ 80 / 3 * L * b := by
  have hscale : L * (20 * R) ≤ 80 / 3 * L * b := by
    calc
      _ = (80 / 3) * (L * (3 / 4 * R)) := by ring
      _ ≤ (80 / 3) * (L * b) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR hL) (by norm_num)
      _ = _ := by ring
  calc
    _ ≤ L * d := hab
    _ ≤ L * (di + dq) := mul_le_mul_of_nonneg_left htri hL
    _ ≤ L * (10 * R + 10 * R) := mul_le_mul_of_nonneg_left (add_le_add hdi hdq) hL
    _ = L * (20 * R) := by ring
    _ ≤ _ := hscale

private theorem contributor_rho_pair_bound_BAUGD (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ)
    (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b) (j : S.CircleIdx)
    (p q : W.pieceInterior ⊤)
    (hp : letI := inducedMetricSpace S.completion.metric; dist p j.1 < 200 * S.rho j.1)
    (hq : letI := inducedMetricSpace S.completion.metric; dist q j.1 < 200 * S.rho j.1) :
    |S.rho p.val - S.rho q.val| ≤
      Λ * (letI := inducedMetricSpace S.completion.metric; dist p q) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  have hj1 : ENNReal.ofReal 10 < distanceToBoundary W g j.1 :=
    (S.family.circle.centres_subset hj).1
  have htr := (S.transport_spec.2.1 j.1 hj1).2
  have hrj := S.rho_pos j.1
  have hC : (200 : ℝ) ≤ 2010000 + 2000000 * Δ + 400 * V + (β 1)⁻¹ + b⁻¹ := by
    have hβinv : 0 ≤ (β 1)⁻¹ := inv_nonneg.mpr hβ1.le
    have hbinv : 0 ≤ b⁻¹ := inv_nonneg.mpr hb.le
    linarith only [hΔ, hV, hβinv, hbinv]
  have hrad := mul_le_mul_of_nonneg_right hC hrj.le
  have hpK : p ∈ ball j.1 ((2010000 + 2000000 * Δ + 400 * V + (β 1)⁻¹ + b⁻¹) * S.rho j.1) :=
    _root_.Metric.ball_subset_ball hrad (mem_ball.mpr hp)
  have hqK : q ∈ ball j.1 ((2010000 + 2000000 * Δ + 400 * V + (β 1)⁻¹ + b⁻¹) * S.rho j.1) :=
    _root_.Metric.ball_subset_ball hrad (mem_ball.mpr hq)
  have hdist : riemannianEDistOf g p.val q.val = edist p q := htr p hpK q hqK
  have hlip := S.scale_spec.2.1 p.val q.val
  have h1 : ENNReal.ofReal |S.rho p.val - S.rho q.val| ≤ ENNReal.ofReal (Λ * dist p q) := by
    refine hlip.trans ?_
    rw [hdist, ENNReal.ofReal_mul hΛ, edist_dist]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hΛ dist_nonneg)).mp h1

theorem circle_contributor_scale
    (DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg) (hΛ : 0 ≤ Λ)
    (hΔ1 : 1 ≤ Δ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) (hV : 0 ≤ V) (hβ1 : 0 < β 1)
    (hb : 0 < b) {Ξ₀ : ℝ} (hΞ : 0 < Ξ₀) (hsg : 0 < Sg 0) (hsgΞ : Sg 0 ≤ Ξ₀ / 10000)
    (j : S.CircleIdx) (q : W.pieceInterior ⊤)
    (hqd : letI := inducedMetricSpace S.completion.metric; dist q j.1 < 200 * S.rho j.1)
    (hqη : ‖S.circleEta j.1 q‖ ≤ 13 / 2)
    {i : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)}
    (hi : i ∈ (actualSlots S).stageCloud 0)
    (hwin : (closedBall i (80 * Ξ₀⁻¹ * DP.stageRadius 0 (Sg 0) i) ∩
      ball ((actualSlots S).stageProj 0 (S.boundaryOriginalMap q.val))
        (8 * Ξ₀⁻¹ * DP.stageRadius 0 (Sg 0)
          ((actualSlots S).stageProj 0 (S.boundaryOriginalMap q.val)))).Nonempty) :
    |S.scaleMarker i - S.rho q.val| ≤ 80 / 3 * Λ * S.rho q.val := by
  let _ := inducedMetricSpace S.completion.metric
  have hΔ : 0 < Δ := zero_lt_one.trans_le hΔ1
  have hq7 : q ∈ S.markerCore7 (.inl j) := ⟨hqd, hqη.trans (by norm_num)⟩
  have hjc : j.1 ∈ S.stageCentres 0 := (Set.Finite.mem_toFinset _).mp j.2
  have hqcore : q ∈ (actualSlots S).stageCore 0 :=
    mem_actualSlots_stageCore_circle S hjc hqd (hqη.trans (by norm_num))
  obtain ⟨qi, hqicore, hqi₀⟩ := hi
  have hqi : (actualSlots S).stageProj 0 (S.boundaryOriginalMap qi.val) = i := hqi₀
  have hζi := circle_cutoff_one_of_window DP hΞ hsg.le hsgΞ j q hq7 ⟨qi, hqicore, hqi₀⟩
    hwin qi hqi
  have hζq : S.circleCutoffW j q.val = 1 :=
    S.markerCutoffW_eq_one_of_core7 hΔ (.inl j) hq7
  have hζipos : 0 < S.circleCutoffW j qi.val := by
    rw [hζi]
    exact zero_lt_one
  have hqid : dist qi j.1 < 200 * S.rho j.1 :=
    S.circle_dist_lt_of_cutoff_pos j qi hζipos
  have hci := S.circle_scale_comparable hΛ hΔ1 hΛΔ hV hβ1 hb j qi.val hζipos
  have hcq := S.circle_scale_comparable hΛ hΔ1 hΛΔ hV hβ1 hb j q.val (by rw [hζq]; norm_num)
  have hri := (stageRadius_bounds DP hsg.le hqicore).2
  rw [hqi] at hri
  have hrx := (stageRadius_bounds DP hsg.le hqcore).2
  have hd := dist_le_of_window hwin
  have hw := window_arith hΞ hsg.le hsgΞ hri hrx hci.2 hcq.2 (S.rho_pos _).le
    (S.rho_pos _).le
  have hd2 := hd.trans hw
  rw [← hqi, stageProj_zero S, stageProj_zero S, dist_eq_norm] at hd2
  have hclose := S.circle_coord_close j hζi hζq
  have hρj := S.rho_pos j.1.val
  have hη : ‖S.circleCoordW j qi.val - S.circleCoordW j q.val‖ ≤ 1 / 50 :=
    contributor_cancel_radius_BAUGD _ _ hρj (hclose.trans hd2)
  have hηq : ‖S.circleCoordW j q.val‖ ≤ 13 / 2 := by
    rw [← S.circleEta_eq_circleCoordW]; exact hqη
  have hηi : ‖S.circleCoordW j qi.val‖ ≤ 8 :=
    contributor_norm_bound_BAUGD _ _ hη hηq
  have hdi := S.circle_dist_lt_ten j qi hqid hηi
  have hdq := S.circle_dist_lt_ten j q hqd (hηq.trans (by norm_num))
  have hρdiff := contributor_rho_pair_bound_BAUGD (S := S) hΛ hΔ hV hβ1 hb j qi q hqid hqd
  have htri : dist qi q ≤ dist qi j.1 + dist q j.1 := by
    have ht := dist_triangle qi j.1 q
    rwa [dist_comm j.1 q] at ht
  have hℓ : S.scaleMarker i = S.rho qi.val := by
    rw [← hqi, stageProj_zero S, S.scaleMarker_boundaryOriginalMap]
  rw [hℓ]
  exact contributor_scale_bound_BAUGD _ _ _ _ _ _ _ hΛ hcq.1 hρdiff htri hdi.le hdq.le

theorem smv_const_le {cw₀ sg Λ' ρq r : ℝ} (hcw : 0 ≤ cw₀) (hsg : 0 < sg) (hΛ : 0 ≤ Λ')
    (hρ : 0 < ρq) (hr : 3 / 5 * (sg * ρq) ≤ r) :
    2 * cw₀ * (80 / 3 * Λ' * ρq) / r ≤ 800 / 9 * (cw₀ / sg) * Λ' := by
  have h0 : 0 < 3 / 5 * (sg * ρq) := by positivity
  have h1 : 2 * cw₀ * (80 / 3 * Λ' * ρq) / r ≤
      2 * cw₀ * (80 / 3 * Λ' * ρq) / (3 / 5 * (sg * ρq)) :=
    div_le_div_of_nonneg_left (by positivity) h0 hr
  have h2 : 2 * cw₀ * (80 / 3 * Λ' * ρq) / (3 / 5 * (sg * ρq)) = 800 / 9 * (cw₀ / sg) * Λ' := by
    field_simp
    ring
  linarith

theorem scale_smv_zero
    (DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg) (hΛ : 0 ≤ Λ)
    (hΔ1 : 1 ≤ Δ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) (hV : 0 ≤ V) (hβ1 : 0 < β 1)
    (hb : 0 < b) {Kj : ℕ} {Ξ₀ cw₀ : ℝ}
    (σ : BoundaryStageSlot DP.toBoundaryAugmentedData 0 Kj Ξ₀ (Sg 0) cw₀) (hΞ : 0 < Ξ₀)
    (hsg : 0 < Sg 0) (hsgΞ : Sg 0 ≤ Ξ₀ / 10000) (hcw : 0 ≤ cw₀)
    (j : S.CircleIdx) (q : W.pieceInterior ⊤)
    (hqd : letI := inducedMetricSpace S.completion.metric; dist q j.1 < 200 * S.rho j.1)
    (hqη : ‖S.circleEta j.1 q‖ ≤ 13 / 2) :
    DifferentiableAt ℝ σ.map (S.boundaryOriginalMap q.val) ∧
      |S.scaleMarker (σ.map (S.boundaryOriginalMap q.val)) - S.rho q.val| ≤
        80 / 3 * Λ * S.rho q.val ∧
      ‖S.scaleMarker.comp (fderiv ℝ σ.map (S.boundaryOriginalMap q.val))‖ ≤
        800 / 9 * (cw₀ / Sg 0) * Λ := by
  have hjc : j.1 ∈ S.stageCentres 0 := (Set.Finite.mem_toFinset _).mp j.2
  have hqcore : q ∈ (actualSlots S).stageCore 0 :=
    mem_actualSlots_stageCore_circle S hjc hqd (hqη.trans (by norm_num))
  have hx : (actualSlots S).stageProj 0 (S.boundaryOriginalMap q.val) ∈
      (actualSlots S).stageCloud 0 := ⟨q, hqcore, rfl⟩
  have hr := (stageRadius_bounds DP hsg.le hqcore).1
  have hρ := S.rho_pos q.val
  have hrpos : 0 < DP.stageRadius 0 (Sg 0)
      ((actualSlots S).stageProj 0 (S.boundaryOriginalMap q.val)) := by
    have : 0 < 3 / 5 * (Sg 0 * S.rho q.val) := by positivity
    linarith
  have hball := mem_ball_self (x := (actualSlots S).stageProj 0
    (S.boundaryOriginalMap q.val)) hrpos
  have hdiff := (σ.map_contDiffAt hx hball).differentiableAt (by simp)
  rw [stageProj_zero S] at hdiff
  refine ⟨hdiff, ?_⟩
  cases σ with
  | inactive hc _ =>
    exfalso
    rw [hc] at hqcore
    exact hqcore
  | active O =>
    have e := stageProj_zero S (S.boundaryOriginalMap q.val)
    have hz : S.boundaryOriginalMap q.val ∈ ball ((actualSlots S).stageProj 0
        (S.boundaryOriginalMap q.val)) (DP.stageRadius 0 (Sg 0)
          ((actualSlots S).stageProj 0 (S.boundaryOriginalMap q.val))) := by
      rw [mem_ball]
      simpa only [e, dist_self] using hrpos
    have hsmv := O.scalar_mean_value_estimate_of_cloud hx S.scaleMarker
      (fun i hi _ => DP.circle_spec.scale_zero rfl i hi) (S.rho q.val) (80 / 3 * Λ * S.rho q.val)
      (fun i hi hw => circle_contributor_scale DP hΛ hΔ1 hΛΔ hV hβ1 hb hΞ hsg hsgΞ j q hqd
        hqη hi hw) _ hz
    exact ⟨hsmv.1, hsmv.2.trans (smv_const_le hcw hsg hΛ hρ hr)⟩

end Contributor

theorem oneHundred_le_scaleBlendCoefficient {bder bcut X : ℝ} (hd : 0 ≤ bder) (hc : 0 ≤ bcut) (hX : 0 ≤ X) :
    100 ≤ 100 * (bder + 1) * (1 + bcut + X) := by
  nlinarith [mul_nonneg hd hc, mul_nonneg hd hX]

theorem scaleBlend_derivative_coefficient_le {Λ' G bder bcut X ρq : ℝ} (hΛ : 0 ≤ Λ') (hG : 0 ≤ G)
    (hd : 0 ≤ bder) (hc : 0 ≤ bcut) (hX : 0 ≤ X) (hρ : 0 < ρq) :
    Λ' * G + 800 / 9 * X * Λ' * (bder * G) + bcut / ρq * (bder * G) * (80 / 3 * Λ' * ρq) ≤
      100 * (bder + 1) * (1 + bcut + X) * Λ' * G := by
  have e : bcut / ρq * (bder * G) * (80 / 3 * Λ' * ρq) = 80 / 3 * bcut * bder * (Λ' * G) := by
    field_simp
  have key : 1 + 800 / 9 * X * bder + 80 / 3 * bcut * bder ≤
      100 * (bder + 1) * (1 + bcut + X) := by
    nlinarith [mul_nonneg hd hc, mul_nonneg hd hX]
  have hΛG := mul_nonneg hΛ hG
  have h2 := mul_le_mul_of_nonneg_right key hΛG
  rw [e]
  nlinarith

namespace BoundaryStageChain

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
  (C : BoundaryStageChain DP.toBoundaryAugmentedData Kj Ξ Sg eg c cw bcut bder κ)

theorem scale_eq_blend :
    C.scale = (fun z => S.scaleMarker z + (actualSlots S).cutoff 0 z *
      (S.scaleMarker ((C.slot 0).map z) - S.scaleMarker z)) ∘ S.boundaryOriginalMap := by
  funext p
  rw [Function.comp_apply, C.scale_eq_g₁, C.g₁_apply_of_augmentedPlane,
    scaleMarker_adjust_zero]

theorem scaleBlend_eq_of_notMem
    {y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)}
    (hy : y ∉ tsupport ((actualSlots S).cutoff 0)) :
    (fun z => S.scaleMarker z + (actualSlots S).cutoff 0 z *
      (S.scaleMarker ((C.slot 0).map z) - S.scaleMarker z)) =ᶠ[𝓝 y]
      S.scaleMarker := by
  filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hy] with z hz
  rw [image_eq_zero_of_notMem_tsupport hz, zero_mul, add_zero]

end BoundaryStageChain

theorem abs_scaleMarker_mvfderiv_le {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε
    γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g δn n B oM} (hΛ : 0 ≤ Λ) (p : W.Carrier)
    (hF : MDifferentiableAt W.model
      𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) S.boundaryOriginalMap p)
    (v : TangentSpace W.model p) :
    |S.scaleMarker (mvfderiv W.model S.boundaryOriginalMap p v)| ≤
      Λ * Real.sqrt (g.inner p v v) := by
  have e : S.rho = S.scaleMarker ∘ S.boundaryOriginalMap :=
    funext fun p => (S.scaleMarker_boundaryOriginalMap p).symm
  have h1 := mvfderiv_comp_apply_of_differentiableAt hF
    S.scaleMarker.differentiableAt v
  rw [← e, ContinuousLinearMap.fderiv] at h1
  rw [← h1]
  exact abs_mvfderiv_le_of_lipschitz_riemannianEDistOf g
    ((S.scale_spec.1 p).of_le (by exact_mod_cast le_top)) hΛ Filter.univ_mem
    (fun x _ y _ => S.scale_spec.2.1 x y) v

namespace BoundaryStageChainWithBounds

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

include C in
theorem mdifferentiableAt_boundaryOriginalMap (p : W.Carrier) :
    MDifferentiableAt W.model 𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
      S.boundaryOriginalMap p :=
  ((C.stage_smooth 0) p).mdifferentiableAt (by simp)

theorem scale_error_lt_of_mem_tsupport {p : W.Carrier}
    (hy : S.boundaryOriginalMap p ∈ tsupport ((actualSlots S).cutoff 0)) :
    DifferentiableAt ℝ (fun z => S.scaleMarker z + (actualSlots S).cutoff 0 z *
        (S.scaleMarker ((C.toChain.slot 0).map z) - S.scaleMarker z))
        (S.boundaryOriginalMap p) ∧
      |C.toChain.scale p - S.rho p| ≤ 80 / 3 * Λ * S.rho p ∧
      ∀ v : TangentSpace W.model p, |mvfderiv W.model C.toChain.scale p v| ≤
        100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Real.sqrt (g.inner p v v) := by
  obtain ⟨hΛ, -, -, -, -, hV, hβ1, hb, -, hΔ1, hΛΔ, -⟩ := C.std
  have hN := C.toChain.numbers
  have hΞ0 : 0 < Ξ 0 := (hN.1 0).1
  have hsg : 0 < Sg 0 := (hN.1 0).2.1
  have hsgΞ : Sg 0 ≤ Ξ 0 / 10000 := (hN.1 0).2.2.2.2.1
  have hcw : 0 ≤ cw 0 := (hN.1 0).2.2.2.2.2
  have hbder := C.bder_nonneg p
  have hbcut := C.bcut_nonneg p
  have hF := C.mdifferentiableAt_boundaryOriginalMap p
  obtain ⟨q, rfl, j, hj, hd, hη⟩ := C.toChain.cutoff_bindings.1.2.2.2.1 p hy
  obtain ⟨hda, hval, hder⟩ := scale_smv_zero DP hΛ hΔ1 hΛΔ hV hβ1 hb (C.toChain.slot 0)
    hΞ0 hsg hsgΞ hcw ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩ q hd hη
  have hψ := C.toChain.cutoff_deriv_zero q.val
  have hψI := C.toChain.cutoff_bindings.1.2.1 (S.boundaryOriginalMap q.val)
  obtain ⟨hφd, hφD⟩ := scaleBlend_hasFDerivAt S.scaleMarker (C.toChain.slot 0).map
    ((actualSlots S).cutoff 0) hda hψ.1
  have hρ := S.rho_pos q.val
  have hℓ := S.scaleMarker_boundaryOriginalMap q.val
  have hs := C.toChain.scale_eq_blend
  refine ⟨hφd, ?_, fun v => ?_⟩
  · rw [hs, Function.comp_apply, hℓ, add_sub_cancel_left, abs_mul,
      abs_of_nonneg hψI.1]
    have h1 := mul_le_mul hψI.2 hval (abs_nonneg _) zero_le_one
    linarith
  · rw [hs, mvfderiv_comp_apply_of_differentiableAt hF hφd v, hφD]
    have hG := Real.sqrt_nonneg (g.inner q.val v v)
    have hwN : ‖mvfderiv W.model S.boundaryOriginalMap q.val v‖ ≤
        bder * Real.sqrt (g.inner q.val v v) := C.deriv_bound q.val v
    have hLa : |S.scaleMarker (fderiv ℝ (C.toChain.slot 0).map (S.boundaryOriginalMap q.val)
          (mvfderiv W.model S.boundaryOriginalMap q.val v))| ≤
        800 / 9 * (cw 0 / Sg 0) * Λ * (bder * Real.sqrt (g.inner q.val v v)) := by
      have h1 : |(S.scaleMarker.comp (fderiv ℝ (C.toChain.slot 0).map
          (S.boundaryOriginalMap q.val)))
          (mvfderiv W.model S.boundaryOriginalMap q.val v)| ≤
          ‖S.scaleMarker.comp (fderiv ℝ (C.toChain.slot 0).map
            (S.boundaryOriginalMap q.val))‖ *
            ‖mvfderiv W.model S.boundaryOriginalMap q.val v‖ := by
        rw [← Real.norm_eq_abs]
        exact ContinuousLinearMap.le_opNorm _ _
      exact h1.trans (mul_le_mul hder hwN (norm_nonneg _) (by positivity))
    have hDψ : |fderiv ℝ ((actualSlots S).cutoff 0) (S.boundaryOriginalMap q.val)
        (mvfderiv W.model S.boundaryOriginalMap q.val v)| ≤
        bcut / S.rho q.val * (bder * Real.sqrt (g.inner q.val v v)) := by
      rw [← Real.norm_eq_abs]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hψ.2 hwN (norm_nonneg _) (by positivity))
    have hval' : |S.scaleMarker ((C.toChain.slot 0).map (S.boundaryOriginalMap q.val)) -
        S.scaleMarker (S.boundaryOriginalMap q.val)| ≤ 80 / 3 * Λ * S.rho q.val :=
      (congrArg (fun t => |S.scaleMarker ((C.toChain.slot 0).map
        (S.boundaryOriginalMap q.val)) - t|) hℓ).trans_le hval
    have hb := scaleBlend_deriv_le hψI (abs_scaleMarker_mvfderiv_le hΛ q.val hF v)
      hLa hDψ hval'
    exact hb.trans (scaleBlend_derivative_coefficient_le hΛ hG hbder hbcut (div_nonneg hcw hsg.le) hρ)

theorem scale_eq_rho_of_not_mem_tsupport {p : W.Carrier}
    (hy : S.boundaryOriginalMap p ∉ tsupport ((actualSlots S).cutoff 0)) :
    DifferentiableAt ℝ (fun z => S.scaleMarker z + (actualSlots S).cutoff 0 z *
        (S.scaleMarker ((C.toChain.slot 0).map z) - S.scaleMarker z))
        (S.boundaryOriginalMap p) ∧
      C.toChain.scale p = S.rho p ∧
      ∀ v : TangentSpace W.model p, |mvfderiv W.model C.toChain.scale p v| ≤
        Λ * Real.sqrt (g.inner p v v) := by
  have hΛ : 0 ≤ Λ := C.std.1
  have hev := C.toChain.scaleBlend_eq_of_notMem hy
  have hφd := S.scaleMarker.differentiableAt.congr_of_eventuallyEq hev
  have hF := C.mdifferentiableAt_boundaryOriginalMap p
  have hs := C.toChain.scale_eq_blend
  refine ⟨hφd, ?_, fun v => ?_⟩
  · rw [hs, Function.comp_apply, hev.eq_of_nhds, S.scaleMarker_boundaryOriginalMap]
  · rw [hs, mvfderiv_comp_apply_of_differentiableAt hF hφd v, hev.fderiv_eq,
      ContinuousLinearMap.fderiv]
    exact abs_scaleMarker_mvfderiv_le hΛ p hF v

theorem scaleBlend_bounds :
    100 ≤ 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) ∧
    ∀ p : W.Carrier, MDifferentiableAt W.model 𝓘(ℝ, ℝ) C.toChain.scale p ∧
      |C.toChain.scale p - S.rho p| ≤ 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * S.rho p ∧
      (∀ v : TangentSpace W.model p, |mvfderiv W.model C.toChain.scale p v| ≤
        100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Real.sqrt (g.inner p v v)) ∧
      0 < C.toChain.scale p := by
  have hN := C.toChain.numbers
  have hsg : 0 < Sg 0 := (hN.1 0).2.1
  have hcw : 0 ≤ cw 0 := (hN.1 0).2.2.2.2.2
  have hΛ : 0 ≤ Λ := C.std.1
  have p₀ : W.Carrier := Classical.arbitrary _
  have h100 := oneHundred_le_scaleBlendCoefficient (C.bder_nonneg p₀) (C.bcut_nonneg p₀)
    (div_nonneg hcw hsg.le)
  refine ⟨h100, fun p => ?_⟩
  have hF := C.mdifferentiableAt_boundaryOriginalMap p
  have hs := C.toChain.scale_eq_blend
  have hρ := S.rho_pos p
  have hΛρ : 0 ≤ Λ * S.rho p := mul_nonneg hΛ hρ.le
  have hpos := (C.scale_pos p).2.2
  by_cases hy : S.boundaryOriginalMap p ∈ tsupport ((actualSlots S).cutoff 0)
  · obtain ⟨hφd, hval, hder⟩ := C.scale_error_lt_of_mem_tsupport hy
    refine ⟨?_, ?_, hder, hpos⟩
    · rw [hs]; exact hφd.comp_mdifferentiableAt hF
    · have : 80 / 3 * Λ * S.rho p ≤ 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * S.rho p := by
        have hC : (80 / 3 : ℝ) ≤ 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) :=
          (by norm_num : (80 / 3 : ℝ) ≤ 100).trans h100
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hC hΛρ
      exact hval.trans this
  · obtain ⟨hφd, hval, hder⟩ := C.scale_eq_rho_of_not_mem_tsupport hy
    refine ⟨?_, ?_, fun v => ?_, hpos⟩
    · rw [hs]; exact hφd.comp_mdifferentiableAt hF
    · rw [hval, sub_self, abs_zero]
      have hC : 0 ≤ 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) :=
        (by norm_num : (0 : ℝ) ≤ 100).trans h100
      exact mul_nonneg (mul_nonneg hC hΛ) hρ.le
    · have hG := Real.sqrt_nonneg (g.inner p v v)
      have := mul_nonneg hΛ hG
      have h2 : Λ * Real.sqrt (g.inner p v v) ≤
          100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Real.sqrt (g.inner p v v) := by
        have hC : (1 : ℝ) ≤ 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) :=
          (by norm_num : (1 : ℝ) ≤ 100).trans h100
        simpa only [one_mul, mul_assoc] using mul_le_mul_of_nonneg_right hC this
      exact (hder v).trans h2

end BoundaryStageChainWithBounds

section Consumer

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

theorem BoundaryStageChainWithBounds.abs_scale_div_rho_sub_one_le
    (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj) (p : W.Carrier) :
    |C.toChain.scale p / S.rho p - 1| ≤ 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ := by
  have hρ := S.rho_pos p
  have h := (C.scaleBlend_bounds.2 p).2.1
  have e : C.toChain.scale p / S.rho p - 1 = (C.toChain.scale p - S.rho p) / S.rho p := by
    field_simp
  rw [e, abs_div, abs_of_pos hρ, div_le_iff₀ hρ]
  exact h

end Consumer

end DifferentialGeometry.Geometry.Collapse
