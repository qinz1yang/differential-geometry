import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroDomainDefinerWBGR
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroDomainHderBGR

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

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g
    δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryGaf02ChainE

variable (C : BoundaryGaf02ChainE DP Kj Ξ c cw bcut bder κ cadj)

include C in
theorem T_ge_one : 1 ≤ T := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hΔ, -, -, -, hT, -⟩ := C.std
  nlinarith only [hT, hΔ]

include C in
theorem delta_zero_lt_E : 200 * c 2 / T < 1 / 1000 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hΔ, -, -, -, hT, -⟩ := C.std
  exact C.toChain.delta_zero_lt hΔ hT

include C in
theorem e_lt_E : e < 1 / 40 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, he, -⟩ := C.std
  exact he

theorem contMDiff_zeroBindMap_E :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, BlockSpace (fun _ : S.IntTag => ℝ²)) ∞
      C.toChain.zeroBindMap := by
  obtain ⟨hΛ, hΔ0, hμ, hτ, hΔΛ, hV, hβ1, hb, he10, -⟩ := C.std
  exact C.toChain.contMDiff_zeroBindMap hΛ hΔ0 hμ hτ hΔΛ hV hβ1 hb he10

include C in
theorem contMDiff_cgpGlobalMap_E :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    letI := S.family.instMetricN
    letI := S.family.instChartedN
    letI := S.family.instMetricC
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, BlockSpace (fun _ : S.IntTag => ℝ²)) ∞
      (globalBlockMap S.family.toLocalPacketsOnB S.family.zero) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ := S.family.instMetricN
  let _ := S.family.instChartedN
  let _ := S.family.instMetricC
  obtain ⟨hΛ, hΔ0, hμ, hτ, hΔΛ, -, -, -, he10, -⟩ := C.std
  rw [← S.interiorMapOn_eq_cgpGlobalMap]
  exact S.contMDiff_interiorMapOn hΛ hΔ0 hμ hτ hΔΛ (by linarith only [he10])

include C in
theorem derivConstTwo_lt :
    max ((5 / 3 * Ξ 2 * Sg 2 + (1 + Ξ 2) * c 1) * bcut * (bder + c 1) + Ξ 2 * (bder + c 1) +
      eg 2 + 2 * c 1) 0 < 1 / 100 := by
  have hN := C.toChain.numbers
  exact (max_lt hN.2.2.2.2.2.2.2.2.2.2.2.2.2 C.toChain.c_two_pos).trans
    (C.validity.c_two_lt.trans (by norm_num))

theorem zeroBind_hder_E :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    letI := S.family.instMetricN
    letI := S.family.instChartedN
    letI := S.family.instMetricC
    ∀ p (v : TangentSpace 𝓘(ℝ, E3) p),
      ‖mvfderiv 𝓘(ℝ, E3) C.toChain.zeroBindMap p v -
          mvfderiv 𝓘(ℝ, E3) (globalBlockMap S.family.toLocalPacketsOnB S.family.zero) p v‖ ≤
        max ((5 / 3 * Ξ 2 * Sg 2 + (1 + Ξ 2) * c 1) * bcut * (bder + c 1) + Ξ 2 * (bder + c 1) +
          eg 2 + 2 * c 1) 0 *
          Real.sqrt (S.completion.metric.inner p v v) :=
  C.zeroBlockProjection_derivative_bound_of (le_max_right _ _) fun p v => (C.deriv_lt_two p v).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))

theorem zeroRatio_regular (hεr : εr < 1 / 2) (k : S.ZeroIdx) :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    letI := S.family.instMetricN
    letI := S.family.instChartedN
    letI := S.family.instMetricC
    let f : (↥(W.pieceInterior ⊤) → BlockSpace (fun _ : BlockTag S.family.toLocalPacketsOnB S.family.zero => ℝ²)) :=
      C.toChain.zeroBindMap
    ∀ z ∈ zeroFace S.family.toLocalPacketsOnB S.family.zero k f,
      mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun y =>
        ((f y (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
          (f y (.inr (.inr (.inr (.inl k))))).snd - 2 / 5) z ≠ 0 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ := S.family.instMetricN
  let _ := S.family.instChartedN
  let _ := S.family.instMetricC
  let f : (↥(W.pieceInterior ⊤) → BlockSpace (fun _ : BlockTag S.family.toLocalPacketsOnB S.family.zero => ℝ²)) :=
    C.toChain.zeroBindMap
  have hf : f = C.toChain.zeroBindMap := rfl
  exact (exists_definingFunction_on_faceNeighborhood S.family.toLocalPacketsOnB S.family.zero k
    f C.contMDiff_zeroBindMap_E C.contMDiff_cgpGlobalMap_E
    C.delta_zero_lt_E (by
      simpa only [hf] using
        C.toChain.zeroBind (by linarith only [C.T_ge_one]) C.e_lt_E k)
    C.derivConstTwo_lt (by
      simpa only [hf] using C.zeroBind_hder_E)
    hεr C.e_lt_E).elim
      fun _ hO => hO.2.2.2

theorem contMDiff_zspDefiner_E (k : S.ZeroIdx) :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    letI := S.family.instMetricN
    letI := S.family.instChartedN
    letI := S.family.instMetricC
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞
      (definer S.family.toLocalPacketsOnB S.family.zero k
        C.toChain.zeroBindMap) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ := S.family.instMetricN
  let _ := S.family.instChartedN
  let _ := S.family.instMetricC
  exact (contMDiff_referenceLevel S.family.zero k).add
    (contMDiff_correction S.family.toLocalPacketsOnB S.family.zero k
      C.toChain.zeroBindMap C.contMDiff_zeroBindMap_E)

private theorem tsupport_sub_half_subset_closedBall_of_radial_BGR
    {X : Type*} [MetricSpace X] (f η : X → ℝ) (c : X) (R e : ℝ)
    (hR : 0 < R) (hη : Continuous η)
    (hcl : ∀ x, |η x - R⁻¹ * dist x c| < e)
    (hhigh : ∀ x, 1 / 2 < η x → f x = 1 / 2) :
    tsupport (fun x => f x - 1 / 2) ⊆ closedBall c ((1 / 2 + e) * R) := by
  refine (closure_minimal (fun x hx => ?_) (isClosed_le hη continuous_const)).trans
    (fun x (hx : η x ≤ 1 / 2) => ?_)
  · by_contra hlt
    apply hx
    exact sub_eq_zero.mpr (hhigh x (lt_of_not_ge hlt))
  · rw [mem_closedBall]
    have h1 := (abs_lt.mp (hcl x)).1
    have h3 : R⁻¹ * dist x c < 1 / 2 + e := by linarith only [h1, hx]
    rw [inv_mul_lt_iff₀ hR] at h3
    simpa only [mul_comm] using h3.le

theorem tsupport_zspDefiner_sub (k : S.ZeroIdx) :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    letI := S.family.instMetricN
    letI := S.family.instChartedN
    letI := S.family.instMetricC
    tsupport (fun x => definer S.family.toLocalPacketsOnB S.family.zero k
        C.toChain.zeroBindMap x - 1 / 2) ⊆
      closedBall (S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center
        ((1 / 2 + e) * (S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ := S.family.instMetricN
  let _ := S.family.instChartedN
  let _ := S.family.instMetricC
  let Z := S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)
  obtain ⟨hηc, hcl, -⟩ := radial_facts S.family.zero k
  apply tsupport_sub_half_subset_closedBall_of_radial_BGR _ Z.radial Z.center Z.radius e
    Z.radius_pos hηc hcl
  intro x hx
  change zspPsi (Z.radial x) +
    zspChi (Z.radial x) *
      (zeroAdjustedFunctional S.family.toLocalPacketsOnB S.family.zero k
        (C.toChain.zeroBindMap x) + 2 / 5 - Z.radial x) = 1 / 2
  rw [zspPsi_eq_high hx.le,
    zspChi_eq_zero (Or.inr (by linarith only [hx])), zero_mul, add_zero]

theorem contMDiff_zeroDefinerW (k : S.ZeroIdx) :
    ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (C.toChain.zeroDefinerW k) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ := S.family.instMetricN
  let _ := S.family.instChartedN
  let _ := S.family.instMetricC
  have hP : ProperSpace (W.pieceInterior ⊤) :=
    inducedMetricSpace_properSpace_of_riemannianMetricComplete
      ((riemannianMetricComplete_iff_completeSpace
        (inducedMetricSpace_hmetric S.completion.metric)).mpr S.completion.complete)
  have hK := (isCompact_closedBall (S.family.zero.zero k.1
    ((Set.Finite.mem_toFinset _).mp k.2)).center ((1 / 2 + e) *
      (S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)).image
    continuous_subtype_val
  have hext := DifferentialGeometry.Manifold.contMDiff_extend_zero_pieceInterior W hK
    (W.pieceInterior ⊤).isOpen (image_subset_iff.mpr fun x _ => x.2) subset_rfl
    (fun x hx => mem_image_of_mem _ (C.tsupport_zspDefiner_sub k hx))
    ((C.contMDiff_zspDefiner_E k).sub contMDiff_const).contMDiffOn
  exact contMDiff_const.add hext

end BoundaryGaf02ChainE

end DifferentialGeometry.Geometry.Collapse
