module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortEdgeTransport
public import DifferentialGeometry.Geometry.Fibration.StagePlaneFullMarker

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Calculus

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

section GenericModel

variable {τ : Type*} [Fintype τ]

theorem marker_fderiv_of_close_edge {Φ : ℝ → BlockSpace (fun _ : τ => ℝ²)}
    (hΦ : Differentiable ℝ Φ) (t : τ) {y : BlockSpace (fun _ : τ => ℝ²)}
    {u η eg ra ri ℓ sg cc : ℝ} (hra : 0 < ra) (hri : 0 < ri) (heg0 : 0 ≤ eg) (heg : eg < 1 / 100)
    (hs : 99 / 100 ≤ ri / ra) (hη : |η| ≤ 351 / 49 * ℓ) (hℓ : 1 ≤ ℓ)
    (hTG : ‖ra⁻¹ • y - Φ u‖ < eg)
    (hy : y t = WithLp.toLp 2 ((ri * 1) • planeAxis η, ri * 1))
    (hmt : ∀ w, Φ w t = blockLift (scaledModelBlock ℓ (ri / ra) (sg * w + cc))) (v : ℝ) :
    ((fderiv ℝ Φ u v) t).snd = 0 := by
  have hnum := plateau_numbers hℓ (s := ri / ra) hs heg0 heg
  have hcl := lift_block_close t hTG hy (hmt u)
  have harg := scaledCutoffBlock_arg_lt_of_close (div_pos hri hra) hnum.1
    (by rw [Real.norm_eq_abs]; exact hη) hcl hnum.2
  have hℓ0 : 0 < ℓ := by linarith
  have hev := scaledCutoffBlock_snd_eventually (s := ri / ra) (r := 8 * ℓ)
    (φ := scaledEdgeCoordinateProfile ℓ)
    (fun z hz => by
      rw [Real.norm_eq_abs] at hz
      have hz' : |z / ℓ| ≤ 8 := by
        rw [abs_div, abs_of_pos hℓ0, div_le_iff₀ hℓ0]
        exact hz
      exact intervalPlateauProfile_one (by norm_num) (by norm_num)
        ⟨by linarith [neg_abs_le (z / ℓ)], by linarith [le_abs_self (z / ℓ)]⟩)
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
  θ W g δn n B oM) (a : S.EdgeIdx) (sgn c : S.IntTag → ℝ)

theorem edgeModelOf_slim_eq_zero_of_small (hΔ : 0 < Δ) (hΛ : 0 ≤ Λ)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (j : S.SlimIdx)
    (hj : S.rho j.1 ≤ 99 / 100 * S.rho a.1) (u : ℝ) :
    S.edgeModelOf a sgn c u (.inr (.inl j)) = 0 := by
  classical
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ := S.family.instMetricN
  let _ := S.family.instChartedN
  let _ := S.family.instMetricC
  have hS : j.1 ∉ slimComparisonList S.family.toLocalChartFamilyWithEdgeFamilyOn a.1 := fun hS => by
    have h1 := slimComparisonList_ratio_gt S.family.toLocalChartFamilyWithEdgeFamilyOn hΔ hΛ hLΛ hS
    linarith only [h1, hj]
  change edgeModelComponent S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero a.1 sgn c
    (.inr (.inl j)) u = 0
  simp only [edgeModelComponent, hS, ite_false]
  rfl

theorem edgeModelOf_edge_eq_zero_of_small (hΔ : 0 < Δ) (hΛ : 0 ≤ Λ)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (j : S.EdgeIdx)
    (hj : S.rho j.1 ≤ 99 / 100 * S.rho a.1) (u : ℝ) :
    S.edgeModelOf a sgn c u (.inr (.inr (.inl j))) = 0 := by
  classical
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ := S.family.instMetricN
  let _ := S.family.instChartedN
  let _ := S.family.instMetricC
  have hri := S.rho_pos a.1
  have hji : j.1 ≠ a.1 := fun h => by
    rw [h] at hj
    linarith only [hj, hri]
  have hE : j.1 ∉ edgeComparisonList S.family.toLocalChartFamilyWithEdgeFamilyOn a.1 := fun hE => by
    have h1 := edgeComparisonList_ratio_gt S.family.toLocalChartFamilyWithEdgeFamilyOn hΔ hΛ hLΛ hE
    linarith only [h1, hj]
  change edgeModelComponent S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero a.1 sgn c
    (.inr (.inr (.inl j))) u = 0
  simp only [edgeModelComponent, hji, hE, ite_false]
  rfl

theorem edgeModelOf_edge_listed (j : S.EdgeIdx) (hne : j.1 ≠ a.1)
    (hl : letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      j.1 ∈ edgeComparisonList S.family.toLocalChartFamilyWithEdgeFamilyOn a.1) (u : ℝ) :
    S.edgeModelOf a sgn c u (.inr (.inr (.inl j))) =
      blockLift (scaledModelBlock Δ (S.rho j.1 / S.rho a.1)
        (sgn (.inr (.inr (.inl j))) * u + c (.inr (.inr (.inl j))))) := by
  classical
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ := S.family.instMetricN
  let _ := S.family.instChartedN
  let _ := S.family.instMetricC
  change edgeModelComponent S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero a.1 sgn c
    (.inr (.inr (.inl j))) u = _
  simp only [edgeModelComponent, hne, hl, ite_true, ite_false]

theorem edgeModelOf_edge_unlisted (j : S.EdgeIdx) (hne : j.1 ≠ a.1)
    (hl : letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      j.1 ∉ edgeComparisonList S.family.toLocalChartFamilyWithEdgeFamilyOn a.1) (u : ℝ) :
    S.edgeModelOf a sgn c u (.inr (.inr (.inl j))) = 0 := by
  classical
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ := S.family.instMetricN
  let _ := S.family.instChartedN
  let _ := S.family.instMetricC
  change edgeModelComponent S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero a.1 sgn c
    (.inr (.inr (.inl j))) u = 0
  simp only [edgeModelComponent, hne, hl, ite_false]
  rfl

theorem edgeModelOf_zero_eq_zero (k : S.ZeroIdx)
    (hk : letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      letI := S.family.instMetricN
      letI := S.family.instChartedN
      letI := S.family.instMetricC
      k.1 ∉ zeroMeetingList_BPE S.family.zero a.1 (20 * Δ)) (u : ℝ) :
    S.edgeModelOf a sgn c u (S.zeroTag k) = 0 := by
  classical
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ := S.family.instMetricN
  let _ := S.family.instChartedN
  let _ := S.family.instMetricC
  change edgeModelComponent S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero a.1 sgn c
    (.inr (.inr (.inr (.inl k)))) u = 0
  simp only [edgeModelComponent, hk, ite_false]
  rfl

end BoundarySupply

end DifferentialGeometry.Geometry.Collapse
