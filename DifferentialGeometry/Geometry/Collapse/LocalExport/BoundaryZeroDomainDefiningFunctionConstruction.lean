module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroDomainPlacement
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroDomainDefiningFunctionRatio

@[expose] public section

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
  {DP : BoundaryAugmentedPlaneModel S (_root_.DifferentialGeometry.Geometry.Collapse.actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}

namespace BoundaryStageChain

variable (C : BoundaryStageChain DP.toBoundaryAugmentedData Kj Ξ Sg eg c cw bcut bder κ)

def zeroDefinerW (k : S.ZeroIdx) : W.Carrier → ℝ :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  letI := S.family.instMetricN
  letI := S.family.instChartedN
  letI := S.family.instMetricC
  fun p => 1 / 10 + Subtype.val.extend (fun x : W.pieceInterior ⊤ =>
    definer S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero k C.zeroBindMap x - 1 / 2)
    0 p

theorem zeroDefinerW_val (k : S.ZeroIdx) (x : W.pieceInterior ⊤) :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    letI := S.family.instMetricN
    letI := S.family.instChartedN
    letI := S.family.instMetricC
    C.zeroDefinerW k x.val =
      definer S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero k C.zeroBindMap x -
        2 / 5 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ := S.family.instMetricN
  let _ := S.family.instChartedN
  let _ := S.family.instMetricC
  unfold zeroDefinerW
  rw [Subtype.val_injective.extend_apply]
  ring

theorem zeroDefinerW_of_notMem (k : S.ZeroIdx) {p : W.Carrier}
    (hp : ¬ ∃ x : W.pieceInterior ⊤, x.val = p) : C.zeroDefinerW k p = 1 / 10 := by
  unfold zeroDefinerW
  rw [Function.extend_apply' _ _ _ (fun ⟨x, hx⟩ => hp ⟨x, hx⟩)]
  simp

theorem zeroDefiner_nonpos_iff (hΔ : 1 ≤ Δ) (hT : 1600 * (1000000 * Δ) ≤ T) (he : e < 1 / 40)
    (k : S.ZeroIdx) :
    {p | C.zeroDefinerW k p ≤ 0} = C.actualZeroDomain k := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ := S.family.instMetricN
  let _ := S.family.instChartedN
  let _ := S.family.instMetricC
  have hT1 : 1 ≤ T := by nlinarith only [hT, hΔ]
  have hT0 : 0 < T := by linarith only [hT1]
  obtain ⟨hsub, -⟩ := zeroDomain_eq_sublevel_and_face S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero k
    C.zeroBindMap (C.delta_zero_lt hΔ hT) (C.zeroBind hT0 he k) he
  rw [C.actualZeroDomain_eq_image hT1 he k]
  ext p
  constructor
  · intro hp
    by_cases hx : ∃ x : W.pieceInterior ⊤, x.val = p
    · obtain ⟨x, rfl⟩ := hx
      have hv := C.zeroDefinerW_val k x
      have hp' : C.zeroDefinerW k x.val ≤ 0 := hp
      rw [hv] at hp'
      refine ⟨x, ?_, rfl⟩
      rw [← hsub]
      have h : definer S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero k C.zeroBindMap x
          ≤ 2 / 5 := by linarith
      exact h
    · have h1 := C.zeroDefinerW_of_notMem k hx
      have hp' : C.zeroDefinerW k p ≤ 0 := hp
      rw [h1] at hp'
      norm_num at hp'
  · rintro ⟨x, hx, rfl⟩
    rw [← hsub] at hx
    have h : definer S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero k C.zeroBindMap x
        ≤ 2 / 5 := hx
    change C.zeroDefinerW k x.val ≤ 0
    rw [C.zeroDefinerW_val k x]
    linarith

theorem zeroDefiner_eq_zero_iff (hΔ : 1 ≤ Δ) (hT : 1600 * (1000000 * Δ) ≤ T)
    (he : e < 1 / 40) (k : S.ZeroIdx) :
    {p | C.zeroDefinerW k p = 0} = C.actualZeroFace k := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ := S.family.instMetricN
  let _ := S.family.instChartedN
  let _ := S.family.instMetricC
  have hT1 : 1 ≤ T := by nlinarith only [hT, hΔ]
  have hT0 : 0 < T := by linarith only [hT1]
  obtain ⟨-, hlev⟩ := by
    with_reducible
      exact zeroDomain_eq_sublevel_and_face S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero k
        C.zeroBindMap (C.delta_zero_lt hΔ hT) (C.zeroBind hT0 he k) he
  rw [C.actualZeroFace_eq_image hT1 he k]
  ext p
  constructor
  · intro hp
    by_cases hx : ∃ x : W.pieceInterior ⊤, x.val = p
    · obtain ⟨x, rfl⟩ := hx
      have hv := C.zeroDefinerW_val k x
      have hp' : C.zeroDefinerW k x.val = 0 := hp
      rw [hv] at hp'
      refine ⟨x, ?_, rfl⟩
      rw [← hlev]
      have h : definer S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero k C.zeroBindMap x
          = 2 / 5 := by linarith
      exact h
    · have h1 := C.zeroDefinerW_of_notMem k hx
      have hp' : C.zeroDefinerW k p = 0 := hp
      rw [h1] at hp'
      norm_num at hp'
  · rintro ⟨x, hx, rfl⟩
    rw [← hlev] at hx
    have h : definer S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero k C.zeroBindMap x
        = 2 / 5 := hx
    change C.zeroDefinerW k x.val = 0
    rw [C.zeroDefinerW_val k x]
    linarith

end BoundaryStageChain

end DifferentialGeometry.Geometry.Collapse
