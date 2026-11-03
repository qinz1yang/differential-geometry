module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesLocalizationCircle
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesStageSubmersionEdge
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeRimSurjective
public import DifferentialGeometry.Geometry.Fibration.StageChainEdgeRatio

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Analysis
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open scoped ENNReal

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

namespace BoundarySupplyCore

variable (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
  ζ Λz W g δn n B oM)

theorem edgeKappa_boundaryOriginalMap (j : S.EdgeIdx) (q : W.pieceInterior ⊤) :
    S.edgeKappa j (S.boundaryOriginalMap q.val) =
      S.edgeCutoffW j q.val * S.edgeEta j.1 q := by
  have hblk := (S.edgeBlock_boundaryOriginalMap j q.val).1
  rw [S.edgeCoordW_val] at hblk
  have hr := S.rho_pos j.1
  change (S.rho j.1)⁻¹ • (EuclideanSpace.proj (0 : Fin 2)) (S.edgeVector j
    (S.boundaryOriginalMap q.val)) = _
  rw [hblk, map_smul, planeAxis_apply, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    S.edgeEta_eq_coord j q]
  have hp : (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ)
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 1 := by simp
  rw [hp]
  field_simp

end BoundarySupplyCore

namespace BoundaryStageChainWithBounds

private theorem edge_height_loc_small_BBP {t d : ℝ} (hd : 0 < d)
    (ht : t ≤ 7 / 20 * d) : t < 401 / 100 * d := by
  linarith only [ht, hd]

private theorem edge_height_loc_middle_lower_BBP {t d : ℝ} (hd : 0 < d)
    (ht : 7 / 20 * d < t) : 3 / 10 * d ≤ t := by
  linarith only [ht, hd]

private theorem edge_height_loc_high_lower_BBP {t d : ℝ} (hd : 0 < d)
    (ht : 8 * d < t) : 3 / 10 * d ≤ t := by
  linarith only [ht, hd]

private theorem edge_height_loc_scale_BBP {s r a : ℝ}
    (h : s - r < a * r) : s < (1 + a) * r := by
  linarith only [h]

private theorem edge_height_loc_error_BBP {a f e : ℝ}
    (h : -e < a - f) : f - e < a := by
  linarith only [h]

private theorem edge_height_loc_marker_BBP {a b : ℝ}
    (ha : 897 / 1000 ≤ a) (hb : 3 / 4 ≤ b) : 6 / 10 ≤ a * b := by
  have hp := mul_le_mul ha hb (by norm_num) (by linarith only [ha])
  linarith only [hp]

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

include C in
theorem edge_height_loc (j : S.EdgeIdx) {q : W.pieceInterior ⊤}
    (hd : letI := inducedMetricSpace S.completion.metric; dist q j.1 < 100 * Δ * S.rho j.1)
    (hη : |S.edgeEta j.1 q| < 8 * Δ) (hζ : 897 / 1000 < S.edgeCutoffW j q.val)
    (hT : C.toChain.heightRatio q.val ≤ 4 * Δ) : S.edgeHeightRaw q < 401 / 100 * Δ := by
  obtain ⟨-, hΔ, -, -, -, -, -, -, -, hΔ1, -⟩ := C.std
  have hρq := S.rho_pos q.val
  have hc0 : c 0 ≤ 1 / 512 := C.toChain.numbers.2.2.1
  have hc2 := C.c_two_le
  by_cases ht35 : S.edgeHeightRaw q ≤ 7 / 20 * Δ
  · exact edge_height_loc_small_BBP hΔ ht35
  push Not at ht35
  obtain ⟨-, hsd, hspos⟩ := C.scale_pos q.val
  have hsρ : C.toChain.scale q.val < (1 + c 0) * S.rho q.val := by
    have hsupper := (abs_lt.mp hsd).2
    exact edge_height_loc_scale_BBP hsupper
  have hAs : C.toChain.height q.val ≤ 4 * Δ * C.toChain.scale q.val := by
    have h : C.toChain.height q.val / C.toChain.scale q.val ≤ 4 * Δ := hT
    rwa [div_le_iff₀ hspos] at h
  have hAF := C.stage_error_lt 2 q.val
  have hAerr : |C.toChain.height q.val - S.heightCoord (S.boundaryOriginalMap q.val)| <
      c 2 * S.rho q.val := by
    have h1 := S.abs_heightFun_le (C.toChain.E q.val - S.boundaryOriginalMap q.val)
    rw [map_sub] at h1
    exact h1.trans_lt hAF
  have hA := (abs_lt.mp hAerr).1
  rw [S.heightCoord_boundaryOriginalMap] at hA
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hF : S.edgeHeightRaw q = S.family.edgeB.smoothing q / S.rho q.val := rfl
  by_cases ht8 : S.edgeHeightRaw q ≤ 8 * Δ
  · have hm := S.edgeBMarker_eq_one hΔ j q hd hη
      (edge_height_loc_middle_lower_BBP hΔ ht35) ht8
    rw [hm, one_mul] at hA
    have hlow := height_low_numbers (F := S.family.edgeB.smoothing q) hΔ1 hρq hc0 hc2
      (edge_height_loc_error_BBP hA) hAs hsρ
    rw [hF, div_lt_iff₀ hρq]
    exact hlow
  · exfalso
    push Not at ht8
    have h3 : 3 / 10 ≤ S.family.edgeBHeight q / Δ := by
      rw [le_div_iff₀ hΔ]
      change 3 / 10 * Δ ≤ S.edgeHeightRaw q
      exact edge_height_loc_high_lower_BBP hΔ ht8
    have hH := cgpEdgeH_eq_of_le h3
    have hdom : q.val ∈ S.edgeDomW j := ⟨q, mem_ball.mpr hd, rfl⟩
    have hη' : ‖S.edgeCoordW j q.val‖ < 8 * Δ := by
      rw [S.norm_edgeCoordW_val]; exact hη
    have hid := S.edgeCutoffW_identity hΔ j q.val hdom hη'
    rw [S.edgeHeightW_val] at hid
    have hζ' : S.edgeCutoffW j q.val = S.family.edgeB.cutoff j.1 q :=
      S.edgeCutoffW_val j q
    have hsum : S.family.edgeB.cutoff j.1 q ≤ S.family.edgeBSum q := by
      unfold LocalChartFamilyWithEdgeFamilyOn.edgeBSum
      exact Finset.single_le_sum
        (f := fun i : S.family.edgeB.finite_centres.toFinset => S.family.edgeB.cutoff i.1 q)
        (fun i _ => (S.family.edgeB.cutoff_mem_Icc hΔ i.1 q).1) (Finset.mem_univ j)
    have hramp := edgeSumRamp_ge
      ((show (3 / 4 : ℝ) ≤ 897 / 1000 by norm_num).trans
        ((hζ.le.trans_eq hζ').trans hsum))
    have hz6 : 6 / 10 ≤ S.family.edgeBMarker q := by
      unfold LocalChartFamilyWithEdgeFamilyOn.edgeBMarker
      rw [hH]
      have hH' : 897 / 1000 ≤ 1 - cfsRamp edgeTransition 8 9
          (S.family.edgeBHeight q / Δ) := by
        have hheight : S.edgeHeightRaw q / Δ = S.family.edgeBHeight q / Δ := rfl
        rw [hheight] at hid
        exact hζ.le.trans_eq hid
      exact edge_height_loc_marker_BBP hH' hramp
    have hP8 : 8 * Δ * S.rho q.val < S.family.edgeB.smoothing q := by
      rw [hF] at ht8
      rwa [lt_div_iff₀ hρq] at ht8
    exact height_high_numbers_weak (F := S.family.edgeB.smoothing q) hΔ1 hρq hc0 hc2
      hz6 hP8 (edge_height_loc_error_BBP hA) hAs hsρ

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
