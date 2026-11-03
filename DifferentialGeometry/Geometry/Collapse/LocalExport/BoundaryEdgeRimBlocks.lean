module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCutoffOne
public import DifferentialGeometry.Geometry.Fibration.ZeroDomainEstimates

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

theorem abs_proj_blockVector_le {κ : Type*} [Fintype κ] (t : κ)
    (y : BlockSpace (fun _ : κ => ℝ²)) :
    |EuclideanSpace.proj (0 : Fin 2) (blockVectorCLM (V := fun _ : κ => ℝ²) t y)| ≤ ‖y‖ := by
  have h1 : ‖EuclideanSpace.proj (0 : Fin 2) (blockVectorCLM (V := fun _ : κ => ℝ²) t y)‖ ≤
      ‖blockVectorCLM (V := fun _ : κ => ℝ²) t y‖ := by
    have hn : ‖(EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
      rw [one_mul]
      simpa using PiLp.norm_apply_le v (0 : Fin 2)
    calc _ ≤ ‖(EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ)‖ *
          ‖blockVectorCLM (V := fun _ : κ => ℝ²) t y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖blockVectorCLM (V := fun _ : κ => ℝ²) t y‖ :=
          mul_le_mul_of_nonneg_right hn (norm_nonneg _)
      _ = _ := one_mul _
  have h2 : ‖blockVectorCLM (V := fun _ : κ => ℝ²) t y‖ ≤ ‖y‖ := by
    have h3 := norm_blockVectorCLM_le (V := fun _ : κ => ℝ²) t
    calc _ ≤ ‖(blockVectorCLM (V := fun _ : κ => ℝ²) t : BlockSpace (fun _ : κ => ℝ²) →L[ℝ] ℝ²)‖
          * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
      _ = _ := one_mul _
  rw [← Real.norm_eq_abs]
  exact h1.trans h2

namespace BoundarySupplyCore

variable (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
  ζ Λz W g δn n B oM)

theorem edgeCutoff_eq_one (hΔ : 0 < Δ) (j : S.EdgeIdx) (q : W.pieceInterior ⊤)
    (hd : letI := inducedMetricSpace S.completion.metric; dist q j.1 < 100 * Δ * S.rho j.1)
    (hη : |S.edgeEta j.1 q| < 8 * Δ) (ht : S.edgeHeightRaw q ≤ 8 * Δ) :
    S.edgeCutoffW j q.val = 1 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hmem : q.val ∈ S.edgeDomW j := ⟨q, mem_ball.mpr hd, rfl⟩
  have hη' : ‖S.edgeCoordW j q.val‖ < 8 * Δ := by
    rw [S.norm_edgeCoordW_val]
    exact hη
  rw [S.edgeCutoffW_identity hΔ j q.val hmem hη', S.edgeHeightW_val]
  have h0 : cfsRamp edgeTransition 8 9 (S.edgeHeightRaw q / Δ) = 0 := by
    refine cfsRamp_eq_zero (fun y hy => edgeTransition_eq_zero hy) (by norm_num) ?_
    rw [div_le_iff₀ hΔ]
    exact ht
  rw [h0, sub_zero]

theorem edgeBMarker_eq_one (hΔ : 0 < Δ) (j : S.EdgeIdx) (q : W.pieceInterior ⊤)
    (hd : letI := inducedMetricSpace S.completion.metric; dist q j.1 < 100 * Δ * S.rho j.1)
    (hη : |S.edgeEta j.1 q| < 8 * Δ) (ht3 : 3 / 10 * Δ ≤ S.edgeHeightRaw q)
    (ht : S.edgeHeightRaw q ≤ 8 * Δ) :
    (letI := inducedMetricSpace S.completion.metric
     letI := S.completion.complete
     S.family.edgeBMarker q) = 1 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hζ := S.edgeCutoff_eq_one hΔ j q hd hη ht
  rw [S.edgeCutoffW_val] at hζ
  have hsum : 1 ≤ S.family.edgeBSum q := by
    unfold LocalChartFamilyWithEdgeFamilyOn.edgeBSum
    have h := Finset.single_le_sum
      (f := fun i : S.family.edgeB.finite_centres.toFinset => S.family.edgeB.cutoff i.1 q)
      (fun i _ => (S.family.edgeB.cutoff_mem_Icc hΔ i.1 q).1) (Finset.mem_univ j)
    rw [hζ] at h
    exact h
  have h3 : 3 / 10 ≤ S.family.edgeBHeight q / Δ := by
    rw [le_div_iff₀ hΔ]
    exact ht3
  have hH : cgpEdgeH (S.family.edgeBHeight q / Δ) = 1 := by
    rw [cgpEdgeH_eq_of_le h3]
    have h0 : cfsRamp edgeTransition 8 9 (S.family.edgeBHeight q / Δ) = 0 := by
      refine cfsRamp_eq_zero (fun y hy => edgeTransition_eq_zero hy) (by norm_num) ?_
      rw [div_le_iff₀ hΔ]
      exact ht
    rw [h0, sub_zero]
  unfold LocalChartFamilyWithEdgeFamilyOn.edgeBMarker
  rw [hH, one_mul]
  exact cfsRamp_eq_one (fun y hy => edgeTransition_eq_one hy) (by norm_num) hsum

theorem heightCoord_boundaryOriginalMap (q : W.pieceInterior ⊤) :
    S.heightCoord (S.boundaryOriginalMap q.val) =
      (letI := inducedMetricSpace S.completion.metric
       letI := S.completion.complete
       S.family.edgeBMarker q * S.family.edgeB.smoothing q) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hE := S.boundaryOriginalMap_edgePrime_formula q
  have hrq := S.rho_pos q.val
  unfold heightCoord
  simp only [blockVectorCLM_apply, hE]
  change ((S.rho q.val * S.family.edgeBMarker q) • planeAxis (S.family.edgeBHeight q))
    0 = _
  rw [planeAxis_apply]
  unfold LocalChartFamilyWithEdgeFamilyOn.edgeBHeight
  simp only [PiLp.smul_apply, PiLp.single_apply, ite_true, smul_eq_mul, mul_one]
  field_simp

def edgeRatio (j : S.EdgeIdx) :
    BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →L[ℝ] ℝ :=
  (S.rho j.1)⁻¹ • (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ).comp (S.edgeVector j)

theorem abs_proj_edgeVector_le (j : S.EdgeIdx)
    (z : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    |EuclideanSpace.proj (0 : Fin 2) (S.edgeVector j z)| ≤ ‖z‖ := by
  have h := DifferentialGeometry.Geometry.Collapse.abs_proj_blockVector_le
    (κ := S.IntTag ⊕ Fin S.boundaryCollar.cusp.count) (Sum.inl (.inr (.inr (.inl j)))) z
  unfold edgeVector
  exact h

theorem abs_edgeRatio_le (j : S.EdgeIdx)
    (z : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    |S.edgeRatio j z| ≤ ‖z‖ / S.rho j.1 := by
  have hr := S.rho_pos j.1
  unfold edgeRatio
  simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  rw [abs_mul, abs_of_pos (inv_pos.mpr hr), ← div_eq_inv_mul, div_le_div_iff_of_pos_right hr]
  exact S.abs_proj_edgeVector_le j z

theorem edgeRatio_boundaryOriginalMap (j : S.EdgeIdx) (q : W.pieceInterior ⊤) :
    S.edgeRatio j (S.boundaryOriginalMap q.val) =
      (letI := inducedMetricSpace S.completion.metric
       letI := S.completion.complete
       S.edgeCutoffW j q.val * S.family.edgeB.coord j.1 q) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hr := S.rho_pos j.1
  have h := (S.edgeBlock_boundaryOriginalMap j q.val).1
  rw [S.edgeCoordW_val] at h
  unfold edgeRatio
  simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  change (S.rho j.1)⁻¹ * (S.edgeVector j (S.boundaryOriginalMap q.val)) 0 = _
  rw [h]
  simp only [PiLp.smul_apply, DifferentialGeometry.Geometry.Collapse.planeAxis_apply_zero, smul_eq_mul]
  field_simp

def edgeSmoothing : W.pieceInterior ⊤ → ℝ :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  S.family.edgeB.smoothing

theorem edgeHeightRaw_eq (z : W.pieceInterior ⊤) :
    S.edgeHeightRaw z = S.edgeSmoothing z / S.rho z.val :=
  rfl

theorem heightCoord_boundaryOriginalMap_le (q : W.pieceInterior ⊤) :
    S.heightCoord (S.boundaryOriginalMap q.val) ≤ S.edgeSmoothing q := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  rw [S.heightCoord_boundaryOriginalMap]
  have h1 := (S.family.edgeBMarker_mem_Icc q).2
  have h2 := S.family.edgeB.smoothing_nonneg q
  exact mul_le_of_le_one_left h2 h1

def edgeRegion (j : S.EdgeIdx) : Set (W.pieceInterior ⊤) :=
  letI := inducedMetricSpace S.completion.metric
  {z | z ∈ ball j.1 (100 * Δ * S.rho j.1) ∧ |S.edgeEta j.1 z| < 8 * Δ ∧
    3 / 10 * Δ < S.edgeHeightRaw z ∧ S.edgeHeightRaw z < 8 * Δ}

theorem isOpen_edgeRegion (j : S.EdgeIdx) : IsOpen (S.edgeRegion j) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  have hη : IsOpen (ball j.1 (100 * Δ * S.rho j.1) ∩
      S.family.edgeB.coord j.1 ⁻¹' Ioo (-(8 * Δ)) (8 * Δ)) :=
    (S.family.edgeB.contMDiffOn_coord hj).continuousOn.isOpen_inter_preimage isOpen_ball
      isOpen_Ioo
  have ht : IsOpen (S.edgeHeightRaw ⁻¹' Ioo (3 / 10 * Δ) (8 * Δ)) :=
    isOpen_Ioo.preimage S.family.continuous_edgeBHeight
  convert hη.inter ht using 1
  ext z
  simp only [edgeRegion, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioo, abs_lt,
    S.edgeEta_eq_coord j z]
  tauto

theorem heightCoord_boundaryOriginalMap_eq (hΔ : 0 < Δ) (j : S.EdgeIdx)
    {z : W.pieceInterior ⊤} (hz : z ∈ S.edgeRegion j) :
    S.heightCoord (S.boundaryOriginalMap z.val) = S.edgeSmoothing z := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  obtain ⟨hd, hη, h3, h8⟩ := hz
  have hm := S.edgeBMarker_eq_one hΔ j z (mem_ball.mp hd) hη h3.le h8.le
  rw [S.heightCoord_boundaryOriginalMap, hm, one_mul]
  rfl

theorem edgeRatio_boundaryOriginalMap_eq (hΔ : 0 < Δ) (j : S.EdgeIdx)
    {z : W.pieceInterior ⊤} (hz : z ∈ S.edgeRegion j) :
    S.edgeRatio j (S.boundaryOriginalMap z.val) = S.edgeEta j.1 z := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  obtain ⟨hd, hη, h3, h8⟩ := hz
  have hζ := S.edgeCutoff_eq_one hΔ j z (mem_ball.mp hd) hη h8.le
  rw [S.edgeRatio_boundaryOriginalMap, hζ, one_mul, S.edgeEta_eq_coord j z]

end BoundarySupplyCore

end DifferentialGeometry.Geometry.Collapse
