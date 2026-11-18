module

public import DifferentialGeometry.Geometry.Fibration.FreezeScale
public import DifferentialGeometry.Analysis.Real.SqrtBounds
public import DifferentialGeometry.Geometry.Fibration.StageChain
public import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeRimBlocks
public import DifferentialGeometry.Analysis.Estimates.DivisionPerturbation

@[expose] public section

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

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem mvfderiv_clm_comp_apply_of_mdifferentiableAt (ℓ : F →L[ℝ] G) {f : M → F} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f x) (v : TangentSpace I x) :
    mvfderiv I (fun y => ℓ (f y)) x v = ℓ (mvfderiv I f x v) := by
  have hh := _root_.mvfderiv_comp_apply x ℓ.differentiableAt.mdifferentiableAt hf v
  rw [mvfderiv_eq_fderiv, ℓ.fderiv] at hh
  exact hh

theorem mvfderiv_congr_of_eventuallyEq {f f' : M → F} {x : M} (h : f =ᶠ[𝓝 x] f') :
    mvfderiv I f x = mvfderiv I f' x := by
  unfold mvfderiv
  rw [h.mfderiv_eq, h.eq_of_nhds]
  rfl

end Calculus

theorem proj_planeAxis (t : ℝ) : EuclideanSpace.proj (0 : Fin 2) (planeAxis t) = t := by
  simp [planeAxis_apply]

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private theorem mvfderiv_proj_block_sub_le_EDPE {κ : Type*} [Fintype κ] (i : κ)
    {f f' : M → BlockSpace (fun _ : κ => ℝ²)} {p : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, BlockSpace (fun _ : κ => ℝ²)) f p)
    (hf' : MDifferentiableAt I 𝓘(ℝ, BlockSpace (fun _ : κ => ℝ²)) f' p)
    (W : TangentSpace I p) :
    |mvfderiv I (fun y => EuclideanSpace.proj (0 : Fin 2)
        (blockVectorCLM (V := fun _ : κ => ℝ²) i (f y))) p W -
      mvfderiv I (fun y => EuclideanSpace.proj (0 : Fin 2)
        (blockVectorCLM (V := fun _ : κ => ℝ²) i (f' y))) p W| ≤
      ‖mvfderiv I f p W - mvfderiv I f' p W‖ := by
  have h1 := mvfderiv_clm_comp_apply_of_mdifferentiableAt ((EuclideanSpace.proj (0 : Fin 2)).comp
    (blockVectorCLM (V := fun _ : κ => ℝ²) i)) hf W
  have h2 := mvfderiv_clm_comp_apply_of_mdifferentiableAt ((EuclideanSpace.proj (0 : Fin 2)).comp
    (blockVectorCLM (V := fun _ : κ => ℝ²) i)) hf' W
  simp only [ContinuousLinearMap.comp_apply] at h1 h2
  rw [h1, h2, ← map_sub, ← map_sub]
  exact abs_proj_blockVector_le i _

end

private theorem abs_inv_mul_sub_le_EDPE {r a b Hd q : ℝ} (hr : 0 < r)
    (h : |a - r * b| ≤ Hd * q) : |r⁻¹ * a - b| ≤ Hd * (r⁻¹ * q) := by
  have heq : r⁻¹ * a - b = r⁻¹ * (a - r * b) := by
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hr)]
  exact (mul_le_mul_of_nonneg_left h (inv_pos.mpr hr).le).trans_eq (mul_left_comm _ _ _)

section Family

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

local instance instMetricN_EDPE
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedN_EDPE
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricC_EDPE
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

theorem globalMap_heightAxis
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (p : X) :
    EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero
        (cgpGlobalMap P.toLocalChartFamily P.zero p)) =
      cgpEdgeMarker P.toLocalChartFamily p * P.edge.smoothing p := by
  change EuclideanSpace.proj (0 : Fin 2) ((ρ p * cgpEdgeMarker P.toLocalChartFamily p) •
    planeAxis (cgpHeight P.toLocalChartFamily p)) = _
  rw [map_smul, proj_planeAxis, smul_eq_mul, cgpHeight]
  have := hρ p
  field_simp

theorem globalMap_edgeAxis
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (j : P.edge.finite_centres.toFinset) (p : X) :
    EuclideanSpace.proj (0 : Fin 2) (gafEdgeVector P.toLocalChartFamily P.zero j
        (cgpGlobalMap P.toLocalChartFamily P.zero p)) =
      ρ j.1 * P.edge.cutoff j.1 p * P.edge.coord j.1 p := by
  rw [(gafEdge_block P.toLocalChartFamily P.zero j p).1, map_smul, proj_planeAxis,
    smul_eq_mul]

theorem edge_cutoff_eq_one
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΔ : 0 < Δ) {j : X} (hj : j ∈ P.edge.centres) {p : X} (hp : p ∈ ball j (100 * Δ * ρ j))
    (hη : |P.edge.coord j p| < 8 * Δ) (ht : P.edge.smoothing p / ρ p ≤ 8 * Δ) :
    P.edge.cutoff j p = 1 := by
  rw [edge_identity P.toLocalChartFamily hj hp hη hΔ]
  have h0 : cfsRamp edgeTransition 8 9 (cgpHeight P.toLocalChartFamily p / Δ) = 0 := by
    refine cfsRamp_eq_zero (fun y hy => edgeTransition_eq_zero hy) (by norm_num) ?_
    rw [cgpHeight, div_le_iff₀ hΔ]
    linarith
  rw [h0, sub_zero]

theorem edgeMarker_eq_one
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΔ : 0 < Δ) {j : X} (hj : j ∈ P.edge.centres) {p : X} (hp : p ∈ ball j (100 * Δ * ρ j))
    (hη : |P.edge.coord j p| < 8 * Δ) (ht3 : 3 / 10 * Δ ≤ P.edge.smoothing p / ρ p)
    (ht : P.edge.smoothing p / ρ p ≤ 8 * Δ) :
    cgpEdgeMarker P.toLocalChartFamily p = 1 := by
  have hζ := edge_cutoff_eq_one P hΔ hj hp hη ht
  have hsum : 1 ≤ cgpEdgeSum P.toLocalChartFamily p := by
    unfold cgpEdgeSum
    have hjF : j ∈ P.edge.finite_centres.toFinset := (Set.Finite.mem_toFinset _).mpr hj
    have h := Finset.single_le_sum (f := fun i : P.edge.finite_centres.toFinset =>
      P.edge.cutoff i.1 p) (fun i _ => (cgpEdgeCutoff_mem_Icc P.toLocalChartFamily hΔ i.1 p).1)
      (Finset.mem_univ ⟨j, hjF⟩)
    simp only at h
    rw [hζ] at h
    exact h
  have hH : cgpEdgeH (cgpHeight P.toLocalChartFamily p / Δ) = 1 := by
    have h3 : 3 / 10 ≤ cgpHeight P.toLocalChartFamily p / Δ := by
      rw [cgpHeight, le_div_iff₀ hΔ]
      linarith
    rw [cgpEdgeH_eq_of_le h3]
    have h0 : cfsRamp edgeTransition 8 9 (cgpHeight P.toLocalChartFamily p / Δ) = 0 := by
      refine cfsRamp_eq_zero (fun y hy => edgeTransition_eq_zero hy) (by norm_num) ?_
      rw [cgpHeight, div_le_iff₀ hΔ]
      linarith
    rw [h0, sub_zero]
  rw [cgpEdgeMarker, hH, one_mul]
  exact cfsRamp_eq_one (fun y hy => edgeTransition_eq_one hy) (by norm_num) hsum

theorem isOpen_edgeBand
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    {j : X} (hj : j ∈ P.edge.centres) (a a' c' : ℝ) :
    IsOpen {p | p ∈ ball j (100 * Δ * ρ j) ∧ |P.edge.coord j p| < a ∧
      a' < P.edge.smoothing p / ρ p ∧ P.edge.smoothing p / ρ p < c'} := by
  have hη : IsOpen (ball j (100 * Δ * ρ j) ∩ P.edge.coord j ⁻¹' Ioo (-a) a) :=
    (P.edge.contMDiffOn_coord hj).continuousOn.isOpen_inter_preimage isOpen_ball isOpen_Ioo
  have ht : IsOpen ((fun p => P.edge.smoothing p / ρ p) ⁻¹' Ioo a' c') :=
    isOpen_Ioo.preimage (continuous_cgpHeight P.toLocalChartFamily)
  convert hη.inter ht using 1
  ext p
  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioo, abs_lt]
  tauto

theorem scale_ratio_ball
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) {j p : X} (hp : p ∈ ball j (100 * Δ * ρ j)) :
    |ρ p / ρ j - 1| ≤ 100 * Δ * Λ := by
  exact Metric.abs_div_sub_one_le_of_dist_lt hρ hΛ (fun x y => by
    have h := P.lipschitz_scale.dist_le_mul x y
    rwa [Real.coe_toNNReal _ hΛ, Real.dist_eq] at h)
    (show dist p j < 100 * Δ * ρ j from hp)

end Family

namespace StageChain

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}
  {P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

local instance instMetricN_EDPE'
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedN_EDPE'
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricC_EDPE'
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

theorem accuracy_order (C : StageChain P Kj Ξ Γ S eg c cw) :
    0 < c 0 ∧ c 0 < c 1 ∧ c 1 < c 2 := by
  obtain ⟨hnum, hv₁, -, -, -, -, hv₂, -, -, -, -, hv₃, -, -⟩ := C.conditions.numbers
  obtain ⟨hΞ₀, hS₀, -, -⟩ := hnum 0
  obtain ⟨hΞ₁, hS₁, -, -⟩ := hnum 1
  obtain ⟨hΞ₂, hS₂, -, -⟩ := hnum 2
  have h0 : 0 < c 0 := by
    have : 0 < 5 / 3 * Ξ 0 * S 0 := by positivity
    linarith
  have h1 : c 0 < c 1 := by
    have : 0 < 5 / 3 * Ξ 1 * S 1 := by positivity
    have : 0 < (1 + Ξ 1) * c 0 := mul_pos (by linarith) h0
    linarith
  have h2 : c 1 < c 2 := by
    have : 0 < 5 / 3 * Ξ 2 * S 2 := by positivity
    have : 0 < (1 + Ξ 2) * c 1 := mul_pos (by linarith) (by linarith)
    linarith
  exact ⟨h0, h1, h2⟩

theorem contMDiff_height_scale_and_normalized_coordinates (C : StageChain P Kj Ξ Γ S eg c cw) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (fun p => EuclideanSpace.proj (0 : Fin 2)
      (gafHeightVector P.toLocalChartFamily P.zero (C.E p))) ∧
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ C.scale ∧ (∀ p, 0 < C.scale p) ∧
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (fun p => EuclideanSpace.proj (0 : Fin 2)
      (gafHeightVector P.toLocalChartFamily P.zero (C.E p)) / C.scale p) ∧
    ∀ j : P.edge.finite_centres.toFinset, ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (fun p =>
      EuclideanSpace.proj (0 : Fin 2) (gafEdgeVector P.toLocalChartFamily P.zero j (C.E p)) /
        ρ j.1) := by
  have hE := C.stage_smooth.2.2
  have hA : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (fun p => EuclideanSpace.proj (0 : Fin 2)
      (gafHeightVector P.toLocalChartFamily P.zero (C.E p))) :=
    ((EuclideanSpace.proj (0 : Fin 2)).comp
      (gafHeightVector P.toLocalChartFamily P.zero)).contDiff.contMDiff.comp hE
  have hs : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ C.scale :=
    (gafScaleMarker P.toLocalChartFamily P.zero).contDiff.contMDiff.comp hE
  refine ⟨hA, hs, fun p => (C.scale_pos p).2, hA.div₀ hs fun p => (C.scale_pos p).2.ne',
    fun j => ?_⟩
  exact (((EuclideanSpace.proj (0 : Fin 2)).comp
    (gafEdgeVector P.toLocalChartFamily P.zero j)).contDiff.contMDiff.comp hE).div_const _

theorem heightAxis_value (C : StageChain P Kj Ξ Γ S eg c cw) (p : X) :
    |EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero (C.E p)) -
        cgpEdgeMarker P.toLocalChartFamily p * P.edge.smoothing p| < c 2 * ρ p ∧
      EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero (C.E p)) <
        P.edge.smoothing p + c 2 * ρ p := by
  have hb := abs_proj_blockVector_le (cgpEdgeTag P.toLocalChartFamily P.zero)
    (C.E p - cgpGlobalMap P.toLocalChartFamily P.zero p)
  have herr := C.stage_error_lt.2.2 p
  have h1 : |EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero (C.E p)) -
      cgpEdgeMarker P.toLocalChartFamily p * P.edge.smoothing p| < c 2 * ρ p := by
    rw [← globalMap_heightAxis P p, ← map_sub, ← map_sub]
    exact lt_of_le_of_lt hb herr
  refine ⟨h1, ?_⟩
  have hz := cgpEdgeMarker_mem_Icc P.toLocalChartFamily p
  have hF := P.edge.smoothing_nonneg p
  have hzF : cgpEdgeMarker P.toLocalChartFamily p * P.edge.smoothing p ≤ P.edge.smoothing p := by
    nlinarith [hz.2]
  have := (abs_lt.mp h1).2
  linarith

theorem edgeAxis_value (C : StageChain P Kj Ξ Γ S eg c cw)
    (j : P.edge.finite_centres.toFinset) (p : X) :
    |EuclideanSpace.proj (0 : Fin 2) (gafEdgeVector P.toLocalChartFamily P.zero j (C.E p)) -
        ρ j.1 * P.edge.cutoff j.1 p * P.edge.coord j.1 p| < c 2 * ρ p ∧
      (p ∈ ball j.1 (100 * Δ * ρ j.1) → |P.edge.coord j.1 p| < 8 * Δ →
        P.edge.smoothing p / ρ p ≤ 8 * Δ →
        |EuclideanSpace.proj (0 : Fin 2) (gafEdgeVector P.toLocalChartFamily P.zero j (C.E p)) /
            ρ j.1 - P.edge.coord j.1 p| < c 2 * (ρ p / ρ j.1) ∧
        |EuclideanSpace.proj (0 : Fin 2) (gafEdgeVector P.toLocalChartFamily P.zero j (C.E p)) /
            ρ j.1 - P.edge.coord j.1 p| < 5 / 4 * c 2) := by
  obtain ⟨hΛ, hΔ, -, -, hLΛ, -⟩ := C.conditions.std
  have hΔ0 : 0 < Δ := by linarith
  have hb := abs_proj_blockVector_le (cgpEdgeBlockTag P.toLocalChartFamily P.zero j)
    (C.E p - cgpGlobalMap P.toLocalChartFamily P.zero p)
  have herr := C.stage_error_lt.2.2 p
  have h1 : |EuclideanSpace.proj (0 : Fin 2) (gafEdgeVector P.toLocalChartFamily P.zero j (C.E p)) -
      ρ j.1 * P.edge.cutoff j.1 p * P.edge.coord j.1 p| < c 2 * ρ p := by
    rw [← globalMap_edgeAxis P j p, ← map_sub, ← map_sub]
    exact lt_of_le_of_lt hb herr
  refine ⟨h1, fun hp hη ht => ?_⟩
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  have hζ := edge_cutoff_eq_one P hΔ0 hj hp hη ht
  rw [hζ, mul_one] at h1
  have hrj := hρ j.1
  have hrw : EuclideanSpace.proj (0 : Fin 2) (gafEdgeVector P.toLocalChartFamily P.zero j (C.E p)) /
      ρ j.1 - P.edge.coord j.1 p = (EuclideanSpace.proj (0 : Fin 2)
        (gafEdgeVector P.toLocalChartFamily P.zero j (C.E p)) - ρ j.1 * P.edge.coord j.1 p) /
          ρ j.1 := by
    field_simp
  have h2 : |EuclideanSpace.proj (0 : Fin 2) (gafEdgeVector P.toLocalChartFamily P.zero j (C.E p)) /
      ρ j.1 - P.edge.coord j.1 p| < c 2 * (ρ p / ρ j.1) := by
    rw [hrw, abs_div, abs_of_pos hrj, div_lt_iff₀ hrj]
    calc _ < c 2 * ρ p := h1
      _ = c 2 * (ρ p / ρ j.1) * ρ j.1 := by field_simp
  refine ⟨h2, lt_of_lt_of_le h2 ?_⟩
  have hq := scale_ratio_ball P hΛ hp
  have hc := (C.accuracy_order)
  have hq1 : ρ p / ρ j.1 ≤ 5 / 4 := by
    have := (abs_le.mp hq).2
    nlinarith
  have hc2 : 0 ≤ c 2 := by linarith [hc.1, hc.2.1, hc.2.2]
  have := mul_le_mul_of_nonneg_left hq1 hc2
  linarith

theorem globalMap_smooth (C : StageChain P Kj Ξ Γ S eg c cw) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞
      (cgpGlobalMap P.toLocalChartFamily P.zero) := by
  obtain ⟨hΛ, hΔ, hμ, hτ, hLΛ, -, he, -⟩ := C.conditions.std
  have hΔΛ : 100 * Δ * Λ ≤ 1 / 100 := by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Δ) hΛ]
  exact rowE P.toLocalChartFamilyE P.zero hΛ (by linarith) hμ hτ hΔΛ (by linarith)

theorem derivative (C : StageChain P Kj Ξ Γ S eg c cw) :
    ∃ Hd : ℝ, Hd < c 2 ∧
      (∀ p (W : TangentSpace 𝓘(ℝ, E3) p),
        |mvfderiv 𝓘(ℝ, E3) (fun y => EuclideanSpace.proj (0 : Fin 2)
            (gafHeightVector P.toLocalChartFamily P.zero (C.E y))) p W -
          mvfderiv 𝓘(ℝ, E3) (fun y => cgpEdgeMarker P.toLocalChartFamily y * P.edge.smoothing y)
            p W| ≤ Hd * Real.sqrt (g.inner p W W)) ∧
      (∀ (j : P.edge.finite_centres.toFinset) p (W : TangentSpace 𝓘(ℝ, E3) p),
        |mvfderiv 𝓘(ℝ, E3) (fun y => EuclideanSpace.proj (0 : Fin 2)
            (gafEdgeVector P.toLocalChartFamily P.zero j (C.E y))) p W -
          mvfderiv 𝓘(ℝ, E3) (fun y => ρ j.1 * P.edge.cutoff j.1 y * P.edge.coord j.1 y) p W| ≤
          Hd * Real.sqrt (g.inner p W W)) ∧
      (∀ (j : P.edge.finite_centres.toFinset) p, p ∈ ball j.1 (100 * Δ * ρ j.1) →
        |P.edge.coord j.1 p| < 8 * Δ → 3 / 10 * Δ < P.edge.smoothing p / ρ p →
        P.edge.smoothing p / ρ p < 8 * Δ → ∀ W : TangentSpace 𝓘(ℝ, E3) p,
        |mvfderiv 𝓘(ℝ, E3) (fun y => EuclideanSpace.proj (0 : Fin 2)
            (gafHeightVector P.toLocalChartFamily P.zero (C.E y))) p W -
          mvfderiv 𝓘(ℝ, E3) P.edge.smoothing p W| ≤ Hd * Real.sqrt (g.inner p W W)) ∧
      ∀ (j : P.edge.finite_centres.toFinset) p, p ∈ ball j.1 (100 * Δ * ρ j.1) →
        |P.edge.coord j.1 p| < 8 * Δ → P.edge.smoothing p / ρ p < 8 * Δ →
        ∀ W : TangentSpace 𝓘(ℝ, E3) p,
        |mvfderiv 𝓘(ℝ, E3) (fun y => EuclideanSpace.proj (0 : Fin 2)
            (gafEdgeVector P.toLocalChartFamily P.zero j (C.E y)) / ρ j.1) p W -
          mvfderiv 𝓘(ℝ, E3) (P.edge.coord j.1) p W| ≤
          Hd * Real.sqrt ((ρ j.1)⁻¹ ^ 2 * g.inner p W W) := by
  have hΔ0 : 0 < Δ := lt_of_lt_of_le zero_lt_one C.conditions.std.2.1
  obtain ⟨Hd, hHd, hder⟩ := C.stage_derivative_lt.2.2
  have hE := C.stage_smooth.2.2
  have hF := C.globalMap_smooth
  have hA : ∀ p (W : TangentSpace 𝓘(ℝ, E3) p),
      |mvfderiv 𝓘(ℝ, E3) (fun y => EuclideanSpace.proj (0 : Fin 2)
          (gafHeightVector P.toLocalChartFamily P.zero (C.E y))) p W -
        mvfderiv 𝓘(ℝ, E3) (fun y => EuclideanSpace.proj (0 : Fin 2)
          (gafHeightVector P.toLocalChartFamily P.zero
            (cgpGlobalMap P.toLocalChartFamily P.zero y))) p W| ≤
        Hd * Real.sqrt (g.inner p W W) := by
    intro p W
    exact (mvfderiv_proj_block_sub_le_EDPE (cgpEdgeTag P.toLocalChartFamily P.zero)
      ((hE p).mdifferentiableAt (by simp)) ((hF p).mdifferentiableAt (by simp)) W).trans
      (hder p W)
  have hU : ∀ (j : P.edge.finite_centres.toFinset) p (W : TangentSpace 𝓘(ℝ, E3) p),
      |mvfderiv 𝓘(ℝ, E3) (fun y => EuclideanSpace.proj (0 : Fin 2)
          (gafEdgeVector P.toLocalChartFamily P.zero j (C.E y))) p W -
        mvfderiv 𝓘(ℝ, E3) (fun y => EuclideanSpace.proj (0 : Fin 2)
          (gafEdgeVector P.toLocalChartFamily P.zero j
            (cgpGlobalMap P.toLocalChartFamily P.zero y))) p W| ≤
        Hd * Real.sqrt (g.inner p W W) := by
    intro j p W
    exact (mvfderiv_proj_block_sub_le_EDPE (cgpEdgeBlockTag P.toLocalChartFamily P.zero j)
      ((hE p).mdifferentiableAt (by simp)) ((hF p).mdifferentiableAt (by simp)) W).trans
      (hder p W)
  have hAfun : (fun y => EuclideanSpace.proj (0 : Fin 2)
      (gafHeightVector P.toLocalChartFamily P.zero (cgpGlobalMap P.toLocalChartFamily P.zero y))) =
      fun y => cgpEdgeMarker P.toLocalChartFamily y * P.edge.smoothing y :=
    funext fun y => globalMap_heightAxis P y
  have hUfun : ∀ j : P.edge.finite_centres.toFinset, (fun y => EuclideanSpace.proj (0 : Fin 2)
      (gafEdgeVector P.toLocalChartFamily P.zero j (cgpGlobalMap P.toLocalChartFamily P.zero y))) =
      fun y => ρ j.1 * P.edge.cutoff j.1 y * P.edge.coord j.1 y :=
    fun j => funext fun y => globalMap_edgeAxis P j y
  refine ⟨Hd, hHd, fun p W => ?_, fun j p W => ?_, fun j p hp hη ht3 ht8 W => ?_,
    fun j p hp hη ht8 W => ?_⟩
  · rw [← hAfun]
    exact hA p W
  · rw [← hUfun j]
    exact hU j p W
  · have hj := (Set.Finite.mem_toFinset _).mp j.2
    have hopen := isOpen_edgeBand P hj (8 * Δ) (3 / 10 * Δ) (8 * Δ)
    have hev : (fun y => cgpEdgeMarker P.toLocalChartFamily y * P.edge.smoothing y) =ᶠ[𝓝 p]
        P.edge.smoothing := by
      filter_upwards [hopen.mem_nhds ⟨hp, hη, ht3, ht8⟩] with y hy
      rw [edgeMarker_eq_one P hΔ0 hj hy.1 hy.2.1 hy.2.2.1.le hy.2.2.2.le, one_mul]
    rw [← mvfderiv_congr_of_eventuallyEq hev, ← hAfun]
    exact hA p W
  · have hj := (Set.Finite.mem_toFinset _).mp j.2
    have hopen := isOpen_edgeBand P hj (8 * Δ) (-1) (8 * Δ)
    have ht0 : (-1 : ℝ) < P.edge.smoothing p / ρ p :=
      lt_of_lt_of_le (by norm_num) (div_nonneg (P.edge.smoothing_nonneg p) (hρ p).le)
    have hev : (fun y => ρ j.1 * P.edge.cutoff j.1 y * P.edge.coord j.1 y) =ᶠ[𝓝 p]
        fun y => ρ j.1 * P.edge.coord j.1 y := by
      filter_upwards [hopen.mem_nhds ⟨hp, hη, ht0, ht8⟩] with y hy
      rw [edge_cutoff_eq_one P hΔ0 hj hy.1 hy.2.1 hy.2.2.2.le, mul_one]
    have hηd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (P.edge.coord j.1) p :=
      ((P.edge.contMDiffOn_coord hj).contMDiffAt (isOpen_ball.mem_nhds hp)).mdifferentiableAt
        (by simp)
    have hud : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun y => EuclideanSpace.proj (0 : Fin 2)
        (gafEdgeVector P.toLocalChartFamily P.zero j (C.E y))) p :=
      ((((EuclideanSpace.proj (0 : Fin 2)).comp
        (gafEdgeVector P.toLocalChartFamily P.zero j)).contDiff.contMDiff.comp hE)
          p).mdifferentiableAt (by simp)
    have h1 := hU j p W
    rw [hUfun j, mvfderiv_congr_of_eventuallyEq hev, DifferentialGeometry.mvfderiv_const_mul _ _ hηd] at h1
    have hdiv : mvfderiv 𝓘(ℝ, E3)
        (fun y => EuclideanSpace.proj (0 : Fin 2)
          (gafEdgeVector P.toLocalChartFamily P.zero j (C.E y)) / ρ j.1) p W =
        (ρ j.1)⁻¹ * mvfderiv 𝓘(ℝ, E3)
          (fun y => EuclideanSpace.proj (0 : Fin 2)
            (gafEdgeVector P.toLocalChartFamily P.zero j (C.E y))) p W := by
      simpa only [div_eq_inv_mul] using
        DifferentialGeometry.Geometry.Operator.mvfderiv_const_mul_apply
          (I := 𝓘(ℝ, E3)) (ρ j.1)⁻¹ W hud
    rw [hdiv, DifferentialGeometry.Analysis.Real.sqrt_inv_sq_mul (hρ j.1)]
    exact abs_inv_mul_sub_le_EDPE (hρ j.1) (by
      simpa only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] using h1)

theorem low_branch (C : StageChain P Kj Ξ Γ S eg c cw) (hc : c 2 < 1 / 100000) :
    (∀ p, P.edge.smoothing p / ρ p ≤ 7 / 2 * Δ →
      EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero (C.E p)) /
        C.scale p < 4 * Δ) ∧
    (∀ p, P.edge.smoothing p / ρ p < 3 / 10 * Δ →
      EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero (C.E p)) /
        C.scale p < 31 / 100 * Δ) ∧
    {p | P.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < C.scale p ∧
      EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero (C.E p)) /
        C.scale p ≤ 4 * Δ} =
      {p | EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero (C.E p)) /
        C.scale p ≤ 4 * Δ} := by
  obtain ⟨-, hΔ, -⟩ := C.conditions.std
  obtain ⟨hc0, hc01, hc12⟩ := C.accuracy_order
  have hc2 : 0 < c 2 := by linarith
  have hc1 : c 2 < 1 := by linarith
  have key : ∀ p (k k' : ℝ), P.edge.smoothing p / ρ p ≤ k * Δ →
      k * Δ + c 2 ≤ k' * Δ * (1 - c 2) → 0 ≤ k' * Δ →
      EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero (C.E p)) /
        C.scale p < k' * Δ := by
    intro p k k' ht hk hk'
    have hΔ0 : 0 < Δ := by linarith
    have hs : (1 - c 2) * ρ p < C.scale p := by
      have hlow := (abs_lt.mp (C.scale_pos p).1).1
      have hmul : (1 - c 2) * ρ p < (1 - c 0) * ρ p :=
        mul_lt_mul_of_pos_right (by linarith) (hρ p)
      have hlow' : (1 - c 0) * ρ p < C.scale p := by linarith
      exact hmul.trans hlow'
    exact DifferentialGeometry.Analysis.div_lt_of_lt_add_mul_of_le_mul_one_sub (c := c 2)
      (hρ p) hΔ0 hc2 hc1 hs (C.heightAxis_value p).2 ht hk hk'
  have h35 : ∀ p, P.edge.smoothing p / ρ p ≤ 7 / 2 * Δ →
      EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero (C.E p)) /
        C.scale p < 4 * Δ :=
    fun p ht => key p (7 / 2) 4 ht (by nlinarith) (by linarith)
  refine ⟨h35, fun p ht => key p (3 / 10) (31 / 100) ht.le (by nlinarith) (by linarith), ?_⟩
  ext p
  simp only [mem_union, mem_ofPred_eq]
  constructor
  · rintro (h | h)
    · exact (h35 p (by linarith)).le
    · exact h.2
  · intro h
    exact Or.inr ⟨(C.scale_pos p).2, h⟩

end StageChain

end DifferentialGeometry.Geometry.Collapse
