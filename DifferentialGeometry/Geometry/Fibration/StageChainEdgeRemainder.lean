module

public import DifferentialGeometry.Geometry.Fibration.ReplacementEdgeBall
public import DifferentialGeometry.Geometry.Fibration.StageChainMarkerPlateaus
public import DifferentialGeometry.Geometry.Fibration.StageChainEdgeLimit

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

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

theorem height_numbers {Δ r F A s c₀ c₂ a : ℝ} (hΔ : 1 ≤ Δ) (hr : 0 < r)
    (hc₀ : c₀ ≤ 1 / 512) (hc₂ : c₂ ≤ 1 / 512) (ha : a ≤ 36 / 10) (hF : F ≤ a * Δ * r)
    (hA : A < F + c₂ * r) (hs : (1 - c₀) * r < s) : A < 4 * Δ * s := by
  have h1 : 4 * Δ * ((1 - c₀) * r) ≤ 4 * Δ * s := mul_le_mul_of_nonneg_left hs.le (by positivity)
  have h2 : c₀ * r ≤ 1 / 512 * r := mul_le_mul_of_nonneg_right hc₀ hr.le
  have h3 : c₂ * r ≤ 1 / 512 * r := mul_le_mul_of_nonneg_right hc₂ hr.le
  have h4 : r ≤ Δ * r := by nlinarith
  have h5 : Δ * (c₀ * r) ≤ Δ * (1 / 512 * r) := mul_le_mul_of_nonneg_left h2 (by linarith)
  have h6 : a * (Δ * r) ≤ 36 / 10 * (Δ * r) := mul_le_mul_of_nonneg_right ha (by positivity)
  nlinarith

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

namespace StageChain

variable {P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem height_lt_of_low (C : StageChain P Kj Ξ Γ S eg c cw) {p : X}
    (ht : P.edge.smoothing p / ρ p ≤ 36 / 10 * Δ) :
    EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero (C.E p)) /
      C.scale p < 4 * Δ := by
  let C' := C
  obtain ⟨hstd, hnumbers, -, -, -, -, -, -, -⟩ := C'
  obtain ⟨-, hΔ, -⟩ := hstd
  obtain ⟨-, -, hc0, -, -, -, -, -, -, -, -, -, hc2, -⟩ := hnumbers
  have hrp := hρ p
  have hsp := (C.scale_pos p).2
  have hs : (1 - c 0) * ρ p < C.scale p := by
    have := (abs_lt.mp (C.scale_pos p).1).1
    linarith
  rw [div_lt_iff₀ hsp]
  have hF : P.edge.smoothing p ≤ 36 / 10 * Δ * ρ p := by
    rwa [div_le_iff₀ hrp] at ht
  exact height_numbers hΔ hrp hc0 hc2 le_rfl hF (C.heightAxis_value p).2 hs

theorem vertical_eq (C : StageChain P Kj Ξ Γ S eg c cw) :
    {p | P.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < C.scale p ∧
      EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero (C.E p)) /
        C.scale p ≤ 4 * Δ} =
    {p | EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero (C.E p)) /
        C.scale p ≤ 4 * Δ} := by
  let C' := C
  obtain ⟨hstd, -, -, -, -, -, -, -, -⟩ := C'
  obtain ⟨-, hΔ, -⟩ := hstd
  ext p
  simp only [mem_union, mem_ofPred_eq]
  constructor
  · rintro (h | h)
    · exact (C.height_lt_of_low (by linarith)).le
    · exact h.2
  · exact fun h => Or.inr ⟨(C.scale_pos p).2, h⟩

theorem fibre_constancy (C : StageChain P Kj Ξ Γ S eg c cw) {p p' : X}
    (h : C.E p = C.E p') :
    C.scale p = C.scale p' ∧
    EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero (C.E p)) /
        C.scale p =
      EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero (C.E p')) /
        C.scale p' ∧
    (p ∈ {p | P.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < C.scale p ∧
      EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero (C.E p)) /
        C.scale p ≤ 4 * Δ} ↔
      p' ∈ {p | P.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < C.scale p ∧
      EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero (C.E p)) /
        C.scale p ≤ 4 * Δ}) ∧
    ((∃ k : P.edge.finite_centres.toFinset,
        blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (.inr (.inr (.inl k))) (C.E p) = ρ k.1 ∧
        ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (.inr (.inr (.inl k))) (C.E p)‖ < 4 * Δ * ρ k.1) ↔
      ∃ k : P.edge.finite_centres.toFinset,
        blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (.inr (.inr (.inl k))) (C.E p') = ρ k.1 ∧
        ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (.inr (.inr (.inl k))) (C.E p')‖ < 4 * Δ * ρ k.1) := by
  have hs : C.scale p = C.scale p' := by
    change gafScaleMarker P.toLocalChartFamily P.zero (C.E p) =
      gafScaleMarker P.toLocalChartFamily P.zero (C.E p')
    rw [h]
  have hT : EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero (C.E p)) /
        C.scale p =
      EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero (C.E p')) /
        C.scale p' := by
    rw [h, hs]
  refine ⟨hs, hT, ?_, by rw [h]⟩
  rw [C.vertical_eq]
  simp only [mem_ofPred_eq]
  rw [hT]

theorem edge_vector_lt (C : StageChain P Kj Ξ Γ S eg c cw)
    (j : P.edge.finite_centres.toFinset) {q : X} (hball : q ∈ ball j.1 (100 * Δ * ρ j.1))
    (hζ : P.edge.cutoff j.1 q = 1) :
    ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inr (.inl j))) (C.E q)‖ < (|P.edge.coord j.1 q| + 10001 / 5120000) * ρ j.1 := by
  let C' := C
  obtain ⟨hstd, hnumbers, -, -, -, -, -, -, -⟩ := C'
  obtain ⟨hΛ, hΔ, -, -, hLΛ, -⟩ := hstd
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hc2, -⟩ := hnumbers
  have hc2pos : 0 < c 2 := by
    obtain ⟨h0, h1, h2⟩ := C.accuracy_order
    linarith
  have hrj := hρ j.1
  have hρq : ρ q ≤ (1 + 1 / 10000) * ρ j.1 := by
    have h1 := (abs_le.mp (scale_ratio_ball P hΛ hball)).2
    have h2 : 100 * Δ * Λ ≤ 1 / 10000 := by nlinarith
    have h4 : ρ q / ρ j.1 ≤ 1 + 1 / 10000 := by linarith
    rwa [div_le_iff₀ hrj] at h4
  have hk : c 2 * ρ q ≤ 10001 / 5120000 * ρ j.1 := by
    have h1 := mul_le_mul_of_nonneg_left hρq hc2pos.le
    have h2 : c 2 * ((1 + 1 / 10000) * ρ j.1) ≤ 1 / 512 * ((1 + 1 / 10000) * ρ j.1) :=
      mul_le_mul_of_nonneg_right hc2 (by positivity)
    linarith
  have herr := C.stage_error_lt.2.2 q
  have hblk := cgpGlobalMap_edgeBlock P.toLocalChartFamily P.zero j q
  have hv0 : ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inr (.inl j))) (cgpGlobalMap P.toLocalChartFamily P.zero q)‖ =
        |P.edge.coord j.1 q| * ρ j.1 := by
    rw [blockVectorCLM_apply]
    change ‖(cgpGlobalMap P.toLocalChartFamily P.zero q
      (cgpEdgeBlockTag P.toLocalChartFamily P.zero j)).fst‖ = _
    rw [hblk.1, hζ, mul_one, norm_smul, norm_planeAxis, Real.norm_eq_abs, abs_of_pos hrj, mul_comm]
  have hvd : ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inr (.inl j))) (C.E q) - blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily
        P.zero => ℝ²) (.inr (.inr (.inl j))) (cgpGlobalMap P.toLocalChartFamily P.zero q)‖ ≤
      ‖C.E q - cgpGlobalMap P.toLocalChartFamily P.zero q‖ := by
    rw [← map_sub]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (by simpa using mul_le_mul_of_nonneg_right (norm_blockVectorCLM_le _) (norm_nonneg _))
  have htri := norm_le_insert' (blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero =>
    ℝ²) (.inr (.inr (.inl j))) (C.E q)) (blockVectorCLM (V := fun _ : GlobalBlockIndex
      P.toLocalChartFamily P.zero => ℝ²) (.inr (.inr (.inl j)))
        (cgpGlobalMap P.toLocalChartFamily P.zero q))
  rw [hv0] at htri
  linarith

end StageChain

namespace StageChainWithPlanes

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem isOpen_edgeCandidate (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) :
    IsOpen ({x | EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero
        (C.toChain.E x)) / C.toChain.scale x < 4 * Δ} ∩
      {x | ∃ k : P.toLocalChartFamily.edge.finite_centres.toFinset,
        blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (.inr (.inr (.inl k))) (C.toChain.E x) = ρ k.1 ∧
        ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (.inr (.inr (.inl k))) (C.toChain.E x)‖ < 4 * Δ * ρ k.1}) := by
  have hTc := C.toChain.contMDiff_height_scale_and_normalized_coordinates.2.2.2.1.continuous
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨hxT, k, hv, hu⟩
  have hxT' : EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero
      (C.toChain.E x)) / C.toChain.scale x < 4 * Δ := hxT
  have hk := (Set.Finite.mem_toFinset _).mp k.2
  obtain ⟨hball, hη, ht, -⟩ := C.toChain.limit_point k hv hu.le
    (Or.inr ⟨(C.toChain.scale_pos x).2, hxT'.le⟩)
  let C' := C.toChain
  obtain ⟨hstd, -, -, -, -, -, -, -, -⟩ := C'
  obtain ⟨-, hΔ, -⟩ := hstd
  refine ⟨{y | y ∈ ball k.1 (100 * Δ * ρ k.1) ∧ |P.edge.coord k.1 y| < 6 * Δ ∧
      -1 < P.edge.smoothing y / ρ y ∧ P.edge.smoothing y / ρ y < 6 * Δ} ∩
    {y | ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (.inr (.inr (.inl k))) (C.toChain.E y)‖ < 4 * Δ * ρ k.1} ∩
    {y | EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero
        (C.toChain.E y)) / C.toChain.scale y < 4 * Δ}, ?_, ?_, ?_⟩
  · rintro y ⟨⟨⟨hyb, hyη, -, hyt⟩, hyu⟩, hyT⟩
    exact ⟨hyT, k, C.edge_plateau k hyb hyη hyt, hyu⟩
  · exact (((isOpen_edgeBand P.toLocalChartAtlas hk (6 * Δ) (-1) (6 * Δ)).inter
      (isOpen_lt (C.toChain.continuous_edgeVector k) continuous_const)).inter
      (isOpen_lt hTc continuous_const))
  · refine ⟨⟨⟨hball, by linarith, ?_, by linarith⟩, hu⟩, hxT⟩
    have := cgpHeight_nonneg P.toLocalChartFamily x
    change -1 < cgpHeight P.toLocalChartFamily x
    linarith

theorem smaller_set_interior (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (k : P.toLocalChartFamily.edge.finite_centres.toFinset) {x : X}
    (hball : x ∈ ball k.1 (100 * Δ * ρ k.1)) (hη : |P.edge.coord k.1 x| ≤ 35 / 10 * Δ)
    (ht : P.edge.smoothing x / ρ x ≤ 35 / 10 * Δ) :
    x ∈ interior ({x | EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily
        P.zero (C.toChain.E x)) / C.toChain.scale x < 4 * Δ} ∩
      {x | ∃ k : P.toLocalChartFamily.edge.finite_centres.toFinset,
        blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (.inr (.inr (.inl k))) (C.toChain.E x) = ρ k.1 ∧
        ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (.inr (.inr (.inl k))) (C.toChain.E x)‖ < 4 * Δ * ρ k.1}) := by
  let C' := C.toChain
  obtain ⟨hstd, -, -, -, -, -, -, -, -⟩ := C'
  obtain ⟨-, hΔ, -⟩ := hstd
  have hΔ0 : 0 < Δ := by linarith
  have hk := (Set.Finite.mem_toFinset _).mp k.2
  rw [C.isOpen_edgeCandidate.interior_eq]
  have hζ := edge_cutoff_eq_one P.toLocalChartAtlas hΔ0 hk hball (by linarith)
    (by linarith)
  have hu := C.toChain.edge_vector_lt k hball hζ
  have hrk := hρ k.1
  refine ⟨C.toChain.height_lt_of_low (by linarith), k,
    C.edge_plateau k hball (by linarith)
      (by change P.edge.smoothing x / ρ x < 6 * Δ; linarith), ?_⟩
  have h1 : (|P.edge.coord k.1 x| + 10001 / 5120000) * ρ k.1 ≤ 4 * Δ * ρ k.1 :=
    mul_le_mul_of_nonneg_right (by linarith) hrk.le
  linarith

theorem coverage_by_zero_circle_slim_or_interior (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) (hσc : σc ≤ 1 / 2) (x : X) :
    x ∈ scaledSplittingStratum.{0, 0} ρ hρ β 0 ∨
      (∃ j ∈ P.circle.centres, x ∈ ball j (2 * ρ j)) ∨
      (∃ j ∈ P.slim.centres, x ∈ ball j (2 * (Δ * ρ j))) ∨
      x ∈ interior ({x | EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily
        P.zero (C.toChain.E x)) / C.toChain.scale x < 4 * Δ} ∩
      {x | ∃ k : P.toLocalChartFamily.edge.finite_centres.toFinset,
        blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (.inr (.inr (.inl k))) (C.toChain.E x) = ρ k.1 ∧
        ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (.inr (.inr (.inl k))) (C.toChain.E x)‖ < 4 * Δ * ρ k.1}) := by
  let C' := C.toChain
  obtain ⟨hstd, -, -, -, -, -, -, -, -⟩ := C'
  obtain ⟨hΛ, hΔ, hμ, -, hLΛ, -⟩ := hstd
  have hΔ0 : 0 < Δ := by linarith
  have hΔΛ : 100 * Δ * Λ ≤ 1 / 100 := by nlinarith
  rcases edge_alternative P.toLocalChartFamily hΔ0 hσc hμ hΛ hΔΛ x with
    h | h | h | ⟨j, hj, hd, hη, ht, -⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · refine Or.inr (Or.inr (Or.inr ?_))
    have hball : x ∈ ball j (100 * Δ * ρ j) := by
      rw [mem_ball]
      have := hρ j
      nlinarith
    exact C.smaller_set_interior ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩ hball
      (by linarith) (by change cgpHeight P.toLocalChartFamily x ≤ 35 / 10 * Δ; linarith)

end StageChainWithPlanes

end DifferentialGeometry.Geometry.Collapse
