module

public import DifferentialGeometry.Topology.Manifold.FineChartCover
public import DifferentialGeometry.Analysis.Calculus.Manifold.InverseGramBounds
public import DifferentialGeometry.Geometry.Metric.Convergence.Compactness.Precompactness
public import DifferentialGeometry.Geometry.Metric.Coordinates.InverseGramPerturbation
public import DifferentialGeometry.Analysis.Calculus.MatrixInverseLipschitz

public section

open DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry.Operator

noncomputable section

namespace DifferentialGeometry.Geometry.Metric.Coordinates

open scoped ContDiff Manifold _root_.Topology BigOperators
open DifferentialGeometry.Geometry.Metric.Convergence.Compactness
open DifferentialGeometry.Analysis.Calculus.Manifold
open DifferentialGeometry.Analysis.Calculus

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] in
omit [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem invGram_buffer_bnd
    {ι : Type*}
    (gBase : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M)
    (α : M) {K : Set M} (hK : IsCompact K)
    (hKsrc : K ⊆ (extChartAt I α).source)
    {r₀ : ℝ}
    (hcollar : Metric.cthickening r₀ ((extChartAt I α) '' K) ⊆
      (extChartAt I α).target)
    (Λ : ℝ) (hΛ : 1 ≤ Λ)
    (hequiv : ∀ k : ι,
      ∀ b ∈ DifferentialGeometry.Topology.Manifold.chartBuffer (extChartAt I α) K r₀,
        ∀ v : TangentSpace I b,
          Λ⁻¹ * gBase.inner b v v ≤ (gSeq k).inner b v v ∧
            (gSeq k).inner b v v ≤ Λ * gBase.inner b v v) :
    ∃ M_b : ℝ, 0 < M_b ∧
      ∀ k : ι, ∀ b ∈ DifferentialGeometry.Topology.Manifold.chartBuffer (extChartAt I α) K r₀,
        ∀ i j : Fin (Module.finrank ℝ E),
          |chartInvGramOnE (I := I) (gSeq k) α i j
            (extChartAt I α b)| ≤ M_b := by
  have hbufferCpt : IsCompact (DifferentialGeometry.Topology.Manifold.chartBuffer (extChartAt I α) K r₀) :=
    DifferentialGeometry.Topology.Manifold.chartBuffer_compact_of_continuousOn (extChartAt I α) r₀
      (continuousOn_extChartAt α) (continuousOn_extChartAt_symm α)
      hK hKsrc hcollar
  have hbufferBase :
      DifferentialGeometry.Topology.Manifold.chartBuffer (extChartAt I α) K r₀ ⊆
        (trivializationAt E (TangentSpace I) α).baseSet := by
    intro b hb
    rw [trivializationAt_baseSet_eq_chartAt_source (I := I)]
    have hbsrc : b ∈ (extChartAt I α).source :=
      DifferentialGeometry.Topology.Manifold.chartBuffer_source (extChartAt I α) K r₀ hcollar hb
    simpa only [extChartAt_source] using hbsrc
  obtain ⟨M_b, hM_b, hquad⟩ :=
    chartInvGram_uniform_ub (I := I) (M := M) gBase gSeq α
      hbufferCpt hbufferBase Λ hΛ hequiv
  refine ⟨M_b, hM_b, ?_⟩
  intro k b hb i j
  have hbsrc : b ∈ (extChartAt I α).source :=
    DifferentialGeometry.Topology.Manifold.chartBuffer_source (extChartAt I α) K r₀ hcollar hb
  have hentry := chartInvGram_ent_le (I := I) (gSeq k) α
    (hbufferBase hb) (hquad k b hb) i j
  simpa only [chartInvGramOnE_def,
    (extChartAt I α).left_inv hbsrc] using hentry

omit [NeZero (Module.finrank ℝ E)]
  [CompactSpace M]
  [I.Boundaryless]
  [T2Space M]
  [SigmaCompactSpace M] in
theorem gramD_buffer_bnd
    {ι : Type*}
    (gSeq : ι → SmoothRiemannianMetric I M)
    (α : M) (K : Set M) (r₀ C : ℝ) (hC : 0 ≤ C)
    (hgram : ∀ k : ι,
      ∀ b ∈ DifferentialGeometry.Topology.Manifold.chartBuffer (extChartAt I α) K r₀,
        ∀ i j : Fin (Module.finrank ℝ E),
          ‖iteratedFDeriv ℝ 1
            (chartGramOnE (I := I) (gSeq k) α i j)
              (extChartAt I α b)‖ ≤ C) :
    ∀ k : ι, ∀ b ∈ DifferentialGeometry.Topology.Manifold.chartBuffer (extChartAt I α) K r₀,
      ∀ m i j : Fin (Module.finrank ℝ E),
        |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
          (chartGramOnE (I := I) (gSeq k) α i j)
            (extChartAt I α b)| ≤
          C * ∑ a : Fin (Module.finrank ℝ E),
            ‖(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) a‖ := by
  classical
  let CE : ℝ := ∑ a : Fin (Module.finrank ℝ E),
    ‖(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) a‖
  intro k b hb m i j
  have hm_le : ‖(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) m‖ ≤ CE :=
    Finset.single_le_sum
      (fun a _ => norm_nonneg ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) a))
      (Finset.mem_univ m)
  rw [partialDeriv_eq_iteratedFDeriv_one, ← Real.norm_eq_abs]
  change ‖iteratedFDeriv ℝ 1
      (chartGramOnE (I := I) (gSeq k) α i j)
        (extChartAt I α b) ![(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) m]‖ ≤ C * CE
  calc
    ‖iteratedFDeriv ℝ 1
        (chartGramOnE (I := I) (gSeq k) α i j)
          (extChartAt I α b) ![(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) m]‖
        ≤ ‖iteratedFDeriv ℝ 1
            (chartGramOnE (I := I) (gSeq k) α i j)
              (extChartAt I α b)‖ *
            ∏ a : Fin 1,
              ‖(![(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) m] : Fin 1 → E) a‖ :=
      ContinuousMultilinearMap.le_opNorm _ _
    _ = ‖iteratedFDeriv ℝ 1
          (chartGramOnE (I := I) (gSeq k) α i j)
            (extChartAt I α b)‖ * ‖(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) m‖ := by simp
    _ ≤ C * CE :=
      mul_le_mul (hgram k b hb i j) hm_le (norm_nonneg _) hC

omit [NeZero (Module.finrank ℝ E)]
  [CompactSpace M]
  [T2Space M]
  [SigmaCompactSpace M] in
theorem invGramD_buffer_bnd
    {ι : Type*}
    (gSeq : ι → SmoothRiemannianMetric I M)
    (α : M) (K : Set M) {r₀ M_b Q : ℝ}
    (hcollar : Metric.cthickening r₀ ((extChartAt I α) '' K) ⊆
      (extChartAt I α).target)
    (hM_b_nn : 0 ≤ M_b)
    (hM_b : ∀ k : ι,
      ∀ b ∈ DifferentialGeometry.Topology.Manifold.chartBuffer (extChartAt I α) K r₀,
        ∀ i j : Fin (Module.finrank ℝ E),
          |chartInvGramOnE (I := I) (gSeq k) α i j
            (extChartAt I α b)| ≤ M_b)
    (hQ : ∀ k : ι,
      ∀ b ∈ DifferentialGeometry.Topology.Manifold.chartBuffer (extChartAt I α) K r₀,
        ∀ m i j : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
            (chartGramOnE (I := I) (gSeq k) α i j)
              (extChartAt I α b)| ≤ Q) :
    ∀ k : ι, ∀ b ∈ DifferentialGeometry.Topology.Manifold.chartBuffer (extChartAt I α) K r₀,
      ∀ m i j : Fin (Module.finrank ℝ E),
        |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
          (chartInvGramOnE (I := I) (gSeq k) α i j)
            (extChartAt I α b)| ≤
          (Module.finrank ℝ E : ℝ) ^ 2 * M_b ^ 2 * Q := by
  intro k b hb m i j
  have hbsrc : b ∈ (extChartAt I α).source :=
    DifferentialGeometry.Topology.Manifold.chartBuffer_source (extChartAt I α) K r₀ hcollar hb
  have hbint : extChartAt I α b ∈ interior (extChartAt I α).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) α
      ((extChartAt I α).map_source hbsrc)
  exact invGramD_abs_le (I := I) (gSeq k) α hbint hM_b_nn
    (hM_b k b hb) (hQ k b hb) m i j

omit [NeZero (Module.finrank ℝ E)]
  [CompactSpace M]
  [I.Boundaryless]
  [T2Space M]
  [SigmaCompactSpace M] in
theorem invGram_fderiv_bnd
    {ι : Type*}
    (gSeq : ι → SmoothRiemannianMetric I M)
    (α : M) (K : Set M) {r₀ D : ℝ}
    (hD : ∀ k : ι,
      ∀ b ∈ DifferentialGeometry.Topology.Manifold.chartBuffer (extChartAt I α) K r₀,
        ∀ m i j : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
            (chartInvGramOnE (I := I) (gSeq k) α i j)
              (extChartAt I α b)| ≤ D) :
    ∀ k : ι, ∀ b ∈ DifferentialGeometry.Topology.Manifold.chartBuffer (extChartAt I α) K r₀,
      ∀ i j : Fin (Module.finrank ℝ E),
        ‖fderiv ℝ (chartInvGramOnE (I := I) (gSeq k) α i j)
          (extChartAt I α b)‖ ≤
          (∑ m : Fin (Module.finrank ℝ E),
            ‖LinearMap.toContinuousLinearMap
              ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord m)‖) * D := by
  classical
  intro k b hb i j
  refine (opNorm_le_sum_coord (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E)
    (fderiv ℝ (chartInvGramOnE (I := I) (gSeq k) α i j)
      (extChartAt I α b))).trans ?_
  calc
    ∑ m : Fin (Module.finrank ℝ E),
        ‖LinearMap.toContinuousLinearMap ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord m)‖ *
          |fderiv ℝ (chartInvGramOnE (I := I) (gSeq k) α i j)
            (extChartAt I α b) ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) m)|
        ≤ ∑ m : Fin (Module.finrank ℝ E),
            ‖LinearMap.toContinuousLinearMap
              ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord m)‖ * D := by
      refine Finset.sum_le_sum fun m _ => ?_
      apply mul_le_mul_of_nonneg_left
      · simpa only [DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv] using hD k b hb m i j
      · exact norm_nonneg _
    _ = (∑ m : Fin (Module.finrank ℝ E),
          ‖LinearMap.toContinuousLinearMap
            ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord m)‖) * D := by
      rw [Finset.sum_mul]

omit [NeZero (Module.finrank ℝ E)]
  [CompactSpace M]
  [T2Space M]
  [SigmaCompactSpace M] in
theorem invGram_freeze_lip
    {ι : Type*}
    (gSeq : ι → SmoothRiemannianMetric I M)
    (α : M) {K : Set M}
    {r₀ R L : ℝ} (hR_nn : 0 ≤ R) (hR : R ≤ r₀)
    (hcollar : Metric.cthickening r₀ ((extChartAt I α) '' K) ⊆
      (extChartAt I α).target)
    (hL : ∀ k : ι,
      ∀ b ∈ DifferentialGeometry.Topology.Manifold.chartBuffer (extChartAt I α) K r₀,
        ∀ i j : Fin (Module.finrank ℝ E),
          ‖fderiv ℝ (chartInvGramOnE (I := I) (gSeq k) α i j)
            (extChartAt I α b)‖ ≤ L)
    (k : ι) {x : M} (hx : x ∈ K) {y : E}
    (hy : y ∈ Metric.closedBall (extChartAt I α x) R)
    (i j : Fin (Module.finrank ℝ E)) :
    |chartInvGramOnE (I := I) (gSeq k) α i j y -
        chartInvGramOnE (I := I) (gSeq k) α i j
          (extChartAt I α x)| ≤
      L * ‖y - extChartAt I α x‖ := by
  have hximage :
      extChartAt I α x ∈ (extChartAt I α) '' K := ⟨x, hx, rfl⟩
  have hballBuffer : Metric.closedBall (extChartAt I α x) R ⊆
      Metric.cthickening r₀ ((extChartAt I α) '' K) :=
    (Metric.closedBall_subset_cthickening hximage R).trans
      (Metric.cthickening_mono hR ((extChartAt I α) '' K))
  have hballTarget : Metric.closedBall (extChartAt I α x) R ⊆
      (extChartAt I α).target :=
    hballBuffer.trans hcollar
  let A : E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    fun w => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix
      (I := I) (gSeq k) α ((extChartAt I α).symm w)
  have hdiff : ∀ z ∈ Metric.closedBall (extChartAt I α x) R, ∀ i j,
      DifferentiableAt ℝ (fun w => (A w)⁻¹ i j) z := by
    intro z hz i j
    have hztgt : z ∈ (extChartAt I α).target := hballTarget hz
    have hcont := (chartInvGramOnE_contDiffOn (I := I) (gSeq k) α i j).contDiffAt
      ((isOpen_extChartAt_target α).mem_nhds hztgt)
    have hfun : (fun w => (A w)⁻¹ i j) = fun w => chartInvGramOnE (I := I) (gSeq k) α i j w := by
      funext w
      rfl
    rw [hfun]
    exact hcont.differentiableAt (by simp)
  have hLball : ∀ z ∈ Metric.closedBall (extChartAt I α x) R, ∀ i j,
      ‖fderiv ℝ (fun w => (A w)⁻¹ i j) z‖ ≤ L := by
    intro z hz i j
    have hqbuffer : (extChartAt I α).symm z ∈ DifferentialGeometry.Topology.Manifold.chartBuffer (extChartAt I α) K r₀ :=
      ⟨z, hballBuffer hz, rfl⟩
    have hqL := hL k ((extChartAt I α).symm z) hqbuffer i j
    change ‖fderiv ℝ (chartInvGramOnE (I := I) (gSeq k) α i j) z‖ ≤ L
    simpa only [(extChartAt I α).right_inv (hballTarget hz)] using hqL
  have hmain := DifferentialGeometry.norm_matrixInv_sub_le_of_norm_fderiv_le
    (A := A) hR_nn hy hdiff hLball i j
  change |(A y)⁻¹ i j - (A (extChartAt I α x))⁻¹ i j| ≤
    L * ‖y - extChartAt I α x‖
  exact hmain

end DifferentialGeometry.Geometry.Metric.Coordinates
