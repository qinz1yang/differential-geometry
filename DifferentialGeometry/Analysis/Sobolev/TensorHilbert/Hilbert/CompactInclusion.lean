module

public import DifferentialGeometry.Analysis.Sobolev.HebeyBlock.TensorChartComponentSobolev.TensorChartComponentSobolevIntrinsic
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.Topology.MetricSpace.Cauchy
public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ComponentL2.TensorSection
public import DifferentialGeometry.Analysis.Spectral.Tensor.Rellich.Diagonal
public import DifferentialGeometry.Analysis.Spectral.Tensor.Variational.H1Compl
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import DifferentialGeometry.Topology.MetricSpace.Cauchy
public import DifferentialGeometry.Analysis.Spectral.Tensor.Spectrum.CompactInclusion

@[expose] public section
section


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Sobolev.TensorHilbert.Hilbert




open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Sobolev.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
lemma tensorChartComponentScalar_sub
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S₁ S₂ : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    Spectral.Tensor.Estimates.ChartComponent.tensorChartComponentScalar (I := I) (M := M) g r s (S₁ - S₂) α Idx Jdx =
      (fun x => Spectral.Tensor.Estimates.ChartComponent.tensorChartComponentScalar (I := I) (M := M)
          g r s S₁ α Idx Jdx x -
        Spectral.Tensor.Estimates.ChartComponent.tensorChartComponentScalar (I := I) (M := M)
          g r s S₂ α Idx Jdx x) := by
  have h_sub_eq : S₁ - S₂ = S₁ + ((-1 : ℝ) • S₂) := by
    rw [neg_one_smul]; abel
  rw [h_sub_eq]
  rw [Spectral.Tensor.Estimates.ChartComponent.tensorChartComponentScalar_add (I := I) (M := M)
    g r s S₁ ((-1 : ℝ) • S₂) α Idx Jdx]
  funext x
  rw [Spectral.Tensor.Estimates.ChartComponent.tensorChartComponentScalar_smul (I := I) (M := M)
    g r s (-1 : ℝ) S₂ α Idx Jdx]
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private lemma eLpNorm_diff_le_via_common_limit
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S₁ S₂ : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {u_lim : M → ℝ} :
    eLpNorm
        (fun b => Spectral.Tensor.Estimates.ChartComponent.tensorChartComponentScalar (I := I) (M := M)
            g r s S₁ α Idx Jdx b -
          Spectral.Tensor.Estimates.ChartComponent.tensorChartComponentScalar (I := I) (M := M)
            g r s S₂ α Idx Jdx b)
        2 (riemannianVolumeMeasure (I := I) (M := M) g) ≤
      eLpNorm
          (fun b => Spectral.Tensor.Estimates.ChartComponent.tensorChartComponentScalar (I := I) (M := M)
              g r s S₁ α Idx Jdx b - u_lim b)
          2 (riemannianVolumeMeasure (I := I) (M := M) g) +
        eLpNorm
            (fun b => Spectral.Tensor.Estimates.ChartComponent.tensorChartComponentScalar (I := I) (M := M)
                g r s S₂ α Idx Jdx b - u_lim b)
            2 (riemannianVolumeMeasure (I := I) (M := M) g) := by
  set f₁ : M → ℝ := Spectral.Tensor.Estimates.ChartComponent.tensorChartComponentScalar (I := I) (M := M)
    g r s S₁ α Idx Jdx
  set f₂ : M → ℝ := Spectral.Tensor.Estimates.ChartComponent.tensorChartComponentScalar (I := I) (M := M)
    g r s S₂ α Idx Jdx
  have h_eq : (fun b => f₁ b - f₂ b) =
      (fun b => f₁ b - u_lim b) - (fun b => f₂ b - u_lim b) := by
    funext b
    simp only [Pi.sub_apply]
    ring
  rw [h_eq]
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  exact eLpNorm_sub_le hp

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private lemma eLpNorm_diff_tendsto_zero_of_tendsto_zero
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {S : ℕ → Spectral.Tensor.Variational.SmoothCcTensorH1 g r s}
    (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {φ : ℕ → ℕ}
    {u_lim : M → ℝ}
    (h_tendsto :
      Filter.Tendsto
        (fun j => eLpNorm
            (fun b => Spectral.Tensor.Estimates.ChartComponent.tensorChartComponentScalar (I := I) (M := M)
              g r s (S (φ j)).toCcTensor α Idx Jdx b - u_lim b)
            2 (riemannianVolumeMeasure (I := I) (M := M) g))
        Filter.atTop (𝓝 0))
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
      eLpNorm
          (fun b => Spectral.Tensor.Estimates.ChartComponent.tensorChartComponentScalar (I := I) (M := M)
              g r s (S (φ i)).toCcTensor α Idx Jdx b -
            Spectral.Tensor.Estimates.ChartComponent.tensorChartComponentScalar (I := I) (M := M)
              g r s (S (φ j)).toCcTensor α Idx Jdx b)
          2 (riemannianVolumeMeasure (I := I) (M := M) g) ≤ ε := by
  have hε_half : (0 : ℝ≥0∞) < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
  have h_eventually :
      ∀ᶠ j in Filter.atTop, eLpNorm
          (fun b => Spectral.Tensor.Estimates.ChartComponent.tensorChartComponentScalar (I := I) (M := M)
              g r s (S (φ j)).toCcTensor α Idx Jdx b - u_lim b)
          2 (riemannianVolumeMeasure (I := I) (M := M) g) ≤ ε / 2 := by
    have h_open : (Set.Iic (ε / 2)) ∈ 𝓝 (0 : ℝ≥0∞) :=
      Iic_mem_nhds hε_half
    exact h_tendsto h_open
  rcases (Filter.eventually_atTop.mp h_eventually) with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro i hi j hj
  have h_tri := eLpNorm_diff_le_via_common_limit
    (I := I) (M := M) g r s (S (φ i)).toCcTensor (S (φ j)).toCcTensor
    α Idx Jdx (u_lim := u_lim)
  have h_i_le : eLpNorm
      (fun b => Spectral.Tensor.Estimates.ChartComponent.tensorChartComponentScalar (I := I) (M := M)
          g r s (S (φ i)).toCcTensor α Idx Jdx b - u_lim b)
      2 (riemannianVolumeMeasure (I := I) (M := M) g) ≤ ε / 2 := hN i hi
  have h_j_le : eLpNorm
      (fun b => Spectral.Tensor.Estimates.ChartComponent.tensorChartComponentScalar (I := I) (M := M)
          g r s (S (φ j)).toCcTensor α Idx Jdx b - u_lim b)
      2 (riemannianVolumeMeasure (I := I) (M := M) g) ≤ ε / 2 := hN j hj
  have h_sum : eLpNorm
        (fun b => Spectral.Tensor.Estimates.ChartComponent.tensorChartComponentScalar (I := I) (M := M)
            g r s (S (φ i)).toCcTensor α Idx Jdx b - u_lim b)
        2 (riemannianVolumeMeasure (I := I) (M := M) g) +
      eLpNorm
        (fun b => Spectral.Tensor.Estimates.ChartComponent.tensorChartComponentScalar (I := I) (M := M)
            g r s (S (φ j)).toCcTensor α Idx Jdx b - u_lim b)
        2 (riemannianVolumeMeasure (I := I) (M := M) g) ≤ ε / 2 + ε / 2 :=
    add_le_add h_i_le h_j_le
  have h_half : ε / 2 + ε / 2 = ε := ENNReal.add_halves ε
  exact h_tri.trans (h_sum.trans (le_of_eq h_half))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma tensorL2_diff_sq_le_const_mul_sum_componentDiff_sq
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S₁ S₂ : SmoothCcTensor g r s),
        ‖(S₁ - S₂ : SmoothCcTensor g r s)‖ ^ 2 ≤
          C *
            ∑ α ∈ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M),
              ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
                ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
                  ((eLpNorm
                      (fun b => Spectral.Tensor.Estimates.ChartComponent.tensorChartComponentScalar (I := I) (M := M)
                          g r s S₁ α Idx Jdx b -
                        Spectral.Tensor.Estimates.ChartComponent.tensorChartComponentScalar (I := I) (M := M)
                          g r s S₂ α Idx Jdx b) 2
                      (riemannianVolumeMeasure (I := I) (M := M) g)).toReal)
                    ^ 2 := by
  classical
  obtain ⟨C, hC_nn, h_bound⟩ :=
    Spectral.Tensor.Estimates.ComponentL2.tensorL2Norm_sq_le_const_mul_sum_componentL2Norm_sq
      (I := I) (M := M) g r s
  refine ⟨C, hC_nn, ?_⟩
  intro S₁ S₂
  have h := h_bound (S₁ - S₂)
  rw [SmoothCcTensor.norm_def]
  refine h.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hC_nn
  refine Finset.sum_le_sum fun α _ => ?_
  refine Finset.sum_le_sum fun Idx _ => ?_
  refine Finset.sum_le_sum fun Jdx _ => ?_
  have h_sub :=
    tensorChartComponentScalar_sub (I := I) (M := M)
      g r s S₁ S₂ α Idx Jdx
  rw [h_sub]

private lemma cauchySeq_tensorL2_of_componentBounded
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {S : ℕ → Spectral.Tensor.Variational.SmoothCcTensorH1 g r s}
    {R : ℝ}
    (hu_bdd : ∀ (α : M)
        (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E)) (n : ℕ),
      wkpNormChart (I := I) (M := M) 1 2
          (Spectral.Tensor.Estimates.ChartComponent.tensorChartComponentScalar (I := I) (M := M)
            g r s (S n).toCcTensor α Idx Jdx) ≤
        ENNReal.ofReal R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      CauchySeq
        (fun j =>
          ((S (φ j)).toCcTensor : Integration.L2.Hilbert.TensorL2 r s g)) := by
  classical
  obtain ⟨φ, hφ_mono, h_per_triple⟩ :=
    Spectral.Tensor.Rellich.tensorChartComponent_rellich_extraction_of_uniform_bound (I := I) (M := M) g r s
      (S := S) (R := R) hu_bdd
  obtain ⟨C, hC_nn, h_const_bound⟩ :=
    tensorL2_diff_sq_le_const_mul_sum_componentDiff_sq
      (I := I) (M := M) g r s
  refine ⟨φ, hφ_mono, ?_⟩
  let Sf : Finset M := Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M)
  let MIdxR : Type := Fin r → Fin (Module.finrank ℝ E)
  let MIdxS : Type := Fin s → Fin (Module.finrank ℝ E)
  let μ : Measure M := riemannianVolumeMeasure (I := I) (M := M) g
  let ι := {α : M // α ∈ Sf} × MIdxR × MIdxS
  let _ : Fintype ι := inferInstance
  let _ : IsFiniteMeasureOnCompacts μ :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  let _ : IsFiniteMeasure μ :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  let componentLp (α : M) (Idx : MIdxR) (Jdx : MIdxS)
      (T : SmoothCcTensor g r s) : MeasureTheory.Lp ℝ 2 μ :=
    MeasureTheory.MemLp.toLp
      (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentPou (I := I) (M := M) g r s T α Idx Jdx)
      ((DifferentialGeometry.Geometry.Coordinates.Tensor.tensorChartComponentPou_contMDiff (I := I) (M := M)
          g r s T α Idx Jdx).continuous.memLp_of_hasCompactSupport (μ := μ)
        (HasCompactSupport.of_compactSpace
          (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentPou (I := I) (M := M) g r s T α Idx Jdx)))
  let f : (i : ι) → SmoothCcTensor g r s → MeasureTheory.Lp ℝ 2 μ :=
    fun i T => componentLp i.1 i.2.1 i.2.2 T
  let F : ℕ → SmoothCcTensor g r s := fun j => (S (φ j)).toCcTensor
  have hnorm_i (i : ι) (x y : SmoothCcTensor g r s) :
      ‖f i x - f i y‖ =
        (eLpNorm
          (fun b => DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentPou (I := I) (M := M)
              g r s x i.1 i.2.1 i.2.2 b -
            DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentPou (I := I) (M := M)
              g r s y i.1 i.2.1 i.2.2 b)
          2 μ).toReal := by
    have hed : edist (f i x) (f i y) =
        eLpNorm
          (fun b => DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentPou (I := I) (M := M)
              g r s x i.1 i.2.1 i.2.2 b -
            DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentPou (I := I) (M := M)
              g r s y i.1 i.2.1 i.2.2 b)
          2 μ := by
      dsimp [f, componentLp]
      rw [Lp.edist_toLp_toLp]
      congr 1
    calc
      ‖f i x - f i y‖ = dist (f i x) (f i y) := by rw [dist_eq_norm]
      _ = (edist (f i x) (f i y)).toReal := Lp.dist_edist _ _
      _ = _ := by rw [hed]
  have hsum_eq (x y : SmoothCcTensor g r s) :
      (∑ i : ι, ‖f i x - f i y‖ ^ 2) =
        ∑ α ∈ Sf, ∑ Idx : MIdxR, ∑ Jdx : MIdxS,
          ((eLpNorm
            (fun b => DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentPou (I := I) (M := M)
                g r s x α Idx Jdx b -
              DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentPou (I := I) (M := M)
                g r s y α Idx Jdx b)
            2 μ).toReal) ^ 2 := by
    calc
      (∑ i : ι, ‖f i x - f i y‖ ^ 2) =
          ∑ i : ι,
            ((eLpNorm
              (fun b => DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentPou (I := I) (M := M)
                  g r s x i.1 i.2.1 i.2.2 b -
                DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentPou (I := I) (M := M)
                  g r s y i.1 i.2.1 i.2.2 b)
              2 μ).toReal) ^ 2 := by
        exact Finset.sum_congr rfl fun i _ => by rw [hnorm_i i x y]
      _ = ∑ α ∈ Sf, ∑ Idx : MIdxR, ∑ Jdx : MIdxS,
            ((eLpNorm
              (fun b => DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentPou (I := I) (M := M)
                  g r s x α Idx Jdx b -
                DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentPou (I := I) (M := M)
                  g r s y α Idx Jdx b)
              2 μ).toReal) ^ 2 := by
        dsimp [ι]
        simp_rw [Fintype.sum_prod_type]
        rw [Finset.univ_eq_attach]
        exact Finset.sum_attach Sf (fun α : M =>
          ∑ Idx : MIdxR, ∑ Jdx : MIdxS,
            ((eLpNorm
              (fun b => DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentPou (I := I) (M := M)
                  g r s x α Idx Jdx b -
                DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentPou (I := I) (M := M)
                  g r s y α Idx Jdx b)
              2 μ).toReal) ^ 2)
  have hmain : ∀ x y : SmoothCcTensor g r s,
      ‖x - y‖ ^ 2 ≤ C * ∑ i : ι, ‖f i x - f i y‖ ^ 2 := by
    intro x y
    rw [hsum_eq x y]
    simpa [μ, Spectral.Tensor.Estimates.ChartComponent.tensorChartComponentScalar_def] using h_const_bound x y
  have hper (δ : ℝ) (hδ : 0 < δ) :
      ∀ α ∈ Sf, ∀ (Idx : MIdxR) (Jdx : MIdxS),
        ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
          eLpNorm
              (fun b => Spectral.Tensor.Estimates.ChartComponent.tensorChartComponentScalar (I := I) (M := M)
                  g r s (S (φ i)).toCcTensor α Idx Jdx b -
                Spectral.Tensor.Estimates.ChartComponent.tensorChartComponentScalar (I := I) (M := M)
                  g r s (S (φ j)).toCcTensor α Idx Jdx b)
              2 μ ≤ ENNReal.ofReal δ := by
    intro α hα Idx Jdx
    obtain ⟨u_lim, _, h_tendsto⟩ := h_per_triple α hα Idx Jdx
    have hδenn : (0 : ℝ≥0∞) < ENNReal.ofReal δ := by
      rw [ENNReal.ofReal_pos]
      exact hδ
    exact eLpNorm_diff_tendsto_zero_of_tendsto_zero
      (I := I) (M := M) g r s (S := S) α Idx Jdx (φ := φ)
      (u_lim := u_lim) h_tendsto (ENNReal.ofReal δ) hδenn
  have hf : ∀ i : ι, CauchySeq (fun n => f i (F n)) := by
    intro i
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hεhalf : 0 < ε / 2 := by positivity
    obtain ⟨N, hN⟩ := hper (ε / 2) hεhalf i.1 i.1.property i.2.1 i.2.2
    refine ⟨N, fun m hm n hn => ?_⟩
    have hed : edist (f i (F m)) (f i (F n)) ≤ ENNReal.ofReal (ε / 2) := by
      dsimp [f, F, componentLp]
      rw [Lp.edist_toLp_toLp]
      have hsub : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentPou (I := I) (M := M)
            g r s (S (φ m)).toCcTensor i.1 i.2.1 i.2.2 -
          DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentPou (I := I) (M := M)
            g r s (S (φ n)).toCcTensor i.1 i.2.1 i.2.2 =
          fun b => DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentPou (I := I) (M := M)
              g r s (S (φ m)).toCcTensor i.1 i.2.1 i.2.2 b -
            DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentPou (I := I) (M := M)
              g r s (S (φ n)).toCcTensor i.1 i.2.1 i.2.2 b := by
        funext b
        rfl
      rw [hsub]
      simpa [Spectral.Tensor.Estimates.ChartComponent.tensorChartComponentScalar_def] using hN m hm n hn
    rw [Lp.dist_edist]
    have hreal : (edist (f i (F m)) (f i (F n))).toReal ≤
        (ENNReal.ofReal (ε / 2)).toReal := by
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
    rw [ENNReal.toReal_ofReal hεhalf.le] at hreal
    linarith
  have hcauchy_smooth : CauchySeq F :=
    cauchySeq_of_norm_sub_sq_le_sum (X := SmoothCcTensor g r s) (Y := fun _ => MeasureTheory.Lp ℝ 2 μ)
      (F := F) (f := f) hC_nn hmain hf
  have hcauchy : CauchySeq (fun j => (F j : Integration.L2.Hilbert.TensorL2 r s g)) :=
    hcauchy_smooth.map (UniformSpace.Completion.uniformContinuous_coe (SmoothCcTensor g r s))
  simpa [F] using hcauchy

theorem tensorH1Compl_to_tensorL2_relatively_compact
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {S : ℕ → Spectral.Tensor.Variational.SmoothCcTensorH1 g r s} {R : ℝ}
    (hu_bdd : ∀ (α : M)
        (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E)) (n : ℕ),
      wkpNormChart (I := I) (M := M) 1 2
          (Spectral.Tensor.Estimates.ChartComponent.tensorChartComponentScalar (I := I) (M := M)
            g r s (S n).toCcTensor α Idx Jdx) ≤
        ENNReal.ofReal R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ T_lim : Integration.L2.Hilbert.TensorL2 r s g,
        Filter.Tendsto
          (fun j =>
            ‖Spectral.Tensor.Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                (Spectral.Tensor.Variational.H1Compl.smoothToTensorH1Compl (I := I) (M := M) g r s
                  (S (φ j))) - T_lim‖)
          Filter.atTop (𝓝 0) := by
  classical
  obtain ⟨φ, hφ_mono, h_cauchy⟩ :=
    cauchySeq_tensorL2_of_componentBounded
      (I := I) (M := M) g r s (S := S) (R := R) hu_bdd
  obtain ⟨T_lim, h_tendsto_T⟩ := cauchySeq_tendsto_of_complete h_cauchy
  refine ⟨φ, hφ_mono, T_lim, ?_⟩
  have h_norm_tendsto : Filter.Tendsto
      (fun j => ‖((S (φ j)).toCcTensor : Integration.L2.Hilbert.TensorL2 r s g) - T_lim‖)
      Filter.atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp h_tendsto_T
  refine Filter.Tendsto.congr (fun j => ?_) h_norm_tendsto
  rw [Spectral.Tensor.Variational.TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe
    (I := I) (M := M) g r s (S (φ j))]




end DifferentialGeometry.Analysis.Sobolev.TensorHilbert.Hilbert

end
end

open DifferentialGeometry.Analysis.Sobolev.HebeyBlock

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Sobolev.TensorHilbert.Hilbert




open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Spectral.Tensor.Variational.H1Compl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [CompleteSpace E] in
theorem tensorH1ComplToTensorL2_isCompactOperator_intrinsic
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    IsCompactOperator (TensorH1ComplToTensorL2 (I := I) (M := M) g r s) := by
  classical
  have h_uniform :=
    tensorChartComponent_wkpNormChart_le (I := I) (M := M) g r s
  have h_iff := isCompactOperator_iff_isCompact_closure_image_closedBall
      (TensorH1ComplToTensorL2 (I := I) (M := M) g r s :
        TensorH1Compl g r s →ₗ[ℝ] Integration.L2.Hilbert.TensorL2 r s g) zero_lt_one
  refine h_iff.mpr ?_
  rw [isCompact_iff_isSeqCompact]
  set T : TensorH1Compl g r s →L[ℝ] Integration.L2.Hilbert.TensorL2 r s g :=
    TensorH1ComplToTensorL2 (I := I) (M := M) g r s with hT_def
  intro y hy_in_closure
  have h_choose_z : ∀ n : ℕ, ∃ z ∈ T '' Metric.closedBall (0 : TensorH1Compl g r s) 1,
      dist (y n) z < 1 / (n + 1 : ℝ) := by
    intro n
    have h_pos : (0 : ℝ) < 1 / (n + 1) := by positivity
    have hy_n := hy_in_closure n
    rw [Metric.mem_closure_iff] at hy_n
    exact hy_n _ h_pos
  choose z hz_mem hz_close using h_choose_z
  have h_choose_x : ∀ n : ℕ,
      ∃ x ∈ Metric.closedBall (0 : TensorH1Compl g r s) 1, T x = z n :=
    fun n => hz_mem n
  choose x hx_mem hx_eq using h_choose_x
  have h_choose_S : ∀ n : ℕ, ∃ S : Spectral.Tensor.Variational.SmoothCcTensorH1 g r s,
      ‖x n - smoothToTensorH1Compl (I := I) (M := M) g r s S‖ <
        1 / (n + 1 : ℝ) := by
    intro n
    have h_pos : (0 : ℝ) < 1 / (n + 1) := by positivity
    exact Spectral.Tensor.Spectrum.exists_smoothCcTensorH1_norm_sub_lt
      (I := I) (M := M) g r s (x n) h_pos
  choose S hS_close using h_choose_S
  have h_xn_norm : ∀ n : ℕ, ‖x n‖ ≤ 1 := by
    intro n
    have hxn_mem : x n ∈ Metric.closedBall (0 : TensorH1Compl g r s) 1 := hx_mem n
    rw [Metric.mem_closedBall, dist_zero_right] at hxn_mem
    exact hxn_mem
  have h_S_isometric : ∀ n : ℕ,
      ‖smoothToTensorH1Compl (I := I) (M := M) g r s (S n)‖ = ‖S n‖ := by
    intro n
    rw [Spectral.Tensor.Variational.smoothToTensorH1Compl_apply]
    exact UniformSpace.Completion.norm_coe (S n)
  have h_Sn_norm_le_two : ∀ n : ℕ, ‖S n‖ ≤ 2 := by
    intro n
    have h_iso := h_S_isometric n
    have h_close :
        ‖x n - smoothToTensorH1Compl (I := I) (M := M) g r s (S n)‖ ≤ 1 := by
      have h_lt :
          ‖x n - smoothToTensorH1Compl (I := I) (M := M) g r s (S n)‖ <
            1 / (n + 1) := hS_close n
      have h_inv_le_one : (1 : ℝ) / (n + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      linarith
    have h_xn_le : ‖x n‖ ≤ 1 := h_xn_norm n
    have h_tri : ‖smoothToTensorH1Compl (I := I) (M := M) g r s (S n)‖ ≤
        ‖x n‖ + ‖x n - smoothToTensorH1Compl (I := I) (M := M) g r s (S n)‖ := by
      have h_id : smoothToTensorH1Compl (I := I) (M := M) g r s (S n) =
          x n - (x n - smoothToTensorH1Compl (I := I) (M := M) g r s (S n)) := by
        abel
      have h_norm_le :
          ‖x n - (x n - smoothToTensorH1Compl (I := I) (M := M) g r s (S n))‖ ≤
              ‖x n‖ +
                ‖x n - smoothToTensorH1Compl (I := I) (M := M) g r s (S n)‖ :=
        norm_sub_le (x n)
          (x n - smoothToTensorH1Compl (I := I) (M := M) g r s (S n))
      have h_id' :
          ‖smoothToTensorH1Compl (I := I) (M := M) g r s (S n)‖ =
              ‖x n - (x n -
                smoothToTensorH1Compl (I := I) (M := M) g r s (S n))‖ := by
        rw [← h_id]
      rw [h_id']
      exact h_norm_le
    have h_smooth_le :
        ‖smoothToTensorH1Compl (I := I) (M := M) g r s (S n)‖ ≤ 2 := by linarith
    rw [← h_iso]
    exact h_smooth_le
  obtain ⟨C, hC_nn, h_uniform_bound⟩ := h_uniform
  have h_wkp_bound : ∀ (α : M)
      (Idx : Fin r → Fin (Module.finrank ℝ E))
      (Jdx : Fin s → Fin (Module.finrank ℝ E)) (n : ℕ),
        wkpNormChart (I := I) (M := M) 1 2
            (Spectral.Tensor.Estimates.ChartComponent.tensorChartComponentScalar (I := I) (M := M)
              g r s (S n).toCcTensor α Idx Jdx) ≤
          ENNReal.ofReal (2 * C) := by
    intro α Idx Jdx n
    have h := h_uniform_bound (S n) α Idx Jdx
    have h_coe : (‖S n‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖S n‖ := by
      rw [show ((‖S n‖₊ : ℝ≥0∞)) = ‖S n‖ₑ from (eNorm_eq_nnNorm (S n)).symm,
        ← ofReal_norm (S n)]
    rw [h_coe] at h
    have h_mul : ENNReal.ofReal C * ENNReal.ofReal ‖S n‖ =
        ENNReal.ofReal (C * ‖S n‖) :=
      (ENNReal.ofReal_mul hC_nn).symm
    rw [h_mul] at h
    have h_le : C * ‖S n‖ ≤ 2 * C := by
      have h_Sn_le := h_Sn_norm_le_two n
      nlinarith [hC_nn, h_Sn_le, norm_nonneg (S n)]
    exact h.trans (ENNReal.ofReal_le_ofReal h_le)
  obtain ⟨φ, hφ_mono, T_lim, h_tendsto_T⟩ :=
    tensorH1Compl_to_tensorL2_relatively_compact
      (I := I) (M := M) g r s (S := S) (R := 2 * C) h_wkp_bound
  have h_smooth_tendsto :
      Tendsto (fun k =>
          TensorH1ComplToTensorL2 (I := I) (M := M) g r s
            (smoothToTensorH1Compl (I := I) (M := M) g r s (S (φ k))))
        atTop (𝓝 T_lim) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact h_tendsto_T
  have h_y_tendsto : Tendsto (fun k => y (φ k)) atTop (𝓝 T_lim) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (f := fun k : ℕ =>
        dist (y (φ k)) T_lim) (fun _ => dist_nonneg)
      (g := fun k : ℕ => 2 * (1 / ((k : ℝ) + 1)) +
              dist
                (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                  (smoothToTensorH1Compl (I := I) (M := M) g r s (S (φ k))))
                T_lim)
      (fun k => ?_)
      ?_
    · have h_t1 : dist (y (φ k)) T_lim ≤
          dist (y (φ k)) (z (φ k)) + dist (z (φ k)) T_lim := dist_triangle _ _ _
      have h_t2 : dist (z (φ k)) T_lim ≤
          dist (z (φ k))
              (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                (smoothToTensorH1Compl (I := I) (M := M) g r s (S (φ k)))) +
            dist
              (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                (smoothToTensorH1Compl (I := I) (M := M) g r s (S (φ k))))
              T_lim :=
        dist_triangle _ _ _
      have h_yz : dist (y (φ k)) (z (φ k)) < 1 / ((φ k : ℝ) + 1) :=
        hz_close (φ k)
      have hT_S_eq :
          TensorH1ComplToTensorL2 (I := I) (M := M) g r s
              (smoothToTensorH1Compl (I := I) (M := M) g r s (S (φ k))) =
            T (smoothToTensorH1Compl (I := I) (M := M) g r s (S (φ k))) := by
        rw [hT_def]
      have h_zS_eq : z (φ k) -
            TensorH1ComplToTensorL2 (I := I) (M := M) g r s
              (smoothToTensorH1Compl (I := I) (M := M) g r s (S (φ k))) =
          T (x (φ k) -
            smoothToTensorH1Compl (I := I) (M := M) g r s (S (φ k))) := by
        rw [← hx_eq (φ k), hT_S_eq, ← T.map_sub]
      have h_zS_dist : dist (z (φ k))
            (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
              (smoothToTensorH1Compl (I := I) (M := M) g r s (S (φ k)))) =
          ‖T (x (φ k) -
            smoothToTensorH1Compl (I := I) (M := M) g r s (S (φ k)))‖ := by
        rw [dist_eq_norm]
        rw [h_zS_eq]
      have h_zS_le : dist (z (φ k))
            (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
              (smoothToTensorH1Compl (I := I) (M := M) g r s (S (φ k)))) ≤
          ‖x (φ k) -
            smoothToTensorH1Compl (I := I) (M := M) g r s (S (φ k))‖ := by
        rw [h_zS_dist]
        rw [hT_def]
        exact Spectral.Tensor.Spectrum.norm_TensorH1ComplToTensorL2_apply_le
          (I := I) (M := M) g r s _
      have h_xS_lt : ‖x (φ k) -
            smoothToTensorH1Compl (I := I) (M := M) g r s (S (φ k))‖ <
          1 / ((φ k : ℝ) + 1) :=
        hS_close (φ k)
      have h_phi_ge : (k : ℝ) + 1 ≤ (φ k : ℝ) + 1 := by
        have h_phi_ge_k : k ≤ φ k := hφ_mono.le_apply
        exact_mod_cast Nat.add_le_add_right h_phi_ge_k 1
      have h_phi_pos : (0 : ℝ) < (φ k : ℝ) + 1 := by
        have : (0 : ℝ) ≤ (φ k : ℝ) := Nat.cast_nonneg _
        linarith
      have h_k_pos : (0 : ℝ) < (k : ℝ) + 1 := by
        have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
        linarith
      have h_inv_le : 1 / ((φ k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
        one_div_le_one_div_of_le h_k_pos h_phi_ge
      calc
        dist (y (φ k)) T_lim
            ≤ dist (y (φ k)) (z (φ k)) + dist (z (φ k)) T_lim := h_t1
        _ ≤ dist (y (φ k)) (z (φ k)) +
              (dist (z (φ k))
                (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                  (smoothToTensorH1Compl (I := I) (M := M) g r s
                    (S (φ k)))) +
                dist
                  (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                    (smoothToTensorH1Compl (I := I) (M := M) g r s
                      (S (φ k))))
                  T_lim) :=
              add_le_add le_rfl h_t2
        _ ≤ 1 / ((φ k : ℝ) + 1) + 1 / ((φ k : ℝ) + 1) +
              dist
                (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                  (smoothToTensorH1Compl (I := I) (M := M) g r s
                    (S (φ k))))
                T_lim := by
              have hzS_lt : dist (z (φ k))
                    (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                      (smoothToTensorH1Compl (I := I) (M := M) g r s
                        (S (φ k)))) <
                  1 / ((φ k : ℝ) + 1) :=
                lt_of_le_of_lt h_zS_le h_xS_lt
              linarith [le_of_lt h_yz, le_of_lt hzS_lt]
        _ ≤ 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) +
              dist
                (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                  (smoothToTensorH1Compl (I := I) (M := M) g r s
                    (S (φ k))))
                T_lim := by
              linarith
        _ = 2 * (1 / ((k : ℝ) + 1)) +
              dist
                (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                  (smoothToTensorH1Compl (I := I) (M := M) g r s
                    (S (φ k))))
                T_lim := by ring
    · have h1 : Tendsto (fun k : ℕ => 2 * (1 / ((k : ℝ) + 1)))
          atTop (𝓝 0) := by
        rw [show (0 : ℝ) = 2 * 0 by ring]
        exact (tendsto_const_nhds (x := (2 : ℝ))).mul
          tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 : Tendsto (fun k : ℕ =>
          dist
            (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
              (smoothToTensorH1Compl (I := I) (M := M) g r s (S (φ k))))
            T_lim) atTop (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.mp h_smooth_tendsto
      rw [show (0 : ℝ) = 0 + 0 by ring]
      exact h1.add h2
  refine ⟨T_lim, ?_, φ, hφ_mono, h_y_tendsto⟩
  · exact IsClosed.mem_of_tendsto isClosed_closure h_y_tendsto
      (Filter.Eventually.of_forall (fun k => hy_in_closure (φ k)))




end DifferentialGeometry.Analysis.Sobolev.TensorHilbert.Hilbert

end
