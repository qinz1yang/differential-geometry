module

public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.Topology.MetricSpace.Cauchy
public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ComponentL2.TensorSection
public import DifferentialGeometry.Analysis.Spectral.Tensor.Rellich.Diagonal
public import DifferentialGeometry.Analysis.Spectral.Tensor.Variational.H1Compl
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import DifferentialGeometry.Topology.MetricSpace.Cauchy

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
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
    tensorChartComponentScalar (I := I) (M := M) g r s (S₁ - S₂) α Idx Jdx =
      (fun x => tensorChartComponentScalar (I := I) (M := M)
          g r s S₁ α Idx Jdx x -
        tensorChartComponentScalar (I := I) (M := M)
          g r s S₂ α Idx Jdx x) := by
  have h_sub_eq : S₁ - S₂ = S₁ + ((-1 : ℝ) • S₂) := by
    rw [neg_one_smul]; abel
  rw [h_sub_eq]
  rw [tensorChartComponentScalar_add (I := I) (M := M)
    g r s S₁ ((-1 : ℝ) • S₂) α Idx Jdx]
  funext x
  rw [tensorChartComponentScalar_smul (I := I) (M := M)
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
        (fun b => tensorChartComponentScalar (I := I) (M := M)
            g r s S₁ α Idx Jdx b -
          tensorChartComponentScalar (I := I) (M := M)
            g r s S₂ α Idx Jdx b)
        2 (riemannianVolumeMeasure (I := I) (M := M) g) ≤
      eLpNorm
          (fun b => tensorChartComponentScalar (I := I) (M := M)
              g r s S₁ α Idx Jdx b - u_lim b)
          2 (riemannianVolumeMeasure (I := I) (M := M) g) +
        eLpNorm
            (fun b => tensorChartComponentScalar (I := I) (M := M)
                g r s S₂ α Idx Jdx b - u_lim b)
            2 (riemannianVolumeMeasure (I := I) (M := M) g) := by
  set f₁ : M → ℝ := tensorChartComponentScalar (I := I) (M := M)
    g r s S₁ α Idx Jdx
  set f₂ : M → ℝ := tensorChartComponentScalar (I := I) (M := M)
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
    {S : ℕ → SmoothCcTensorH1 g r s}
    (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {φ : ℕ → ℕ}
    {u_lim : M → ℝ}
    (h_tendsto :
      Filter.Tendsto
        (fun j => eLpNorm
            (fun b => tensorChartComponentScalar (I := I) (M := M)
              g r s (S (φ j)).toCcTensor α Idx Jdx b - u_lim b)
            2 (riemannianVolumeMeasure (I := I) (M := M) g))
        Filter.atTop (𝓝 0))
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
      eLpNorm
          (fun b => tensorChartComponentScalar (I := I) (M := M)
              g r s (S (φ i)).toCcTensor α Idx Jdx b -
            tensorChartComponentScalar (I := I) (M := M)
              g r s (S (φ j)).toCcTensor α Idx Jdx b)
          2 (riemannianVolumeMeasure (I := I) (M := M) g) ≤ ε := by
  have hε_half : (0 : ℝ≥0∞) < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
  have h_eventually :
      ∀ᶠ j in Filter.atTop, eLpNorm
          (fun b => tensorChartComponentScalar (I := I) (M := M)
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
      (fun b => tensorChartComponentScalar (I := I) (M := M)
          g r s (S (φ i)).toCcTensor α Idx Jdx b - u_lim b)
      2 (riemannianVolumeMeasure (I := I) (M := M) g) ≤ ε / 2 := hN i hi
  have h_j_le : eLpNorm
      (fun b => tensorChartComponentScalar (I := I) (M := M)
          g r s (S (φ j)).toCcTensor α Idx Jdx b - u_lim b)
      2 (riemannianVolumeMeasure (I := I) (M := M) g) ≤ ε / 2 := hN j hj
  have h_sum : eLpNorm
        (fun b => tensorChartComponentScalar (I := I) (M := M)
            g r s (S (φ i)).toCcTensor α Idx Jdx b - u_lim b)
        2 (riemannianVolumeMeasure (I := I) (M := M) g) +
      eLpNorm
        (fun b => tensorChartComponentScalar (I := I) (M := M)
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
            ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
              ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
                ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
                  ((eLpNorm
                      (fun b => tensorChartComponentScalar (I := I) (M := M)
                          g r s S₁ α Idx Jdx b -
                        tensorChartComponentScalar (I := I) (M := M)
                          g r s S₂ α Idx Jdx b) 2
                      (riemannianVolumeMeasure (I := I) (M := M) g)).toReal)
                    ^ 2 := by
  classical
  obtain ⟨C, hC_nn, h_bound⟩ :=
    tensorL2Norm_sq_le_const_mul_sum_componentL2Norm_sq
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
    {S : ℕ → SmoothCcTensorH1 g r s}
    {R : ℝ}
    (hu_bdd : ∀ (α : M)
        (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E)) (n : ℕ),
      wkpNormChart (I := I) (M := M) 1 2
          (tensorChartComponentScalar (I := I) (M := M)
            g r s (S n).toCcTensor α Idx Jdx) ≤
        ENNReal.ofReal R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      CauchySeq
        (fun j =>
          ((S (φ j)).toCcTensor : TensorL2 r s g)) := by
  classical
  obtain ⟨φ, hφ_mono, h_per_triple⟩ :=
    tensorChartComponent_rellich_extraction_of_uniform_bound (I := I) (M := M) g r s
      (S := S) (R := R) hu_bdd
  obtain ⟨C, hC_nn, h_const_bound⟩ :=
    tensorL2_diff_sq_le_const_mul_sum_componentDiff_sq
      (I := I) (M := M) g r s
  refine ⟨φ, hφ_mono, ?_⟩
  let Sf : Finset M := chartAtlasPOUFinset (I := I) (M := M)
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
      (tensorChartComponentPou (I := I) (M := M) g r s T α Idx Jdx)
      ((tensorChartComponentPou_contMDiff (I := I) (M := M)
          g r s T α Idx Jdx).continuous.memLp_of_hasCompactSupport (μ := μ)
        (HasCompactSupport.of_compactSpace
          (tensorChartComponentPou (I := I) (M := M) g r s T α Idx Jdx)))
  let f : (i : ι) → SmoothCcTensor g r s → MeasureTheory.Lp ℝ 2 μ :=
    fun i T => componentLp i.1 i.2.1 i.2.2 T
  let F : ℕ → SmoothCcTensor g r s := fun j => (S (φ j)).toCcTensor
  have hnorm_i (i : ι) (x y : SmoothCcTensor g r s) :
      ‖f i x - f i y‖ =
        (eLpNorm
          (fun b => tensorChartComponentPou (I := I) (M := M)
              g r s x i.1 i.2.1 i.2.2 b -
            tensorChartComponentPou (I := I) (M := M)
              g r s y i.1 i.2.1 i.2.2 b)
          2 μ).toReal := by
    have hed : edist (f i x) (f i y) =
        eLpNorm
          (fun b => tensorChartComponentPou (I := I) (M := M)
              g r s x i.1 i.2.1 i.2.2 b -
            tensorChartComponentPou (I := I) (M := M)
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
            (fun b => tensorChartComponentPou (I := I) (M := M)
                g r s x α Idx Jdx b -
              tensorChartComponentPou (I := I) (M := M)
                g r s y α Idx Jdx b)
            2 μ).toReal) ^ 2 := by
    calc
      (∑ i : ι, ‖f i x - f i y‖ ^ 2) =
          ∑ i : ι,
            ((eLpNorm
              (fun b => tensorChartComponentPou (I := I) (M := M)
                  g r s x i.1 i.2.1 i.2.2 b -
                tensorChartComponentPou (I := I) (M := M)
                  g r s y i.1 i.2.1 i.2.2 b)
              2 μ).toReal) ^ 2 := by
        exact Finset.sum_congr rfl fun i _ => by rw [hnorm_i i x y]
      _ = ∑ α ∈ Sf, ∑ Idx : MIdxR, ∑ Jdx : MIdxS,
            ((eLpNorm
              (fun b => tensorChartComponentPou (I := I) (M := M)
                  g r s x α Idx Jdx b -
                tensorChartComponentPou (I := I) (M := M)
                  g r s y α Idx Jdx b)
              2 μ).toReal) ^ 2 := by
        dsimp [ι]
        simp_rw [Fintype.sum_prod_type]
        rw [Finset.univ_eq_attach]
        exact Finset.sum_attach Sf (fun α : M =>
          ∑ Idx : MIdxR, ∑ Jdx : MIdxS,
            ((eLpNorm
              (fun b => tensorChartComponentPou (I := I) (M := M)
                  g r s x α Idx Jdx b -
                tensorChartComponentPou (I := I) (M := M)
                  g r s y α Idx Jdx b)
              2 μ).toReal) ^ 2)
  have hmain : ∀ x y : SmoothCcTensor g r s,
      ‖x - y‖ ^ 2 ≤ C * ∑ i : ι, ‖f i x - f i y‖ ^ 2 := by
    intro x y
    rw [hsum_eq x y]
    simpa [μ, tensorChartComponentScalar_def] using h_const_bound x y
  have hper (δ : ℝ) (hδ : 0 < δ) :
      ∀ α ∈ Sf, ∀ (Idx : MIdxR) (Jdx : MIdxS),
        ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
          eLpNorm
              (fun b => tensorChartComponentScalar (I := I) (M := M)
                  g r s (S (φ i)).toCcTensor α Idx Jdx b -
                tensorChartComponentScalar (I := I) (M := M)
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
      have hsub : tensorChartComponentPou (I := I) (M := M)
            g r s (S (φ m)).toCcTensor i.1 i.2.1 i.2.2 -
          tensorChartComponentPou (I := I) (M := M)
            g r s (S (φ n)).toCcTensor i.1 i.2.1 i.2.2 =
          fun b => tensorChartComponentPou (I := I) (M := M)
              g r s (S (φ m)).toCcTensor i.1 i.2.1 i.2.2 b -
            tensorChartComponentPou (I := I) (M := M)
              g r s (S (φ n)).toCcTensor i.1 i.2.1 i.2.2 b := by
        funext b
        rfl
      rw [hsub]
      simpa [tensorChartComponentScalar_def] using hN m hm n hn
    rw [Lp.dist_edist]
    have hreal : (edist (f i (F m)) (f i (F n))).toReal ≤
        (ENNReal.ofReal (ε / 2)).toReal := by
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
    rw [ENNReal.toReal_ofReal hεhalf.le] at hreal
    linarith
  have hcauchy_smooth : CauchySeq F :=
    cauchySeq_of_norm_sub_sq_le_sum (X := SmoothCcTensor g r s) (Y := fun _ => MeasureTheory.Lp ℝ 2 μ)
      (F := F) (f := f) hC_nn hmain hf
  have hcauchy : CauchySeq (fun j => (F j : TensorL2 r s g)) :=
    hcauchy_smooth.map (UniformSpace.Completion.uniformContinuous_coe (SmoothCcTensor g r s))
  simpa [F] using hcauchy

theorem tensorH1Compl_to_tensorL2_relatively_compact
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {S : ℕ → SmoothCcTensorH1 g r s} {R : ℝ}
    (hu_bdd : ∀ (α : M)
        (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E)) (n : ℕ),
      wkpNormChart (I := I) (M := M) 1 2
          (tensorChartComponentScalar (I := I) (M := M)
            g r s (S n).toCcTensor α Idx Jdx) ≤
        ENNReal.ofReal R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ T_lim : TensorL2 r s g,
        Filter.Tendsto
          (fun j =>
            ‖TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                (smoothToTensorH1Compl (I := I) (M := M) g r s
                  (S (φ j))) - T_lim‖)
          Filter.atTop (𝓝 0) := by
  classical
  obtain ⟨φ, hφ_mono, h_cauchy⟩ :=
    cauchySeq_tensorL2_of_componentBounded
      (I := I) (M := M) g r s (S := S) (R := R) hu_bdd
  obtain ⟨T_lim, h_tendsto_T⟩ := cauchySeq_tendsto_of_complete h_cauchy
  refine ⟨φ, hφ_mono, T_lim, ?_⟩
  have h_norm_tendsto : Filter.Tendsto
      (fun j => ‖((S (φ j)).toCcTensor : TensorL2 r s g) - T_lim‖)
      Filter.atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp h_tendsto_T
  refine Filter.Tendsto.congr (fun j => ?_) h_norm_tendsto
  rw [TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe
    (I := I) (M := M) g r s (S (φ j))]

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
