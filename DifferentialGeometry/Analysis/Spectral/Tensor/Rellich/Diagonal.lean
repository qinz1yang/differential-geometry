import DifferentialGeometry.Analysis.Sobolev.Manifold.Rellich.OnManifold
import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ChartComponent.ComponentSobolevBound
import DifferentialGeometry.Topology.Sequences.Diagonal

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
theorem tensorChartComponentScalar_measurable
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    Measurable
      (tensorChartComponentScalar (I := I) (M := M) g r s S α Idx Jdx) := by
  have hsmooth :=
    tensorChartComponentScalar_contMDiff (I := I) (M := M) g r s S α Idx Jdx
  exact hsmooth.continuous.measurable

private abbrev Triple (r s : ℕ) :=
  { α : M // α ∈ chartAtlasPOUFinset (I := I) (M := M) } ×
    (Fin r → Fin (Module.finrank ℝ E)) ×
    (Fin s → Fin (Module.finrank ℝ E))

private noncomputable def tripleFinset (r s : ℕ) :
    Finset (Triple (I := I) (M := M) r s) :=
  Finset.univ

private lemma single_triple_extraction
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {S : ℕ → SmoothCcTensorH1 g r s}
    {R : ℝ}
    (hu_bdd : ∀ n,
      wkpNormChart (I := I) (M := M) 1 2
          (tensorChartComponentScalar (I := I) (M := M)
            g r s (S n).toCcTensor α Idx Jdx) ≤
        ENNReal.ofReal R) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ u_lim : M → ℝ,
        MemLp u_lim 2 (riemannianVolumeMeasure (I := I) (M := M) g) ∧
        Filter.Tendsto
          (fun j => eLpNorm
              (fun b => tensorChartComponentScalar (I := I) (M := M)
                g r s (S (σ j)).toCcTensor α Idx Jdx b - u_lim b)
              2 (riemannianVolumeMeasure (I := I) (M := M) g))
          Filter.atTop (𝓝 0) := by
  classical
  have hp_one : (1 : ℝ) < 2 := by norm_num
  have h_mem : ∀ n, MemWkpChart (I := I) (M := M) 1 (ENNReal.ofReal 2)
      (tensorChartComponentScalar (I := I) (M := M)
        g r s (S n).toCcTensor α Idx Jdx) := by
    intro n
    have h2_eq : (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) := by
      simp
    rw [← h2_eq]
    exact tensorChartComponent_memWkpChart_one_two
      (I := I) (M := M) g r s (S n) α Idx Jdx
  have h_meas : ∀ n, Measurable
      (tensorChartComponentScalar (I := I) (M := M)
        g r s (S n).toCcTensor α Idx Jdx) := by
    intro n
    exact tensorChartComponentScalar_measurable
      (I := I) (M := M) g r s (S n).toCcTensor α Idx Jdx
  have h_bdd : ∀ n, wkpNormChart (I := I) (M := M) 1 (ENNReal.ofReal 2)
      (tensorChartComponentScalar (I := I) (M := M)
        g r s (S n).toCcTensor α Idx Jdx) ≤ ENNReal.ofReal R := by
    intro n
    have h2_eq : (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) := by simp
    rw [← h2_eq]
    exact hu_bdd n
  obtain ⟨σ, hσ_mono, u_lim, hu_lim_memLp, h_tendsto⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Chart.rellich_kondrachov_chart_seq
      (I := I) (M := M) (E := E) (H := H) g hp_one
      h_meas h_mem h_bdd
  refine ⟨σ, hσ_mono, u_lim, ?_, ?_⟩
  · have h2_eq : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by simp
    have h_vol :
        riemannianVolumeMeasure (I := I) (M := M) g =
          riemannianMeasure (I := I) g (chartAtlasPOU I M) :=
      riemannianVolumeMeasure_def (I := I) (M := M) g
    rw [h_vol, ← h2_eq]
    exact hu_lim_memLp
  · have h2_eq : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by simp
    have h_vol :
        riemannianVolumeMeasure (I := I) (M := M) g =
          riemannianMeasure (I := I) g (chartAtlasPOU I M) :=
      riemannianVolumeMeasure_def (I := I) (M := M) g
    rw [h_vol, ← h2_eq]
    exact h_tendsto

private lemma diagonal_extraction
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {S : ℕ → SmoothCcTensorH1 g r s}
    {R : ℝ}
    (T : Finset (Triple (I := I) (M := M) r s))
    (hu_bdd : ∀ t ∈ T, ∀ n,
      wkpNormChart (I := I) (M := M) 1 2
          (tensorChartComponentScalar (I := I) (M := M)
            g r s (S n).toCcTensor t.1.1 t.2.1 t.2.2) ≤
        ENNReal.ofReal R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ t ∈ T, ∃ u_lim : M → ℝ,
        MemLp u_lim 2 (riemannianVolumeMeasure (I := I) (M := M) g) ∧
        Filter.Tendsto
          (fun j => eLpNorm
              (fun b => tensorChartComponentScalar (I := I) (M := M)
                g r s (S (φ j)).toCcTensor t.1.1 t.2.1 t.2.2 b - u_lim b)
              2 (riemannianVolumeMeasure (I := I) (M := M) g))
          Filter.atTop (𝓝 0) := by
  classical
  let P : Triple (I := I) (M := M) r s → (ℕ → ℕ) → Prop := fun t φ =>
    ∃ u_lim : M → ℝ,
      MemLp u_lim 2 (riemannianVolumeMeasure (I := I) (M := M) g) ∧
      Filter.Tendsto
        (fun j => eLpNorm
            (fun b => tensorChartComponentScalar (I := I) (M := M)
              g r s (S (φ j)).toCcTensor t.1.1 t.2.1 t.2.2 b - u_lim b)
            2 (riemannianVolumeMeasure (I := I) (M := M) g))
        Filter.atTop (𝓝 0)
  have hsub : ∀ t ∈ T, ∀ (φ σ : ℕ → ℕ), StrictMono σ → P t φ → P t (φ ∘ σ) := by
    intro t _ φ σ hσ hP
    obtain ⟨u_lim, hu_lim, h_tendsto⟩ := hP
    exact ⟨u_lim, hu_lim, h_tendsto.comp
      (Filter.tendsto_atTop_atTop_of_monotone hσ.monotone
        (fun k => ⟨k, hσ.id_le k⟩))⟩
  have hext : ∀ t ∈ T, ∀ (φ : ℕ → ℕ), StrictMono φ →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ P t (φ ∘ σ) := by
    intro t ht φ hφ
    obtain ⟨σ, hσ, u_lim, hu_lim, h_tendsto⟩ :=
      single_triple_extraction (I := I) (M := M) g r s t.1.1 t.2.1 t.2.2
        (S := fun n => S (φ n)) (R := R) (fun n => hu_bdd t ht (φ n))
    exact ⟨σ, hσ, u_lim, hu_lim, h_tendsto⟩
  exact DifferentialGeometry.Topology.exists_strictMono_forall_of_forall_subseq T hsub hext

theorem tensorChartComponent_rellich_extraction_of_uniform_bound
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
      ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        ∀ (Idx : Fin r → Fin (Module.finrank ℝ E))
          (Jdx : Fin s → Fin (Module.finrank ℝ E)),
        ∃ u_lim : M → ℝ,
          MemLp u_lim 2 (riemannianVolumeMeasure (I := I) (M := M) g) ∧
          Filter.Tendsto
            (fun j => eLpNorm
                (fun b => tensorChartComponentScalar (I := I) (M := M)
                  g r s (S (φ j)).toCcTensor α Idx Jdx b - u_lim b)
                2 (riemannianVolumeMeasure (I := I) (M := M) g))
            Filter.atTop (𝓝 0) := by
  classical
  obtain ⟨φ, hφ, hP⟩ :=
    diagonal_extraction (I := I) (M := M) g r s (S := S) (R := R)
      (tripleFinset (I := I) (M := M) r s)
      (fun t _ n => hu_bdd t.1.1 t.2.1 t.2.2 n)
  refine ⟨φ, hφ, ?_⟩
  intro α hα Idx Jdx
  have hmem : (⟨⟨α, hα⟩, Idx, Jdx⟩ : Triple (I := I) (M := M) r s) ∈
      tripleFinset (I := I) (M := M) r s :=
    Finset.mem_univ _
  rcases hP ⟨⟨α, hα⟩, Idx, Jdx⟩ hmem with ⟨u_lim, hu_lim_memLp, h_tendsto⟩
  exact ⟨u_lim, hu_lim_memLp, h_tendsto⟩

theorem tensorChartComponent_rellich_extraction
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
      ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        ∀ (Idx : Fin r → Fin (Module.finrank ℝ E))
          (Jdx : Fin s → Fin (Module.finrank ℝ E)),
        ∃ u_lim : M → ℝ,
          MemLp u_lim 2 (riemannianVolumeMeasure (I := I) (M := M) g) ∧
          Filter.Tendsto
            (fun j => eLpNorm
                (fun b => tensorChartComponentScalar (I := I) (M := M)
                  g r s (S (φ j)).toCcTensor α Idx Jdx b - u_lim b)
                2 (riemannianVolumeMeasure (I := I) (M := M) g))
            Filter.atTop (𝓝 0) :=
  tensorChartComponent_rellich_extraction_of_uniform_bound
    (I := I) (M := M) g r s (S := S) (R := R) hu_bdd

theorem tensorChartComponent_rellich_extraction_restricted
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {S : ℕ → SmoothCcTensorH1 g r s}
    {R : ℝ}
    (hu_bdd : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        ∀ (Idx : Fin r → Fin (Module.finrank ℝ E))
          (Jdx : Fin s → Fin (Module.finrank ℝ E)) (n : ℕ),
      wkpNormChart (I := I) (M := M) 1 2
          (tensorChartComponentScalar (I := I) (M := M)
            g r s (S n).toCcTensor α Idx Jdx) ≤
        ENNReal.ofReal R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        ∀ (Idx : Fin r → Fin (Module.finrank ℝ E))
          (Jdx : Fin s → Fin (Module.finrank ℝ E)),
        ∃ u_lim : M → ℝ,
          MemLp u_lim 2 (riemannianVolumeMeasure (I := I) (M := M) g) ∧
          Filter.Tendsto
            (fun j => eLpNorm
                (fun b => tensorChartComponentScalar (I := I) (M := M)
                  g r s (S (φ j)).toCcTensor α Idx Jdx b - u_lim b)
                2 (riemannianVolumeMeasure (I := I) (M := M) g))
            Filter.atTop (𝓝 0) := by
  classical
  obtain ⟨φ, hφ, hP⟩ :=
    diagonal_extraction (I := I) (M := M) g r s (S := S) (R := R)
      (tripleFinset (I := I) (M := M) r s)
      (fun t _ n => hu_bdd t.1.1 t.1.2 t.2.1 t.2.2 n)
  refine ⟨φ, hφ, ?_⟩
  intro α hα Idx Jdx
  have hmem : (⟨⟨α, hα⟩, Idx, Jdx⟩ : Triple (I := I) (M := M) r s) ∈
      tripleFinset (I := I) (M := M) r s :=
    Finset.mem_univ _
  rcases hP ⟨⟨α, hα⟩, Idx, Jdx⟩ hmem with ⟨u_lim, hu_lim_memLp, h_tendsto⟩
  exact ⟨u_lim, hu_lim_memLp, h_tendsto⟩

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
