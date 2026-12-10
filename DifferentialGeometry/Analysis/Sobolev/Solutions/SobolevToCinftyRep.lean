module

public import DifferentialGeometry.Analysis.Sobolev.Manifold.Embedding.Iterated

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold Function
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Analysis.Sobolev.Solutions




variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
local instance instMeasurableSpace_differentialGeometry_1 : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

theorem exists_continuous_representative_of_memWkpChart
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M)
    {k : ℕ} (hk : Module.finrank ℝ E < 2 * k)
    {u : M → ℝ} (hu_meas : Measurable u)
    (hu : Chart.MemWkpChart (I := I) (M := M) k 2 u) :
    ∃ ũ : M → ℝ, Continuous ũ ∧
      ũ =ᵐ[riemannianVolumeMeasure I M g] u := by
  have hd_pos : 0 < Module.finrank ℝ E := NeZero.pos _
  have hk_pos : 1 ≤ k := by
    by_contra h_not
    have hk_zero : k = 0 := by omega
    rw [hk_zero] at hk
    omega
  have hp_one : (1 : ℝ) ≤ 2 := by norm_num
  have hkp_real : (Module.finrank ℝ E : ℝ) < (k : ℝ) * 2 := by
    have h_real : (Module.finrank ℝ E : ℝ) < ((2 * k : ℕ) : ℝ) := by exact_mod_cast hk
    have h2k : ((2 * k : ℕ) : ℝ) = (k : ℝ) * 2 := by push_cast; ring
    rw [h2k] at h_real
    exact h_real
  have h_side : 2 ≤ Module.finrank ℝ E ∨ (1 : ℝ) < 2 := Or.inr (by norm_num)
  have h_two_eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by
    rw [show (2 : ℝ) = (2 : ℕ) from by norm_num]
    rw [ENNReal.ofReal_natCast]
    rfl
  have hu' : Chart.MemWkpChart (I := I) (M := M) k (ENNReal.ofReal 2) u := by
    rw [← h_two_eq]; exact hu
  obtain ⟨ũ, _C, hũ_cont, _hC_nn, hũ_ae, _hũ_bound⟩ :=
    Sobolev.Manifold.Embedding.iterated_sobolev_embedding_chart_continuous (I := I) (M := M) g hk_pos
      hp_one hkp_real h_side hu_meas hu'
  refine ⟨ũ, hũ_cont, ?_⟩
  have hμ_eq :
      riemannianMeasure (I := I) g (chartAtlasPOU I M) =
        riemannianVolumeMeasure I M g :=
    (riemannianVolumeMeasure_def (I := I) (M := M) g).symm
  rw [hμ_eq] at hũ_ae
  exact hũ_ae




end DifferentialGeometry.Analysis.Sobolev.Solutions

end
