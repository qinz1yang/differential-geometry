module

public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Density
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Multiplication.GlobalMultiplier

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Euclidean

theorem exists_wkpNorm_mul_le_of_contDiffOn_of_ae_zero_off_compact
    {d k : ℕ} {Ω K : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {c : EuclideanSpace ℝ (Fin d) → ℝ} (hc : ContDiffOn ℝ ∞ c Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u, MemWkp k 2 u Ω →
      u =ᵐ[volume.restrict (Ω \ K)] 0 →
      MemWkp k 2 (fun x => c x * u x) Ω ∧
        iteratedWeakSobolevNorm k 2 (fun x => c x * u x) Ω ≤
          ENNReal.ofReal C * iteratedWeakSobolevNorm k 2 u Ω := by
  classical
  obtain ⟨δ, χ, _hδ_pos, _hδ_in, hχ_smooth, hχ_cs, _hχ_range, hχ_one, hχ_tsupp⟩ :=
    exists_smooth_cutoff_with_neighborhood hK hΩ hKΩ
  have hχ_coef_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun y => χ y * c y) := by
    have h_open_compl : IsOpen ((tsupport χ)ᶜ) :=
      (isClosed_tsupport _).isOpen_compl
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy_support : y ∈ tsupport χ
    · have hyΩ : y ∈ Ω := hχ_tsupp hy_support
      exact hχ_smooth.contDiffAt.mul
        ((hc y hyΩ).contDiffAt (hΩ.mem_nhds hyΩ))
    · have h_eq_zero : (fun y => χ y * c y)
          =ᶠ[𝓝 y] (fun _ : EuclideanSpace ℝ (Fin d) => (0 : ℝ)) := by
        filter_upwards [h_open_compl.mem_nhds hy_support] with z hz
        rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq h_eq_zero
  have hχ_coef_cs : HasCompactSupport (fun y => χ y * c y) :=
    HasCompactSupport.mul_right hχ_cs
  obtain ⟨C₀, hC₀_nn, hC₀_bd⟩ :=
    exists_uniform_iteratedFDeriv_bound_of_smooth_compactSupport hχ_coef_smooth hχ_coef_cs k
  obtain ⟨C, hC_nn, hC_bd⟩ :=
    exists_uniform_wkpNorm_smul_le (d := d) k
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) hχ_coef_smooth hC₀_nn
      (fun j _hj y => hC₀_bd y j _hj)
  set Cδ : Set (EuclideanSpace ℝ (Fin d)) := Metric.cthickening δ K with hCδ_def
  have hCδ_closed : IsClosed Cδ := Metric.isClosed_cthickening
  have hCδ_meas : MeasurableSet Cδ := hCδ_closed.measurableSet
  have hΩ_meas : MeasurableSet Ω := hΩ.measurableSet
  refine ⟨C, hC_nn, fun u hu hu_zero => ?_⟩
  have h_prod_memWkp : MemWkp k 2 (fun y => (χ y * c y) * u y) Ω :=
    (hC_bd hΩ hu).1
  have h_ae_eq : (fun y => (χ y * c y) * u y) =ᵐ[volume.restrict Ω]
      (fun y => c y * u y) := by
    have h_eq_on_Cδ : (fun y => (χ y * c y) * u y) =ᵐ[volume.restrict Cδ]
        (fun y => c y * u y) := by
      refine (ae_restrict_iff' hCδ_meas).mpr ?_
      refine Filter.Eventually.of_forall fun y hy => ?_
      have hχy : χ y = 1 := hχ_one y hy
      change (χ y * c y) * u y = c y * u y
      rw [hχy]
      ring
    have hK_in_Cδ : K ⊆ Cδ := Metric.self_subset_cthickening _
    have h_diff_sub : Ω \ Cδ ⊆ Ω \ K := fun y hy =>
      ⟨hy.1, fun hyK => hy.2 (hK_in_Cδ hyK)⟩
    have h_u_ae_zero_diff : u =ᵐ[volume.restrict (Ω \ Cδ)] (fun _ => (0 : ℝ)) := by
      have h_abs : volume.restrict (Ω \ Cδ) ≪ volume.restrict (Ω \ K) :=
        MeasureTheory.Measure.absolutelyContinuous_of_le
          (MeasureTheory.Measure.restrict_mono h_diff_sub le_rfl)
      exact h_abs.ae_le hu_zero
    have h_eq_on_diff : (fun y => (χ y * c y) * u y) =ᵐ[volume.restrict (Ω \ Cδ)]
        (fun y => c y * u y) := by
      filter_upwards [h_u_ae_zero_diff] with y hy
      show (χ y * c y) * u y = c y * u y
      rw [hy]
      ring
    have h_eq_on_inter : (fun y => (χ y * c y) * u y) =ᵐ[volume.restrict (Ω ∩ Cδ)]
        (fun y => c y * u y) := by
      have h_abs : volume.restrict (Ω ∩ Cδ) ≪ volume.restrict Cδ :=
        MeasureTheory.Measure.absolutelyContinuous_of_le
          (MeasureTheory.Measure.restrict_mono Set.inter_subset_right le_rfl)
      exact h_abs.ae_le h_eq_on_Cδ
    have h_diff_meas : MeasurableSet (Ω \ Cδ) := hΩ_meas.diff hCδ_meas
    have h_cover : Ω = (Ω ∩ Cδ) ∪ (Ω \ Cδ) := by
      ext y
      constructor
      · intro hy
        by_cases h : y ∈ Cδ
        · exact Or.inl ⟨hy, h⟩
        · exact Or.inr ⟨hy, h⟩
      · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
    have h_disj : Disjoint (Ω ∩ Cδ) (Ω \ Cδ) :=
      Set.disjoint_left.mpr fun y hy hy' => hy'.2 hy.2
    have hΩ_restrict_eq : volume.restrict Ω =
        volume.restrict ((Ω ∩ Cδ) ∪ (Ω \ Cδ)) := by
      rw [← h_cover]
    rw [hΩ_restrict_eq, MeasureTheory.Measure.restrict_union h_disj h_diff_meas]
    exact (MeasureTheory.ae_add_measure_iff).mpr ⟨h_eq_on_inter, h_eq_on_diff⟩
  have h_memWkp : MemWkp k 2 (fun y => c y * u y) Ω :=
    (MemWkp_congr_ae (d := d) (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ h_ae_eq).mp
      h_prod_memWkp
  refine ⟨h_memWkp, ?_⟩
  have h_norm_eq : iteratedWeakSobolevNorm k 2 (fun y => c y * u y) Ω =
      iteratedWeakSobolevNorm k 2 (fun y => (χ y * c y) * u y) Ω :=
    (wkpNorm_congr_ae (d := d) (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ h_ae_eq).symm
  rw [h_norm_eq]
  exact (hC_bd hΩ hu).2

end Euclidean
end Sobolev
end Analysis
end DifferentialGeometry

end
