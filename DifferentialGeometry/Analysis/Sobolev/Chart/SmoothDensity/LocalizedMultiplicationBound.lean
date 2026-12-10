module

public import DifferentialGeometry.Analysis.Sobolev.Chart.Defs
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Density
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Multiplication.MultiplyQuantK

@[expose] public section

section LocalizedMultiplication

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Topology
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Chart.SmoothDensity

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem wkpNorm_smul_smooth_le_of_ae_zero_off_compact
    (k : ℕ) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {Ω : Set E} (hΩ : IsOpen Ω)
    {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {g : E → ℝ} (hg : ContDiffOn ℝ (⊤ : ℕ∞) g Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : E → ℝ,
      Sobolev.Euclidean.MemWkp (d := d) k p f Ω →
      (∀ᵐ x ∂(volume.restrict Ω), x ∉ K → f x = 0) →
      Sobolev.Euclidean.MemWkp (d := d) k p (fun x => g x * f x) Ω ∧
        Sobolev.Euclidean.iteratedWeakSobolevNorm (d := d) k p (fun x => g x * f x) Ω ≤
          ENNReal.ofReal C * Sobolev.Euclidean.iteratedWeakSobolevNorm (d := d) k p f Ω := by
  classical
  have hΩ_meas : MeasurableSet Ω := hΩ.measurableSet
  obtain ⟨δ, χ, hδ_pos, hδ_in, hχ_smooth, hχ_cs, _hχ_range, hχ_one, hχ_tsupp⟩ :=
    Sobolev.Euclidean.exists_smooth_cutoff_with_neighborhood (d := d) hK hΩ hKΩ
  have hχ_g_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun y => χ y * g y) := by
    have h_open_compl : IsOpen ((tsupport χ)ᶜ) :=
      (isClosed_tsupport _).isOpen_compl
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy_support : y ∈ tsupport χ
    · have hy_chart : y ∈ Ω := hχ_tsupp hy_support
      exact hχ_smooth.contDiffAt.mul
        ((hg y hy_chart).contDiffAt (hΩ.mem_nhds hy_chart))
    · have h_eq_zero : (fun y => χ y * g y)
          =ᶠ[𝓝 y] (fun _ : E => (0 : ℝ)) := by
        filter_upwards [h_open_compl.mem_nhds hy_support] with z hz
        rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq h_eq_zero
  have hχ_g_cs : HasCompactSupport (fun y => χ y * g y) :=
    HasCompactSupport.mul_right hχ_cs
  obtain ⟨C₀, hC₀_nn, hC₀_bd⟩ :=
    Sobolev.Euclidean.exists_uniform_iteratedFDeriv_bound_of_smooth_compactSupport
      (d := d) hχ_g_smooth hχ_g_cs k
  obtain ⟨Kc, hKc_pos, hKc_bd⟩ :=
    Sobolev.Euclidean.wkpNorm_smul_smooth_bounded_le (d := d) k hp1 hΩ hχ_g_smooth
      hC₀_nn (fun j hj y _hy => hC₀_bd y j hj)
  set Cδ : Set E := Metric.cthickening δ K with hCδ_def
  have hCδ_closed : IsClosed Cδ := Metric.isClosed_cthickening
  have hCδ_meas : MeasurableSet Cδ := hCδ_closed.measurableSet
  refine ⟨Kc, le_of_lt hKc_pos, fun f hf_memWkp hf_ae_zero => ?_⟩
  have h_eq_on_inter : (fun y => (χ y * g y) * f y)
      =ᵐ[(volume : Measure E).restrict (Ω ∩ Cδ)]
      (fun y => g y * f y) := by
    refine (ae_restrict_iff' (hΩ_meas.inter hCδ_meas)).mpr ?_
    refine Filter.Eventually.of_forall fun y hy => ?_
    have hχy : χ y = 1 := hχ_one y hy.2
    change (χ y * g y) * f y = g y * f y
    rw [hχy]; ring
  have hK_in_Cδ : K ⊆ Cδ := Metric.self_subset_cthickening _
  have h_eq_on_diff : (fun y => (χ y * g y) * f y)
      =ᵐ[(volume : Measure E).restrict (Ω \ Cδ)]
      (fun y => g y * f y) := by
    have h_diff_in_Ω : (volume : Measure E).restrict (Ω \ Cδ) ≤
        (volume : Measure E).restrict Ω :=
      Measure.restrict_mono Set.sdiff_subset le_rfl
    have h_factor_diff : ∀ᵐ y ∂((volume : Measure E).restrict (Ω \ Cδ)),
        f y = 0 := by
      have h_lift : ∀ᵐ y ∂((volume : Measure E).restrict (Ω \ Cδ)),
          y ∉ K → f y = 0 :=
        (Measure.absolutelyContinuous_of_le h_diff_in_Ω).ae_le hf_ae_zero
      have h_off : ∀ᵐ _y ∂((volume : Measure E).restrict (Ω \ Cδ)),
          _y ∈ Ω \ Cδ := ae_restrict_mem (hΩ_meas.diff hCδ_meas)
      filter_upwards [h_lift, h_off] with y hy hy_mem
      exact hy (fun hyK => hy_mem.2 (hK_in_Cδ hyK))
    filter_upwards [h_factor_diff] with y hy
    show (χ y * g y) * f y = g y * f y
    rw [hy]; ring
  have h_diff_meas : MeasurableSet (Ω \ Cδ) := hΩ_meas.diff hCδ_meas
  have h_cover : Ω = (Ω ∩ Cδ) ∪ (Ω \ Cδ) := by
    ext y; constructor
    · intro hy
      by_cases h : y ∈ Cδ
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr ⟨hy, h⟩
    · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
  have h_disj : Disjoint (Ω ∩ Cδ) (Ω \ Cδ) :=
    Set.disjoint_left.mpr fun y hy hy' => hy'.2 hy.2
  have h_ae_eq : (fun y => (χ y * g y) * f y)
      =ᵐ[(volume : Measure E).restrict Ω]
      (fun y => g y * f y) := by
    have hΩ_restrict_eq : (volume : Measure E).restrict Ω =
        (volume : Measure E).restrict ((Ω ∩ Cδ) ∪ (Ω \ Cδ)) := by
      rw [← h_cover]
    rw [hΩ_restrict_eq, Measure.restrict_union h_disj h_diff_meas]
    exact (ae_add_measure_iff).mpr ⟨h_eq_on_inter, h_eq_on_diff⟩
  have h_prod_memWkp : Sobolev.Euclidean.MemWkp (d := d) k p
      (fun y => (χ y * g y) * f y) Ω :=
    Sobolev.Euclidean.MemWkp.smul_smooth_bounded (d := d) k hp1 hΩ hχ_g_smooth
      (fun j hj y _hy => hC₀_bd y j hj) hf_memWkp
  have h_memWkp : Sobolev.Euclidean.MemWkp (d := d) k p
      (fun y => g y * f y) Ω :=
    (Sobolev.Euclidean.MemWkp_congr_ae (d := d) hp1 hΩ h_ae_eq).mp h_prod_memWkp
  refine ⟨h_memWkp, ?_⟩
  have h_norm_eq : Sobolev.Euclidean.iteratedWeakSobolevNorm (d := d) k p
      (fun y => g y * f y) Ω
      = Sobolev.Euclidean.iteratedWeakSobolevNorm (d := d) k p
          (fun y => (χ y * g y) * f y) Ω :=
    (Sobolev.Euclidean.wkpNorm_congr_ae (d := d) hp1 hΩ h_ae_eq).symm
  rw [h_norm_eq]
  exact hKc_bd hf_memWkp

end Chart.SmoothDensity
end Sobolev
end Analysis
end DifferentialGeometry

end

end LocalizedMultiplication

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Analysis.Sobolev.Euclidean

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

section SmoothCoefBound

omit [CompleteSpace E] [IsManifold I ∞ M] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
lemma wkpNorm_smooth_coef_mul_ae_zero_factor_le
    (α : M) (K : ℕ)
    {coef factor : EuclN → ℝ}
    {Kkern : Set EuclN}
    (hKkern_compact : IsCompact Kkern)
    (hKkern_in : Kkern ⊆ chartTargetEuclid (I := I) (M := M) α)
    (hcoef_chart : ContDiffOn ℝ (⊤ : ℕ∞) coef
      (chartTargetEuclid (I := I) (M := M) α))
    (hfactor_memWkp : MemWkp (d := Module.finrank ℝ E) K 2 factor
      (chartTargetEuclid (I := I) (M := M) α))
    (hfactor_ae_zero : ∀ᵐ y ∂(chartLebesgueMeasure (I := I) (M := M) α),
      y ∉ Kkern → factor y = 0) :
    MemWkp (d := Module.finrank ℝ E) K 2
        (fun y => coef y * factor y)
        (chartTargetEuclid (I := I) (M := M) α) ∧
      ∃ C : ℝ, 0 ≤ C ∧
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y => coef y * factor y)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal C *
            iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 factor
              (chartTargetEuclid (I := I) (M := M) α) := by
  obtain ⟨C, hC, hbound⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Chart.SmoothDensity.wkpNorm_smul_smooth_le_of_ae_zero_off_compact
      (d := Module.finrank ℝ E) (k := K) (p := 2)
      (by norm_num)
      (chartTargetEuclid_isOpen (I := I) (M := M) α)
      hKkern_compact hKkern_in hcoef_chart
  exact ⟨(hbound factor hfactor_memWkp hfactor_ae_zero).1, C, hC,
    (hbound factor hfactor_memWkp hfactor_ae_zero).2⟩

end SmoothCoefBound

section UniformBounds

omit [CompleteSpace E] [IsManifold I ∞ M] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
lemma wkpNorm_smooth_coef_mul_ae_zero_factor_le_uniform
    (α : M) (K : ℕ)
    {coef : EuclN → ℝ}
    {Kkern : Set EuclN}
    (hKkern_compact : IsCompact Kkern)
    (hKkern_in : Kkern ⊆ chartTargetEuclid (I := I) (M := M) α)
    (hcoef_chart : ContDiffOn ℝ (⊤ : ℕ∞) coef
      (chartTargetEuclid (I := I) (M := M) α)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ factor : EuclN → ℝ,
        MemWkp (d := Module.finrank ℝ E) K 2 factor
            (chartTargetEuclid (I := I) (M := M) α) →
        (∀ᵐ y ∂(chartLebesgueMeasure (I := I) (M := M) α),
          y ∉ Kkern → factor y = 0) →
        MemWkp (d := Module.finrank ℝ E) K 2
            (fun y => coef y * factor y)
            (chartTargetEuclid (I := I) (M := M) α) ∧
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
              (fun y => coef y * factor y)
              (chartTargetEuclid (I := I) (M := M) α)
            ≤ ENNReal.ofReal C *
              iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 factor
                (chartTargetEuclid (I := I) (M := M) α) := by
  obtain ⟨C, hC, hbound⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Chart.SmoothDensity.wkpNorm_smul_smooth_le_of_ae_zero_off_compact
      (d := Module.finrank ℝ E) (k := K) (p := 2)
      (by norm_num)
      (chartTargetEuclid_isOpen (I := I) (M := M) α)
      hKkern_compact hKkern_in hcoef_chart
  exact ⟨C, hC, hbound⟩

end UniformBounds

end Chart
end Sobolev
end Analysis
end DifferentialGeometry

end
