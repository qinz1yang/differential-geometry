module

public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.PartitionOfUnity
public import DifferentialGeometry.Analysis.Integration.Measure.Family.Decomposition
public import DifferentialGeometry.Analysis.Integration.Measure.Family.TimeDerivative
public import DifferentialGeometry.Analysis.Sobolev.Chart.Defs

@[expose] public section

section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Integration.Measure.Chart



theorem lintegral_eq_of_partitionOfUnity_eqOn_support
    {X i : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    (rho : PartitionOfUnity i X Set.univ)
    (mu_i : i → Measure X) (nu : Measure X) (F : X → ℝ≥0∞)
    (hF : Measurable F) (s : Finset i)
    (hs : ∀ j, j ∉ s → ∀ x : X, rho j x = 0)
    (h : ∀ j, ∫⁻ x, ENNReal.ofReal (rho j x) * F x ∂(mu_i j) =
      ∫⁻ x, ENNReal.ofReal (rho j x) * F x ∂nu) :
    ∫⁻ x, F x ∂(Measure.sum (fun j =>
      (mu_i j).withDensity (fun x => ENNReal.ofReal (rho j x)))) =
      ∫⁻ x, F x ∂nu := by
  classical
  have hweight_meas : ∀ j, Measurable (fun x : X => ENNReal.ofReal (rho j x)) :=
    fun j => ENNReal.measurable_ofReal.comp (rho j).continuous.measurable
  rw [lintegral_sum_measure]
  have hterm : ∀ j, ∫⁻ x, F x ∂((mu_i j).withDensity
      (fun x => ENNReal.ofReal (rho j x))) =
      ∫⁻ x, ENNReal.ofReal (rho j x) * F x ∂(mu_i j) := by
    intro j
    rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ (mu_i j)
      (hweight_meas j).aemeasurable]
    · rfl
    · exact Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  simp_rw [hterm]
  have hzero_mu : ∀ j, j ∉ s →
      ∫⁻ x, ENNReal.ofReal (rho j x) * F x ∂(mu_i j) = 0 := by
    intro j hj
    have hzero : (fun x : X => ENNReal.ofReal (rho j x) * F x) = 0 := by
      funext x
      rw [hs j hj x, ENNReal.ofReal_zero, zero_mul]
      rfl
    calc
      ∫⁻ x, ENNReal.ofReal (rho j x) * F x ∂(mu_i j)
          = ∫⁻ x, (0 : ℝ≥0∞) ∂(mu_i j) := by
            refine lintegral_congr (fun x => ?_)
            exact congrFun hzero x
      _ = 0 := lintegral_zero
  have hzero_nu : ∀ j, j ∉ s →
      ∫⁻ x, ENNReal.ofReal (rho j x) * F x ∂nu = 0 := by
    intro j hj
    have hzero : (fun x : X => ENNReal.ofReal (rho j x) * F x) = 0 := by
      funext x
      rw [hs j hj x, ENNReal.ofReal_zero, zero_mul]
      rfl
    calc
      ∫⁻ x, ENNReal.ofReal (rho j x) * F x ∂nu
          = ∫⁻ x, (0 : ℝ≥0∞) ∂nu := by
            refine lintegral_congr (fun x => ?_)
            exact congrFun hzero x
      _ = 0 := lintegral_zero
  calc
    ∑' j, ∫⁻ x, ENNReal.ofReal (rho j x) * F x ∂(mu_i j)
        = ∑ j ∈ s, ∫⁻ x, ENNReal.ofReal (rho j x) * F x ∂(mu_i j) := by
          rw [tsum_eq_sum]
          exact hzero_mu
    _ = ∑ j ∈ s, ∫⁻ x, ENNReal.ofReal (rho j x) * F x ∂nu :=
          Finset.sum_congr rfl (fun j _ => h j)
    _ = ∫⁻ x, ∑ j ∈ s, ENNReal.ofReal (rho j x) * F x ∂nu := by
          rw [lintegral_finsetSum s]
          intro j _
          exact (hweight_meas j).mul hF
    _ = ∫⁻ x, F x ∂nu := by
          refine lintegral_congr (fun x => ?_)
          rw [← Finset.sum_mul,
            ← ENNReal.ofReal_sum_of_nonneg (fun j _ => rho.nonneg j x)]
          have hsupp_sub : Function.support (fun j : i => rho j x) ⊆ s := by
            intro j hj
            by_contra hjnot
            have hjne : rho j x ≠ 0 := by
              simpa [Function.mem_support] using hj
            exact hjne (hs j hjnot x)
          have hsum : ∑ j ∈ s, rho j x = 1 := by
            rw [← finsum_eq_sum_of_support_subset _ hsupp_sub]
            exact rho.sum_eq_one (Set.mem_univ x)
          rw [hsum, _root_.ENNReal.ofReal_one, one_mul]



end DifferentialGeometry.Analysis.Integration.Measure.Chart

end

end

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Analysis.Integration.Measure.Chart




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
local instance Localization.instMeasurableSpace_differentialGeometry_1 : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

lemma chartAtlasPOU_finset_sum_eq_one
    [T2Space M] [CompactSpace M]
    (x : M) :
    ∑ α ∈ DifferentialGeometry.Analysis.Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M),
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α : M → ℝ) x = 1 := by
  classical
  have hsubset :
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M).finsupport x ⊆
        DifferentialGeometry.Analysis.Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M) := by
    intro α hα
    rw [DifferentialGeometry.Analysis.Integration.Measure.Family.chartAtlasPOU_finset_mem]
    rw [SmoothPartitionOfUnity.mem_finsupport] at hα
    exact ⟨x, hα⟩
  exact (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M).sum_finsupport' x
    (Set.mem_univ x) hsubset

theorem riemannianMeasure_lintegral_eq_chartLocalMeasure_of_supportIn
    [T2Space M] [CompactSpace M]
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (α : M)
    {F : M → ℝ≥0∞} (hF : Measurable F)
    (hF_support : ∀ x, x ∉ (chartAt H α).source → F x = 0) :
    ∫⁻ x, F x ∂(DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianMeasure (I := I) g
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M)) =
      ∫⁻ x, F x ∂(DifferentialGeometry.Analysis.Integration.Measure.Chart.chartLocalMeasure (I := I) g α) := by
  classical
  have h_each : ∀ β : M,
      ∫⁻ x, ENNReal.ofReal
            ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M β : M → ℝ) x) * F x
          ∂(DifferentialGeometry.Analysis.Integration.Measure.Chart.chartLocalMeasure (I := I) g β) =
        ∫⁻ x, ENNReal.ofReal
            ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M β : M → ℝ) x) * F x
          ∂(DifferentialGeometry.Analysis.Integration.Measure.Chart.chartLocalMeasure (I := I) g α) := by
    intro β
    by_cases hβ : β = α
    · subst β
      rfl
    · apply DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartLocalMeasure_lintegral_eq_of_support_in_overlap
        (I := I) g β α
      · exact ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.measurable_ofReal_pou_weight
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) β)).mul hF
      · intro x hx_not_overlap
        simp only [Set.mem_inter_iff, not_and] at hx_not_overlap
        by_cases hxβ : x ∈ (chartAt H β).source
        · have hxα : x ∉ (chartAt H α).source := hx_not_overlap hxβ
          rw [hF_support x hxα]
          simp
        · have hρβ_zero :
              (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M β : M → ℝ) x = 0 := by
            have hsub :=
              DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate (I := I) (M := M) β
            have hxnotsupp : x ∉ tsupport
                (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M β : M → ℝ) := by
              intro hcontra
              exact hxβ (hsub hcontra)
            exact image_eq_zero_of_notMem_tsupport hxnotsupp
          rw [hρβ_zero]
          simp
  have h := DifferentialGeometry.Analysis.Integration.Measure.Chart.lintegral_eq_of_partitionOfUnity_eqOn_support
    (rho := (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M).toPartitionOfUnity)
    (mu_i := fun β : M => DifferentialGeometry.Analysis.Integration.Measure.Chart.chartLocalMeasure (I := I) g β)
    (nu := DifferentialGeometry.Analysis.Integration.Measure.Chart.chartLocalMeasure (I := I) g α)
    (F := F) hF
    (DifferentialGeometry.Analysis.Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M))
    (fun β hβ x =>
      DifferentialGeometry.Analysis.Integration.Measure.Family.chartAtlasPOU_weight_zero_of_notMem
        (I := I) (M := M) hβ x)
    h_each
  simpa [DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianMeasure_def] using h

def pullbackToM
    (I : ModelWithCorners ℝ E H) (α : M)
    (w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) : M → ℝ := by
  classical
  exact fun x =>
    if x ∈ (chartAt H α).source then
      w (toEuclidean (extChartAt I α x))
    else 0

omit [IsManifold I ∞ M] in
lemma pullbackToM_apply_of_mem (α : M)
    (w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ)
    {x : M} (hx : x ∈ (chartAt H α).source) :
    pullbackToM (M := M) I α w x =
      w (toEuclidean (extChartAt I α x)) := by
  classical
  unfold pullbackToM; simp [hx]

omit [IsManifold I ∞ M] in
lemma pullbackToM_apply_of_notMem (α : M)
    (w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ)
    {x : M} (hx : x ∉ (chartAt H α).source) :
    pullbackToM (M := M) I α w x = 0 := by
  classical
  unfold pullbackToM; simp [hx]

omit [IsManifold I ∞ M] in
lemma pullbackToM_support_subset_source (α : M)
    (w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) :
    Function.support (pullbackToM (M := M) I α w) ⊆ (chartAt H α).source := by
  intro x hx
  by_contra h
  apply hx
  exact pullbackToM_apply_of_notMem (M := M) (I := I) α w h

omit [IsManifold I ∞ M] in
lemma pullbackToM_add (α : M)
    (w₁ w₂ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) :
    pullbackToM (M := M) I α (fun y => w₁ y + w₂ y) =
      fun x => pullbackToM (M := M) I α w₁ x +
        pullbackToM (M := M) I α w₂ x := by
  classical
  funext x
  unfold pullbackToM
  by_cases hx : x ∈ (chartAt H α).source
  · simp [hx]
  · simp [hx]

omit [IsManifold I ∞ M] in
lemma pullbackToM_sub (α : M)
    (w₁ w₂ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) :
    pullbackToM (M := M) I α (fun y => w₁ y - w₂ y) =
      fun x => pullbackToM (M := M) I α w₁ x -
        pullbackToM (M := M) I α w₂ x := by
  classical
  funext x
  unfold pullbackToM
  by_cases hx : x ∈ (chartAt H α).source
  · simp [hx]
  · simp [hx]

omit [IsManifold I ∞ M] in
lemma pullbackToM_chartPushed
    (ρ : SmoothPartitionOfUnity M I M Set.univ)
    (hρ : ρ.IsSubordinate (fun α : M => (chartAt H α).source))
    (α : M) (u : M → ℝ) :
    pullbackToM (M := M) I α
      (Sobolev.Chart.chartPushed (I := I) (M := M) ρ α u) =
        fun x => (ρ α : C^∞⟮I, M; ℝ⟯) x * u x := by
  classical
  funext x
  by_cases hx : x ∈ (chartAt H α).source
  · rw [pullbackToM_apply_of_mem (M := M) (I := I) α _ hx]
    unfold Sobolev.Chart.chartPushed
    have htoeucl : toEuclidean.symm (toEuclidean (extChartAt I α x)) = extChartAt I α x := by
      simp
    rw [htoeucl]
    have hsymm : (extChartAt I α).symm (extChartAt I α x) = x := by
      apply (extChartAt I α).left_inv
      rw [DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source
        (I := I) (M := M)]
      exact hx
    rw [hsymm]
  · rw [pullbackToM_apply_of_notMem (M := M) (I := I) α _ hx]
    have hxnotsupp : x ∉ tsupport ((ρ α : C^∞⟮I, M; ℝ⟯) : M → ℝ) := by
      intro hcontra
      exact hx (hρ α hcontra)
    have hρα_zero : ((ρ α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x = 0 :=
      image_eq_zero_of_notMem_tsupport hxnotsupp
    rw [hρα_zero]
    ring




end DifferentialGeometry.Analysis.Integration.Measure.Chart
