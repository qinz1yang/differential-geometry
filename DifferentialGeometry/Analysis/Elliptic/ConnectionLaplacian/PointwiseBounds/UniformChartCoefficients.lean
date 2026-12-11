module

public import DifferentialGeometry.Geometry.Connection.Laplacian.Iterates
public import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.WeakSolution.Defs

@[expose] public section

open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set IsManifold ContinuousLinearMap Filter
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Coordinates.Tensor.Components
open DifferentialGeometry.Geometry.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
lemma pouTsupport_image_isCompact (α : M) :
    IsCompact
      ((fun b : M => (toEuclidean (E := E)) ((extChartAt I α) b)) ''
        tsupport (fun x : M =>
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)) := by
  classical
  have h_tsupp_compact : IsCompact (tsupport
      (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)) :=
    (isClosed_tsupport _).isCompact
  have h_tsupp_sub :
      tsupport (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ⊆
        (extChartAt I α).source := by
    intro x hx
    rw [extChartAt_source (I := I)]
    exact DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I M α hx
  have h_cont_extChart : ContinuousOn (extChartAt I α)
      (tsupport (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)) :=
    (continuousOn_extChartAt α).mono h_tsupp_sub
  have h_image_compact : IsCompact ((extChartAt I α) ''
      tsupport (fun x : M =>
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)) :=
    h_tsupp_compact.image_of_continuousOn h_cont_extChart
  have h_te_image_compact : IsCompact
      ((toEuclidean (E := E)) ''
        ((extChartAt I α) ''
          tsupport (fun x : M =>
              ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x))) :=
    h_image_compact.image toEuclidean.continuous
  have h_image_eq :
      ((fun b : M => (toEuclidean (E := E)) ((extChartAt I α) b)) ''
        tsupport (fun x : M =>
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)) =
      (toEuclidean (E := E)) ''
        ((extChartAt I α) ''
          tsupport (fun x : M =>
              ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)) := by
    rw [Set.image_image]
  rw [h_image_eq]
  exact h_te_image_compact

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
lemma pouTsupport_image_subset_chartTargetEuclid (α : M) :
    ((fun b : M => (toEuclidean (E := E)) ((extChartAt I α) b)) ''
      tsupport (fun x : M =>
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)) ⊆
      Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α := by
  classical
  rintro y ⟨b, hb_tsupp, rfl⟩
  have hb_source : b ∈ (extChartAt I α).source := by
    rw [extChartAt_source (I := I)]
    exact DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate
      I M α hb_tsupp
  have hb_target : (extChartAt I α) b ∈ (extChartAt I α).target :=
    (extChartAt I α).map_source hb_source
  exact ⟨(extChartAt I α) b, hb_target, rfl⟩

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma exists_sup_bound_of_contDiffOn_on_compact_subset
    {U : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    {K : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hK : IsCompact K)
    (hKU : K ⊆ U) {f : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, |f y| ≤ C := by
  classical
  have hcont : ContinuousOn f U := hf.continuousOn
  have hcontK : ContinuousOn f K := hcont.mono hKU
  have hcontK_abs : ContinuousOn (fun y => |f y|) K := hcontK.abs
  rcases hK.bddAbove_image hcontK_abs with ⟨B, hB⟩
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro y hy
  exact (hB ⟨y, hy, rfl⟩).trans (le_max_left _ _)

omit [I.Boundaryless] in
omit [BoundarylessManifold I M] in
theorem rawTensorConnLap_chartα_coeffs_uniform_bound_on_pouTsupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (idx : Fin r → Fin (Module.finrank ℝ E))
    (jdx : Fin s → Fin (Module.finrank ℝ E))
    (T₀ : SmoothCcTensor g r s) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (b : M),
        b ∈ tsupport (fun x : M =>
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
          chartLeviCivitaGoodSet (I := I) α →
        (tensorChartComponentRaw (I := I) (M := M) g r s
              (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s T₀) α idx jdx b) ^ 2 ≤
          K * (∑ k : Fin (Module.finrank ℝ E),
                ∑ l : Fin (Module.finrank ℝ E),
                  (euclidPartial (E := E) l
                    (euclidPartial (E := E) k
                      (Integration.Measure.Chart.chartPushedRaw I α
                        (tensorChartComponentRaw
                          (I := I) (M := M) g r s T₀ α idx jdx)))
                    ((toEuclidean (E := E)) ((extChartAt I α) b))) ^ 2 + 1) := by
  classical
  let K_set : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    (fun b : M => (toEuclidean (E := E)) ((extChartAt I α) b)) ''
      tsupport (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)
  have hK_compact : IsCompact K_set :=
    pouTsupport_image_isCompact (I := I) (M := M) α
  have hK_sub : K_set ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α :=
    pouTsupport_image_subset_chartTargetEuclid (I := I) (M := M) α
  have h_raw_contDiffOn : ContDiffOn ℝ ∞
      (Integration.Measure.Chart.chartPushedRaw I α
        (tensorChartComponentRaw (I := I) (M := M) g r s
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s T₀) α idx jdx))
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    TensorRegularity.WeakSolution.chartPushedRaw_tensorChartComponentRaw_contDiffOn (I := I) (M := M) g r s
      (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s T₀) α idx jdx
  obtain ⟨B, _hB_nn, hB_bd⟩ :=
    exists_sup_bound_of_contDiffOn_on_compact_subset hK_compact hK_sub h_raw_contDiffOn
  refine ⟨B ^ 2, sq_nonneg B, ?_⟩
  intro b hb_inter
  let y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (toEuclidean (E := E)) ((extChartAt I α) b)
  have hy_K : y ∈ K_set := ⟨b, hb_inter.1, rfl⟩
  have hy_chartTarget : y ∈ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α := hK_sub hy_K
  have hb_source : b ∈ (extChartAt I α).source :=
    chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hb_inter.2
  have h_value :
      (Integration.Measure.Chart.chartPushedRaw I α
        (tensorChartComponentRaw (I := I) (M := M) g r s
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s T₀) α idx jdx)) y =
      tensorChartComponentRaw (I := I) (M := M) g r s
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s T₀) α idx jdx b := by
    rw [Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) α _ hy_chartTarget]
    simp only [y, (toEuclidean (E := E)).symm_apply_apply,
      (extChartAt I α).left_inv hb_source]
  have h_sq :
      (tensorChartComponentRaw (I := I) (M := M) g r s
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s T₀) α idx jdx b) ^ 2 ≤ B ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (hB_bd y hy_K) 2
    rw [sq_abs, h_value] at h
    exact h
  let S : ℝ := ∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
    (euclidPartial (E := E) l
      (euclidPartial (E := E) k
        (Integration.Measure.Chart.chartPushedRaw I α
          (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α idx jdx))) y) ^ 2
  have hS_nn : 0 ≤ S :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  change (tensorChartComponentRaw (I := I) (M := M) g r s
    (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s T₀) α idx jdx b) ^ 2 ≤ B ^ 2 * (S + 1)
  calc
    _ ≤ B ^ 2 := h_sq
    _ = B ^ 2 * 1 := (mul_one _).symm
    _ ≤ B ^ 2 * (S + 1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hS_nn) (sq_nonneg B)

end Elliptic
end Analysis
end DifferentialGeometry

end
