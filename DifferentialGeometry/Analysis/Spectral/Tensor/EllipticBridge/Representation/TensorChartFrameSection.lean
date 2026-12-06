module

public import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.WeakSolution.WeakSolutionHeadline
public import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.DirichletForm.ChartIntegrationByParts

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators Matrix
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity
open DifferentialGeometry.Analysis.Laplacian.ChartLocalLaplacian
open DifferentialGeometry.Analysis.Laplacian.MetricExtension hiding chartTargetEuclid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
lemma componentBump_contMDiffOn
    (α : M) {f : EuclN → ℝ}
    (hf : ContDiffOn ℝ ∞ f (chartTargetEuclid (I := I) (M := M) α))
    (hf_support : tsupport f ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (chartTestPullback (I := I) α f)
      (chartAt H α).source :=
  chartTestPullback_contMDiffOn (I := I) (M := M) α
    (contDiff_of_contDiffOn_chartTarget_of_tsupport_subset (I := I) (M := M) α hf hf_support)

noncomputable def tensorBundleSectionOfChartComponents
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (u : TensorCompIdx (E := E) r s → EuclN → ℝ)
    (hu : ∀ P, ContDiffOn ℝ ∞ (u P)
      (chartTargetEuclid (I := I) (M := M) α))
    (hsupp : ∀ P, HasCompactSupport (u P) ∧
      tsupport (u P) ⊆ chartTargetEuclid (I := I) (M := M) α) :
    SmoothCcTensor g r s := by
  haveI : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  classical
  exact
    ∑ P : TensorCompIdx (E := E) r s,
      chartBasisTensorSection (I := I) (M := M) g r s α
        (chartTestPullback (I := I) α (u P))
        (componentBump_contMDiffOn (I := I) (M := M) α (hu P) (hsupp P).2)
        (chartTestPullback_tsupport_subset_source (I := I) (M := M) α
          (hsupp P).1 (hsupp P).2)
        P

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma tensorBundleSectionOfChartComponents_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (u : TensorCompIdx (E := E) r s → EuclN → ℝ)
    (hu : ∀ P, ContDiffOn ℝ ∞ (u P)
      (chartTargetEuclid (I := I) (M := M) α))
    (hsupp : ∀ P, HasCompactSupport (u P) ∧
      tsupport (u P) ⊆ chartTargetEuclid (I := I) (M := M) α) :
    tensorBundleSectionOfChartComponents (I := I) (M := M) g r s α u hu hsupp =
      ∑ P : TensorCompIdx (E := E) r s,
        chartBasisTensorSection (I := I) (M := M) g r s α
          (chartTestPullback (I := I) α (u P))
          (componentBump_contMDiffOn (I := I) (M := M) α (hu P) (hsupp P).2)
          (chartTestPullback_tsupport_subset_source (I := I) (M := M) α
            (hsupp P).1 (hsupp P).2)
          P := by
  classical
  rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem tensorBundleSectionOfChartComponents_toSection_eq_zero_off_source
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (u : TensorCompIdx (E := E) r s → EuclN → ℝ)
    (hu : ∀ P, ContDiffOn ℝ ∞ (u P)
      (chartTargetEuclid (I := I) (M := M) α))
    (hsupp : ∀ P, HasCompactSupport (u P) ∧
      tsupport (u P) ⊆ chartTargetEuclid (I := I) (M := M) α)
    {x : M} (hx : x ∉ (chartAt H α).source) :
    (tensorBundleSectionOfChartComponents (I := I) (M := M) g r s α
        u hu hsupp).toSection x = 0 := by
  classical
  rw [tensorBundleSectionOfChartComponents_eq (I := I) (M := M) g r s α u hu hsupp]
  set S : TensorCompIdx (E := E) r s → SmoothCcTensor g r s :=
    fun P => chartBasisTensorSection (I := I) (M := M) g r s α
      (chartTestPullback (I := I) α (u P))
      (componentBump_contMDiffOn (I := I) (M := M) α (hu P) (hsupp P).2)
      (chartTestPullback_tsupport_subset_source (I := I) (M := M) α
        (hsupp P).1 (hsupp P).2) P with hS_def
  have h_sum_section :
      (∑ P : TensorCompIdx (E := E) r s, S P).toSection =
        ∑ P : TensorCompIdx (E := E) r s, (S P).toSection :=
    map_sum (SmoothCcTensor.toSectionAddHom (I := I) (M := M) (g := g)
      (r := r) (s := s)) _ _
  have h_coe : ⇑(∑ P : TensorCompIdx (E := E) r s, (S P).toSection) =
      ∑ P : TensorCompIdx (E := E) r s, ⇑(S P).toSection :=
    map_sum (ContMDiffSection.coeAddHom I (TensorRSModel r s ℝ E) ∞
      (fun b : M => TensorRSSpace r s I b)) _ _
  have h_eval : (∑ P : TensorCompIdx (E := E) r s, S P).toSection x =
      ∑ P : TensorCompIdx (E := E) r s, (S P).toSection x := by
    rw [h_sum_section]
    have := congrFun h_coe x
    rw [Finset.sum_apply] at this
    exact this
  rw [h_eval]
  refine Finset.sum_eq_zero (fun P _ => ?_)
  rw [hS_def, chartBasisTensorSection_toSection_apply (I := I) (M := M) g r s α
    (componentBump_contMDiffOn (I := I) (M := M) α (hu P) (hsupp P).2)
    (chartTestPullback_tsupport_subset_source (I := I) (M := M) α
      (hsupp P).1 (hsupp P).2) P x,
    chartTestPullback_apply_of_notMem (I := I) α _ hx, zero_smul]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem tensorChartComponentRaw_tensorBundleSectionOfChartComponents
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (u : TensorCompIdx (E := E) r s → EuclN → ℝ)
    (hu : ∀ P, ContDiffOn ℝ ∞ (u P)
      (chartTargetEuclid (I := I) (M := M) α))
    (hsupp : ∀ P, HasCompactSupport (u P) ∧
      tsupport (u P) ⊆ chartTargetEuclid (I := I) (M := M) α)
    (P : TensorCompIdx (E := E) r s)
    {y : EuclN} (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    tensorChartComponentRaw (I := I) (M := M) g r s
        (tensorBundleSectionOfChartComponents (I := I) (M := M) g r s α
          u hu hsupp)
        α P.1 P.2 ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) =
      u P y := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  classical
  rw [tensorBundleSectionOfChartComponents_eq (I := I) (M := M) g r s α
    u hu hsupp]
  have hsum : ∀ (t : Finset (TensorCompIdx (E := E) r s))
      (S : TensorCompIdx (E := E) r s → SmoothCcTensor g r s),
      tensorChartComponentRaw (I := I) (M := M) g r s (∑ i ∈ t, S i)
          α P.1 P.2 ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) =
        ∑ i ∈ t, tensorChartComponentRaw (I := I) (M := M) g r s (S i)
          α P.1 P.2 ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) := by
    intro t S
    simp only [tensorChartComponentRaw, tensorTrivProj_finsetSum, map_sum]
  rw [hsum]
  have hterm : ∀ Q : TensorCompIdx (E := E) r s,
      tensorChartComponentRaw (I := I) (M := M) g r s
          (chartBasisTensorSection (I := I) (M := M) g r s α
            (chartTestPullback (I := I) α (u Q))
            (componentBump_contMDiffOn (I := I) (M := M) α (hu Q) (hsupp Q).2)
            (chartTestPullback_tsupport_subset_source (I := I) (M := M) α
              (hsupp Q).1 (hsupp Q).2)
            Q)
          α P.1 P.2 ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) =
        chartPushedRaw I α (chartTestPullback (I := I) α (u Q)) y *
          (if (P.1, P.2) = Q then (1 : ℝ) else 0) :=
    fun Q => chartBasisTensorSection_chartComp (I := I) (M := M) g r s α
      (componentBump_contMDiffOn (I := I) (M := M) α (hu Q) (hsupp Q).2)
      (chartTestPullback_tsupport_subset_source (I := I) (M := M) α
        (hsupp Q).1 (hsupp Q).2)
      Q P.1 P.2 hy
  rw [Finset.sum_congr rfl (fun Q _ => hterm Q)]
  rw [Finset.sum_eq_single P]
  · rw [show ((P.1, P.2) : TensorCompIdx (E := E) r s) = P from Prod.ext rfl rfl]
    rw [ite_eq_left rfl, mul_one]
    exact chartPushedRaw_chartTestPullback_eqOn (I := I) (M := M) α (u P) hy
  · intro Q _ hne
    rw [show ((P.1, P.2) : TensorCompIdx (E := E) r s) = P from Prod.ext rfl rfl]
    rw [ite_eq_right (fun h => hne h.symm), mul_zero]
  · intro hP
    exact absurd (Finset.mem_univ P) hP

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry
