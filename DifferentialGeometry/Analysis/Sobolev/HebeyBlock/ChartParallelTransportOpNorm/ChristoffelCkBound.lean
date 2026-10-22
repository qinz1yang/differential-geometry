import DifferentialGeometry.Analysis.Calculus.AnalyticTransfer
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.CoefficientPullback
import DifferentialGeometry.Analysis.Integration.L2.Basic
import DifferentialGeometry.Analysis.Integration.Measure.Family.Basic
import DifferentialGeometry.Analysis.Sobolev.Chart.AtlasNorm.Atlas
import DifferentialGeometry.Analysis.Sobolev.Chart.BanachCompleteness.Banach
import DifferentialGeometry.Analysis.Sobolev.Chart.Defs
import DifferentialGeometry.Analysis.Sobolev.Manifold.Rellich.Compactness
import DifferentialGeometry.Analysis.Sobolev.Tensor.Chart.Components
import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.Components.ChristoffelDecomp
import DifferentialGeometry.Analysis.Spectral.Tensor.Rellich.Resolvent
import DifferentialGeometry.Analysis.Spectral.Tensor.TrivProj.ChristoffelBilinear
import DifferentialGeometry.Bundle.ContinuousLinearMapSection.Basic
import DifferentialGeometry.External.DeGiorgi.SobolevSpace
import DifferentialGeometry.Geometry.Connection.LeviCivita.Chart.Local
import DifferentialGeometry.Geometry.Connection.Realization.Basic
import DifferentialGeometry.Geometry.Connection.Realization.TensorNabla
import DifferentialGeometry.Geometry.Connection.RicciIdentity.MixedComponents
import DifferentialGeometry.Geometry.Connection.RicciIdentity.Tensor0S.Formula
import DifferentialGeometry.Geometry.Connection.TensorNabla.Regularity.TensorRS
import DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.ConnectionDifference
import DifferentialGeometry.Geometry.Coordinates.NablaComponents.TensorRS.RankOneTwo
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Defs
import DifferentialGeometry.Geometry.Curvature.Riemann.Ricci
import DifferentialGeometry.Geometry.Metric.Basic
import DifferentialGeometry.Geometry.Metric.Comparison.BallMonotonicity
import DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.Riemannian
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Bundle.InnerProduct
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Calculus.CovariantDerivative
import DifferentialGeometry.Geometry.Operator.Family.Basic
import DifferentialGeometry.Geometry.Operator.Hessian.Trace.ChartGramRegularity
import DifferentialGeometry.Geometry.Operator.Hessian.Trace.Realization
import DifferentialGeometry.Geometry.Operator.Hessian.TraceFormula
import DifferentialGeometry.Tensor.Multilinear.Curry.Basic
import DifferentialGeometry.Tensor.Multilinear.Smoothness.LinearIsometry
import DifferentialGeometry.Tensor.Product.Basis
import DifferentialGeometry.Tensor.RSTensor.PositiveSemidefinite

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.Analysis.Sobolev.HebeyBlock

open Bundle
open scoped Manifold ContDiff BigOperators
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

noncomputable local instance instNormedAddCommGroupContinuousLinearMapRealIdChristoffelCkBound :
    NormedAddCommGroup (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance instNormedSpaceRealContinuousLinearMapIdChristoffelCkBound :
    NormedSpace ℝ (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace

noncomputable local instance instNormedAddCommGroupContinuousLinearMapBilinearChristoffelCkBound :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance instNormedSpaceRealContinuousLinearMapBilinearChristoffelCkBound :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace

private theorem exists_iteratedFDeriv_norm_bound_on_compact
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : F → G) (U K : Set F) (hU_open : IsOpen U)
    (hK_compact : IsCompact K) (hK_sub : K ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ‖iteratedFDeriv ℝ j f y‖ ≤ C := by
  have hU_uniqueDiff : UniqueDiffOn ℝ U := hU_open.uniqueDiffOn
  have hwithin_eq : ∀ y ∈ U,
      iteratedFDerivWithin ℝ j f U y = iteratedFDeriv ℝ j f y :=
    fun y hy => iteratedFDerivWithin_of_isOpen j hU_open hy
  have hcont : ContinuousOn (fun y => iteratedFDerivWithin ℝ j f U y) U :=
    hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hU_uniqueDiff
  by_cases hKne : K.Nonempty
  · have hiter : ContinuousOn (iteratedFDerivWithin ℝ j f U) K :=
      hcont.mono hK_sub
    have hnorm : ContinuousOn (fun y =>
        ‖iteratedFDerivWithin ℝ j f U y‖) K :=
      continuous_norm.comp_continuousOn hiter
    obtain ⟨y₀, hy₀_K, hy₀_max⟩ := hK_compact.exists_isMaxOn hKne hnorm
    refine ⟨‖iteratedFDerivWithin ℝ j f U y₀‖, norm_nonneg _, ?_⟩
    intro y hy
    have hle : ‖iteratedFDerivWithin ℝ j f U y‖ ≤
        ‖iteratedFDerivWithin ℝ j f U y₀‖ := hy₀_max hy
    rw [hwithin_eq y (hK_sub hy)] at hle
    exact hle
  · refine ⟨0, le_refl _, ?_⟩
    intro y hy
    exact (hKne ⟨y, hy⟩).elim

private theorem exists_iteratedFDeriv_norm_bound_on_compact_range
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : F → G) (U K : Set F) (hU_open : IsOpen U)
    (hK_compact : IsCompact K) (hK_sub : K ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ∈ Finset.range k, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ j f y‖ ≤ C := by
  induction k with
  | zero =>
    exact ⟨0, le_rfl, fun j hj => (Finset.notMem_empty j hj).elim⟩
  | succ k ih =>
    obtain ⟨C, hC, hC_bound⟩ := ih
    obtain ⟨D, hD, hD_bound⟩ :=
      exists_iteratedFDeriv_norm_bound_on_compact f U K hU_open hK_compact hK_sub hf k
    refine ⟨max C D, hC.trans (le_max_left C D), ?_⟩
    intro j hj y hy
    rcases lt_or_eq_of_le (Finset.mem_range_succ_iff.mp hj) with hj | rfl
    · exact (hC_bound j (Finset.mem_range.mpr hj) y hy).trans (le_max_left C D)
    · exact (hD_bound y hy).trans (le_max_right C D)

private theorem smulRight_pair_smul
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a b : F →L[ℝ] ℝ) (c : ℝ) (w : F) :
    a.smulRight (b.smulRight (c • w)) = c • a.smulRight (b.smulRight w) := by
  refine ContinuousLinearMap.ext (fun x => ContinuousLinearMap.ext (fun y => ?_))
  change a x • (b y • (c • w)) = c • (a x • (b y • w))
  rw [smul_comm (b y) c w, smul_comm (a x) c (b y • w)]

private theorem contDiffOn_smulRight_pair
    {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X → ℝ} {U : Set X} (hf : ContDiffOn ℝ ∞ f U)
    (a b : F →L[ℝ] ℝ) (w : F) :
    ContDiffOn ℝ ∞ (fun z => a.smulRight (b.smulRight (f z • w))) U := by
  exact (hf.smul_const (a.smulRight (b.smulRight w))).congr
    (fun z _ => smulRight_pair_smul a b (f z) w)

omit [CompactSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem christoffelBilin_contDiffOn_chartTargetEuclid [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M) :
    ContDiffOn ℝ ∞
      (fun z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        chartChristoffelBilin (I := I) (M := M) g α
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm z)))
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  let n : ℕ := Module.finrank ℝ E
  let Φ : EuclideanSpace ℝ (Fin n) → (E →L[ℝ] E →L[ℝ] E) := fun z =>
    chartChristoffelBilin (I := I) (M := M) g α
      ((extChartAt I α).symm ((toEuclidean (E := E)).symm z))
  let U : Set (EuclideanSpace ℝ (Fin n)) := chartTargetEuclid (I := I) (M := M) α
  let A : E → (E →L[ℝ] E →L[ℝ] E) := fun x =>
    ∑ i : Fin n, ∑ j : Fin n, ∑ κ : Fin n,
      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord i).toContinuousLinearMap.smulRight
        (((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord j).toContinuousLinearMap.smulRight
          (chartChristoffel (I := I) g α i j κ x •
            (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) κ))
  let Ψ : EuclideanSpace ℝ (Fin n) → (E →L[ℝ] E →L[ℝ] E) := fun z =>
    A ((toEuclidean (E := E)).symm z)
  have h_toE_symm_mem_target : ∀ {y : EuclideanSpace ℝ (Fin n)},
      y ∈ U → (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
    intro y hy
    rcases hy with ⟨z, hz_target, hz_eq⟩
    have hyz : (toEuclidean (E := E)).symm y = z := by
      rw [← hz_eq]; simp
    rw [hyz]
    exact hz_target
  have hΦΨ_on_U : Set.EqOn Φ Ψ U := by
    intro y hy
    have hy_target : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target :=
      h_toE_symm_mem_target hy
    have h_right_inv :
        (extChartAt I α) ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) =
          (toEuclidean (E := E)).symm y :=
      (extChartAt I α).right_inv hy_target
    exact congrArg A h_right_inv
  have h_target_eq_interior :
      (extChartAt I α).target = interior ((extChartAt I α).target : Set E) :=
    (isOpen_extChartAt_target (I := I) α).interior_eq.symm
  have h_toE_symm_contDiff : ContDiff ℝ ∞
      (fun z : EuclideanSpace ℝ (Fin n) => (toEuclidean (E := E)).symm z) :=
    (toEuclidean (E := E)).symm.contDiff
  have h_chart_chr_scalar_contDiffOn : ∀ i j κ : Fin n,
      ContDiffOn ℝ ∞
        (fun z : EuclideanSpace ℝ (Fin n) =>
          chartChristoffel (I := I) g α i j κ ((toEuclidean (E := E)).symm z)) U := by
    intro i j κ
    have h_inner_contDiff : ContDiffOn ℝ ∞
        (fun z : EuclideanSpace ℝ (Fin n) => (toEuclidean (E := E)).symm z) Set.univ :=
      h_toE_symm_contDiff.contDiffOn
    have h_outer_contDiffOn : ContDiffOn ℝ ∞
        (chartChristoffel (I := I) g α i j κ)
        (interior ((extChartAt I α).target : Set E)) :=
      chartChristoffel_contDiffOn_interior (I := I) g α i j κ
    have h_maps : Set.MapsTo (fun z : EuclideanSpace ℝ (Fin n) =>
        (toEuclidean (E := E)).symm z)
        U (interior ((extChartAt I α).target : Set E)) := by
      intro z hz
      have hz_target : (toEuclidean (E := E)).symm z ∈ (extChartAt I α).target :=
        h_toE_symm_mem_target hz
      rw [← h_target_eq_interior]
      exact hz_target
    exact h_outer_contDiffOn.comp (h_inner_contDiff.mono (Set.subset_univ _)) h_maps
  have hΨ_contDiffOn : ContDiffOn ℝ ∞ Ψ U := by
    refine ContDiffOn.sum (fun i _ => ?_)
    refine ContDiffOn.sum (fun j _ => ?_)
    refine ContDiffOn.sum (fun κ _ => ?_)
    exact contDiffOn_smulRight_pair (h_chart_chr_scalar_contDiffOn i j κ)
      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord i).toContinuousLinearMap
      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord j).toContinuousLinearMap
      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) κ)
  have hΦ_contDiffOn : ContDiffOn ℝ ∞ Φ U :=
    hΨ_contDiffOn.congr (fun y hy => hΦΨ_on_U hy)
  exact hΦ_contDiffOn

omit [CompactSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem christoffel_Ck_bound_from_metric_Ck1 [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (k : ℕ) (α : M)
    {K : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hK_compact : IsCompact K)
    (hK_sub : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ j ∈ Finset.range k,
        ∀ y ∈ K,
          ‖iteratedFDeriv ℝ j
              (fun z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
                chartChristoffelBilin (I := I) (M := M) g α
                  ((extChartAt I α).symm ((toEuclidean (E := E)).symm z)))
              y‖ ≤ C := by
  exact exists_iteratedFDeriv_norm_bound_on_compact_range _ _ K
    (chartTargetEuclid_isOpen (I := I) (M := M) α) hK_compact hK_sub
    (christoffelBilin_contDiffOn_chartTargetEuclid g α) k

end DifferentialGeometry.Analysis.Sobolev.HebeyBlock
