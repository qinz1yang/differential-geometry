module

public import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.DirichletForm.CovChartMetricGramInv
public import Mathlib.Topology.UniformSpace.Uniformizable
public import DifferentialGeometry.Analysis.Elliptic.Operator.ChartMeasureEquiv
public import DifferentialGeometry.Analysis.Elliptic.MetricExtension
public import DifferentialGeometry.Geometry.Coordinates.TensorRegularity
public import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovDeriv.ChartForm

@[expose] public section

section PrincipalFormSource


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators

namespace DifferentialGeometry.Analysis.Elliptic.TensorRegularity.WeakSolution




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Analysis.Sobolev.Nirenberg.H2Regularity

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [NeZero (Module.finrank ℝ E)] in
theorem weightedInvGramEuclid_eq_weightedInvGramOnEuclid
    (g : SmoothRiemannianMetric I M) (α : M)
    (k l : Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Geometry.Coordinates.weightedInvGramEuclid (I := I) g α k l =
      weightedInvGramOnEuclid (I := I) g α k l :=
  rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_tensorPrincipalForm
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    {K : Set EuclN} (hK : IsCompact K)
    (hK_target : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∃ B : SmoothEllipticBilinearForm (Module.finrank ℝ E) (Set.univ : Set EuclN),
      (∀ y ∈ K, ∀ i j : Fin (Module.finrank ℝ E),
        B.a y i j = DifferentialGeometry.Geometry.Coordinates.weightedInvGramEuclid (I := I) g α i j y) ∧
      B.c = (fun _ : EuclN => (0 : ℝ)) := by
  obtain ⟨_, _, _, _, _, B, hB_agree, hB_c⟩ :=
    exists_smooth_metric_extension (I := I) (M := M) g α hK hK_target
  exact ⟨B, hB_agree, hB_c⟩

def tensorPrincipalForm
    [I.Boundaryless] (g : SmoothRiemannianMetric I M) (α : M)
    {K : Set EuclN} (hK : IsCompact K)
    (hK_target : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    SmoothEllipticBilinearForm (Module.finrank ℝ E) (Set.univ : Set EuclN) :=
  Classical.choose (exists_tensorPrincipalForm (I := I) (M := M) g α hK hK_target)

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorPrincipalForm_spec
    [I.Boundaryless] (g : SmoothRiemannianMetric I M) (α : M)
    {K : Set EuclN} (hK : IsCompact K)
    (hK_target : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    (∀ y ∈ K, ∀ i j : Fin (Module.finrank ℝ E),
        (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).a y i j =
          DifferentialGeometry.Geometry.Coordinates.weightedInvGramEuclid (I := I) g α i j y) ∧
      (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).c =
        (fun _ : EuclN => (0 : ℝ)) :=
  Classical.choose_spec (exists_tensorPrincipalForm (I := I) (M := M) g α hK hK_target)

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorPrincipalForm_a_eq_weightedInvGramEuclid
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    {K : Set EuclN} (hK : IsCompact K)
    (hK_target : K ⊆ chartTargetEuclid (I := I) (M := M) α)
    {y : EuclN} (hy : y ∈ K) (i j : Fin (Module.finrank ℝ E)) :
    (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).a y i j =
      DifferentialGeometry.Geometry.Coordinates.weightedInvGramEuclid (I := I) g α i j y := by
  exact (tensorPrincipalForm_spec (I := I) (M := M) g α hK hK_target).1 y hy i j

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorPrincipalForm_c
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    {K : Set EuclN} (hK : IsCompact K)
    (hK_target : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).c =
      (fun _ : EuclN => (0 : ℝ)) := by
  exact (tensorPrincipalForm_spec (I := I) (M := M) g α hK hK_target).2

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorPrincipalForm_c_apply
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    {K : Set EuclN} (hK : IsCompact K)
    (hK_target : K ⊆ chartTargetEuclid (I := I) (M := M) α)
    (y : EuclN) :
    (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).c y = 0 := by
  rw [tensorPrincipalForm_c (I := I) (M := M) g α hK hK_target]

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorPrincipalForm_eq_scalar_metric_form
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    {K : Set EuclN} (hK : IsCompact K)
    (hK_target : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∃ B : SmoothEllipticBilinearForm (Module.finrank ℝ E) (Set.univ : Set EuclN),
      B = tensorPrincipalForm (I := I) (M := M) g α hK hK_target ∧
      (∀ y ∈ K, ∀ i j : Fin (Module.finrank ℝ E),
        B.a y i j = DifferentialGeometry.Geometry.Coordinates.weightedInvGramEuclid (I := I) g α i j y) ∧
      B.c = (fun _ : EuclN => (0 : ℝ)) := by
  exact ⟨tensorPrincipalForm (I := I) (M := M) g α hK hK_target, rfl,
    tensorPrincipalForm_spec (I := I) (M := M) g α hK hK_target⟩

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorPrincipalForm_symm
    [I.Boundaryless] (g : SmoothRiemannianMetric I M) (α : M)
    {K : Set EuclN} (hK : IsCompact K)
    (hK_target : K ⊆ chartTargetEuclid (I := I) (M := M) α)
    (y : EuclN) (i j : Fin (Module.finrank ℝ E)) :
    (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).a y i j =
      (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).a y j i :=
  (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).symm y i j

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorPrincipalForm_lam_pos
    [I.Boundaryless] (g : SmoothRiemannianMetric I M) (α : M)
    {K : Set EuclN} (hK : IsCompact K)
    (hK_target : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    0 < (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).lam :=
  (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).ellipticity_pos

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorPrincipalForm_coercive
    [I.Boundaryless] (g : SmoothRiemannianMetric I M) (α : M)
    {K : Set EuclN} (hK : IsCompact K)
    (hK_target : K ⊆ chartTargetEuclid (I := I) (M := M) α)
    (y : EuclN) (ξ : EuclN) :
    (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).lam * ‖ξ‖ ^ 2 ≤
      ⟪ξ, DeGiorgi.matMulE
        ((tensorPrincipalForm (I := I) (M := M) g α hK hK_target).a y) ξ⟫_ℝ :=
  (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).coercive y
    (Set.mem_univ y) ξ




end DifferentialGeometry.Analysis.Elliptic.TensorRegularity.WeakSolution
end
end PrincipalFormSource

section ChartFormLowerOrderSource

open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff BigOperators
open DifferentialGeometry.Geometry.TensorField

namespace DifferentialGeometry.Analysis.Elliptic.TensorRegularity.WeakSolution




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Coordinates.Tensor.Components

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

noncomputable def covLowerOrderIntegrand
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : SmoothCcTensor g r s) (α : M) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  fun y =>
    ∑ P : (Fin r → Fin (Module.finrank ℝ E)) ×
          (Fin s → Fin (Module.finrank ℝ E)),
      ∑ Q : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
        CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q y *
          ∑ k : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E),
              DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α k l y *
                (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) k
                      (Integration.Measure.Chart.chartPushedRaw I α
                        (tensorChartComponentRaw (I := I) (M := M)
                          g r s S α P.1 P.2)) y *
                    CovDeriv.covDerivLowerOrderTerm (I := I) (M := M)
                      g r s T α l Q.1 Q.2 y
                  + CovDeriv.covDerivLowerOrderTerm (I := I) (M := M)
                        g r s S α k P.1 P.2 y *
                      DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
                        (Integration.Measure.Chart.chartPushedRaw I α
                          (tensorChartComponentRaw (I := I) (M := M)
                            g r s T α Q.1 Q.2)) y
                  + CovDeriv.covDerivLowerOrderTerm (I := I) (M := M)
                        g r s S α k P.1 P.2 y *
                      CovDeriv.covDerivLowerOrderTerm (I := I) (M := M)
                        g r s T α l Q.1 Q.2 y)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma covLowerOrderIntegrand_def
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : SmoothCcTensor g r s) (α : M)
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    covLowerOrderIntegrand (I := I) (M := M) g r s S T α y =
      ∑ P : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
        ∑ Q : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q y *
            ∑ k : Fin (Module.finrank ℝ E),
              ∑ l : Fin (Module.finrank ℝ E),
                DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α k l y *
                  (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) k
                        (Integration.Measure.Chart.chartPushedRaw I α
                          (tensorChartComponentRaw (I := I) (M := M)
                            g r s S α P.1 P.2)) y *
                      CovDeriv.covDerivLowerOrderTerm (I := I) (M := M)
                        g r s T α l Q.1 Q.2 y
                    + CovDeriv.covDerivLowerOrderTerm (I := I) (M := M)
                          g r s S α k P.1 P.2 y *
                        DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
                          (Integration.Measure.Chart.chartPushedRaw I α
                            (tensorChartComponentRaw (I := I) (M := M)
                              g r s T α Q.1 Q.2)) y
                    + CovDeriv.covDerivLowerOrderTerm (I := I) (M := M)
                          g r s S α k P.1 P.2 y *
                        CovDeriv.covDerivLowerOrderTerm (I := I) (M := M)
                          g r s T α l Q.1 Q.2 y) := rfl

omit [CompactSpace M] in
omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem tensorCovDerivPointwiseInner_chart_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : SmoothCcTensor g r s) (α : M)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∈ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :
    Spectral.Tensor.Variational.tensorCovDerivPointwiseInner (I := I) (M := M) g r s S T
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) =
      CovDeriv.ChartForm.covPrincipalIntegrand (I := I) (M := M) g r s S T α y +
        covLowerOrderIntegrand (I := I) (M := M) g r s S T α y := by
  classical
  rw [CovDeriv.tensorCovDerivPointwiseInner_chart_eq_component_sum (I := I) (M := M)
    g r s S T α hy]
  rw [CovDeriv.covPrincipalIntegrand_def, covLowerOrderIntegrand_def]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun P _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun Q _ => ?_)
  rw [← mul_add]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  ring

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem chartPushedRaw_tensorChartComponentRaw_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (Integration.Measure.Chart.chartPushedRaw I α
        (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx))
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have hraw_source : ContMDiffOn I 𝓘(ℝ) ∞
      (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx)
      ((chartAt H α).source) :=
    DifferentialGeometry.Geometry.Coordinates.Tensor.tensorChartComponentRaw_contMDiffOn_chart_source (I := I) (M := M)
      g r s S α Idx Jdx
  have hraw_extsrc : ContMDiffOn I 𝓘(ℝ) ∞
      (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx)
      ((extChartAt I α).source) := by
    rw [extChartAt_source]; exact hraw_source
  have hsymm : ContMDiffOn 𝓘(ℝ, E) I ∞ (extChartAt I α).symm
      (extChartAt I α).target := contMDiffOn_extChartAt_symm (I := I) α
  have hmaps : Set.MapsTo (extChartAt I α).symm (extChartAt I α).target
      (extChartAt I α).source := fun y hy => (extChartAt I α).map_target hy
  have hcomp_E : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞
      ((tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx) ∘
        (extChartAt I α).symm)
      (extChartAt I α).target :=
    hraw_extsrc.comp hsymm hmaps
  have hcontDiff_E : ContDiffOn ℝ ∞
      ((tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx) ∘
        (extChartAt I α).symm)
      (extChartAt I α).target :=
    hcomp_E.contDiffOn
  have hcomp_eucl : ContDiffOn ℝ ∞
      (((tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx) ∘
          (extChartAt I α).symm) ∘
        (toEuclidean.symm :
          EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → E))
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
    refine hcontDiff_E.comp ?_ ?_
    · exact (toEuclidean (E := E)).symm.contDiff.contDiffOn
    · intro y hy
      rw [Integration.Measure.Chart.chartTargetEuclid_eq_preimage_symm (I := I) (M := M)] at hy
      exact hy
  refine hcomp_eucl.congr (fun z hz => ?_)
  exact Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) α
    (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx) hz

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
theorem euclidPartial_chartPushedRaw_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (k : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) k
        (Integration.Measure.Chart.chartPushedRaw I α
          (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx)))
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  classical
  set u : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
    Integration.Measure.Chart.chartPushedRaw I α
      (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx) with hu_def
  have hu : ContDiffOn ℝ ∞ u (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    chartPushedRaw_tensorChartComponentRaw_contDiffOn (I := I) (M := M)
      g r s S α Idx Jdx
  have hopen : IsOpen (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α
  have hfderiv : ContDiffOn ℝ ∞ (fun z => fderiv ℝ u z)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
    have hsucc : ContDiffOn ℝ ((∞ : WithTop ℕ∞) + 1) u
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
      rw [show (∞ : WithTop ℕ∞) + 1 = ∞ from rfl]; exact hu
    have hfw : ContDiffOn ℝ ∞ (fderivWithin ℝ u
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
      ((contDiffOn_succ_iff_fderivWithin hopen.uniqueDiffOn).mp hsucc).2.2
    refine hfw.congr (fun z hz => ?_)
    exact (fderivWithin_of_isOpen (f := u) (𝕜 := ℝ) hopen hz).symm
  have hcomp : ContDiffOn ℝ ∞
      ((fun L : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] ℝ =>
          L (EuclideanSpace.single k 1)) ∘ (fun z => fderiv ℝ u z))
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single k 1)).contDiff.comp_contDiffOn hfderiv
  refine hcomp.congr (fun z _ => ?_)
  rw [hu_def]
  rfl

omit [CompleteSpace E] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem covLowerOrderIntegrand_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : SmoothCcTensor g r s) (α : M) :
    ContDiffOn ℝ ∞
      (covLowerOrderIntegrand (I := I) (M := M) g r s S T α)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have hrawS : ∀ (Idx' : Fin r → Fin (Module.finrank ℝ E))
      (Jdx' : Fin s → Fin (Module.finrank ℝ E)),
      ContDiffOn ℝ ∞
        (Integration.Measure.Chart.chartPushedRaw I α
          (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx' Jdx'))
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := fun Idx' Jdx' =>
    chartPushedRaw_tensorChartComponentRaw_contDiffOn (I := I) (M := M)
      g r s S α Idx' Jdx'
  have hrawT : ∀ (Idx' : Fin r → Fin (Module.finrank ℝ E))
      (Jdx' : Fin s → Fin (Module.finrank ℝ E)),
      ContDiffOn ℝ ∞
        (Integration.Measure.Chart.chartPushedRaw I α
          (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx' Jdx'))
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := fun Idx' Jdx' =>
    chartPushedRaw_tensorChartComponentRaw_contDiffOn (I := I) (M := M)
      g r s T α Idx' Jdx'
  have hsummand : ∀ P Q : (Fin r → Fin (Module.finrank ℝ E)) ×
        (Fin s → Fin (Module.finrank ℝ E)),
      ContDiffOn ℝ ∞
        (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
          CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q y *
            ∑ k : Fin (Module.finrank ℝ E),
              ∑ l : Fin (Module.finrank ℝ E),
                DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α k l y *
                  (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) k
                        (Integration.Measure.Chart.chartPushedRaw I α
                          (tensorChartComponentRaw (I := I) (M := M)
                            g r s S α P.1 P.2)) y *
                      CovDeriv.covDerivLowerOrderTerm (I := I) (M := M)
                        g r s T α l Q.1 Q.2 y
                    + CovDeriv.covDerivLowerOrderTerm (I := I) (M := M)
                          g r s S α k P.1 P.2 y *
                        DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
                          (Integration.Measure.Chart.chartPushedRaw I α
                            (tensorChartComponentRaw (I := I) (M := M)
                              g r s T α Q.1 Q.2)) y
                    + CovDeriv.covDerivLowerOrderTerm (I := I) (M := M)
                          g r s S α k P.1 P.2 y *
                        CovDeriv.covDerivLowerOrderTerm (I := I) (M := M)
                          g r s T α l Q.1 Q.2 y))
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
    intro P Q
    have hgram : ContDiffOn ℝ ∞
        (CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q)
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
      CovDeriv.covChartMetricGram_contDiffOn (I := I) (M := M) g r s α P Q
    have hinner : ∀ k l : Fin (Module.finrank ℝ E),
        ContDiffOn ℝ ∞
          (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
            DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α k l y *
              (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) k
                    (Integration.Measure.Chart.chartPushedRaw I α
                      (tensorChartComponentRaw (I := I) (M := M)
                        g r s S α P.1 P.2)) y *
                  CovDeriv.covDerivLowerOrderTerm (I := I) (M := M)
                    g r s T α l Q.1 Q.2 y
                + CovDeriv.covDerivLowerOrderTerm (I := I) (M := M)
                      g r s S α k P.1 P.2 y *
                    DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
                      (Integration.Measure.Chart.chartPushedRaw I α
                        (tensorChartComponentRaw (I := I) (M := M)
                          g r s T α Q.1 Q.2)) y
                + CovDeriv.covDerivLowerOrderTerm (I := I) (M := M)
                      g r s S α k P.1 P.2 y *
                    CovDeriv.covDerivLowerOrderTerm (I := I) (M := M)
                      g r s T α l Q.1 Q.2 y))
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
      intro k l
      have hGinv : ContDiffOn ℝ ∞ (DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α k l)
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
        DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid_contDiffOn (I := I) (M := M) g α k l
      have hSpartial : ContDiffOn ℝ ∞
          (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) k
            (Integration.Measure.Chart.chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M)
                g r s S α P.1 P.2)))
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
        euclidPartial_chartPushedRaw_contDiffOn (I := I) (M := M)
          g r s S α k P.1 P.2
      have hTpartial : ContDiffOn ℝ ∞
          (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
            (Integration.Measure.Chart.chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M)
                g r s T α Q.1 Q.2)))
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
        euclidPartial_chartPushedRaw_contDiffOn (I := I) (M := M)
          g r s T α l Q.1 Q.2
      have hSlo : ContDiffOn ℝ ∞
          (CovDeriv.covDerivLowerOrderTerm (I := I) (M := M) g r s S α k P.1 P.2)
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
        CovDeriv.covDerivComponent_lowerOrder_contDiffOn (I := I) (M := M)
          g r s S α k P.1 P.2 hrawS
      have hTlo : ContDiffOn ℝ ∞
          (CovDeriv.covDerivLowerOrderTerm (I := I) (M := M) g r s T α l Q.1 Q.2)
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
        CovDeriv.covDerivComponent_lowerOrder_contDiffOn (I := I) (M := M)
          g r s T α l Q.1 Q.2 hrawT
      exact hGinv.mul (((hSpartial.mul hTlo).add (hSlo.mul hTpartial)).add
        (hSlo.mul hTlo))
    have hklsum : ContDiffOn ℝ ∞
        (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
          ∑ k : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E),
              DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α k l y *
                (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) k
                      (Integration.Measure.Chart.chartPushedRaw I α
                        (tensorChartComponentRaw (I := I) (M := M)
                          g r s S α P.1 P.2)) y *
                    CovDeriv.covDerivLowerOrderTerm (I := I) (M := M)
                      g r s T α l Q.1 Q.2 y
                  + CovDeriv.covDerivLowerOrderTerm (I := I) (M := M)
                        g r s S α k P.1 P.2 y *
                      DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
                        (Integration.Measure.Chart.chartPushedRaw I α
                          (tensorChartComponentRaw (I := I) (M := M)
                            g r s T α Q.1 Q.2)) y
                  + CovDeriv.covDerivLowerOrderTerm (I := I) (M := M)
                        g r s S α k P.1 P.2 y *
                      CovDeriv.covDerivLowerOrderTerm (I := I) (M := M)
                        g r s T α l Q.1 Q.2 y))
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
      ContDiffOn.sum (fun k _ => ContDiffOn.sum (fun l _ => hinner k l))
    exact hgram.mul hklsum
  have hsum : ContDiffOn ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        ∑ P : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          ∑ Q : (Fin r → Fin (Module.finrank ℝ E)) ×
                (Fin s → Fin (Module.finrank ℝ E)),
            CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q y *
              ∑ k : Fin (Module.finrank ℝ E),
                ∑ l : Fin (Module.finrank ℝ E),
                  DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α k l y *
                    (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) k
                          (Integration.Measure.Chart.chartPushedRaw I α
                            (tensorChartComponentRaw (I := I) (M := M)
                              g r s S α P.1 P.2)) y *
                        CovDeriv.covDerivLowerOrderTerm (I := I) (M := M)
                          g r s T α l Q.1 Q.2 y
                      + CovDeriv.covDerivLowerOrderTerm (I := I) (M := M)
                            g r s S α k P.1 P.2 y *
                          DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
                            (Integration.Measure.Chart.chartPushedRaw I α
                              (tensorChartComponentRaw (I := I) (M := M)
                                g r s T α Q.1 Q.2)) y
                      + CovDeriv.covDerivLowerOrderTerm (I := I) (M := M)
                            g r s S α k P.1 P.2 y *
                          CovDeriv.covDerivLowerOrderTerm (I := I) (M := M)
                            g r s T α l Q.1 Q.2 y))
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    ContDiffOn.sum (fun P _ => ContDiffOn.sum (fun Q _ => hsummand P Q))
  exact hsum

omit [CompactSpace M] in
omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem covLowerOrderIntegrand_eqOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : SmoothCcTensor g r s) (α : M) :
    Set.EqOn (covLowerOrderIntegrand (I := I) (M := M) g r s S T α)
      (fun y => Spectral.Tensor.Variational.tensorCovDerivPointwiseInner (I := I) (M := M) g r s S T
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) -
          CovDeriv.ChartForm.covPrincipalIntegrand (I := I) (M := M) g r s S T α y)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  intro y hy
  have h := tensorCovDerivPointwiseInner_chart_eq (I := I) (M := M)
    g r s S T α hy
  change covLowerOrderIntegrand (I := I) (M := M) g r s S T α y =
    Spectral.Tensor.Variational.tensorCovDerivPointwiseInner (I := I) (M := M) g r s S T
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) -
      CovDeriv.ChartForm.covPrincipalIntegrand (I := I) (M := M) g r s S T α y
  rw [h]
  ring

omit [CompleteSpace E] [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem covLowerOrderIntegrand_symm
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : SmoothCcTensor g r s) (α : M)
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    covLowerOrderIntegrand (I := I) (M := M) g r s S T α y =
      covLowerOrderIntegrand (I := I) (M := M) g r s T S α y := by
  classical
  rw [covLowerOrderIntegrand_def, covLowerOrderIntegrand_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun P _ => ?_)
  refine Finset.sum_congr rfl (fun Q _ => ?_)
  rw [CovDeriv.covChartMetricGram_symm (I := I) (M := M) g r s α Q P y]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [show DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α l k y =
      DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α k l y from ?_]
  · ring
  · rw [DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid_def, DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid_def, chartInvGramOnE_def,
      chartInvGramOnE_def]
    have hHerm : (chartInvGramMatrix (I := I) g α
        ((extChartAt I α).symm (toEuclidean.symm y))).IsHermitian := by
      unfold chartInvGramMatrix
      exact (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_isHermitian (I := I) g α
        ((extChartAt I α).symm (toEuclidean.symm y))).inv
    have hsymm := hHerm.apply k l
    rw [star_trivial] at hsymm
    exact hsymm




end DifferentialGeometry.Analysis.Elliptic.TensorRegularity.WeakSolution
end
end ChartFormLowerOrderSource


noncomputable section

open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold Topology ContDiff BigOperators Matrix
open DifferentialGeometry.Geometry.TensorField

namespace DifferentialGeometry.Analysis.Elliptic.TensorRegularity.WeakSolution




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Coordinates.Tensor.Components
open DifferentialGeometry.Analysis.Sobolev.Nirenberg.H2Regularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

noncomputable def tensorComponentEuclid
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s) : EuclN → ℝ :=
  Integration.Measure.Chart.chartPushedRaw I α
    (tensorChartComponentRaw (I := I) (M := M) g r s T α P₀.1 P₀.2)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma tensorComponentEuclid_def
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s) :
    tensorComponentEuclid (I := I) (M := M) g r s T α P₀ =
      Integration.Measure.Chart.chartPushedRaw I α
        (tensorChartComponentRaw (I := I) (M := M) g r s T α P₀.1 P₀.2) := rfl

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma tensorComponentEuclid_apply_of_mem
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s)
    {y : EuclN} (hy : y ∈ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :
    tensorComponentEuclid (I := I) (M := M) g r s T α P₀ y =
      tensorChartComponentRaw (I := I) (M := M) g r s T α P₀.1 P₀.2
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) := by
  rw [tensorComponentEuclid_def]
  exact Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) α _ hy

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma tensorComponentEuclid_apply_of_notMem
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s)
    {y : EuclN} (hy : y ∉ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :
    tensorComponentEuclid (I := I) (M := M) g r s T α P₀ y = 0 := by
  rw [tensorComponentEuclid_def]
  exact Integration.Measure.Chart.chartPushedRaw_apply_of_notMem (I := I) (M := M) α _ hy

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem tensorComponentEuclid_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s) :
    ContDiffOn ℝ ∞ (tensorComponentEuclid (I := I) (M := M) g r s T α P₀)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
  chartPushedRaw_tensorChartComponentRaw_contDiffOn (I := I) (M := M)
    g r s T α P₀.1 P₀.2

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma tensorChartComponentRaw_eq_zero_of_section_eq_zero
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {x : M} (hx : T.toSection x = 0) :
    tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx x = 0 := by
  classical
  rw [DifferentialGeometry.Geometry.Coordinates.Tensor.tensorChartComponentRaw_def]
  unfold tensorTrivProj
  rw [hx, ContinuousLinearMap.map_zero, ContinuousLinearMap.map_zero]

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma tensorChartComponentRaw_tsupport_subset
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    tsupport (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx) ⊆
      tsupport T.toFun := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro x hx
  by_contra hx_notsupp
  have hzero : T.toFun x = 0 := image_eq_zero_of_notMem_tsupport hx_notsupp
  have hsec : T.toSection x = 0 := by
    have hmod : TensorRSSpace.toModel (T.toSection x) = 0 := hzero
    have := (tensorRSSpaceContinuousLinearEquiv (I := I) r s x).injective
      (a₁ := T.toSection x) (a₂ := 0)
    apply this
    rw [show (tensorRSSpaceContinuousLinearEquiv (I := I) r s x) (T.toSection x) =
        TensorRSSpace.toModel (T.toSection x) from rfl, hmod, ContinuousLinearEquiv.map_zero]
  exact hx (tensorChartComponentRaw_eq_zero_of_section_eq_zero
    (I := I) (M := M) g r s T α Idx Jdx hsec)

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma tensorChartComponentRaw_tsupport_subset_chart_source
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (hT_support : tsupport T.toFun ⊆ (chartAt H α).source) :
    tsupport (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx) ⊆
      (chartAt H α).source :=
  (tensorChartComponentRaw_tsupport_subset (I := I) (M := M) g r s T α Idx Jdx).trans
    hT_support

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
theorem tensorComponentEuclid_contDiff
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s)
    (hT_support : tsupport T.toFun ⊆ (chartAt H α).source) :
    ContDiff ℝ ∞ (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) := by
  classical
  have hraw_support : tsupport
      (tensorChartComponentRaw (I := I) (M := M) g r s T α P₀.1 P₀.2) ⊆
      (chartAt H α).source :=
    tensorChartComponentRaw_tsupport_subset_chart_source
      (I := I) (M := M) g r s T α P₀.1 P₀.2 hT_support
  have hopen : IsOpen (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α
  set K : Set EuclN :=
    toEuclidean '' ((extChartAt I α) ''
      (tsupport (tensorChartComponentRaw (I := I) (M := M)
        g r s T α P₀.1 P₀.2))) with hK_def
  have hK_compact : IsCompact K :=
    Integration.Measure.Chart.image_toEuclidean_extChartAt_tsupport_compact
      (I := I) (M := M)
      (u := tensorChartComponentRaw (I := I) (M := M) g r s T α P₀.1 P₀.2)
      (α := α) hraw_support
  have hK_target : K ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α :=
    Integration.Measure.Chart.image_toEuclidean_extChartAt_tsupport_subset_chartTargetEuclid
      (I := I) (M := M)
      (u := tensorChartComponentRaw (I := I) (M := M) g r s T α P₀.1 P₀.2)
      (α := α) hraw_support
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α
  · exact ((tensorComponentEuclid_contDiffOn (I := I) (M := M)
      g r s T α P₀).contDiffWithinAt hy).contDiffAt (hopen.mem_nhds hy)
  · have hyK : y ∉ K := fun h => hy (hK_target h)
    have hKc_open : IsOpen Kᶜ := hK_compact.isClosed.isOpen_compl
    refine (contDiff_const (c := (0 : ℝ))).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hKc_open.mem_nhds hyK] with z hz
    by_cases hzT : z ∈ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α
    · exact Integration.Measure.Chart.chartPushedRaw_eq_zero_off_image_tsupport
        (I := I) (M := M)
        (u := tensorChartComponentRaw (I := I) (M := M) g r s T α P₀.1 P₀.2)
        α hzT hz
    · exact tensorComponentEuclid_apply_of_notMem
        (I := I) (M := M) g r s T α P₀ hzT

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem tensorComponentEuclid_tsupport_subset
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s)
    (hT_support : tsupport T.toFun ⊆ (chartAt H α).source) :
    tsupport (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) ⊆
      Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α := by
  classical
  have hraw_support : tsupport
      (tensorChartComponentRaw (I := I) (M := M) g r s T α P₀.1 P₀.2) ⊆
      (chartAt H α).source :=
    tensorChartComponentRaw_tsupport_subset_chart_source
      (I := I) (M := M) g r s T α P₀.1 P₀.2 hT_support
  set K : Set EuclN :=
    toEuclidean '' ((extChartAt I α) ''
      (tsupport (tensorChartComponentRaw (I := I) (M := M)
        g r s T α P₀.1 P₀.2))) with hK_def
  have hK_compact : IsCompact K :=
    Integration.Measure.Chart.image_toEuclidean_extChartAt_tsupport_compact
      (I := I) (M := M)
      (u := tensorChartComponentRaw (I := I) (M := M) g r s T α P₀.1 P₀.2)
      (α := α) hraw_support
  have hK_target : K ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α :=
    Integration.Measure.Chart.image_toEuclidean_extChartAt_tsupport_subset_chartTargetEuclid
      (I := I) (M := M)
      (u := tensorChartComponentRaw (I := I) (M := M) g r s T α P₀.1 P₀.2)
      (α := α) hraw_support
  have hsupp : Function.support
      (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) ⊆ K := by
    intro y hy
    rw [Function.mem_support] at hy
    by_contra hyK
    by_cases hyT : y ∈ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α
    · exact hy (Integration.Measure.Chart.chartPushedRaw_eq_zero_off_image_tsupport
        (I := I) (M := M)
        (u := tensorChartComponentRaw (I := I) (M := M) g r s T α P₀.1 P₀.2)
        α hyT hyK)
    · exact hy (tensorComponentEuclid_apply_of_notMem
        (I := I) (M := M) g r s T α P₀ hyT)
  exact (closure_minimal hsupp hK_compact.isClosed).trans hK_target

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem tensorComponentEuclid_hasCompactSupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s)
    (hT_support : tsupport T.toFun ⊆ (chartAt H α).source) :
    HasCompactSupport (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) := by
  classical
  have hraw_support : tsupport
      (tensorChartComponentRaw (I := I) (M := M) g r s T α P₀.1 P₀.2) ⊆
      (chartAt H α).source :=
    tensorChartComponentRaw_tsupport_subset_chart_source
      (I := I) (M := M) g r s T α P₀.1 P₀.2 hT_support
  set K : Set EuclN :=
    toEuclidean '' ((extChartAt I α) ''
      (tsupport (tensorChartComponentRaw (I := I) (M := M)
        g r s T α P₀.1 P₀.2))) with hK_def
  have hK_compact : IsCompact K :=
    Integration.Measure.Chart.image_toEuclidean_extChartAt_tsupport_compact
      (I := I) (M := M)
      (u := tensorChartComponentRaw (I := I) (M := M) g r s T α P₀.1 P₀.2)
      (α := α) hraw_support
  have hK_target : K ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α :=
    Integration.Measure.Chart.image_toEuclidean_extChartAt_tsupport_subset_chartTargetEuclid
      (I := I) (M := M)
      (u := tensorChartComponentRaw (I := I) (M := M) g r s T α P₀.1 P₀.2)
      (α := α) hraw_support
  have hsupp : Function.support
      (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) ⊆ K := by
    intro y hy
    rw [Function.mem_support] at hy
    by_contra hyK
    by_cases hyT : y ∈ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α
    · exact hy (Integration.Measure.Chart.chartPushedRaw_eq_zero_off_image_tsupport
        (I := I) (M := M)
        (u := tensorChartComponentRaw (I := I) (M := M) g r s T α P₀.1 P₀.2)
        α hyT hyK)
    · exact hy (tensorComponentEuclid_apply_of_notMem
        (I := I) (M := M) g r s T α P₀ hyT)
  exact HasCompactSupport.of_support_subset_isCompact hK_compact hsupp

omit [CompleteSpace E] in
omit [T2Space M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] in
theorem tensorComponent_isSmoothWeakSolution_of_chartIdentity
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    {K : Set EuclN} (hK : IsCompact K)
    (hK_target : K ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)
    (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s)
    (hT_support : tsupport T.toFun ⊆ (chartAt H α).source)
    (f : EuclN → ℝ)
    (hbilin :
      ∀ φ : EuclN → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ (Set.univ : Set EuclN) →
        (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).bilin
            (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) φ =
          ∫ y in (Set.univ : Set EuclN), f y * φ y) :
    (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).IsSmoothWeakSolution
      (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) f := by
  classical
  refine ⟨tensorComponentEuclid_contDiff (I := I) (M := M) g r s T α P₀ hT_support, ?_⟩
  intro φ hφ hφ_cs hφ_support
  exact hbilin φ hφ hφ_cs hφ_support




end DifferentialGeometry.Analysis.Elliptic.TensorRegularity.WeakSolution
