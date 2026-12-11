module

public import DifferentialGeometry.Analysis.Elliptic.Operator.ChartMeasureEquiv
public import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.WeakSolution.Defs
public import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.DirichletForm.RotatedTestSection
public import DifferentialGeometry.Analysis.Spectral.Tensor.Variational.Continuity
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.Countable.Defs
import all Mathlib.Data.Fintype.Prod
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.GroupTheory.GroupAction.Ring
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.PerfectSpace
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods

@[expose] public section


noncomputable section

open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry.Analysis.Elliptic.TensorRegularity.DirichletForm




open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Coordinates.Tensor.Components
open DifferentialGeometry.Analysis.Elliptic.Operator

open DifferentialGeometry.Analysis.Sobolev.Nirenberg.H2Regularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

local instance instMeasurableSpaceChartWeakIdentity : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem tensorCovDerivPointwiseInner_integral_chart_pull
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : SmoothCcTensor g r s) (α : M)
    (hS_support : tsupport S.toFun ⊆ (chartAt H α).source) :
    ∫ x, Spectral.Tensor.Variational.tensorCovDerivPointwiseInner (I := I) (M := M) g r s S T x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y *
          (CovDeriv.ChartForm.covPrincipalIntegrand (I := I) (M := M) g r s S T α y +
            WeakSolution.covLowerOrderIntegrand (I := I) (M := M) g r s S T α y)
        ∂(MeasureTheory.Measure.map (toEuclidean : E →
            EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
            (Integration.Measure.Chart.modelHaar (E := E))) := by
  classical
  have hcont : Continuous
      (Spectral.Tensor.Variational.tensorCovDerivPointwiseInner (I := I) (M := M) g r s S T) :=
    Spectral.Tensor.Variational.tensorCovDerivPointwiseInner_continuous (I := I) (M := M) g r s S T
  have hsupp : tsupport
      (Spectral.Tensor.Variational.tensorCovDerivPointwiseInner (I := I) (M := M) g r s S T) ⊆
      (chartAt H α).source :=
    (Spectral.Tensor.Variational.tensorCovDerivPointwiseInner_tsupport_subset_left
      (I := I) (M := M) g r s S T).trans hS_support
  rw [integral_riemannianVolumeMeasure_eq_euclidean_chartTarget
    (I := I) (M := M) g α hcont hsupp]
  have hctE_meas : MeasurableSet (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M)
      α).measurableSet
  refine setIntegral_congr_fun hctE_meas (fun y hy => ?_)
  rw [WeakSolution.tensorCovDerivPointwiseInner_chart_eq (I := I) (M := M) g r s S T α hy]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem chartPushedRaw_bump_contDiffOn
    (α : M) {χ : M → ℝ}
    (hχs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (chartAt H α).source) :
    ContDiffOn ℝ ∞ (Integration.Measure.Chart.chartPushedRaw I α χ)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have hχ_extsrc : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (extChartAt I α).source := by
    rw [extChartAt_source]; exact hχs
  have hsymm : ContMDiffOn 𝓘(ℝ, E) I ∞ (extChartAt I α).symm
      (extChartAt I α).target := contMDiffOn_extChartAt_symm (I := I) α
  have hmaps : Set.MapsTo (extChartAt I α).symm (extChartAt I α).target
      (extChartAt I α).source := fun y hy => (extChartAt I α).map_target hy
  have hcomp_E : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (χ ∘ (extChartAt I α).symm) (extChartAt I α).target :=
    hχ_extsrc.comp hsymm hmaps
  have hcontDiff_E : ContDiffOn ℝ ∞
      (χ ∘ (extChartAt I α).symm) (extChartAt I α).target :=
    hcomp_E.contDiffOn
  have hcomp_eucl : ContDiffOn ℝ ∞
      ((χ ∘ (extChartAt I α).symm) ∘
        (toEuclidean.symm :
          EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → E))
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
    refine hcontDiff_E.comp ?_ ?_
    · exact (toEuclidean (E := E)).symm.contDiff.contDiffOn
    · intro y hy
      rw [Integration.Measure.Chart.chartTargetEuclid_eq_preimage_symm (I := I) (M := M)] at hy
      exact hy
  refine hcomp_eucl.congr (fun z hz => ?_)
  exact Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) α χ hz

omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
lemma euclidPartial_mul
    (l : Fin (Module.finrank ℝ E))
    {f h : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ}
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hf : DifferentiableAt ℝ f y) (hh : DifferentiableAt ℝ h y) :
    DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l (fun z => f z * h z) y =
      DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l f y * h y + f y * DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l h y := by
  rw [DifferentialGeometry.Geometry.Coordinates.euclidPartial_def, DifferentialGeometry.Geometry.Coordinates.euclidPartial_def, DifferentialGeometry.Geometry.Coordinates.euclidPartial_def,
    fderiv_fun_mul hf hh]
  rw [add_apply, smul_apply,
    smul_apply, smul_eq_mul, smul_eq_mul]
  ring

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    [SigmaCompactSpace M] in
private lemma euclidPartial_contDiffOn_chartTarget
    (α : M) (l : Fin (Module.finrank ℝ E))
    {u : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ}
    (hu : ContDiffOn ℝ ∞ u (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)) :
    ContDiffOn ℝ ∞ (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l u)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have hopen : IsOpen (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α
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
          L (EuclideanSpace.single l 1)) ∘ (fun z => fderiv ℝ u z))
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single l 1)).contDiff.comp_contDiffOn hfderiv
  refine hcomp.congr (fun z _ => ?_)
  rfl

noncomputable def gramInvEntry
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Q P₀ : CovChartMetricGramInv.CompIdx E r s) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  fun y => CovChartMetricGramInv.covChartMetricGramInv (I := I) (M := M) g r s α y Q P₀

omit [CompleteSpace E] [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma gramInvEntry_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Q P₀ : CovChartMetricGramInv.CompIdx E r s) :
    ContDiffOn ℝ ∞ (gramInvEntry (I := I) (M := M) g r s α Q P₀)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
  covChartMetricGramInv_entry_contDiffOn (I := I) (M := M) g r s α Q P₀

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma chartPushedRaw_rotatedTestSection_eqOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : CovChartMetricGramInv.CompIdx E r s)
    {χ : M → ℝ} (hχs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (chartAt H α).source)
    (hχt : tsupport χ ⊆ (chartAt H α).source)
    (Q : CovChartMetricGramInv.CompIdx E r s) :
    Set.EqOn
      (Integration.Measure.Chart.chartPushedRaw I α
        (tensorChartComponentRaw (I := I) (M := M) g r s
          (rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt)
          α Q.1 Q.2))
      (fun y => gramInvEntry (I := I) (M := M) g r s α Q P₀ y *
        Integration.Measure.Chart.chartPushedRaw I α χ y)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  intro y hy
  rw [Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) α _ hy]
  rw [rotatedTestSection_chartComp (I := I) (M := M) g r s α P₀ hχs hχt Q hy]
  rfl

noncomputable def covPrincipalRotationRemainder
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (P₀ : CovChartMetricGramInv.CompIdx E r s)
    (χ : M → ℝ)
    :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  fun y =>
    ∑ P : CovChartMetricGramInv.CompIdx E r s,
      ∑ Q : CovChartMetricGramInv.CompIdx E r s,
        CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q y *
          ∑ k : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E),
              DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α k l y *
                  DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) k
                    (Integration.Measure.Chart.chartPushedRaw I α
                      (tensorChartComponentRaw (I := I) (M := M)
                        g r s S α P.1 P.2)) y *
                (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
                    (gramInvEntry (I := I) (M := M) g r s α Q P₀) y *
                  Integration.Measure.Chart.chartPushedRaw I α χ y)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma covPrincipalRotationRemainder_def
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (P₀ : CovChartMetricGramInv.CompIdx E r s)
    {χ : M → ℝ}
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    covPrincipalRotationRemainder (I := I) (M := M) g r s S α P₀ χ y =
      ∑ P : CovChartMetricGramInv.CompIdx E r s,
        ∑ Q : CovChartMetricGramInv.CompIdx E r s,
          CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q y *
            ∑ k : Fin (Module.finrank ℝ E),
              ∑ l : Fin (Module.finrank ℝ E),
                DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α k l y *
                    DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) k
                      (Integration.Measure.Chart.chartPushedRaw I α
                        (tensorChartComponentRaw (I := I) (M := M)
                          g r s S α P.1 P.2)) y *
                  (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
                      (gramInvEntry (I := I) (M := M) g r s α Q P₀) y *
                    Integration.Measure.Chart.chartPushedRaw I α χ y) := rfl

omit [CompleteSpace E] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem covPrincipalRotationRemainder_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (P₀ : CovChartMetricGramInv.CompIdx E r s)
    {χ : M → ℝ} (hχs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (chartAt H α).source) :
    ContDiffOn ℝ ∞
      (covPrincipalRotationRemainder (I := I) (M := M) g r s S α P₀ χ)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have hbump : ContDiffOn ℝ ∞ (Integration.Measure.Chart.chartPushedRaw I α χ)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    chartPushedRaw_bump_contDiffOn (I := I) (M := M) α hχs
  have hsummand : ∀ P Q : CovChartMetricGramInv.CompIdx E r s,
      ContDiffOn ℝ ∞
        (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
          CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q y *
            ∑ k : Fin (Module.finrank ℝ E),
              ∑ l : Fin (Module.finrank ℝ E),
                DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α k l y *
                    DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) k
                      (Integration.Measure.Chart.chartPushedRaw I α
                        (tensorChartComponentRaw (I := I) (M := M)
                          g r s S α P.1 P.2)) y *
                  (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
                      (gramInvEntry (I := I) (M := M) g r s α Q P₀) y *
                    Integration.Measure.Chart.chartPushedRaw I α χ y))
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
    intro P Q
    have hgram : ContDiffOn ℝ ∞
        (CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q)
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
      CovDeriv.covChartMetricGram_contDiffOn (I := I) (M := M) g r s α P Q
    have hSpartial : ∀ k : Fin (Module.finrank ℝ E),
        ContDiffOn ℝ ∞
          (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) k
            (Integration.Measure.Chart.chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M)
                g r s S α P.1 P.2)))
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := fun k =>
      WeakSolution.euclidPartial_chartPushedRaw_contDiffOn (I := I) (M := M)
        g r s S α k P.1 P.2
    have hGinvPartial : ∀ l : Fin (Module.finrank ℝ E),
        ContDiffOn ℝ ∞
          (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
            (gramInvEntry (I := I) (M := M) g r s α Q P₀))
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := fun l =>
      euclidPartial_contDiffOn_chartTarget (I := I) (M := M) α l
        (gramInvEntry_contDiffOn (I := I) (M := M) g r s α Q P₀)
    have hinner : ∀ k l : Fin (Module.finrank ℝ E),
        ContDiffOn ℝ ∞
          (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
            DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α k l y *
                DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) k
                  (Integration.Measure.Chart.chartPushedRaw I α
                    (tensorChartComponentRaw (I := I) (M := M)
                      g r s S α P.1 P.2)) y *
              (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
                  (gramInvEntry (I := I) (M := M) g r s α Q P₀) y *
                Integration.Measure.Chart.chartPushedRaw I α χ y))
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
      intro k l
      have hGinv : ContDiffOn ℝ ∞ (DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α k l)
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
        DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid_contDiffOn (I := I) (M := M) g α k l
      exact ((hGinv.mul (hSpartial k)).mul
        ((hGinvPartial l).mul hbump))
    have hklsum : ContDiffOn ℝ ∞
        (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
          ∑ k : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E),
              DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α k l y *
                  DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) k
                    (Integration.Measure.Chart.chartPushedRaw I α
                      (tensorChartComponentRaw (I := I) (M := M)
                        g r s S α P.1 P.2)) y *
                (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
                    (gramInvEntry (I := I) (M := M) g r s α Q P₀) y *
                  Integration.Measure.Chart.chartPushedRaw I α χ y))
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
      ContDiffOn.sum (fun k _ => ContDiffOn.sum (fun l _ => hinner k l))
    exact hgram.mul hklsum
  have hsum : ContDiffOn ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        ∑ P : CovChartMetricGramInv.CompIdx E r s,
          ∑ Q : CovChartMetricGramInv.CompIdx E r s,
            CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q y *
              ∑ k : Fin (Module.finrank ℝ E),
                ∑ l : Fin (Module.finrank ℝ E),
                  DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α k l y *
                      DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) k
                        (Integration.Measure.Chart.chartPushedRaw I α
                          (tensorChartComponentRaw (I := I) (M := M)
                            g r s S α P.1 P.2)) y *
                    (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
                        (gramInvEntry (I := I) (M := M) g r s α Q P₀) y *
                      Integration.Measure.Chart.chartPushedRaw I α χ y))
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    ContDiffOn.sum (fun P _ => ContDiffOn.sum (fun Q _ => hsummand P Q))
  exact hsum

omit [CompleteSpace E] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma euclidPartial_chartPushedRaw_rotatedTestSection_eqOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : CovChartMetricGramInv.CompIdx E r s)
    {χ : M → ℝ} (hχs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (chartAt H α).source)
    (hχt : tsupport χ ⊆ (chartAt H α).source)
    (Q : CovChartMetricGramInv.CompIdx E r s) (l : Fin (Module.finrank ℝ E)) :
    Set.EqOn
      (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
        (Integration.Measure.Chart.chartPushedRaw I α
          (tensorChartComponentRaw (I := I) (M := M) g r s
            (rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt)
            α Q.1 Q.2)))
      (fun y =>
        DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
            (gramInvEntry (I := I) (M := M) g r s α Q P₀) y *
          Integration.Measure.Chart.chartPushedRaw I α χ y +
        gramInvEntry (I := I) (M := M) g r s α Q P₀ y *
          DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l (Integration.Measure.Chart.chartPushedRaw I α χ) y)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have hopen : IsOpen (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α
  have hGinv : ContDiffOn ℝ ∞ (gramInvEntry (I := I) (M := M) g r s α Q P₀)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    gramInvEntry_contDiffOn (I := I) (M := M) g r s α Q P₀
  have hbump : ContDiffOn ℝ ∞ (Integration.Measure.Chart.chartPushedRaw I α χ)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    chartPushedRaw_bump_contDiffOn (I := I) (M := M) α hχs
  have heqOn := chartPushedRaw_rotatedTestSection_eqOn (I := I) (M := M)
    g r s α P₀ hχs hχt Q
  intro y hy
  have hpartial_eq : DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
        (Integration.Measure.Chart.chartPushedRaw I α
          (tensorChartComponentRaw (I := I) (M := M) g r s
            (rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt)
            α Q.1 Q.2)) y =
      DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
        (fun z => gramInvEntry (I := I) (M := M) g r s α Q P₀ z *
          Integration.Measure.Chart.chartPushedRaw I α χ z) y := by
    rw [DifferentialGeometry.Geometry.Coordinates.euclidPartial_def, DifferentialGeometry.Geometry.Coordinates.euclidPartial_def]
    have hfderiv_eq :=
      Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) (x := y)
        (Filter.eventuallyEq_of_mem (hopen.mem_nhds hy) heqOn)
    rw [hfderiv_eq]
  rw [hpartial_eq]
  have hGinv_diff : DifferentiableAt ℝ
      (gramInvEntry (I := I) (M := M) g r s α Q P₀) y :=
    (hGinv.differentiableOn (by simp)).differentiableAt
      (hopen.mem_nhds hy)
  have hbump_diff : DifferentiableAt ℝ (Integration.Measure.Chart.chartPushedRaw I α χ) y :=
    (hbump.differentiableOn (by simp)).differentiableAt
      (hopen.mem_nhds hy)
  exact euclidPartial_mul (E := E) l hGinv_diff hbump_diff

omit [CompleteSpace E] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem covPrincipalIntegrand_rotated_collapse
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (P₀ : CovChartMetricGramInv.CompIdx E r s)
    {χ : M → ℝ} (hχs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (chartAt H α).source)
    (hχt : tsupport χ ⊆ (chartAt H α).source)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∈ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :
    CovDeriv.ChartForm.covPrincipalIntegrand (I := I) (M := M) g r s S
        (rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt) α y =
      (∑ k : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α k l y *
              DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) k
                (Integration.Measure.Chart.chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M)
                    g r s S α P₀.1 P₀.2)) y *
            DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l (Integration.Measure.Chart.chartPushedRaw I α χ) y) +
        covPrincipalRotationRemainder (I := I) (M := M) g r s S α P₀ χ y := by
  classical
  rw [CovDeriv.covPrincipalIntegrand_def, covPrincipalRotationRemainder_def]
  have hleibniz : ∀ Q : CovChartMetricGramInv.CompIdx E r s, ∀ l : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
          (Integration.Measure.Chart.chartPushedRaw I α
            (tensorChartComponentRaw (I := I) (M := M) g r s
              (rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt)
              α Q.1 Q.2)) y =
        DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
            (gramInvEntry (I := I) (M := M) g r s α Q P₀) y *
          Integration.Measure.Chart.chartPushedRaw I α χ y +
        gramInvEntry (I := I) (M := M) g r s α Q P₀ y *
          DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l (Integration.Measure.Chart.chartPushedRaw I α χ) y := fun Q l =>
    euclidPartial_chartPushedRaw_rotatedTestSection_eqOn (I := I) (M := M)
      g r s α P₀ hχs hχt Q l hy
  set bumpSum :
      (Fin r → Fin (Module.finrank ℝ E)) ×
        (Fin s → Fin (Module.finrank ℝ E)) → ℝ :=
    fun P =>
      ∑ k : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α k l y *
              DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) k
                (Integration.Measure.Chart.chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M)
                    g r s S α P.1 P.2)) y *
            DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l (Integration.Measure.Chart.chartPushedRaw I α χ) y with hbumpSum_def
  set remSum :
      (Fin r → Fin (Module.finrank ℝ E)) ×
        (Fin s → Fin (Module.finrank ℝ E)) →
      (Fin r → Fin (Module.finrank ℝ E)) ×
        (Fin s → Fin (Module.finrank ℝ E)) → ℝ :=
    fun P Q =>
      ∑ k : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α k l y *
              DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) k
                (Integration.Measure.Chart.chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M)
                    g r s S α P.1 P.2)) y *
            (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
                (gramInvEntry (I := I) (M := M) g r s α Q P₀) y *
              Integration.Measure.Chart.chartPushedRaw I α χ y) with hremSum_def
  have hLHS :
      (∑ P : CovChartMetricGramInv.CompIdx E r s,
        ∑ Q : CovChartMetricGramInv.CompIdx E r s,
          CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q y *
            ∑ k : Fin (Module.finrank ℝ E),
              ∑ l : Fin (Module.finrank ℝ E),
                DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α k l y *
                    DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) k
                      (Integration.Measure.Chart.chartPushedRaw I α
                        (tensorChartComponentRaw (I := I) (M := M)
                          g r s S α P.1 P.2)) y *
                  DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
                    (Integration.Measure.Chart.chartPushedRaw I α
                      (tensorChartComponentRaw (I := I) (M := M) g r s
                        (rotatedTestSection (I := I) (M := M) g r s α P₀
                          χ hχs hχt)
                        α Q.1 Q.2)) y) =
        (∑ P : CovChartMetricGramInv.CompIdx E r s,
          ∑ Q : CovChartMetricGramInv.CompIdx E r s,
            CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q y *
              gramInvEntry (I := I) (M := M) g r s α Q P₀ y * bumpSum P) +
        ∑ P : CovChartMetricGramInv.CompIdx E r s,
          ∑ Q : CovChartMetricGramInv.CompIdx E r s,
            CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q y * remSum P Q := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun P _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun Q _ => ?_)
    have hinner :
        (∑ k : Fin (Module.finrank ℝ E),
          ∑ l : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α k l y *
                DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) k
                  (Integration.Measure.Chart.chartPushedRaw I α
                    (tensorChartComponentRaw (I := I) (M := M)
                      g r s S α P.1 P.2)) y *
              DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
                (Integration.Measure.Chart.chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M) g r s
                    (rotatedTestSection (I := I) (M := M) g r s α P₀
                      χ hχs hχt)
                    α Q.1 Q.2)) y) =
          gramInvEntry (I := I) (M := M) g r s α Q P₀ y * bumpSum P +
            remSum P Q := by
      rw [hbumpSum_def, hremSum_def, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [hleibniz Q l]
      ring
    rw [hinner, mul_add]
    ring
  rw [hLHS]
  have hcollapse : ∀ P : CovChartMetricGramInv.CompIdx E r s,
      (∑ Q : CovChartMetricGramInv.CompIdx E r s,
        CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q y *
          gramInvEntry (I := I) (M := M) g r s α Q P₀ y * bumpSum P) =
        (if P = P₀ then (1 : ℝ) else 0) * bumpSum P := by
    intro P
    rw [← Finset.sum_mul]
    congr 1
    have hrw : ∀ Q : CovChartMetricGramInv.CompIdx E r s,
        CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q y *
            gramInvEntry (I := I) (M := M) g r s α Q P₀ y =
          CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q y *
            CovChartMetricGramInv.covChartMetricGramInv (I := I) (M := M) g r s α y Q P₀ := fun Q => rfl
    rw [Finset.sum_congr rfl (fun Q _ => hrw Q)]
    exact covChartMetricGram_mul_inv_collapse (I := I) (M := M) g r s α hy P P₀
  have hbump_collapse :
      (∑ P : CovChartMetricGramInv.CompIdx E r s,
        ∑ Q : CovChartMetricGramInv.CompIdx E r s,
          CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q y *
            gramInvEntry (I := I) (M := M) g r s α Q P₀ y * bumpSum P) =
        ∑ k : Fin (Module.finrank ℝ E),
          ∑ l : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α k l y *
                DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) k
                  (Integration.Measure.Chart.chartPushedRaw I α
                    (tensorChartComponentRaw (I := I) (M := M)
                      g r s S α P₀.1 P₀.2)) y *
              DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l (Integration.Measure.Chart.chartPushedRaw I α χ) y := by
    rw [Finset.sum_congr rfl (fun P _ => hcollapse P)]
    rw [Finset.sum_eq_single P₀]
    · rw [ite_eq_left rfl, one_mul, hbumpSum_def]
    · intro P _ hP
      rw [ite_eq_right hP, zero_mul]
    · intro hP₀
      exact absurd (Finset.mem_univ P₀) hP₀
  rw [hbump_collapse]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma weightedInvGramEuclid_eq_density_mul_invGram
    (g : SmoothRiemannianMetric I M) (α : M)
    (k l : Fin (Module.finrank ℝ E))
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    DifferentialGeometry.Geometry.Coordinates.weightedInvGramEuclid (I := I) g α k l y =
      densityOnEuclid (I := I) g α y *
        DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α k l y :=
  rfl

omit [CompleteSpace E] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] in
theorem weightedInvGram_principalIntegrand_eq
    (g : SmoothRiemannianMetric I M) (α : M)
    {K : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hK : IsCompact K)
    (hK_target : K ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)
    (u φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hy : y ∈ K) :
    densityOnEuclid (I := I) g α y *
        (∑ k : Fin (Module.finrank ℝ E),
          ∑ l : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α k l y *
              DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) k u y *
              DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l φ y) =
      (WeakSolution.tensorPrincipalForm (I := I) (M := M) g α hK hK_target).principalIntegrand
        u φ y := by
  classical
  rw [SmoothEllipticBilinearForm.principalIntegrand, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [WeakSolution.tensorPrincipalForm_a_eq_weightedInvGramEuclid
    (I := I) (M := M) g α hK hK_target hy k l]
  rw [weightedInvGramEuclid_eq_density_mul_invGram (I := I) (M := M) g α k l y,
    DifferentialGeometry.Geometry.Coordinates.euclidPartial_def, DifferentialGeometry.Geometry.Coordinates.euclidPartial_def]
  ring




end DifferentialGeometry.Analysis.Elliptic.TensorRegularity.DirichletForm
