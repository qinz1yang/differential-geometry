import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.ChartRepresentationBounds.Components.CovariantDerivative
import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovariantDerivativeBounds.OperatorNorm
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.Family
import DifferentialGeometry.Analysis.Integration.Measure.Family.VolumeVariation
import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.ChartGeometry.GoodSetMeasure
import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.ChartGeometry.JinvContinuity
import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.Components.Defs
import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.InnerBounds.InnerPointwiseUpperBound
import DifferentialGeometry.Analysis.Spectral.Tensor.TrivProj.CovNormBound
import DifferentialGeometry.Analysis.Spectral.Tensor.UniformChartBounds.Tensor.ChartTwistBound
import DifferentialGeometry.Analysis.Spectral.Tensor.UniformChartBounds.Tensor.SlotBound
import DifferentialGeometry.Geometry.Connection.ChartBridge.Metric.InverseGram
import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.TensorRS.ChartTensorRSCovariantDerivative
import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.TensorRS.ChartTensorRSCovariantDerivativeAgreement

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set IsManifold ContinuousLinearMap Filter
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Tensor
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma tensorRepr_norm_le_sum_components
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M) (b : M) :
    ‖tensorRSChartESectionRepr (I := I) r s α
        (fun y : M => T.toSection y) b‖ ≤
      ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
        ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
          |tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx b| *
            tensorChartBasisNormConstant (E := E) r s := by
  classical
  set R : TensorRSModel r s ℝ E := tensorRSChartESectionRepr (I := I)
    r s α (fun y : M => T.toSection y) b with hR_def
  have hR_recover : R =
      ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
        ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
          tensorChartComponentProjection (E := E) r s Idx Jdx R •
            tensorChartBasisElement (E := E) r s Idx Jdx :=
    tensorRSModel_eq_sum_basis (E := E) r s R
  have hcomp_eq : ∀ (Idx : Fin r → Fin (Module.finrank ℝ E))
      (Jdx : Fin s → Fin (Module.finrank ℝ E)),
      tensorChartComponentProjection (E := E) r s Idx Jdx R =
        tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx b := by
    intro Idx Jdx
    rw [tensorChartComponentRaw_def]
    rfl
  change ‖R‖ ≤ _
  rw [hR_recover]
  refine le_trans (norm_sum_le _ _) ?_
  refine Finset.sum_le_sum ?_
  intro Idx _
  refine le_trans (norm_sum_le _ _) ?_
  refine Finset.sum_le_sum ?_
  intro Jdx _
  rw [norm_smul, Real.norm_eq_abs, hcomp_eq Idx Jdx]
  exact mul_le_mul_of_nonneg_left
    (tensorChartBasisElement_norm_le (E := E) r s Idx Jdx)
    (abs_nonneg _)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
lemma tensorRepr_chart_pulled_component_differentiableAt
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {b : M} (hb_chart : b ∈ (chartAt H α).source) :
    DifferentiableAt ℝ
      (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx ∘
        (extChartAt I α).symm) (extChartAt I α b) := by
  classical
  have hsmooth_on := tensorChartComponentRaw_contMDiffOn_chart_source
    (I := I) (M := M) g r s T α Idx Jdx
  have hsymm : ContMDiffOn 𝓘(ℝ, E) I ∞ (extChartAt I α).symm
      (extChartAt I α).target := contMDiffOn_extChartAt_symm (I := I) α
  have hmaps : Set.MapsTo (extChartAt I α).symm (extChartAt I α).target
      (chartAt H α).source := by
    intro y hy
    have hsrc : (extChartAt I α).symm y ∈ (extChartAt I α).source :=
      (extChartAt I α).map_target hy
    rwa [extChartAt_source] at hsrc
  have hcomp : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞
      (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx ∘
        (extChartAt I α).symm) (extChartAt I α).target :=
    hsmooth_on.comp hsymm hmaps
  have hb_source : b ∈ (extChartAt I α).source :=
    (extChartAt_source (I := I) α).symm ▸ hb_chart
  have hb_target : extChartAt I α b ∈ (extChartAt I α).target :=
    (extChartAt I α).map_source hb_source
  have h_open_target : IsOpen (extChartAt I α).target :=
    isOpen_extChartAt_target (I := I) α
  have hcontDiffOn : ContDiffOn ℝ ∞
      (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx ∘
        (extChartAt I α).symm) (extChartAt I α).target :=
    hcomp.contDiffOn
  have hcdAt : ContDiffWithinAt ℝ ∞
      (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx ∘
        (extChartAt I α).symm)
      (extChartAt I α).target (extChartAt I α b) :=
    hcontDiffOn _ hb_target
  have hwithin : DifferentiableWithinAt ℝ
      (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx ∘
        (extChartAt I α).symm)
      (extChartAt I α).target (extChartAt I α b) :=
    hcdAt.differentiableWithinAt (by norm_num)
  exact hwithin.differentiableAt (h_open_target.mem_nhds hb_target)

private lemma norm_fderiv_sum_smul_const_le
    {V W ι κ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [Fintype ι] [Fintype κ]
    (f : ι → κ → V → ℝ) (v : ι → κ → W) (x : V)
    (hf : ∀ i j, DifferentiableAt ℝ (f i j) x) :
    ‖fderiv ℝ (fun y => ∑ i, ∑ j, f i j y • v i j) x‖ ≤
      ∑ i, ∑ j, ‖fderiv ℝ (f i j) x‖ * ‖v i j‖ := by
  classical
  have hd : ∀ i j, DifferentiableAt ℝ (fun y => f i j y • v i j) x :=
    fun i j => (hf i j).smul_const _
  rw [fderiv_fun_sum (fun i _ =>
    DifferentiableAt.fun_sum (fun j _ => hd i j))]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum ?_
  intro i _
  rw [fderiv_fun_sum (fun j _ => hd i j)]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum ?_
  intro j _
  rw [fderiv_smul_const (hf i j), ContinuousLinearMap.norm_smulRight_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
lemma fderiv_tensorRepr_opNorm_le_sum_fderiv_components
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M) {b : M}
    (hb_chart : b ∈ (chartAt H α).source) :
    ‖fderiv ℝ
        (tensorRSChartESectionRepr (I := I) r s α
            (fun y : M => T.toSection y) ∘ (extChartAt I α).symm)
        (extChartAt I α b)‖ ≤
      ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
        ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
          ‖fderiv ℝ (tensorChartComponentRaw (I := I) (M := M) g r s T α
              Idx Jdx ∘ (extChartAt I α).symm) (extChartAt I α b)‖ *
            ‖tensorChartBasisElement (E := E) r s Idx Jdx‖ := by
  classical
  have hψ_eq :
      (tensorRSChartESectionRepr (I := I) r s α
          (fun y : M => T.toSection y) ∘ (extChartAt I α).symm) =
        fun y : E =>
          ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
            ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
              (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx ∘
                  (extChartAt I α).symm) y •
                tensorChartBasisElement (E := E) r s Idx Jdx := by
    funext y
    set bb := (extChartAt I α).symm y
    set R : TensorRSModel r s ℝ E := tensorRSChartESectionRepr (I := I)
      r s α (fun z : M => T.toSection z) bb
    have hR_recover : R =
        ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
          ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
            tensorChartComponentProjection (E := E) r s Idx Jdx R •
              tensorChartBasisElement (E := E) r s Idx Jdx :=
      tensorRSModel_eq_sum_basis (E := E) r s R
    have hcomp_eq : ∀ (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E)),
        tensorChartComponentProjection (E := E) r s Idx Jdx R =
          tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx bb := by
      intro Idx Jdx
      rw [tensorChartComponentRaw_def]
      rfl
    change R = _
    rw [hR_recover]
    refine Finset.sum_congr rfl ?_
    intro Idx _
    refine Finset.sum_congr rfl ?_
    intro Jdx _
    rw [hcomp_eq Idx Jdx]
    rfl
  rw [hψ_eq]
  exact norm_fderiv_sum_smul_const_le
    (fun Idx Jdx => tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx ∘
      (extChartAt I α).symm)
    (tensorChartBasisElement (E := E) r s) (extChartAt I α b)
    (fun Idx Jdx => tensorRepr_chart_pulled_component_differentiableAt
      (I := I) (M := M) g r s T α Idx Jdx hb_chart)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem chart_pulled_tensor_repr_norm_le_chartComp_bounds
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (T : SmoothCcTensor g r s),
      ∀ {b : M}, b ∈ tsupport (fun x : M =>
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
        ‖tensorRSChartESectionRepr (I := I) r s α
            (fun y : M => T.toSection y) b‖ ≤
          K * ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
            ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
              |tensorChartComponentRaw (I := I) (M := M)
                g r s T α Idx Jdx b| ∧
        ‖fderiv ℝ
            (tensorRSChartESectionRepr (I := I) r s α
                (fun y : M => T.toSection y) ∘ (extChartAt I α).symm)
            (extChartAt I α b)‖ ≤
          K * ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
            ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
              ‖fderiv ℝ (tensorChartComponentRaw (I := I) (M := M)
                  g r s T α Idx Jdx ∘ (extChartAt I α).symm)
                (extChartAt I α b)‖ := by
  classical
  set K_basis : ℝ := tensorChartBasisNormConstant (E := E) r s with hK_basis_def
  have hK_basis_nn : 0 ≤ K_basis :=
    tensorChartBasisNormConstant_nonneg (E := E) r s
  set K_set : Set M := tsupport (fun x : M =>
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) with hK_set_def
  have hK_sub : K_set ⊆ (chartAt H α).source :=
    (chartAtlasPOU_isSubordinate I M) α
  refine ⟨K_basis, hK_basis_nn, ?_⟩
  intro T b hb
  have hb_chart : b ∈ (chartAt H α).source := hK_sub hb
  refine ⟨?_, ?_⟩
  · refine le_trans
      (tensorRepr_norm_le_sum_components (I := I) (M := M)
        g r s T α b) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro Idx _
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro Jdx _
    rw [mul_comm K_basis _]
  · refine le_trans
      (fderiv_tensorRepr_opNorm_le_sum_fderiv_components (I := I) (M := M)
        g r s T α (b := b) hb_chart) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro Idx _
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro Jdx _
    rw [mul_comm K_basis _]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact tensorChartBasisElement_norm_le (E := E) r s Idx Jdx

end Elliptic
end Analysis
end DifferentialGeometry

end
