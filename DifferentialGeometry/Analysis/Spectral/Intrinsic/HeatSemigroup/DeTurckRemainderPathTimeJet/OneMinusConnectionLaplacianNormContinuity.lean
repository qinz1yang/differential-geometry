module

public import DifferentialGeometry.Analysis.Integration.L2.Parametric.FiberInnerSmoothness
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.HeatSemigroup.DeTurckRemainderPathTimeJet.JointSmoothness
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.FamilySmoothness

public section

open DifferentialGeometry.RicciFlow


noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators NNReal
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

section OneMinusConnLapNormSqContinuity

open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Chart

omit [BoundarylessManifold I M] in
private theorem oneMinusConnLapSmooth_section_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (Sfam : ℝ → SmoothCcTensor g₀ 0 2) (S : Set ℝ)
    (hSfam : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 2 I z) p.1 ((Sfam p.2).toSection p.1))
      ((Set.univ : Set M) ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 2 I z) p.1
        ((oneMinusConnLapSmooth (I := I) g₀ 0 2 (Sfam p.2)).toSection p.1))
      ((Set.univ : Set M) ×ˢ S) := by
  have hraw := Intrinsic.MetricRealization.Perturbation.rawTensorConnLapSmooth_jointContMDiffOn (I := I) (M := M)
    g₀ Sfam S hSfam
  have hsub := Parabolic.RicciLinearization.PalatiniDecomposition.jointTotalSpaceRS_sub_local (I := I) (r := 0) (s := 2) (S := S)
    (fun p => (Sfam p.2).toSection p.1)
    (fun p => (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 (Sfam p.2)).toSection p.1)
    hSfam hraw
  refine hsub.congr ?_
  intro p _
  have hsec : (oneMinusConnLapSmooth (I := I) g₀ 0 2 (Sfam p.2)).toSection p.1
      = (Sfam p.2).toSection p.1
        - (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 (Sfam p.2)).toSection p.1 := by
    rw [show oneMinusConnLapSmooth (I := I) g₀ 0 2 (Sfam p.2)
          = Sfam p.2 - DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 (Sfam p.2) from rfl,
      SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply]
  rw [hsec]

omit [BoundarylessManifold I M] in
theorem oneMinusConnLapSmoothIter_section_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (Sfam : ℝ → SmoothCcTensor g₀ 0 2) (S : Set ℝ) (k : ℕ)
    (hSfam : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 2 I z) p.1 ((Sfam p.2).toSection p.1))
      ((Set.univ : Set M) ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 2 I z) p.1
        ((oneMinusConnLapSmoothIter (I := I) g₀ 0 2 k (Sfam p.2)).toSection p.1))
      ((Set.univ : Set M) ×ˢ S) := by
  induction k with
  | zero => simpa using hSfam
  | succ k ih =>
      have hstep := oneMinusConnLapSmooth_section_jointContMDiffOn (I := I) (M := M) g₀
        (fun u => oneMinusConnLapSmoothIter (I := I) g₀ 0 2 k (Sfam u)) S ih
      refine hstep.congr ?_
      intro p _
      rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private theorem tensorInnerPointwise_diag_section_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) {T : ℝ}
    (Sfam : ℝ → SmoothCcTensor g₀ 0 2)
    (hSfam : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 2 I z) p.1 ((Sfam p.2).toSection p.1))
      ((Set.univ : Set M) ×ˢ Set.Icc (0 : ℝ) T)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : M × ℝ =>
        DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g₀ 0 2 p.1
          ((Sfam p.2).toFun p.1) ((Sfam p.2).toFun p.1))
      ((Set.univ : Set M) ×ˢ Set.Icc (0 : ℝ) T) := by
  classical
  refine contMDiffOn_of_locally_contMDiffOn ?_
  rintro ⟨x₀, t₀⟩ ⟨_, ht₀⟩
  refine ⟨(chartAt H x₀).source ×ˢ (Set.univ : Set ℝ),
    (chartAt H x₀).open_source.prod isOpen_univ,
    ⟨mem_chart_source H x₀, Set.mem_univ _⟩, ?_⟩
  have hinter : ((Set.univ : Set M) ×ˢ Set.Icc (0 : ℝ) T) ∩
      ((chartAt H x₀).source ×ˢ (Set.univ : Set ℝ)) =
      (chartAt H x₀).source ×ˢ Set.Icc (0 : ℝ) T := by
    rw [Set.prod_inter_prod, Set.univ_inter, Set.inter_univ]
  rw [hinter]
  set α : M := x₀ with hα
  have hbridge : ∀ p ∈ (chartAt H α).source ×ˢ Set.Icc (0 : ℝ) T,
      DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g₀ 0 2 p.1
          ((Sfam p.2).toFun p.1) ((Sfam p.2).toFun p.1) =
        chartTensorInnerPointwise0s (I := I) (M := M) (0 + 2) g₀ α p.1
          (loweredCompose (I := I) (M := M) g₀ 0 2 α p.1 ((Sfam p.2).toFun p.1))
          (loweredCompose (I := I) (M := M) g₀ 0 2 α p.1 ((Sfam p.2).toFun p.1)) := by
    rintro ⟨y, u⟩ ⟨hy, _⟩
    have hb : y ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
      rw [DifferentialGeometry.Geometry.Coordinates.Frame.trivializationAt_baseSet_eq_chartAt_source (I := I) α]; exact hy
    rw [tensorInnerPointwise_bridge_identity (I := I) (M := M) g₀ α 0 2 hb,
      chartTensorInnerPointwise_apply]
  refine ContMDiffOn.congr ?_ hbridge
  have harm : ∀ p : M × ℝ,
      (Sfam p.2).toFun p.1
          (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) (1 : ℝ)) =
        DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
          ((Sfam p.2).toSection p.1 (ContinuousMultilinearMap.constOfIsEmpty ℝ
            (fun _ : Fin 0 => TangentSpace I p.1) (1 : ℝ))) := by
    intro p
    rfl
  have hTval : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z) p.1
        ((Sfam p.2).toSection p.1 (ContinuousMultilinearMap.constOfIsEmpty ℝ
          (fun _ : Fin 0 => TangentSpace I p.1) (1 : ℝ))))
      ((chartAt H α).source ×ˢ Set.Icc (0 : ℝ) T) := by
    have hconst : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 0 ℝ E)) ∞
        (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 0 ℝ E)
          (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I z) p.1
          (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel
            (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) (1 : ℝ)))) :=
      contMDiff_constOfIsEmpty_tensor0S_section
    have hSfamP : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
        (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 0 ℝ E →L[ℝ]
          DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)) ∞
        (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 0 ℝ E →L[ℝ]
            DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
          (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 2 I z) p.1 ((Sfam p.2).toSection p.1))
        ((chartAt H α).source ×ˢ Set.Icc (0 : ℝ) T) :=
      hSfam.mono (Set.prod_mono (fun y _ => Set.mem_univ y) (subset_refl _))
    have happ := ContMDiffOn.clm_bundle_apply (𝕜 := ℝ) (n := (∞ : WithTop ℕ∞))
      (F₁ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel 0 ℝ E) (F₂ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
      (E₁ := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I z)
      (E₂ := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z)
      (IM := I.prod 𝓘(ℝ, ℝ)) (IB := I)
      (s := (chartAt H α).source ×ˢ Set.Icc (0 : ℝ) T)
      (b := Prod.fst) (ϕ := fun p : M × ℝ => ((Sfam p.2).toSection p.1 : TensorRSSpace 0 2 I p.1))
      (v := fun p : M × ℝ => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel
        (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) (1 : ℝ)))
      hSfamP (hconst.contMDiffOn)
    refine happ.congr ?_
    rintro ⟨y, u⟩ _
    rfl
  have hcoeff_S : ∀ φ : Fin (0 + 2) → Fin (Module.finrank ℝ E),
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun p : M × ℝ =>
          (loweredCompose (I := I) (M := M) g₀ 0 2 α p.1 ((Sfam p.2).toFun p.1))
            (fun k : Fin (0 + 2) => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (φ k)))
        ((chartAt H α).source ×ˢ Set.Icc (0 : ℝ) T) :=
    fun φ => loweredCompose_zero_basis_eval_jointContMDiffOn (I := I) (M := M) g₀ α
      (fun p => (Sfam p.2).toSection p.1 (ContinuousMultilinearMap.constOfIsEmpty ℝ
        (fun _ : Fin 0 => TangentSpace I p.1) (1 : ℝ)))
      (fun p => (Sfam p.2).toFun p.1) harm hTval φ
  exact chartTensorInnerPointwise_0s_jointContMDiffOn_smooth_args (I := I) (M := M) g₀ α
    (0 + 2)
    (fun p => loweredCompose (I := I) (M := M) g₀ 0 2 α p.1 ((Sfam p.2).toFun p.1))
    (fun p => loweredCompose (I := I) (M := M) g₀ 0 2 α p.1 ((Sfam p.2).toFun p.1))
    hcoeff_S hcoeff_S

omit [BoundarylessManifold I M] in
theorem deTurckRHSReconSection_oneMinusConnLapIter_normSq_continuousOn
    (g₀ : SmoothRiemannianMetric I M) {T : ℝ}
    (Rjt : ℝ → SmoothCcTensor g₀ 0 2) (k : ℕ)
    (hRjt : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 2 I z) p.1 ((Rjt p.2).toSection p.1))
      ((Set.univ : Set M) ×ˢ Set.Icc (0 : ℝ) T)) :
    ContinuousOn
      (fun t => ‖SmoothCcTensor.toL2 (g := g₀) (r := 0) (s := 2)
        (oneMinusConnLapSmoothIter (I := I) g₀ 0 2 k (Rjt t))‖ ^ 2)
      (Set.Icc (0 : ℝ) T) := by
  classical
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have : IsFiniteMeasure
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g₀) :=
    DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g₀
  set μ := DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g₀
    with hμ
  set Sfam : ℝ → SmoothCcTensor g₀ 0 2 :=
    fun t => oneMinusConnLapSmoothIter (I := I) g₀ 0 2 k (Rjt t) with hSfam
  have hSfam_joint :
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E)) ∞
        (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E)
          (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 2 I z) p.1 ((Sfam p.2).toSection p.1))
        ((Set.univ : Set M) ×ˢ Set.Icc (0 : ℝ) T) :=
    oneMinusConnLapSmoothIter_section_jointContMDiffOn (I := I) (M := M) g₀ Rjt
      (Set.Icc (0 : ℝ) T) k hRjt
  have hdiag := tensorInnerPointwise_diag_section_jointContMDiffOn (I := I) (M := M) g₀ Sfam
    hSfam_joint
  have hnormeq : (fun t : ℝ => ‖SmoothCcTensor.toL2 (g := g₀) (r := 0) (s := 2) (Sfam t)‖ ^ 2)
      = fun t : ℝ => ∫ x, DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise
          (I := I) (M := M) g₀ 0 2 x ((Sfam t).toFun x) ((Sfam t).toFun x) ∂μ := by
    funext t
    rw [SmoothCcTensor.norm_toL2,
      Spectral.Tensor.Variational.H1Compl.norm_sq_eq_inner_self]
    rfl
  rw [hnormeq]
  have hcd := contDiffOn_integral_of_jointContMDiffOn_Icc (I := I) (M := M) μ
    (fun x t => DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise
      (I := I) (M := M) g₀ 0 2 x ((Sfam t).toFun x) ((Sfam t).toFun x)) hdiag
  exact hcd.continuousOn

end OneMinusConnLapNormSqContinuity

end Spectral
end Analysis
end DifferentialGeometry

end
