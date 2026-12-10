module

public import DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.RHS.Smoothness
public import DifferentialGeometry.Geometry.TensorField.Mixed.Field
public import DifferentialGeometry.Analysis.Multilinear.Curry.FiniteNorm
public import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.Defs

@[expose] public section

open DifferentialGeometry.Analysis.Multilinear.Curry

open DifferentialGeometry.Analysis.Parabolic
noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField ContinuousLinearMap
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.RHS


open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Metric.LieDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

def deTurckRHSModelFun (g_bg g : SmoothRiemannianMetric I M) (x : M) :
    Tensor0SSpace 2 I x :=
  (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x).symm
    (biForm₂ToModel (TangentSpace I x) (deTurckRicciRHS (I := I) g_bg g x))

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private theorem deTurckRHSModelFun_eval
    (g_bg g : SmoothRiemannianMetric I M) (x : M) (v : Fin 2 → TangentSpace I x) :
    Tensor0SSpace.eval (deTurckRHSModelFun (I := I) g_bg g x) v =
      deTurckRicciRHS (I := I) g_bg g x (v 0) (v 1) := by
  unfold deTurckRHSModelFun
  rw [Tensor0SSpace.eval_fiber_equiv_symm]
  exact biForm₂ToModel_apply (TangentSpace I x) (deTurckRicciRHS (I := I) g_bg g x) v

def deTurckRHSField (g_bg g : SmoothRiemannianMetric I M) :
    Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) ∞ 2 :=
  letI := tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
  letI := TangentBundle.contMDiffVectorBundle (I := I) (M := M) (n := ∞)
  ⟨fun x => deTurckRHSModelFun (I := I) g_bg g x, by
    let d := Module.finrank ℝ E
    let b : Module.Basis (Fin d) ℝ E := DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E
    refine (Multilinear.Bundle.contMDiff_multilinearSection_iff_coord (TangentSpace I) ∞ b _).mpr
      fun σ x₀ => ?_
    have hcomp : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
        (fun x : M =>
          deTurckRicciRHS (I := I) g_bg g x
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ (σ 0) x)
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ (σ 1) x))
        (chartAt H x₀).source :=
      combine_smoothness_of_summands (I := I) g_bg g x₀ (σ 0) (σ 1)
    have hx₀_source : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
    have hx₀_base : x₀ ∈ (trivializationAt E (TangentSpace I) x₀).baseSet :=
      mem_baseSet_trivializationAt E (TangentSpace I) x₀
    have h_source_nhd : (chartAt H x₀).source ∈ 𝓝 x₀ :=
      (chartAt H x₀).open_source.mem_nhds hx₀_source
    refine ((hcomp x₀ hx₀_source).contMDiffAt h_source_nhd).congr_of_eventuallyEq ?_
    have h_base_nhd :
        (trivializationAt E (TangentSpace I) x₀).baseSet ∈ 𝓝 x₀ :=
      (trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds hx₀_base
    filter_upwards [h_base_nhd] with x hx
    rw [Multilinear.Bundle.continuousMultilinearMap_basis_repr]
    change Tensor0SSpace.eval (deTurckRHSModelFun (I := I) g_bg g x)
        (fun j => (trivializationAt E (TangentSpace I) x₀).symmL ℝ x (b (σ j))) = _
    rw [deTurckRHSModelFun_eval]
    rfl⟩

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
@[simp] theorem deTurckRHSField_eval
    (g_bg g : SmoothRiemannianMetric I M) (x : M) (v : Fin 2 → TangentSpace I x) :
    Tensor0SSpace.eval (deTurckRHSField (I := I) g_bg g x) v =
      deTurckRicciRHS (I := I) g_bg g x (v 0) (v 1) :=
  deTurckRHSModelFun_eval (I := I) g_bg g x v

def deTurckRHSMixedSection (g_bg g : SmoothRiemannianMetric I M) :
    Cₛ^∞⟮I; TensorRSModel 0 2 ℝ E, (fun x : M => TensorRSSpace 0 2 I x)⟯ :=
  MixedSection.fromMultilinearSection (𝕜 := ℝ) (F := E) (IB := I)
    (E := (TangentSpace I : M → Type _)) ∞ (deTurckRHSField (I := I) g_bg g)

def deTurckRHSSection (g_bg g : SmoothRiemannianMetric I M) :
    SmoothCcTensor g 0 2 where
  toSection := deTurckRHSMixedSection (I := I) g_bg g
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
@[simp] theorem deTurckRHSSection_toSection
    (g_bg g : SmoothRiemannianMetric I M) :
    (deTurckRHSSection (I := I) g_bg g).toSection =
      deTurckRHSMixedSection (I := I) g_bg g := rfl

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem deTurckRHSSection_eval
    (g_bg g : SmoothRiemannianMetric I M) (x : M) (v : Fin 2 → TangentSpace I x) :
    Tensor0SSpace.eval
        ((deTurckRHSSection (I := I) g_bg g).toSection x
          (ContinuousMultilinearMap.constOfIsEmpty ℝ
            (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ))) v =
      deTurckRicciRHS (I := I) g_bg g x (v 0) (v 1) := by
  classical
  rw [deTurckRHSSection_toSection]
  change Tensor0SSpace.eval
      ((MixedSection.eval₀ (F := E) (E := (TangentSpace I : M → Type _)) x).smulRight
          (deTurckRHSField (I := I) g_bg g x)
        (ContinuousMultilinearMap.constOfIsEmpty ℝ
          (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ))) v = _
  rw [ContinuousLinearMap.smulRight_apply, MixedSection.eval₀_apply,
    ContinuousMultilinearMap.constOfIsEmpty_apply, one_smul,
    deTurckRHSField_eval]


end DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.RHS

end

open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.RHS


open DifferentialGeometry.Geometry.Metric.LieDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]


omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem lieDerivMetric_pairing_contMDiff
    (g : SmoothRiemannianMetric I M)
    (W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun b : M => lieDerivMetric (I := I) g W b (Y b) (Z b)) := by
  classical
  intro b₀
  set e := trivializationAt E (TangentSpace I : M → Type _) b₀ with he_def
  have h_baseSet_eq :
      (trivializationAt E (TangentSpace I) b₀).baseSet = (chartAt H b₀).source :=
    TangentBundle.trivializationAt_baseSet (I := I) b₀
  have hb₀_chartSource : b₀ ∈ (chartAt H b₀).source := mem_chart_source H b₀
  have hb₀_baseSet : b₀ ∈ e.baseSet := by
    rw [he_def, h_baseSet_eq]; exact hb₀_chartSource
  have h_chart_open : IsOpen ((chartAt H b₀).source) :=
    (chartAt H b₀).open_source
  have h_chart_nhd : (chartAt H b₀).source ∈ 𝓝 b₀ :=
    h_chart_open.mem_nhds hb₀_chartSource
  have h_coeffY : ∀ i : Fin (Module.finrank ℝ E),
      ContMDiffOn I 𝓘(ℝ) ∞
        (DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeff (I := I) b₀ Y i) (chartAt H b₀).source := by
    intro i
    have h := DifferentialGeometry.Geometry.Coordinates.Fields.chartCoeff_contMDiffOn (I := I) b₀ Y i
    rwa [h_baseSet_eq] at h
  have h_coeffZ : ∀ j : Fin (Module.finrank ℝ E),
      ContMDiffOn I 𝓘(ℝ) ∞
        (DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeff (I := I) b₀ Z j) (chartAt H b₀).source := by
    intro j
    have h := DifferentialGeometry.Geometry.Coordinates.Fields.chartCoeff_contMDiffOn (I := I) b₀ Z j
    rwa [h_baseSet_eq] at h
  have h_pair :
      ∀ i j : Fin (Module.finrank ℝ E),
        ContMDiffOn I 𝓘(ℝ, ℝ) ∞
          (fun b : M =>
            lieDerivMetric (I := I) g W b
              (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) b₀ i b) (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) b₀ j b))
          (chartAt H b₀).source := fun i j =>
    lieDerivMetric_chart_basis_contMDiffOn (I := I) g W b₀ i j
  have h_decomp : ∀ b ∈ (chartAt H b₀).source,
      lieDerivMetric (I := I) g W b (Y b) (Z b) =
        ∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeff (I := I) b₀ Y i b *
              DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeff (I := I) b₀ Z j b *
              lieDerivMetric (I := I) g W b
                (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) b₀ i b)
                (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) b₀ j b) := by
    intro b hb_chart
    have hb_baseSet : b ∈ e.baseSet := by
      rw [he_def, h_baseSet_eq]; exact hb_chart
    have hY_decomp : Y b =
        ∑ i, DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeff (I := I) b₀ Y i b •
          DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) b₀ i b :=
      DifferentialGeometry.Geometry.Coordinates.Fields.chartCoeff_recompose (I := I) b₀ Y hb_baseSet
    have hZ_decomp : Z b =
        ∑ j, DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeff (I := I) b₀ Z j b •
          DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) b₀ j b :=
      DifferentialGeometry.Geometry.Coordinates.Fields.chartCoeff_recompose (I := I) b₀ Z hb_baseSet
    set B : TangentSpace I b →ₗ[ℝ] TangentSpace I b →ₗ[ℝ] ℝ :=
      lieDerivMetric (I := I) g W b with hB_def
    rw [hY_decomp]
    rw [map_sum]
    have h_smul_left : ∀ i,
        B (DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeff (I := I) b₀ Y i b •
            DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) b₀ i b) =
          DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeff (I := I) b₀ Y i b •
            B (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) b₀ i b) := by
      intro i; rw [LinearMap.map_smul]
    simp_rw [h_smul_left, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [hZ_decomp]
    rw [map_sum]
    simp_rw [LinearMap.map_smul, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  have h_summand_smooth :
      ∀ i j : Fin (Module.finrank ℝ E),
        ContMDiffOn I 𝓘(ℝ, ℝ) ∞
          (fun b : M =>
            DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeff (I := I) b₀ Y i b *
              DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeff (I := I) b₀ Z j b *
              lieDerivMetric (I := I) g W b
                (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) b₀ i b)
                (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) b₀ j b))
          (chartAt H b₀).source := by
    intro i j
    exact ((h_coeffY i).mul (h_coeffZ j)).mul (h_pair i j)
  have h_sum_smooth :
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞
        (fun b : M =>
          ∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeff (I := I) b₀ Y i b *
                DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeff (I := I) b₀ Z j b *
                lieDerivMetric (I := I) g W b
                  (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) b₀ i b)
                  (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) b₀ j b))
        (chartAt H b₀).source := by
    refine contMDiffOn_finsetSum (fun i _ => ?_)
    exact contMDiffOn_finsetSum (fun j _ => h_summand_smooth i j)
  have h_pair_on_chart :
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞
        (fun b : M => lieDerivMetric (I := I) g W b (Y b) (Z b))
        (chartAt H b₀).source :=
    h_sum_smooth.congr (fun b hb => h_decomp b hb)
  exact (h_pair_on_chart b₀ hb₀_chartSource).contMDiffAt h_chart_nhd


end DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.RHS
