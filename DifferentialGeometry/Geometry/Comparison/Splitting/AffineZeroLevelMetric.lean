module

public import DifferentialGeometry.Geometry.Comparison.Splitting.AffineFlowIsometry
public import DifferentialGeometry.Geometry.Comparison.Splitting.AffineFlowRegularity
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import DifferentialGeometry.Geometry.Comparison.Soul.EmbeddedSlice
public import DifferentialGeometry.Geometry.Comparison.Splitting.AffineFunctionNormalForm

@[expose] public section

section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.DiagonalExponential

namespace DifferentialGeometry.Geometry.Comparison.Splitting

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

section Local

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

abbrev affineFunctionKernel (b : M → ℝ) (p : M) : Submodule ℝ E :=
  (mvfderiv (I := I) b p).ker

variable [FiniteDimensional ℝ E]

def affineFunctionKernelProjection
    (g : SmoothRiemannianMetric I M) {b : M → ℝ}
    (hunit : ∀ p, g.inner p (gradientFun (I := I) g b p) (gradientFun (I := I) g b p) = 1)
    (p : M) : E →L[ℝ] affineFunctionKernel (I := I) b p := by
  let L : E →L[ℝ] ℝ := mvfderiv (I := I) b p
  let w : E := gradientFun (I := I) g b p
  have hL : L w = 1 :=
    (inner_gradientFun (I := I) g b p (gradientFun (I := I) g b p)).symm.trans (hunit p)
  refine ((ContinuousLinearMap.id ℝ E) - L.smulRight w).codRestrict
    (affineFunctionKernel (I := I) b p) ?_
  intro v
  change L (v - L v • w) = 0
  rw [map_sub, map_smul, hL]
  simp only [smul_eq_mul, mul_one, sub_self]

theorem affineFunctionKernelProjection_apply
    (g : SmoothRiemannianMetric I M) {b : M → ℝ}
    (hunit : ∀ p, g.inner p (gradientFun (I := I) g b p) (gradientFun (I := I) g b p) = 1)
    (p : M) (v : E) :
    (affineFunctionKernelProjection (I := I) g hunit p v : E) =
      v - @SMul.smul ℝ E _ (mvfderiv (I := I) b p v) (gradientFun (I := I) g b p) := rfl

theorem affineFunctionKernelProjection_coe_eq
    (g : SmoothRiemannianMetric I M) {b : M → ℝ}
    (hunit : ∀ p, g.inner p (gradientFun (I := I) g b p) (gradientFun (I := I) g b p) = 1)
    (p : M) {v : E} (hv : v ∈ affineFunctionKernel (I := I) b p) :
    (affineFunctionKernelProjection (I := I) g hunit p v : E) = v := by
  rw [affineFunctionKernelProjection_apply]
  let w : E := gradientFun (I := I) g b p
  change v - (mvfderiv (I := I) b p v) • w = v
  have hz : (mvfderiv (I := I) b p : E →L[ℝ] ℝ) v = 0 := hv
  erw [hz]
  rw [zero_smul, sub_zero]

theorem kernelProjection_subtype
    (g : SmoothRiemannianMetric I M) {b : M → ℝ}
    (hunit : ∀ p, g.inner p (gradientFun (I := I) g b p) (gradientFun (I := I) g b p) = 1)
    (p : M) (v : affineFunctionKernel (I := I) b p) :
    affineFunctionKernelProjection (I := I) g hunit p v = v :=
  Subtype.ext (affineFunctionKernelProjection_coe_eq (I := I) g hunit p v.property)

def affineFunctionKernelEquiv
    (g : SmoothRiemannianMetric I M) {b : M → ℝ}
    (hunit : ∀ p, g.inner p (gradientFun (I := I) g b p) (gradientFun (I := I) g b p) = 1)
    (p q : M) : affineFunctionKernel (I := I) b p ≃L[ℝ] affineFunctionKernel (I := I) b q :=
  ContinuousLinearEquiv.ofFinrankEq (Nat.add_right_cancel
    ((affineFunction_kernel_finrank (I := I) g b hunit p).trans
      (affineFunction_kernel_finrank (I := I) g b hunit q).symm))

end Local

variable [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

variable (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
  {b : M → ℝ} (hb : ContMDiff I 𝓘(ℝ, ℝ) ∞ b)
  (hunit : ∀ p, g.inner p (gradientFun (I := I) g b p) (gradientFun (I := I) g b p) = 1)
  (hH : ∀ p, hessFun (I := I) g b p = 0)

def zeroLevelForward (p₀ p : {q : M // b q = 0}) (x : M) :
    affineFunctionKernel (I := I) b p₀.1 :=
  affineFunctionKernelEquiv (I := I) g hunit p.1 p₀.1
    (affineFunctionKernelProjection (I := I) g hunit p.1
      ((standardDiagonalInverseBranch (I := I) g hEnorm p.1).fixedBasePartialDiffeomorph.symm x))

def zeroLevelInverse (p₀ p : {q : M // b q = 0})
    (z : affineFunctionKernel (I := I) b p₀.1) : M :=
  (standardDiagonalInverseBranch (I := I) g hEnorm p.1).fixedBasePartialDiffeomorph
    ((affineFunctionKernelEquiv (I := I) g hunit p.1 p₀.1).symm z : E)

include hb hH in
theorem zeroLevelInverse_mem (p₀ p : {q : M // b q = 0})
    (z : affineFunctionKernel (I := I) b p₀.1) :
    b (zeroLevelInverse (I := I) g hEnorm hunit p₀ p z) = 0 := by
  change b (Exponential.Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p.1 _) = 0
  rw [affineFunction_expMapIntrinsic (I := I) g hEnorm hb hH, p.property, zero_add]
  exact ((affineFunctionKernelEquiv (I := I) g hunit p.1 p₀.1).symm z).property

def affineZeroLevelChart (p₀ p : {q : M // b q = 0}) :
    OpenPartialHomeomorph {q : M // b q = 0} (affineFunctionKernel (I := I) b p₀.1) := by
  let Φ := (standardDiagonalInverseBranch (I := I) g hEnorm p.1).fixedBasePartialDiffeomorph
  let e := affineFunctionKernelEquiv (I := I) g hunit p.1 p₀.1
  let P := affineFunctionKernelProjection (I := I) g hunit p.1
  have hproj (q : {q : M // b q = 0}) (hq : q.1 ∈ Φ.target) :
      (P (Φ.symm q.1) : E) = Φ.symm q.1 :=
    affineFunctionKernelProjection_coe_eq (I := I) g hunit p.1
      ((affineFunction_normalCoordinate_level_iff (I := I) g hEnorm hb hH p.1 q.1 hq).mp
        (q.property.trans p.property.symm))
  refine
    { toFun := fun q => zeroLevelForward (I := I) g hEnorm hunit p₀ p q.1
      invFun := fun z => ⟨zeroLevelInverse (I := I) g hEnorm hunit p₀ p z,
        zeroLevelInverse_mem (I := I) g hEnorm hb hunit hH p₀ p z⟩
      source := {q | q.1 ∈ Φ.target}
      target := {z | (e.symm z : E) ∈ Φ.source}
      map_source' := ?_
      map_target' := ?_
      left_inv' := ?_
      right_inv' := ?_
      open_source := Φ.open_target.preimage continuous_subtype_val
      open_target := Φ.open_source.preimage (continuous_subtype_val.comp e.symm.continuous)
      continuousOn_toFun := ?_
      continuousOn_invFun := ?_ }
  · intro q hq
    change (e.symm (e (P (Φ.symm q.1))) : E) ∈ Φ.source
    rw [e.symm_apply_apply, hproj q hq]
    exact Φ.map_target hq
  · intro z hz
    exact Φ.map_source hz
  · intro q hq
    apply Subtype.ext
    change Φ (e.symm (e (P (Φ.symm q.1))) : E) = q.1
    rw [e.symm_apply_apply, hproj q hq]
    exact Φ.right_inv hq
  · intro z hz
    change e (P (Φ.symm (Φ (e.symm z : E)))) = z
    exact (congrArg (fun v : E => e (P v)) (Φ.left_inv hz)).trans
      ((congrArg e (kernelProjection_subtype (I := I) g hunit p.1 (e.symm z))).trans
        (e.apply_symm_apply z))
  · exact (e.continuous.comp P.continuous).comp_continuousOn
      (Φ.contMDiffOn_invFun.continuousOn.comp continuous_subtype_val.continuousOn
        (fun q hq => hq))
  · apply _root_.Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
    exact Φ.contMDiffOn_toFun.continuousOn.comp
      (continuous_subtype_val.comp e.symm.continuous).continuousOn (fun z hz => hz)

theorem mem_affineZeroLevelChart_source (p₀ p : {q : M // b q = 0}) :
    p ∈ (affineZeroLevelChart (I := I) g hEnorm hb hunit hH p₀ p).source :=
  (standardDiagonalInverseBranch (I := I) g hEnorm p.1).fixedBasePartialDiffeomorph_center_mem_target

private theorem zeroLevelForward_contMDiffOn (p₀ p : {q : M // b q = 0}) :
    ContMDiffOn I 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) ∞
      (zeroLevelForward (I := I) g hEnorm hunit p₀ p)
      (standardDiagonalInverseBranch (I := I) g hEnorm p.1).fixedBasePartialDiffeomorph.target :=
  ((affineFunctionKernelEquiv (I := I) g hunit p.1 p₀.1).toContinuousLinearMap.contMDiff.comp
    (affineFunctionKernelProjection (I := I) g hunit p.1).contMDiff).comp_contMDiffOn
    (standardDiagonalInverseBranch (I := I) g hEnorm p.1).fixedBasePartialDiffeomorph.contMDiffOn_invFun

private theorem zeroLevelInverse_contMDiffOn (p₀ p : {q : M // b q = 0}) :
    ContMDiffOn 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) I ∞
      (zeroLevelInverse (I := I) g hEnorm hunit p₀ p)
      (affineZeroLevelChart (I := I) g hEnorm hb hunit hH p₀ p).target :=
  (standardDiagonalInverseBranch (I := I) g hEnorm p.1).fixedBasePartialDiffeomorph.contMDiffOn_toFun.comp
    (((affineFunctionKernel (I := I) b p.1).subtypeL.contMDiff.comp
      (affineFunctionKernelEquiv (I := I) g hunit p.1 p₀.1).symm.toContinuousLinearMap.contMDiff).contMDiffOn)
    (fun _ hz => hz)

theorem affineZeroLevelChart_transition_contDiffOn (p₀ p q : {q : M // b q = 0}) :
    ContDiffOn ℝ ∞
      ((affineZeroLevelChart (I := I) g hEnorm hb hunit hH p₀ p).symm ≫ₕ
        affineZeroLevelChart (I := I) g hEnorm hb hunit hH p₀ q)
      ((affineZeroLevelChart (I := I) g hEnorm hb hunit hH p₀ p).symm ≫ₕ
        affineZeroLevelChart (I := I) g hEnorm hb hunit hH p₀ q).source := by
  let c := affineZeroLevelChart (I := I) g hEnorm hb hunit hH p₀ p
  let d := affineZeroLevelChart (I := I) g hEnorm hb hunit hH p₀ q
  intro z hz
  have hzt : z ∈ c.target := hz.1
  have hxs : (c.symm z).1 ∈ (standardDiagonalInverseBranch (I := I) g hEnorm q.1).fixedBasePartialDiffeomorph.target := hz.2
  have hinv := (zeroLevelInverse_contMDiffOn (I := I) g hEnorm hb hunit hH p₀ p)
    |>.contMDiffAt (c.open_target.mem_nhds hzt)
  have hforward := (zeroLevelForward_contMDiffOn (I := I) g hEnorm hunit p₀ q)
    |>.contMDiffAt ((standardDiagonalInverseBranch (I := I) g hEnorm q.1).fixedBasePartialDiffeomorph.open_target.mem_nhds hxs)
  have hcomp := hforward.comp z hinv
  exact (contMDiffAt_iff_contDiffAt.mp hcomp).contDiffWithinAt

@[reducible] def affineZeroLevelChartedSpace (p₀ : {q : M // b q = 0}) :
    ChartedSpace (affineFunctionKernel (I := I) b p₀.1) {q : M // b q = 0} where
  atlas := Set.range (affineZeroLevelChart (I := I) g hEnorm hb hunit hH p₀)
  chartAt := affineZeroLevelChart (I := I) g hEnorm hb hunit hH p₀
  mem_chart_source := mem_affineZeroLevelChart_source (I := I) g hEnorm hb hunit hH p₀
  chart_mem_atlas p := ⟨p, rfl⟩

theorem affineZeroLevel_isManifold (p₀ : {q : M // b q = 0}) :
    let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
    IsManifold 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) ∞ {q : M // b q = 0} := by
  let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
  refine { toHasGroupoid := ?_ }
  refine hasGroupoid_of_pregroupoid
    (contDiffPregroupoid ∞ 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1)) ?_
  intro e e' he he'
  rcases he with ⟨p, rfl⟩
  rcases he' with ⟨q, rfl⟩
  change ContDiffOn ℝ ∞
    (𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) ∘
      ((affineZeroLevelChart (I := I) g hEnorm hb hunit hH p₀ p).symm ≫ₕ
        affineZeroLevelChart (I := I) g hEnorm hb hunit hH p₀ q) ∘
      𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1).symm)
    (𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1).symm ⁻¹'
      ((affineZeroLevelChart (I := I) g hEnorm hb hunit hH p₀ p).symm ≫ₕ
        affineZeroLevelChart (I := I) g hEnorm hb hunit hH p₀ q).source ∩
      Set.range 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1))
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.comp_id, Function.id_comp, preimage_id_eq, range_id, inter_univ]
  exact affineZeroLevelChart_transition_contDiffOn (I := I) g hEnorm hb hunit hH p₀ p q

theorem affineZeroLevel_inclusion_contMDiff (p₀ : {q : M // b q = 0}) :
    let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
    ContMDiff 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) I ∞
      (Subtype.val : {q : M // b q = 0} → M) := by
  let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
  change ContMDiff 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) I ∞
    (Subtype.val : {q : M // b q = 0} → M)
  intro p
  let c := affineZeroLevelChart (I := I) g hEnorm hb hunit hH p₀ p
  have hp : p ∈ c.source := mem_affineZeroLevelChart_source (I := I) g hEnorm hb hunit hH p₀ p
  have hsm := (zeroLevelInverse_contMDiffOn (I := I) g hEnorm hb hunit hH p₀ p)
    |>.contMDiffAt (c.open_target.mem_nhds (c.map_source hp))
  rw [contMDiffAt_iff_source, modelWithCornersSelf_coe, range_id]
  exact hsm.contMDiffWithinAt

theorem affineZeroLevel_corestrict_contMDiff
    (p₀ : {q : M // b q = 0})
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {X : Type*} [TopologicalSpace X] [ChartedSpace G X]
    (f : X → M) (hf : ContMDiff J I ∞ f) (hfzero : ∀ x, b (f x) = 0) :
    let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
    ContMDiff J 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) ∞
      (fun x => (⟨f x, hfzero x⟩ : {q : M // b q = 0})) := by
  let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
  change ContMDiff J 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) ∞
    (fun x => (⟨f x, hfzero x⟩ : {q : M // b q = 0}))
  intro x
  let p : {q : M // b q = 0} := ⟨f x, hfzero x⟩
  have hsm := (zeroLevelForward_contMDiffOn (I := I) g hEnorm hunit p₀ p)
    |>.contMDiffAt ((standardDiagonalInverseBranch (I := I) g hEnorm p.1).fixedBasePartialDiffeomorph.open_target.mem_nhds
      (standardDiagonalInverseBranch (I := I) g hEnorm p.1).fixedBasePartialDiffeomorph_center_mem_target)
  rw [contMDiffAt_iff_target]
  refine ⟨(hf.continuous.subtype_mk hfzero).continuousAt, ?_⟩
  exact hsm.comp x (hf x)

include g hEnorm hb hunit hH in
theorem affineZeroLevel_isEmbeddedSlice :
    DifferentialGeometry.Geometry.IsEmbeddedSlice I (Module.finrank ℝ E - 1)
      {p : M | b p = 0} := by
  intro p hp
  let B := standardDiagonalInverseBranch (I := I) g hEnorm p
  let K := affineFunctionKernel (I := I) b p
  refine ⟨B.fixedBasePartialDiffeomorph.symm, K.toAffineSubspace, inferInstance, B.fixedBasePartialDiffeomorph_center_mem_target, ?_, ?_⟩
  · rw [Submodule.toAffineSubspace_direction]
    have h := affineFunction_kernel_finrank (I := I) g b hunit p
    change Module.finrank ℝ K + 1 = Module.finrank ℝ E at h
    omega
  · intro q hq
    change B.fixedBasePartialDiffeomorph.symm q ∈ K ↔ b q = 0
    have h := affineFunction_normalCoordinate_level_iff (I := I) g hEnorm hb hH p q hq
    have hp0 : b p = 0 := hp
    simpa only [hp0] using! h.symm

end DifferentialGeometry.Geometry.Comparison.Splitting

end

end

section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent

namespace DifferentialGeometry.Geometry.Comparison.Splitting

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

variable (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
  {b : M → ℝ} (hb : ContMDiff I 𝓘(ℝ, ℝ) ∞ b)
  (hunit : ∀ p, g.inner p (gradientFun (I := I) g b p) (gradientFun (I := I) g b p) = 1)
  (hH : ∀ p, hessFun (I := I) g b p = 0)

def affineZeroLevelRetraction (x : M) : {p : M // b p = 0} :=
  ⟨affineGradientFlow (I := I) g hEnorm b x (-b x), by
    rw [affineFunction_flow_eq_add (I := I) g hEnorm hb hunit hH, add_neg_cancel]⟩

theorem affineZeroLevelRetraction_coe (x : M) :
    (affineZeroLevelRetraction (I := I) g hEnorm hb hunit hH x : M) =
      affineGradientFlow (I := I) g hEnorm b x (-b x) := rfl

theorem affineZeroLevelRetraction_inclusion (p : {q : M // b q = 0}) :
    affineZeroLevelRetraction (I := I) g hEnorm hb hunit hH p.1 = p := by
  apply Subtype.ext
  change affineGradientFlow (I := I) g hEnorm b p.1 (-b p.1) = p.1
  rw [p.property, neg_zero, affineGradientFlow_zero]

theorem affineZeroLevelRetraction_contMDiff (p₀ : {q : M // b q = 0}) :
    let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
    ContMDiff I 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) ∞
      (affineZeroLevelRetraction (I := I) g hEnorm hb hunit hH) := by
  let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
  change ContMDiff I 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) ∞
    (affineZeroLevelRetraction (I := I) g hEnorm hb hunit hH)
  exact affineZeroLevel_corestrict_contMDiff (I := I) g hEnorm hb hunit hH p₀
    (fun x => affineGradientFlow (I := I) g hEnorm b x (-b x))
    ((affineGradientFlow_contMDiff (I := I) g hEnorm hb hunit hH).comp
      (hb.neg.prodMk contMDiff_id))
    (fun x => by
      rw [affineFunction_flow_eq_add (I := I) g hEnorm hb hunit hH, add_neg_cancel])

def affineFunctionZeroLevelDiffeomorph (p₀ : {q : M // b q = 0}) :
    let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
    ({p : M // b p = 0} × ℝ) ≃ₘ⟮
      𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1).prod 𝓘(ℝ, ℝ), I⟯ M := by
  let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
  change ({p : M // b p = 0} × ℝ) ≃ₘ⟮
    𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1).prod 𝓘(ℝ, ℝ), I⟯ M
  refine
    { toEquiv := affineFunctionZeroLevelEquiv (I := I) g hEnorm hb hunit hH
      contMDiff_toFun := ?_
      contMDiff_invFun := ?_ }
  · exact (affineGradientFlow_contMDiff (I := I) g hEnorm hb hunit hH).comp
      (contMDiff_snd.prodMk
        ((affineZeroLevel_inclusion_contMDiff (I := I) g hEnorm hb hunit hH p₀).comp
          contMDiff_fst))
  · exact (affineZeroLevelRetraction_contMDiff (I := I) g hEnorm hb hunit hH p₀).prodMk hb

theorem affineFunctionZeroLevelDiffeomorph_apply
    (p₀ p : {q : M // b q = 0}) (t : ℝ) :
    let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
    affineFunctionZeroLevelDiffeomorph (I := I) g hEnorm hb hunit hH p₀ (p, t) =
      affineGradientFlow (I := I) g hEnorm b p.1 t := by
  let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
  rfl

theorem affineFunctionZeroLevelDiffeomorph_symm_apply
    (p₀ : {q : M // b q = 0}) (x : M) :
    let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
    (affineFunctionZeroLevelDiffeomorph (I := I) g hEnorm hb hunit hH p₀).symm x =
      (affineZeroLevelRetraction (I := I) g hEnorm hb hunit hH x, b x) := by
  let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
  rfl

theorem affineZeroLevel_inclusion_mfderiv_leftInverse (p₀ : {q : M // b q = 0}) :
    let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
    ∀ p : {q : M // b q = 0}, Function.LeftInverse
      (mfderiv I 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1)
        (affineZeroLevelRetraction (I := I) g hEnorm hb hunit hH) p.1)
      (mfderiv 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) I
        (Subtype.val : {q : M // b q = 0} → M) p) := by
  let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
  change ∀ p : {q : M // b q = 0}, Function.LeftInverse
    (mfderiv I 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1)
      (affineZeroLevelRetraction (I := I) g hEnorm hb hunit hH) p.1)
    (mfderiv 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) I Subtype.val p)
  intro p v
  have h := mfderiv_comp_apply p
    ((affineZeroLevelRetraction_contMDiff (I := I) g hEnorm hb hunit hH p₀).mdifferentiable
      (by simp) p.1)
    ((affineZeroLevel_inclusion_contMDiff (I := I) g hEnorm hb hunit hH p₀).mdifferentiable
      (by simp) p) v
  have hid : affineZeroLevelRetraction (I := I) g hEnorm hb hunit hH ∘
      (Subtype.val : {q : M // b q = 0} → M) = id :=
    funext (affineZeroLevelRetraction_inclusion (I := I) g hEnorm hb hunit hH)
  rw [hid, mfderiv_id] at h
  exact h.symm

theorem affineZeroLevel_inclusion_mfderiv_injective (p₀ : {q : M // b q = 0}) :
    let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
    ∀ p : {q : M // b q = 0}, Function.Injective
      (mfderiv 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) I
        (Subtype.val : {q : M // b q = 0} → M) p) := by
  let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
  exact fun p =>
    (affineZeroLevel_inclusion_mfderiv_leftInverse (I := I) g hEnorm hb hunit hH p₀ p).injective

theorem affineZeroLevel_inclusion_mvfderiv_eq_zero (p₀ : {q : M // b q = 0}) :
    let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
    ∀ (p : {q : M // b q = 0})
      (v : TangentSpace 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) p),
      mvfderiv (I := I) b p.1
        (mfderiv 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) I Subtype.val p v) = 0 := by
  let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
  change ∀ (p : {q : M // b q = 0})
    (v : TangentSpace 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) p),
    mvfderiv (I := I) b p.1
      (mfderiv 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) I Subtype.val p v) = 0
  intro p v
  have h := mfderiv_comp_apply p (hb.mdifferentiable (by simp) p.1)
    ((affineZeroLevel_inclusion_contMDiff (I := I) g hEnorm hb hunit hH p₀).mdifferentiable
      (by simp) p) v
  have hzero : b ∘ (Subtype.val : {q : M // b q = 0} → M) = fun _ => 0 :=
    funext Subtype.property
  rw [hzero, mfderiv_const, zero_apply] at h
  exact h.symm

end DifferentialGeometry.Geometry.Comparison.Splitting

end

end

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent

namespace DifferentialGeometry.Geometry.Comparison.Splitting

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

section Pullback

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

def immersionPullbackMetric
    (g : SmoothRiemannianMetric J N) (f : M → N)
    (hf : ContMDiff I J ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv I J f x)) :
    SmoothRiemannianMetric I M where
  inner x := localPullInner (I := I) (J := J) g f x
  symm x v w := by
    rw [localPullInner_apply, localPullInner_apply]
    exact g.symm (f x) _ _
  pos := localPullInner_pos (I := I) (J := J) (f := f) g hinj
  isVonNBounded x := by
    change Bornology.IsVonNBounded ℝ
      {v : E | localPullInner (I := I) (J := J) g f x v v < 1}
    exact posDef_isVonNBounded (E := E) (localPullInner (I := I) (J := J) g f x)
      (localPullInner_pos (I := I) (J := J) (f := f) g hinj x)
  contMDiff := by
    apply contMDiff_continuousLinearMap_section_of_apply
      (V₂ := fun x : M => TangentSpace I x →L[ℝ] ℝ)
      (φ := fun x => localPullInner (I := I) (J := J) g f x)
    intro Y
    apply contMDiff_continuousLinearMap_section_of_apply
      (V₂ := fun _ : M => ℝ)
      (φ := fun x => localPullInner (I := I) (J := J) g f x (Y x))
    intro W
    have hY : ContMDiff I (J.prod 𝓘(ℝ, F)) ∞
        (fun x : M => TotalSpace.mk' F (E := TangentSpace J) (f x)
          (mfderiv I J f x (Y x))) :=
      (hf.contMDiff_tangentMap (le_refl _)).comp Y.contMDiff
    have hW : ContMDiff I (J.prod 𝓘(ℝ, F)) ∞
        (fun x : M => TotalSpace.mk' F (E := TangentSpace J) (f x)
          (mfderiv I J f x (W x))) :=
      (hf.contMDiff_tangentMap (le_refl _)).comp W.contMDiff
    have hg : ContMDiff I (J.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
        (fun x : M => TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
          (E := fun y : N => TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ)
          (f x) (g.inner (f x))) := g.contMDiff.comp hf
    have ht : ContMDiff I (J.prod 𝓘(ℝ, ℝ)) ∞
        (fun x : M => TotalSpace.mk' ℝ (E := Bundle.Trivial N ℝ) (f x)
          (g.inner (f x) (mfderiv I J f x (Y x)) (mfderiv I J f x (W x)))) :=
      ContMDiff.clm_bundle_apply₂
        (E₁ := fun y : N => TangentSpace J y)
        (E₂ := fun y : N => TangentSpace J y) (E₃ := fun _ : N => ℝ)
        (b := f) (ψ := fun x => g.inner (f x))
        (v := fun x => mfderiv I J f x (Y x))
        (w := fun x => mfderiv I J f x (W x)) hg hY hW
    have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞
        (fun x : M => g.inner (f x) (mfderiv I J f x (Y x))
          (mfderiv I J f x (W x))) := by
      intro x
      have hx := ht x
      rw [contMDiffAt_totalSpace_iff] at hx
      exact hx.2
    have hp : ContMDiff I 𝓘(ℝ, ℝ) ∞
        (fun x : M => localPullInner (I := I) (J := J) g f x (Y x) (W x)) := by
      simpa only [localPullInner_apply] using hs
    intro x
    rw [contMDiffAt_section_iff]
    refine hp.contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards with y
    rfl

end Pullback

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

variable (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
  {b : M → ℝ} (hb : ContMDiff I 𝓘(ℝ, ℝ) ∞ b)
  (hunit : ∀ p, g.inner p (gradientFun (I := I) g b p) (gradientFun (I := I) g b p) = 1)
  (hH : ∀ p, hessFun (I := I) g b p = 0)

def affineZeroLevelMetric (p₀ : {q : M // b q = 0}) :
    let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
    let _ := affineZeroLevel_isManifold (I := I) g hEnorm hb hunit hH p₀
    SmoothRiemannianMetric 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1)
      {q : M // b q = 0} := by
  let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
  let _ := affineZeroLevel_isManifold (I := I) g hEnorm hb hunit hH p₀
  exact immersionPullbackMetric g (Subtype.val : {q : M // b q = 0} → M)
    (affineZeroLevel_inclusion_contMDiff (I := I) g hEnorm hb hunit hH p₀)
    (affineZeroLevel_inclusion_mfderiv_injective (I := I) g hEnorm hb hunit hH p₀)

theorem affineZeroLevelMetric_inner (p₀ : {q : M // b q = 0}) :
    let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
    let _ := affineZeroLevel_isManifold (I := I) g hEnorm hb hunit hH p₀
    ∀ (p : {q : M // b q = 0})
      (v w : TangentSpace 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) p),
      (affineZeroLevelMetric (I := I) g hEnorm hb hunit hH p₀).inner p v w =
        g.inner p.1
          (mfderiv 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) I Subtype.val p v)
          (mfderiv 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) I Subtype.val p w) := by
  let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
  let _ := affineZeroLevel_isManifold (I := I) g hEnorm hb hunit hH p₀
  exact fun p v w => localPullInner_apply g Subtype.val p v w

theorem affineZeroLevel_inclusion_orthogonal_gradient (p₀ : {q : M // b q = 0}) :
    let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
    ∀ (p : {q : M // b q = 0})
      (v : TangentSpace 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) p),
      g.inner p.1 (gradientFun (I := I) g b p.1)
        (mfderiv 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) I Subtype.val p v) = 0 := by
  let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
  change ∀ (p : {q : M // b q = 0})
    (v : TangentSpace 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) p),
    g.inner p.1 (gradientFun (I := I) g b p.1)
      (mfderiv 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) I Subtype.val p v) = 0
  intro p v
  rw [inner_gradientFun]
  exact affineZeroLevel_inclusion_mvfderiv_eq_zero (I := I) g hEnorm hb hunit hH p₀ p v

include hb hunit hH in
theorem affineGradientFlow_preserves_differential
    (p : M) (v : TangentSpace I p) (t : ℝ) :
    mvfderiv (I := I) b (affineGradientFlow (I := I) g hEnorm b p t)
      (mfderiv I I (fun x => affineGradientFlow (I := I) g hEnorm b x t) p v) =
        mvfderiv (I := I) b p v := by
  have h := mvfderiv_comp_apply p
    (hb.mdifferentiable (by simp) (affineGradientFlow (I := I) g hEnorm b p t))
    ((affineGradientFlow_slice_contMDiff (I := I) g hEnorm hb hunit hH t).mdifferentiable
      (by simp) p) v
  have heq : b ∘ (fun x => affineGradientFlow (I := I) g hEnorm b x t) =
      fun x => b x + t :=
    funext (fun x => affineFunction_flow_eq_add (I := I) g hEnorm hb hunit hH x t)
  rw [heq, mvfderiv_fun_add (hb.mdifferentiable (by simp) p) mdifferentiableAt_const,
    mvfderiv_const, add_zero] at h
  exact h.symm

theorem affineZeroLevel_flow_orthogonal_gradient (p₀ : {q : M // b q = 0}) :
    let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
    ∀ (p : {q : M // b q = 0})
      (v : TangentSpace 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) p) (t : ℝ),
      g.inner (affineGradientFlow (I := I) g hEnorm b p.1 t)
        (gradientFun (I := I) g b (affineGradientFlow (I := I) g hEnorm b p.1 t))
        (mfderiv I I (fun x => affineGradientFlow (I := I) g hEnorm b x t) p.1
          (mfderiv 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) I Subtype.val p v)) = 0 := by
  let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
  change ∀ (p : {q : M // b q = 0})
    (v : TangentSpace 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) p) (t : ℝ),
    g.inner (affineGradientFlow (I := I) g hEnorm b p.1 t)
      (gradientFun (I := I) g b (affineGradientFlow (I := I) g hEnorm b p.1 t))
      (mfderiv I I (fun x => affineGradientFlow (I := I) g hEnorm b x t) p.1
        (mfderiv 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) I Subtype.val p v)) = 0
  intro p v t
  rw [inner_gradientFun,
    affineGradientFlow_preserves_differential (I := I) g hEnorm hb hunit hH]
  exact affineZeroLevel_inclusion_mvfderiv_eq_zero (I := I) g hEnorm hb hunit hH p₀ p v

theorem affineFunctionZeroLevelDiffeomorph_mfderiv (p₀ : {q : M // b q = 0}) :
    let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
    ∀ (p : {q : M // b q = 0})
      (v : TangentSpace 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) p) (t a : ℝ),
      mfderiv (𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1).prod 𝓘(ℝ, ℝ)) I
        (affineFunctionZeroLevelDiffeomorph (I := I) g hEnorm hb hunit hH p₀) (p, t) (v, a) =
      mfderiv I I (fun x => affineGradientFlow (I := I) g hEnorm b x t) p.1
        (mfderiv 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) I Subtype.val p v) +
        a • gradientFun (I := I) g b (affineGradientFlow (I := I) g hEnorm b p.1 t) := by
  let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
  change ∀ (p : {q : M // b q = 0})
    (v : TangentSpace 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) p) (t a : ℝ),
    mfderiv (𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1).prod 𝓘(ℝ, ℝ)) I
      (affineFunctionZeroLevelDiffeomorph (I := I) g hEnorm hb hunit hH p₀) (p, t) (v, a) =
    mfderiv I I (fun x => affineGradientFlow (I := I) g hEnorm b x t) p.1
      (mfderiv 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) I Subtype.val p v) +
      a • gradientFun (I := I) g b (affineGradientFlow (I := I) g hEnorm b p.1 t)
  intro p v t a
  let Φ := affineFunctionZeroLevelDiffeomorph (I := I) g hEnorm hb hunit hH p₀
  have h := mfderiv_prod_eq_add_apply
    (I := 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1)) (I' := 𝓘(ℝ, ℝ)) (I'' := I)
    (Φ.contMDiff.mdifferentiable (by simp) (p, t))
    (v := (v, a))
  have hs := mfderiv_comp_apply p
    ((affineGradientFlow_slice_contMDiff (I := I) g hEnorm hb hunit hH t).mdifferentiable
      (by simp) p.1)
    ((affineZeroLevel_inclusion_contMDiff (I := I) g hEnorm hb hunit hH p₀).mdifferentiable
      (by simp) p) v
  have ht : mfderiv 𝓘(ℝ, ℝ) I (affineGradientFlow (I := I) g hEnorm b p.1) t a =
      a • gradientFun (I := I) g b (affineGradientFlow (I := I) g hEnorm b p.1 t) := by
    rw [(affineGradientFlow_isMIntegralCurve (I := I) g hEnorm hb hunit hH p.1 t).mfderiv]
    rfl
  exact h.trans (congrArg₂ (fun u w => u + w) hs ht)

theorem affineFunctionZeroLevelDiffeomorph_preserves_product_metric
    (p₀ : {q : M // b q = 0}) :
    let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
    let _ := affineZeroLevel_isManifold (I := I) g hEnorm hb hunit hH p₀
    ∀ (p : {q : M // b q = 0})
      (v w : TangentSpace 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) p) (t a c : ℝ),
      g.inner (affineFunctionZeroLevelDiffeomorph (I := I) g hEnorm hb hunit hH p₀ (p, t))
        (mfderiv (𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1).prod 𝓘(ℝ, ℝ)) I
          (affineFunctionZeroLevelDiffeomorph (I := I) g hEnorm hb hunit hH p₀) (p, t) (v, a))
        (mfderiv (𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1).prod 𝓘(ℝ, ℝ)) I
          (affineFunctionZeroLevelDiffeomorph (I := I) g hEnorm hb hunit hH p₀) (p, t) (w, c)) =
        (affineZeroLevelMetric (I := I) g hEnorm hb hunit hH p₀).inner p v w + a * c := by
  let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
  let _ := affineZeroLevel_isManifold (I := I) g hEnorm hb hunit hH p₀
  change ∀ (p : {q : M // b q = 0})
    (v w : TangentSpace 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) p) (t a c : ℝ),
    g.inner (affineFunctionZeroLevelDiffeomorph (I := I) g hEnorm hb hunit hH p₀ (p, t))
      (mfderiv (𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1).prod 𝓘(ℝ, ℝ)) I
        (affineFunctionZeroLevelDiffeomorph (I := I) g hEnorm hb hunit hH p₀) (p, t) (v, a))
      (mfderiv (𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1).prod 𝓘(ℝ, ℝ)) I
        (affineFunctionZeroLevelDiffeomorph (I := I) g hEnorm hb hunit hH p₀) (p, t) (w, c)) =
      (affineZeroLevelMetric (I := I) g hEnorm hb hunit hH p₀).inner p v w + a * c
  intro p v w t a c
  erw [affineFunctionZeroLevelDiffeomorph_mfderiv (I := I) g hEnorm hb hunit hH p₀ p v t a,
    affineFunctionZeroLevelDiffeomorph_mfderiv (I := I) g hEnorm hb hunit hH p₀ p w t c]
  let q := affineGradientFlow (I := I) g hEnorm b p.1 t
  let V : TangentSpace I q := mfderiv I I
    (fun x => affineGradientFlow (I := I) g hEnorm b x t) p.1
    (mfderiv 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) I Subtype.val p v)
  let W : TangentSpace I q := mfderiv I I
    (fun x => affineGradientFlow (I := I) g hEnorm b x t) p.1
    (mfderiv 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) I Subtype.val p w)
  let n : TangentSpace I q := gradientFun (I := I) g b q
  have hnV : g.inner q n V = 0 :=
    affineZeroLevel_flow_orthogonal_gradient (I := I) g hEnorm hb hunit hH p₀ p v t
  have hnW : g.inner q n W = 0 :=
    affineZeroLevel_flow_orthogonal_gradient (I := I) g hEnorm hb hunit hH p₀ p w t
  have hVn : g.inner q V n = 0 := (g.symm q V n).trans hnV
  have hnn : g.inner q n n = 1 := hunit q
  have hVW : g.inner q V W =
      (affineZeroLevelMetric (I := I) g hEnorm hb hunit hH p₀).inner p v w :=
    (affineGradientFlow_preserves_metric (I := I) g hEnorm hb hunit hH p.1 _ _ t).trans
      (affineZeroLevelMetric_inner (I := I) g hEnorm hb hunit hH p₀ p v w).symm
  change g.inner q (V + a • n) (W + c • n) = _
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
    hVn, hnW, hnn, hVW, mul_zero, mul_one, zero_add, add_zero]
  ring

end DifferentialGeometry.Geometry.Comparison.Splitting

end
