module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import DifferentialGeometry.Analysis.TimeInterval
public import DifferentialGeometry.Geometry.Bundle.TangentSpace
public import DifferentialGeometry.Topology.Manifold.Background
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.MFDerivAlongCurve
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Metric.Defs

open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open _root_.Bundle Filter MeasureTheory Set
open scoped Manifold ContDiff _root_.Topology

universe u uE uH

section Velocity

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

noncomputable def lVelocity (gamma : Real -> M) (tau : Real) :
    TangentSpace I (gamma tau) :=
  (mfderiv 𝓘(Real, Real) I gamma tau :
    Real →L[Real] TangentSpace I (gamma tau)) (1 : Real)

end Velocity

section VelocityComp

variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]

theorem lVelocity_comp_of_isLocalDiffeomorph {f : M → N} (hf : IsLocalDiffeomorph I J ∞ f)
    {γ : ℝ → M} {s : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ s) :
    lVelocity (I := J) (f ∘ γ) s = mfderiv I J f (γ s) (lVelocity (I := I) γ s) := by
  unfold lVelocity
  rw [mfderiv_comp s ((hf (γ s)).mdifferentiableAt (by simp)) hγ]
  rfl

end VelocityComp

section InnerProduct

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
private theorem continuousAt_lVelocity_lift {c : ℝ → M} {s0 : ℝ}
    (hc : ∀ᶠ s in 𝓝 s0, ContMDiffAt 𝓘(ℝ, ℝ) I ∞ c s) :
    ContinuousAt (fun s => (TotalSpace.mk' E (c s) (lVelocity (I := I) c s) :
      TangentBundle I M)) s0 := by
  have hc0 := hc.self_of_nhds
  have hsrc : ∀ᶠ s in 𝓝 s0, c s ∈ (chartAt H (c s0)).source :=
    hc0.continuousAt.preimage_mem_nhds
      ((chartAt H (c s0)).open_source.mem_nhds (mem_chart_source H (c s0)))
  let F : ℝ → E := fun s => extChartAt I (c s0) (c s)
  have hF : ContDiffAt ℝ ∞ F s0 :=
    contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_extChartAt' (I := I) (mem_chart_source H (c s0))).comp s0 hc0)
  have hdF : DifferentiableAt ℝ (fun s => fderiv ℝ F s (1 : ℝ)) s0 :=
    ((hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt
      (by simp)
  have hV : DifferentiableAt ℝ
      (chartRepAt (I := I) c (fun s => lVelocity (I := I) c s) s0) s0 := by
    refine hdF.congr_of_eventuallyEq ?_
    filter_upwards [hsrc, hc] with s hs hcs
    have hcoord :=
      DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.chartCoord_mfderiv_along_curve_eq_fderiv_of_mdifferentiableAt
        (I := I) (M := M) (hcs.mdifferentiableAt (by simp)) (c s0) hs
    have hchart : chartRepAt (I := I) c (fun s => lVelocity (I := I) c s) s0 s =
        (fderiv ℝ F s) (1 : ℝ) := by
      simpa only [F, Function.comp_def, lVelocity, chartRepAt] using hcoord
    exact hchart
  exact continuousWithinAt_univ _ _ |>.mp
    (Connection.ParallelTransport.Derivative.sectionAlongCurve_continuousWithinAt_totalSpace (I := I) c _ (mem_univ s0)
      hc0.continuousAt.continuousWithinAt hV)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem tendsto_lVelocity_lift_of_family {c : ℝ → M} {β : ℝ → M} {v δ : ℝ} (hδ : 0 < δ)
    (hβ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ β (Ioo (v - δ) (v + δ)))
    (heq : EqOn β c (Ioo (v - δ) v)) :
    Tendsto (fun s => (TotalSpace.mk' E (c s) (lVelocity (I := I) c s) : TangentBundle I M))
      (𝓝[<] v) (𝓝 (TotalSpace.mk' E (β v) (lVelocity (I := I) β v))) := by
  have hvI : v ∈ Ioo (v - δ) (v + δ) := ⟨by linarith, by linarith⟩
  have hcont := continuousAt_lVelocity_lift (I := I) (c := β) (s0 := v)
    (by
      filter_upwards [isOpen_Ioo.mem_nhds hvI] with s hs
      exact (hβ s hs).contMDiffAt (isOpen_Ioo.mem_nhds hs))
  refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show v - δ < v by linarith)] with s hs
  have hgerm : β =ᶠ[𝓝 s] c := heq.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs)
  have hvel : lVelocity (I := I) β s = lVelocity (I := I) c s := by
    simp only [lVelocity]
    rw [hgerm.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := I)]
    rfl
  change TotalSpace.mk' E (β s) (lVelocity (I := I) β s) =
    TotalSpace.mk' E (c s) (lVelocity (I := I) c s)
  rw [hvel, heq hs]

end InnerProduct

section Scaling

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [IsManifold I ∞ M] in
theorem lVelocity_comp_mul_of_mdifferentiableAt
    (alpha : ℝ → M) (c s : ℝ)
    (halpha : MDifferentiableAt 𝓘(ℝ, ℝ) I alpha (c * s)) :
    lVelocity (I := I) (fun r => alpha (c * r)) s =
      c • lVelocity (I := I) alpha (c * s) := by
  let A : TangentSpace 𝓘(ℝ, ℝ) s →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) (c * s) :=
    modelLinearMapToTangent
      (x := s) (y := c * s) (A := c • ContinuousLinearMap.id ℝ ℝ)
  have hscale : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (fun r : ℝ => c * r) s A :=
    DifferentialGeometry.Geometry.Bundle.HasFDerivAt.hasMFDerivAt_model ((hasFDerivAt_id s).const_mul c)
  have hcomp := halpha.hasMFDerivAt.comp s hscale
  have hmodel := congrArg tangentLinearMapToModel hcomp.mfderiv
  rw [tangentLinearMapToModel_comp] at hmodel
  have hA : tangentLinearMapToModel A = c • ContinuousLinearMap.id ℝ ℝ :=
    tangentLinearMapToModel_modelLinearMapToTangent
  rw [hA] at hmodel
  have happ := congrArg (fun L : ℝ →L[ℝ] E => L 1) hmodel
  apply (tangentSpaceModelContinuousLinearEquiv (I := I) (alpha (c * s))).injective
  simpa only [lVelocity, tangentLinearMapToModel_apply,
    tangentSpaceModelContinuousLinearEquiv_apply,
    tangentSpaceModelContinuousLinearEquiv_symm_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    Function.comp_def, smul_apply, id_eq, map_smul] using happ

end Scaling

section Affine

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E] [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace Real P]

omit [FiniteDimensional Real E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
theorem lVelocity_affine_eq_mfderiv {β : P × ℝ → M} {V : Set P} {K : Set ℝ} (hV : IsOpen V)
    (hK : IsOpen K) (hβ : ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) I ∞ β (V ×ˢ K)) {Z₀ : P}
    (hZ₀ : Z₀ ∈ V) (B : P) {r : ℝ} (hr : r ∈ K) :
    (lVelocity (I := I) (fun u : ℝ => β (Z₀ + u • B, r)) 0 : E) =
      mfderiv 𝓘(ℝ, P) I (fun Z => β (Z, r)) Z₀ B := by
  have hβr : MDifferentiableAt 𝓘(ℝ, P) I (fun Z => β (Z, r)) Z₀ :=
    (((hβ (Z₀, r) ⟨hZ₀, hr⟩).contMDiffAt ((hV.prod hK).mem_nhds ⟨hZ₀, hr⟩)).comp Z₀
      (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)
  have hline : HasDerivAt (fun u : ℝ => Z₀ + u • B) ((1 : ℝ) • B) 0 :=
    ((hasDerivAt_id (0 : ℝ)).smul_const B).const_add Z₀
  have hlineM : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, P) (fun u : ℝ => Z₀ + u • B) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((1 : ℝ) • B)) :=
    hasMFDerivAt_iff_hasFDerivAt.2 hline.hasFDerivAt
  have h0 : (fun u : ℝ => Z₀ + u • B) 0 = Z₀ := by simp
  have hcomp := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, P)) (I'' := I) (x := 0)
    hβr hlineM.mdifferentiableAt h0 (1 : ℝ)
  rw [hlineM.mfderiv] at hcomp
  refine hcomp.trans ?_
  congr 1
  change ((1 : ℝ →L[ℝ] ℝ).smulRight ((1 : ℝ) • B) : ℝ →L[ℝ] P) 1 = B
  simp

end Affine

end DifferentialGeometry.Geometry.Metric.Defs

namespace DifferentialGeometry.Geometry.Metric

open Set Function Filter Manifold _root_.Bundle
open scoped _root_.Topology Manifold ContDiff
open DifferentialGeometry.Topology.Manifold.Background

theorem lVelocity_eq_of_eventuallyEq {N : Type*} [TopologicalSpace N]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N] {γ δ : ℝ → N} {t : ℝ} (h : γ =ᶠ[𝓝 t] δ) :
    (Defs.lVelocity (I := ThreeModel) γ t : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) = Defs.lVelocity (I := ThreeModel) δ t := by
  have hmf := Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := ThreeModel) h
  with_unfolding_all exact congrArg (fun L => L (1 : ℝ)) hmf

end DifferentialGeometry.Geometry.Metric
