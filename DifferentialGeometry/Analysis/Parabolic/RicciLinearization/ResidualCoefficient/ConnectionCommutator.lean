import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ConnectionDifference.Coefficients
import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.CoefficientFields
import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.CorrectionFields.PointwiseBounds
import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.Curvature.DecompositionMonomialBounds
import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath.CurvatureJetBounds
import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.PathLinearization
import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.Kernel.L2JetBound
import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.Kernel.OrderZero.Bound
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.Defs
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Algebra.InputSlotSymmetrization
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.SecondGradient
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Product.JetIntegral
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ConnectionBicontraction
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.RiemannFixedFrameBicontraction
import DifferentialGeometry.Geometry.Metric.DeTurck.ConnectionDifference.Identities
import DifferentialGeometry.Geometry.Curvature.OrthonormalFrameTrace

open DifferentialGeometry.Geometry.Connection.Realization
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle MeasureTheory
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.RicciFlow.DeTurck.RicciLinearization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

def connectionDifferenceIteratedCommKernelBilin (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (p q : TangentSpace I x) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  haveI : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  LinearMap.toContinuousLinearMap
    { toFun := fun v0 =>
        g₁.inner x (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ x
            (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ x q p) v0)
          - g₁.inner x (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ x
              (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ x q v0) p)
      map_add' := fun v0 v0' => by
        simp only [map_add, add_apply]
        abel
      map_smul' := fun c v0 => by
        rw [RingHom.id_apply]
        simp only [map_smul, smul_apply]
        rw [smul_sub] }

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [T2Space M] [SigmaCompactSpace M] in
@[simp] lemma connectionDifferenceIteratedCommutatorKernel_apply (g₀ g₁ : SmoothRiemannianMetric I M)
    (x : M) (p q v0 v1 : TangentSpace I x) :
    connectionDifferenceIteratedCommKernelBilin (I := I) g₀ g₁ x p q v0 v1 =
      g₁.inner x (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ x
          (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ x q p) v0) v1
        - g₁.inner x (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ x
            (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ x q v0) p) v1 := by
  rw [connectionDifferenceIteratedCommKernelBilin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, sub_apply]

def connectionDifferenceIteratedCommutatorKernelAtVectors (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (v0 v1 : TangentSpace I x) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  haveI : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  LinearMap.toContinuousLinearMap
    { toFun := fun p =>
        haveI : FiniteDimensional ℝ (TangentSpace I x) :=
          inferInstanceAs (FiniteDimensional ℝ E)
        LinearMap.toContinuousLinearMap
          { toFun := fun q => connectionDifferenceIteratedCommKernelBilin (I := I) g₀ g₁ x p q v0 v1
            map_add' := fun q q' => by
              rw [connectionDifferenceIteratedCommutatorKernel_apply, connectionDifferenceIteratedCommutatorKernel_apply,
                connectionDifferenceIteratedCommutatorKernel_apply]
              simp only [map_add, add_apply]
              ring
            map_smul' := fun c q => by
              rw [RingHom.id_apply, connectionDifferenceIteratedCommutatorKernel_apply,
                connectionDifferenceIteratedCommutatorKernel_apply]
              simp only [map_smul, smul_apply, smul_eq_mul]
              ring }
      map_add' := fun p p' => by
        apply ContinuousLinearMap.ext
        intro q
        simp only [add_apply, LinearMap.coe_toContinuousLinearMap']
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [connectionDifferenceIteratedCommutatorKernel_apply, connectionDifferenceIteratedCommutatorKernel_apply,
          connectionDifferenceIteratedCommutatorKernel_apply]
        simp only [map_add, add_apply]
        ring
      map_smul' := fun c p => by
        rw [RingHom.id_apply]
        apply ContinuousLinearMap.ext
        intro q
        simp only [smul_apply, LinearMap.coe_toContinuousLinearMap']
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [connectionDifferenceIteratedCommutatorKernel_apply, connectionDifferenceIteratedCommutatorKernel_apply]
        simp only [map_smul, smul_apply, smul_eq_mul]
        ring }

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [T2Space M] [SigmaCompactSpace M] in
@[simp] lemma connectionDifferenceIteratedCommutatorKernelAtVectors_apply (g₀ g₁ : SmoothRiemannianMetric I M)
    (x : M) (v0 v1 p q : TangentSpace I x) :
    connectionDifferenceIteratedCommutatorKernelAtVectors (I := I) g₀ g₁ x v0 v1 p q =
      connectionDifferenceIteratedCommKernelBilin (I := I) g₀ g₁ x p q v0 v1 := by
  rw [connectionDifferenceIteratedCommutatorKernelAtVectors, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]

def connectionDifferenceIteratedCommutatorSummandAtFiber (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (p q : TangentSpace I x) :
    Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x :=
  haveI : FiniteDimensional ℝ (Tensor0SSpace 2 I x) := inferInstance
  LinearMap.toContinuousLinearMap
    { toFun := fun D =>
        (Tensor0SSpace.toModel D ![(p : E), (q : E)]) •
          Tensor0SSpace.ofModel (I := I) (x := x)
            (DifferentialGeometry.Tensor.Multilinear.biForm₂ToModel E (connectionDifferenceIteratedCommKernelBilin (I := I) g₀ g₁ x p q))
      map_add' := fun D D' => by
        rw [Tensor0SSpace.toModel_add, add_apply, add_smul]
      map_smul' := fun c D => by
        rw [Tensor0SSpace.toModel_smul, smul_apply, smul_eq_mul,
          RingHom.id_apply, mul_smul] }

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [T2Space M] [SigmaCompactSpace M] in
@[simp] lemma connectionDifferenceIteratedCommutatorSummandAtFiber_toModel (g₀ g₁ : SmoothRiemannianMetric I M)
    (x : M) (p q : TangentSpace I x) (D : Tensor0SSpace 2 I x) (v : Fin 2 → E) :
    Tensor0SSpace.toModel (connectionDifferenceIteratedCommutatorSummandAtFiber (I := I) g₀ g₁ x p q D) v =
      (Tensor0SSpace.toModel D ![(p : E), (q : E)]) *
        connectionDifferenceIteratedCommKernelBilin (I := I) g₀ g₁ x p q (v 0) (v 1) := by
  with_unfolding_all
    rw [connectionDifferenceIteratedCommutatorSummandAtFiber, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, Tensor0SSpace.toModel_smul, smul_apply,
      Tensor0SSpace.toModel_ofModel, smul_eq_mul]
    rfl

def connectionDifferenceIteratedCommutatorBicontractionFixedFrame (g₀ g₁ : SmoothRiemannianMetric I M)
    (B : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b) (x : M) :
    Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x :=
  ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
    connectionDifferenceIteratedCommutatorSummandAtFiber (I := I) g₀ g₁ x (B a x) (B b x)

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [T2Space M] [SigmaCompactSpace M] in
lemma connectionDifferenceIteratedCommutatorBicontractionFixedFrame_toModel (g₀ g₁ : SmoothRiemannianMetric I M)
    (B : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b) (x : M)
    (D : Tensor0SSpace 2 I x) (v : Fin 2 → E) :
    Tensor0SSpace.toModel
        (connectionDifferenceIteratedCommutatorBicontractionFixedFrame (I := I) g₀ g₁ B x D) v =
      ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        (Tensor0SSpace.toModel D ![(B a x : E), (B b x : E)]) *
          connectionDifferenceIteratedCommKernelBilin (I := I) g₀ g₁ x (B a x) (B b x) (v 0) (v 1) := by
  classical
  rw [connectionDifferenceIteratedCommutatorBicontractionFixedFrame, sum_apply,
    ← Tensor0SSpace.toModelL_apply, map_sum, sum_apply]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [sum_apply, Tensor0SSpace.toModelL_apply,
    ← Tensor0SSpace.toModelL_apply, map_sum, sum_apply]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Tensor0SSpace.toModelL_apply, connectionDifferenceIteratedCommutatorSummandAtFiber_toModel]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem connectionDifferenceIteratedCommutatorKernel_homSection_contMDiff
    (g₀ g₁ : SmoothRiemannianMetric I M)
    {p q : Π b : M, TangentSpace I b}
    (hp : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% p))
    (hq : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% q)) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun b : M => TangentSpace I b →L[ℝ] TangentSpace I b →L[ℝ] ℝ) x
        (connectionDifferenceIteratedCommKernelBilin (I := I) g₀ g₁ x (p x) (q x))) := by
  classical
  apply contMDiff_continuousLinearMap_section_of_apply
    (V₂ := fun x : M => TangentSpace I x →L[ℝ] ℝ)
    (φ := fun x : M => connectionDifferenceIteratedCommKernelBilin (I := I) g₀ g₁ x (p x) (q x))
  intro V0
  apply contMDiff_continuousLinearMap_section_of_apply
    (V₂ := fun _ : M => ℝ)
    (φ := fun x : M => connectionDifferenceIteratedCommKernelBilin (I := I) g₀ g₁ x (p x) (q x) (V0 x))
  intro W
  have hAqp : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (T% (fun b : M => RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ b (q b) (p b))) :=
    RicciFlow.DeTurck.connectionDifference_contMDiff (I := I) g₁ g₀ hq hp
  have hAAqpV : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (T% (fun b : M => RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ b
        (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ b (q b) (p b)) (V0 b))) :=
    RicciFlow.DeTurck.connectionDifference_contMDiff (I := I) g₁ g₀ hAqp V0.contMDiff
  have hAqV : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (T% (fun b : M => RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ b (q b) (V0 b))) :=
    RicciFlow.DeTurck.connectionDifference_contMDiff (I := I) g₁ g₀ hq V0.contMDiff
  have hAAqVp : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (T% (fun b : M => RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ b
        (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ b (q b) (V0 b)) (p b))) :=
    RicciFlow.DeTurck.connectionDifference_contMDiff (I := I) g₁ g₀ hAqV hp
  have hs1 : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x : M => g₁.inner x (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ x
        (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ x (q x) (p x)) (V0 x)) (W x)) :=
    contMDiff_g_inner_of_smooth_sections (I := I) g₁
      ⟨fun b => RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ b
        (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ b (q b) (p b)) (V0 b), hAAqpV⟩
      ⟨fun b => W b, W.contMDiff⟩
  have hs2 : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x : M => g₁.inner x (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ x
        (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ x (q x) (V0 x)) (p x)) (W x)) :=
    contMDiff_g_inner_of_smooth_sections (I := I) g₁
      ⟨fun b => RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ b
        (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ b (q b) (V0 b)) (p b), hAAqVp⟩
      ⟨fun b => W b, W.contMDiff⟩
  have h_scalar : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x : M => g₁.inner x (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ x
          (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ x (q x) (p x)) (V0 x)) (W x)
        - g₁.inner x (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ x
            (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ x (q x) (V0 x)) (p x)) (W x)) :=
    hs1.sub hs2
  intro x
  rw [contMDiffAt_section]
  refine (h_scalar.contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards with y
  change connectionDifferenceIteratedCommKernelBilin (I := I) g₀ g₁ y (p y) (q y) (V0 y) (W y) =
    (trivializationAt ℝ (Bundle.Trivial M ℝ) x ⟨y, _⟩).2
  rw [connectionDifferenceIteratedCommutatorKernel_apply]
  rfl

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem connectionDifferenceIteratedCommutatorBicontractionFixedFrame_apply_section_contMDiff
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (B : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b)
    (hB : ∀ i, ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (B i)))
    (Y : Cₛ^∞⟮I; Tensor0SModel 2 ℝ E, fun x : M => Tensor0SSpace 2 I x⟯) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) x
        (connectionDifferenceIteratedCommutatorBicontractionFixedFrame (I := I) g₀ g₁ B x (Y x))) := by
  classical
  have hsummand : ∀ a b : Fin (Module.finrank ℝ E),
      ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
        (fun x : M => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
          (E := fun z : M => Tensor0SSpace 2 I z) x
          (connectionDifferenceIteratedCommutatorSummandAtFiber (I := I) g₀ g₁ x (B a x) (B b x) (Y x))) := by
    intro a b
    have hscalar : ContMDiff I 𝓘(ℝ, ℝ) ∞
        (fun x : M => Tensor0SSpace.toModel (Y x) ![(B a x : E), (B b x : E)]) := by
      have h := TensorMultilinear.contMDiff_section_apply (n := 2)
        (fun b' => Y b') Y.contMDiff
        (![fun z => B a z, fun z => B b z])
        (by
          intro i
          fin_cases i
          · exact hB a
          · exact hB b)
      refine h.congr ?_
      intro x
      congr 1
      funext i
      fin_cases i <;> rfl
    have hbilin := contMDiff_bilinSection_of_homSection (I := I)
      (fun x => connectionDifferenceIteratedCommKernelBilin (I := I) g₀ g₁ x (B a x) (B b x))
      (connectionDifferenceIteratedCommutatorKernel_homSection_contMDiff (I := I) g₀ g₁ (hB a) (hB b))
    have hsmul := ContMDiff.smul_section (f := fun x : M =>
        Tensor0SSpace.toModel (Y x) ![(B a x : E), (B b x : E)]) hscalar hbilin
    refine hsmul.congr ?_
    intro x
    rfl
  have hsum : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) x
        (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          connectionDifferenceIteratedCommutatorSummandAtFiber (I := I) g₀ g₁ x (B a x) (B b x) (Y x))) :=
    ContMDiff.sum_section (s := Finset.univ)
      (fun a _ => ContMDiff.sum_section (s := Finset.univ) (fun b _ => hsummand a b))
  refine hsum.congr ?_
  intro x
  refine congrArg (TotalSpace.mk' (Tensor0SModel 2 ℝ E)
    (E := fun z : M => Tensor0SSpace 2 I z) x) ?_
  simp only [connectionDifferenceIteratedCommutatorBicontractionFixedFrame, sum_apply]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem connectionDifferenceIteratedCommutatorBicontractionFixedFrame_contMDiff (g₀ g₁ : SmoothRiemannianMetric I M)
    (B : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b)
    (hB : ∀ i, ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (B i))) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 2 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel 2 2 ℝ E)
        (E := fun z : M => TensorRSSpace 2 2 I z) x
        (TensorRSSpace.ofCLM
          (connectionDifferenceIteratedCommutatorBicontractionFixedFrame (I := I) g₀ g₁ B x))) := by
  classical
  apply contMDiff_clm_section_of_pointwise (I := I)
    (F₁ := Tensor0SModel 2 ℝ E) (V₁ := fun z : M => Tensor0SSpace 2 I z)
    (F₂ := Tensor0SModel 2 ℝ E) (V₂ := fun z : M => Tensor0SSpace 2 I z)
    (φ := fun x : M => connectionDifferenceIteratedCommutatorBicontractionFixedFrame (I := I) g₀ g₁ B x)
  intro Y
  exact connectionDifferenceIteratedCommutatorBicontractionFixedFrame_apply_section_contMDiff
    (I := I) g₀ g₁ B hB Y

def connectionDifferenceIteratedCommutatorBicontraction (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x :=
  connectionDifferenceIteratedCommutatorBicontractionFixedFrame (I := I) g₀ g₁ (smoothOrthoFrame (I := I) g₁ x) x

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [T2Space M] [SigmaCompactSpace M] in
lemma connectionDifferenceIteratedCommutatorBicontraction_toModel (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SSpace 2 I x) (v : Fin 2 → E) :
    Tensor0SSpace.toModel (connectionDifferenceIteratedCommutatorBicontraction (I := I) g₀ g₁ x D) v =
      ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        (Tensor0SSpace.toModel D
          ![(smoothOrthoFrame (I := I) g₁ x a x : E),
            (smoothOrthoFrame (I := I) g₁ x b x : E)]) *
          connectionDifferenceIteratedCommKernelBilin (I := I) g₀ g₁ x
            (smoothOrthoFrame (I := I) g₁ x a x) (smoothOrthoFrame (I := I) g₁ x b x)
            (v 0) (v 1) := by
  rw [connectionDifferenceIteratedCommutatorBicontraction, connectionDifferenceIteratedCommutatorBicontractionFixedFrame_toModel]

omit [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] in
omit [T2Space M] [SigmaCompactSpace M] in
theorem connectionDifferenceIteratedCommutatorBicontraction_eq_fixedFrame_on_neighborhood
    (g₀ g₁ : SmoothRiemannianMetric I M) (x₀ : M)
    {y : M} (hy : y ∈ smoothOrthoFrameNeighborhood (I := I) (M := M) x₀) :
    connectionDifferenceIteratedCommutatorBicontraction (I := I) g₀ g₁ y =
      connectionDifferenceIteratedCommutatorBicontractionFixedFrame (I := I) g₀ g₁
        (smoothOrthoFrame (I := I) g₁ x₀) y := by
  classical
  apply ContinuousLinearMap.ext
  intro D
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro v
  rw [connectionDifferenceIteratedCommutatorBicontraction, connectionDifferenceIteratedCommutatorBicontractionFixedFrame_toModel,
    connectionDifferenceIteratedCommutatorBicontractionFixedFrame_toModel]
  let _ : IsManifold I 1 M :=
    IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
  let e := (tangentSpaceModelContinuousLinearEquiv (I := I) y).toContinuousLinearMap
  let vt : Fin 2 → TangentSpace I y := fun i =>
    (tangentSpaceModelContinuousLinearEquiv (I := I) y).symm (v i)
  let Dmodel : E →L[ℝ] E →L[ℝ] ℝ :=
    (DifferentialGeometry.Tensor.Multilinear.biForm₂ToModel E).symm (Tensor0SSpace.toModel D)
  let Dd : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    (((Dmodel.comp e).flip.comp e).flip)
  with_unfolding_all
    change (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        (Tensor0SSpace.toModel D
          ![tangentSpaceModelContinuousLinearEquiv (I := I) y
              (smoothOrthoFrame (I := I) g₁ y a y),
            tangentSpaceModelContinuousLinearEquiv (I := I) y
              (smoothOrthoFrame (I := I) g₁ y b y)]) *
          connectionDifferenceIteratedCommKernelBilin (I := I) g₀ g₁ y
            (smoothOrthoFrame (I := I) g₁ y a y) (smoothOrthoFrame (I := I) g₁ y b y)
            (vt 0) (vt 1)) =
      ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        (Tensor0SSpace.toModel D
          ![tangentSpaceModelContinuousLinearEquiv (I := I) y
              (smoothOrthoFrame (I := I) g₁ x₀ a y),
            tangentSpaceModelContinuousLinearEquiv (I := I) y
              (smoothOrthoFrame (I := I) g₁ x₀ b y)]) *
          connectionDifferenceIteratedCommKernelBilin (I := I) g₀ g₁ y
            (smoothOrthoFrame (I := I) g₁ x₀ a y) (smoothOrthoFrame (I := I) g₁ x₀ b y)
            (vt 0) (vt 1)
  have hrewrite : ∀ (Bf : Fin (Module.finrank ℝ E) → TangentSpace I y),
      ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        (Tensor0SSpace.toModel D
          ![tangentSpaceModelContinuousLinearEquiv (I := I) y (Bf a),
            tangentSpaceModelContinuousLinearEquiv (I := I) y (Bf b)]) *
          connectionDifferenceIteratedCommKernelBilin (I := I) g₀ g₁ y
            (Bf a) (Bf b) (vt 0) (vt 1) =
      ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        connectionDifferenceIteratedCommutatorKernelAtVectors (I := I) g₀ g₁ y
            (vt 0) (vt 1) (Bf a) (Bf b) *
          Dd (Bf a) (Bf b) := by
    intro Bf
    refine Finset.sum_congr rfl (fun a _ => ?_)
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [connectionDifferenceIteratedCommutatorKernelAtVectors_apply]
    dsimp only [Dd, Dmodel, e]
    rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
      DifferentialGeometry.Tensor.Multilinear.biForm₂ToModel_symm_apply]
    rw [mul_comm]
    rfl
  rw [hrewrite (fun a => smoothOrthoFrame (I := I) g₁ y a y),
    hrewrite (fun a => smoothOrthoFrame (I := I) g₁ x₀ a y)]
  exact metric_doubleOrthonormalContraction_independent (I := I) (M := M) g₁ y
    (connectionDifferenceIteratedCommutatorKernelAtVectors (I := I) g₀ g₁ y (vt 0) (vt 1)) Dd
    (fun a => smoothOrthoFrame (I := I) g₁ y a y)
    (fun a => smoothOrthoFrame (I := I) g₁ x₀ a y)
    (fun i j => smoothOrthoFrame_orthonormal_at_center (I := I) g₁ y i j)
    (fun i j => smoothOrthoFrame_orthonormal (I := I) g₁ x₀ hy i j)

omit [CompactSpace M] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem connectionDifferenceIteratedCommutatorBicontraction_contMDiff (g₀ g₁ : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 2 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel 2 2 ℝ E)
        (E := fun z : M => TensorRSSpace 2 2 I z) x
        (TensorRSSpace.ofCLM (connectionDifferenceIteratedCommutatorBicontraction (I := I) g₀ g₁ x))) := by
  classical
  intro x₀
  have h_fixed : ContMDiffAt I (I.prod 𝓘(ℝ, TensorRSModel 2 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel 2 2 ℝ E)
        (E := fun z : M => TensorRSSpace 2 2 I z) x
        (TensorRSSpace.ofCLM (connectionDifferenceIteratedCommutatorBicontractionFixedFrame (I := I) g₀ g₁
          (smoothOrthoFrame (I := I) g₁ x₀) x))) x₀ :=
    connectionDifferenceIteratedCommutatorBicontractionFixedFrame_contMDiff (I := I) g₀ g₁
      (smoothOrthoFrame (I := I) g₁ x₀)
      (fun i => smoothOrthoFrame_smooth (I := I) g₁ x₀ i) x₀
  refine h_fixed.congr_of_eventuallyEq ?_
  filter_upwards [smoothOrthoFrameNeighborhood_mem_nhds (I := I) (M := M) x₀] with y hy
  exact congrArg (TotalSpace.mk' (TensorRSModel 2 2 ℝ E)
    (E := fun z : M => TensorRSSpace 2 2 I z) y)
    (congrArg TensorRSSpace.ofCLM
      (connectionDifferenceIteratedCommutatorBicontraction_eq_fixedFrame_on_neighborhood (I := I) g₀ g₁ x₀ hy))

def ricciOrderZeroConnectionDifferenceCommutatorCoefficientField (g₀ g₁ : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 2 2 where
  toSection :=
    { toFun := fun x : M =>
        (show TensorRSSpace 2 2 I x from
          TensorRSSpace.ofCLM (connectionDifferenceIteratedCommutatorBicontraction (I := I) g₀ g₁ x))
      contMDiff_toFun := connectionDifferenceIteratedCommutatorBicontraction_contMDiff (I := I) g₀ g₁ }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
@[simp] theorem ricciOrderZeroConnectionDifferenceCommutatorCoefficientField_toSection
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    (ricciOrderZeroConnectionDifferenceCommutatorCoefficientField (I := I) (M := M) g₀ g₁).toSection x =
      (show TensorRSSpace 2 2 I x from
        TensorRSSpace.ofCLM (connectionDifferenceIteratedCommutatorBicontraction (I := I) g₀ g₁ x)) := rfl

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] in
theorem connectionDifferenceIteratedCommutatorBicontraction_self (g₀ : SmoothRiemannianMetric I M) (x : M) :
    connectionDifferenceIteratedCommutatorBicontraction (I := I) g₀ g₀ x = 0 := by
  classical
  apply ContinuousLinearMap.ext
  intro D
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro v
  rw [connectionDifferenceIteratedCommutatorBicontraction, connectionDifferenceIteratedCommutatorBicontractionFixedFrame_toModel]
  have hconn : RicciFlow.DeTurck.connectionDifference (I := I) g₀ g₀ = 0 :=
    RicciFlow.DeTurck.connectionDifference_self (I := I) g₀
  rw [show (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
      (Tensor0SSpace.toModel D
        ![(smoothOrthoFrame (I := I) g₀ x a x : E),
          (smoothOrthoFrame (I := I) g₀ x b x : E)]) *
        connectionDifferenceIteratedCommKernelBilin (I := I) g₀ g₀ x
          (smoothOrthoFrame (I := I) g₀ x a x) (smoothOrthoFrame (I := I) g₀ x b x)
          (v 0) (v 1)) = 0 from
    Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => by
      with_unfolding_all
        simp only [connectionDifferenceIteratedCommKernelBilin,
          LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
          AddHom.coe_mk, hconn, Pi.zero_apply, zero_apply, map_zero,
          sub_self]
        change D.toModel
            ![smoothOrthoFrame g₀ x a x, smoothOrthoFrame g₀ x b x] * 0 = 0
      rw [mul_zero]))]
  simp only [zero_apply, Tensor0SSpace.toModel_zero]

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem ricciOrderZeroConnectionDifferenceCommutatorCoefficientField_self (g₀ : SmoothRiemannianMetric I M) :
    ricciOrderZeroConnectionDifferenceCommutatorCoefficientField (I := I) (M := M) g₀ g₀ = 0 := by
  classical
  refine SmoothCcTensor.ext ?_
  refine ContMDiffSection.ext (fun x => ?_)
  rw [ricciOrderZeroConnectionDifferenceCommutatorCoefficientField_toSection, connectionDifferenceIteratedCommutatorBicontraction_self]
  rfl

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
