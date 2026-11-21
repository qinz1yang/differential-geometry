module

public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.Normed.Group.Constructions
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open _root_.Bundle Set
open scoped ContDiff _root_.Manifold _root_.Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle
open MeasureTheory

universe u uE uH

section NormCharacterization

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[instance_reducible]
noncomputable def innerProductSpaceOfInnerProductSpaceable (h : InnerProductSpaceable E) :
    InnerProductSpace ℝ E :=
  InnerProductSpace.ofNorm ℝ fun x y : E => h.parallelogram_identity x y

end NormCharacterization

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
variable {D : RealTimeInterval}

private local instance w536ReducedVolumeMeasurableSpaceE : MeasurableSpace E := borel E
private local instance w536ReducedVolumeBorelSpaceE : BorelSpace E := ⟨rfl⟩
private local instance w536ReducedVolumeMeasurableSpaceM : MeasurableSpace M := borel M
private local instance w536ReducedVolumeBorelSpaceM : BorelSpace M := ⟨rfl⟩

noncomputable local instance w536ReducedVolumeInnerProductSpace [h : InnerProductSpaceable E] :
    InnerProductSpace ℝ E :=
  innerProductSpaceOfInnerProductSpaceable h

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem lReducedJacobian_anti_of_innerProductSpaceable [h : InnerProductSpaceable E]
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S) (T : ℝ) (x : M)
    {Z : TangentSpace I x} {tau₁ tau₂ : ℝ} (htau₁ : 0 < tau₁) (h12 : tau₁ ≤ tau₂)
    (hZ : Z ∈ lInjDomain (E := E) (I := I) S T x tau₂) :
    lReducedJacobian S T x Z tau₂ ≤ lReducedJacobian S T x Z tau₁ :=
  lReducedJacobian_anti S hS T x htau₁ h12 hZ

section Connected

variable [ConnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem redVolume_lint_of_innerProductSpaceable [h : InnerProductSpaceable E]
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S) (T : ℝ) (x : M)
    (tau : ℝ) (htau : 0 < tau) (hslab : Set.Icc (T - tau) T ⊆ D.regular) :
    redVolume S T x tau =
      ∫⁻ Z in lInjDomain S T x tau,
        ENNReal.ofReal (lReducedJacobian S T x Z tau * lSourceDensity S T x)
        ∂modelHaar (E := E) :=
  redVolume_lint S hS T x tau htau hslab

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem redVolume_anti_of_innerProductSpaceable [h : InnerProductSpaceable E]
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S) (T : ℝ) (x : M)
    {tau₁ tau₂ : ℝ} (htau₁ : 0 < tau₁) (h12 : tau₁ ≤ tau₂)
    (hslab : Set.Icc (T - tau₂) T ⊆ D.regular) :
    redVolume S T x tau₂ ≤ redVolume S T x tau₁ :=
  redVolume_anti S hS T x htau₁ h12 hslab

end Connected

end DifferentialGeometry.RicciFlow.Perelman
