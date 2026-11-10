module

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative

public import DifferentialGeometry.Geometry.Operator.RicciEndomorphismDerivative
public import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.RicciTrace.Basic

@[expose] public section

open Bundle Manifold
open scoped ContDiff

local instance DifferentialGeometry.Geometry.Curvature.RoughLaplacian.RicciTrace.CovariantDerivative.leviCivitaConnection_isContMDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [BoundarylessManifold I M]
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) :
    CovariantDerivative.ContMDiffCovariantDerivative
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g) ∞ :=
  DifferentialGeometry.Geometry.Connection.LeviCivita_isContMDiff (I := I) g

open DifferentialGeometry.Geometry.Connection.Realization
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold Set FiberBundle NormedSpace Filter CovariantDerivative
open scoped Manifold Topology ContDiff BigOperators
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor0SNabla

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.TensorMultilinear
open DifferentialGeometry.TensorRSNabla

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

local instance instTopologicalSpaceCovariantDerivative : TopologicalSpace (TotalSpace E (TangentSpace I : M → Type _)) := inferInstance
local instance instModuleCovariantDerivative : Module ℝ E := inferInstance
local instance instAddCommMonoidCovariantDerivative : AddCommMonoid E := inferInstance
local instance instAddCommGroupCovariantDerivative : AddCommGroup E := inferInstance
local instance instSeminormedAddCommGroupCovariantDerivative : SeminormedAddCommGroup E := inferInstance
local instance instNormedSpaceCovariantDerivative : NormedSpace ℝ E := inferInstance

local instance instTopologicalSpaceCovariantDerivativeFib (x : M) : TopologicalSpace (TangentSpace I x) := inferInstance
local instance instAddCommGroupCovariantDerivativeFib (x : M) : AddCommGroup (TangentSpace I x) := instAddCommGroupTangentSpace I x
local instance instNormedAddCommGroupCovariantDerivative (x : M) : NormedAddCommGroup (TangentSpace I x) := tangentSpaceNormedAddCommGroup x
local instance instModuleCovariantDerivativeFib (x : M) : Module ℝ (TangentSpace I x) := instModuleTangentSpace I x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) := tangentSpaceNormedSpace x
local instance instTopologicalSpaceCovariantDerivative2 (s : ℕ) (x : M) : TopologicalSpace (Tensor0SSpace s I x) :=
  tensor0SSpaceTopologicalSpace s x
local instance instAddCommGroupCovariantDerivative2 (s : ℕ) (x : M) : AddCommGroup (Tensor0SSpace s I x) :=
  tensor0SSpaceAddCommGroup s x
local instance instNormedAddCommGroupCovariantDerivative2 (s : ℕ) (x : M) : NormedAddCommGroup (Tensor0SSpace s I x) :=
  tensor0SSpaceNormedAddCommGroup s x
local instance instModuleCovariantDerivative2 (s : ℕ) (x : M) : Module ℝ (Tensor0SSpace s I x) :=
  tensor0SSpaceModule s x
private local instance (s : ℕ) (x : M) : NormedSpace ℝ (Tensor0SSpace s I x) :=
  tensor0SSpaceNormedSpace s x
private local instance (s : ℕ) : NormedAddCommGroup (Tensor0SModel s ℝ E) := inferInstance
private local instance (s : ℕ) : NormedSpace ℝ (Tensor0SModel s ℝ E) := inferInstance

omit [CompactSpace M] in
omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem nablaRicci_contMDiff
    (g : SmoothRiemannianMetric I M)
    (X V W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun b : M => nablaRicci (I := I) g (fun c => X c) (fun c => V c) (fun c => W c) b) := by
  classical
  have hfun : (fun b : M => nablaRicci (I := I) g (fun c => X c) (fun c => V c) (fun c => W c) b) =
      (fun b : M =>
        mvfderiv (I := I) (fun c => ricciTensor (I := I) g c (V c) (W c)) b (X b)
        - ricciTensor (I := I) g b ((leviCivitaConnection (I := I) g).toFun (fun c => V c) b (X b)) (W b)
        - ricciTensor (I := I) g b (V b)
          ((leviCivitaConnection (I := I) g).toFun (fun c => W c) b (X b))) := by
    funext b; rw [nablaRicci_def]
    simp only [LeviCivita_eq_leviCivitaConnection]
  rw [hfun]
  have hricVW : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun c : M => ricciTensor (I := I) g c (V c) (W c)) :=
    ricciTensor_pairing_contMDiff (I := I) g V.contMDiff W.contMDiff
  have hterm1 : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun b : M => mvfderiv (I := I) (fun c => ricciTensor (I := I) g c (V c) (W c)) b (X b)) :=
    mvfderivApply_contMDiff (I := I) hricVW X.contMDiff
  have hcovV : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (T% (covApply (leviCivitaConnection (I := I) g) (fun c => X c) (fun c => V c))) := by
    have hZ : ContMDiff I (I.prod 𝓘(ℝ, E)) ((∞ : WithTop ℕ∞) + 1) (T% (fun c => V c)) := by
      rw [show ((∞ : WithTop ℕ∞) + 1) = ∞ from rfl]; exact V.contMDiff
    exact contMDiffOn_univ.mp (covApply_contMDiffOn (I := I) (cov := leviCivitaConnection (I := I) g)
      (X := fun c => X c) (Z := fun c => V c) X.contMDiff hZ)
  have hcovW : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (T% (covApply (leviCivitaConnection (I := I) g) (fun c => X c) (fun c => W c))) := by
    have hZ : ContMDiff I (I.prod 𝓘(ℝ, E)) ((∞ : WithTop ℕ∞) + 1) (T% (fun c => W c)) := by
      rw [show ((∞ : WithTop ℕ∞) + 1) = ∞ from rfl]; exact W.contMDiff
    exact contMDiffOn_univ.mp (covApply_contMDiffOn (I := I) (cov := leviCivitaConnection (I := I) g)
      (X := fun c => X c) (Z := fun c => W c) X.contMDiff hZ)
  have hterm2 : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun b : M => ricciTensor (I := I) g b
        ((leviCivitaConnection (I := I) g).toFun (fun c => V c) b (X b)) (W b)) :=
    ricciTensor_pairing_contMDiff (I := I) g hcovV W.contMDiff
  have hterm3 : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun b : M => ricciTensor (I := I) g b (V b)
        ((leviCivitaConnection (I := I) g).toFun (fun c => W c) b (X b))) :=
    ricciTensor_pairing_contMDiff (I := I) g V.contMDiff hcovW
  exact (hterm1.sub hterm2).sub hterm3

omit [CompactSpace M] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem nablaRicciBilin_chartBasis_contMDiffOn
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (α : M) (j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun b : M => nablaRicciBilin (I := I) g X b (Y b) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b))
      (chartAt H α).source := by
  classical
  intro x₀ hx₀
  have hbasis_source : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (DifferentialGeometry.Tensor.Coordinates.chartBasisVec (I := I) α j)
      (chartAt H α).source := by
    have h := DifferentialGeometry.Tensor.Coordinates.chartBasisVec_contMDiffOn (I := I) α j
    rwa [trivializationAt_baseSet_eq_chartAt_source (I := I) α] at h
  obtain ⟨s', hs'_eq⟩ := exists_contMDiffSection_eqOn_nhd (I := I)
    (F := E) (V := fun b : M => TangentSpace I b) (n := (⊤ : ℕ∞))
    (s := fun _ : Unit => fun b : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b)
    (u := (chartAt H α).source) (p := x₀)
    (fun _ => hbasis_source) ((chartAt H α).open_source) hx₀
  set Yext : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := s' () with hYext_def
  have hYext_eq : ∀ᶠ b in 𝓝 x₀, Yext b = DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b := by
    filter_upwards [hs'_eq] with b hb using hb ()
  have hrw : (fun b : M => nablaRicciBilin (I := I) g X b (Y b)
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b)) =ᶠ[𝓝 x₀]
      (fun b : M => nablaRicci (I := I) g (fun c => X c) (fun c => Y c) (fun c => Yext c) b) := by
    filter_upwards [hYext_eq] with b hb
    change nablaRicci (I := I) g (fun c => X c)
          (fun c => smoothExtensionTangent (I := I) b (Y b) c)
          (fun c => smoothExtensionTangent (I := I) b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b) c) b =
        nablaRicci (I := I) g (fun c => X c) (fun c => Y c) (fun c => Yext c) b
    refine nablaRicci_eq_of_second_third_eq (g := g) X
      (ContMDiffSection.mk (smoothExtensionTangent (I := I) b (Y b))
        (smoothExtensionTangent_contMDiff (I := I) b (Y b))) Y
      (ContMDiffSection.mk (smoothExtensionTangent (I := I) b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b))
        (smoothExtensionTangent_contMDiff (I := I) b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b))) Yext b
      ?_ ?_
    · change smoothExtensionTangent (I := I) b (Y b) b = Y b
      exact smoothExtensionTangent_eq (I := I) b (Y b)
    · change smoothExtensionTangent (I := I) b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b) b = Yext b
      rw [smoothExtensionTangent_eq (I := I) b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b), hb]
  have hsmooth : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun b : M => nablaRicci (I := I) g (fun c => X c) (fun c => Y c) (fun c => Yext c) b) x₀ :=
    (nablaRicci_contMDiff (I := I) g X Y Yext).contMDiffAt
  have hAt : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun b : M => nablaRicciBilin (I := I) g X b (Y b) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b)) x₀ :=
    hsmooth.congr_of_eventuallyEq hrw
  exact hAt.contMDiffWithinAt

omit [CompactSpace M] in
omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem nablaRicciEndo_contMDiff
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y) x
        (nablaRicciEndo (I := I) g X x)) := by
  apply contMDiff_continuousLinearMap_section_of_apply (I := I) (M := M)
    (F₂ := E) (V₂ := fun y : M => TangentSpace I y)
    (φ := fun x : M => nablaRicciEndo (I := I) g X x)
  intro Y
  have hcv : ∀ (α : M) (j : Fin (Module.finrank ℝ E)),
      ContMDiffOn I 𝓘(ℝ) ∞
        (fun b : M => (nablaRicciBilin (I := I) g X b (Y b))
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b))
        (chartAt H α).source :=
    fun α j => nablaRicciBilin_chartBasis_contMDiffOn (I := I) g X Y α j
  have hsmooth := metricSharp_contMDiff_total (I := I) g
    (cv := fun b : M => nablaRicciBilin (I := I) g X b (Y b)) hcv
  refine hsmooth.congr ?_
  intro x
  change TotalSpace.mk' E x
      (metricSharp (I := I) g x (nablaRicciBilin (I := I) g X x (Y x))) =
    TotalSpace.mk' E x (nablaRicciEndo (I := I) g X x (Y x))
  congr 1

def nablaRicSlotOpFib (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (s : ℕ) (x : M) :
    Tensor0SSpace (s + 1) I x →L[ℝ] Tensor0SSpace (s + 1) I x :=
  haveI : FiniteDimensional ℝ (Tensor0SSpace (s + 1) I x) := inferInstance
  LinearMap.toContinuousLinearMap
    { toFun := fun D =>
        (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x).symm
          (((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x) D).comp
            (nablaRicciEndo (I := I) g X x))
      map_add' := fun D₁ D₂ => by
        rw [map_add (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x),
          ContinuousLinearMap.add_comp,
          map_add (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x).symm]
      map_smul' := fun c D => by
        rw [map_smul (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x),
          ContinuousLinearMap.smul_comp,
          map_smul (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x).symm]
        rfl }

omit [CompactSpace M] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
@[simp] lemma nablaRicSlotOpFib_apply (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (s : ℕ) (x : M)
    (D : Tensor0SSpace (s + 1) I x) :
    nablaRicSlotOpFib (I := I) (M := M) g X s x D =
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x).symm
        (((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x) D).comp
          (nablaRicciEndo (I := I) g X x)) := by
  rw [nablaRicSlotOpFib, LinearMap.coe_toContinuousLinearMap']
  rfl

omit [CompactSpace M] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
lemma nablaRicSlotOpFib_apply_eval (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (s : ℕ) (x : M)
    (D : Tensor0SSpace (s + 1) I x) (v0 : TangentSpace I x)
    (vs : Fin s → TangentSpace I x) :
    Tensor0SSpace.eval (nablaRicSlotOpFib (I := I) (M := M) g X s x D) (Fin.cons v0 vs) =
      Tensor0SSpace.eval
        ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x) D
          (nablaRicciEndo (I := I) g X x v0)) vs := by
  rw [← tensor0S_curry_apply_eval (I := I) (M := M) (n := s)
    (nablaRicSlotOpFib (I := I) (M := M) g X s x D) v0 vs]
  have hcurry : tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x
      (nablaRicSlotOpFib (I := I) (M := M) g X s x D) =
      ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x) D).comp
        (nablaRicciEndo (I := I) g X x) := by
    rw [nablaRicSlotOpFib_apply, ContinuousLinearEquiv.apply_symm_apply]
  rw [hcurry]
  rfl

omit [CompactSpace M] in
omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem nablaRicSlotOpFib_contMDiff (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (s : ℕ) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel (s + 1) (s + 1) ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel (s + 1) (s + 1) ℝ E)
        (E := fun z : M => TensorRSSpace (s + 1) (s + 1) I z) x
        (nablaRicSlotOpFib (I := I) (M := M) g X s x)) := by
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := Tensor0SModel (s + 1) ℝ E) (V₁ := fun x : M => Tensor0SSpace (s + 1) I x)
    (F₂ := Tensor0SModel (s + 1) ℝ E) (V₂ := fun x : M => Tensor0SSpace (s + 1) I x)
    (φ := fun x => nablaRicSlotOpFib (I := I) (M := M) g X s x)
  intro Y
  have heq : (fun x : M => TotalSpace.mk' (Tensor0SModel (s + 1) ℝ E)
      (E := fun z : M => Tensor0SSpace (s + 1) I z) x
      (nablaRicSlotOpFib (I := I) (M := M) g X s x (Y x))) =
      (fun x : M => TotalSpace.mk' (Tensor0SModel (s + 1) ℝ E)
      (E := fun z : M => Tensor0SSpace (s + 1) I z) x
      ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x).symm
        (((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x) (Y x)).comp
          (nablaRicciEndo (I := I) g X x)))) := by
    funext x
    rw [nablaRicSlotOpFib_apply]
  rw [heq]
  have hcurriedY : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] Tensor0SModel s ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] Tensor0SModel s ℝ E)
        (E := fun z : M => TangentSpace I z →L[ℝ] Tensor0SSpace s I z) x
        ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x) (Y x))) :=
    fun x => contMDiffAt_curriedSection_of_contMDiffAt_section (I := I) (M := M)
      (fun y : M => Y y) x (Y.contMDiff x)
  have hG : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] Tensor0SModel s ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] Tensor0SModel s ℝ E)
        (E := fun z : M => TangentSpace I z →L[ℝ] Tensor0SSpace s I z) x
        (((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x) (Y x)).comp
          (nablaRicciEndo (I := I) g X x))) :=
    ContMDiff.clm_bundle_comp (b := id)
      (F₁ := E) (V₁ := fun x : M => TangentSpace I x)
      (F₂ := E) (V₂ := fun x : M => TangentSpace I x)
      (F₃ := Tensor0SModel s ℝ E) (V₃ := fun x : M => Tensor0SSpace s I x)
      hcurriedY (nablaRicciEndo_contMDiff (I := I) g X)
  exact contMDiff_uncurriedSection_of_contMDiff_homSection (I := I) (M := M)
    (fun x : M => ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x) (Y x)).comp
      (nablaRicciEndo (I := I) g X x)) hG

def nablaRicSlotOpField (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (s : ℕ) :
    SmoothCcTensor g (s + 1) (s + 1) where
  toSection :=
    { toFun := fun x : M =>
        (show TensorRSSpace (s + 1) (s + 1) I x from nablaRicSlotOpFib (I := I) (M := M) g X s x)
      contMDiff_toFun := nablaRicSlotOpFib_contMDiff (I := I) (M := M) g X s }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [I.Boundaryless] [SigmaCompactSpace M] in
@[simp] lemma nablaRicSlotOpField_toSection (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (s : ℕ) (x : M) :
    (nablaRicSlotOpField (I := I) (M := M) g X s).toSection x =
      (show TensorRSSpace (s + 1) (s + 1) I x from
        nablaRicSlotOpFib (I := I) (M := M) g X s x) := rfl

def nablaRicTraceSection (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (s : ℕ) (S : SmoothCcTensor g 0 s) :
    SmoothCcTensor g 0 (s + 1) :=
  operatorFieldApply (I := I) (M := M) g (s + 1) (s + 1)
    (nablaRicSlotOpField (I := I) (M := M) g X s) (covGrad (I := I) (M := M) g 0 s S)

omit [SigmaCompactSpace M] in
@[simp] lemma nablaRicTraceSection_toSection (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (s : ℕ)
    (S : SmoothCcTensor g 0 s) (x : M) :
    (nablaRicTraceSection (I := I) (M := M) g X s S).toSection x =
      (show Tensor0SSpace (s + 1) I x →L[ℝ] Tensor0SSpace (s + 1) I x from
        (nablaRicSlotOpField (I := I) (M := M) g X s).toSection x).comp
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          (covGrad (I := I) (M := M) g 0 s S).toSection x) := by
  rw [nablaRicTraceSection,
    operatorFieldApplication_toSection (I := I) (M := M) g (s + 1) (s + 1)
      (nablaRicSlotOpField (I := I) (M := M) g X s) (covGrad (I := I) (M := M) g 0 s S) x]

omit [SigmaCompactSpace M] in
theorem nablaRicTraceSection_apply_leadingSlot
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (s : ℕ) (S : SmoothCcTensor g 0 s)
    (x : M) (v0 : TangentSpace I x) (vs : Fin s → TangentSpace I x) :
    Tensor0SSpace.eval
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          (nablaRicTraceSection (I := I) (M := M) g X s S).toSection x)
          (unitZeroSec (I := I) (M := M) x)) (Fin.cons v0 vs) =
      Tensor0SSpace.eval
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          (covGrad (I := I) (M := M) g 0 s S).toSection x)
          (unitZeroSec (I := I) (M := M) x))
        (Fin.cons (nablaRicciEndo (I := I) g X x v0) vs) := by
  classical
  have hval : (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
        (nablaRicTraceSection (I := I) (M := M) g X s S).toSection x)
        (unitZeroSec (I := I) (M := M) x) =
      nablaRicSlotOpFib (I := I) (M := M) g X s x
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          (covGrad (I := I) (M := M) g 0 s S).toSection x)
          (unitZeroSec (I := I) (M := M) x)) := by
    rw [nablaRicTraceSection_toSection, nablaRicSlotOpField_toSection]
    rfl
  rw [hval]
  rw [nablaRicSlotOpFib_apply_eval (I := I) (M := M) g X s x
    ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
      (covGrad (I := I) (M := M) g 0 s S).toSection x)
      (unitZeroSec (I := I) (M := M) x)) v0 vs]
  rw [tensor0S_curry_apply_eval (I := I) (M := M) (n := s)
    ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
      (covGrad (I := I) (M := M) g 0 s S).toSection x)
      (unitZeroSec (I := I) (M := M) x)) (nablaRicciEndo (I := I) g X x v0) vs]

omit [CompactSpace M] in
omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem leviCivita_covDeriv_ricEndoRaisedFib (g : SmoothRiemannianMetric I M)
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    (leviCivitaConnection (I := I) g).toFun (fun y : M => ricEndoRaisedFib (I := I) g y (Y y)) x (X x) =
      nablaRicciEndo (I := I) g X x (Y x) +
        ricEndoRaisedFib (I := I) g x
          ((leviCivitaConnection (I := I) g).toFun (fun y : M => Y y) x (X x)) := by
  classical
  refine SmoothRiemannianMetric.eq_of_inner_eq g (fun ζ => ?_)
  set W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ContMDiffSection.mk (smoothExtensionTangent (I := I) x ζ)
      (smoothExtensionTangent_contMDiff (I := I) x ζ) with hWdef
  have hWx : W x = ζ := smoothExtensionTangent_eq (I := I) x ζ
  have hZ_smooth : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun y : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) y
        (ricEndoRaisedFib (I := I) g y (Y y))) :=
    ContMDiff.clm_bundle_apply (b := id) (ricEndoRaisedFib_contMDiff (I := I) g) Y.contMDiff
  have hZ_at : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) y
        (ricEndoRaisedFib (I := I) g y (Y y))) x :=
    (hZ_smooth x).mdifferentiableAt (by simp)
  have hW_at : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) y (W y)) x :=
    (W.contMDiff x).mdifferentiableAt (by simp)
  have hcomp : (mfderiv I 𝓘(ℝ)
        (fun b : M => g.inner b (ricEndoRaisedFib (I := I) g b (Y b)) (W b)) x) (X x) =
      g.inner x ((leviCivitaConnection (I := I) g).toFun
          (fun y : M => ricEndoRaisedFib (I := I) g y (Y y)) x (X x)) (W x) +
        g.inner x (ricEndoRaisedFib (I := I) g x (Y x))
          ((leviCivitaConnection (I := I) g).toFun (fun y : M => W y) x (X x)) :=
    (LeviCivita_isMetricCompatible (I := I) g).apply hZ_at hW_at (X x)
  have hfun : (fun b : M => g.inner b (ricEndoRaisedFib (I := I) g b (Y b)) (W b)) =
      (fun b : M => ricciTensor (I := I) g b (Y b) (W b)) := by
    funext b
    exact inner_ricEndoRaisedFib (I := I) g b (Y b) (W b)
  rw [hfun] at hcomp
  have hnabla : g.inner x (nablaRicciEndo (I := I) g X x (Y x)) (W x) =
      nablaRicci (I := I) g X Y W x :=
    inner_nablaRicciEndo_smooth (I := I) g X Y W x
  rw [nablaRicci_def] at hnabla
  have hnabla' : g.inner x (nablaRicciEndo (I := I) g X x (Y x)) (W x) =
      mvfderiv (I := I) (fun b : M => ricciTensor (I := I) g b (Y b) (W b)) x (X x)
        - ricciTensor (I := I) g x
            ((leviCivitaConnection (I := I) g).toFun (fun y : M => Y y) x (X x)) (W x)
        - ricciTensor (I := I) g x (Y x)
            ((leviCivitaConnection (I := I) g).toFun (fun y : M => W y) x (X x)) := hnabla
  have hcomp' : mvfderiv (I := I)
        (fun b : M => ricciTensor (I := I) g b (Y b) (W b)) x (X x) =
      g.inner x ((leviCivitaConnection (I := I) g).toFun
          (fun y : M => ricEndoRaisedFib (I := I) g y (Y y)) x (X x)) (W x) +
        g.inner x (ricEndoRaisedFib (I := I) g x (Y x))
          ((leviCivitaConnection (I := I) g).toFun (fun y : M => W y) x (X x)) := hcomp
  have hcorr : g.inner x (ricEndoRaisedFib (I := I) g x (Y x))
      ((leviCivitaConnection (I := I) g).toFun (fun y : M => W y) x (X x)) =
      ricciTensor (I := I) g x (Y x)
        ((leviCivitaConnection (I := I) g).toFun (fun y : M => W y) x (X x)) :=
    inner_ricEndoRaisedFib (I := I) g x (Y x) _
  have hraise : g.inner x (ricEndoRaisedFib (I := I) g x
        ((leviCivitaConnection (I := I) g).toFun (fun y : M => Y y) x (X x))) (W x) =
      ricciTensor (I := I) g x
        ((leviCivitaConnection (I := I) g).toFun (fun y : M => Y y) x (X x)) (W x) :=
    inner_ricEndoRaisedFib (I := I) g x _ (W x)
  have hsplit : g.inner x (nablaRicciEndo (I := I) g X x (Y x) +
        ricEndoRaisedFib (I := I) g x
          ((leviCivitaConnection (I := I) g).toFun (fun y : M => Y y) x (X x))) ζ =
      g.inner x (nablaRicciEndo (I := I) g X x (Y x)) ζ +
        g.inner x (ricEndoRaisedFib (I := I) g x
          ((leviCivitaConnection (I := I) g).toFun (fun y : M => Y y) x (X x))) ζ := by
    simp [map_add, add_apply]
  rw [hsplit, ← hWx]
  linarith [hcomp', hnabla', hcorr, hraise]

omit [SigmaCompactSpace M] in
private theorem ricSlotOp_core_curry_reading (g : SmoothRiemannianMetric I M) (s : ℕ)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M)
    (D : Tensor0SSpace (s + 1) I x) (v0 : TangentSpace I x) :
    (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x
        ((show Tensor0SSpace (s + 1) I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          tensorCovDerivAt (I := I) (M := M) g (s + 1) (s + 1)
            (ricSlotOpField (I := I) (M := M) g s) x
              (tangentSpaceModelContinuousLinearEquiv (I := I) x (X x))) D)) v0 =
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x D)
        (nablaRicciEndo (I := I) g X x v0) := by
  classical
  obtain ⟨w, hw⟩ := ContMDiffSection.exists_eq_at (I := I)
    (F := Tensor0SModel (s + 1) ℝ E) (V := fun y : M => Tensor0SSpace (s + 1) I y)
    (n := (⊤ : ℕ∞)) x D
  obtain ⟨Y, hY⟩ := ContMDiffSection.exists_eq_at (I := I)
    (F := E) (V := fun y : M => TangentSpace I y) (n := (⊤ : ℕ∞)) x v0
  have hZ_smooth : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun y : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) y
        (ricEndoRaisedFib (I := I) g y (Y y))) :=
    ContMDiff.clm_bundle_apply (b := id) (ricEndoRaisedFib_contMDiff (I := I) g) Y.contMDiff
  let Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨fun y : M => ricEndoRaisedFib (I := I) g y (Y y), hZ_smooth⟩
  set Φ := ricSlotOpField (I := I) (M := M) g s with hΦ
  have hslot_curry (y : M) (Dw : Tensor0SSpace (s + 1) I y) :
      tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s y
          ((show Tensor0SSpace (s + 1) I y →L[ℝ] Tensor0SSpace (s + 1) I y from
            Φ.toSection y) Dw) =
        ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s y) Dw).comp
          (ricEndoRaisedFib (I := I) g y) := by
    rw [hΦ, ricSlotOpField_toSection, ricSlotOpFib_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  have hU_smooth : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel (s + 1) ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (Tensor0SModel (s + 1) ℝ E)
        (E := fun z : M => Tensor0SSpace (s + 1) I z) y
        ((show Tensor0SSpace (s + 1) I y →L[ℝ] Tensor0SSpace (s + 1) I y from
          Φ.toSection y) (w y))) :=
    ContMDiff.clm_bundle_apply (b := id) Φ.toSection.contMDiff w.contMDiff
  have hU_at : TensorSectionMDiffAt (I := I) (s + 1)
      (fun y : M => (show Tensor0SSpace (s + 1) I y →L[ℝ] Tensor0SSpace (s + 1) I y from
        Φ.toSection y) (w y)) x :=
    (hU_smooth x).mdifferentiableAt (by norm_num)
  have hw_at : TensorSectionMDiffAt (I := I) (s + 1) (fun y : M => w y) x :=
    (w.contMDiff x).mdifferentiableAt (by norm_num)
  have hCL_U := tensor0SCovariantDerivative_curriedSection_hom_leibniz (I := I) (M := M) g s
    (fun y : M => (show Tensor0SSpace (s + 1) I y →L[ℝ] Tensor0SSpace (s + 1) I y from
      Φ.toSection y) (w y)) (x := x) hU_at Y (X x)
  have hCL_w := tensor0SCovariantDerivative_curriedSection_hom_leibniz (I := I) (M := M) g s
    (fun y : M => w y) (x := x) hw_at Z (X x)
  simp only [LeviCivita_eq_leviCivitaConnection] at hCL_U hCL_w
  have hHL := TensorRSNabla.tensorRSCovariantDerivative_apply (I := I) (M := M) (s + 1) (s + 1)
    (leviCivitaConnection (I := I) g) Φ.toSection w x (X x)
  have hfun : (fun y : M =>
        (Tensor0SNabla.curriedSection I M
            (fun y' : M => (show Tensor0SSpace (s + 1) I y' →L[ℝ] Tensor0SSpace (s + 1) I y' from
              Φ.toSection y') (w y')) y) (Y y)) =
      (fun y : M => (Tensor0SNabla.curriedSection I M (fun y' : M => w y') y) (Z y)) := by
    funext y
    change (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s y
        ((show Tensor0SSpace (s + 1) I y →L[ℝ] Tensor0SSpace (s + 1) I y from
          Φ.toSection y) (w y))) (Y y) =
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s y (w y))
        (ricEndoRaisedFib (I := I) g y (Y y))
    rw [hslot_curry, ContinuousLinearMap.comp_apply]
  rw [← hw, ← hY,
    tensorCovDerivAt_def (I := I) (M := M) g (s + 1) (s + 1) Φ x
      (tangentSpaceModelContinuousLinearEquiv (I := I) x (X x))]
  simp only [ContinuousLinearEquiv.symm_apply_apply, LeviCivita_eq_leviCivitaConnection]
  rw [hHL, map_sub, sub_apply]
  rw [eq_sub_of_add_eq hCL_U.symm]
  rw [hfun]
  rw [show (fun y : M => Z y) = (fun y : M => ricEndoRaisedFib (I := I) g y (Y y)) from rfl]
    at hCL_w
  rw [hCL_w]
  have hEndo := leviCivita_covDeriv_ricEndoRaisedFib (I := I) (M := M) g X Y x
  have hcurU : (Tensor0SNabla.curriedSection I M
        (fun y' : M => (show Tensor0SSpace (s + 1) I y' →L[ℝ] Tensor0SSpace (s + 1) I y' from
          Φ.toSection y') (w y')) x)
        ((leviCivitaConnection (I := I) g).toFun (fun y : M => Y y) x (X x)) =
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x (w x))
        (ricEndoRaisedFib (I := I) g x
          ((leviCivitaConnection (I := I) g).toFun (fun y : M => Y y) x (X x))) := by
    change (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x
        ((show Tensor0SSpace (s + 1) I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          Φ.toSection x) (w x)))
        ((leviCivitaConnection (I := I) g).toFun (fun y : M => Y y) x (X x)) = _
    rw [hslot_curry, ContinuousLinearMap.comp_apply]
  have hΦgrad : (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x
        ((show Tensor0SSpace (s + 1) I x →L[ℝ] Tensor0SSpace (s + 1) I x from Φ.toSection x)
          (Tensor0SNabla.tensor0SCovariantDerivative I M (s + 1) (leviCivitaConnection (I := I) g)
            (fun y : M => w y) x (X x)))) (Y x) =
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x
          (Tensor0SNabla.tensor0SCovariantDerivative I M (s + 1) (leviCivitaConnection (I := I) g)
            (fun y : M => w y) x (X x)))
        (ricEndoRaisedFib (I := I) g x (Y x)) := by
    rw [hslot_curry, ContinuousLinearMap.comp_apply]
  have hZx : Z x = ricEndoRaisedFib (I := I) g x (Y x) := rfl
  have hcurW : (Tensor0SNabla.curriedSection I M (fun y' : M => w y') x) =
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x (w x)) := rfl
  rw [hcurU, hΦgrad, hZx, hcurW]
  rw [hEndo, map_add]
  rw [← add_assoc, add_sub_cancel_right, add_sub_cancel_left]

omit [SigmaCompactSpace M] in
theorem tensorCovDerivAt_ricSlotOpField_eq_nablaRicSlotOpFib
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    tensorCovDerivAt (I := I) (M := M) g (s + 1) (s + 1)
        (ricSlotOpField (I := I) (M := M) g s) x
          (tangentSpaceModelContinuousLinearEquiv (I := I) x (X x)) =
      (show TensorRSSpace (s + 1) (s + 1) I x from
        nablaRicSlotOpFib (I := I) (M := M) g X s x) := by
  apply ContinuousLinearMap.ext
  intro D
  apply (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x).injective
  apply ContinuousLinearMap.ext
  intro v0
  rw [nablaRicSlotOpFib_apply, ContinuousLinearEquiv.apply_symm_apply]
  exact ricSlotOp_core_curry_reading (I := I) (M := M) g s X x D v0

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem covGrad_ricTraceSection_eq (g : SmoothRiemannianMetric I M) (s : ℕ)
    (S : SmoothCcTensor g 0 s) :
    covGrad (I := I) (M := M) g 0 (s + 1) (ricTraceSection (I := I) (M := M) g s S) =
      operatorFieldApply (I := I) (M := M) g (s + 1) (s + 2)
          (covGrad (I := I) (M := M) g (s + 1) (s + 1) (ricSlotOpField (I := I) (M := M) g s))
          (covGrad (I := I) (M := M) g 0 s S) +
        operatorFieldApply (I := I) (M := M) g (s + 2) (s + 2)
          (slotExtend (I := I) (M := M) g (s + 1) (s + 1) (ricSlotOpField (I := I) (M := M) g s))
          (covGrad (I := I) (M := M) g 0 (s + 1) (covGrad (I := I) (M := M) g 0 s S)) :=
  covGrad_operatorFieldApply_eq (I := I) (M := M) g (s + 1) (s + 1)
    (ricSlotOpField (I := I) (M := M) g s) (covGrad (I := I) (M := M) g 0 s S)

omit [SigmaCompactSpace M] in
theorem tensorCovDerivAt_ricTraceSection_eq_nablaRicTrace_add
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (S : SmoothCcTensor g 0 s) (x : M) :
    (show TensorRSSpace 0 (s + 1) I x from
      tensorCovDerivAt (I := I) (M := M) g 0 (s + 1)
          (ricTraceSection (I := I) (M := M) g s S) x
            (tangentSpaceModelContinuousLinearEquiv (I := I) x (X x))) =
      (show TensorRSSpace 0 (s + 1) I x from
          (nablaRicTraceSection (I := I) (M := M) g X s S).toSection x) +
        (show TensorRSSpace 0 (s + 1) I x from
          (show Tensor0SSpace (s + 1) I x →L[ℝ] Tensor0SSpace (s + 1) I x from
            (ricSlotOpField (I := I) (M := M) g s).toSection x).comp
            (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
              tensorCovDerivAt (I := I) (M := M) g 0 (s + 1)
                (covGrad (I := I) (M := M) g 0 s S) x
                  (tangentSpaceModelContinuousLinearEquiv (I := I) x (X x)))) := by
  rw [show ricTraceSection (I := I) (M := M) g s S =
      operatorFieldApply (I := I) (M := M) g (s + 1) (s + 1) (ricSlotOpField (I := I) (M := M) g s)
        (covGrad (I := I) (M := M) g 0 s S) from rfl]
  rw [tensorCovDerivAt_operatorFieldApplication_eq (I := I) (M := M) g (s + 1) (s + 1)
    (ricSlotOpField (I := I) (M := M) g s) (covGrad (I := I) (M := M) g 0 s S) x
      (tangentSpaceModelContinuousLinearEquiv (I := I) x (X x))]
  congr 1
  rw [nablaRicTraceSection_toSection (I := I) (M := M) g X s S x,
    nablaRicSlotOpField_toSection (I := I) (M := M) g X s x]
  congr 1
  exact congrArg (fun (T : Tensor0SSpace (s + 1) I x →L[ℝ] Tensor0SSpace (s + 1) I x) => T)
    (tensorCovDerivAt_ricSlotOpField_eq_nablaRicSlotOpFib (I := I) (M := M) g s X x)

end Curvature
end Geometry
end DifferentialGeometry

end
