module

public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.LinearAlgebra.Dimension.Finite

@[expose] public section

namespace DifferentialGeometry

open scoped Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

instance instFiniteDimensionalTangentSpace [FiniteDimensional 𝕜 E] (x : M) :
    FiniteDimensional 𝕜 (TangentSpace I x) :=
  inferInstanceAs (FiniteDimensional 𝕜 E)

instance instIsNormableSpaceTangentSpace (x : M) : IsNormableSpace 𝕜 (TangentSpace I x) :=
  inferInstanceAs (IsNormableSpace 𝕜 E)

def tangentSpaceModelContinuousLinearEquiv (x : M) : TangentSpace I x ≃L[𝕜] E := by
  unfold TangentSpace
  exact ContinuousLinearEquiv.refl 𝕜 E

noncomputable def tangentLinearMapToModel
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    {x : M} {y : M'} (A : TangentSpace I x →L[𝕜] TangentSpace I' y) : E →L[𝕜] E' :=
  (tangentSpaceModelContinuousLinearEquiv (I := I') y).toContinuousLinearMap.comp
    (A.comp (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm.toContinuousLinearMap)

noncomputable def tangentLinearMapOfModel
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    {x : M} {y : M'} (A : E →L[𝕜] E') :
    TangentSpace I x →L[𝕜] TangentSpace I' y :=
  (tangentSpaceModelContinuousLinearEquiv (I := I') y).symm.toContinuousLinearMap.comp
    (A.comp (tangentSpaceModelContinuousLinearEquiv (I := I) x).toContinuousLinearMap)

noncomputable def tangentLinearMapCodomainToModel
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    {x : M} {y : M'}
    (A : TangentSpace I x →L[𝕜] TangentSpace I' y) :
    TangentSpace I x →L[𝕜] E' :=
  (tangentSpaceModelContinuousLinearEquiv (I := I') y).toContinuousLinearMap.comp A

noncomputable def modelLinearMapToTangent
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {A : E →L[𝕜] E'} {x : E} {y : E'} :
    TangentSpace 𝓘(𝕜, E) x →L[𝕜] TangentSpace 𝓘(𝕜, E') y :=
  (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(𝕜, E')) y).symm.toContinuousLinearMap.comp
    (A.comp (tangentSpaceModelContinuousLinearEquiv
      (I := 𝓘(𝕜, E)) x).toContinuousLinearMap)

noncomputable def tangentBilinearFormToModel [hI : IsManifold I 1 M] (x : M)
    (A : TangentSpace I x →L[𝕜] TangentSpace I x →L[𝕜] 𝕜) :
    E →L[𝕜] E →L[𝕜] 𝕜 := by
  let _ := hI
  letI : NormedAddCommGroup (TangentSpace I x) :=
    inferInstanceAs (NormedAddCommGroup E)
  letI : NormedSpace 𝕜 (TangentSpace I x) := ‹NormedSpace 𝕜 E›
  exact (((A.comp (tangentSpaceModelContinuousLinearEquiv
      (I := I) x).symm.toContinuousLinearMap).flip.comp
    (tangentSpaceModelContinuousLinearEquiv
      (I := I) x).symm.toContinuousLinearMap).flip)

noncomputable def constantModelVectorField (v : E) (x : E) : TangentSpace 𝓘(𝕜, E) x :=
  (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(𝕜, E)) x).symm v

end DifferentialGeometry
