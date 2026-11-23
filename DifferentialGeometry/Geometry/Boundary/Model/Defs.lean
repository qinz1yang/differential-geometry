module

public import Mathlib.Init
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Topology.Maps.Basic
public import Mathlib.Topology.Defs.Induced
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry
namespace Integral
namespace DivergenceTheorem
namespace WithBoundary

universe uE uH

class HasSmoothBoundary
    (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : Type uH) [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) where
  boundaryE : Type uE
  [boundaryENormedGroup : NormedAddCommGroup boundaryE]
  [boundaryENormedSpace : NormedSpace ℝ boundaryE]
  [boundaryEInnerProductSpace : InnerProductSpace ℝ boundaryE]
  [boundaryEFiniteDimensional : FiniteDimensional ℝ boundaryE]
  boundaryH : Type uH
  [boundaryHTopologicalSpace : TopologicalSpace boundaryH]
  boundaryI : ModelWithCorners ℝ boundaryE boundaryH
  [boundaryIBoundaryless : boundaryI.Boundaryless]
  inclH : boundaryH → H
  inclH_continuous : Continuous inclH
  inclH_injective : Function.Injective inclH
  inclH_isInducing : IsInducing inclH
  inclH_isClosed_image : IsClosed (Set.range (I ∘ inclH))
  projE : E → boundaryE
  projE_continuous : Continuous projE
  projE_contDiff : ContDiff ℝ ∞ projE
  I_inclH_boundaryI_symm_contDiff : ContDiff ℝ ∞ (I ∘ inclH ∘ boundaryI.symm)
  range_I_inclH : Set.range (I ∘ inclH) = frontier (Set.range I)
  proj_inclH_compat : ∀ x : boundaryH, projE (I (inclH x)) = boundaryI x
  inwardCoordE : E
  inwardCoordE_enters :
    ∀ y ∈ frontier (Set.range I), ∃ ε : ℝ, 0 < ε ∧
      ∀ t ∈ Set.Ioc 0 ε,
        y + t • inwardCoordE ∈ interior (Set.range I)
  inwardCoordE_transverse :
    ∀ y : boundaryE, inwardCoordE ∉ Set.range
      (fderiv ℝ ((I : H → E) ∘ inclH ∘ boundaryI.symm) y)
  range_frontier_basis_addHaar_zero :
    ∀ [_h : FiniteDimensional ℝ E],
      letI : MeasurableSpace E := borel E
      haveI : BorelSpace E := ⟨rfl⟩
      ((Module.finBasis ℝ E).addHaar : MeasureTheory.Measure E)
          (frontier (Set.range I)) = 0
  finrank_boundaryE_succ :
    ∀ [_h : FiniteDimensional ℝ E],
      Module.finrank ℝ boundaryE + 1 = Module.finrank ℝ E

instance HasSmoothBoundary.instNormedAddCommGroupBoundaryE
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [hI : HasSmoothBoundary E H I] :
    NormedAddCommGroup hI.boundaryE := hI.boundaryENormedGroup

instance HasSmoothBoundary.instNormedSpaceBoundaryE
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [hI : HasSmoothBoundary E H I] :
    NormedSpace ℝ hI.boundaryE := hI.boundaryENormedSpace

instance HasSmoothBoundary.instInnerProductSpaceBoundaryE
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [hI : HasSmoothBoundary E H I] :
    InnerProductSpace ℝ hI.boundaryE := hI.boundaryEInnerProductSpace

instance HasSmoothBoundary.instFiniteDimensionalBoundaryE
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [hI : HasSmoothBoundary E H I] :
    FiniteDimensional ℝ hI.boundaryE := hI.boundaryEFiniteDimensional

instance HasSmoothBoundary.instTopologicalSpaceBoundaryH
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [hI : HasSmoothBoundary E H I] :
    TopologicalSpace hI.boundaryH := hI.boundaryHTopologicalSpace

instance HasSmoothBoundary.instBoundarylessBoundaryI
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [hI : HasSmoothBoundary E H I] :
    hI.boundaryI.Boundaryless := hI.boundaryIBoundaryless

namespace HasSmoothBoundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H]

abbrev boundaryModelE (I : ModelWithCorners ℝ E H) [hI : HasSmoothBoundary E H I] :
    Type _ := hI.boundaryE

abbrev boundaryModelH (I : ModelWithCorners ℝ E H) [hI : HasSmoothBoundary E H I] :
    Type _ := hI.boundaryH

abbrev boundaryModel
    (I : ModelWithCorners ℝ E H) [hI : HasSmoothBoundary E H I] :
    ModelWithCorners ℝ hI.boundaryE hI.boundaryH := hI.boundaryI

end HasSmoothBoundary

end WithBoundary
end DivergenceTheorem
end Integral
end DifferentialGeometry
