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
public import DifferentialGeometry.Geometry.Boundary.Model.Defs

@[expose] public section

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry
namespace Integral
namespace DivergenceTheorem
namespace WithBoundary

universe uE uH

namespace HasSmoothBoundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H]

section Inclusion

variable (I : ModelWithCorners ℝ E H) [hI : HasSmoothBoundary E H I]

theorem inclH_isEmbedding : IsEmbedding hI.inclH where
  toIsInducing := hI.inclH_isInducing
  injective := hI.inclH_injective

theorem continuous_I_inclH : Continuous (I ∘ hI.inclH) :=
  I.continuous.comp hI.inclH_continuous

theorem injective_I_inclH : Function.Injective (I ∘ hI.inclH) :=
  I.injective.comp hI.inclH_injective

end Inclusion

section Range

variable (I : ModelWithCorners ℝ E H) [hI : HasSmoothBoundary E H I]

theorem range_I_inclH_subset_frontier :
    Set.range (I ∘ hI.inclH) ⊆ frontier (Set.range I) := by
  rw [hI.range_I_inclH]

theorem frontier_subset_range_I_inclH :
    frontier (Set.range I) ⊆ Set.range (I ∘ hI.inclH) := by
  rw [hI.range_I_inclH]

theorem mem_frontier_range_iff_exists_inclH (y : E) :
    y ∈ frontier (Set.range I) ↔ ∃ x : hI.boundaryH, y = I (hI.inclH x) := by
  rw [← hI.range_I_inclH]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, rfl⟩

theorem frontier_range_eq_range_I_inclH :
    frontier (Set.range I) = Set.range (I ∘ hI.inclH) := hI.range_I_inclH.symm

theorem mem_range_inclH_iff (h : H) :
    (∃ z : hI.boundaryH, hI.inclH z = h) ↔ I h ∈ frontier (Set.range I) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨z, rfl⟩
    rw [hI.range_I_inclH.symm]
    exact ⟨z, rfl⟩
  · intro hH
    rw [← hI.range_I_inclH] at hH
    obtain ⟨z, hz⟩ := hH
    refine ⟨z, ?_⟩
    have hz' : I (hI.inclH z) = I h := hz
    exact I.injective hz'

end Range

section Compat

variable (I : ModelWithCorners ℝ E H) [hI : HasSmoothBoundary E H I]

theorem projE_comp_I_comp_inclH :
    hI.projE ∘ I ∘ hI.inclH = hI.boundaryI := by
  funext x
  simpa [Function.comp] using hI.proj_inclH_compat x

end Compat

section TopologicalDerived

variable (I : ModelWithCorners ℝ E H) [hI : HasSmoothBoundary E H I]

theorem mem_range_I_inclH_iff (y : E) :
    y ∈ Set.range (I ∘ hI.inclH) ↔ ∃ x : hI.boundaryH, I (hI.inclH x) = y := by
  rfl

omit hI in
theorem isClosed_frontier_range :
    IsClosed (frontier (Set.range I)) := isClosed_frontier

end TopologicalDerived

section EmbeddingDerived

variable (I : ModelWithCorners ℝ E H) [hI : HasSmoothBoundary E H I]

theorem isInducing_I_inclH : IsInducing (I ∘ hI.inclH) := by
  have hI_inducing : IsInducing (I : H → E) := I.isClosedEmbedding.isEmbedding.isInducing
  exact hI_inducing.comp hI.inclH_isInducing

theorem isEmbedding_I_inclH : IsEmbedding (I ∘ hI.inclH) where
  toIsInducing := isInducing_I_inclH I
  injective := injective_I_inclH I

theorem isClosedEmbedding_I_inclH : IsClosedEmbedding (I ∘ hI.inclH) where
  toIsEmbedding := isEmbedding_I_inclH I
  isClosed_range := hI.inclH_isClosed_image

end EmbeddingDerived

section SmoothnessDerived

variable (I : ModelWithCorners ℝ E H) [hI : HasSmoothBoundary E H I]

theorem projE_contDiffOn (s : Set E) : ContDiffOn ℝ ∞ hI.projE s :=
  hI.projE_contDiff.contDiffOn

theorem I_inclH_boundaryI_symm_contDiffOn (s : Set hI.boundaryE) :
    ContDiffOn ℝ ∞ ((I : H → E) ∘ hI.inclH ∘ hI.boundaryI.symm) s :=
  hI.I_inclH_boundaryI_symm_contDiff.contDiffOn

end SmoothnessDerived

section NullSetDerived

variable (I : ModelWithCorners ℝ E H) [hI : HasSmoothBoundary E H I]
variable [FiniteDimensional ℝ E]

theorem range_inclH_basisAddHaar_volume_zero :
    letI : MeasurableSpace E := borel E
    haveI : BorelSpace E := ⟨rfl⟩
    ((Module.finBasis ℝ E).addHaar : MeasureTheory.Measure E)
        (Set.range ((I : H → E) ∘ hI.inclH)) = 0 := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  rw [hI.range_I_inclH]
  exact hI.range_frontier_basis_addHaar_zero

theorem subset_range_frontier_basisAddHaar_volume_zero
    {S : Set E} (hS : S ⊆ frontier (Set.range I)) :
    letI : MeasurableSpace E := borel E
    haveI : BorelSpace E := ⟨rfl⟩
    ((Module.finBasis ℝ E).addHaar : MeasureTheory.Measure E) S = 0 := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  exact MeasureTheory.measure_mono_null hS hI.range_frontier_basis_addHaar_zero

end NullSetDerived

section Boundaryless

variable (I : ModelWithCorners ℝ E H) [hI : HasSmoothBoundary E H I]

theorem boundaryH_isEmpty_of_boundaryless [I.Boundaryless] :
    IsEmpty hI.boundaryH := by
  refine ⟨fun x => ?_⟩
  have h_in : I (hI.inclH x) ∈ Set.range (I ∘ hI.inclH) := ⟨x, rfl⟩
  rw [hI.range_I_inclH] at h_in
  rw [show frontier (Set.range I) = ∅ from ?_] at h_in
  · exact (Set.notMem_empty _ h_in)
  · rw [I.range_eq_univ, frontier_univ]

end Boundaryless

end HasSmoothBoundary

end WithBoundary
end DivergenceTheorem
end Integral
end DifferentialGeometry
