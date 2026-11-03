module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter Manifold
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry

theorem eventually_eq_of_mfderiv_eq_zero_on_open
    {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    {I : ModelWithCorners ℝ F H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {U : E → M} {s : Set E} (hs : IsOpen s)
    (hU : ContinuousOn U s)
    (hmd : ∀ x ∈ s, MDifferentiableAt 𝓘(ℝ, E) I U x)
    (hzero : ∀ x ∈ s, mfderiv 𝓘(ℝ, E) I U x = 0)
    {a : E} (ha : a ∈ s) : ∀ᶠ x in 𝓝 a, U x = U a := by
  let e := extChartAt I (U a)
  let V : Set E := s ∩ U ⁻¹' e.source
  let Phi : E → F := e ∘ U
  have hV : IsOpen V :=
    hU.isOpen_inter_preimage hs (isOpen_extChartAt_source (I := I) (U a))
  have haV : a ∈ V := ⟨ha, mem_extChartAt_source (U a)⟩
  have he (z : E) (hz : z ∈ V) :
      MDifferentiableAt I 𝓘(ℝ, F) e (U z) := by
    apply mdifferentiableAt_extChartAt
    simpa only [e, extChartAt_source, Set.mem_preimage] using hz.2
  have hPhi : DifferentiableOn ℝ Phi V := by
    intro z hz
    exact ((he z hz).comp z (hmd z hz.1)).differentiableAt.differentiableWithinAt
  have hPhizero : EqOn (fderiv ℝ Phi) 0 V := by
    intro z hz
    have hchain := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := I)
      (I'' := 𝓘(ℝ, F)) z (he z hz) (hmd z hz.1)
    rw [hzero z hz.1, ContinuousLinearMap.comp_zero, mfderiv_eq_fderiv] at hchain
    exact hchain
  have hopen : IsOpen (V ∩ Phi ⁻¹' ({Phi a} : Set F)) :=
    hV.isOpen_inter_preimage_of_fderiv_eq_zero hPhi hPhizero {Phi a}
  have hamem : a ∈ V ∩ Phi ⁻¹' ({Phi a} : Set F) := ⟨haV, rfl⟩
  filter_upwards [hopen.mem_nhds hamem] with z hz
  exact e.injOn hz.1.2 haV.2 hz.2

end DifferentialGeometry.Geometry
