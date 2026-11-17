module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import DifferentialGeometry.Topology.Manifold.SubmersionOpenMap
public import DifferentialGeometry.Topology.Connected.OpenMap

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

theorem isPreconnected_of_circle_submersion {E H X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace X] [ChartedSpace H X]
    {O : Set X} (hO : IsOpen O) (hc : IsCompact O)
    {p : X → Circle} (hp : ContMDiffOn I (𝓡 1) ∞ p O)
    (hsub : ∀ x ∈ O, Surjective (mfderiv I (𝓡 1) p x))
    (hF : IsPreconnected {x | x ∈ O ∧ p x = 1}) : IsPreconnected O := by
  by_cases hOempty : O = ∅
  · rw [hOempty]
    exact isPreconnected_empty
  have hopenSub := (isOpenMap_of_mfderiv_surjective (hp.of_le (by norm_num)) hO hsub).1
  have hopen : ∀ U, IsOpen U → U ⊆ O → IsOpen (p '' U) := by
    intro U hU hUO
    have hpre : IsOpen ((Subtype.val : O → X) ⁻¹' U) := hU.preimage continuous_subtype_val
    have h := hopenSub _ hpre
    have hEq : (O.domRestrict p) '' ((Subtype.val : O → X) ⁻¹' U) = p '' U := by
      ext y
      constructor
      · rintro ⟨⟨x, hxO⟩, hx, rfl⟩
        exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hxU, rfl⟩
        exact ⟨⟨x, hUO hxU⟩, hxU, rfl⟩
    rwa [hEq] at h
  have hcont : ContinuousOn p O := hp.continuousOn
  have hnonempty : (p '' O).Nonempty := by
    obtain ⟨x, hx⟩ : O.Nonempty := Set.nonempty_iff_ne_empty.mpr hOempty
    exact ⟨p x, x, hx, rfl⟩
  have hopenO : IsOpen (p '' O) := hopen O hO subset_rfl
  have hclosedO : IsClosed (p '' O) := (hc.image_of_continuousOn hcont).isClosed
  have huniv : p '' O = univ := IsClopen.eq_univ ⟨hclosedO, hopenO⟩ hnonempty
  have hy : ∃ x ∈ O, p x = 1 := by
    have h1 : (1 : Circle) ∈ p '' O := by rw [huniv]; exact mem_univ 1
    exact h1
  exact isPreconnected_of_isOpenMap_of_preconnected_fiber hO hc hcont hopen hy hF

end DifferentialGeometry.Topology.Manifold
