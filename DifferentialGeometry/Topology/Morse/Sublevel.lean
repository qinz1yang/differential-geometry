module

public import DifferentialGeometry.Topology.Morse.RegularLevel.Superlevel
public import DifferentialGeometry.Topology.Morse.RelativePerturbationChart
public import DifferentialGeometry.Topology.Manifold.InteriorChart

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem isPreconnected_superlevel [CompactSpace M] [T2Space M] [SecondCountableTopology M]
    [ConnectedSpace M] {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {a : ℝ} (ha : 0 < a)
    (hpos : ∀ x, I.IsInteriorPoint x → 0 < f x) (hint : ∀ x, 0 < f x → I.IsInteriorPoint x)
    (hreg : ∀ x, 0 < f x → f x ≤ a → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) :
    IsPreconnected {x | a ≤ f x} := by
  have hnonneg : ∀ x, 0 ≤ f x := by
    have hsub : I.interior M ⊆ {x | 0 ≤ f x} := fun x hx => (hpos x hx).le
    have hclosed : IsClosed {x | 0 ≤ f x} := isClosed_le continuous_const hf.continuous
    intro x
    exact closure_minimal hsub hclosed (by
      rw [DifferentialGeometry.Topology.Manifold.dense_manifold_interior.closure_eq]
      exact mem_univ x)
  have hzero : ∀ x, f x = 0 ↔ I.IsBoundaryPoint x := by
    intro x
    constructor
    · intro hx
      by_contra hb
      have hi : I.IsInteriorPoint x := (I.isInteriorPoint_iff_not_isBoundaryPoint x).mpr hb
      exact (hpos x hi).ne' hx
    · intro hb
      have hle : f x ≤ 0 := by
        by_contra h
        exact ((I.isBoundaryPoint_iff_not_isInteriorPoint x).mp hb)
          (hint x (lt_of_not_ge h))
      exact le_antisymm hle (hnonneg x)
  by_cases hne : ({x | a ≤ f x} : Set M).Nonempty
  · obtain ⟨x, hx⟩ := hne
    have hnotle : ¬ ∀ y, f y ≤ a := by
      intro hle
      have hxa : f x = a := le_antisymm (hle x) hx
      have hxint : I.IsInteriorPoint x := hint x (by rw [hxa]; exact ha)
      let c := DifferentialGeometry.Manifold.interiorChart I ∞ x
      have hxc : x ∈ c.source :=
        (DifferentialGeometry.Manifold.mem_interiorChart_source_iff I ∞ x).mpr hxint
      have hcx : c.symm.toPartialEquiv (c.toPartialEquiv x) = x := c.left_inv hxc
      have hlocalmax : IsLocalMax (fun z : EuclideanSpace ℝ (Fin 2) => f (c.symm z)) (c x) :=
        Filter.Eventually.of_forall fun z => by
          change f (c.symm.toPartialEquiv z) ≤
            f (c.symm.toPartialEquiv (c.toPartialEquiv x))
          rw [hcx, hxa]
          exact hle (c.symm z)
      have hgrad : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) => f (c.symm z)) (c x) = 0 :=
        hlocalmax.fderiv_eq_zero
      have hcrit : mfderiv I 𝓘(ℝ, ℝ) f x = 0 := by
        have h := (DifferentialGeometry.Morse.fderiv_scalar_partialDiffeomorph_symm_eq_zero_iff
          hf c (c.map_source hxc)).mp hgrad
        rwa [hcx] at h
      exact hreg x (by rw [hxa]; exact ha) hxa.le hcrit
    obtain ⟨y, hy⟩ := not_forall.mp hnotle
    have hlt : ∃ y, a < f y := ⟨y, lt_of_not_ge hy⟩
    exact (DifferentialGeometry.Topology.Morse.isConnected_superlevel_of_boundaryDefining
      (I := I) (M := M) hf hnonneg hzero ha hreg hlt).isPreconnected
  · rw [not_nonempty_iff_eq_empty.mp hne]
    exact isPreconnected_empty

end DifferentialGeometry.Topology
