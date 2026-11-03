module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.ContMDiff.Defs

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

theorem exists_partialDiffeomorph_lift_of_injective
    {EP HP P EW HW W EX HX X : Type*}
    [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    [NormedAddCommGroup EW] [NormedSpace ℝ EW]
    [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    [TopologicalSpace HP] [TopologicalSpace HW] [TopologicalSpace HX]
    {IP : ModelWithCorners ℝ EP HP} {IW : ModelWithCorners ℝ EW HW}
    {IX : ModelWithCorners ℝ EX HX}
    [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]
    [TopologicalSpace W] [ChartedSpace HW W] [IsManifold IW ∞ W]
    [TopologicalSpace X] [ChartedSpace HX X] [IsManifold IX ∞ X]
    (f : P → W) (c : PartialDiffeomorph IX IW X W ∞) (g : W → P)
    (hf : Continuous f)
    (hfs : ContMDiffOn IP IW ∞ f (f ⁻¹' c.target))
    (hgs : ContMDiffOn IW IP ∞ g c.target)
    (hgf : ∀ y ∈ c.target, f (g y) = y)
    (hfg : ∀ q, g (f q) = q) :
    ∃ c' : PartialDiffeomorph IX IP X P ∞,
      c'.source = c.source ∧ c'.target = f ⁻¹' c.target ∧
      ∀ p, p ∈ c.source → f (c' p) = c p := by
  classical
  let c' : PartialDiffeomorph IX IP X P ∞ := {
    toFun := fun p => g (c p)
    invFun := fun q => c.symm (f q)
    source := c.source
    target := f ⁻¹' c.target
    map_source' := fun p hp => by
      change f (g (c p)) ∈ c.target
      rw [hgf (c p) (c.map_source hp)]
      exact c.map_source hp
    map_target' := fun q hq => c.map_target hq
    left_inv' := fun p hp => by
      rw [hgf (c p) (c.map_source hp)]
      exact c.left_inv hp
    right_inv' := fun q hq => by
      have hright : c (c.symm (f q)) = f q := c.right_inv hq
      change g (c (c.symm (f q))) = q
      rw [hright, hfg]
    open_source := c.open_source
    open_target := c.open_target.preimage hf
    contMDiffOn_toFun := hgs.comp c.contMDiffOn_toFun (fun p hp => c.map_source hp)
    contMDiffOn_invFun := c.contMDiffOn_invFun.comp hfs (fun q hq => hq) }
  exact ⟨c', rfl, rfl, fun p hp => hgf (c p) (c.map_source hp)⟩

end DifferentialGeometry.Topology.Manifold
