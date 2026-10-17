import DifferentialGeometry.Topology.Homology.DoubleEuler
import DifferentialGeometry.Topology.Homology.ManifoldBoundary
import DifferentialGeometry.Topology.Homology.Manifold
import DifferentialGeometry.Topology.Manifold.Boundary.DefiningCollar
import DifferentialGeometry.Topology.Double.SeamNeighborhood

set_option autoImplicit false
noncomputable section
open Set Function Topology
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
namespace DifferentialGeometry.Homology
open DifferentialGeometry.Topology

theorem finiteHomologyType_and_eulerChar_intrinsicDouble
    {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]
    (K : Type) [Field K] :
    finiteHomologyType K (TopCat.of (Double ((𝓡∂ (n + 1)).boundary M))) ∧
      eulerChar K (TopCat.of (Double ((𝓡∂ (n + 1)).boundary M))) =
        2 * eulerChar K (TopCat.of M) - eulerChar K (TopCat.of ((𝓡∂ (n + 1)).boundary M)) := by
  -- The conclusion is a large expression and every existential elimination below
  -- repeats it in the eliminator motive. Naming it once and destructuring only the
  -- binders that are used keeps those motives and the resulting term small; what is
  -- proved is unchanged.
  let B := (𝓡∂ (n + 1)).boundary M
  let goal : Prop :=
    finiteHomologyType K (TopCat.of (Double B)) ∧
      eulerChar K (TopCat.of (Double B)) =
        2 * eulerChar K (TopCat.of M) - eulerChar K (TopCat.of B)
  change goal
  obtain ⟨r, hcollar⟩ :=
    DifferentialGeometry.Manifold.Boundary.exists_definingFunction_sublevel_collar (n := n) (M := M)
  have hrn := hcollar.2.1
  have hrzero := hcollar.2.2.1
  obtain ⟨a, ha, hcollar⟩ := hcollar.2.2.2
  obtain ⟨c, hq⟩ := hcollar
  have hc := hq.1
  have hheight := hq.2.2.2.1
  have hsmall := hq.2.2.2.2.1
  have hr (b : B) : r b.val = 0 := (hrzero b.val).mpr b.property
  have hz (x : M) (hx : r x = 0) : x ∈ B := (hrzero x).mp hx
  have hsub (x : M) (hx : r x ≤ a) : x ∈ range c := hsmall.symm ▸ hx
  let s := doubleSeamHomeomorph B r hr hz hrn c hheight hsub hc.isEmbedding
  have hs := doubleHeight_seamHomeomorph B r hr hz hrn c hheight hsub hc.isEmbedding
  exact finiteHomologyType_and_eulerChar_double_of_collar (X := M) (ε := a) B r hr hrn hz ha s hs K
    (finiteHomologyType_of_compact_manifold_withBoundary (n := n + 1) (M := M) K)
    (finiteHomologyType_intrinsicBoundary (𝓡∂ (n + 1)) K)

end DifferentialGeometry.Homology
