import Mathlib.Analysis.Calculus.ContDiff.Comp
import DifferentialGeometry.Analysis.Calculus.Jet.Composition

set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff Topology BigOperators

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

variable {P E F G : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem continuousOn_spatial_jet_comp
    {U : Set E} (hU : IsOpen U) {V : Set F} (hV : IsOpen V)
    (f : P → E → F) (hf : ∀ p, ContDiffOn ℝ ∞ (f p) U)
    (Φ : F → G) (hΦ : ContDiffOn ℝ ∞ Φ V)
    {K : Set (P × E)} (hKU : ∀ q ∈ K, q.2 ∈ U)
    (hmap : ∀ q ∈ K, f q.1 q.2 ∈ V) (a : ℕ)
    (hjets : ∀ j, j ≤ a → ContinuousOn
      (fun q : P × E => iteratedFDeriv ℝ j (f q.1) q.2) K) :
    ContinuousOn (fun q : P × E => iteratedFDeriv ℝ a (fun x => Φ (f q.1 x)) q.2) K := by
  exact DifferentialGeometry.Analysis.continuousOn_iteratedFDeriv_comp
    hU hV f hf Φ hΦ hKU hmap a hjets

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
