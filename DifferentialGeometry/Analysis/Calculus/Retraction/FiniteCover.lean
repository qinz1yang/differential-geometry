module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Compactness.Compact
public import DifferentialGeometry.Analysis.Calculus.Retraction.Compact

@[expose] public section

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_smooth_neighborhood_retraction_of_local {S : Set F} (hS : IsCompact S)
    {ι : Type*} (Φ : ι → F → F) (V : ι → Set F)
    (hΦ : ∀ i, ContDiff ℝ ∞ (Φ i)) (hfix : ∀ i q, q ∈ S → Φ i q = q)
    (hV : ∀ i, IsOpen (V i)) (hmap : ∀ i, MapsTo (Φ i) (V i) S)
    (hcover : S ⊆ ⋃ i, V i) :
    ∃ (R : F → F) (U : Set F), ContDiff ℝ ∞ R ∧ IsOpen U ∧ S ⊆ U ∧
      MapsTo R U S ∧ ∀ q ∈ S, R q = q :=
  exists_smooth_neighborhood_retraction_near_compact (K := S) hS (subset_refl S) Φ V hΦ hfix
    hV hmap hcover

end DifferentialGeometry.Analysis
