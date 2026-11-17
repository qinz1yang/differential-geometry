module

public import DifferentialGeometry.Geometry.Hyperbolic.Truncation.ShortGeodesicDeepLevel

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Filter Manifold DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
  DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology
universe u
namespace DifferentialGeometry.Geometry.Hyperbolic

namespace HyperbolicTruncation

variable {H : FiniteVolumeHyperbolicModel.{u}}

theorem deepHeight_cuspMap_of_height_zero (T : HyperbolicTruncation H) (b : ℝ) (q : Fin T.count)
    {c : CuspHalfSpace} (hc : ¬ 0 < c.2.val 0) : deepHeight T b (T.cuspMap q c) = -b :=
  deepHeight_of_forall_not_mem T b (cuspMap_not_mem_cuspW_of_height_zero T q hc)

theorem height_ge_of_deepHeight_nonneg (T : HyperbolicTruncation H) {b : ℝ} (hb : 2 ≤ b)
    (q : Fin T.count) (c : CuspHalfSpace) (h : 0 ≤ deepHeight T b (T.cuspMap q c)) :
    b ≤ c.2.val 0 := by
  by_cases hc : 0 < c.2.val 0
  · rw [deepHeight_cuspMap T b q hc] at h
    by_cases h1 : 1 ≤ c.2.val 0
    · rw [lam_eq h1] at h
      linarith
    · have := lam_lt_one (not_le.mp h1)
      linarith
  · rw [deepHeight_cuspMap_of_height_zero T b q hc] at h
    linarith

theorem interior_image_subset_deepHeight_neg (T : HyperbolicTruncation H) {b : ℝ} (hb : 0 < b) :
    T.inclusion '' (T.core.interior : Set T.core.Carrier) ⊆ {p | deepHeight T b p < 0} := by
  rintro _ ⟨c, hc, rfl⟩
  have hnot : ∀ i, T.inclusion c ∉ cuspW T i := by
    intro i hi
    obtain ⟨q, -, hq⟩ := hi
    have hmem : T.inclusion c ∈ range T.inclusion ∩ range (T.cuspMap i) :=
      ⟨⟨c, rfl⟩, ⟨q, hq⟩⟩
    rw [T.intersection i] at hmem
    obtain ⟨x₀, hx₀⟩ := hmem
    have hx₀' : T.cuspMap i (x₀, halfZero) = T.inclusion c := hx₀
    rw [T.cusp_zero] at hx₀'
    have hcc : c = T.boundary.torusMap i x₀ := T.embedding.isEmbedding.injective hx₀'.symm
    have hbd : T.core.model.IsBoundaryPoint c := by
      rw [hcc]
      exact T.boundary.boundary_zero i x₀
    exact Set.disjoint_left.mp (T.core.model.disjoint_interior_boundary (M := T.core.Carrier)) hc hbd
  change deepHeight T b _ < 0
  rw [deepHeight_of_forall_not_mem T b hnot]
  linarith

end HyperbolicTruncation

end DifferentialGeometry.Geometry.Hyperbolic
