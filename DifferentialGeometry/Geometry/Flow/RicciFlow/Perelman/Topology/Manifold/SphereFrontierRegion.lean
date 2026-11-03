module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import DifferentialGeometry.Topology.Manifold.FiniteCollarBoundaryAtlas
public import DifferentialGeometry.Topology.Manifold.SmoothBicollar

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set Manifold Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

theorem exists_smoothBoundaryAtlas_of_sphere_frontier
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [T2Space M]
    {ι : Type*} [Finite ι] {W : Set M}
    (e : ι → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M)
    (_hW : IsCompact W) (hreg : closure (interior W) = W)
    (hfront : frontier W = ⋃ i, range (e i))
    (he : ∀ i, IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (e i))
    (hpair : Pairwise (fun i j => Disjoint (range (e i)) (range (e j)))) :
    ∃ C : SmoothBoundaryAtlas (𝓡 3) 3 W,
      ∀ x : W, C.ambientChart x x.val 0 = 0 ↔ x.val ∈ frontier W := by
  let d (i : ι) : SmoothTwoSidedCollar (𝓡 2) (𝓡 3) (e i) :=
    Classical.choice (exists_smoothTwoSidedCollar_of_smoothSphereEmbedding (e i) (he i))
  let e' : ι → PartialDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) M ∞ :=
    fun i => (d i).toPartialDiffeomorph
  have hzero : ∀ i q, (q, (0 : ℝ)) ∈ (e' i).source := by
    intro i q
    rw [(d i).toPartialDiffeomorph_source]
    exact ⟨mem_univ _, neg_lt_zero.mpr (d i).radius_pos, (d i).radius_pos⟩
  have hvalue (i : ι) (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      e' i (q, 0) = e i q := by
    let t : symmetricOpenInterval (d i).radius :=
      ⟨0, neg_lt_zero.mpr (d i).radius_pos, (d i).radius_pos⟩
    have h := (d i).toPartialDiffeomorph_apply (q, t)
    exact h.trans ((d i).toFun_zero q)
  have hrange (i : ι) : range (fun q => e' i (q, 0)) = range (e i) := by
    apply congrArg range
    funext q
    exact hvalue i q
  have hdisjoint : Pairwise (fun i j => Disjoint
      (range (fun q => e' i (q, 0))) (range (fun q => e' j (q, 0)))) := by
    intro i j hij
    rw [hrange i, hrange j]
    exact hpair hij
  have hfront' : frontier W ⊆ ⋃ i, range (fun q => e' i (q, 0)) := by
    rw [hfront]
    intro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i, by rw [hrange i]; exact hxi⟩
  exact exists_smoothBoundaryAtlas_of_finite_disjoint_collars e' hzero hdisjoint hreg hfront'

end DifferentialGeometry.Topology.Manifold
