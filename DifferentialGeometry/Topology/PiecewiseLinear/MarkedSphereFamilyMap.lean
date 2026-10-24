/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
import DifferentialGeometry.External.Schoenflies.MatchedArc
import DifferentialGeometry.Topology.Connected.TwoComponentPartition
import DifferentialGeometry.Topology.LoopSpace.UniformSmoothing
import DifferentialGeometry.Topology.PiecewiseLinear.BallPairRelativeGluing
import DifferentialGeometry.Topology.PiecewiseLinear.BallPairSimplex
import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryComplement
import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryMonotonicity
import DifferentialGeometry.Topology.PiecewiseLinear.FiniteGraphCircles
import DifferentialGeometry.Topology.PiecewiseLinear.HoledSphereClosed
import DifferentialGeometry.Topology.PiecewiseLinear.LocallyFinitePLHomeomorphGluing
import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.SurfaceNeighborhood
import DifferentialGeometry.Topology.PiecewiseLinear.PieceInclusion
import DifferentialGeometry.Topology.PiecewiseLinear.MarkedSphereBoundaryExtension

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

open Classical in
theorem IsPLSphere.exists_isPLHomeomorphOn_disk_family
    {ι : Type*} [Finite ι] {S : Set E} {S' : Set F}
    (hS : IsPLSphere 2 S) (hS' : IsPLSphere 2 S')
    {D : ι → Set E} {D' : ι → Set F}
    {q : ι → (Fin 3 → ℝ) → E} {q' : ι → (Fin 3 → ℝ) → F}
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (hq' : ∀ i, IsPLHomeomorphOn (q' i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D' i))
    (hDS : ∀ i, D i ⊆ S) (hD'S' : ∀ i, D' i ⊆ S')
    (hdis : Pairwise fun i j => Disjoint (D i) (D j))
    (hdis' : Pairwise fun i j => Disjoint (D' i) (D' j))
    (i₀ : ι) :
    ∃ G : E → F, IsPLHomeomorphOn G S S' ∧ ∀ i, G '' D i = D' i := by
  classical
  let J : ι → Set E := fun i => q i '' stdSimplexBoundary 2
  let J' : ι → Set F := fun i => q' i '' stdSimplexBoundary 2
  let R : Set E := S \ ⋃ i, (D i \ J i)
  have hJsub : ∀ i, J i ⊆ D i := by
    intro i
    rintro _ ⟨z, hz, rfl⟩
    exact (hq i).bijOn.mapsTo hz.1
  have hJpoly : ∀ i, IsPolyhedron (J i) := fun i =>
    ((hq i).isPLSphere_image_stdSimplexBoundary (n := 1)).isPolyhedron
  have hJR : ∀ i, J i ⊆ R := by
    intro i x hx
    refine ⟨hDS i (hJsub i hx), ?_⟩
    intro hxhole
    obtain ⟨j, hxj⟩ := mem_iUnion.mp hxhole
    by_cases hij : j = i
    · subst j
      exact hxj.2 hx
    · exact disjoint_left.mp (hdis hij) hxj.1 (hJsub i hx)
  obtain ⟨φ, hφ⟩ :=
    (hq i₀).isPLSphere_image_stdSimplexBoundary.exists_isPLHomeomorphOn
      (hq' i₀).isPLSphere_image_stdSimplexBoundary
  obtain ⟨G₀, hG₀, -, hG₀J, -⟩ :=
    hS.exists_isPLHomeomorphOn_holed hS' hq hq' hDS hD'S' hdis hdis' i₀ hφ
  have hG₀Ji : ∀ i, IsPLHomeomorphOn G₀ (J i) (J' i) := by
    intro i
    have h := hG₀.restrict (hJpoly i) (hJR i)
    rwa [hG₀J i] at h
  choose f hf hfeq using fun i =>
    exists_isPLHomeomorphOn_extension_of_stdSimplexBoundary (hq i) (hq' i) (hG₀Ji i)
  have hmatch : ∀ i, EqOn G₀ (f i) (J i) := fun i => (hfeq i).symm
  obtain ⟨G, hG, -, hGD⟩ := hS.exists_isPLHomeomorphOn_glue_holed_disks
    hS' hq hq' hDS hD'S' hdis hdis' hG₀ hf hmatch
  exact ⟨G, hG, fun i => (hGD i).image_eq.trans (hf i).image_eq⟩

end DifferentialGeometry.Topology.PiecewiseLinear
