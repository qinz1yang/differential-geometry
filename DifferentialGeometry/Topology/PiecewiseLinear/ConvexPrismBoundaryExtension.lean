/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.ConeExtension
public import DifferentialGeometry.Topology.PiecewiseLinear.ConvexCone
public import DifferentialGeometry.Topology.PiecewiseLinear.PLPath
public import DifferentialGeometry.Topology.PiecewiseLinear.PolytopeBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.Product

@[expose] public section

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

theorem exists_isPLHomeomorphOn_of_convex_frontier
    {C : Set E} {D : Set F} (hC : Convex ℝ C) (hD : Convex ℝ D)
    (hCc : IsCompact C) (hDc : IsCompact D)
    (hCf : IsPolyhedron (frontier C)) (hDf : IsPolyhedron (frontier D))
    {p : E} {q : F} (hp : p ∈ interior C) (hq : q ∈ interior D)
    {f : E → F} (hf : IsPLHomeomorphOn f (frontier C) (frontier D)) :
    ∃ g : E → F, IsPLHomeomorphOn g C D ∧ EqOn g f (frontier C) ∧ g p = q ∧
      ∀ z ∈ frontier C, ∀ s ∈ Icc (0 : ℝ) 1,
        g (p + s • (z - p)) = q + s • (f z - q) := by
  classical
  obtain ⟨K, hKfin, hKspace⟩ := hCf.exists_simplicialComplex
  obtain ⟨L, hLfin, hLspace⟩ := hDf.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  let _ : Finite L.faces := hLfin.to_subtype
  let hK := isConeBase_of_space_subset_frontier_convex hC hCc.isClosed hp K hKspace.le
  let hL := isConeBase_of_space_subset_frontier_convex hD hDc.isClosed hq L hLspace.le
  have hKC : (coneComplex hK).space = C :=
    coneComplex_space_eq_of_convex hC hCc (interior_subset hp) hK hKspace
  have hLD : (coneComplex hL).space = D :=
    coneComplex_space_eq_of_convex hD hDc (interior_subset hq) hL hLspace
  have hf' : IsPLHomeomorphOn f K.space L.space := by
    rw [hKspace, hLspace]
    exact hf
  obtain ⟨g, hg, hgf, hgp, hgr⟩ := exists_isPLHomeomorphOn_coneComplex hK hL hf'
  rw [hKC, hLD] at hg
  rw [hKspace] at hgf hgr
  exact ⟨g, hg, hgf, hgp, fun z hz s hs => hgr z hz s hs.1 hs.2⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem exists_isPLHomeomorphOn_prism_fixed_axis
    {P : Set E} (hP : IsHPolytope P) {p : E} (hp : p ∈ interior P)
    {f : E × ℝ → E × ℝ}
    (hf : IsPLHomeomorphOn f (frontier (P ×ˢ Icc (0 : ℝ) 1))
      (frontier (P ×ˢ Icc (0 : ℝ) 1)))
    (hf0 : f (p, 0) = (p, 0)) (hf1 : f (p, 1) = (p, 1)) :
    ∃ g : E × ℝ → E × ℝ,
      IsPLHomeomorphOn g (P ×ˢ Icc (0 : ℝ) 1) (P ×ˢ Icc (0 : ℝ) 1) ∧
      EqOn g f (frontier (P ×ˢ Icc (0 : ℝ) 1)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, g (p, t) = (p, t) := by
  have hQ : IsHPolytope (P ×ˢ Icc (0 : ℝ) 1) := hP.prod isHPolytope_Icc
  have hq : (p, (1 / 2 : ℝ)) ∈ interior (P ×ˢ Icc (0 : ℝ) 1) := by
    rw [interior_prod_eq, interior_Icc]
    exact ⟨hp, by norm_num⟩
  obtain ⟨g, hg, hgf, -, hgr⟩ := exists_isPLHomeomorphOn_of_convex_frontier
    hQ.convex hQ.convex hQ.isCompact hQ.isCompact
    hQ.isPolyhedron_frontier hQ.isPolyhedron_frontier hq hq hf
  have hend : ∀ a ∈ ({0, 1} : Set ℝ), (p, a) ∈ frontier (P ×ˢ Icc (0 : ℝ) 1) := by
    intro a ha
    rw [frontier_prod_eq, hP.isClosed.closure_eq, frontier_Icc zero_le_one]
    exact Or.inl ⟨interior_subset hp, ha⟩
  refine ⟨g, hg, hgf, fun t ht => ?_⟩
  rcases le_total t (1 / 2) with htle | htle
  · have hs : 1 - 2 * t ∈ Icc (0 : ℝ) 1 := by
      constructor <;> linarith [ht.1]
    have h := hgr (p, 0) (hend 0 (Or.inl rfl)) (1 - 2 * t) hs
    rw [hf0] at h
    have heq : (p, (1 / 2 : ℝ)) + (1 - 2 * t) •
        ((p, (0 : ℝ)) - (p, (1 / 2 : ℝ))) = (p, t) := by
      apply Prod.ext
      · simp
      · dsimp
        ring
    simpa only [heq] using h
  · have hs : 2 * t - 1 ∈ Icc (0 : ℝ) 1 := by
      constructor <;> linarith [ht.2]
    have h := hgr (p, 1) (hend 1 (Or.inr rfl)) (2 * t - 1) hs
    rw [hf1] at h
    have heq : (p, (1 / 2 : ℝ)) + (2 * t - 1) •
        ((p, (1 : ℝ)) - (p, (1 / 2 : ℝ))) = (p, t) := by
      apply Prod.ext
      · simp
      · dsimp
        ring
    simpa only [heq] using h

end DifferentialGeometry.Topology.PiecewiseLinear
