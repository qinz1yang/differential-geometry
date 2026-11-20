/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.Connected.BicollarComplement
public import DifferentialGeometry.Topology.PiecewiseLinear.AnnulusComplement
public import DifferentialGeometry.Topology.PiecewiseLinear.AnnulusEuler
public import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceCircleBicollar

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsCombinatorialManifold.exists_connected_annulus_complement
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) (hor : IsOrientable 2 K)
    {J U : Set E} (hJ : IsPLSphere 1 J) (hJK : J ⊆ K.space)
    (hnonsep : IsPreconnected (K.space \ J)) (hU : U ∈ 𝓝ˢ[K.space] J) :
    ∃ (R : Geometry.SimplicialComplex ℝ E) (hRfin : R.faces.Finite),
      letI := hRfin.to_subtype
      IsCombinatorialManifoldWithBoundary 2 R ∧ IsOrientable 2 R ∧ IsConnected R.space ∧
      eulerChar R = eulerChar K ∧
      ∃ (W : Set E) (ρ : E × ℝ → E), IsPolyhedron W ∧ W ⊆ K.space ∧ W ⊆ U ∧
        W ∈ 𝓝ˢ[K.space] J ∧ IsPLHomeomorphOn ρ (J ×ˢ Icc (-1 : ℝ) 1) W ∧
        (∀ x ∈ J, ρ (x, 0) = x) ∧ R.space = closure (K.space \ W) ∧
        R.space ⊆ K.space \ J ∧
        (boundaryComplex 2 R).space = ρ '' (J ×ˢ {(-1 : ℝ), 1}) ∧
        W ∩ R.space = ρ '' (J ×ˢ {(-1 : ℝ), 1}) ∧ W ∪ R.space = K.space ∧
        IsPLSphere 1 (ρ '' (J ×ˢ {(-1 : ℝ)})) ∧ IsPLSphere 1 (ρ '' (J ×ˢ {(1 : ℝ)})) ∧
        Disjoint (ρ '' (J ×ˢ {(-1 : ℝ)})) (ρ '' (J ×ˢ {(1 : ℝ)})) := by
  obtain ⟨R, hRfin, hR, hRo, hRχ, W, ρ, hW, hWK, hWU, hWnhds, hρ, hzero,
      hRspace, hRK, hRbd, hmeet, hcover, hJ₀, hJ₁, hdis, hRc⟩ :=
    hK.exists_annulus_complement_of_isOrientable K hor hJ hJK hU
  exact ⟨R, hRfin, hR, hRo, hRc hnonsep, hRχ, W, ρ, hW, hWK, hWU, hWnhds, hρ, hzero,
    hRspace, hRK, hRbd, hmeet, hcover, hJ₀, hJ₁, hdis⟩

end DifferentialGeometry.Topology.PiecewiseLinear
