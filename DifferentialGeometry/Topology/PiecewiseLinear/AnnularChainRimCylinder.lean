/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.AnnularChainOpenCellCoordinates
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplicesSubcomplex
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.Convex.Visible
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.CategoryTheory.Adhesive.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Maps
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.Data.Nat.Nth
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.MetricSpace.PartitionOfUnity
public import Mathlib.Topology.NatEmbedding
public import Mathlib.Topology.Separation.Connected
public import Mathlib.Topology.Subpath
public import DifferentialGeometry.Topology.PiecewiseLinear.AnnulusTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.AnnularChainRimCoordinates
public import DifferentialGeometry.Topology.PiecewiseLinear.AnnularChainRimIncidence

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Circle" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

variable {φ : E3 → E3} {Pt : ℤ → E3}
  {Dp Dpint J A S T S'' T'' : ℤ → Set E3}
  {Dimg Dbdimg W I : Set E3} {P' : E3}

private theorem tower_annuli_locallyFinite
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P') :
    LocallyFinite (fun i => (Subtype.val : (⋃ j, φ '' A j) → E3) ⁻¹' (φ '' A i)) := by
  intro x
  obtain ⟨i, hi⟩ := mem_iUnion.mp x.property
  have hxI := htw.subsetInterior i (htw.annulus_image_subset i hi)
  have hxD : (x : E3) ∈ Dimg \ (Dbdimg ∪ {P'}) := by
    rw [← htw.annuliEq, image_iUnion]
    exact x.property
  have hxP : (x : E3) ≠ P' := fun h => hxD.2 (Or.inr h)
  obtain ⟨U, hU, hfinite⟩ := htw.locallyFinite x hxI hxP
  refine ⟨Subtype.val ⁻¹' U, continuous_subtype_val.continuousAt.preimage_mem_nhds hU,
    hfinite.subset ?_⟩
  rintro j ⟨y, hyA, hyU⟩
  exact ⟨y, htw.annulus_image_subset j hyA, hyU⟩

theorem IsCanonicalTower.exists_annuli_cylinder_homeomorph
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P') :
    ∃ c : (Circle × ℝ) ≃ₜ ↥(Dimg \ (Dbdimg ∪ {P'})),
      ∀ i : ℤ, range (fun x => (c (x, (i : ℝ)) : E3)) = φ '' J i := by
  classical
  choose e he₀ he₁ using htw.exists_annulus_homeomorph
  obtain ⟨e', hseam, hlevels⟩ := exists_compatible_annulus_homeomorphs e
    (fun i => (he₁ i).trans (he₀ (i + 1)).symm)
  have hinter (i : ℤ) : (φ '' A i) ∩ (φ '' A (i + 1)) =
      range (fun x => (e' i (x, 1) : E3)) := by
    rw [hlevels, he₁, htw.annulus_image_inter_next]
  obtain ⟨c, hc⟩ := exists_annulus_chain_cylinder_homeomorph e' hseam hinter
    (fun _ _ hij => htw.annulus_image_disjoint hij) (tower_annuli_locallyFinite htw)
  have hcover : (⋃ i, φ '' A i) = Dimg \ (Dbdimg ∪ {P'}) := by
    rw [← image_iUnion, htw.annuliEq]
  refine ⟨c.trans (Homeomorph.setCongr hcover), fun i => ?_⟩
  have hval (x : Circle) :
      ((c.trans (Homeomorph.setCongr hcover)) (x, (i : ℝ)) : E3) = e' i (x, 0) := by
    change (c (x, (i : ℝ)) : E3) = e' i (x, 0)
    simpa using hc i x 0
  simp_rw [hval]
  rw [hlevels, he₀]

end DifferentialGeometry.Topology.PiecewiseLinear
