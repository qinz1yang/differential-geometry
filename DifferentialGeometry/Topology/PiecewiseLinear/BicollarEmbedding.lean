/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.Collar.Bicollar.BicollarNeighborhood
public import DifferentialGeometry.Topology.Embedding.OpenEmbeddingFrontier
public import DifferentialGeometry.Topology.PiecewiseLinear.BicollarManifold
public import DifferentialGeometry.Topology.PiecewiseLinear.PLBallSphere
public import DifferentialGeometry.Topology.PiecewiseLinear.PolyhedronIn
public import DifferentialGeometry.Topology.PiecewiseLinear.PLPolyhedralPieceTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.PolyhedralManifold
public import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceComplement

public section

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

open Classical in
theorem PLPieceIn.isPLHomeomorphOn_euclidean {S : Set (EuclideanSpace ℝ (Fin n))}
    (T : PLPieceIn E n (EuclideanSpace ℝ (Fin n)) S) :
    IsPLHomeomorphOn T.map T.complex.space S := by
  refine ⟨T.bijOn, ?_, ?_⟩
  · have h := T.isPiecewiseAffineOn_chart (chartAt (EuclideanSpace ℝ (Fin n)) 0)
      (chart_mem_atlas _ _)
    simpa [chartAt_self_eq] using h
  · have h := T.isPiecewiseAffineOn_chart_symm (chartAt (EuclideanSpace ℝ (Fin n)) 0)
      (chart_mem_atlas _ _)
    simpa [chartAt_self_eq] using h

open Classical in
theorem IsPolyhedralManifold.exists_simplicialComplex {m n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsPolyhedralManifold (n := n) m S) :
    ∃ K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)),
      K.faces.Finite ∧ K.space = S ∧ IsCombinatorialManifold m K := by
  obtain ⟨T, hT⟩ := hS
  let _ : Finite T.piece.complex.faces := T.piece.finite_faces.to_subtype
  have hf := T.piece.isPLHomeomorphOn_euclidean
  have hpoly : IsPolyhedron S := by
    rw [← hf.image_eq]
    exact T.piece.isPolyhedron_space.image_of_isPiecewiseAffineOn hf.isPiecewiseAffineOn
        hf.bijOn.injOn
  obtain ⟨K, hfinite, hspace⟩ := hpoly.exists_simplicialComplex
  let _ : Finite K.faces := hfinite.to_subtype
  refine ⟨K, hfinite, hspace, hT.of_isPLHomeomorphOn (f := T.piece.map) ?_⟩
  rwa [hspace]

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPolyhedralManifold.not_isPreconnected_compl
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : IsPolyhedralManifold (n := 3) 2 S)
    (hne : S.Nonempty) : ¬IsPreconnected Sᶜ := by
  obtain ⟨K, hfinite, hspace, hK⟩ := hS.exists_simplicialComplex
  let _ : Finite K.faces := hfinite.to_subtype
  rw [← hspace] at hne ⊢
  exact hK.not_isPreconnected_compl K (by simp) hne

theorem IsPolyhedralManifold.exists_connectedComponentIn_pair_compl
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : IsPolyhedralManifold (n := 3) 2 S)
    (hconn : IsConnected S) :
    ∃ a ∈ Sᶜ, ∃ b ∈ Sᶜ,
      let A := connectedComponentIn Sᶜ a
      let B := connectedComponentIn Sᶜ b
      Disjoint A B ∧ A ∪ B = Sᶜ ∧ closure A ∪ closure B = univ ∧
        closure A ∩ closure B = S ∧ frontier A = S ∧ frontier B = S := by
  obtain ⟨K, hfinite, hspace, hK⟩ := hS.exists_simplicialComplex
  let _ : Finite K.faces := hfinite.to_subtype
  rw [← hspace] at hconn ⊢
  exact hK.exists_connectedComponentIn_pair_compl K (by simp) hconn

theorem IsPolyhedralManifold.isTwoSided
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : IsPolyhedralManifold (n := 3) 2 S)
    (hconn : IsConnected S) : Topology.IsTwoSided S := by
  obtain ⟨K, hfinite, hspace, hK⟩ := hS.exists_simplicialComplex
  let _ : Finite K.faces := hfinite.to_subtype
  rw [← hspace] at hconn ⊢
  exact hK.isTwoSided K (by simp) hconn

end DifferentialGeometry.Topology.PiecewiseLinear

end

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [HasGroupoid X (plGroupoid 3)]

theorem IsPolyhedralManifold.exists_twoSidedCollar {S U : Set X}
    (hS : IsPolyhedralManifold (n := 3) 2 S) (htwo : DifferentialGeometry.Topology.IsTwoSided S)
    (hU : U ∈ 𝓝ˢ S) :
    ∃ c : VanKampen.TwoSidedCollarSeparation.TwoSidedCollar (Subtype.val : S → X), Set.range c.toFun ⊆ U := by
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hS.isCompact
  obtain ⟨T, W, C, ρ, hWU, hWS, -, -, hcenter⟩ := hS.exists_bicollar htwo hU
  let f : S × Icc (-1 : ℝ) 1 → X := Subtype.val ∘ ρ
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp ρ.isEmbedding
  have hrange : Set.range f = W := by
    change Set.range (Subtype.val ∘ ρ) = W
    rw [Set.range_comp, ρ.surjective.range_eq, image_univ, Subtype.range_coe]
  have hneighborhood : Set.range f ∈ 𝓝ˢ (Set.range (Subtype.val : S → X)) := by
    simpa only [hrange, Subtype.range_coe] using hWS
  obtain ⟨c, hc⟩ := exists_twoSidedCollar_of_closedInterval zero_lt_one f hf hcenter hneighborhood
  exact ⟨c, hc.trans (hrange.symm ▸ hWU)⟩

theorem IsPolyhedralManifold.isBicollared {S : Set X}
    (hS : IsPolyhedralManifold (n := 3) 2 S)
    (htwo : DifferentialGeometry.Topology.IsTwoSided S) : IsBicollared S := by
  obtain ⟨c, -⟩ := hS.exists_twoSidedCollar htwo (U := univ) Filter.univ_mem
  exact ⟨c⟩

theorem IsPolyhedralManifold.isBicollared_image
    {Y : Type*} [TopologicalSpace Y] {S U : Set X}
    (hS : IsPolyhedralManifold (n := 3) 2 S)
    (htwo : DifferentialGeometry.Topology.IsTwoSided S) (hU : U ∈ 𝓝ˢ S)
    {f : X → Y} (hf : IsOpenEmbedding (fun x : U => f x)) : IsBicollared (f '' S) := by
  obtain ⟨c, hc⟩ := hS.exists_twoSidedCollar htwo hU
  simpa only [Subtype.range_coe] using c.isBicollared_image hc hf

theorem IsPLSphere.isBicollared_image
    {S U : Set (EuclideanSpace ℝ (Fin 3))} (hS : IsPLSphere 2 S)
    (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : ContinuousOn f U) (hinj : InjOn f U) (hSU : S ⊆ U) :
    IsBicollared (f '' S) := by
  have hpoly : IsPolyhedralManifold (n := 3) 2 S := by
    have h := isPolyhedralSphere_chart_symm_image
      (chartAt (EuclideanSpace ℝ (Fin 3)) (0 : EuclideanSpace ℝ (Fin 3)))
      (chart_mem_atlas _ _) hS (by rw [chartAt_self_eq]; exact subset_univ S)
    simpa only [chartAt_self_eq, OpenPartialHomeomorph.refl_symm,
      OpenPartialHomeomorph.refl_apply, image_id] using h.isPolyhedralManifold
  have hneighborhood : U ∈ 𝓝ˢ S :=
    subset_interior_iff_mem_nhdsSet.mp (hU.interior_eq.symm ▸ hSU)
  apply hpoly.isBicollared_image (hpoly.isTwoSided hS.isConnected) hneighborhood
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap hf.domRestrict
    (fun x y hxy => Subtype.ext (hinj x.2 y.2 hxy))
  intro V hV
  change IsOpen ((f ∘ Subtype.val) '' V)
  rw [image_comp]
  apply isOpen_image_of_subset_of_injOn hf hinj (hU.isOpenMap_subtype_val V hV)
  rintro _ ⟨x, _, rfl⟩
  exact x.2

theorem IsPLSphere.isBicollared {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : IsPLSphere 2 S) : IsBicollared S := by
  simpa only [image_id] using hS.isBicollared_image isOpen_univ
    (f := id) continuous_id.continuousOn Function.injective_id.injOn (subset_univ S)

theorem IsPLBall.isBicollared_frontier_image
    {P U : Set (EuclideanSpace ℝ (Fin 3))} (hP : IsPLBall 3 P)
    (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : ContinuousOn f U) (hinj : InjOn f U) (hPU : P ⊆ U) :
    IsBicollared (frontier (f '' P)) := by
  rw [frontier_image_eq_image_frontier hU hf hinj hPU hP.isPolyhedron.isCompact]
  exact hP.isPLSphere_frontier.isBicollared_image hU hf hinj
    (hP.isPolyhedron.isCompact.isClosed.frontier_subset.trans hPU)

theorem IsPLBall.isBicollared_frontier {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : IsPLBall 3 P) : IsBicollared (frontier P) :=
  hP.isPLSphere_frontier.isBicollared

end DifferentialGeometry.Topology.PiecewiseLinear
