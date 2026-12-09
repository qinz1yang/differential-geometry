/-
Copyright (c) 2026 Yuan Liao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuan Liao
-/
module

public import DifferentialGeometry.Topology.Collar.Bicollar.BicollaredComplement
public import DifferentialGeometry.Topology.MetricSpace.BoundedFrontier
public import DifferentialGeometry.Topology.PiecewiseLinear.CombinatorialSolidTorus
public import DifferentialGeometry.Topology.PiecewiseLinear.ExistsGeneralPositionSolidTorusRelative
public import DifferentialGeometry.Topology.PiecewiseLinear.PLSchoenflies
public import DifferentialGeometry.Topology.PiecewiseLinear.SolidTorusProduct
public import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceComplement
public import DifferentialGeometry.Topology.PiecewiseLinear.TorusSubsurfaceCarrier
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonsingular
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.Geometry.Euclidean.Inversion.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.MetricSpace.PartitionOfUnity
public import Mathlib.Topology.NatEmbedding

public section

section NeighborhoodSolidTorusBody

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_cyclic_derivedNeighborhoodCell_decomposition_disjoint
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hLK : L.faces ⊆ K.faces)
    (hL : IsCombinatorialManifold 1 L) (hconn : IsConnected L.space) :
    ∃ n : ℕ, 3 ≤ n ∧ ∃ e : Fin n ≃ L.faces,
      (⋃ i, (derivedNeighborhoodCell K (e i).val).space) = (derivedNeighborhood K L).space ∧
      (∀ i, IsPLBall 3 (derivedNeighborhoodCell K (e i).val).space) ∧
      (∀ i j, i ≠ j →
        (((derivedNeighborhoodCell K (e i).val).space ∩
          (derivedNeighborhoodCell K (e j).val).space).Nonempty ↔
            (SimpleGraph.cycleGraph n).Adj i j) ∧
        ((SimpleGraph.cycleGraph n).Adj i j →
          IsPLBall 2 ((derivedNeighborhoodCell K (e i).val).space ∩
            (derivedNeighborhoodCell K (e j).val).space) ∧
          (derivedNeighborhoodCell K (e i).val).space ∩
            (derivedNeighborhoodCell K (e j).val).space ⊆
              (boundaryComplex 3 (derivedNeighborhoodCell K (e i).val)).space ∧
          (derivedNeighborhoodCell K (e i).val).space ∩
            (derivedNeighborhoodCell K (e j).val).space ⊆
              (boundaryComplex 3 (derivedNeighborhoodCell K (e j).val)).space)) ∧
      (∀ i j, i ≠ j → ¬ (SimpleGraph.cycleGraph n).Adj i j →
        Disjoint (derivedNeighborhoodCell K (e i).val).space
          (derivedNeighborhoodCell K (e j).val).space) ∧
      ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
        Disjoint ((derivedNeighborhoodCell K (e i).val).space ∩
          (derivedNeighborhoodCell K (e j).val).space)
          (derivedNeighborhoodCell K (e k).val).space := by
  obtain ⟨n, hn, e, hcover, hball, hpair⟩ :=
    exists_cyclic_derivedNeighborhoodCell_decomposition K L hK hLK hL hconn
  refine ⟨n, hn, e, hcover, hball, hpair, ?_, ?_⟩
  · intro i j hij hnot
    exact disjoint_left.mpr fun x hxi hxj => hnot ((hpair i j hij).1.mp ⟨x, hxi, hxj⟩)
  · intro i j k hij hik hjk
    exact disjoint_derivedNeighborhoodCell_inter_of_card_le_two K L hLK
      (fun s hs => hL.card_le L hs) (e i).property (e j).property (e k).property
      (fun h => hij (e.injective (Subtype.ext h)))
      (fun h => hik (e.injective (Subtype.ext h)))
      (fun h => hjk (e.injective (Subtype.ext h)))

open Classical in
theorem isCombinatorialSolidTorus_derivedNeighborhood_of_isOrientable
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hLK : L.faces ⊆ K.faces)
    (hL : IsCombinatorialManifold 1 L) (hconn : IsConnected L.space)
    (hor : @IsOrientable E _ _ 3 (derivedNeighborhood K L)
      (derivedNeighborhood_faces_finite K L).to_subtype) :
    IsCombinatorialSolidTorus (derivedNeighborhood K L).space := by
  let _ : Finite (derivedNeighborhood K L).faces :=
    (derivedNeighborhood_faces_finite K L).to_subtype
  obtain ⟨f, hf⟩ := exists_cylindricalDiagram_derivedNeighborhood_circle K L hK hLK hL hconn
  have htor := hf.isTopologicalSolidTorus_of_isOrientable (isPLBall_stdSimplex 2)
    (derivedNeighborhood K L) (hK.derivedNeighborhood L) hor
  obtain ⟨n, hn, e, hcover, hball, hpair, _, _⟩ :=
    exists_cyclic_derivedNeighborhoodCell_decomposition_disjoint K L hK hLK hL hconn
  exact ⟨htor, n, hn, fun i => derivedNeighborhoodCell K (e i).val,
    fun i => derivedNeighborhoodCell_faces_finite K (e i).val, hcover, hball, hpair⟩

open Classical in
theorem isCombinatorialSolidTorus_derivedNeighborhood_circle
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hLK : L.faces ⊆ K.faces)
    (hL : IsCombinatorialManifold 1 L) (hconn : IsConnected L.space) (hor : IsOrientable 3 K) :
    IsCombinatorialSolidTorus (derivedNeighborhood K L).space := by
  obtain ⟨horN, _⟩ := exists_cylindricalDiagram_isOrientable_derivedNeighborhood_circle
    K L hK hLK hL hconn hor
  exact isCombinatorialSolidTorus_derivedNeighborhood_of_isOrientable K L hK hLK hL hconn horN

end DifferentialGeometry.Topology.PiecewiseLinear

end NeighborhoodSolidTorusBody

section ExtensionRegionsBody

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem isConnected_interior_space_and_compl {XK : Geometry.SimplicialComplex ℝ E3}
    (hfin : XK.faces.Finite) (hX : IsCombinatorialManifoldWithBoundary 3 XK)
    (hc : IsConnected (frontier XK.space)) (hint : (interior XK.space).Nonempty) :
    IsConnected (interior XK.space) ∧ IsConnected XK.spaceᶜ ∧
      frontier XK.space ⊆ closure (interior XK.space) := by
  classical
  let _ : Finite XK.faces := hfin.to_subtype
  let BX := @boundaryComplex _ _ _ (Classical.decEq _) (2 + 1) XK
  have hFr : frontier XK.space = BX.space := frontier_space_eq_boundaryComplex_space hX
  let _ : Finite BX.faces := ((Set.toFinite XK.faces).subset fun _ hs => by exact hs.1).to_subtype
  have hBman : IsCombinatorialManifold 2 BX := isCombinatorialManifold_boundaryComplex XK hX
  have hconnB : IsConnected BX.space := hFr ▸ hc
  obtain ⟨a, ha, b, hb, hdis, hunion, -, -, hfa, hfb⟩ :=
    hBman.exists_connectedComponentIn_pair_compl BX finrank_euclideanSpace_fin hconnB
  rw [← hFr] at ha hb hdis hunion hfa hfb
  have hXc : IsClosed XK.space := (isPolyhedron_space XK).isClosed
  have hcomp : (frontier XK.space)ᶜ = interior XK.space ∪ XK.spaceᶜ :=
    compl_frontier_eq_interior_union_compl hXc
  have hXcne : XK.spaceᶜ.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hne
    exact NormedSpace.unbounded_univ ℝ E3 (hne ▸ (isPolyhedron_space XK).isCompact.isBounded)
  have hdisj : Disjoint (interior XK.space) XK.spaceᶜ :=
    disjoint_compl_right.mono_left interior_subset
  have hsplit : ∀ c : E3, connectedComponentIn (frontier XK.space)ᶜ c ⊆ interior XK.space ∨
      connectedComponentIn (frontier XK.space)ᶜ c ⊆ XK.spaceᶜ := fun c =>
    isPreconnected_connectedComponentIn.subset_or_subset isOpen_interior hXc.isOpen_compl hdisj
      ((connectedComponentIn_subset _ _).trans hcomp.subset)
  have hkey : ∀ c ∈ (frontier XK.space)ᶜ, ∀ d ∈ (frontier XK.space)ᶜ,
      connectedComponentIn (frontier XK.space)ᶜ c ∪ connectedComponentIn (frontier XK.space)ᶜ d =
        (frontier XK.space)ᶜ →
      frontier (connectedComponentIn (frontier XK.space)ᶜ c) = frontier XK.space →
      connectedComponentIn (frontier XK.space)ᶜ c ⊆ interior XK.space →
      connectedComponentIn (frontier XK.space)ᶜ d ⊆ XK.spaceᶜ →
      IsConnected (interior XK.space) ∧ IsConnected XK.spaceᶜ ∧
        frontier XK.space ⊆ closure (interior XK.space) := by
    intro c hc d hd hcd hfc hcI hdX
    have hI : interior XK.space = connectedComponentIn (frontier XK.space)ᶜ c := by
      refine Subset.antisymm (fun y hy => ?_) hcI
      have hyS : y ∈ (frontier XK.space)ᶜ := by
        rw [hcomp]
        exact Or.inl hy
      rw [← hcd] at hyS
      exact hyS.resolve_right fun h => disjoint_left.mp hdisj hy (hdX h)
    have hXcomp : XK.spaceᶜ = connectedComponentIn (frontier XK.space)ᶜ d := by
      refine Subset.antisymm (fun y hy => ?_) hdX
      have hyS : y ∈ (frontier XK.space)ᶜ := by
        rw [hcomp]
        exact Or.inr hy
      rw [← hcd] at hyS
      exact hyS.resolve_left fun h => disjoint_left.mp hdisj (hcI h) hy
    refine ⟨hI ▸ isConnected_connectedComponentIn_iff.mpr hc,
      hXcomp ▸ isConnected_connectedComponentIn_iff.mpr hd, ?_⟩
    exact hfc.symm.subset.trans (frontier_subset_closure.trans (closure_mono hcI))
  rcases hsplit a with haI | haX <;> rcases hsplit b with hbI | hbX
  · exfalso
    obtain ⟨z, hz⟩ := hXcne
    have hzS : z ∈ (frontier XK.space)ᶜ := by
      rw [hcomp]
      exact Or.inr hz
    rw [← hunion] at hzS
    rcases hzS with h | h
    · exact hz (interior_subset (haI h))
    · exact hz (interior_subset (hbI h))
  · exact hkey a ha b hb hunion hfa haI hbX
  · exact hkey b hb a ha (by rw [union_comm]; exact hunion) hfb hbI haX
  · exfalso
    obtain ⟨z, hz⟩ := hint
    have hzS : z ∈ (frontier XK.space)ᶜ := by
      rw [hcomp]
      exact Or.inl hz
    rw [← hunion] at hzS
    rcases hzS with h | h
    · exact haX h (interior_subset hz)
    · exact hbX h (interior_subset hz)

theorem closure_subset_of_frontier_subset_of_isConnected_compl {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] {X D : Set E}
    (hX : Bornology.IsBounded X) (hXc : IsConnected Xᶜ) (hD : Bornology.IsBounded D)
    (hfr : frontier D ⊆ X) : closure D ⊆ X :=
  DifferentialGeometry.Topology.closure_subset_of_frontier_subset_of_isPreconnected_compl
    hX hD hXc.isPreconnected hfr

theorem IsCompact.exists_mem_frontier_dist_le_dist {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {B : Set E} (hB : IsCompact B) {x : E} (hx : x ∈ B)
    (y : E) : ∃ z ∈ frontier B, dist x y ≤ dist z y := by
  obtain ⟨u, hu, c, hc, hxy⟩ : ∃ u : E, u ≠ 0 ∧ ∃ c : ℝ, 0 ≤ c ∧ x - y = c • u := by
    by_cases h : x = y
    · obtain ⟨u, hu⟩ := exists_ne (0 : E)
      exact ⟨u, hu, 0, le_rfl, by rw [h, sub_self, zero_smul]⟩
    · exact ⟨x - y, sub_ne_zero.mpr h, 1, zero_le_one, (one_smul ℝ _).symm⟩
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  obtain ⟨R, hR⟩ := hB.isBounded.exists_norm_le
  have hTsub : {t : ℝ | 0 ≤ t ∧ x + t • u ∈ B} ⊆ Icc 0 ((R + ‖x‖) / ‖u‖) := by
    rintro t ⟨ht0, htB⟩
    refine ⟨ht0, ?_⟩
    rw [le_div_iff₀ hpos]
    have h1 := hR _ htB
    have h2 : ‖t • u‖ ≤ ‖x + t • u‖ + ‖x‖ := by
      calc ‖t • u‖ = ‖(x + t • u) - x‖ := by rw [add_sub_cancel_left]
        _ ≤ ‖x + t • u‖ + ‖x‖ := norm_sub_le _ _
    rw [norm_smul, Real.norm_of_nonneg ht0] at h2
    linarith
  have hTc : IsCompact {t : ℝ | 0 ≤ t ∧ x + t • u ∈ B} := by
    refine isCompact_Icc.of_isClosed_subset ?_ hTsub
    exact isClosed_Ici.inter (hB.isClosed.preimage (by fun_prop))
  obtain ⟨t, ⟨ht0, htB⟩, htmax⟩ := hTc.exists_isGreatest ⟨0, le_rfl, by simpa using hx⟩
  refine ⟨x + t • u, ⟨subset_closure htB, fun hint => ?_⟩, ?_⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hint
    have hs : 0 < ε / (2 * ‖u‖) := by positivity
    have hdiff : x + (t + ε / (2 * ‖u‖)) • u - (x + t • u) = (ε / (2 * ‖u‖)) • u := by
      rw [add_smul]
      abel
    have hmem : x + (t + ε / (2 * ‖u‖)) • u ∈ B := by
      apply interior_subset
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hs.le,
        div_mul_eq_mul_div, mul_div_mul_right _ _ hpos.ne']
      linarith
    have hle := htmax ⟨by linarith, hmem⟩
    linarith
  · have hzy : x + t • u - y = (c + t) • u := by
      rw [add_smul, ← hxy]
      abel
    rw [dist_eq_norm, dist_eq_norm, hxy, hzy, norm_smul, norm_smul, Real.norm_of_nonneg hc,
      Real.norm_of_nonneg (by linarith)]
    nlinarith [norm_nonneg u]

theorem IsCompact.exists_mem_frontier_pair_dist_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {B : Set E} (hB : IsCompact B) {x y : E} (hx : x ∈ B)
    (hy : y ∈ B) : ∃ z ∈ frontier B, ∃ z' ∈ frontier B, dist x y ≤ dist z z' := by
  obtain ⟨z, hz, hxz⟩ := IsCompact.exists_mem_frontier_dist_le_dist hB hx y
  obtain ⟨z', hz', hyz⟩ := IsCompact.exists_mem_frontier_dist_le_dist hB hy z
  exact ⟨z', hz', z, hz, hxz.trans ((dist_comm z y).le.trans hyz)⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end ExtensionRegionsBody

section SolidTorusFillingBody

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsTopologicalSolidTorus.isConnected_frontier
    {T : Set (EuclideanSpace ℝ (Fin 3))} (hT : IsTopologicalSolidTorus T)
    (hclosed : IsClosed T) : IsConnected (frontier T) := by
  obtain ⟨φ⟩ := hT.nonempty_homeomorph_frontier hclosed
  let _ : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isConnected_iff_connectedSpace.mp
      (isConnected_sphere (by rw [← Module.finrank_eq_rank]; simp) 0 zero_le_one)
  exact isConnected_iff_connectedSpace.mpr (φ.connectedSpace_iff.mpr inferInstance)

theorem IsTopologicalSolidTorus.interior_nonempty
    {T : Set (EuclideanSpace ℝ (Fin 3))} (hT : IsTopologicalSolidTorus T) :
    (interior T).Nonempty := by
  obtain ⟨φ⟩ := hT
  obtain ⟨z, hz⟩ : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  let v : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨0, by simp⟩
  exact ⟨φ.symm (v, ⟨z, hz⟩),
    mem_interior_of_homeomorph_closedBall_prod_sphere φ v ⟨z, hz⟩ (by simp [v])⟩

theorem IsTopologicalSolidTorus.isConnected_compl_of_combinatorial_manifold
    {K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))} [Finite K.faces]
    (hT : IsTopologicalSolidTorus K.space)
    (hK : IsCombinatorialManifoldWithBoundary 3 K) : IsConnected K.spaceᶜ := by
  exact (isConnected_interior_space_and_compl (Set.toFinite K.faces) hK
    (hT.isConnected_frontier (isPolyhedron_space K).isClosed) hT.interior_nonempty).2.1

theorem IsTopologicalSolidTorus.exists_isPLBall_subset_of_sphere
    {K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))} [Finite K.faces]
    (hT : IsTopologicalSolidTorus K.space)
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : IsPLSphere 2 S) (hST : S ⊆ K.space) :
    ∃ B : Set (EuclideanSpace ℝ (Fin 3)), IsPLBall 3 B ∧ frontier B = S ∧ B ⊆ K.space := by
  obtain ⟨B, hB, hfront, -⟩ := hS.exists_isPLBall_frontier_eq
  refine ⟨B, hB, hfront, ?_⟩
  exact DifferentialGeometry.Topology.subset_of_isCompact_of_frontier_subset_of_isPreconnected_compl
    hB.isPolyhedron.isCompact (isPolyhedron_space K).isCompact
    (hT.isConnected_compl_of_combinatorial_manifold hK).isPreconnected (hfront ▸ hST)

end DifferentialGeometry.Topology.PiecewiseLinear

end SolidTorusFillingBody

section ModelTorusTraceCarryingBody

open Set Topology
open scoped ContinuousMap

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  {u : E3 → Y} {T : Set Y} [Nontrivial (integralSingularHomology 1 T)]
  {ι : Type*} [Finite ι] {Θ : Set E3} {J : ι → Set E3}

theorem IsPLTorus.exists_surjective_circle_image (hΘ : IsPLTorus Θ)
    (hJ : ∀ i, IsPLSphere 1 (J i)) (hJΘ : ∀ i, J i ⊆ Θ)
    (hdis : Pairwise fun i j => Disjoint (J i) (J j))
    (hu : ContinuousOn u Θ) (hui : InjOn u Θ) (hΘT : u '' Θ ⊆ T)
    (hcarry : CarriesFirstHomologyOnto (u '' ⋃ i, J i) T) :
    ∃ i, IsPreconnected (Θ \ J i) ∧ CarriesFirstHomologyOnto (u '' J i) T := by
  rcases hΘ.carriesFirstHomologyOnto_or_subsingleton_of_iUnion hJ hJΘ hdis hu hui hΘT
      hcarry with hsome | htriv
  · exact hsome
  · obtain ⟨a, b, hab⟩ := exists_pair_ne (integralSingularHomology 1 T)
    exact (hab (@Subsingleton.elim _ htriv a b)).elim

theorem IsPLTorus.circle_separates_of_zero_image (hΘ : IsPLTorus Θ)
    (hJ : ∀ i, IsPLSphere 1 (J i)) (hJΘ : ∀ i, J i ⊆ Θ)
    (hdis : Pairwise fun i j => Disjoint (J i) (J j))
    (hu : ContinuousOn u Θ) (hui : InjOn u Θ) (hΘT : u '' Θ ⊆ T)
    (hcarry : CarriesFirstHomologyOnto (u '' ⋃ i, J i) T) (i : ι)
    (hiT : u '' J i ⊆ T)
    (hzero : integralSingularHomologyMap 1
      (⟨inclusion hiT, continuous_inclusion hiT⟩ : C(u '' J i, T)) = 0) :
    ¬ IsPreconnected (Θ \ J i) := by
  intro hsep
  obtain ⟨k, hksep, hkcarry⟩ :=
    hΘ.exists_surjective_circle_image hJ hJΘ hdis hu hui hΘT hcarry
  have hicarry : CarriesFirstHomologyOnto (u '' J i) T := by
    by_cases hik : i = k
    · simpa only [hik] using hkcarry
    · exact hΘ.carriesFirstHomologyOnto_image_of_disjoint
        (hJ k) (hJΘ k) (hJ i) (hJΘ i) (hdis hik) hksep hsep hu hui hΘT hkcarry
  obtain ⟨z, hz⟩ := exists_ne (0 : integralSingularHomology 1 T)
  obtain ⟨a, ha⟩ := hicarry.2 hiT z
  rw [hzero, LinearMap.zero_apply] at ha
  exact hz ha.symm

theorem IsPLTorus.exists_disk_of_nullhomotopic_image_circle_disjoint_carrier
    (hΘ : IsPLTorus Θ) (hJ : ∀ i, IsPLSphere 1 (J i)) (hJΘ : ∀ i, J i ⊆ Θ)
    (hdis : Pairwise fun i j => Disjoint (J i) (J j))
    (hu : ContinuousOn u Θ) (hui : InjOn u Θ) (hΘT : u '' Θ ⊆ T)
    (hcarry : CarriesFirstHomologyOnto (u '' ⋃ i, J i) T)
    {C : Set E3} (hC : IsPLSphere 1 C) (hCΘ : C ⊆ Θ)
    (hCJ : ∀ i, Disjoint C (J i))
    (hnull : (⟨inclusion ((image_mono hCΘ).trans hΘT), continuous_inclusion _⟩ :
      C(u '' C, T)).Nullhomotopic) :
    ∃ (D : Set E3) (q : (Fin 3 → ℝ) → E3),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ D ⊆ Θ ∧
        C = q '' stdSimplexBoundary 2 := by
  let F : Option ι → Set E3 := fun i => i.elim C J
  have hF : ∀ i, IsPLSphere 1 (F i) := by
    intro i
    cases i with
    | none => exact hC
    | some i => exact hJ i
  have hFΘ : ∀ i, F i ⊆ Θ := by
    intro i
    cases i with
    | none => exact hCΘ
    | some i => exact hJΘ i
  have hFd : Pairwise fun i j => Disjoint (F i) (F j) := by
    intro i j hij
    cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some j => exact hCJ j
    | some i =>
      cases j with
      | none => exact (hCJ i).symm
      | some j => exact hdis (fun h => hij (congrArg Option.some h))
  have hJF : (⋃ i, J i) ⊆ ⋃ i, F i := by
    intro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨some i, hxi⟩
  have hFT : u '' (⋃ i, F i) ⊆ T :=
    (image_mono (iUnion_subset hFΘ)).trans hΘT
  have hzero := integralSingularHomologyMap_nullhomotopic 1 one_ne_zero hnull
  apply hΘ.exists_isPLHomeomorphOn_disk_of_not_isPreconnected_sdiff hC hCΘ
  exact hΘ.circle_separates_of_zero_image hF hFΘ hFd hu hui hΘT
    (hcarry.mono (image_mono hJF) hFT) none ((image_mono hCΘ).trans hΘT) hzero

end DifferentialGeometry.Topology.PiecewiseLinear

end ModelTorusTraceCarryingBody
