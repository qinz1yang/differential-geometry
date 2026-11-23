/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.InwardPushStages
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellOn
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellEmbeddingTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellOnBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellPairMap
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellPullback

@[expose] public section

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

open Classical in
theorem exists_isPLHomeomorphOn_extension_of_frontier_disk
    {P Q D D' : Set E3} (hP : IsPLBall 3 P) (hQ : IsPLBall 3 Q)
    (hD : IsPLBall 2 D) (hDP : D ⊆ frontier P)
    {g : E3 → E3} (hg : IsPLHomeomorphOn g D D') (hD'Q : D' ⊆ frontier Q) :
    ∃ F : E3 → E3, IsPLHomeomorphOn F P Q ∧ EqOn F g D := by
  let _ : DecidableEq E3 := Classical.decEq _
  obtain ⟨K, hKfin, hKP⟩ := hP.isPolyhedron.exists_simplicialComplex
  obtain ⟨L, hLfin, hLQ⟩ := hQ.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  let _ : Finite L.faces := hLfin.to_subtype
  have hK : IsPLBall 3 K.space := hKP.symm ▸ hP
  have hL : IsPLBall 3 L.space := hLQ.symm ▸ hQ
  have hDK : D ⊆ (boundaryComplex 3 K).space := by
    rw [← frontier_space_eq_boundaryComplex_space hK.isCombinatorialManifoldWithBoundary, hKP]
    exact hDP
  have hD'L : D' ⊆ (boundaryComplex 3 L).space := by
    rw [← frontier_space_eq_boundaryComplex_space hL.isCombinatorialManifoldWithBoundary, hLQ]
    exact hD'Q
  obtain ⟨F, hF, hFg⟩ :=
    exists_isPLHomeomorphOn_eqOn_disk_of_boundaryComplex K L hK hL hD hDK hg hD'L
  exact ⟨F, by rwa [hKP, hLQ] at hF, hFg⟩

variable {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace E3 M₁]
  [TopologicalSpace M₂] [ChartedSpace E3 M₂]

theorem exists_isPLHomeomorphInto_extension_of_boundary_disk
    {P PB : Set M₁} {Q QB : Set M₂} {D J : Set M₁}
    (hP : IsPLCellOn 3 P PB) (hQ : IsPLCellOn 3 Q QB)
    (hD : IsPLCellOn 2 D J) (hDP : D ⊆ PB)
    {g : M₁ → M₂} (hg : IsPLHomeomorphInto 3 g D) (hgD : g '' D ⊆ QB) :
    ∃ F : M₁ → M₂, IsPLHomeomorphInto 3 F P ∧ F '' P = Q ∧ EqOn F g D := by
  have hDP' := hDP.trans hP.boundary_subset
  have hgD' := hgD.trans hQ.boundary_subset
  obtain ⟨A, r, u, hr, hu, rfl, rfl⟩ := hP
  obtain ⟨B, s, v, hs, hv, rfl, rfl⟩ := hQ
  let DA := Function.invFunOn u A '' D
  let DB := Function.invFunOn v B '' (g '' D)
  have huinv := hu.injOn.bijOn_image.invOn_invFunOn
  have hvinv := hv.injOn.bijOn_image.invOn_invFunOn
  have hDAA : DA ⊆ A := by
    rintro _ ⟨x, hx, rfl⟩
    exact hu.injOn.bijOn_image.surjOn.mapsTo_invFunOn (hDP' hx)
  have hDBB : DB ⊆ B := by
    rintro _ ⟨x, hx, rfl⟩
    exact hv.injOn.bijOn_image.surjOn.mapsTo_invFunOn (hgD' hx)
  have huDA : u '' DA = D := by
    apply Subset.antisymm
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rwa [huinv.2 (hDP' hx)]
    · intro x hx
      exact ⟨Function.invFunOn u A x, ⟨x, hx, rfl⟩, huinv.2 (hDP' hx)⟩
  have hvDB : v '' DB = g '' D := by
    apply Subset.antisymm
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rwa [hvinv.2 (hgD' hx)]
    · intro x hx
      exact ⟨Function.invFunOn v B x, ⟨x, hx, rfl⟩, hvinv.2 (hgD' hx)⟩
  obtain ⟨a, ha, -⟩ := hD.exists_isPLHomeomorphOn_invFunOn hu hDP'
  obtain ⟨b, hb, -⟩ := (hD.image hg).exists_isPLHomeomorphOn_invFunOn hv hgD'
  have hDA : IsPLBall 2 DA := ⟨a, ha⟩
  have hDB : IsPLBall 2 DB := ⟨b, hb⟩
  have hDAfr : DA ⊆ frontier A := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hDP hx
    have hzA : z ∈ A := by
      obtain ⟨t, ht, rfl⟩ := hz
      exact hr.bijOn.mapsTo ht.1
    rw [huinv.1 hzA]
    exact (IsPLHomeomorphOn.image_stdSimplexBoundary (n := 2) hr) ▸ hz
  have hDBfr : DB ⊆ frontier B := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hgD hx
    have hzB : z ∈ B := by
      obtain ⟨t, ht, rfl⟩ := hz
      exact hs.bijOn.mapsTo ht.1
    rw [hvinv.1 hzB]
    exact (IsPLHomeomorphOn.image_stdSimplexBoundary (n := 2) hs) ▸ hz
  have hψ : IsPLHomeomorphOn (Function.invFunOn v B ∘ g ∘ u) DA DB :=
    isPLHomeomorphOn_conj hu hv hDA.isPolyhedron hDAA hDA.nonempty
      hDB.isPolyhedron hDBB hg (huDA ▸ Subset.rfl) (by rw [huDA, hvDB])
  obtain ⟨H, hH, hHψ⟩ := exists_isPLHomeomorphOn_extension_of_frontier_disk
    (show IsPLBall 3 A from ⟨r, hr⟩) (show IsPLBall 3 B from ⟨s, hs⟩)
    hDA hDAfr hψ hDBfr
  obtain ⟨hF, hFim⟩ := exists_isPLHomeomorphInto_of_isPLHomeomorphOn hu hv hH
  refine ⟨_, hF, hFim, fun x hx => ?_⟩
  change v (H (Function.invFunOn u A x)) = g x
  rw [hHψ (show Function.invFunOn u A x ∈ DA from ⟨x, hx, rfl⟩)]
  simp only [Function.comp_apply, huinv.2 (hDP' hx)]
  exact hvinv.2 (hgD' ⟨x, hx, rfl⟩)

end DifferentialGeometry.Topology.PiecewiseLinear

end

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

section Pasting

variable {n : ℕ} {M N : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]

theorem exists_isPLHomeomorphInto_union_of_closed_pieces
    {P Q : Set M} {P' Q' : Set N} {f g : M → N}
    (hP : IsClosed P) (hQ : IsClosed Q) (hP' : IsClosed P') (hQ' : IsClosed Q')
    (hf : IsPLHomeomorphInto n f P) (hfim : f '' P = P')
    (hg : IsPLHomeomorphInto n g Q) (hgim : g '' Q = Q')
    (hfg : EqOn f g (P ∩ Q)) (hmeet : f '' (P ∩ Q) = P' ∩ Q') :
    ∃ F : M → N, IsPLHomeomorphInto n F (P ∪ Q) ∧
      EqOn F f P ∧ EqOn F g Q ∧ F '' (P ∪ Q) = P' ∪ Q' := by
  obtain ⟨F, hF, hFf, hFg, hFim⟩ :=
    exists_isPLHomeomorphInto_union_of_locallyFinite_pieces
      (S := fun _ : Unit => Q) (T := fun _ : Unit => Q')
      (f := fun _ : Unit => g) hP hP' (fun _ => hQ) (fun _ => hQ') hf hfim
      (fun _ => hg) (fun _ => hgim) (fun _ => hfg) (fun _ => hmeet)
      (fun _ _ _ _ => rfl) (fun _ _ => by simpa only [inter_self] using hgim)
      (fun _ _ => ⟨univ, Filter.univ_mem, Set.toFinite _⟩)
      (fun _ _ => ⟨univ, Filter.univ_mem, Set.toFinite _⟩)
  exact ⟨F, by simpa only [iUnion_const] using hF, hFf, hFg (),
    by simpa only [iUnion_const] using hFim⟩

end Pasting

variable {M₁ M₂ : Type*} [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace E3 M₁]
  [TopologicalSpace M₂] [T2Space M₂] [ChartedSpace E3 M₂]

theorem exists_isPLHomeomorphInto_cell_pair_of_disk_map
    {P PB Q QB D J : Set M₁} {P' PB' Q' QB' : Set M₂}
    (hP : IsPLCellOn 3 P PB) (hQ : IsPLCellOn 3 Q QB)
    (hP' : IsPLCellOn 3 P' PB') (hQ' : IsPLCellOn 3 Q' QB')
    (hD : IsPLCellOn 2 D J) (hPQ : P ∩ Q = D)
    (hDP : D ⊆ PB) (hDQ : D ⊆ QB)
    {g : M₁ → M₂} (hg : IsPLHomeomorphInto 3 g D)
    (himage : g '' D = P' ∩ Q')
    (hDP' : P' ∩ Q' ⊆ PB') (hDQ' : P' ∩ Q' ⊆ QB') :
    ∃ F : M₁ → M₂, IsPLHomeomorphInto 3 F (P ∪ Q) ∧
      F '' P = P' ∧ F '' Q = Q' ∧ EqOn F g D := by
  obtain ⟨f₁, hf₁, hf₁im, hf₁g⟩ := exists_isPLHomeomorphInto_extension_of_boundary_disk
    hP hP' hD hDP hg (himage ▸ hDP')
  obtain ⟨f₂, hf₂, hf₂im, hf₂g⟩ := exists_isPLHomeomorphInto_extension_of_boundary_disk
    hQ hQ' hD hDQ hg (himage ▸ hDQ')
  have hfg : EqOn f₁ f₂ (P ∩ Q) := hPQ ▸ hf₁g.trans hf₂g.symm
  have hmeet : f₁ '' (P ∩ Q) = P' ∩ Q' := by rw [hPQ, hf₁g.image_eq, himage]
  obtain ⟨F, hF, hF₁, hF₂, -⟩ := exists_isPLHomeomorphInto_union_of_closed_pieces
    hP.isCompact.isClosed hQ.isCompact.isClosed hP'.isCompact.isClosed hQ'.isCompact.isClosed
    hf₁ hf₁im hf₂ hf₂im hfg hmeet
  exact ⟨F, hF, hF₁.image_eq.trans hf₁im, hF₂.image_eq.trans hf₂im,
    (hF₁.mono (hDP.trans hP.boundary_subset)).trans hf₁g⟩

omit [TopologicalSpace M₂] [T2Space M₂] [ChartedSpace E3 M₂] in
theorem exists_isPLHomeomorphInto_ball_pair_of_cell_pair
    {C₁ B₁ C₂ B₂ D J : Set M₁}
    (h₁ : IsPLCellOn 3 C₁ B₁) (h₂ : IsPLCellOn 3 C₂ B₂)
    (hD : IsPLCellOn 2 D J) (hmeet : C₁ ∩ C₂ = D)
    (hD₁ : D ⊆ B₁) (hD₂ : D ⊆ B₂) :
    ∃ P Q : Set E3, IsPLBall 3 P ∧ IsPLBall 3 Q ∧ IsPLBall 3 (P ∪ Q) ∧
      IsPLBall 2 (P ∩ Q) ∧ P ∩ Q ⊆ frontier P ∧ P ∩ Q ⊆ frontier Q ∧
      ∃ F : E3 → M₁, IsPLHomeomorphInto 3 F (P ∪ Q) ∧
        F '' P = C₁ ∧ F '' Q = C₂ ∧ F '' (P ∩ Q) = D := by
  obtain ⟨P, Q, hP, hQ, hPQ, hI, hIP, hIQ⟩ := exists_isPLBall_pair_with_disk_inter
  obtain ⟨r, hr⟩ := hP
  obtain ⟨s, hs⟩ := hQ
  obtain ⟨t, ht⟩ := hI
  have hPc := isPLCellOn_id_of_isPLBall hr
  have hQc := isPLCellOn_id_of_isPLBall hs
  have hIc := isPLCellOn_id_of_isPLBall ht
  have hIP' : P ∩ Q ⊆ r '' stdSimplexBoundary 3 := by
    rw [IsPLHomeomorphOn.image_stdSimplexBoundary (n := 2) hr]
    exact hIP
  have hIQ' : P ∩ Q ⊆ s '' stdSimplexBoundary 3 := by
    rw [IsPLHomeomorphOn.image_stdSimplexBoundary (n := 2) hs]
    exact hIQ
  obtain ⟨g, hg, hgim, -⟩ := exists_isPLHomeomorphInto_cells hIc hD
  obtain ⟨F, hF, hFP, hFQ, hFg⟩ := exists_isPLHomeomorphInto_cell_pair_of_disk_map
    hPc hQc h₁ h₂ hIc rfl hIP' hIQ' hg (hgim.trans hmeet.symm)
    (hmeet ▸ hD₁) (hmeet ▸ hD₂)
  exact ⟨P, Q, ⟨r, hr⟩, ⟨s, hs⟩, hPQ, ⟨t, ht⟩, hIP, hIQ, F, hF, hFP, hFQ,
    hFg.image_eq.trans hgim⟩

universe u

theorem exists_isPLHomeomorphInto_cell_pair_extension
    {N₁ N₂ : Type u} [TopologicalSpace N₁] [T2Space N₁] [ChartedSpace E3 N₁]
    [MetricSpace N₂] [ChartedSpace E3 N₂]
    {P PB Q QB D J : Set N₁} {P' PB' Q' QB' : Set N₂}
    (hP : IsPLCellOn 3 P PB) (hQ : IsPLCellOn 3 Q QB)
    (hP' : IsPLCellOn 3 P' PB') (hQ' : IsPLCellOn 3 Q' QB')
    (hD : IsPLCellOn 2 D J) (hPQ : P ∩ Q = D) (hDQ : D ⊆ QB)
    {f : N₁ → N₂} (hf : IsPLHomeomorphInto 3 f P) (hfim : f '' P = P')
    (himage : f '' D = P' ∩ Q') (hDQ' : P' ∩ Q' ⊆ QB') :
    ∃ F : N₁ → N₂, IsPLHomeomorphInto 3 F (P ∪ Q) ∧
      EqOn F f P ∧ F '' P = P' ∧ F '' Q = Q' := by
  have hDP : D ⊆ P := hPQ ▸ inter_subset_left
  have hfD := hf.mono_of_isPLCellOn hD hDP
  obtain ⟨g, hg, hgim, hgf⟩ := exists_isPLHomeomorphInto_extension_of_boundary_disk
    hQ hQ' hD hDQ hfD (himage ▸ hDQ')
  have hfg : EqOn f g (P ∩ Q) := hPQ ▸ hgf.symm
  have hmeet : f '' (P ∩ Q) = P' ∩ Q' := by rw [hPQ, himage]
  obtain ⟨F, hF, hFf, hFg, -⟩ := exists_isPLHomeomorphInto_union_of_closed_pieces
    hP.isCompact.isClosed hQ.isCompact.isClosed hP'.isCompact.isClosed hQ'.isCompact.isClosed
    hf hfim hg hgim hfg hmeet
  exact ⟨F, hF, hFf, hFf.image_eq.trans hfim, hFg.image_eq.trans hgim⟩
omit [TopologicalSpace M₂] [T2Space M₂] [ChartedSpace E3 M₂] in
theorem isPLCellOn_union_of_inter_eq_disk
    {C₁ B₁ C₂ B₂ D J : Set M₁}
    (h₁ : IsPLCellOn 3 C₁ B₁) (h₂ : IsPLCellOn 3 C₂ B₂)
    (hD : IsPLCellOn 2 D J) (hmeet : C₁ ∩ C₂ = D)
    (hD₁ : D ⊆ B₁) (hD₂ : D ⊆ B₂) :
    IsPLCellOn 3 (C₁ ∪ C₂) (frontier (C₁ ∪ C₂)) := by
  obtain ⟨P, Q, -, -, hPQ, -, -, -, F, hF, hFP, hFQ, -⟩ :=
    exists_isPLHomeomorphInto_ball_pair_of_cell_pair h₁ h₂ hD hmeet hD₁ hD₂
  obtain ⟨r, hr⟩ := hPQ
  have hc := (isPLCellOn_id_of_isPLBall hr).image hF
  rw [image_union, hFP, hFQ] at hc
  exact hc.boundary_eq_frontier ▸ hc
end DifferentialGeometry.Topology.PiecewiseLinear
