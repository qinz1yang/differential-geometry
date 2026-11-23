/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.Connected.BicollarComplement
public import DifferentialGeometry.Topology.PiecewiseLinear.AnnulusEuler
public import DifferentialGeometry.Topology.PiecewiseLinear.ComponentComplex
public import DifferentialGeometry.Topology.PiecewiseLinear.DiskCapping
public import DifferentialGeometry.Topology.PiecewiseLinear.Orientation
public import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceComplement
public import DifferentialGeometry.Topology.PiecewiseLinear.TwoSidedNeighborhood
public import DifferentialGeometry.Topology.PiecewiseLinear.PLSurfaceSeparationTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldWithBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.PLBallSphere
public import DifferentialGeometry.Topology.PiecewiseLinear.BallReplacement
public import DifferentialGeometry.Topology.PiecewiseLinear.ComplexUnion
public import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryGluing
public import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldDisjointUnion
public import DifferentialGeometry.Topology.PiecewiseLinear.PLSurfaceTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceHomology

@[expose] public section

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_component_pair_of_separating_annulus
    (K R : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite R.faces]
    (hR : IsCombinatorialManifoldWithBoundary 2 R) (hKc : IsPreconnected K.space)
    {J W : Set E} (hJ : IsPLSphere 1 J) {ρ : E × ℝ → E}
    (hρ : IsPLHomeomorphOn ρ (J ×ˢ Icc (-1 : ℝ) 1) W)
    (hzero : ∀ x ∈ J, ρ (x, 0) = x) (hWnhds : W ∈ 𝓝ˢ[K.space] J)
    (hcover : W ∪ R.space = K.space)
    (htrace : W ∩ R.space = ρ '' (J ×ˢ {(-1 : ℝ), 1}))
    (hboundary : (boundaryComplex 2 R).space = ρ '' (J ×ˢ {(-1 : ℝ), 1}))
    (hsep : ¬ IsPreconnected (K.space \ J)) :
    ∃ A B : Geometry.SimplicialComplex ℝ E, A.faces.Finite ∧ B.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary 2 A ∧ IsCombinatorialManifoldWithBoundary 2 B ∧
      IsConnected A.space ∧ IsConnected B.space ∧ Disjoint A.space B.space ∧
      A.space ∪ B.space = R.space ∧
      (boundaryComplex 2 A).space = ρ '' (J ×ˢ {(-1 : ℝ)}) ∧
      (boundaryComplex 2 B).space = ρ '' (J ×ˢ {(1 : ℝ)}) := by
  let _ : LocallyConnectedSpace K.space := locallyConnectedSpace_space K
  have hρc := hρ.isPiecewiseAffineOn.continuousOn
  obtain ⟨a, ha, b, hb, hpair⟩ := Topology.exists_connectedComponentIn_pair_complement_of_bicollar
    hKc hJ.isConnected hJ.isPolyhedron.isCompact (isPolyhedron_space R).isClosed
    (by rwa [union_comm]) (by rwa [inter_comm]) hWnhds hρc hρ.bijOn hzero
  have hRnot : ¬ IsPreconnected R.space := fun hc => hsep
    ((Topology.isConnected_complement_iff_of_bicollar hJ.isConnected hJ.isPolyhedron.isCompact
      (isPolyhedron_space R).isClosed (by rwa [union_comm]) (by rwa [inter_comm])
      hρc hρ.bijOn hzero).mp ⟨⟨a, ha⟩, hc⟩)
  let A := restrict R (connectedComponentIn R.space a)
  let B := restrict R (connectedComponentIn R.space b)
  have hAfin : A.faces.Finite := restrict_faces_finite R _
  have hBfin : B.faces.Finite := restrict_faces_finite R _
  let _ : Finite A.faces := hAfin.to_subtype
  let _ : Finite B.faces := hBfin.to_subtype
  have hA := hR.restrict_connectedComponentIn a
  have hB := hR.restrict_connectedComponentIn b
  have hAspace : A.space = connectedComponentIn R.space a := restrict_connectedComponentIn_space R a
  have hBspace : B.space = connectedComponentIn R.space b := restrict_connectedComponentIn_space R b
  have hAc : IsConnected A.space := hAspace.symm ▸ isConnected_connectedComponentIn_iff.mpr ha
  have hBc : IsConnected B.space := hBspace.symm ▸ isConnected_connectedComponentIn_iff.mpr hb
  have hAB : A.space ∪ B.space = R.space := by
    rw [hAspace, hBspace]
    apply Subset.antisymm (union_subset (connectedComponentIn_subset _ _)
      (connectedComponentIn_subset _ _))
    intro x hx
    rcases hpair x hx with hxa | hxb
    · exact Or.inl (hxa ▸ mem_connectedComponentIn hx)
    · exact Or.inr (hxb ▸ mem_connectedComponentIn hx)
  have hne : connectedComponentIn R.space a ≠ connectedComponentIn R.space b := by
    intro heq
    apply hRnot
    rw [← hAB, hAspace, hBspace, heq, union_self]
    exact isPreconnected_connectedComponentIn
  have hdis : Disjoint A.space B.space := by
    rw [hAspace, hBspace]
    exact disjoint_left.mpr fun _ hx hy =>
      hne ((connectedComponentIn_eq hx).trans (connectedComponentIn_eq hy).symm)
  have hAR : A.space ⊆ R.space := subset_union_left.trans hAB.subset
  have hBR : B.space ⊆ R.space := subset_union_right.trans hAB.subset
  have hAbd : (boundaryComplex 2 A).space = (boundaryComplex 2 R).space ∩ A.space :=
    (boundaryComplex_space_restrict_connectedComponentIn 2 R a).trans
      (congrArg ((boundaryComplex 2 R).space ∩ ·) hAspace.symm)
  have hBbd : (boundaryComplex 2 B).space = (boundaryComplex 2 R).space ∩ B.space :=
    (boundaryComplex_space_restrict_connectedComponentIn 2 R b).trans
      (congrArg ((boundaryComplex 2 R).space ∩ ·) hBspace.symm)
  have hRsub : R.space ⊆ K.space := subset_union_right.trans hcover.subset
  have hWclosed : IsClosed W := hρ.image_eq ▸
    ((hJ.isPolyhedron.isCompact.prod isCompact_Icc).image_of_continuousOn hρc).isClosed
  have hcontact (M N : Set E) (hM : IsClosed M) (hN : IsClosed N)
      (hMne : M.Nonempty) (hNne : N.Nonempty) (hMN : Disjoint M N)
      (hMNcover : M ∪ N = R.space) : (M ∩ W).Nonempty := by
    have hMK : M ⊆ K.space := subset_union_left.trans (hMNcover.subset.trans hRsub)
    have hNK : N ⊆ K.space := subset_union_right.trans (hMNcover.subset.trans hRsub)
    obtain ⟨m, hm⟩ := hMne
    obtain ⟨n, hn⟩ := hNne
    have hcoverK : K.space ⊆ M ∪ (N ∪ W) := by
      rw [← union_assoc, hMNcover, union_comm, hcover]
    obtain ⟨z, -, hzM, hzNW⟩ := isPreconnected_closed_iff.mp hKc M (N ∪ W)
      hM (hN.union hWclosed) hcoverK ⟨m, hMK hm, hm⟩ ⟨n, hNK hn, Or.inl hn⟩
    exact ⟨z, hzM, hzNW.resolve_left (fun hzN => disjoint_left.mp hMN hzM hzN)⟩
  have hAW := hcontact A.space B.space (isPolyhedron_space A).isClosed
    (isPolyhedron_space B).isClosed hAc.nonempty hBc.nonempty hdis hAB
  have hBW := hcontact B.space A.space (isPolyhedron_space B).isClosed
    (isPolyhedron_space A).isClosed hBc.nonempty hAc.nonempty hdis.symm (by rwa [union_comm])
  let J₀ := ρ '' (J ×ˢ {(-1 : ℝ)})
  let J₁ := ρ '' (J ×ˢ {(1 : ℝ)})
  have hends : J₀ ∪ J₁ = ρ '' (J ×ˢ {(-1 : ℝ), 1}) := by
    rw [show J₀ = ρ '' (J ×ˢ {(-1 : ℝ)}) from rfl,
      show J₁ = ρ '' (J ×ˢ {(1 : ℝ)}) from rfl, ← image_union, ← prod_union, singleton_union]
  have hJ₀c : IsPreconnected J₀ := (hJ.isConnected.prod isConnected_singleton).image ρ
    (hρc.mono (fun _ hx => ⟨hx.1, hx.2.symm ▸ ⟨le_rfl, by norm_num⟩⟩)) |>.isPreconnected
  have hJ₁c : IsPreconnected J₁ := (hJ.isConnected.prod isConnected_singleton).image ρ
    (hρc.mono (fun _ hx => ⟨hx.1, hx.2.symm ▸ ⟨by norm_num, le_rfl⟩⟩)) |>.isPreconnected
  have hendsR : J₀ ∪ J₁ ⊆ R.space := hends.subset.trans
    (htrace.symm.subset.trans inter_subset_right)
  have hside {T : Set E} (hTc : IsPreconnected T) (hTR : T ⊆ R.space) :
      T ⊆ A.space ∨ T ⊆ B.space :=
    isPreconnected_iff_subset_of_disjoint_closed.mp hTc A.space B.space
      (isPolyhedron_space A).isClosed (isPolyhedron_space B).isClosed
      (hTR.trans hAB.symm.subset) (by rw [hdis.inter_eq, inter_empty])
  have hside₀ := hside hJ₀c (subset_union_left.trans hendsR)
  have hside₁ := hside hJ₁c (subset_union_right.trans hendsR)
  have hnotBoth {M N : Set E} (hMN : Disjoint M N) (hNR : N ⊆ R.space)
      (hNW : (N ∩ W).Nonempty) (h₀ : J₀ ⊆ M) (h₁ : J₁ ⊆ M) : False := by
    obtain ⟨z, hzN, hzW⟩ := hNW
    have hz := hends.symm.subset (htrace.subset ⟨hzW, hNR hzN⟩)
    exact disjoint_left.mp hMN (hz.elim (fun h => h₀ h) (fun h => h₁ h)) hzN
  rcases hside₀ with h₀A | h₀B
  · have h₁B := hside₁.resolve_left (hnotBoth hdis hBR hBW h₀A)
    refine ⟨A, B, hAfin, hBfin, hA, hB, hAc, hBc, hdis, hAB, ?_, ?_⟩
    · rw [hAbd, hboundary, ← hends, union_inter_distrib_right, inter_eq_left.mpr h₀A,
        (hdis.symm.mono_left h₁B).inter_eq, union_empty]
    · rw [hBbd, hboundary, ← hends, union_inter_distrib_right,
        (hdis.mono_left h₀A).inter_eq, empty_union, inter_eq_left.mpr h₁B]
  · have h₁A := hside₁.resolve_right (fun h₁B => hnotBoth hdis.symm hAR hAW h₀B h₁B)
    refine ⟨B, A, hBfin, hAfin, hB, hA, hBc, hAc, hdis.symm, ?_, ?_, ?_⟩
    · rwa [union_comm]
    · rw [hBbd, hboundary, ← hends, union_inter_distrib_right, inter_eq_left.mpr h₀B,
        (hdis.mono_left h₁A).inter_eq, union_empty]
    · rw [hAbd, hboundary, ← hends, union_inter_distrib_right,
        (hdis.symm.mono_left h₀B).inter_eq, empty_union, inter_eq_left.mpr h₁A]

end DifferentialGeometry.Topology.PiecewiseLinear

end

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

open Classical in
theorem IsCombinatorialManifold.exists_capped_annulus_complement
    (K R : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite R.faces]
    (hK : IsCombinatorialManifold 2 K) (hKc : IsConnected K.space)
    (hdim : Module.finrank ℝ E = 3)
    (hR : IsCombinatorialManifoldWithBoundary 2 R) (hRc : IsConnected R.space)
    {J : Set F} (hJ : IsPLSphere 1 J) {a b : ℝ} (hab : a < b)
    {W : Set E} {ρ : F × ℝ → E} (hρ : IsPLHomeomorphOn ρ (J ×ˢ Icc a b) W)
    (hcover : W ∪ R.space = K.space) (htrace : W ∩ R.space = ρ '' (J ×ˢ {a, b}))
    (hboundary : (boundaryComplex 2 R).space = ρ '' (J ×ˢ {a, b}))
    {D₀ D₁ : Set E} {r₀ r₁ : (Fin 3 → ℝ) → E}
    (hr₀ : IsPLHomeomorphOn r₀ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₀)
    (hr₁ : IsPLHomeomorphOn r₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₁) (hdis : Disjoint D₀ D₁)
    (hmeet₀ : R.space ∩ D₀ = r₀ '' stdSimplexBoundary 2)
    (hmeet₁ : R.space ∩ D₁ = r₁ '' stdSimplexBoundary 2)
    (hbd₀ : r₀ '' stdSimplexBoundary 2 = ρ '' (J ×ˢ {a}))
    (hbd₁ : r₁ '' stdSimplexBoundary 2 = ρ '' (J ×ˢ {b})) :
    ∃ (P : Geometry.SimplicialComplex ℝ E) (hPfin : P.faces.Finite),
      letI := hPfin.to_subtype
      IsCombinatorialManifold 2 P ∧ IsConnected P.space ∧ IsOrientable 2 P ∧
      eulerChar P = eulerChar K + 2 ∧
      Homology.bettiOne P.space + 2 = Homology.bettiOne K.space ∧
      Homology.bettiOne P.space < Homology.bettiOne K.space ∧
      P.space = R.space ∪ D₀ ∪ D₁ := by
  have hW : IsPolyhedron W := hρ.image_eq ▸
    (hJ.isPolyhedron.prod (isPLBall_Icc hab).isPolyhedron).image_of_isPiecewiseAffineOn
      hρ.isPiecewiseAffineOn hρ.bijOn.injOn
  obtain ⟨A, hAfin, hAspace⟩ := hW.exists_simplicialComplex
  let _ : Finite A.faces := hAfin.to_subtype
  have hRχ : eulerChar R = eulerChar K :=
    eulerChar_eq_of_annulus_complement K A R hJ hab (hAspace.symm ▸ hρ)
      (by rwa [hAspace]) (by rwa [hAspace])
  have hRbd : (boundaryComplex 2 R).space =
      r₀ '' stdSimplexBoundary 2 ∪ r₁ '' stdSimplexBoundary 2 := by
    rw [hboundary, hbd₀, hbd₁, ← image_union, ← prod_union, singleton_union]
  obtain ⟨P, hPfin, hP, hPc, hPχ, hPspace⟩ :=
    hR.exists_closed_of_disk_pair R hRc hr₀ hr₁ hdis hmeet₀ hmeet₁ hRbd
  let _ : Finite P.faces := hPfin.to_subtype
  have hPo := hP.isOrientable_of_finrank_eq_three P hdim hPc
  have hKo := hK.isOrientable_of_finrank_eq_three K hdim hKc
  have hχK := hK.eulerChar_eq_two_sub_bettiOne_of_isOrientable K hKc hKo
  have hχP := hP.eulerChar_eq_two_sub_bettiOne_of_isOrientable P hPc hPo
  exact ⟨P, hPfin, hP, hPc, hPo, by omega, by omega, by omega, hPspace⟩

open Classical in
theorem IsCombinatorialManifold.exists_capped_pair_of_separating_essential_annulus
    (K R : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite R.faces]
    (hK : IsCombinatorialManifold 2 K) (hKc : IsConnected K.space)
    (hdim : Module.finrank ℝ E = 3) (hR : IsCombinatorialManifoldWithBoundary 2 R)
    {J W : Set E} (hJ : IsPLSphere 1 J) (hJK : J ⊆ K.space) {ρ : E × ℝ → E}
    (hρ : IsPLHomeomorphOn ρ (J ×ˢ Icc (-1 : ℝ) 1) W)
    (hzero : ∀ x ∈ J, ρ (x, 0) = x) (hWnhds : W ∈ 𝓝ˢ[K.space] J)
    (hcover : W ∪ R.space = K.space)
    (htrace : W ∩ R.space = ρ '' (J ×ˢ {(-1 : ℝ), 1}))
    (hboundary : (boundaryComplex 2 R).space = ρ '' (J ×ˢ {(-1 : ℝ), 1}))
    (hsep : ¬ IsPreconnected (K.space \ J))
    (hnon : ¬ (⟨Set.inclusion hJK, continuous_inclusion hJK⟩ : C(J, K.space)).Nullhomotopic)
    {D₀ D₁ : Set E} {r₀ r₁ : (Fin 3 → ℝ) → E}
    (hr₀ : IsPLHomeomorphOn r₀ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₀)
    (hr₁ : IsPLHomeomorphOn r₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₁) (hdis : Disjoint D₀ D₁)
    (hmeet₀ : R.space ∩ D₀ = r₀ '' stdSimplexBoundary 2)
    (hmeet₁ : R.space ∩ D₁ = r₁ '' stdSimplexBoundary 2)
    (hbd₀ : r₀ '' stdSimplexBoundary 2 = ρ '' (J ×ˢ {(-1 : ℝ)}))
    (hbd₁ : r₁ '' stdSimplexBoundary 2 = ρ '' (J ×ˢ {(1 : ℝ)})) :
    ∃ (P Q : Geometry.SimplicialComplex ℝ E) (hPfin : P.faces.Finite) (hQfin : Q.faces.Finite),
      letI := hPfin.to_subtype
      letI := hQfin.to_subtype
      IsCombinatorialManifold 2 P ∧ IsCombinatorialManifold 2 Q ∧
      IsConnected P.space ∧ IsConnected Q.space ∧ IsOrientable 2 P ∧ IsOrientable 2 Q ∧
      ¬ IsPLSphere 2 P.space ∧ ¬ IsPLSphere 2 Q.space ∧ Disjoint P.space Q.space ∧
      eulerChar P + eulerChar Q = eulerChar K + 2 ∧
      Homology.bettiOne P.space + Homology.bettiOne Q.space = Homology.bettiOne K.space ∧
      Homology.bettiOne P.space < Homology.bettiOne K.space ∧
      Homology.bettiOne Q.space < Homology.bettiOne K.space ∧
      P.space ∪ Q.space = R.space ∪ D₀ ∪ D₁ := by
  obtain ⟨A, B, hAfin, hBfin, hA, hB, hAc, hBc, hAB, hABcover, hAbd, hBbd⟩ :=
    hR.exists_component_pair_of_separating_annulus K R hKc.isPreconnected hJ hρ hzero
      hWnhds hcover htrace hboundary hsep
  let _ : Finite A.faces := hAfin.to_subtype
  let _ : Finite B.faces := hBfin.to_subtype
  have hAboundary : (boundaryComplex 2 A).space = r₀ '' stdSimplexBoundary 2 :=
    hAbd.trans hbd₀.symm
  have hBboundary : (boundaryComplex 2 B).space = r₁ '' stdSimplexBoundary 2 :=
    hBbd.trans hbd₁.symm
  obtain ⟨P, Q, hPfin, hQfin, hP, hQ, hPc, hQc, hPQ, hχ, hPspace, hQspace⟩ :=
    hA.exists_closed_pair_of_disks A B hB hAc hBc hAB hr₀ hr₁ hdis
      (by rwa [hABcover]) (by rwa [hABcover]) hAboundary hBboundary
  let _ : Finite P.faces := hPfin.to_subtype
  let _ : Finite Q.faces := hQfin.to_subtype
  have hAR : A.space ⊆ R.space := subset_union_left.trans hABcover.subset
  have hBR : B.space ⊆ R.space := subset_union_right.trans hABcover.subset
  have hRK : R.space ⊆ K.space := subset_union_right.trans hcover.subset
  have hAD : A.space ∩ D₀ = r₀ '' stdSimplexBoundary 2 :=
    Subset.antisymm (fun _ hx => hmeet₀.subset ⟨hAR hx.1, hx.2⟩)
      (fun _ hx => ⟨boundaryComplex_space_subset 2 A (hAboundary.symm.subset hx),
        (hmeet₀.symm.subset hx).2⟩)
  have hBD : B.space ∩ D₁ = r₁ '' stdSimplexBoundary 2 :=
    Subset.antisymm (fun _ hx => hmeet₁.subset ⟨hBR hx.1, hx.2⟩)
      (fun _ hx => ⟨boundaryComplex_space_subset 2 B (hBboundary.symm.subset hx),
        (hmeet₁.symm.subset hx).2⟩)
  have hnonsphere (M : Geometry.SimplicialComplex ℝ E) [Finite M.faces]
      {D : Set E} {r : (Fin 3 → ℝ) → E}
      (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
      (hMD : M.space ∩ D = r '' stdSimplexBoundary 2) (hMK : M.space ⊆ K.space)
      {t : ℝ} (ht : t = -1 ∨ t = 1)
      (hbd : r '' stdSimplexBoundary 2 = ρ '' (J ×ˢ {t})) :
      ¬ IsPLSphere 2 (M.space ∪ D) := by
    intro hSphere
    let σ : E × ℝ → E := fun z => ρ (z.1, t * z.2)
    have hdom : MapsTo (fun z : E × ℝ => (z.1, t * z.2))
        (J ×ˢ Icc (0 : ℝ) 1) (J ×ˢ Icc (-1 : ℝ) 1) := by
      intro z hz
      refine ⟨hz.1, ?_⟩
      rcases ht with rfl | rfl <;> constructor <;> nlinarith [hz.2.1, hz.2.2]
    have hσ : ContinuousOn σ (J ×ˢ Icc (0 : ℝ) 1) :=
      hρ.isPiecewiseAffineOn.continuousOn.comp
        (continuous_fst.prodMk (continuous_const.mul continuous_snd)).continuousOn hdom
    have hσK : MapsTo σ (J ×ˢ Icc (0 : ℝ) 1) K.space :=
      fun _ hz => hcover.subset (Or.inl (hρ.bijOn.mapsTo (hdom hz)))
    have hσzero : ∀ x ∈ J, σ (x, 0) = x := by
      intro x hx
      simpa only [σ, mul_zero] using hzero x hx
    have hσone : ∀ x ∈ J, σ (x, 1) ∈ M.space := by
      intro x hx
      exact (hMD.symm.subset (hbd.symm.subset
        ⟨(x, t), ⟨hx, rfl⟩, by simp only [σ, mul_one]⟩)).1
    exact hnon (hSphere.nullhomotopic_inclusion_of_cylinder_into_complement hr hMD
      (isPolyhedron_space M).isPLHomeomorphOn_id hMK hJK hσ hσK hσzero hσone)
  have hPsphere : ¬ IsPLSphere 2 P.space := by
    rw [hPspace]
    exact hnonsphere A hr₀ hAD (hAR.trans hRK) (Or.inl rfl) hbd₀
  have hQsphere : ¬ IsPLSphere 2 Q.space := by
    rw [hQspace]
    exact hnonsphere B hr₁ hBD (hBR.trans hRK) (Or.inr rfl) hbd₁
  have hW : IsPolyhedron W := hρ.image_eq ▸
    (hJ.isPolyhedron.prod isHPolytope_Icc.isPolyhedron).image_of_isPiecewiseAffineOn
      hρ.isPiecewiseAffineOn hρ.bijOn.injOn
  obtain ⟨L, hLfin, hLspace⟩ := hW.exists_simplicialComplex
  let _ : Finite L.faces := hLfin.to_subtype
  have hRχ := eulerChar_eq_of_annulus_complement K L R hJ
    (by norm_num : (-1 : ℝ) < 1) (hLspace.symm ▸ hρ)
    (by rwa [hLspace]) (by rwa [hLspace])
  have hABχ := eulerChar_eq_add_of_space_disjoint_union R A B hABcover.symm hAB
  have hsumχ : eulerChar P + eulerChar Q = eulerChar K + 2 := by omega
  have hKo := hK.isOrientable_of_finrank_eq_three K hdim hKc
  have hPo := hP.isOrientable_of_finrank_eq_three P hdim hPc
  have hQo := hQ.isOrientable_of_finrank_eq_three Q hdim hQc
  have hχK := hK.eulerChar_eq_two_sub_bettiOne_of_isOrientable K hKc hKo
  have hχP := hP.eulerChar_eq_two_sub_bettiOne_of_isOrientable P hPc hPo
  have hχQ := hQ.eulerChar_eq_two_sub_bettiOne_of_isOrientable Q hQc hQo
  have hsum : Homology.bettiOne P.space + Homology.bettiOne Q.space =
      Homology.bettiOne K.space := by omega
  have hPpos := hP.bettiOne_pos_of_isOrientable_of_eulerChar_ne_two P hPc hPo
    (fun h => hPsphere (hP.isPLSphere_two_of_faceEulerChar_eq_two P hPc h))
  have hQpos := hQ.bettiOne_pos_of_isOrientable_of_eulerChar_ne_two Q hQc hQo
    (fun h => hQsphere (hQ.isPLSphere_two_of_faceEulerChar_eq_two Q hQc h))
  refine ⟨P, Q, hPfin, hQfin, hP, hQ, hPc, hQc, hPo, hQo, hPsphere, hQsphere,
    hPQ, hsumχ, hsum, by omega, by omega, ?_⟩
  rw [hPspace, hQspace, ← hABcover]
  ext x
  simp only [mem_union]
  tauto

end DifferentialGeometry.Topology.PiecewiseLinear
