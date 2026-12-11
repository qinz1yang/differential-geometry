/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.CircleCappingComponentInvariants
public import DifferentialGeometry.Topology.PiecewiseLinear.PLHomeomorphComponents
public import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryInvariance
public import DifferentialGeometry.Topology.PiecewiseLinear.BallReplacement
public import DifferentialGeometry.Topology.PiecewiseLinear.CanonicalSurfaceSplit
public import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldInteriorConnected
public import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceDiskSeparation
public import DifferentialGeometry.Topology.PiecewiseLinear.PLAnnulusEnds
public import DifferentialGeometry.Topology.PiecewiseLinear.TorusSubsurfaceAnnulus

@[expose] public section

section BoundaryFixedPLEmbedding

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def HasBoundaryFixedPLEmbedding [DecidableEq E] (n : ℕ)
    (K : Geometry.SimplicialComplex ℝ E) (T : Set E) : Prop :=
  ∃ f : E → E, IsPLHomeomorphOn f K.space (f '' K.space) ∧ f '' K.space ⊆ T ∧
    EqOn f id (boundaryComplex n K).space

theorem HasBoundaryFixedPLEmbedding.of_subsurface [DecidableEq E] {n : ℕ}
    (K R : Geometry.SimplicialComplex ℝ E) {T : Set E} (hRT : R.space ⊆ T)
    {f : E → E} (hf : IsPLHomeomorphOn f R.space K.space)
    (hboundary : (boundaryComplex n R).space = (boundaryComplex n K).space)
    (hfix : EqOn f id (boundaryComplex n R).space) : HasBoundaryFixedPLEmbedding n K T := by
  refine ⟨Function.invFunOn f R.space, ?_, ?_, ?_⟩
  · rw [hf.symm.image_eq]
    exact hf.symm
  · rw [hf.symm.image_eq]
    exact hRT
  · intro x hx
    have hxR := boundaryComplex_space_subset n R (hboundary.symm.subset hx)
    simpa only [hfix (hboundary.symm.subset hx), id_eq] using hf.bijOn.invOn_invFunOn.1 hxR

variable [FiniteDimensional ℝ E]

theorem HasBoundaryFixedPLEmbedding.of_subset [DecidableEq E] (n : ℕ)
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {T : Set E} (hKT : K.space ⊆ T) :
    HasBoundaryFixedPLEmbedding n K T := by
  refine ⟨id, ?_, ?_, fun _ _ => rfl⟩
  · simpa only [image_id] using (isPolyhedron_space K).isPLHomeomorphOn_id
  · simpa only [image_id] using hKT

theorem HasBoundaryFixedPLEmbedding.of_isPLHomeomorphOn [DecidableEq E] {n : ℕ}
    {K Q : Geometry.SimplicialComplex ℝ E} {T : Set E}
    (h : HasBoundaryFixedPLEmbedding n K T) {g : E → E}
    (hg : IsPLHomeomorphOn g K.space Q.space)
    (hboundary : (boundaryComplex n Q).space = (boundaryComplex n K).space)
    (hgfix : EqOn g id (boundaryComplex n K).space) : HasBoundaryFixedPLEmbedding n Q T := by
  obtain ⟨f, hf, hfT, hfix⟩ := h
  have hcomp := hg.symm.trans hf
  refine ⟨f ∘ Function.invFunOn g K.space, ?_, ?_, ?_⟩
  · rw [hcomp.image_eq]
    exact hcomp
  · rw [hcomp.image_eq]
    exact hfT
  · intro x hx
    have hxK := hboundary.subset hx
    have hinv : Function.invFunOn g K.space x = x := by
      simpa only [hgfix hxK, id_eq] using
        hg.bijOn.invOn_invFunOn.1 (boundaryComplex_space_subset n K hxK)
    simpa only [Function.comp_apply, hinv] using hfix hxK

theorem HasBoundaryFixedPLEmbedding.exists_subsurface [d : DecidableEq E] {n : ℕ}
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K) (hconn : IsConnected K.space)
    {T : Set E} (h : HasBoundaryFixedPLEmbedding (n + 1) K T) :
    ∃ R : Geometry.SimplicialComplex ℝ E, R.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary (n + 1) R ∧ IsConnected R.space ∧ R.space ⊆ T ∧
      (boundaryComplex (n + 1) R).space = (boundaryComplex (n + 1) K).space ∧
      ∃ f : E → E, IsPLHomeomorphOn f R.space K.space ∧
        EqOn f id (boundaryComplex (n + 1) R).space := by
  have hd : d = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst d
  let _ : DecidableEq E := fun a b => Classical.propDecidable (a = b)
  obtain ⟨f, hf, hfT, hfix⟩ := h
  obtain ⟨R, hRfin, hRspace⟩ := (isPolyhedron_space K).image_of_isPiecewiseAffineOn
    hf.isPiecewiseAffineOn hf.bijOn.injOn |>.exists_simplicialComplex
  let _ : Finite R.faces := hRfin.to_subtype
  have hfR : IsPLHomeomorphOn f K.space R.space := by rw [hRspace]; exact hf
  have hR := hK.of_isPLHomeomorphOn hfR
  have hRconn : IsConnected R.space := by
    rw [hRspace]
    exact hconn.image _ hf.isPiecewiseAffineOn.continuousOn
  have hRbd : (boundaryComplex (n + 1) R).space = (boundaryComplex (n + 1) K).space := by
    rw [boundaryComplex_space_of_isPLHomeomorphOn K R hK hfR]
    simpa only [image_id] using hfix.image_eq
  refine ⟨R, hRfin, hR, hRconn, hRspace.subset.trans hfT, hRbd,
    Function.invFunOn f K.space, hfR.symm, ?_⟩
  intro x hx
  have hxK := hRbd.subset hx
  simpa only [hfix hxK, id_eq] using
    hfR.bijOn.invOn_invFunOn.1 (boundaryComplex_space_subset (n + 1) K hxK)

end DifferentialGeometry.Topology.PiecewiseLinear

end BoundaryFixedPLEmbedding

section PLHomeomorphBallAttachment

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem IsPLHomeomorphOn.exists_extension_union_ball {n : ℕ}
    {P D : Set E} {Q D' : Set F} {f : E → F}
    (hf : IsPLHomeomorphOn f P Q) (hP : IsPolyhedron P)
    {r : (Fin (n + 2) → ℝ) → E} {s : (Fin (n + 2) → ℝ) → F}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) D)
    (hs : IsPLHomeomorphOn s (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) D')
    (hPD : P ∩ D = r '' stdSimplexBoundary (n + 1))
    (hQD : Q ∩ D' = s '' stdSimplexBoundary (n + 1))
    (hboundary : f '' (r '' stdSimplexBoundary (n + 1)) = s '' stdSimplexBoundary (n + 1)) :
    ∃ g : E → F, IsPLHomeomorphOn g (P ∪ D) (Q ∪ D') ∧ EqOn g f P := by
  have hb : IsPLHomeomorphOn f (r '' stdSimplexBoundary (n + 1))
      (s '' stdSimplexBoundary (n + 1)) := by
    rw [← hboundary]
    exact hf.restrict hr.isPLSphere_image_stdSimplexBoundary.isPolyhedron
      (hPD.symm.subset.trans inter_subset_left)
  obtain ⟨k, hk, hkf⟩ := exists_isPLHomeomorphOn_extension_of_stdSimplexBoundary hr hs hb
  obtain ⟨g, hg, hgf, -⟩ := exists_isPLHomeomorphOn_union hP
    (IsPLBall.isPolyhedron (⟨r, hr⟩ : IsPLBall (n + 1) D)) hf hk
    (by rw [hPD]; exact hkf.symm)
    (by rw [hPD, hQD]; exact hb.bijOn.surjOn)
  exact ⟨g, hg, hgf⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end PLHomeomorphBallAttachment

section BoundaryFixedBallAttachment

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsPLHomeomorphOn.exists_manifold_union_ball_fixed_boundary [d : DecidableEq E]
    {n : ℕ} (R Q : Geometry.SimplicialComplex ℝ E) [Finite R.faces] [Finite Q.faces]
    (hQ : IsCombinatorialManifoldWithBoundary (n + 1) Q) (hQconn : IsConnected Q.space)
    {L D Δ : Set E} {f g : E → E} (hf : IsPLHomeomorphOn f R.space L)
    (hfix : EqOn f id (boundaryComplex (n + 1) R).space)
    {r s : (Fin (n + 2) → ℝ) → E}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) D)
    (hs : IsPLHomeomorphOn s (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) Δ)
    (hrim : s '' stdSimplexBoundary (n + 1) = r '' stdSimplexBoundary (n + 1))
    (hRD : R.space ∩ D = r '' stdSimplexBoundary (n + 1))
    (hLΔ : L ∩ Δ = r '' stdSimplexBoundary (n + 1))
    (hbd : r '' stdSimplexBoundary (n + 1) ⊆ (boundaryComplex (n + 1) R).space)
    (hg : IsPLHomeomorphOn g (L ∪ Δ) Q.space)
    (hgfix : EqOn g id ((boundaryComplex (n + 1) R).space \ r '' stdSimplexBoundary (n + 1)))
    (hQbd : (boundaryComplex (n + 1) Q).space =
      (boundaryComplex (n + 1) R).space \ r '' stdSimplexBoundary (n + 1)) :
    ∃ A : Geometry.SimplicialComplex ℝ E, A.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary (n + 1) A ∧ IsConnected A.space ∧
      A.space = R.space ∪ D ∧ (boundaryComplex (n + 1) A).space =
        (boundaryComplex (n + 1) Q).space ∧
      ∃ k : E → E, IsPLHomeomorphOn k A.space Q.space ∧
        EqOn k id (boundaryComplex (n + 1) A).space := by
  have hd : d = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst d
  let _ : DecidableEq E := fun a b => Classical.propDecidable (a = b)
  have hmark : f '' (r '' stdSimplexBoundary (n + 1)) =
      s '' stdSimplexBoundary (n + 1) := by
    simpa only [image_id, hrim] using (hfix.mono hbd).image_eq
  obtain ⟨k, hk, hkf⟩ := hf.exists_extension_union_ball (isPolyhedron_space R)
    hr hs hRD (hLΔ.trans hrim.symm) hmark
  obtain ⟨A, hAfin, hAspace⟩ :=
    ((isPolyhedron_space R).union (IsPLBall.isPolyhedron
      (⟨r, hr⟩ : IsPLBall (n + 1) D))).exists_simplicialComplex
  let _ : Finite A.faces := hAfin.to_subtype
  have hkg : IsPLHomeomorphOn (g ∘ k) A.space Q.space := by
    rw [hAspace]
    exact hk.trans hg
  have hA := hQ.of_isPLHomeomorphOn hkg.symm
  have hAconn : IsConnected A.space := by
    rw [← hkg.symm.image_eq]
    exact hQconn.image _ hkg.symm.isPiecewiseAffineOn.continuousOn
  have hnewfix : EqOn (g ∘ k) id (boundaryComplex (n + 1) Q).space := by
    intro x hx
    have hxR := hQbd.subset hx
    have hxspace := boundaryComplex_space_subset (n + 1) R hxR.1
    dsimp only [Function.comp_apply, id_eq]
    rw [hkf hxspace, hfix hxR.1]
    exact hgfix hxR
  have hinvfix : EqOn (Function.invFunOn (g ∘ k) A.space) id
      (boundaryComplex (n + 1) Q).space := by
    intro x hx
    have hxA : x ∈ A.space := hAspace.symm.subset
      (Or.inl (boundaryComplex_space_subset (n + 1) R (hQbd.subset hx).1))
    simpa only [hnewfix hx, id_eq] using hkg.bijOn.invOn_invFunOn.1 hxA
  have hAbd : (boundaryComplex (n + 1) A).space =
      (boundaryComplex (n + 1) Q).space := by
    rw [boundaryComplex_space_of_isPLHomeomorphOn Q A hQ hkg.symm]
    simpa only [image_id] using hinvfix.image_eq
  exact ⟨A, hAfin, hA, hAconn, hAspace, hAbd, g ∘ k, hkg, hnewfix.mono hAbd.subset⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end BoundaryFixedBallAttachment

section CircleCappingBoundary

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem HasPLCircleCollar.subset_boundaryComplex [d : DecidableEq E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) {G : Set E}
    (h : HasPLCircleCollar K.space G) : G ⊆ (boundaryComplex 2 K).space := by
  have hd : d = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst d
  let _ : DecidableEq E := fun a b => Classical.propDecidable (a = b)
  obtain ⟨W, ρ, hρ, hρ0, hWK, hnear⟩ := h.2 univ isOpen_univ (subset_univ _)
  obtain ⟨A, hAfin, hA, -, hAspace, hAb⟩ := hρ.exists_annulus_complex h.1 zero_lt_one
  let _ : Finite A.faces := hAfin.to_subtype
  have hAK : A.space ⊆ K.space := hAspace.subset.trans (hWK.trans inter_subset_left)
  intro x hx
  have hxAb : x ∈ (boundaryComplex 2 A).space := by
    rw [hAb]
    exact ⟨(x, 0), ⟨hx, Or.inl rfl⟩, hρ0 x hx⟩
  have hAnear : A.space ∈ 𝓝[K.space] x := by
    rw [hAspace]
    obtain ⟨O, hO, hGO, hOW⟩ := mem_nhdsSetWithin.mp hnear
    exact mem_nhdsWithin.mpr ⟨O, hO, hGO hx, hOW⟩
  exact (mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin K A hK hA hAK
    (boundaryComplex_space_subset 2 A hxAb) hAnear).mp hxAb

end General

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsCircleCapping.exists_boundary_preserving_map [d : DecidableEq E3]
    (K Q : Geometry.SimplicialComplex ℝ E3) [Finite K.faces] [Finite Q.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) {T : Set E3}
    (hcap : IsCircleCapping K.space Q.space T (boundaryComplex 2 K).space) :
    ∃ (Δ : Set E3) (r : (Fin 3 → ℝ) → E3) (f : E3 → E3),
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ ∧ Δ ⊆ T ∧
      K.space ∩ Δ = r '' stdSimplexBoundary 2 ∧
      r '' stdSimplexBoundary 2 ∈ traceCircles K.space T ∧
      r '' stdSimplexBoundary 2 ⊆ (boundaryComplex 2 K).space ∧
      IsPLHomeomorphOn f (K.space ∪ Δ) Q.space ∧
      EqOn f id ((boundaryComplex 2 K).space \ r '' stdSimplexBoundary 2) ∧
      (boundaryComplex 2 Q).space = (boundaryComplex 2 K).space \ r '' stdSimplexBoundary 2 := by
  have hd : d = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst d
  let _ : DecidableEq E3 := fun a b => Classical.propDecidable (a = b)
  obtain ⟨Δ, r, f, hr, hΔT, hmeet, hG, hcollar, hf, hfix⟩ := hcap
  obtain ⟨A, hAfin, hA, hAspace, hAb⟩ :=
    hK.exists_surface_union_disk_of_circle_collar K hr hmeet hcollar
  let _ : Finite A.faces := hAfin.to_subtype
  have hfA : IsPLHomeomorphOn f A.space Q.space := by rw [hAspace]; exact hf
  refine ⟨Δ, r, f, hr, hΔT, hmeet, hG, hcollar.subset_boundaryComplex K hK, hf, hfix, ?_⟩
  rw [boundaryComplex_space_of_isPLHomeomorphOn A Q hA hfA, hAb]
  simpa only [image_id] using hfix.image_eq

end DifferentialGeometry.Topology.PiecewiseLinear

end CircleCappingBoundary

section SubsurfaceDiskIntersection

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsCombinatorialManifoldWithBoundary.inter_disk_eq_of_not_subset [d : DecidableEq E]
    {n : ℕ} (K R : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite R.faces]
    (hK : IsCombinatorialManifold (n + 1) K)
    (hR : IsCombinatorialManifoldWithBoundary (n + 1) R)
    (hconn : IsPreconnected R.space) (hRK : R.space ⊆ K.space)
    {D : Set E} {r : (Fin (n + 2) → ℝ) → E}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) D) (hDK : D ⊆ K.space)
    (hboundary : r '' stdSimplexBoundary (n + 1) ⊆ (boundaryComplex (n + 1) R).space)
    (hnot : ¬ R.space ⊆ D) : R.space ∩ D = r '' stdSimplexBoundary (n + 1) := by
  have hd : d = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst d
  let _ : DecidableEq E := fun a b => Classical.propDecidable (a = b)
  let A := R.space \ (boundaryComplex (n + 1) R).space
  have hDclosed := (IsPLBall.isPolyhedron (⟨r, hr⟩ : IsPLBall (n + 1) D)).isClosed
  have hmeet := hK.inter_closure_sdiff_eq_image_stdSimplexBoundary K hr hDK
  have hcover : A ⊆ D ∪ closure (K.space \ D) := by
    intro x hx
    by_cases hxD : x ∈ D
    · exact Or.inl hxD
    · exact Or.inr (subset_closure ⟨hRK hx.1, hxD⟩)
  have hdis : A ∩ (D ∩ closure (K.space \ D)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hx.1.2 (hboundary (hmeet.subset hx.2))
  have hdense : R.space ⊆ closure A := hR.space_subset_closure_sdiff_boundaryComplex_space
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp
      (hR.isPreconnected_sdiff_boundaryComplex_space hconn) D (closure (K.space \ D))
      hDclosed isClosed_closure hcover hdis with hin | hout
  · exact (hnot (hdense.trans (closure_minimal hin hDclosed))).elim
  · have hRout : R.space ⊆ closure (K.space \ D) :=
      hdense.trans (closure_minimal hout isClosed_closure)
    refine Subset.antisymm (fun x hx => hmeet.subset ⟨hx.2, hRout hx.1⟩) ?_
    intro x hx
    refine ⟨boundaryComplex_space_subset (n + 1) R (hboundary hx), ?_⟩
    obtain ⟨p, hp, rfl⟩ := hx
    exact hr.bijOn.mapsTo hp.1

theorem IsCombinatorialManifoldWithBoundary.inter_disk_eq_of_essential_circle [DecidableEq E]
    (K R : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite R.faces]
    (hK : IsCombinatorialManifold 2 K) (hR : IsCombinatorialManifoldWithBoundary 2 R)
    (hconn : IsPreconnected R.space) (hRK : R.space ⊆ K.space)
    {D H : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D) (hDK : D ⊆ K.space)
    (hboundary : r '' stdSimplexBoundary 2 ⊆ (boundaryComplex 2 R).space)
    (hH : IsPLSphere 1 H) (hHR : H ⊆ R.space)
    (hHJ : Disjoint H (r '' stdSimplexBoundary 2))
    (hess : ¬ ∃ (D' : Set E) (q : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D' ∧ D' ⊆ K.space ∧
        H = q '' stdSimplexBoundary 2) : R.space ∩ D = r '' stdSimplexBoundary 2 := by
  have hdis := hK.disjoint_disk_of_essential_circle K hr hDK hH (hHR.trans hRK) hHJ hess
  apply hR.inter_disk_eq_of_not_subset K R hK hconn hRK hr hDK hboundary
  intro hRD
  obtain ⟨x, hx⟩ := hH.isConnected.nonempty
  exact disjoint_left.mp hdis (hRD (hHR hx)) hx

end DifferentialGeometry.Topology.PiecewiseLinear

end SubsurfaceDiskIntersection

section TorusSubsurfaceCapping

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsCircleCapping.exists_subsurface_of_essential_boundary [d : DecidableEq E3]
    (K Q R : Geometry.SimplicialComplex ℝ E3) [Finite K.faces] [Finite Q.faces] [Finite R.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K)
    (hQ : IsCombinatorialManifoldWithBoundary 2 Q) (hQconn : IsConnected Q.space)
    (hR : IsCombinatorialManifoldWithBoundary 2 R) (hRconn : IsPreconnected R.space)
    {T Θ : Set E3} (hΘ : IsPLTorus Θ) (hRΘ : R.space ⊆ Θ)
    {f : E3 → E3} (hf : IsPLHomeomorphOn f R.space K.space)
    (hboundary : (boundaryComplex 2 R).space = (boundaryComplex 2 K).space)
    (hfix : EqOn f id (boundaryComplex 2 R).space)
    (hcap : IsCircleCapping K.space Q.space T (boundaryComplex 2 K).space)
    (hnull : ∀ G ∈ traceCircles K.space T, boundsDiskIn G T → boundsDiskIn G Θ)
    {H : Set E3} (hH : IsPLSphere 1 H) (hHQ : H ⊆ (boundaryComplex 2 Q).space)
    (hess : ¬ boundsDiskIn H Θ) :
    ∃ R' : Geometry.SimplicialComplex ℝ E3, R'.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary 2 R' ∧ IsConnected R'.space ∧ R'.space ⊆ Θ ∧
      (boundaryComplex 2 R').space = (boundaryComplex 2 Q).space ∧
      ∃ g : E3 → E3, IsPLHomeomorphOn g R'.space Q.space ∧
        EqOn g id (boundaryComplex 2 R').space := by
  have hd : d = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst d
  let _ : DecidableEq E3 := fun a b => Classical.propDecidable (a = b)
  obtain ⟨Δ, r, g, hr, hΔT, hmeet, hG, hGb, hg, hgfix, hQb⟩ :=
    hcap.exists_boundary_preserving_map K Q hK
  obtain ⟨D, s, hs, hDΘ, hrims⟩ := hnull _ hG ⟨Δ, r, hr, hΔT, rfl⟩
  have hsb : s '' stdSimplexBoundary 2 ⊆ (boundaryComplex 2 R).space := by
    rw [← hrims, hboundary]
    exact hGb
  have hHR : H ⊆ R.space := fun x hx => boundaryComplex_space_subset 2 R
    (hboundary.symm.subset (hQb.subset (hHQ hx)).1)
  have hHJ : Disjoint H (s '' stdSimplexBoundary 2) := by
    rw [← hrims]
    exact disjoint_left.mpr fun x hxH hxG => (hQb.subset (hHQ hxH)).2 hxG
  obtain ⟨A, hAfin, hA, -, hAΘ⟩ := hΘ.exists_combinatorial_triangulation
  let _ : Finite A.faces := hAfin.to_subtype
  have hRD : R.space ∩ D = s '' stdSimplexBoundary 2 :=
    hR.inter_disk_eq_of_essential_circle A R hA hRconn (hRΘ.trans hAΘ.symm.subset)
      hs (hDΘ.trans hAΘ.symm.subset) hsb hH hHR hHJ (by
        rintro ⟨D', q, hq, hD'A, hHq⟩
        exact hess ⟨D', q, hq, hD'A.trans hAΘ.subset, hHq⟩)
  have hgfixR : EqOn g id ((boundaryComplex 2 R).space \ s '' stdSimplexBoundary 2) := by
    rw [hboundary, ← hrims]
    exact hgfix
  have hQbR : (boundaryComplex 2 Q).space =
      (boundaryComplex 2 R).space \ s '' stdSimplexBoundary 2 := by
    rw [hboundary, ← hrims]
    exact hQb
  obtain ⟨R', hR'fin, hR', hR'conn, hR'space, hR'b, k, hk, hkfix⟩ :=
    hf.exists_manifold_union_ball_fixed_boundary R Q hQ hQconn hfix hs hr hrims hRD
      (hmeet.trans hrims) hsb hg hgfixR hQbR
  exact ⟨R', hR'fin, hR', hR'conn, hR'space.subset.trans (union_subset hRΘ hDΘ),
    hR'b, k, hk, hkfix⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end TorusSubsurfaceCapping

section TorusSubsurfaceEmbedding

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem HasBoundaryFixedPLEmbedding.of_circle_capping [DecidableEq E3]
    (K Q : Geometry.SimplicialComplex ℝ E3) [Finite K.faces] [Finite Q.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hKconn : IsConnected K.space)
    (hQ : IsCombinatorialManifoldWithBoundary 2 Q) (hQconn : IsConnected Q.space)
    {T Θ : Set E3} (hΘ : IsPLTorus Θ) (h : HasBoundaryFixedPLEmbedding 2 K Θ)
    (hcap : IsCircleCapping K.space Q.space T (boundaryComplex 2 K).space)
    (hnull : ∀ G ∈ traceCircles K.space T, boundsDiskIn G T → boundsDiskIn G Θ)
    {H : Set E3} (hH : IsPLSphere 1 H) (hHQ : H ⊆ (boundaryComplex 2 Q).space)
    (hess : ¬ boundsDiskIn H Θ) : HasBoundaryFixedPLEmbedding 2 Q Θ := by
  obtain ⟨R, hRfin, hR, hRconn, hRΘ, hRb, f, hf, hfix⟩ := h.exists_subsurface K hK hKconn
  let _ : Finite R.faces := hRfin.to_subtype
  obtain ⟨R', -, -, -, hR'Θ, hR'b, g, hg, hgfix⟩ :=
    hcap.exists_subsurface_of_essential_boundary K Q R hK hQ hQconn hR hRconn.isPreconnected
      hΘ hRΘ hf hRb hfix hnull hH hHQ hess
  exact HasBoundaryFixedPLEmbedding.of_subsurface Q R' hR'Θ hg hR'b hgfix

theorem HasBoundaryFixedPLEmbedding.exists_annulus_of_essential_boundary [DecidableEq E3]
    (K : Geometry.SimplicialComplex ℝ E3) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hconn : IsConnected K.space)
    {S : Set E3} (hS : IsCombinatorialSolidTorus S)
    (h : HasBoundaryFixedPLEmbedding 2 K (frontier S))
    (h286 : AnnularComponentBetweenPLSpheres) (n : ℕ) (G : Fin n → Set E3) (hn : 0 < n)
    (hG : ∀ i, IsPLSphere 1 (G i)) (hdis : Pairwise fun i j => Disjoint (G i) (G j))
    (hboundary : (boundaryComplex 2 K).space = ⋃ i, G i)
    (hess : ∀ i, ¬ boundsDiskIn (G i) (frontier S)) :
    ∃ i j : Fin n, i ≠ j ∧ IsPLAnnulusWithEnds K.space (G i) (G j) := by
  obtain ⟨R, hRfin, hR, hRconn, hRS, hRb, f, hf, hfix⟩ := h.exists_subsurface K hK hconn
  let _ : Finite R.faces := hRfin.to_subtype
  have hRboundary := hRb.trans hboundary
  obtain ⟨i, j, hij, hann⟩ := hR.exists_annulus_of_essential_torus_boundary R hRconn
    hS hRS h286 n G hn hG hdis hRboundary hess
  refine ⟨i, j, hij, hann.of_isPLHomeomorphOn_eqOn hf ?_⟩
  exact hfix.mono (union_subset ((subset_iUnion G i).trans hRboundary.symm.subset)
    ((subset_iUnion G j).trans hRboundary.symm.subset))

end DifferentialGeometry.Topology.PiecewiseLinear

end TorusSubsurfaceEmbedding

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

def HasEssentialBoundaryPLEmbeddings [DecidableEq E3]
    (K : Geometry.SimplicialComplex ℝ E3) (T : Set E3) : Prop :=
  ∀ (c : ConnectedComponents K.space) (H : Set E3), IsPLSphere 1 H →
    H ⊆ (boundaryComplex 2 (connectedComponentComplex K c)).space → ¬ boundsDiskIn H T →
      HasBoundaryFixedPLEmbedding 2 (connectedComponentComplex K c) T

theorem HasEssentialBoundaryPLEmbeddings.of_subset [DecidableEq E3]
    (K : Geometry.SimplicialComplex ℝ E3) [Finite K.faces] {T : Set E3} (hKT : K.space ⊆ T) :
    HasEssentialBoundaryPLEmbeddings K T := by
  intro c _ _ _ _
  let _ : Finite (connectedComponentComplex K c).faces :=
    (connectedComponentComplex_faces_finite K c).to_subtype
  apply HasBoundaryFixedPLEmbedding.of_subset 2
  exact ((subset_iUnion (fun d => (connectedComponentComplex K d).space) c).trans
    (iUnion_connectedComponentComplex_space K).subset).trans hKT

theorem HasEssentialBoundaryPLEmbeddings.of_isPLHomeomorphOn [d : DecidableEq E3]
    (K Q : Geometry.SimplicialComplex ℝ E3) [Finite K.faces] [Finite Q.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) {T : Set E3}
    (h : HasEssentialBoundaryPLEmbeddings K T) {f : E3 → E3}
    (hf : IsPLHomeomorphOn f K.space Q.space) (hfix : EqOn f id (boundaryComplex 2 K).space) :
    HasEssentialBoundaryPLEmbeddings Q T := by
  have hd : d = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst d
  let _ : DecidableEq E3 := fun a b => Classical.propDecidable (a = b)
  let _ (c : ConnectedComponents K.space) : Finite (connectedComponentComplex K c).faces :=
    (connectedComponentComplex_faces_finite K c).to_subtype
  let _ (c : ConnectedComponents Q.space) : Finite (connectedComponentComplex Q c).faces :=
    (connectedComponentComplex_faces_finite Q c).to_subtype
  obtain ⟨e, he⟩ := hf.exists_component_equiv K Q
  intro q H hH hHQ hess
  obtain ⟨c, rfl⟩ := e.surjective q
  have hfixed : EqOn f id (boundaryComplex 2 (connectedComponentComplex K c)).space := by
    rw [boundaryComplex_space_connectedComponentComplex]
    exact hfix.mono inter_subset_left
  have hbd : (boundaryComplex 2 (connectedComponentComplex Q (e c))).space =
      (boundaryComplex 2 (connectedComponentComplex K c)).space := by
    rw [boundaryComplex_space_of_isPLHomeomorphOn (connectedComponentComplex K c)
      (connectedComponentComplex Q (e c)) (hK.connectedComponentComplex c) (he c)]
    simpa only [image_id] using hfixed.image_eq
  exact (h c H hH (hHQ.trans hbd.subset) hess).of_isPLHomeomorphOn (he c) hbd hfixed

theorem HasEssentialBoundaryPLEmbeddings.of_circle_capping [d : DecidableEq E3]
    (K Q : Geometry.SimplicialComplex ℝ E3) [Finite K.faces] [Finite Q.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K)
    (hQ : IsCombinatorialManifoldWithBoundary 2 Q) {T Θ : Set E3} (hΘ : IsPLTorus Θ)
    (h : HasEssentialBoundaryPLEmbeddings K Θ)
    (hcap : IsCircleCapping K.space Q.space T (boundaryComplex 2 K).space)
    (hnull : ∀ (c : ConnectedComponents K.space) (G : Set E3),
      G ∈ traceCircles (connectedComponentComplex K c).space T →
        boundsDiskIn G T → boundsDiskIn G Θ) : HasEssentialBoundaryPLEmbeddings Q Θ := by
  have hd : d = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst d
  classical
  let _ : DecidableEq E3 := fun a b => Classical.propDecidable (a = b)
  let _ (c : ConnectedComponents K.space) : Finite (connectedComponentComplex K c).faces :=
    (connectedComponentComplex_faces_finite K c).to_subtype
  let _ (c : ConnectedComponents Q.space) : Finite (connectedComponentComplex Q c).faces :=
    (connectedComponentComplex_faces_finite Q c).to_subtype
  obtain ⟨c₀, e, hcap₀, hother, -, -⟩ := hcap.exists_component_capping K Q
  intro q H hH hHQ hess
  obtain ⟨c, rfl⟩ := e.surjective q
  by_cases hc : c = c₀
  · subst c
    have hcapC : IsCircleCapping (connectedComponentComplex K c₀).space
        (connectedComponentComplex Q (e c₀)).space T
        (boundaryComplex 2 (connectedComponentComplex K c₀)).space := by
      rw [boundaryComplex_space_connectedComponentComplex]
      exact hcap₀
    obtain ⟨Δ, r, f, -, -, -, -, -, -, -, hbd⟩ :=
      hcapC.exists_boundary_preserving_map (connectedComponentComplex K c₀)
        (connectedComponentComplex Q (e c₀)) (hK.connectedComponentComplex c₀)
    have hHK : H ⊆ (boundaryComplex 2 (connectedComponentComplex K c₀)).space :=
      fun x hx => (hbd.subset (hHQ hx)).1
    exact (h c₀ H hH hHK hess).of_circle_capping (connectedComponentComplex K c₀)
      (connectedComponentComplex Q (e c₀)) (hK.connectedComponentComplex c₀)
      (isConnected_connectedComponentComplex_space K c₀) (hQ.connectedComponentComplex (e c₀))
      (isConnected_connectedComponentComplex_space Q (e c₀)) hΘ hcapC (hnull c₀) hH hHQ hess
  · obtain ⟨f, hf, hfix⟩ := hother c hc
    have hfixed : EqOn f id (boundaryComplex 2 (connectedComponentComplex K c)).space := by
      rw [boundaryComplex_space_connectedComponentComplex]
      exact hfix
    have hbd : (boundaryComplex 2 (connectedComponentComplex Q (e c))).space =
        (boundaryComplex 2 (connectedComponentComplex K c)).space := by
      rw [boundaryComplex_space_of_isPLHomeomorphOn (connectedComponentComplex K c)
        (connectedComponentComplex Q (e c)) (hK.connectedComponentComplex c) hf]
      simpa only [image_id] using hfixed.image_eq
    exact (h c H hH (hHQ.trans hbd.subset) hess).of_isPLHomeomorphOn hf hbd hfixed

end DifferentialGeometry.Topology.PiecewiseLinear
