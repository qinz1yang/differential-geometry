/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.Connected.BicollarComplement
public import DifferentialGeometry.Topology.PiecewiseLinear.AnnulusBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.AnnulusEuler
public import DifferentialGeometry.Topology.PiecewiseLinear.CylinderEndMap
public import DifferentialGeometry.Topology.PiecewiseLinear.EulerPolyhedra
public import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldRelativeTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.MobiusEmbedding
public import DifferentialGeometry.Topology.PiecewiseLinear.Orientation
public import DifferentialGeometry.Topology.PiecewiseLinear.PrismBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceCircleBicollar
public import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceSubcomplexComplement

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

open Classical in
theorem IsCombinatorialManifold.exists_annulus_complement
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) {J : Set F} (hJ : IsPLSphere 1 J)
    {a b : ℝ} (hab : a < b) {W : Set E} {ρ : F × ℝ → E}
    (hρ : IsPLHomeomorphOn ρ (J ×ˢ Icc a b) W) (hWK : W ⊆ K.space) :
    ∃ A R : Geometry.SimplicialComplex ℝ E, A.faces.Finite ∧ R.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary 2 A ∧ IsCombinatorialManifoldWithBoundary 2 R ∧
      A.space = W ∧ R.space = closure (K.space \ W) ∧
      (boundaryComplex 2 A).space = ρ '' (J ×ˢ {a, b}) ∧
      (boundaryComplex 2 R).space = ρ '' (J ×ˢ {a, b}) ∧
      A.space ∩ R.space = ρ '' (J ×ˢ {a, b}) ∧ A.space ∪ R.space = K.space := by
  obtain ⟨A, hAfin, hA, -, hAspace, hAbd⟩ := hρ.exists_annulus_complex hJ hab
  let _ : Finite A.faces := hAfin.to_subtype
  have hAK : A.space ⊆ K.space := hAspace.subset.trans hWK
  obtain ⟨R, hRfin, hR, hRspace, hRbd⟩ :=
    hK.exists_isCombinatorialManifoldWithBoundary_closure_sdiff_two hA hAK
  have hKbd : (boundaryComplex 2 K).space = ∅ := by
    rw [Geometry.SimplicialComplex.space, hK.boundaryComplex_faces_eq_empty K]
    simp
  have hinter : A.space ∩ R.space = ρ '' (J ×ˢ {a, b}) := by
    rw [hRspace, ← hAbd]
    exact inter_closure_sdiff_eq_boundaryComplex_of_disjoint_boundary K A
      hK.isCombinatorialManifoldWithBoundary hA hAK (by rw [hKbd]; exact disjoint_empty _)
  have hcover : A.space ∪ R.space = K.space := by
    rw [hRspace]
    apply Subset.antisymm
    · exact union_subset hAK (closure_minimal sdiff_subset (isPolyhedron_space K).isClosed)
    · intro x hx
      by_cases hxA : x ∈ A.space
      · exact Or.inl hxA
      · exact Or.inr (subset_closure ⟨hx, hxA⟩)
  exact ⟨A, R, hAfin, hRfin, hA, hR, hAspace, by rwa [hAspace] at hRspace,
    hAbd, hRbd.trans hAbd, hinter, hcover⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsCombinatorialManifold.exists_annulus_complement_of_isOrientable
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) (hor : IsOrientable 2 K)
    {J U : Set E} (hJ : IsPLSphere 1 J) (hJK : J ⊆ K.space)
    (hU : U ∈ 𝓝ˢ[K.space] J) :
    ∃ (R : Geometry.SimplicialComplex ℝ E) (hRfin : R.faces.Finite),
      letI := hRfin.to_subtype
      IsCombinatorialManifoldWithBoundary 2 R ∧ IsOrientable 2 R ∧
      eulerChar R = eulerChar K ∧
      ∃ (W : Set E) (ρ : E × ℝ → E), IsPolyhedron W ∧ W ⊆ K.space ∧ W ⊆ U ∧
        W ∈ 𝓝ˢ[K.space] J ∧ IsPLHomeomorphOn ρ (J ×ˢ Icc (-1 : ℝ) 1) W ∧
        (∀ x ∈ J, ρ (x, 0) = x) ∧ R.space = closure (K.space \ W) ∧
        R.space ⊆ K.space \ J ∧
        (boundaryComplex 2 R).space = ρ '' (J ×ˢ {(-1 : ℝ), 1}) ∧
        W ∩ R.space = ρ '' (J ×ˢ {(-1 : ℝ), 1}) ∧ W ∪ R.space = K.space ∧
        IsPLSphere 1 (ρ '' (J ×ˢ {(-1 : ℝ)})) ∧ IsPLSphere 1 (ρ '' (J ×ˢ {(1 : ℝ)})) ∧
        Disjoint (ρ '' (J ×ˢ {(-1 : ℝ)})) (ρ '' (J ×ˢ {(1 : ℝ)})) ∧
        (IsPreconnected (K.space \ J) → IsConnected R.space) := by
  obtain ⟨W, ρ, hW, hWK, hWU, hWnhds, hρ, hzero⟩ :=
    hK.exists_bicollar_of_isPLSphere_one K hor hJ hJK hU
  obtain ⟨A, R, hAfin, hRfin, hA, hR, hAspace, hRspace, -, hRbd, hmeet, hcover⟩ :=
    hK.exists_annulus_complement K hJ (by norm_num : (-1 : ℝ) < 1) hρ hWK
  let _ : Finite A.faces := hAfin.to_subtype
  let _ : Finite R.faces := hRfin.to_subtype
  have hRK : R.space ⊆ K.space := by
    rw [hRspace]
    exact closure_minimal sdiff_subset (isPolyhedron_space K).isClosed
  have hRo : IsOrientable 2 R :=
    hor.of_space_subset K R hRK hK.isCombinatorialManifoldWithBoundary hR
  have hmeetW : W ∩ R.space = ρ '' (J ×ˢ {(-1 : ℝ), 1}) := by rwa [hAspace] at hmeet
  have hcoverW : W ∪ R.space = K.space := by rwa [hAspace] at hcover
  have hRc (hnonsep : IsPreconnected (K.space \ J)) : IsConnected R.space :=
    Topology.isConnected_complement_of_bicollar
    hJ.isConnected hJ.isPolyhedron.isCompact (isPolyhedron_space R).isClosed
    (by rwa [union_comm]) (by rwa [inter_comm])
    hρ.isPiecewiseAffineOn.continuousOn hρ.bijOn hzero hnonsep
  have hRχ : eulerChar R = eulerChar K :=
    eulerChar_eq_of_annulus_complement K A R hJ (by norm_num : (-1 : ℝ) < 1)
      (hAspace.symm ▸ hρ) hcover hmeet
  have hRJ : Disjoint R.space J := by
    apply disjoint_left.mpr
    intro x hxR hxJ
    obtain ⟨O, hO, hJO, hOW⟩ := mem_nhdsSetWithin.mp hWnhds
    rw [hRspace] at hxR
    obtain ⟨y, hyO, hyK, hyW⟩ := mem_closure_iff.mp hxR O hO (hJO hxJ)
    exact hyW (hOW ⟨hyO, hyK⟩)
  have hleft : J ×ˢ {(-1 : ℝ)} ⊆ J ×ˢ Icc (-1 : ℝ) 1 :=
    fun _ hx => ⟨hx.1, hx.2.symm ▸ ⟨le_rfl, by norm_num⟩⟩
  have hright : J ×ˢ {(1 : ℝ)} ⊆ J ×ˢ Icc (-1 : ℝ) 1 :=
    fun _ hx => ⟨hx.1, hx.2.symm ▸ ⟨by norm_num, le_rfl⟩⟩
  have hJ₀ : IsPLSphere 1 (ρ '' (J ×ˢ {(-1 : ℝ)})) := hJ.of_isPLHomeomorphOn
    ((hJ.isPolyhedron.isPLHomeomorphOn_prod_const (-1 : ℝ)).trans
      (hρ.restrict (isPolyhedron_prod_singleton hJ.isPolyhedron (-1 : ℝ)) hleft))
  have hJ₁ : IsPLSphere 1 (ρ '' (J ×ˢ {(1 : ℝ)})) := hJ.of_isPLHomeomorphOn
    ((hJ.isPolyhedron.isPLHomeomorphOn_prod_const (1 : ℝ)).trans
      (hρ.restrict (isPolyhedron_prod_singleton hJ.isPolyhedron (1 : ℝ)) hright))
  have hdis : Disjoint (ρ '' (J ×ˢ {(-1 : ℝ)})) (ρ '' (J ×ˢ {(1 : ℝ)})) := by
    apply disjoint_left.mpr
    rintro x ⟨u, hu, hux⟩ ⟨v, hv, hvx⟩
    have heq := hρ.bijOn.injOn (hleft hu) (hright hv) (hux.trans hvx.symm)
    have ht := hu.2.symm.trans ((congrArg Prod.snd heq).trans hv.2)
    norm_num at ht
  exact ⟨R, hRfin, hR, hRo, hRχ, W, ρ, hW, hWK, hWU, hWnhds, hρ, hzero,
    hRspace, fun x hx => ⟨hRK hx, fun hxJ => disjoint_left.mp hRJ hx hxJ⟩,
    hRbd, hmeetW, hcoverW, hJ₀, hJ₁, hdis, hRc⟩

end DifferentialGeometry.Topology.PiecewiseLinear
