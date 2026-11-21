/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.BranchSeparationBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.PlanarBallExterior

@[expose] public section

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

open Classical in
theorem preimage_boundary_subset_frontier_piecewise_postcomp
    {D : SingularTwoCell M} {BdM N : Set M} {h : M → M}
    {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hbdpre : D.domain ∩ D ⁻¹' BdM ⊆ frontier D.domain)
    (hDN : MapsTo D D.domain N)
    (hrefl : ∀ x ∈ N, h x ∈ BdM → x ∈ BdM) :
    D.domain ∩ P.piecewise (h ∘ D) D ⁻¹' BdM ⊆ frontier D.domain := by
  rintro x ⟨hx, hmem⟩
  by_cases hxP : x ∈ P
  · rw [Set.mem_preimage, Set.piecewise_eq_of_mem _ _ _ hxP] at hmem
    exact hbdpre ⟨hx, hrefl (D x) (hDN hx) hmem⟩
  · rw [Set.mem_preimage, Set.piecewise_eq_of_notMem _ _ _ hxP] at hmem
    exact hbdpre ⟨hx, hmem⟩

open Classical in
theorem image_inter_boundary_subset_image_frontier_piecewise_postcomp
    {D : SingularTwoCell M} {BdM N : Set M} {h : M → M}
    {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hbdpre : D.domain ∩ D ⁻¹' BdM ⊆ frontier D.domain)
    (hDN : MapsTo D D.domain N)
    (hrefl : ∀ x ∈ N, h x ∈ BdM → x ∈ BdM) :
    P.piecewise (h ∘ D) D '' D.domain ∩ BdM ⊆
      P.piecewise (h ∘ D) D '' frontier D.domain := by
  rintro _ ⟨⟨x, hx, rfl⟩, hmem⟩
  exact ⟨x, preimage_boundary_subset_frontier_piecewise_postcomp hbdpre hDN hrefl ⟨hx, hmem⟩,
    rfl⟩

open Classical in
theorem image_inter_boundary_of_collarExtension
    {D G : SingularTwoCell M} {BdM N : Set M} {h : M → M}
    {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hbdpre : D.domain ∩ D ⁻¹' BdM ⊆ frontier D.domain)
    (hDN : MapsTo D D.domain N)
    (hrefl : ∀ x ∈ N, h x ∈ BdM → x ∈ BdM)
    (hext : EqOn G (P.piecewise (h ∘ D) D) D.domain)
    (houter : Set.range G.boundary ⊆ BdM)
    (hannulus : G '' (G.domain \ D.domain) ∩ BdM ⊆ Set.range G.boundary)
    (hseam : P.piecewise (h ∘ D) D '' frontier D.domain ∩ BdM ⊆ Set.range G.boundary) :
    G '' G.domain ∩ BdM = Set.range G.boundary := by
  apply Subset.antisymm
  · rintro _ ⟨⟨x, hx, rfl⟩, hmem⟩
    by_cases hxD : x ∈ D.domain
    · rw [hext hxD] at hmem ⊢
      refine hseam ⟨⟨x, ?_, rfl⟩, hmem⟩
      exact preimage_boundary_subset_frontier_piecewise_postcomp hbdpre hDN hrefl ⟨hxD, hmem⟩
    · exact hannulus ⟨⟨x, ⟨hx, hxD⟩, rfl⟩, hmem⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨⟨(z : EuclideanSpace ℝ (Fin 2)), G.frontier_subset_domain z.2, rfl⟩,
      houter ⟨z, rfl⟩⟩

namespace NormalSingularCellData

variable [T2Space M] {D : SingularTwoCell M} {BdM B : Set M}

open Classical in
theorem exists_separated_cell_boundary_preimage_along_boundary_branch
    (hD : NormalSingularCellData D BdM B)
    (cb : hD.singularSet.Branch) {W : Set M} {P Pc Q : Set (EuclideanSpace ℝ (Fin 2))}
    {d R a b c : ℝ}
    (E : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (hE : E ∈ (plGroupoid 3).maximalAtlas M)
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (ℝ × ℝ × ℝ))
    (he : IsPiecewiseAffineOn e e.source) (hei : IsPiecewiseAffineOn e.symm e.target)
    (hesrc : e.source ⊆ E.target)
    (hd : 0 ≤ d) (hcR : c + 2 * d ≤ R) (hbd : b < d)
    (hsupp : slideSupportLong R ⊆ e.target)
    (hAt : slideBandA c ⊆ e.target) (hBt : slideBandQ a b ⊆ e.target)
    (hSK : hD.singularSet.branchCarrier cb ⊆ E.symm '' (e.symm '' slideSupportLong R))
    (hW : W ∈ 𝓝ˢ (E.symm '' (e.symm '' slideSupportLong R)))
    (hA : D '' P ∩ E.symm '' (e.symm '' slideSupportLong R) ⊆
      E.symm '' (e.symm '' slideBandA c))
    (hB : D '' Q ∩ E.symm '' (e.symm '' slideSupportLong R) ⊆
      E.symm '' (e.symm '' slideBandQ a b))
    (hAB : D '' P ∩ D '' Q ⊆ E.symm '' (e.symm '' slideSupportLong R))
    (hdom : P ∪ Pc = D.domain) (hPpoly : IsPolyhedron P) (hPcpoly : IsPolyhedron Pc)
    (hinjP : InjOn D P) (hinjQ : InjOn D (Q ∩ D ⁻¹' W)) (hPcQ : Pc ∩ D ⁻¹' W ⊆ Q)
    (hseam : ∀ x ∈ P ∩ Pc, D x ∉ W)
    (hclean : doublePointSet D D.domain ∩ W ⊆ hD.singularSet.branchCarrier cb)
    {N : Set M} {N₁ Bd₁ : Set (EuclideanSpace ℝ (Fin 3))}
    (hNE : ∀ x ∈ E.source, x ∈ N ↔ E x ∈ N₁)
    (hN₁ : ∀ y ∈ e.source, y ∈ N₁ ↔ 0 ≤ (e y).1)
    (hBdE : ∀ x ∈ E.source, x ∈ BdM ↔ E x ∈ Bd₁)
    (hBd₁ : ∀ y ∈ e.source, y ∈ Bd₁ ↔ (e y).1 = 0)
    (hDN : MapsTo D D.domain N)
    (hbdpre : D.domain ∩ D ⁻¹' BdM ⊆ frontier D.domain)
    (hdpos : 0 < d) (hRpos : 0 < R)
    (hconnA : IsConnected (frontier D.domain ∩ P ∩
      {z | D z ∈ E.source ∧ E (D z) ∈ e.source ∧
        |(e (E (D z))).2.1| + |(e (E (D z))).2.2| < 1})) :
    ∃ (U : Set M) (h : M → M), IsOpen U ∧ hD.singularSet.branchCarrier cb ⊆ U ∧
      closure U ⊆ W ∧ IsPL 3 3 h ∧ Function.Injective h ∧ EqOn h id Uᶜ ∧ MapsTo h U U ∧
      Disjoint (h '' (D '' P)) (D '' Q) ∧
      IsPLOn 2 3 (P.piecewise (h ∘ D) D) D.domain ∧
      IsLocallyInjective (D.domain.domRestrict (P.piecewise (h ∘ D) D)) ∧
      (∀ y, (D.domain ∩ P.piecewise (h ∘ D) D ⁻¹' {y}).encard ≤ 2) ∧
      (∀ y ∉ U, P.piecewise (h ∘ D) D ⁻¹' {y} = D ⁻¹' {y}) ∧
      doublePointSet (P.piecewise (h ∘ D) D) D.domain =
        doublePointSet D D.domain \ hD.singularSet.branchCarrier cb ∧
      D.domain ∩ P.piecewise (h ∘ D) D ⁻¹' BdM ⊆ frontier D.domain ∧
      P.piecewise (h ∘ D) D '' D.domain ∩ BdM ⊆
        P.piecewise (h ∘ D) D '' frontier D.domain ∧
      IsConnected {z | z ∈ frontier D.domain ∧ P.piecewise (h ∘ D) D z ∉ BdM} := by
  obtain ⟨U, h, hUopen, hSU, hUW, hhpl, hhinj, hhfix, hhmap, hhN, hhrefl, hdisj, hgpl, hgloc,
    hgcard, hgfib, hgdouble, hhdisp⟩ :=
    hD.exists_separated_cell_along_boundary_branch cb E hE e he hei hesrc hd hcR hbd hsupp
      hAt hBt hSK hW hA hB hAB hdom hPpoly hPcpoly hinjP hinjQ hPcQ hseam hclean
  have hreflM : ∀ x ∈ N, h x ∈ BdM → x ∈ BdM := hhrefl N BdM N₁ Bd₁ hNE hN₁ hBdE hBd₁
  have hbdfr : ∀ z ∈ frontier D.domain, D z ∈ BdM := by
    intro z hz
    have hmem : D z ∈ Set.range D.boundary := ⟨⟨z, hz⟩, D.boundary_apply ⟨z, hz⟩⟩
    rw [← hD.image_inter_boundary] at hmem
    exact hmem.2
  have hsets : {z | z ∈ frontier D.domain ∧ P.piecewise (h ∘ D) D z ∉ BdM}
      = frontier D.domain ∩ P ∩
        {z | D z ∈ E.source ∧ E (D z) ∈ e.source ∧
          |(e (E (D z))).2.1| + |(e (E (D z))).2.2| < 1} := by
    ext z
    constructor
    · rintro ⟨hzfr, hznot⟩
      by_cases hzP : z ∈ P
      · rw [Set.piecewise_eq_of_mem _ _ _ hzP] at hznot
        exact ⟨⟨hzfr, hzP⟩,
          (hhdisp BdM Bd₁ hBdE hBd₁ hdpos hRpos (D z) (hbdfr z hzfr)).mp hznot⟩
      · rw [Set.piecewise_eq_of_notMem _ _ _ hzP] at hznot
        exact absurd (hbdfr z hzfr) hznot
    · rintro ⟨⟨hzfr, hzP⟩, hzc⟩
      refine ⟨hzfr, ?_⟩
      rw [Set.piecewise_eq_of_mem _ _ _ hzP]
      exact (hhdisp BdM Bd₁ hBdE hBd₁ hdpos hRpos (D z) (hbdfr z hzfr)).mpr hzc
  exact ⟨U, h, hUopen, hSU, hUW, hhpl, hhinj, hhfix, hhmap, hdisj, hgpl, hgloc, hgcard,
    hgfib, hgdouble,
    preimage_boundary_subset_frontier_piecewise_postcomp hbdpre hDN hreflM,
    image_inter_boundary_subset_image_frontier_piecewise_postcomp hbdpre hDN hreflM,
    hsets ▸ hconnA⟩

end NormalSingularCellData

end DifferentialGeometry.Topology.PiecewiseLinear

end

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

theorem notMem_of_mem_frontier_of_subset_interior {D G : SingularTwoCell M}
    (hGdom : D.domain ⊆ interior G.domain) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier G.domain) : x ∉ D.domain := by
  intro hxD
  have hmem : x ∈ closure G.domain \ interior G.domain := hx
  exact hmem.2 (hGdom hxD)

theorem range_boundary_subset_boundary_of_boundarySweep {D G : SingularTwoCell M}
    {BdM : Set M} {g : EuclideanSpace ℝ (Fin 2) → M}
    {ρ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {τ : EuclideanSpace ℝ (Fin 2) → ℝ} {Φ : M → ℝ → M}
    (hGdom : D.domain ⊆ interior G.domain)
    (hρfr : MapsTo ρ (G.domain \ D.domain) (frontier D.domain))
    (hτ1 : ∀ x ∈ frontier G.domain, τ x = 1)
    (hGann : ∀ x ∈ G.domain \ D.domain, G x = Φ (g (ρ x)) (τ x))
    (hΦ1 : ∀ z ∈ frontier D.domain, Φ (g z) 1 ∈ BdM) :
    Set.range G.boundary ⊆ BdM := by
  rintro _ ⟨z, rfl⟩
  have hzfr : (z : EuclideanSpace ℝ (Fin 2)) ∈ frontier G.domain := z.2
  have hzd : (z : EuclideanSpace ℝ (Fin 2)) ∈ G.domain \ D.domain :=
    ⟨G.frontier_subset_domain hzfr, notMem_of_mem_frontier_of_subset_interior hGdom hzfr⟩
  rw [SingularTwoCell.boundary_apply, hGann _ hzd, hτ1 _ hzfr]
  exact hΦ1 _ (hρfr hzd)

theorem image_sdiff_inter_boundary_subset_of_boundarySweep {D G : SingularTwoCell M}
    {BdM : Set M} {g : EuclideanSpace ℝ (Fin 2) → M}
    {ρ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {τ : EuclideanSpace ℝ (Fin 2) → ℝ} {Φ : M → ℝ → M}
    (hGdom : D.domain ⊆ interior G.domain)
    (hρfr : MapsTo ρ (G.domain \ D.domain) (frontier D.domain))
    (hρsurj : frontier D.domain ⊆ ρ '' frontier G.domain)
    (hτ1 : ∀ x ∈ frontier G.domain, τ x = 1)
    (hGann : ∀ x ∈ G.domain \ D.domain, G x = Φ (g (ρ x)) (τ x))
    (hΦfix : ∀ y ∈ BdM, ∀ s : ℝ, Φ y s = y)
    (hΦmem : ∀ z ∈ frontier D.domain, ∀ s : ℝ, Φ (g z) s ∈ BdM → g z ∈ BdM ∨ s = 1) :
    G '' (G.domain \ D.domain) ∩ BdM ⊆ Set.range G.boundary := by
  rintro _ ⟨⟨x, hx, rfl⟩, hmem⟩
  have hzfr : ρ x ∈ frontier D.domain := hρfr hx
  obtain ⟨x', hx'fr, hx'eq⟩ := hρsurj hzfr
  have hx'd : x' ∈ G.domain \ D.domain :=
    ⟨G.frontier_subset_domain hx'fr, notMem_of_mem_frontier_of_subset_interior hGdom hx'fr⟩
  rw [hGann x hx] at hmem
  have hkey : G x = G x' := by
    rw [hGann x hx, hGann x' hx'd, hx'eq, hτ1 x' hx'fr]
    rcases hΦmem (ρ x) hzfr (τ x) hmem with hbd | hs
    · rw [hΦfix _ hbd, hΦfix _ hbd]
    · rw [hs]
  exact ⟨⟨x', hx'fr⟩, hkey.symm⟩

theorem image_frontier_inter_boundary_subset_of_boundarySweep {D G : SingularTwoCell M}
    {BdM : Set M} {g : EuclideanSpace ℝ (Fin 2) → M}
    {ρ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {τ : EuclideanSpace ℝ (Fin 2) → ℝ} {Φ : M → ℝ → M}
    (hGdom : D.domain ⊆ interior G.domain)
    (hρsurj : frontier D.domain ⊆ ρ '' frontier G.domain)
    (hτ1 : ∀ x ∈ frontier G.domain, τ x = 1)
    (hGann : ∀ x ∈ G.domain \ D.domain, G x = Φ (g (ρ x)) (τ x))
    (hΦfix : ∀ y ∈ BdM, ∀ s : ℝ, Φ y s = y) :
    g '' frontier D.domain ∩ BdM ⊆ Set.range G.boundary := by
  rintro _ ⟨⟨z, hz, rfl⟩, hmem⟩
  obtain ⟨x', hx'fr, hx'eq⟩ := hρsurj hz
  have hx'd : x' ∈ G.domain \ D.domain :=
    ⟨G.frontier_subset_domain hx'fr, notMem_of_mem_frontier_of_subset_interior hGdom hx'fr⟩
  refine ⟨⟨x', hx'fr⟩, ?_⟩
  change G x' = g z
  rw [hGann x' hx'd, hx'eq, hτ1 x' hx'fr, hΦfix _ hmem]

open Classical in
theorem exists_singularTwoCell_of_boundarySweep {D : SingularTwoCell M}
    {g : EuclideanSpace ℝ (Fin 2) → M} {Δ' : Set (EuclideanSpace ℝ (Fin 2))}
    {ρ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {τ : EuclideanSpace ℝ (Fin 2) → ℝ} {Φ : M → ℝ → M}
    (hgpl : IsPLOn 2 3 g D.domain) (hΔ' : IsPLBall 2 Δ') (hsub : D.domain ⊆ Δ')
    (hρid : ∀ x ∈ D.domain, ρ x = x) (hτ0 : ∀ x ∈ D.domain, τ x = 0)
    (hΦ0 : ∀ y : M, Φ y 0 = y)
    (hann : IsPLOn 2 3 (fun x => Φ (g (ρ x)) (τ x)) (Δ' \ interior D.domain)) :
    ∃ G : SingularTwoCell M, G.domain = Δ' ∧ (∀ x ∈ D.domain, G x = g x) ∧
      ∀ x ∈ Δ' \ D.domain, G x = Φ (g (ρ x)) (τ x) := by
  have hDclosed : IsClosed D.domain := D.isPLBall_domain.isPolyhedron.isCompact.isClosed
  have hΔclosed : IsClosed Δ' := hΔ'.isPolyhedron.isCompact.isClosed
  have hQclosed : IsClosed (Δ' \ interior D.domain) := hΔclosed.sdiff isOpen_interior
  have hunion : D.domain ∪ (Δ' \ interior D.domain) = Δ' := by
    apply Subset.antisymm
    · exact union_subset hsub Set.sdiff_subset
    · intro x hx
      by_cases hxi : x ∈ interior D.domain
      · exact Or.inl (interior_subset hxi)
      · exact Or.inr ⟨hx, hxi⟩
  have hagree : EqOn g (fun x => Φ (g (ρ x)) (τ x))
      (D.domain ∩ (Δ' \ interior D.domain)) := by
    rintro x ⟨hxD, -⟩
    change g x = Φ (g (ρ x)) (τ x)
    rw [hρid x hxD, hτ0 x hxD, hΦ0]
  have hpl : IsPLOn 2 3 (D.domain.piecewise g (fun x => Φ (g (ρ x)) (τ x))) Δ' := by
    have hpiece := hgpl.piecewise_of_isClosed hann hDclosed hQclosed hagree
    rwa [hunion] at hpiece
  refine ⟨⟨Δ', hΔ', D.domain.piecewise g (fun x => Φ (g (ρ x)) (τ x)), hpl⟩, rfl, ?_, ?_⟩
  · intro x hx
    change D.domain.piecewise g (fun x => Φ (g (ρ x)) (τ x)) x = g x
    exact Set.piecewise_eq_of_mem _ _ _ hx
  · rintro x ⟨-, hx⟩
    change D.domain.piecewise g (fun x => Φ (g (ρ x)) (τ x)) x = Φ (g (ρ x)) (τ x)
    exact Set.piecewise_eq_of_notMem _ _ _ hx

open Classical in
theorem exists_collarExtension_image_inter_boundary_of_exteriorCollapse
    {D : SingularTwoCell M} {BdM N : Set M} {h : M → M}
    {P : Set (EuclideanSpace ℝ (Fin 2))} {Φ : M → ℝ → M}
    {Δ' : Set (EuclideanSpace ℝ (Fin 2))}
    {ρ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {τ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hbdpre : D.domain ∩ D ⁻¹' BdM ⊆ frontier D.domain)
    (hDN : MapsTo D D.domain N)
    (hrefl : ∀ x ∈ N, h x ∈ BdM → x ∈ BdM)
    (hgpl : IsPLOn 2 3 (P.piecewise (h ∘ D) D) D.domain)
    (hΔ'ball : IsPLBall 2 Δ') (hsubint : D.domain ⊆ interior Δ')
    (hρid : ∀ x ∈ D.domain, ρ x = x)
    (hρfr : MapsTo ρ (Δ' \ D.domain) (frontier D.domain))
    (hρsurj : frontier D.domain ⊆ ρ '' frontier Δ')
    (hτ0 : ∀ x ∈ D.domain, τ x = 0) (hτ1 : ∀ x ∈ frontier Δ', τ x = 1)
    (hΦ0 : ∀ y : M, Φ y 0 = y)
    (hΦ1 : ∀ z ∈ frontier D.domain, Φ (P.piecewise (h ∘ D) D z) 1 ∈ BdM)
    (hΦfix : ∀ y ∈ BdM, ∀ s : ℝ, Φ y s = y)
    (hΦmem : ∀ z ∈ frontier D.domain, ∀ s : ℝ,
      Φ (P.piecewise (h ∘ D) D z) s ∈ BdM → P.piecewise (h ∘ D) D z ∈ BdM ∨ s = 1)
    (hann : IsPLOn 2 3 (fun x => Φ (P.piecewise (h ∘ D) D (ρ x)) (τ x))
      (Δ' \ interior D.domain)) :
    ∃ G : SingularTwoCell M, G.domain = Δ' ∧
      EqOn G (P.piecewise (h ∘ D) D) D.domain ∧
      Set.range G.boundary ⊆ BdM ∧
      G '' G.domain ∩ BdM = Set.range G.boundary := by
  obtain ⟨G, hGdomeq, hGdisk, hGann⟩ :=
    exists_singularTwoCell_of_boundarySweep hgpl hΔ'ball (hsubint.trans interior_subset)
      hρid hτ0 hΦ0 hann
  have hGsub : D.domain ⊆ interior G.domain := by rw [hGdomeq]; exact hsubint
  have hGannG : ∀ x ∈ G.domain \ D.domain, G x = Φ (P.piecewise (h ∘ D) D (ρ x)) (τ x) := by
    rw [hGdomeq]
    exact hGann
  have hρfrG : MapsTo ρ (G.domain \ D.domain) (frontier D.domain) := by
    rw [hGdomeq]; exact hρfr
  have hρsurjG : frontier D.domain ⊆ ρ '' frontier G.domain := by
    rw [hGdomeq]; exact hρsurj
  have hτ1G : ∀ x ∈ frontier G.domain, τ x = 1 := by rw [hGdomeq]; exact hτ1
  have houter : Set.range G.boundary ⊆ BdM :=
    range_boundary_subset_boundary_of_boundarySweep hGsub hρfrG hτ1G hGannG hΦ1
  have hannulus : G '' (G.domain \ D.domain) ∩ BdM ⊆ Set.range G.boundary :=
    image_sdiff_inter_boundary_subset_of_boundarySweep hGsub hρfrG hρsurjG hτ1G hGannG hΦfix hΦmem
  have hseam : P.piecewise (h ∘ D) D '' frontier D.domain ∩ BdM ⊆ Set.range G.boundary :=
    image_frontier_inter_boundary_subset_of_boundarySweep hGsub hρsurjG hτ1G hGannG hΦfix
  exact ⟨G, hGdomeq, fun x hx => hGdisk x hx, houter,
    image_inter_boundary_of_collarExtension hbdpre hDN hrefl (fun x hx => hGdisk x hx)
      houter hannulus hseam⟩

open Classical in
theorem exists_collarExtension_image_inter_boundary_of_boundarySweep
    {D : SingularTwoCell M} {BdM N : Set M} {h : M → M}
    {P : Set (EuclideanSpace ℝ (Fin 2))} {Φ : M → ℝ → M}
    (hbdpre : D.domain ∩ D ⁻¹' BdM ⊆ frontier D.domain)
    (hDN : MapsTo D D.domain N)
    (hrefl : ∀ x ∈ N, h x ∈ BdM → x ∈ BdM)
    (hgpl : IsPLOn 2 3 (P.piecewise (h ∘ D) D) D.domain)
    (hΦ0 : ∀ y : M, Φ y 0 = y)
    (hΦ1 : ∀ z ∈ frontier D.domain, Φ (P.piecewise (h ∘ D) D z) 1 ∈ BdM)
    (hΦfix : ∀ y ∈ BdM, ∀ s : ℝ, Φ y s = y)
    (hΦmem : ∀ z ∈ frontier D.domain, ∀ s : ℝ,
      Φ (P.piecewise (h ∘ D) D z) s ∈ BdM → P.piecewise (h ∘ D) D z ∈ BdM ∨ s = 1)
    (hann : ∀ (Δ' : Set (EuclideanSpace ℝ (Fin 2)))
      (ρ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (τ : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsPLBall 2 Δ' → D.domain ⊆ interior Δ' →
      IsPiecewiseAffineOn ρ Δ' → IsPiecewiseAffineOn τ Δ' →
      MapsTo ρ Δ' D.domain → (∀ x ∈ D.domain, ρ x = x) →
      MapsTo ρ (Δ' \ D.domain) (frontier D.domain) →
      frontier D.domain ⊆ ρ '' frontier Δ' →
      (∀ x ∈ D.domain, τ x = 0) → (∀ x ∈ frontier Δ', τ x = 1) →
      IsPLOn 2 3 (fun x => Φ (P.piecewise (h ∘ D) D (ρ x)) (τ x)) (Δ' \ interior D.domain)) :
    ∃ G : SingularTwoCell M, D.domain ⊆ G.domain ∧
      EqOn G (P.piecewise (h ∘ D) D) D.domain ∧
      Set.range G.boundary ⊆ BdM ∧
      G '' G.domain ∩ BdM = Set.range G.boundary := by
  obtain ⟨Δ', ρ, τ, hΔ'ball, hsubint, hρpl, hτpl, hρmaps, hρid, hρfr, hρsurj, hτ0, hτ1, -⟩ :=
    exists_exteriorCollapse_of_isPLBall_two D.isPLBall_domain
  have hρid' : ∀ x ∈ D.domain, ρ x = x := fun x hx => hρid hx
  have hτ0' : ∀ x ∈ D.domain, τ x = 0 := fun x hx => by simpa using hτ0 hx
  have hτ1' : ∀ x ∈ frontier Δ', τ x = 1 := fun x hx => by simpa using hτ1 hx
  obtain ⟨G, hGdomeq, hGdisk, houter, himage⟩ :=
    exists_collarExtension_image_inter_boundary_of_exteriorCollapse hbdpre hDN hrefl hgpl
      hΔ'ball hsubint hρid' hρfr hρsurj hτ0' hτ1' hΦ0 hΦ1 hΦfix hΦmem
      (hann Δ' ρ τ hΔ'ball hsubint hρpl hτpl hρmaps hρid' hρfr hρsurj hτ0' hτ1')
  exact ⟨G, by rw [hGdomeq]; exact hsubint.trans interior_subset, hGdisk, houter, himage⟩

theorem isPLOn_comp_isPiecewiseAffineOn_of_mapsTo {n m p : ℕ} {N : Type u} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
    {f : EuclideanSpace ℝ (Fin n) → N}
    {μ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {R : Set (EuclideanSpace ℝ (Fin n))} {S : Set (EuclideanSpace ℝ (Fin p))}
    (hf : IsPLOn n m f R) (hμ : IsPiecewiseAffineOn μ S) (hmap : MapsTo μ S R) :
    IsPLOn p m (f ∘ μ) S := by
  intro x hx
  have hfx :=
    (StructureGroupoid.liftPropWithinAt_self_source).mp (hf (μ x) (hmap hx))
  apply (StructureGroupoid.liftPropWithinAt_self_source).mpr
  refine ⟨hfx.1.comp (hμ x hx).continuousWithinAt hmap, ?_⟩
  have hcomp := hfx.2.comp (hμ x hx)
  have hSR : S ∩ μ ⁻¹' R = S := inter_eq_left.mpr hmap
  rw [hSR] at hcomp
  exact IsPiecewiseAffineWithinAt.congr hcomp fun _ _ => rfl

theorem isPLOn_of_isPiecewiseAffineOn_factorization {n m p : ℕ} {N : Type u} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
    {f : EuclideanSpace ℝ (Fin n) → N}
    {μ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin p) → N}
    {R : Set (EuclideanSpace ℝ (Fin n))} {S : Set (EuclideanSpace ℝ (Fin p))}
    (hf : IsPLOn n m f R) (hμ : IsPiecewiseAffineOn μ S) (hmap : MapsTo μ S R)
    (hF : ∀ x ∈ S, F x = f (μ x)) : IsPLOn p m F S := by
  intro x hx
  exact piecewiseAffineProperty_localInvariantProp.liftPropWithinAt_congr_of_mem
    (isPLOn_comp_isPiecewiseAffineOn_of_mapsTo hf hμ hmap x hx) (fun y hy => hF y hy) hx

end DifferentialGeometry.Topology.PiecewiseLinear
