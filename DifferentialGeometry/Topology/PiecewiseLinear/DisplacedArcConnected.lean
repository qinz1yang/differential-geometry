/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.ArcSubset
public import DifferentialGeometry.Topology.PiecewiseLinear.BranchCollarPrismLevel
public import DifferentialGeometry.Topology.Connected.Interval

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

section Circle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsPLSphere.isPLBall_one_of_isClosed_of_isConnected_of_ssubset {S C : Set E}
    (hS : IsPLSphere 1 S) (hclosed : IsClosed C) (hconn : IsConnected C)
    (hne : C.Nontrivial) (hCS : C ⊂ S) : IsPLBall 1 C := by
  obtain ⟨A, hA, hCA, -⟩ := hS.exists_isPLBall_one_superset_of_ssubset hclosed hCS
  exact hA.isPLBall_one_of_isCompact_of_isConnected
    (hS.isPolyhedron.isCompact.of_isClosed_subset hclosed hCS.1) hconn hne hCA

theorem IsPLSphere.isPLBall_one_closure_of_isConnected_of_ssubset {S W : Set E}
    (hS : IsPLSphere 1 S) (hconn : IsConnected W) (hne : W.Nontrivial)
    (hproper : closure W ⊂ S) : IsPLBall 1 (closure W) :=
  hS.isPLBall_one_of_isClosed_of_isConnected_of_ssubset isClosed_closure hconn.closure
    (hne.mono subset_closure) hproper

theorem IsPLSphere.exists_isPLHomeomorphOn_Icc_closure_of_isConnected_of_ssubset {S W : Set E}
    (hS : IsPLSphere 1 S) (hconn : IsConnected W) (hne : W.Nontrivial)
    (hproper : closure W ⊂ S) :
    ∃ θ : ℝ → E, IsPLHomeomorphOn θ (Icc (0 : ℝ) 1) (closure W) :=
  exists_isPLHomeomorphOn_Icc_of_isPLBall_one
    (hS.isPLBall_one_closure_of_isConnected_of_ssubset hconn hne hproper)

theorem sdiff_subset_endpoints_of_isConnected_of_closure_eq {J W : Set E} {θ : ℝ → E}
    (hθ : IsPLHomeomorphOn θ (Icc (0 : ℝ) 1) J) (hconn : IsConnected W)
    (hcl : closure W = J) : J \ W ⊆ {θ 0, θ 1} := by
  exact
    DifferentialGeometry.Topology.sdiff_subset_endpoints_of_isConnected_of_closure_eq_of_isHomeomorphOn
      ⟨hθ.homeomorph, fun x => rfl⟩ hconn hcl

end Circle

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

theorem exists_isPLHomeomorphOn_Icc_displacedArc_of_isConnected (D : SingularTwoCell M)
    {W : Set (EuclideanSpace ℝ (Fin 2))} (hconn : IsConnected W) (hne : W.Nontrivial)
    (hproper : closure W ⊂ frontier D.domain) :
    ∃ θ : ℝ → EuclideanSpace ℝ (Fin 2),
      IsPLHomeomorphOn θ (Icc (0 : ℝ) 1) (closure W) ∧
      closure W ⊆ frontier D.domain ∧ closure W \ W ⊆ {θ 0, θ 1} := by
  obtain ⟨θ, hθ⟩ :=
D.isPLBall_domain.isPLSphere_frontier.exists_isPLHomeomorphOn_Icc_closure_of_isConnected_of_ssubset
      hconn hne hproper
  exact ⟨θ, hθ, hproper.1,
    sdiff_subset_endpoints_of_isConnected_of_closure_eq hθ hconn rfl⟩

open Classical in
theorem exists_collarExtension_image_inter_boundary_of_displacedArc
    {D : SingularTwoCell M} {BdM N : Set M} {hslide : M → M}
    {P A B W Δ' : Set (EuclideanSpace ℝ (Fin 2))} {θ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {ρ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {τ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (hec : ec ∈ (plGroupoid 3).maximalAtlas M)
    (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) (n : EuclideanSpace ℝ (Fin 3)) (hn : ℓ n = 1)
    (hBd : ∀ y ∈ ec.target, ec.symm y ∈ BdM ↔ ℓ y = 0)
    (hbdpre : D.domain ∩ D ⁻¹' BdM ⊆ frontier D.domain)
    (hDN : MapsTo D D.domain N)
    (hrefl : ∀ x ∈ N, hslide x ∈ BdM → x ∈ BdM)
    (hgpl : IsPLOn 2 3 (P.piecewise (hslide ∘ D) D) D.domain)
    (hΔ'ball : IsPLBall 2 Δ') (hsubint : D.domain ⊆ interior Δ')
    (hρid : ∀ x ∈ D.domain, ρ x = x)
    (hρfr : MapsTo ρ (Δ' \ D.domain) (frontier D.domain))
    (hρsurj : frontier D.domain ⊆ ρ '' frontier Δ')
    (hτ0 : ∀ x ∈ D.domain, τ x = 0) (hτ1 : ∀ x ∈ frontier Δ', τ x = 1)
    (hconn : IsConnected W)
    (hθ : IsPLHomeomorphOn θ (Icc (0 : ℝ) 1) (closure W))
    (hWfr : closure W ⊆ frontier D.domain)
    (hinj : InjOn (P.piecewise (hslide ∘ D) D) (closure W))
    (hqsrc : MapsTo (P.piecewise (hslide ∘ D) D) (closure W) ec.source)
    (hfr : ∀ z ∈ frontier D.domain, z ∉ closure W → P.piecewise (hslide ∘ D) D z ∈ BdM)
    (hApoly : IsPolyhedron A) (hBpoly : IsPolyhedron B)
    (hunion : A ∪ B = Δ' \ interior D.domain)
    (hρA : IsPiecewiseAffineOn ρ A) (hτA : IsPiecewiseAffineOn τ A)
    (hρB : IsPiecewiseAffineOn ρ B)
    (hmapA : MapsTo (fun x => (ρ x, τ x)) A (closure W ×ˢ Icc (0 : ℝ) 1))
    (hmapB : MapsTo ρ B (frontier D.domain))
    (hBbd : ∀ x ∈ B, P.piecewise (hslide ∘ D) D (ρ x) ∈ BdM)
    {c : ℝ} (hc : 0 < c)
    (hle : ∀ z ∈ closure W, ℓ (ec (P.piecewise (hslide ∘ D) D z)) ≤ 0)
    (hge : ∀ z ∈ closure W, -c ≤ ℓ (ec (P.piecewise (hslide ∘ D) D z)))
    (hWdisp : ∀ z ∈ closure W, ℓ (ec (P.piecewise (hslide ∘ D) D z)) = 0 ↔ z ∉ W)
    (hθ0 : θ 0 ∉ W) (hθ1 : θ 1 ∉ W)
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : Convex ℝ S)
    (hbS : MapsTo (fun z => ec (P.piecewise (hslide ∘ D) D z)) (closure W) S)
    (hdS : MapsTo (fun z => boundaryDrop ℓ n (ec (P.piecewise (hslide ∘ D) D z)))
      (closure W) S)
    (hslab : ∀ v ∈ S, ∀ r : ℝ, 0 ≤ r → r ≤ c → boundaryDrop ℓ n v - r • n ∈ ec.target) :
    ∃ G : SingularTwoCell M, G.domain = Δ' ∧
      EqOn G (P.piecewise (hslide ∘ D) D) D.domain ∧
      Set.range G.boundary ⊆ BdM ∧
      G '' G.domain ∩ BdM = Set.range G.boundary := by
  have hJW : closure W \ W ⊆ {θ 0, θ 1} :=
    sdiff_subset_endpoints_of_isConnected_of_closure_eq hθ hconn rfl
  have hθ0J : θ 0 ∈ closure W := hθ.bijOn.mapsTo ⟨le_rfl, zero_le_one⟩
  have hθ1J : θ 1 ∈ closure W := hθ.bijOn.mapsTo ⟨zero_le_one, le_rfl⟩
  refine exists_collarExtension_image_inter_boundary_of_levelPrism_over_arc ec hec ℓ n hn hBd
    hbdpre hDN hrefl hgpl hΔ'ball hsubint hρid hρfr hρsurj hτ0 hτ1 hθ hWfr hinj hqsrc hfr
    hApoly hBpoly hunion hρA hτA hρB hmapA hmapB hBbd hc hle hge
    ((hWdisp _ hθ0J).mpr hθ0) ((hWdisp _ hθ1J).mpr hθ1) ?_ hS hbS hdS hslab
  intro z hz hz0
  exact hJW ⟨hz, (hWdisp z hz).mp hz0⟩

end DifferentialGeometry.Topology.PiecewiseLinear
