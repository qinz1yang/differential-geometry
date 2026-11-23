/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.CellPairBoundaryOrientation
public import DifferentialGeometry.Topology.PiecewiseLinear.BallComplement
public import DifferentialGeometry.Topology.PiecewiseLinear.HoledDiskBoundaryExtension
public import DifferentialGeometry.Topology.PiecewiseLinear.CircleAnnulusOrientation
public import DifferentialGeometry.Topology.PiecewiseLinear.DisjointGluing
public import DifferentialGeometry.Topology.PiecewiseLinear.PLBoundaryTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.PlanarBoundaryCollars
public import DifferentialGeometry.Topology.PiecewiseLinear.CirclePositiveConjugation
public import DifferentialGeometry.Topology.PiecewiseLinear.MarkedSphereBoundaryExtension

@[expose] public section

section
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsPLHomeomorphOn.exists_holed_surface_extension_of_planar_charts
    {ι : Type*} [Finite ι] {C C' : Set E3} {D D' : Set Plane}
    {A B : ι → Set Plane} {χ χ' : E3 → Plane}
    {f : Plane → Plane} {ψ : ι → Plane → Plane}
    (hχ : IsPLHomeomorphOn χ C D) (hχ' : IsPLHomeomorphOn χ' C' D')
    (hf : IsPLHomeomorphOn f D D')
    (hD : IsPLBall 2 D) (hD' : IsPLBall 2 D')
    (hA : ∀ i, IsPLBall 2 (A i)) (hB : ∀ i, IsPLBall 2 (B i))
    (hAD : ∀ i, A i ⊆ D) (hBD : ∀ i, B i ⊆ interior D')
    (hBdis : Pairwise fun i j => Disjoint (B i) (B j))
    (hmatch : ∀ i, f '' A i = B i)
    (hψ : ∀ i, IsPLHomeomorphOn (ψ i) (frontier (A i)) (frontier (B i)))
    (hpos : ∀ i, IsPLCirclePositive (frontier (B i))
      (ψ i ∘ Function.invFunOn f D)) :
    ∃ G : E3 → E3,
      IsPLHomeomorphOn G
        (Function.invFunOn χ C '' (D \ ⋃ i, interior (A i)))
        (Function.invFunOn χ' C' '' (D' \ ⋃ i, interior (B i))) ∧
      EqOn G (Function.invFunOn χ' C' ∘ f ∘ χ)
        (Function.invFunOn χ C '' frontier D) ∧
      ∀ i, EqOn G (Function.invFunOn χ' C' ∘ ψ i ∘ χ)
        (Function.invFunOn χ C '' frontier (A i)) := by
  let R := D \ ⋃ i, interior (A i)
  let R' := D' \ ⋃ i, interior (B i)
  obtain ⟨g, hg, hgf, hgψ⟩ :=
    hf.exists_holed_disk_extension_of_positive_boundary_corrections
      hD hD' hA hB hAD hBD hBdis hmatch hψ hpos
  have hR : IsPolyhedron R :=
    hD.isPolyhedron.sdiff_iUnion_interior_of_isPLBall_of_finrank (n := 1) (by simp) hA
  have hR' : IsPolyhedron R' :=
    hD'.isPolyhedron.sdiff_iUnion_interior_of_isPLBall_of_finrank (n := 1) (by simp) hB
  have hRD : R ⊆ D := sdiff_subset
  have hR'D' : R' ⊆ D' := sdiff_subset
  have hsource : IsPolyhedron (Function.invFunOn χ C '' R) :=
    hR.image_of_isPiecewiseAffineOn
      (hχ.symm.isPiecewiseAffineOn.mono_of_isPolyhedron hR hRD)
      (hχ.symm.bijOn.injOn.mono hRD)
  have hsourceC : Function.invFunOn χ C '' R ⊆ C := by
    rintro x ⟨y, hy, rfl⟩
    exact hχ.symm.bijOn.mapsTo (hRD hy)
  have hχRimage : χ '' (Function.invFunOn χ C '' R) = R := by
    apply Subset.antisymm
    · rintro z ⟨x, ⟨y, hy, rfl⟩, rfl⟩
      simpa only [hχ.bijOn.invOn_invFunOn.2 (hRD hy)] using hy
    · intro y hy
      exact ⟨Function.invFunOn χ C y, ⟨y, hy, rfl⟩,
        hχ.bijOn.invOn_invFunOn.2 (hRD hy)⟩
  have hχR : IsPLHomeomorphOn χ (Function.invFunOn χ C '' R) R := by
    have hr := hχ.restrict hsource hsourceC
    rwa [hχRimage] at hr
  have hχ'R' : IsPLHomeomorphOn (Function.invFunOn χ' C') R'
      (Function.invFunOn χ' C' '' R') := hχ'.symm.restrict hR' hR'D'
  refine ⟨Function.invFunOn χ' C' ∘ g ∘ χ, (hχR.trans hg).trans hχ'R', ?_, ?_⟩
  · rintro x ⟨y, hy, rfl⟩
    have hyD : y ∈ D := hD.isPolyhedron.isClosed.frontier_subset hy
    have hleft := hχ.bijOn.invOn_invFunOn.2 hyD
    change Function.invFunOn χ' C' (g (χ (Function.invFunOn χ C y))) =
      Function.invFunOn χ' C' (f (χ (Function.invFunOn χ C y)))
    rw [hleft, hgf hy]
  · intro i
    rintro x ⟨y, hy, rfl⟩
    have hyD : y ∈ D :=
      hAD i ((hA i).isPolyhedron.isClosed.frontier_subset hy)
    have hleft := hχ.bijOn.invOn_invFunOn.2 hyD
    change Function.invFunOn χ' C' (g (χ (Function.invFunOn χ C y))) =
      Function.invFunOn χ' C' (ψ i (χ (Function.invFunOn χ C y)))
    rw [hleft, hgψ i hy]

theorem IsPLHomeomorphOn.exists_holed_surface_extension_of_prescribed_boundary_maps
    {ι : Type*} [Finite ι] {C C' : Set E3} {D D' : Set Plane}
    {A B : ι → Set Plane} {χ χ' : E3 → Plane}
    {f : Plane → Plane} {φ : E3 → E3} {ψ : ι → E3 → E3}
    (hχ : IsPLHomeomorphOn χ C D) (hχ' : IsPLHomeomorphOn χ' C' D')
    (hf : IsPLHomeomorphOn f D D')
    (hD : IsPLBall 2 D) (hD' : IsPLBall 2 D')
    (hA : ∀ i, IsPLBall 2 (A i)) (hB : ∀ i, IsPLBall 2 (B i))
    (hAD : ∀ i, A i ⊆ D) (hBD : ∀ i, B i ⊆ interior D')
    (hBdis : Pairwise fun i j => Disjoint (B i) (B j))
    (hmatch : ∀ i, f '' A i = B i)
    (hφC : MapsTo φ (Function.invFunOn χ C '' frontier D) C')
    (hfφ : EqOn f (χ' ∘ φ ∘ Function.invFunOn χ C) (frontier D))
    (hψC : ∀ i, MapsTo (ψ i) (Function.invFunOn χ C '' frontier (A i)) C')
    (hψ : ∀ i, IsPLHomeomorphOn
      (χ' ∘ ψ i ∘ Function.invFunOn χ C) (frontier (A i)) (frontier (B i)))
    (hpos : ∀ i, IsPLCirclePositive (frontier (B i))
      ((χ' ∘ ψ i ∘ Function.invFunOn χ C) ∘ Function.invFunOn f D)) :
    ∃ G : E3 → E3,
      IsPLHomeomorphOn G
        (Function.invFunOn χ C '' (D \ ⋃ i, interior (A i)))
        (Function.invFunOn χ' C' '' (D' \ ⋃ i, interior (B i))) ∧
      EqOn G φ (Function.invFunOn χ C '' frontier D) ∧
      ∀ i, EqOn G (ψ i) (Function.invFunOn χ C '' frontier (A i)) := by
  obtain ⟨G, hG, hGouter, hGinner⟩ :=
    IsPLHomeomorphOn.exists_holed_surface_extension_of_planar_charts hχ hχ' hf hD hD' hA hB hAD hBD
      hBdis hmatch hψ hpos
  refine ⟨G, hG, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hyD : y ∈ D := hD.isPolyhedron.isClosed.frontier_subset hy
    have hxy := hχ.bijOn.invOn_invFunOn.2 hyD
    have hφy : φ (Function.invFunOn χ C y) ∈ C' :=
      hφC ⟨y, hy, rfl⟩
    have hback := hχ'.bijOn.invOn_invFunOn.1 hφy
    calc
      G (Function.invFunOn χ C y) =
          Function.invFunOn χ' C' (f (χ (Function.invFunOn χ C y))) :=
        hGouter ⟨y, hy, rfl⟩
      _ = φ (Function.invFunOn χ C y) := by
        rw [hxy, hfφ hy]
        exact hback
  · intro i x hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hyD : y ∈ D :=
      hAD i ((hA i).isPolyhedron.isClosed.frontier_subset hy)
    have hxy := hχ.bijOn.invOn_invFunOn.2 hyD
    have hψy : ψ i (Function.invFunOn χ C y) ∈ C' :=
      hψC i ⟨y, hy, rfl⟩
    have hback := hχ'.bijOn.invOn_invFunOn.1 hψy
    calc
      G (Function.invFunOn χ C y) =
          Function.invFunOn χ' C'
            ((χ' ∘ ψ i ∘ Function.invFunOn χ C) (χ (Function.invFunOn χ C y))) :=
        hGinner i ⟨y, hy, rfl⟩
      _ = ψ i (Function.invFunOn χ C y) := by
        rw [hxy]
        exact hback

end DifferentialGeometry.Topology.PiecewiseLinear
end

section
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem exists_positive_boundary_extension_fixing_compact
    {D K : Set Plane} {δ : Plane → Plane} (hD : IsPLBall 2 D)
    (hK : IsCompact K) (hKD : K ⊆ interior D)
    (hδ : IsPLHomeomorphOn δ (frontier D) (frontier D))
    (hpos : IsPLCirclePositive (frontier D) δ) :
    ∃ H : Plane → Plane, IsPLHomeomorphOn H D D ∧
      EqOn H δ (frontier D) ∧ EqOn H id K := by
  obtain ⟨r, hr⟩ := id hD
  have hUK : Kᶜ ∈ 𝓝ˢ[D] (r '' stdSimplexBoundary 2) := by
    rw [hr.image_stdSimplexBoundary]
    exact mem_nhdsSetWithin.mpr
      ⟨Kᶜ, hK.isClosed.isOpen_compl, fun x hx hxK => hx.2 (hKD hxK), inter_subset_left⟩
  obtain ⟨A, B, ρ, -, hB, hAK, hcover, hρ, hfix, hmeet, -, -⟩ :=
    hr.exists_disk_boundary_collar hUK
  rw [hr.image_stdSimplexBoundary] at hρ hfix hmeet
  have hKB : K ⊆ B := by
    intro x hx
    have hxD : x ∈ D := interior_subset (hKD hx)
    rw [hcover] at hxD
    exact hxD.resolve_right (fun hxA => hAK hxA hx)
  obtain ⟨H, hH, hHB, -, hHδ, -⟩ := exists_isPLHomeomorphOn_of_circle_collars
    (S := fun _ : Unit => frontier D) (A := fun _ : Unit => A)
    (ρ := fun _ : Unit => ρ) (u := fun _ : Unit => δ)
    (fun _ => hD.isPLSphere_frontier) hB.isPolyhedron (fun _ => hρ)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim)
    (fun _ => hmeet.subset) (fun _ => hδ) (fun _ => hpos)
  have hHD : IsPLHomeomorphOn H D D := by
    simpa only [iUnion_const, ← hcover] using hH
  refine ⟨H, hHD, ?_, hHB.mono hKB⟩
  intro x hx
  have heq := hHδ () x hx
  rwa [hfix x hx, hfix (δ x) (hδ.bijOn.mapsTo hx)] at heq

end DifferentialGeometry.Topology.PiecewiseLinear
end

section
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem isPLHomeomorphOn_conjugate_subset
    {C S : Set E3} {D : Set Plane} {χ : E3 → Plane} {δ : E3 → E3}
    (hχ : IsPLHomeomorphOn χ C D) (hS : IsPolyhedron S) (hSC : S ⊆ C)
    (hδ : IsPLHomeomorphOn δ S S) :
    IsPLHomeomorphOn (χ ∘ δ ∘ Function.invFunOn χ C) (χ '' S) (χ '' S) := by
  have hχS := hχ.restrict hS hSC
  have himpoly : IsPolyhedron (χ '' S) :=
    hS.image_of_isPiecewiseAffineOn hχS.isPiecewiseAffineOn hχS.bijOn.injOn
  have himD : χ '' S ⊆ D := image_subset_iff.mpr (hχ.bijOn.mapsTo.mono_left hSC)
  have hi := hχ.symm.restrict himpoly himD
  rw [hχ.bijOn.injOn.invFunOn_image hSC] at hi
  exact (hi.trans hδ).trans hχS

theorem IsPLSphere.exists_extension_of_positive_disk_family
    {ι : Type*} [Finite ι] {S : Set E3} (hS : IsPLSphere 2 S)
    {D : ι → Set E3} {q : ι → (Fin 3 → ℝ) → E3}
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (hDS : ∀ i, D i ⊆ S) (hdis : Pairwise fun i j => Disjoint (D i) (D j))
    {δ : ι → E3 → E3} (hδ : ∀ i, IsPLHomeomorphOn (δ i) (D i) (D i))
    (hpos : ∀ i, IsPLCirclePositive (q i '' stdSimplexBoundary 2) (δ i)) :
    ∃ F : E3 → E3, IsPLHomeomorphOn F S S ∧ ∀ i, EqOn F (δ i) (D i) := by
  classical
  by_cases hι : Nonempty ι
  swap
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    exact ⟨id, hS.isPolyhedron.isPLHomeomorphOn_id, fun i => isEmptyElim i⟩
  let i₀ := Classical.choice hι
  let J := fun i => q i '' stdSimplexBoundary 2
  have hJD (i : ι) : J i ⊆ D i :=
    image_subset_iff.mpr fun _ hx => (hq i).bijOn.mapsTo hx.1
  have hJpoly (i : ι) : IsPolyhedron (J i) :=
    ((hq i).isPLSphere_image_stdSimplexBoundary (n := 1)).isPolyhedron
  have hδJ (i : ι) : δ i '' J i = J i := by
    simpa only [J, image_comp] using ((hq i).trans (hδ i)).image_stdSimplexBoundary_congr (hq i)
  have hδrim (i : ι) : IsPLHomeomorphOn (δ i) (J i) (J i) := by
    have ht := (hδ i).restrict (hJpoly i) (hJD i)
    rwa [hδJ i] at ht
  obtain ⟨χ, Δ, hΔ, hχ, hχ₀, hχi⟩ := hS.exists_holed_chart hq hDS hdis i₀
  let C := S \ (D i₀ \ J i₀)
  let I := {i : ι // i ≠ i₀}
  let A := fun i : I => χ '' D i.1
  have hJ₀C : J i₀ ⊆ C := fun _ hx => ⟨hDS i₀ (hJD i₀ hx), fun h => h.2 hx⟩
  have hJiC (i : I) : J i.1 ⊆ C := (hJD i.1).trans (hχi i.1 i.2).1
  have hA (i : I) : IsPLBall 2 (A i) :=
    (show IsPLBall 2 (D i.1) from ⟨q i.1, hq i.1⟩).of_isPLHomeomorphOn (hχi i.1 i.2).2.2.1
  have hAint (i : I) : A i ⊆ interior Δ := (hχi i.1 i.2).2.1
  have hAfr (i : I) : χ '' J i.1 = frontier (A i) := (hχi i.1 i.2).2.2.2
  have hAdis : Pairwise fun i j : I => Disjoint (A i) (A j) := by
    intro i j hij
    refine disjoint_left.mpr ?_
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have hxy : y = x := hχ.bijOn.injOn ((hχi j.1 j.2).1 hy) ((hχi i.1 i.2).1 hx) hyx
    exact disjoint_left.mp (hdis (fun he => hij (Subtype.ext he))) hx (hxy ▸ hy)
  let d₀ := χ ∘ δ i₀ ∘ Function.invFunOn χ C
  have hd₀ : IsPLHomeomorphOn d₀ (frontier Δ) (frontier Δ) := by
    rw [← hχ₀]
    exact isPLHomeomorphOn_conjugate_subset hχ (hJpoly i₀) hJ₀C (hδrim i₀)
  have hd₀pos : IsPLCirclePositive (frontier Δ) d₀ := by
    rw [← hχ₀]
    exact (hχ.isPLCirclePositive_conj_iff hJ₀C (hδrim i₀).bijOn.mapsTo).mpr (hpos i₀)
  have hcompact : IsCompact (⋃ i : I, A i) :=
    isCompact_iUnion fun i => (hA i).isPolyhedron.isCompact
  have hinside : (⋃ i : I, A i) ⊆ interior Δ := iUnion_subset hAint
  obtain ⟨H, hH, hHouter, hHfix⟩ :=
    exists_positive_boundary_extension_fixing_compact hΔ hcompact hinside hd₀ hd₀pos
  have hmatch (i : I) : H '' A i = A i :=
    ((hHfix.mono (subset_iUnion A i)).image_eq).trans (image_id _)
  have hHinv (i : I) {x : Plane} (hx : x ∈ A i) : Function.invFunOn H Δ x = x := by
    have he := hH.bijOn.invOn_invFunOn.1 (interior_subset (hAint i hx))
    have hfix : H x = x := hHfix (mem_iUnion.mpr ⟨i, hx⟩)
    rwa [hfix] at he
  have hback₀ : Function.invFunOn χ C '' frontier Δ = J i₀ := by
    rw [← hχ₀]
    exact hχ.bijOn.injOn.invFunOn_image hJ₀C
  have hback (i : I) : Function.invFunOn χ C '' frontier (A i) = J i.1 := by
    rw [← hAfr i]
    exact hχ.bijOn.injOn.invFunOn_image (hJiC i)
  have hφC : MapsTo (δ i₀) (Function.invFunOn χ C '' frontier Δ) C := by
    rw [hback₀]
    exact fun _ hx => hJ₀C ((hδrim i₀).bijOn.mapsTo hx)
  have hψC (i : I) : MapsTo (δ i.1) (Function.invFunOn χ C '' frontier (A i)) C := by
    rw [hback i]
    exact fun _ hx => hJiC i ((hδrim i.1).bijOn.mapsTo hx)
  have hψ (i : I) : IsPLHomeomorphOn (χ ∘ δ i.1 ∘ Function.invFunOn χ C)
      (frontier (A i)) (frontier (A i)) := by
    rw [← hAfr i]
    exact isPLHomeomorphOn_conjugate_subset hχ (hJpoly i.1) (hJiC i) (hδrim i.1)
  have hψpos (i : I) : IsPLCirclePositive (frontier (A i))
      ((χ ∘ δ i.1 ∘ Function.invFunOn χ C) ∘ Function.invFunOn H Δ) := by
    have hp : IsPLCirclePositive (frontier (A i)) (χ ∘ δ i.1 ∘ Function.invFunOn χ C) := by
      rw [← hAfr i]
      exact (hχ.isPLCirclePositive_conj_iff (hJiC i) (hδrim i.1).bijOn.mapsTo).mpr (hpos i.1)
    apply hp.of_eqOn
    intro x hx
    change χ (δ i.1 (Function.invFunOn χ C (Function.invFunOn H Δ x))) =
      χ (δ i.1 (Function.invFunOn χ C x))
    rw [hHinv i ((hA i).isPolyhedron.isClosed.frontier_subset hx)]
  obtain ⟨G, hG, hG₀, hGi⟩ :=
    IsPLHomeomorphOn.exists_holed_surface_extension_of_prescribed_boundary_maps
      hχ hχ hH hΔ hΔ hA hA (fun i => (hAint i).trans interior_subset)
      hAint hAdis hmatch hφC hHouter hψC hψ hψpos
  have hint (i : ι) (hi : i ≠ i₀) :
      interior (χ '' D i) = χ '' D i \ χ '' J i := by
    rw [(hχi i hi).2.2.2, self_sdiff_frontier]
  obtain ⟨hPeq, hPC⟩ := image_sdiff_iUnion_sdiff_eq (S := S) i₀ hχ.bijOn rfl
    (fun i hi => (hχi i hi).1) hJD hint
  have hRimage : Function.invFunOn χ C '' (Δ \ ⋃ i : I, interior (A i)) =
      S \ ⋃ i, (D i \ J i) := by
    rw [← hPeq, hχ.bijOn.injOn.invFunOn_image hPC]
  rw [hRimage] at hG
  rw [hback₀] at hG₀
  have hagree (i : ι) : EqOn G (δ i) (J i) := by
    by_cases hi : i = i₀
    · subst i
      exact hG₀
    · have ht := hGi ⟨i, hi⟩
      rw [hback ⟨i, hi⟩] at ht
      exact ht
  obtain ⟨F, hF, -, hFD⟩ := hS.exists_isPLHomeomorphOn_glue_holed_disks
    hS hq hq hDS hDS hdis hdis hG hδ hagree
  exact ⟨F, hF, hFD⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsPLBall.exists_extension_of_positive_disk_family
    {P : Set E3} (hP : IsPLBall 3 P) {ι : Type*} [Finite ι]
    {D : ι → Set E3} {q : ι → (Fin 3 → ℝ) → E3}
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (hDP : ∀ i, D i ⊆ frontier P) (hdis : Pairwise fun i j => Disjoint (D i) (D j))
    {δ : ι → E3 → E3} (hδ : ∀ i, IsPLHomeomorphOn (δ i) (D i) (D i))
    (hpos : ∀ i, IsPLCirclePositive (q i '' stdSimplexBoundary 2) (δ i)) :
    ∃ N : E3 → E3, IsPLHomeomorphOn N P P ∧ ∀ i, EqOn N (δ i) (D i) := by
  obtain ⟨F, hF, hFD⟩ := hP.isPLSphere_frontier.exists_extension_of_positive_disk_family
    hq hDP hdis hδ hpos
  obtain ⟨r, hr⟩ := hP
  have hFb : IsPLHomeomorphOn F (r '' stdSimplexBoundary 3)
      (r '' stdSimplexBoundary 3) := by rw [hr.image_stdSimplexBoundary]; exact hF
  obtain ⟨N, hN, hNF⟩ := exists_isPLHomeomorphOn_extension_of_stdSimplexBoundary hr hr hFb
  rw [hr.image_stdSimplexBoundary] at hNF
  exact ⟨N, hN, fun i => (hNF.mono (hDP i)).trans (hFD i)⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]

theorem IsPLCellOn.exists_extension_of_positive_disk_family
    {P PB : Set M} (hP : IsPLCellOn 3 P PB) {ι : Type*} [Finite ι]
    {D J : ι → Set M} (hD : ∀ i, IsPLCellOn 2 (D i) (J i))
    (hDP : ∀ i, D i ⊆ PB) (hdis : Pairwise fun i j => Disjoint (D i) (D j))
    {b : OpenPartialHomeomorph M E3} (hb : b ∈ (plGroupoid 3).maximalAtlas M)
    (hPb : P ⊆ b.source) {δ : ι → M → M}
    (hδ : ∀ i, IsPLHomeomorphInto 3 (δ i) (D i)) (hδD : ∀ i, δ i '' D i = D i)
    (hpos : ∀ i, IsPLCirclePositive (b '' J i) (b ∘ δ i ∘ b.symm)) :
    ∃ N : M → M, IsPLHomeomorphInto 3 N P ∧ N '' P = P ∧
      ∀ i, EqOn N (δ i) (D i) := by
  have hDP' (i : ι) : D i ⊆ P := (hDP i).trans hP.boundary_subset
  have hDb (i : ι) : D i ⊆ b.source := (hDP' i).trans hPb
  obtain ⟨hB, hPB⟩ := hP.isPLBall_image_chart hb hPb
  choose q hq hqJ using fun i => (hD i).exists_isPLHomeomorphOn_image_chart hb (hDb i)
  have hDfr (i : ι) : b '' D i ⊆ frontier (b '' P) := by
    rw [← hPB]
    exact image_mono (hDP i)
  have hdisb : Pairwise fun i j => Disjoint (b '' D i) (b '' D j) := by
    intro i j hij
    refine disjoint_left.mpr ?_
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have hxy : y = x := b.injOn (hDb j hy) (hDb i hx) hyx
    exact disjoint_left.mp (hdis hij) hx (hxy ▸ hy)
  have hδb (i : ι) : IsPLHomeomorphOn (b ∘ δ i ∘ b.symm) (b '' D i) (b '' D i) :=
    (hδ i).isPLHomeomorphOn_chart_conjugate (hδD i) hb (hDb i)
      (IsPLBall.isPolyhedron ⟨q i, hq i⟩)
  have hposb (i : ι) : IsPLCirclePositive (q i '' stdSimplexBoundary 2)
      (b ∘ δ i ∘ b.symm) := by rw [← hqJ i]; exact hpos i
  obtain ⟨n, hn, hnD⟩ := hB.exists_extension_of_positive_disk_family hq hDfr hdisb hδb hposb
  have hBt : b '' P ⊆ b.target := image_subset_iff.mpr fun _ hx => b.map_source (hPb hx)
  have hbback : b.symm '' (b '' P) = P := b.symm_image_image_of_subset_source hPb
  have hi := isPLHomeomorphInto_symm_of_mem_maximalAtlas hb hB.isPolyhedron hBt
  let N := b.symm ∘ n ∘ Function.invFunOn b.symm (b '' P)
  obtain ⟨hN, hNim⟩ := exists_isPLHomeomorphInto_of_isPLHomeomorphOn hi hi hn
  rw [hbback] at hN hNim
  have hNb (x : E3) (hx : x ∈ b '' P) : N (b.symm x) = b.symm (n x) := by
    change b.symm (n (Function.invFunOn b.symm (b '' P) (b.symm x))) = _
    rw [hi.injOn.leftInvOn_invFunOn hx]
  refine ⟨N, hN, hNim, ?_⟩
  intro i x hx
  have hδx : δ i x ∈ D i := hδD i ▸ mem_image_of_mem (δ i) hx
  have ht := hNb (b x) ⟨x, hDP' i hx, rfl⟩
  rw [b.left_inv (hDb i hx), hnD i (mem_image_of_mem b hx)] at ht
  change N x = b.symm (b (δ i (b.symm (b x)))) at ht
  rwa [b.left_inv (hDb i hx), b.left_inv (hDb i hδx)] at ht

end DifferentialGeometry.Topology.PiecewiseLinear
