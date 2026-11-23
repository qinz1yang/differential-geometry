/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.LocalDegree.ChartComparison
public import DifferentialGeometry.Topology.Manifold.EmbeddingLocalHomeomorph
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellInterior
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellOnBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellPairExtension
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellRelativeOrientation
public import DifferentialGeometry.Topology.PiecewiseLinear.PLHomeomorphIntoInverse

@[expose] public section

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
  [TopologicalSpace N] [ChartedSpace E3 N]

theorem IsPLHomeomorphInto.image_interior_of_cell
    {P PB : Set M} {f : M → N} (hf : IsPLHomeomorphInto 3 f P)
    (hP : IsPLCellOn 3 P PB) : f '' interior P = interior (f '' P) := by
  rw [← hP.sdiff_boundary_eq_interior, hf.injOn.image_sdiff_subset hP.boundary_subset]
  exact (hP.image hf).sdiff_boundary_eq_interior

theorem IsPLCellOn.exists_openPartialHomeomorph_of_map
    {P PB : Set M} (hP : IsPLCellOn 3 P PB) {f : M → N}
    (hf : IsPLHomeomorphInto 3 f P) :
    ∃ F : OpenPartialHomeomorph M N,
      F.source = interior P ∧ F.target = interior (f '' P) ∧ ∀ x, F x = f x := by
  have : Nonempty M := ⟨hP.nonempty.choose⟩
  obtain ⟨F, hFs, hFt, hF⟩ := exists_openPartialHomeomorph_of_continuousOn_injOn
    (E := E3) isOpen_interior (hf.continuousOn.mono interior_subset)
      (hf.injOn.mono interior_subset)
  exact ⟨F, hFs, hFt.trans (hf.image_interior_of_cell hP), hF⟩

omit [TopologicalSpace N] [ChartedSpace E3 N] in
theorem IsPLCellOn.exists_interior_chart {P PB : Set M} (hP : IsPLCellOn 3 P PB) :
    ∃ c : OpenPartialHomeomorph M E3, c.source = interior P := by
  obtain ⟨A, r, u, hr, hu, hP, -⟩ := hP
  obtain ⟨F, -, hFt, -⟩ :=
    (isPLCellOn_id_of_isPLBall hr).exists_openPartialHomeomorph_of_map hu
  refine ⟨F.symm, ?_⟩
  change F.target = interior P
  simpa only [hP] using hFt

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {M N : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]
  [MetricSpace N] [ChartedSpace E3 N]

theorem exists_comparison_map_of_cell_pair
    {P PB Q QB D J : Set M} {P' PB' Q' QB' D' : Set N}
    (hP : IsPLCellOn 3 P PB) (hQ : IsPLCellOn 3 Q QB)
    (hP' : IsPLCellOn 3 P' PB') (hQ' : IsPLCellOn 3 Q' QB')
    (hD : IsPLCellOn 2 D J) (hPQ : P ∩ Q = D) (hP'Q' : P' ∩ Q' = D')
    (hDP : D ⊆ PB) (hDQ : D ⊆ QB) (hDP' : D' ⊆ PB') (hDQ' : D' ⊆ QB')
    {f g : M → N} (hf : IsPLHomeomorphInto 3 f P) (hfim : f '' P = P')
    (hg : IsPLHomeomorphInto 3 g Q) (hgim : g '' Q = Q')
    (hfD : f '' D = D') (hgD : g '' D = D') :
    ∃ (T₁ T₂ : M → N) (K : N → N),
      IsPLHomeomorphInto 3 T₁ (P ∪ Q) ∧ IsPLHomeomorphInto 3 T₂ (P ∪ Q) ∧
      T₁ '' P = P' ∧ T₁ '' Q = Q' ∧ T₂ '' P = P' ∧ T₂ '' Q = Q' ∧
      EqOn T₁ f P ∧ EqOn T₂ g Q ∧
      IsPLHomeomorphInto 3 K (P' ∪ Q') ∧ K '' (P' ∪ Q') = P' ∪ Q' ∧
      K '' P' = P' ∧ K '' Q' = Q' ∧
      (∀ x ∈ P ∪ Q, K (T₂ x) = T₁ x) ∧ EqOn (K ∘ g) f D := by
  have : Nonempty M := ⟨hP.nonempty.choose⟩
  obtain ⟨T₁, hT₁, hT₁f, hT₁P, hT₁Q⟩ :=
    exists_isPLHomeomorphInto_cell_pair_extension hP hQ hP' hQ' hD hPQ hDQ hf hfim
      (hfD.trans hP'Q'.symm) (by rw [hP'Q']; exact hDQ')
  obtain ⟨T₂, hT₂, hT₂g, hT₂Q, hT₂P⟩ :=
    exists_isPLHomeomorphInto_cell_pair_extension hQ hP hQ' hP' hD
      (by rw [inter_comm]; exact hPQ) hDP hg hgim
      (by rw [inter_comm, hP'Q']; exact hgD) (by rw [inter_comm, hP'Q']; exact hDP')
  rw [union_comm Q P] at hT₂
  have hT₁im : T₁ '' (P ∪ Q) = P' ∪ Q' := by rw [image_union, hT₁P, hT₁Q]
  have hT₂im : T₂ '' (P ∪ Q) = P' ∪ Q' := by rw [image_union, hT₂P, hT₂Q]
  let I := Function.invFunOn T₂ (P ∪ Q)
  have hI : IsPLHomeomorphInto 3 I (P' ∪ Q') := hT₂im ▸ hT₂.invFunOn
  have hIbij : BijOn I (P' ∪ Q') (P ∪ Q) := by
    rw [← hT₂im]
    exact hT₂.injOn.bijOn_image.invOn_invFunOn.symm.bijOn
      hT₂.injOn.bijOn_image.surjOn.mapsTo_invFunOn hT₂.injOn.bijOn_image.mapsTo
  let K := T₁ ∘ I
  have hK : IsPLHomeomorphInto 3 K (P' ∪ Q') :=
    hI.comp_of_image_eq (by rw [hIbij.image_eq]; exact hT₁)
  have hKim : K '' (P' ∪ Q') = P' ∪ Q' := by
    rw [image_comp, hIbij.image_eq, hT₁im]
  have hIP : I '' P' = P := by
    rw [← hT₂P, ← image_comp]
    have hEq : EqOn (I ∘ T₂) id P := fun x hx =>
      hT₂.injOn.leftInvOn_invFunOn (Or.inl hx)
    exact hEq.image_eq.trans (image_id P)
  have hIQ : I '' Q' = Q := by
    rw [← hT₂Q, ← image_comp]
    have hEq : EqOn (I ∘ T₂) id Q := fun x hx =>
      hT₂.injOn.leftInvOn_invFunOn (Or.inr hx)
    exact hEq.image_eq.trans (image_id Q)
  have hKP : K '' P' = P' := by rw [image_comp, hIP, hT₁P]
  have hKQ : K '' Q' = Q' := by rw [image_comp, hIQ, hT₁Q]
  have hKT (x : M) (hx : x ∈ P ∪ Q) : K (T₂ x) = T₁ x := by
    change T₁ (Function.invFunOn T₂ (P ∪ Q) (T₂ x)) = T₁ x
    rw [hT₂.injOn.leftInvOn_invFunOn hx]
  refine ⟨T₁, T₂, K, hT₁, hT₂, hT₁P, hT₁Q, hT₂P, hT₂Q,
    hT₁f, hT₂g, hK, hKim, hKP, hKQ, hKT, ?_⟩
  intro x hx
  have hxP := hDP.trans hP.boundary_subset hx
  have hxQ := hDQ.trans hQ.boundary_subset hx
  have hEq := hKT x (Or.inl hxP)
  rw [hT₂g hxQ, hT₁f hxP] at hEq
  exact hEq

end DifferentialGeometry.Topology.PiecewiseLinear

end

open Set Filter
open scoped Topology Manifold

namespace DifferentialGeometry.Topology.PiecewiseLinear

open DifferentialGeometry.LocalDegree

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem relative_parity_eq_of_open_restriction
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {A W : Set M} (hA : IsPreconnected A) (hW : IsOpen W) (hne : W.Nonempty) (hWA : W ⊆ A)
    (H T R F : OpenPartialHomeomorph M N) (c : OpenPartialHomeomorph N E3)
    (hAH : A ⊆ H.source) (hAT : A ⊆ T.source)
    (hHc : MapsTo H A c.source) (hTc : MapsTo T A c.source)
    (hWR : W ⊆ R.source) (hWF : W ⊆ F.source)
    (hHR : EqOn H R W) (hTF : EqOn T F W) {σ : ZMod 2}
    (hσ : ∀ x (hxR : x ∈ R.source) (hxF : x ∈ F.source)
      (hRc : R x ∈ c.source) (hFc : F x ∈ c.source),
      chartOrientationParity (R ≫ₕ c) (F ≫ₕ c) x ⟨hxR, hRc⟩ ⟨hxF, hFc⟩ = σ) :
    ∀ x (hx : x ∈ A), chartOrientationParity (H ≫ₕ c) (T ≫ₕ c) x
      ⟨hAH hx, hHc hx⟩ ⟨hAT hx, hTc hx⟩ = σ := by
  exact chartOrientationParity_eq_of_eqOn_open_of_isPreconnected hA hW hne hWA H T R F c
    hAH hAT hHc hTc hWR hWF hHR hTF hσ

variable {M N : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]
  [MetricSpace N] [ChartedSpace E3 N]

theorem exists_comparison_map_with_orientation_of_cell_pair
    {P PB Q QB D J : Set M} {P' PB' Q' QB' D' : Set N}
    (hP : IsPLCellOn 3 P PB) (hQ : IsPLCellOn 3 Q QB)
    (hP' : IsPLCellOn 3 P' PB') (hQ' : IsPLCellOn 3 Q' QB')
    (hD : IsPLCellOn 2 D J) (hPQ : P ∩ Q = D) (hP'Q' : P' ∩ Q' = D')
    (hDP : D ⊆ PB) (hDQ : D ⊆ QB) (hDP' : D' ⊆ PB') (hDQ' : D' ⊆ QB')
    {f g h : M → N} (hf : IsPLHomeomorphInto 3 f P) (hfim : f '' P = P')
    (hg : IsPLHomeomorphInto 3 g Q) (hgim : g '' Q = Q')
    (hfD : f '' D = D') (hgD : g '' D = D')
    (hh : ContinuousOn h (P ∪ Q)) (hhi : InjOn h (P ∪ Q))
    (HP FP HQ FQ : OpenPartialHomeomorph M N)
    (hHPs : HP.source = interior P) (hFPs : FP.source = interior P)
    (hHQs : HQ.source = interior Q) (hFQs : FQ.source = interior Q)
    (hHP : ∀ x, HP x = h x) (hFP : ∀ x, FP x = f x)
    (hHQ : ∀ x, HQ x = h x) (hFQ : ∀ x, FQ x = g x)
    (c : OpenPartialHomeomorph N E3) (hcH : h '' (P ∪ Q) ⊆ c.source)
    (hcT : P' ∪ Q' ⊆ c.source) {σP σQ : ZMod 2}
    (hσP : ∀ x (hxH : x ∈ HP.source) (hxF : x ∈ FP.source)
      (hxc : HP x ∈ c.source) (hxfc : FP x ∈ c.source),
      chartOrientationParity (HP ≫ₕ c) (FP ≫ₕ c) x ⟨hxH, hxc⟩ ⟨hxF, hxfc⟩ = σP)
    (hσQ : ∀ x (hxH : x ∈ HQ.source) (hxF : x ∈ FQ.source)
      (hxc : HQ x ∈ c.source) (hxfc : FQ x ∈ c.source),
      chartOrientationParity (HQ ≫ₕ c) (FQ ≫ₕ c) x ⟨hxH, hxc⟩ ⟨hxF, hxfc⟩ = σQ) :
    ∃ (K : N → N) (L : OpenPartialHomeomorph N N),
      IsPLHomeomorphInto 3 K (P' ∪ Q') ∧ K '' (P' ∪ Q') = P' ∪ Q' ∧
      K '' P' = P' ∧ K '' Q' = Q' ∧ EqOn (K ∘ g) f D ∧
      L.source = interior (P' ∪ Q') ∧ L.target = interior (P' ∪ Q') ∧
      (∀ y, L y = K y) ∧
      ∀ y (hy : y ∈ L.source) (hyc : y ∈ c.source) (hLyc : L y ∈ c.source),
        chartOrientationParity c (L ≫ₕ c) y hyc ⟨hy, hLyc⟩ = σP + σQ := by
  have : Nonempty M := ⟨hP.nonempty.choose⟩
  obtain ⟨T₁, T₂, K, hT₁, hT₂, hT₁P, hT₁Q, hT₂P, hT₂Q, hT₁f, hT₂g,
    hK, hKim, hKP, hKQ, hKT, hKgf⟩ := exists_comparison_map_of_cell_pair
      hP hQ hP' hQ' hD hPQ hP'Q' hDP hDQ hDP' hDQ' hf hfim hg hgim hfD hgD
  have hS := isPLCellOn_union_of_inter_eq_disk hP hQ hD hPQ hDP hDQ
  have hD' := hD.image (hf.mono_of_isPLCellOn hD (hDP.trans hP.boundary_subset))
  rw [hfD] at hD'
  have hS' := isPLCellOn_union_of_inter_eq_disk hP' hQ' hD' hP'Q' hDP' hDQ'
  have hT₁im : T₁ '' (P ∪ Q) = P' ∪ Q' := by rw [image_union, hT₁P, hT₁Q]
  have hT₂im : T₂ '' (P ∪ Q) = P' ∪ Q' := by rw [image_union, hT₂P, hT₂Q]
  obtain ⟨H, hHs, -, hH⟩ := exists_openPartialHomeomorph_of_continuousOn_injOn
    (E := E3) isOpen_interior (hh.mono interior_subset) (hhi.mono interior_subset)
  obtain ⟨T₁o, hT₁s, hT₁t, hT₁v⟩ := hS.exists_openPartialHomeomorph_of_map hT₁
  obtain ⟨T₂o, hT₂s, hT₂t, hT₂v⟩ := hS.exists_openPartialHomeomorph_of_map hT₂
  obtain ⟨L, hLs, hLt, hL⟩ := hS'.exists_openPartialHomeomorph_of_map hK
  rw [hT₁im] at hT₁t
  rw [hT₂im] at hT₂t
  rw [hKim] at hLt
  have hAH : interior (P ∪ Q) ⊆ H.source := hHs ▸ Subset.rfl
  have hAT₁ : interior (P ∪ Q) ⊆ T₁o.source := hT₁s ▸ Subset.rfl
  have hAT₂ : interior (P ∪ Q) ⊆ T₂o.source := hT₂s ▸ Subset.rfl
  have hHc : MapsTo H (interior (P ∪ Q)) c.source := by
    intro x hx
    rw [hH]
    exact hcH ⟨x, interior_subset hx, rfl⟩
  have hT₁c : MapsTo T₁o (interior (P ∪ Q)) c.source := by
    intro x hx
    exact hcT (interior_subset (hT₁t ▸ T₁o.map_source (hAT₁ hx)))
  have hT₂c : MapsTo T₂o (interior (P ∪ Q)) c.source := by
    intro x hx
    exact hcT (interior_subset (hT₂t ▸ T₂o.map_source (hAT₂ hx)))
  have hPsign := relative_parity_eq_of_open_restriction hS.isConnected_interior.isPreconnected
    isOpen_interior hP.isConnected_interior.nonempty (interior_mono subset_union_left)
    H T₁o HP FP c hAH hAT₁ hHc hT₁c (hHPs ▸ Subset.rfl) (hFPs ▸ Subset.rfl)
    (fun x _ => (hH x).trans (hHP x).symm)
    (fun x hx => (hT₁v x).trans ((hT₁f (interior_subset hx)).trans (hFP x).symm)) hσP
  have hQsign := relative_parity_eq_of_open_restriction hS.isConnected_interior.isPreconnected
    isOpen_interior hQ.isConnected_interior.nonempty (interior_mono subset_union_right)
    H T₂o HQ FQ c hAH hAT₂ hHc hT₂c (hHQs ▸ Subset.rfl) (hFQs ▸ Subset.rfl)
    (fun x _ => (hH x).trans (hHQ x).symm)
    (fun x hx => (hT₂v x).trans ((hT₂g (interior_subset hx)).trans (hFQ x).symm)) hσQ
  obtain ⟨x, hx⟩ := hS.isConnected_interior.nonempty
  have hxL : T₂o x ∈ L.source := hLs ▸ (hT₂t ▸ T₂o.map_source (hAT₂ hx))
  have hcomp : (L ∘ T₂o) =ᶠ[𝓝 x] T₁o := by
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    change L (T₂o y) = T₁o y
    rw [hT₂v, hL, hT₁v]
    exact hKT y (interior_subset hy)
  have hcmp := chartOrientationParity_comparison H T₁o T₂o L c x
    (hAH hx) (hAT₁ hx) (hAT₂ hx) hxL (hHc hx) (hT₁c hx) (hT₂c hx) hcomp
  rw [hPsign x hx, hQsign x hx] at hcmp
  have hAL : interior (P' ∪ Q') ⊆ L.source := hLs ▸ Subset.rfl
  have hAc : interior (P' ∪ Q') ⊆ c.source := interior_subset.trans hcT
  have hALc : MapsTo L (interior (P' ∪ Q')) c.source := fun _ hy =>
    hcT (interior_subset (hLt ▸ L.map_source (hAL hy)))
  refine ⟨K, L, hK, hKim, hKP, hKQ, hKgf, hLs, hLt, hL, ?_⟩
  intro y hy hyc hLyc
  have hy' : y ∈ interior (P' ∪ Q') := hLs ▸ hy
  have hx' : T₂o x ∈ interior (P' ∪ Q') := hLs ▸ hxL
  exact (chartOrientationParity_eq_of_isPreconnected c (L ≫ₕ c)
    hS'.isConnected_interior.isPreconnected hAc (fun _ ht => ⟨hAL ht, hALc ht⟩)
    hy' hx').trans hcmp

end DifferentialGeometry.Topology.PiecewiseLinear
