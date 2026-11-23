/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import DifferentialGeometry.Topology.Manifold.CylinderImage
public import DifferentialGeometry.Topology.PiecewiseLinear.MoiseChain
public import Mathlib.Data.Nat.Find
public import DifferentialGeometry.Topology.Connected.SeparatingComponent
public import DifferentialGeometry.Topology.Connected.SeparatorLocation
public import DifferentialGeometry.Topology.Homology.BettiNumber
public import DifferentialGeometry.Topology.PiecewiseLinear.Orientation
public import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceComplement
public import DifferentialGeometry.Topology.PiecewiseLinear.TwoSidedNeighborhood
public import DifferentialGeometry.Topology.PiecewiseLinear.PLSurfaceSeparationTopology
public import DifferentialGeometry.Topology.Connected.ProductShell

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "TorusModel" =>
  (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)

private instance connectedSpaceCircle :
    ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  isConnected_iff_connectedSpace.mp (isConnected_sphere
    (by rw [← Module.finrank_eq_rank']; norm_num) 0 zero_le_one)

noncomputable instance ToroidalShell.torusProductChartedSpace :
    ChartedSpace (EuclideanSpace ℝ (Fin 3)) (TorusModel × ℝ) := by
  let H := (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ
  let e : H ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [H, Module.finrank_prod])
  let _ : ChartedSpace H (TorusModel × ℝ) := inferInstanceAs
    (ChartedSpace (ModelProd (ModelProd (EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace ℝ (Fin 1))) ℝ) (TorusModel × ℝ))
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) H := e.symm.toHomeomorph.chartedSpace
  exact ChartedSpace.comp (EuclideanSpace ℝ (Fin 3)) H (TorusModel × ℝ)

variable {E : Type*} [TopologicalSpace E] {X B₀ B₁ : Set E}

private theorem image_toroidal_shell_slice
    (φ : (TorusModel × unitInterval) ≃ₜ X) (t : unitInterval) :
    Subtype.val '' (φ '' {p | (p.2 : ℝ) = t}) =
      range (fun s : TorusModel => (φ (s, t) : E)) := by
  ext x
  constructor
  · rintro ⟨y, ⟨⟨s, u⟩, hu, rfl⟩, rfl⟩
    have hut : u = t := Subtype.ext hu
    subst u
    exact ⟨s, rfl⟩
  · rintro ⟨s, rfl⟩
    exact ⟨φ (s, t), ⟨(s, t), rfl, rfl⟩, rfl⟩

theorem IsToroidalShell.isCompact (h : IsToroidalShell X B₀ B₁) : IsCompact X := by
  obtain ⟨φ, -, -⟩ := h
  let _ : CompactSpace X := φ.compactSpace
  exact isCompact_iff_compactSpace.mpr inferInstance

theorem IsToroidalShell.locallyPathConnectedSpace (h : IsToroidalShell X B₀ B₁) :
    LocallyPathConnectedSpace X := by
  obtain ⟨φ, _, _⟩ := h
  let _ : LocallyPathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) _
  let _ : LocallyPathConnectedSpace unitInterval := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  exact φ.symm.isOpenEmbedding.locallyPathConnectedSpace

theorem IsToroidalShell.isConnected (h : IsToroidalShell X B₀ B₁) : IsConnected X := by
  obtain ⟨φ, -, -⟩ := h
  have hrange : range (fun p : TorusModel × unitInterval => (φ p : E)) = X := by
    rw [← Function.comp_def, range_comp, φ.surjective.range_eq, image_univ, Subtype.range_val]
  rw [← hrange]
  exact isConnected_range (continuous_subtype_val.comp φ.continuous)

theorem IsToroidalShell.isCompact_left (h : IsToroidalShell X B₀ B₁) : IsCompact B₀ := by
  obtain ⟨φ, rfl, -⟩ := h
  rw [show {p : TorusModel × unitInterval | (p.2 : ℝ) = 0} =
    {p | (p.2 : ℝ) = (0 : unitInterval)} from rfl, image_toroidal_shell_slice]
  exact isCompact_range (continuous_subtype_val.comp
    (φ.continuous.comp (continuous_id.prodMk continuous_const)))

theorem IsToroidalShell.isCompact_right (h : IsToroidalShell X B₀ B₁) : IsCompact B₁ := by
  obtain ⟨φ, -, rfl⟩ := h
  rw [show {p : TorusModel × unitInterval | (p.2 : ℝ) = 1} =
    {p | (p.2 : ℝ) = (1 : unitInterval)} from rfl, image_toroidal_shell_slice]
  exact isCompact_range (continuous_subtype_val.comp
    (φ.continuous.comp (continuous_id.prodMk continuous_const)))

theorem IsToroidalShell.isConnected_left (h : IsToroidalShell X B₀ B₁) :
    IsConnected B₀ := by
  obtain ⟨φ, rfl, -⟩ := h
  rw [show {p : TorusModel × unitInterval | (p.2 : ℝ) = 0} =
    {p | (p.2 : ℝ) = (0 : unitInterval)} from rfl, image_toroidal_shell_slice]
  exact isConnected_range (continuous_subtype_val.comp
    (φ.continuous.comp (continuous_id.prodMk continuous_const)))

theorem IsToroidalShell.isConnected_right (h : IsToroidalShell X B₀ B₁) :
    IsConnected B₁ := by
  obtain ⟨φ, -, rfl⟩ := h
  rw [show {p : TorusModel × unitInterval | (p.2 : ℝ) = 1} =
    {p | (p.2 : ℝ) = (1 : unitInterval)} from rfl, image_toroidal_shell_slice]
  exact isConnected_range (continuous_subtype_val.comp
    (φ.continuous.comp (continuous_id.prodMk continuous_const)))

theorem IsToroidalShell.left_subset (h : IsToroidalShell X B₀ B₁) : B₀ ⊆ X := by
  obtain ⟨φ, rfl, -⟩ := h
  rintro x ⟨y, -, rfl⟩
  exact y.property

theorem IsToroidalShell.right_subset (h : IsToroidalShell X B₀ B₁) : B₁ ⊆ X := by
  obtain ⟨φ, -, rfl⟩ := h
  rintro x ⟨y, -, rfl⟩
  exact y.property

theorem IsToroidalShell.disjoint (h : IsToroidalShell X B₀ B₁) : Disjoint B₀ B₁ := by
  obtain ⟨φ, rfl, rfl⟩ := h
  apply disjoint_left.mpr
  rintro x ⟨y, ⟨p, hp, rfl⟩, hpx⟩ ⟨z, ⟨q, hq, rfl⟩, hqx⟩
  have hpq : p = q := φ.injective (Subtype.ext (hpx.trans hqx.symm))
  subst q
  have : (0 : ℝ) = 1 := hp.symm.trans hq
  exact zero_ne_one this

theorem IsToroidalShell.frontier_eq
    {X B₀ B₁ : Set (EuclideanSpace ℝ (Fin 3))} (h : IsToroidalShell X B₀ B₁) :
    frontier X = B₀ ∪ B₁ := by
  obtain ⟨φ, rfl, rfl⟩ := h
  let g : TorusModel × unitInterval → EuclideanSpace ℝ (Fin 3) :=
    fun p => (φ p : EuclideanSpace ℝ (Fin 3))
  have hrange : range g = X := by
    change range (Subtype.val ∘ φ) = X
    rw [range_comp, φ.surjective.range_eq, image_univ, Subtype.range_val]
  have hi : Function.Injective g := Subtype.val_injective.comp φ.injective
  have hc : Continuous g := continuous_subtype_val.comp φ.continuous
  have hf := frontier_range_prod_unitInterval g hc hi
  rw [hrange] at hf
  simpa only [← image_comp, g, Function.comp_def] using hf

theorem IsToroidalShell.nonempty_homeomorph_interior
    {X B₀ B₁ : Set (EuclideanSpace ℝ (Fin 3))} (h : IsToroidalShell X B₀ B₁) :
    Nonempty ((TorusModel × Ioo (0 : ℝ) 1) ≃ₜ interior X) := by
  obtain ⟨φ, -, -⟩ := h
  let g : TorusModel × unitInterval → EuclideanSpace ℝ (Fin 3) :=
    fun p => (φ p : EuclideanSpace ℝ (Fin 3))
  have hrange : range g = X := by
    change range (Subtype.val ∘ φ) = X
    rw [range_comp, φ.surjective.range_eq, image_univ, Subtype.range_val]
  have hi : Function.Injective g := Subtype.val_injective.comp φ.injective
  have hc : Continuous g := continuous_subtype_val.comp φ.continuous
  exact ⟨(prodIooHomeomorphInteriorRange g hc hi).trans
    (Homeomorph.setCongr (congrArg interior hrange))⟩

theorem IsToroidalShell.subset_interior_of_separates
    {X B₀ B₁ C : Set (EuclideanSpace ℝ (Fin 3))} (h : IsToroidalShell X B₀ B₁)
    (hC : IsPreconnected C) (hsep : Separates C B₀ B₁) : C ⊆ interior X := by
  have hfr : frontier X = B₀ ∪ B₁ := h.frontier_eq
  obtain ⟨φ, hB₀, hB₁⟩ := h
  let f : TorusModel × unitInterval → EuclideanSpace ℝ (Fin 3) := fun p => (φ p : _)
  have hslice (i : unitInterval) :
      (univ ×ˢ ({i} : Set unitInterval)) =
        {p : TorusModel × unitInterval | (p.2 : ℝ) = (i : ℝ)} := by
    ext p
    simp only [mem_prod, mem_univ, mem_singleton_iff, mem_ofPred_eq, true_and]
    exact ⟨fun h => by rw [h], fun h => Subtype.ext h⟩
  have hH : f '' (univ ×ˢ ({0} : Set unitInterval)) = B₀ := by
    rw [hslice 0]
    simp only [Icc.coe_zero]
    rw [show f = Subtype.val ∘ φ from rfl, image_comp, ← hB₀]
  have hK : f '' (univ ×ˢ ({1} : Set unitInterval)) = B₁ := by
    rw [hslice 1]
    simp only [Icc.coe_one]
    rw [show f = Subtype.val ∘ φ from rfl, image_comp, ← hB₁]
  have hrange : range f = X := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact (φ p).2
    · intro hx
      obtain ⟨p, hp⟩ := φ.surjective ⟨x, hx⟩
      exact ⟨p, congrArg Subtype.val hp⟩
  have hfront : frontier (range f) ⊆
      f '' (univ ×ˢ ({0} : Set unitInterval)) ∪
        f '' (univ ×ˢ ({1} : Set unitInterval)) := by
    rw [hH, hK, hrange, hfr]
  have hsep' : Separates C (f '' (univ ×ˢ ({0} : Set unitInterval)))
      (f '' (univ ×ˢ ({1} : Set unitInterval))) := by
    rwa [hH, hK]
  have hmain := DifferentialGeometry.Topology.subset_interior_of_separates
    (Y := TorusModel) (f := f) (Topology.IsEmbedding.subtypeVal.comp φ.isEmbedding) hC hsep' hfront
  rwa [hrange] at hmain

open Classical in
theorem IsToroidalShell.exists_connected_separating_surface
    {X B₀ B₁ : Set (EuclideanSpace ℝ (Fin 3))} (h : IsToroidalShell X B₀ B₁) :
    ∃ (L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) (hLfin : L.faces.Finite),
      letI := hLfin.to_subtype
      IsCombinatorialManifold 2 L ∧ IsConnected L.space ∧ IsOrientable 2 L ∧
      IsTwoSided L.space ∧ L.space ⊆ interior X ∧ Separates L.space B₀ B₁ := by
  obtain ⟨L, hfin, hL, hc, ho, ht, -, hsep⟩ :=
    PiecewiseLinear.exists_connected_separating_surface (by simp :
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3)
      h.isCompact_left h.isConnected_left h.isCompact_right.isClosed h.isConnected_right
      h.disjoint isOpen_univ (subset_univ _)
  let _ := hfin.to_subtype
  refine ⟨L, hfin, hL, hc, ho, ht, ?_, hsep⟩
  exact h.subset_interior_of_separates hc.isPreconnected hsep

open Classical in
theorem IsToroidalShell.exists_connected_separating_surface_bettiOne_min
    {X B₀ B₁ : Set (EuclideanSpace ℝ (Fin 3))} (h : IsToroidalShell X B₀ B₁) :
    ∃ (L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) (hLfin : L.faces.Finite),
      letI := hLfin.to_subtype
      IsCombinatorialManifold 2 L ∧ IsConnected L.space ∧ IsOrientable 2 L ∧
      IsTwoSided L.space ∧ L.space ⊆ interior X ∧ Separates L.space B₀ B₁ ∧
      ∀ (M : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))), M.faces.Finite →
        IsCombinatorialManifold 2 M → IsConnected M.space → Separates M.space B₀ B₁ →
        Homology.bettiOne L.space ≤ Homology.bettiOne M.space := by
  obtain ⟨L, hfin, hL, hc, ho, ht, -, hsep, hmin⟩ :=
    PiecewiseLinear.exists_connected_separating_surface_bettiOne_min (by simp :
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3)
      h.isCompact_left h.isConnected_left h.isCompact_right.isClosed h.isConnected_right
      h.disjoint isOpen_univ (subset_univ _)
  let _ : Finite L.faces := hfin.to_subtype
  refine ⟨L, hfin, hL, hc, ho, ht, h.subset_interior_of_separates hc.isPreconnected hsep,
    hsep, ?_⟩
  intro M hMfin hM hMc hMsep
  exact hmin M hMfin hM hMc (subset_univ _) hMsep

end DifferentialGeometry.Topology.PiecewiseLinear
