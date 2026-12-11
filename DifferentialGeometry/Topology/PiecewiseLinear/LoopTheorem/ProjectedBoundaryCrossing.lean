/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Topology.Homotopy.Basic
public import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryMonotonicity
public import DifferentialGeometry.Topology.Homeomorph.Conjugate
public import DifferentialGeometry.Topology.PiecewiseLinear.Manifold
public import DifferentialGeometry.Topology.PiecewiseLinear.PLHomeomorphOpen
public import DifferentialGeometry.Topology.PiecewiseLinear.HalfSpaceGeneralPosition
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.SingularCell
public import DifferentialGeometry.Topology.PiecewiseLinear.SingularPasting
public import DifferentialGeometry.Topology.PiecewiseLinear.PLSingularLocalTopology

@[expose] public section

section ProjectedBoundaryPosition

open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

noncomputable local instance LoopTheorem.ProjectedBoundaryCrossing.ProjectedBoundaryPosition.euclideanDecidableEq :
    DecidableEq (EuclideanSpace ℝ (Fin 3)) := Classical.decEq _

open Classical in
theorem exists_small_isPL_homeomorph_generalPosition_homotopy_in_boundary_chart
    {X : Type*} [MetricSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)))
    (he : e ∈ (plGroupoid 3).maximalAtlas X)
    (C Bd : Set X) (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    (hC : ∀ x ∈ e.source, x ∈ C ↔ 0 ≤ ℓ (e x))
    (hBd : ∀ x ∈ e.source, x ∈ Bd ↔ ℓ (e x) = 0)
    (K L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K)
    (hL : IsCombinatorialManifoldWithBoundary 2 L)
    (hKℓ : ∀ v ∈ K.vertices, 0 ≤ ℓ v) (hLℓ : ∀ v ∈ L.vertices, 0 ≤ ℓ v)
    (hKboundary : ∀ x ∈ K.space, ℓ x = 0 → x ∈ (boundaryComplex 2 K).space)
    (hLboundary : ∀ x ∈ L.space, ℓ x = 0 → x ∈ (boundaryComplex 2 L).space)
    {U : Set X} (hU : IsOpen U) (hKU : K.space ⊆ e '' (e.source ∩ U))
    (hLU : L.space ⊆ e '' (e.source ∩ U)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (h : X ≃ₜ X) (G : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))),
      IsPL 3 3 h ∧ (∀ x, dist (h x) x < ε) ∧ EqOn h id Uᶜ ∧
      MapsTo h e.source e.source ∧ (∀ x, h x ∈ C ↔ x ∈ C) ∧
      (∀ x, h x ∈ Bd ↔ x ∈ Bd) ∧
      IsPLHomeomorphOn (e ∘ h ∘ e.symm) K.space ((e ∘ h ∘ e.symm) '' K.space) ∧
      G.faces.Finite ∧ G.space = (e ∘ h ∘ e.symm) '' K.space ∩ L.space ∧
      IsCombinatorialManifoldWithBoundary 1 G ∧
      (∀ z ∈ G.space,
        (z ∈ e '' (e.source ∩ Bd) ∧
          HasPLBoundaryCrossingAt (e '' (e.source ∩ C))
            ((e ∘ h ∘ e.symm) '' K.space) L.space z) ∨
        (z ∉ e '' (e.source ∩ Bd) ∧
          HasPLCrossingAt ((e ∘ h ∘ e.symm) '' K.space) L.space z)) ∧
      ∃ H : ContinuousMap.Homotopy (ContinuousMap.id X) (h : ContinuousMap X X),
        (∀ t x, dist (H (t, x)) x < ε) ∧
        ∀ t, EqOn (fun x => H (t, x)) id Uᶜ ∧
          MapsTo (fun x => H (t, x)) U U ∧
          MapsTo (fun x => H (t, x)) e.source e.source ∧
          (∀ x, H (t, x) ∈ C ↔ x ∈ C) ∧ (∀ x, H (t, x) ∈ Bd ↔ x ∈ Bd) := by
  let V := e '' (e.source ∩ U)
  have hV : IsOpen V := e.isOpen_image_source_inter hU
  have hVt : V ⊆ e.target := by
    rintro z ⟨x, hx, rfl⟩
    exact e.map_source hx.1
  have hcompact : IsCompact (K.space ∪ L.space) :=
    (isPolyhedron_space K).isCompact.union (isPolyhedron_space L).isCompact
  obtain ⟨r, hr, hrV⟩ := hcompact.exists_cthickening_subset_open hV (union_subset hKU hLU)
  let T := cthickening r (K.space ∪ L.space)
  let O := thickening r (K.space ∪ L.space)
  have hT : IsCompact T := isCompact_of_isClosed_isBounded isClosed_cthickening
    hcompact.isBounded.cthickening
  have hTt : T ⊆ e.target := hrV.trans hVt
  have hOT : O ⊆ T := thickening_subset_cthickening r (K.space ∪ L.space)
  obtain ⟨ρ, hρ, hρV⟩ := hT.exists_cthickening_subset_open hV hrV
  obtain ⟨δ, hδ, hδbound⟩ := e.exists_uniform_conjugateMap_radius hT hTt hε
  obtain ⟨k, G, hk, hkclose, hkfix, hkheight, hGfinite, hGspace, hGman, hGcross⟩ :=
    exists_small_homeomorph_generalPosition_in_halfSpace K L hK hL (by simp) ℓ hℓ
      hKℓ hLℓ hKboundary hLboundary (U := O) isOpen_thickening
      (subset_union_left.trans (self_subset_thickening hr _))
      (subset_union_right.trans (self_subset_thickening hr _)) (lt_min hδ hρ)
  let k₀ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    { toFun := k
      invFun := Function.invFunOn k univ
      left_inv := fun z => hk.bijOn.invOn_invFunOn.1 (mem_univ z)
      right_inv := fun z => hk.bijOn.invOn_invFunOn.2 (mem_univ z)
      continuous_toFun := continuousOn_univ.mp hk.isPiecewiseAffineOn.continuousOn
      continuous_invFun := continuousOn_univ.mp hk.isPiecewiseAffineOn_invFunOn.continuousOn }
  have hkT : EqOn k₀ id Tᶜ := fun z hz => hkfix (fun hzO => hz (hOT hzO))
  obtain ⟨hkmap, hclose⟩ :=
    hδbound k₀ (fun z _ => (hkclose z).trans_le (min_le_left δ ρ)) hkT
  let h := e.conjugateHomeomorph k₀ hT hTt hkT
  have hmap : MapsTo h e.source e.source := by
    intro x hx
    rw [show h x = e.conjugateMap k₀ x from rfl, e.conjugateMap_of_mem k₀ hx]
    exact e.map_target (hkmap (e.map_source hx))
  have hchart (x : X) (hx : x ∈ e.source) : e (h x) = k (e x) := by
    change e (e.conjugateMap k₀ x) = k (e x)
    rw [e.conjugateMap_of_mem k₀ hx, e.right_inv (hkmap (e.map_source hx))]
    rfl
  have hcoord : EqOn (e ∘ h ∘ e.symm) k K.space := by
    intro z hz
    have hzt := hVt (hKU hz)
    change e (h (e.symm z)) = k z
    rw [hchart _ (e.map_target hzt), e.right_inv hzt]
  have himage : (e ∘ h ∘ e.symm) '' K.space = k '' K.space := hcoord.image_eq
  have hCimage : e '' (e.source ∩ C) = e.target ∩ {z | 0 ≤ ℓ z} := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨e.map_source hx.1, (hC x hx.1).mp hx.2⟩
    · rintro ⟨hz, hnonneg⟩
      refine ⟨e.symm z, ⟨e.map_target hz, (hC _ (e.map_target hz)).mpr ?_⟩, e.right_inv hz⟩
      rwa [e.right_inv hz]
  have hBdimage : e '' (e.source ∩ Bd) = e.target ∩ {z | ℓ z = 0} := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨e.map_source hx.1, (hBd x hx.1).mp hx.2⟩
    · rintro ⟨hz, hzero⟩
      refine ⟨e.symm z, ⟨e.map_target hz, (hBd _ (e.map_target hz)).mpr ?_⟩, e.right_inv hz⟩
      rwa [e.right_inv hz]
  refine ⟨h, G, isPL_conjugateHomeomorph e he k₀ hk.isPiecewiseAffineOn hT hTt hkT,
    hclose, ?_, hmap, ?_, ?_, ?_, hGfinite, hGspace.trans ?_, hGman, ?_, ?_⟩
  · intro x hx
    apply e.conjugateMap_eqOn_compl hkT
    rintro ⟨z, hz, rfl⟩
    obtain ⟨w, hw, hwz⟩ := hrV hz
    have heq : e.symm z = w := by rw [← hwz, e.left_inv hw.1]
    exact hx (heq.symm ▸ hw.2)
  · intro x
    by_cases hx : x ∈ e.source
    · rw [hC _ (hmap hx), hC _ hx, hchart x hx]
      exact (hkheight (e x)).2
    · have heq : h x = x := e.conjugateMap_of_notMem k₀ hx
      rw [heq]
  · intro x
    by_cases hx : x ∈ e.source
    · rw [hBd _ (hmap hx), hBd _ hx, hchart x hx]
      exact (hkheight (e x)).1
    · have heq : h x = x := e.conjugateMap_of_notMem k₀ hx
      rw [heq]
  · rw [himage]
    exact (hk.restrict (isPolyhedron_space K) (subset_univ _)).congr hcoord
  · rw [himage]
  · intro z hz
    have hzt : z ∈ e.target := hVt (hLU (hGspace.subset hz).2)
    rw [himage]
    rcases hGcross z hz with ⟨hzero, hcross⟩ | ⟨hpos, hcross⟩
    · refine Or.inl ⟨hBdimage.symm ▸ ⟨hzt, hzero⟩, ?_⟩
      apply hcross.congr ?_ (Filter.Eventually.of_forall fun _ => Iff.rfl)
        (Filter.Eventually.of_forall fun _ => Iff.rfl)
      filter_upwards [e.open_target.mem_nhds hzt] with w hw
      rw [hCimage]
      exact (and_iff_right hw).symm
    · refine Or.inr ⟨?_, hcross⟩
      rw [hBdimage]
      exact fun hw => hpos.ne' hw.2
  · let J : ContinuousMap.Homotopy
        (ContinuousMap.id (EuclideanSpace ℝ (Fin 3)))
        (k₀ : ContinuousMap (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) :=
      { toFun := fun z => z.2 + (z.1 : ℝ) • (k₀ z.2 - z.2)
        continuous_toFun := continuous_snd.add
          ((continuous_subtype_val.comp continuous_fst).smul
            ((k₀.continuous.comp continuous_snd).sub continuous_snd))
        map_zero_left := fun z => by simp
        map_one_left := fun z => by simp }
    have hJclose (t : unitInterval) (z : EuclideanSpace ℝ (Fin 3)) :
        dist (J (t, z)) z < min δ ρ := by
      calc
        dist (J (t, z)) z = (t : ℝ) * dist (k z) z := by
          change dist (z + (t : ℝ) • (k z - z)) z = _
          simp [dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg t.property.1]
        _ ≤ dist (k z) z := by nlinarith [show 0 ≤ dist (k z) z from dist_nonneg, t.property.2]
        _ < min δ ρ := hkclose z
    have hJfix (t : unitInterval) : EqOn (fun z => J (t, z)) id Tᶜ := by
      intro z hz
      change z + (t : ℝ) • (k₀ z - z) = z
      rw [hkT hz, id_eq]
      simp
    have hJbound (t : unitInterval) := hδbound (fun z => J (t, z))
      (fun z _ => (hJclose t z).trans_le (min_le_left δ ρ)) (hJfix t)
    have hJheight (t : unitInterval) (z : EuclideanSpace ℝ (Fin 3)) :
        (ℓ (J (t, z)) = 0 ↔ ℓ z = 0) ∧ (0 ≤ ℓ (J (t, z)) ↔ 0 ≤ ℓ z) := by
      change (ℓ (z + (t : ℝ) • (k z - z)) = 0 ↔ ℓ z = 0) ∧
        (0 ≤ ℓ (z + (t : ℝ) • (k z - z)) ↔ 0 ≤ ℓ z)
      simp only [map_add, map_smul, map_sub, smul_eq_mul]
      by_cases hz : ℓ z = 0
      · have hkz : ℓ (k z) = 0 := (hkheight z).1.mpr hz
        simp only [hz, hkz, sub_self, mul_zero, add_zero, le_refl, and_self]
      · by_cases hpos : 0 < ℓ z
        · have hkpos : 0 < ℓ (k z) := lt_of_le_of_ne ((hkheight z).2.mpr hpos.le)
            (fun hzero => hz ((hkheight z).1.mp hzero.symm))
          have hposJ : 0 < ℓ z + (t : ℝ) * (ℓ (k z) - ℓ z) :=
            (convex_Ioi (0 : ℝ)).add_smul_sub_mem hpos hkpos t.property
          exact ⟨iff_of_false hposJ.ne' hz, iff_of_true hposJ.le hpos.le⟩
        · have hneg : ℓ z < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hz
          have hkneg : ℓ (k z) < 0 := lt_of_not_ge
            (fun hnonneg => hneg.not_ge ((hkheight z).2.mp hnonneg))
          have hnegJ : ℓ z + (t : ℝ) * (ℓ (k z) - ℓ z) < 0 :=
            (convex_Iio (0 : ℝ)).add_smul_sub_mem hneg hkneg t.property
          exact ⟨iff_of_false hnegJ.ne hz, iff_of_false hnegJ.not_ge hneg.not_ge⟩
    have hHcontinuous : Continuous (fun z : unitInterval × X =>
        e.conjugateMap (fun y => J (z.1, y)) z.2) := by
      let E := (OpenPartialHomeomorph.refl unitInterval).prod e
      let F : unitInterval × EuclideanSpace ℝ (Fin 3) →
          unitInterval × EuclideanSpace ℝ (Fin 3) := fun z => (z.1, J z)
      have hF : Continuous F := continuous_fst.prodMk J.continuous_toFun
      have hFmap : MapsTo F E.target E.target := fun z hz =>
        ⟨mem_univ _, (hJbound z.1).1 hz.2⟩
      have hFfix : EqOn F id (univ ×ˢ T)ᶜ := by
        intro z hz
        have hzT : z.2 ∉ T := fun hzT => hz ⟨mem_univ _, hzT⟩
        change (z.1, J z) = z
        rw [show J z = z.2 from hJfix z.1 hzT]
      have hc := continuous_snd.comp
        (E.continuous_conjugateMap hF.continuousOn hFmap (isCompact_univ.prod hT)
          (fun z hz => ⟨mem_univ _, hTt hz.2⟩) hFfix)
      apply hc.congr
      intro z
      change (E.conjugateMap F z).2 = _
      by_cases hz : z.2 ∈ e.source
      · rw [E.conjugateMap_of_mem F ⟨mem_univ _, hz⟩, e.conjugateMap_of_mem _ hz]
        rfl
      · rw [E.conjugateMap_of_notMem F (fun hw => hz hw.2), e.conjugateMap_of_notMem _ hz]
    let H : ContinuousMap.Homotopy (ContinuousMap.id X) (h : ContinuousMap X X) :=
      { toFun := fun z => e.conjugateMap (fun y => J (z.1, y)) z.2
        continuous_toFun := hHcontinuous
        map_zero_left := fun x => by
          change e.conjugateMap (fun y => J (0, y)) x = x
          by_cases hx : x ∈ e.source
          · rw [e.conjugateMap_of_mem _ hx, J.apply_zero, ContinuousMap.id_apply, e.left_inv hx]
          · exact e.conjugateMap_of_notMem _ hx
        map_one_left := fun x => by
          change e.conjugateMap (fun y => J (1, y)) x = e.conjugateMap k₀ x
          congr 1
          funext y
          exact J.apply_one y }
    refine ⟨H, fun t x => (hJbound t).2 x, fun t => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · intro x hx
      apply e.conjugateMap_eqOn_compl (hJfix t)
      rintro ⟨z, hz, rfl⟩
      obtain ⟨w, hw, hwz⟩ := hrV hz
      have heq : e.symm z = w := by rw [← hwz, e.left_inv hw.1]
      exact hx (heq.symm ▸ hw.2)
    · intro x hx
      change e.conjugateMap (fun y => J (t, y)) x ∈ U
      by_cases hxs : x ∈ e.source
      · rw [e.conjugateMap_of_mem _ hxs]
        by_cases hxT : e x ∈ T
        · have hzV : J (t, e x) ∈ V := hρV
            (mem_cthickening_of_dist_le _ _ ρ T hxT
              ((hJclose t (e x)).trans_le (min_le_right δ ρ)).le)
          obtain ⟨w, hw, hwz⟩ := hzV
          rw [← hwz, e.left_inv hw.1]
          exact hw.2
        · have heq : J (t, e x) = e x := hJfix t hxT
          rw [heq, e.left_inv hxs]
          exact hx
      · rw [e.conjugateMap_of_notMem _ hxs]
        exact hx
    · intro x hx
      change e.conjugateMap (fun y => J (t, y)) x ∈ e.source
      rw [e.conjugateMap_of_mem _ hx]
      exact e.map_target ((hJbound t).1 (e.map_source hx))
    · intro x
      exact e.conjugateMap_mem_iff (B := {z | 0 ≤ ℓ z})
        (hJbound t).1 hC (fun z _ => (hJheight t z).2) x
    · intro x
      exact e.conjugateMap_mem_iff (B := {z | ℓ z = 0})
        (hJbound t).1 hBd (fun z _ => (hJheight t z).1) x

open Classical in
theorem exists_small_isPL_homeomorph_generalPosition_in_boundary_chart
    {X : Type*} [MetricSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)))
    (he : e ∈ (plGroupoid 3).maximalAtlas X)
    (C Bd : Set X) (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    (hC : ∀ x ∈ e.source, x ∈ C ↔ 0 ≤ ℓ (e x))
    (hBd : ∀ x ∈ e.source, x ∈ Bd ↔ ℓ (e x) = 0)
    (K L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K)
    (hL : IsCombinatorialManifoldWithBoundary 2 L)
    (hKℓ : ∀ v ∈ K.vertices, 0 ≤ ℓ v) (hLℓ : ∀ v ∈ L.vertices, 0 ≤ ℓ v)
    (hKboundary : ∀ x ∈ K.space, ℓ x = 0 → x ∈ (boundaryComplex 2 K).space)
    (hLboundary : ∀ x ∈ L.space, ℓ x = 0 → x ∈ (boundaryComplex 2 L).space)
    {U : Set X} (hU : IsOpen U) (hKU : K.space ⊆ e '' (e.source ∩ U))
    (hLU : L.space ⊆ e '' (e.source ∩ U)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (h : X ≃ₜ X) (G : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))),
      IsPL 3 3 h ∧ (∀ x, dist (h x) x < ε) ∧ EqOn h id Uᶜ ∧
      MapsTo h e.source e.source ∧ (∀ x, h x ∈ C ↔ x ∈ C) ∧
      (∀ x, h x ∈ Bd ↔ x ∈ Bd) ∧
      IsPLHomeomorphOn (e ∘ h ∘ e.symm) K.space ((e ∘ h ∘ e.symm) '' K.space) ∧
      G.faces.Finite ∧ G.space = (e ∘ h ∘ e.symm) '' K.space ∩ L.space ∧
      IsCombinatorialManifoldWithBoundary 1 G ∧
      ∀ z ∈ G.space,
        (z ∈ e '' (e.source ∩ Bd) ∧
          HasPLBoundaryCrossingAt (e '' (e.source ∩ C))
            ((e ∘ h ∘ e.symm) '' K.space) L.space z) ∨
        (z ∉ e '' (e.source ∩ Bd) ∧
          HasPLCrossingAt ((e ∘ h ∘ e.symm) '' K.space) L.space z) := by
  obtain ⟨h, G, hh, hclose, hfix, hmap, hCpres, hBpres, hPL, hGfinite, hGspace,
    hGman, hcross, -⟩ :=
    exists_small_isPL_homeomorph_generalPosition_homotopy_in_boundary_chart e he C Bd ℓ hℓ
      hC hBd K L hK hL hKℓ hLℓ hKboundary hLboundary hU hKU hLU hε
  exact ⟨h, G, hh, hclose, hfix, hmap, hCpres, hBpres, hPL, hGfinite, hGspace, hGman, hcross⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end ProjectedBoundaryPosition

open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

noncomputable local instance LoopTheorem.ProjectedBoundaryCrossing.euclideanDecidableEq {n : ℕ} :
    DecidableEq (EuclideanSpace ℝ (Fin n)) := Classical.decEq _

open Classical in
theorem exists_isOpen_forall_exists_small_isPLOn_boundary_crossing_in_chart
    {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d))) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (f : EuclideanSpace ℝ (Fin d) → X)
    (hf : IsPLOn d 3 f K.space) (hloc : IsLocallyInjective (K.space.domRestrict f))
    (hcard : ∀ z, (K.space ∩ f ⁻¹' {z}).encard ≤ 2)
    (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)))
    (he : e ∈ (plGroupoid 3).maximalAtlas X)
    (C Bd : Set X) (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    (hC : ∀ x ∈ e.source, x ∈ C ↔ 0 ≤ ℓ (e x))
    (hBd : ∀ x ∈ e.source, x ∈ Bd ↔ ℓ (e x) = 0)
    (hfC : MapsTo f K.space C)
    (hfBd : K.space ∩ f ⁻¹' Bd = (boundaryComplex 2 K).space)
    {y : X} (hy : y ∈ doublePointSet f K.space) (hye : y ∈ e.source)
    {V : Set X} (hV : V ∈ 𝓝 y) :
    ∃ W : Set X, IsOpen W ∧ y ∈ W ∧ closure W ⊆ V ∧ W ⊆ e.source ∧
      ∀ ε : ℝ, 0 < ε → ∃ (g : EuclideanSpace ℝ (Fin d) → X)
        (G : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))),
        IsPLOn d 3 g K.space ∧ (∀ x, dist (g x) (f x) < ε) ∧
        IsLocallyInjective (K.space.domRestrict g) ∧
        (∀ z, (K.space ∩ g ⁻¹' {z}).encard ≤ 2) ∧
        (∀ z ∉ V, g ⁻¹' {z} = f ⁻¹' {z}) ∧
        G.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 1 G ∧
        (∀ z ∈ W, z ∈ doublePointSet g K.space ↔ e z ∈ G.space) ∧
        (∀ z ∈ W ∩ doublePointSet g K.space,
          (z ∈ Bd ∧ HasPLBoundaryDoubleCrossingAt (e ∘ g)
            (K.space ∩ g ⁻¹' e.source) (e '' (e.source ∩ C)) (e z)) ∨
          (z ∉ Bd ∧ HasPLDoubleCrossingAt (e ∘ g) (K.space ∩ g ⁻¹' e.source) (e z))) ∧
        MapsTo g K.space C ∧ K.space ∩ g ⁻¹' Bd = (boundaryComplex 2 K).space ∧
        ∃ H : ContinuousMap (unitInterval × K.space) X,
          (∀ x, H (0, x) = f x) ∧ (∀ x, H (1, x) = g x) ∧
          ∀ t x, dist (H (t, x)) (f x) < ε ∧
            (H (t, x) ∈ C ↔ f x ∈ C) ∧ (H (t, x) ∈ Bd ↔ f x ∈ Bd) ∧
            (H (t, x) ∈ V ↔ f x ∈ V) ∧ (f x ∉ V → H (t, x) = f x) := by
  have hfc : ContinuousOn f K.space := fun x hx => (hf x hx).continuousWithinAt
  obtain ⟨a, ha, b, hb, hab, hfa, hfb⟩ := hy
  obtain ⟨P, Q, B₀, U, hPQ, hP, hQ, _, hB₀Q, hPB₀, hinjP, _, hU, hyU, hUV, hseam, hinjQ,
    _, houter, _, _, _, _, hPa, hB₀b⟩ := exists_isPLBall_patches_at_fiber_pair K hK f hfc hloc hcard
      ha hb hab hfa hfb (A₀ := univ) (B₀ := univ) Filter.univ_mem Filter.univ_mem
      (Filter.inter_mem hV (e.open_source.mem_nhds hye))
  obtain ⟨A, Q₁, B, U₁, _, hA, _, hB, _, hAB, hinjA, hinjB, hU₁, hyU₁, hU₁U, _, _,
    hinner, hmapsU, hAP, hBB₀, _, _, _, _⟩ := exists_isPLBall_patches_at_fiber_pair K hK f hfc
      hloc hcard ha hb hab hfa hfb hPa hB₀b (hU.mem_nhds hyU)
  have hPK : P ⊆ K.space := hPQ ▸ subset_union_left
  have hQK : Q ⊆ K.space := hPQ ▸ subset_union_right
  have hAK : A ⊆ K.space := hAP.trans hPK
  have hBQ : B ⊆ Q := hBB₀.trans hB₀Q
  have hBK : B ⊆ K.space := hBQ.trans hQK
  have hPe : MapsTo f P e.source := fun x hx => (houter (Or.inl hx)).2
  have hAe : MapsTo f A e.source := fun x hx => hPe (hAP hx)
  have hBe : MapsTo f B e.source := fun x hx => (houter (Or.inr (hBB₀ hx))).2
  obtain ⟨M, hMfinite, _, hfA, _⟩ :=
    (hf.mono_of_isPolyhedron hA.isPolyhedron hAK).exists_isPLHomeomorphOn_chart_image
      hA.isPolyhedron hinjA e he hAe
  obtain ⟨N, hNfinite, _, hfB, _⟩ :=
    (hf.mono_of_isPolyhedron hB.isPolyhedron hBK).exists_isPLHomeomorphOn_chart_image
      hB.isPolyhedron hinjB e he hBe
  have : Finite M.faces := hMfinite.to_subtype
  have : Finite N.faces := hNfinite.to_subtype
  have hMman : IsCombinatorialManifoldWithBoundary 2 M :=
    (hA.of_isPLHomeomorphOn hfA).isCombinatorialManifoldWithBoundary
  have hNman : IsCombinatorialManifoldWithBoundary 2 N :=
    (hB.of_isPLHomeomorphOn hfB).isCombinatorialManifoldWithBoundary
  have hMU : M.space ⊆ e '' (e.source ∩ U) := by
    rw [← hfA.image_eq]
    rintro z ⟨x, hx, rfl⟩
    exact ⟨f x, ⟨hAe hx, hmapsU (Or.inl hx)⟩, rfl⟩
  have hNU : N.space ⊆ e '' (e.source ∩ U) := by
    rw [← hfB.image_eq]
    rintro z ⟨x, hx, rfl⟩
    exact ⟨f x, ⟨hBe hx, hmapsU (Or.inr hx)⟩, rfl⟩
  have hheight (T : Set (EuclideanSpace ℝ (Fin d))) (hTK : T ⊆ K.space)
      (J : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
      (hfJ : IsPLHomeomorphOn (e ∘ f) T J.space) (hTe : MapsTo f T e.source) :
      ∀ z ∈ J.space, 0 ≤ ℓ z := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := hfJ.bijOn.surjOn hz
    exact (hC _ (hTe hx)).mp (hfC (hTK hx))
  have hboundary (T : Set (EuclideanSpace ℝ (Fin d))) (hT : IsPLBall 2 T)
      (hTK : T ⊆ K.space) (J : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
      (hJfinite : J.faces.Finite) (hfJ : IsPLHomeomorphOn (e ∘ f) T J.space)
      (hTe : MapsTo f T e.source) :
      ∀ z ∈ J.space, ℓ z = 0 → z ∈ (boundaryComplex 2 J).space := by
    let _ : Finite J.faces := hJfinite.to_subtype
    obtain ⟨R, hRfinite, hRT⟩ := hT.isPolyhedron.exists_simplicialComplex
    let _ : Finite R.faces := hRfinite.to_subtype
    have hR : IsCombinatorialManifoldWithBoundary 2 R :=
      (hRT.symm ▸ hT).isCombinatorialManifoldWithBoundary
    have hRK : R.space ⊆ K.space := hRT ▸ hTK
    have hfR : IsPLHomeomorphOn (e ∘ f) R.space J.space := hRT.symm ▸ hfJ
    intro z hz hzero
    obtain ⟨x, hx, rfl⟩ := hfJ.bijOn.surjOn hz
    have hxR : x ∈ R.space := hRT.symm ▸ hx
    have hxBd : x ∈ (boundaryComplex 2 K).space :=
      hfBd.subset ⟨hTK hx, (hBd _ (hTe hx)).mpr hzero⟩
    exact (mem_boundaryComplex_space_iff_of_isPLHomeomorphOn R J hR hfR hxR).mpr
      (inter_boundaryComplex_space_subset_of_subset K R hK hR hRK ⟨hxR, hxBd⟩)
  obtain ⟨η, hη, hηU⟩ := Metric.mem_nhds_iff.mp (hU₁.mem_nhds hyU₁)
  let W := Metric.ball y (η / 2)
  have hW : IsOpen W := isOpen_ball
  have hyW : y ∈ W := mem_ball_self (half_pos hη)
  have hclWU₁ : closure W ⊆ U₁ := by
    intro z hz
    exact hηU ((mem_closedBall.mp (closure_ball_subset_closedBall hz)).trans_lt (half_lt_self hη))
  have hWU₁ : W ⊆ U₁ := subset_closure.trans hclWU₁
  have hWe : W ⊆ e.source := fun z hz =>
    (hUV (subset_closure (hU₁U (subset_closure (hWU₁ hz))))).2
  refine ⟨W, hW, hyW, ?_, hWe, fun ε hε => ?_⟩
  · exact fun z hz => (hUV (subset_closure (hU₁U (subset_closure (hclWU₁ hz))))).1
  obtain ⟨h, G, hh, hclose, hfix, hmap, hCpres, hBpres, hcoord, hGfinite, hGspace,
    hGman, hcross, J, hJclose, hJ⟩ :=
    exists_small_isPL_homeomorph_generalPosition_homotopy_in_boundary_chart e he C Bd ℓ hℓ
      hC hBd M N hMman hNman
      (fun v hv => hheight A hAK M hfA hAe v (M.vertices_subset_space hv))
      (fun v hv => hheight B hBK N hfB hBe v (N.vertices_subset_space hv))
      (hboundary A hA hAK M hMfinite hfA hAe)
      (hboundary B hB hBK N hNfinite hfB hBe) hU hMU hNU (lt_min hε (half_pos hη))
  have hfPQ : IsPLOn d 3 f (P ∪ Q) := by rwa [hPQ]
  have hlocPQ : IsLocallyInjective ((P ∪ Q).domRestrict f) := by rwa [hPQ]
  have hcardPQ : ∀ z, ((P ∪ Q) ∩ f ⁻¹' {z}).encard ≤ 2 := by rwa [hPQ]
  obtain ⟨g, hg, hgloc, hgcard, hgP, hgQ, hgOffP, hgfiber⟩ :=
    exists_isPLOn_postcomp_on_polyhedron_of_locallyInjective hfPQ hP.isPolyhedron hQ
      hlocPQ hcardPQ hinjP hh h.injective hfix hseam hinjQ
  rw [hPQ] at hg hgloc hgcard
  have hgAe : MapsTo g A e.source := by
    intro x hx
    rw [hgP (hAP hx)]
    exact hmap (hAe hx)
  have hgBe : MapsTo g B e.source := by
    intro x hx
    rw [hgQ (hBQ hx)]
    exact hBe hx
  have hgA : IsPLHomeomorphOn (e ∘ g) A ((e ∘ h ∘ e.symm) '' M.space) := by
    apply (hfA.trans hcoord).congr
    intro x hx
    change e (g x) = e (h (e.symm (e (f x))))
    rw [hgP (hAP hx), e.left_inv (hAe hx)]
    rfl
  have hgB : IsPLHomeomorphOn (e ∘ g) B N.space := by
    apply hfB.congr
    intro x hx
    exact congrArg e (hgQ (hBQ hx))
  have hpre : ∀ z ∈ W, h.symm z ∈ U₁ := by
    intro z hz
    apply hηU
    have hsmall : dist (h.symm z) z < η / 2 := by
      simpa only [h.apply_symm_apply, dist_comm] using
        (hclose (h.symm z)).trans_le (min_le_right _ _)
    have hdist := (dist_triangle (h.symm z) z y).trans_lt (add_lt_add hsmall hz)
    rwa [add_halves] at hdist
  have hcover : ∀ z ∈ W, K.space ∩ g ⁻¹' {z} ⊆ A ∪ B := by
    intro z hz x hx
    by_cases hxP : x ∈ P
    · have hfx : f x = h.symm z := by
        apply h.injective
        rw [h.apply_symm_apply]
        exact (hgP hxP).symm.trans hx.2
      have hxAB := hinner (h.symm z) (subset_closure (hpre z hz)) ⟨hx.1, hfx⟩
      rcases hxAB with hxA | hxB
      · exact Or.inl hxA
      · exact False.elim (Set.disjoint_left.mp hPB₀ hxP (hBB₀ hxB))
    · have hfx : f x = z := (hgOffP hxP).symm.trans hx.2
      exact Or.inr ((hinner z (subset_closure (hWU₁ hz)) ⟨hx.1, hfx⟩).resolve_left
        (fun hxA => hxP (hAP hxA)))
  let S := K.space ∩ g ⁻¹' e.source
  have hAS : A ⊆ S := fun x hx => ⟨hAK hx, hgAe hx⟩
  have hBS : B ⊆ S := fun x hx => ⟨hBK hx, hgBe hx⟩
  have hdouble (z : X) (hz : z ∈ e.source) :
      e z ∈ doublePointSet (e ∘ g) S ↔ z ∈ doublePointSet g K.space := by
    constructor
    · rintro ⟨a, ha, b, hb, hab, hga, hgb⟩
      exact ⟨a, ha.1, b, hb.1, hab, e.injOn ha.2 hz hga, e.injOn hb.2 hz hgb⟩
    · rintro ⟨a, ha, b, hb, hab, hga, hgb⟩
      exact ⟨a, ⟨ha, show g a ∈ e.source from hga.symm ▸ hz⟩,
        b, ⟨hb, show g b ∈ e.source from hgb.symm ▸ hz⟩, hab,
        congrArg e hga, congrArg e hgb⟩
  have hcovercoord (z : EuclideanSpace ℝ (Fin 3)) (hz : z ∈ e.target) (hzW : e.symm z ∈ W) :
      S ∩ (e ∘ g) ⁻¹' {z} ⊆ A ∪ B := by
    rintro x ⟨hx, hxe⟩
    apply hcover (e.symm z) hzW
    exact ⟨hx.1, e.injOn hx.2 (e.map_target hz) (hxe.trans (e.right_inv hz).symm)⟩
  have hGdouble : ∀ z ∈ W, z ∈ doublePointSet g K.space ↔ e z ∈ G.space := by
    intro z hz
    rw [← hdouble z (hWe hz), hGspace, ← hgA.image_eq, ← hgB.image_eq]
    apply mem_doublePointSet_iff_mem_image_inter_of_injOn (e ∘ g) hAS hBS hAB
      hgA.bijOn.injOn hgB.bijOn.injOn
    exact hcovercoord (e z) (e.map_source (hWe hz)) (by rwa [e.left_inv (hWe hz)])
  have hgC (x : EuclideanSpace ℝ (Fin d)) : g x ∈ C ↔ f x ∈ C := by
    by_cases hxP : x ∈ P
    · rw [hgP hxP]
      exact hCpres (f x)
    · rw [hgOffP hxP]
  have hgBd (x : EuclideanSpace ℝ (Fin d)) : g x ∈ Bd ↔ f x ∈ Bd := by
    by_cases hxP : x ∈ P
    · rw [hgP hxP]
      exact hBpres (f x)
    · rw [hgOffP hxP]
  refine ⟨g, G, hg, ?_, hgloc, hgcard, ?_, hGfinite, hGman, hGdouble, ?_,
    fun x hx => (hgC x).mpr (hfC hx), ?_, ?_⟩
  · intro x
    by_cases hxP : x ∈ P
    · rw [hgP hxP]
      exact (hclose (f x)).trans_le (min_le_left _ _)
    · rw [hgOffP hxP, dist_self]
      exact hε
  · intro z hz
    exact hgfiber z (fun hzU => hz (hUV (subset_closure hzU)).1)
  · intro z hz
    have hgcont : ContinuousOn (e ∘ g) S := e.continuousOn.comp
      (fun x hx => (hg x hx.1).continuousWithinAt.mono inter_subset_left) (fun _ hx => hx.2)
    have hcrossz := hcross (e z) ((hGdouble z hz.1).mp hz.2)
    rw [← hgA.image_eq, ← hgB.image_eq] at hcrossz
    have hcoverNear : ∀ᶠ w in 𝓝 (e z), S ∩ (e ∘ g) ⁻¹' {w} ⊆ A ∪ B := by
      have hsym : ContinuousAt e.symm (e z) := e.continuousAt_symm (e.map_source (hWe hz.1))
      have hWneigh : W ∈ 𝓝 (e.symm (e z)) := by
        rw [e.left_inv (hWe hz.1)]
        exact hW.mem_nhds hz.1
      filter_upwards [hsym.preimage_mem_nhds hWneigh,
        e.open_target.mem_nhds (e.map_source (hWe hz.1))] with w hw hwt
      exact hcovercoord w hwt hw
    have hzBd : e z ∈ e '' (e.source ∩ Bd) ↔ z ∈ Bd := by
      constructor
      · rintro ⟨w, hw, heq⟩
        exact e.injOn hw.1 (hWe hz.1) heq ▸ hw.2
      · intro hzb
        exact ⟨z, ⟨hWe hz.1, hzb⟩, rfl⟩
    rcases hcrossz with ⟨hzb, hcrossz⟩ | ⟨hzb, hcrossz⟩
    · refine Or.inl ⟨hzBd.mp hzb, ?_⟩
      exact hasPLBoundaryDoubleCrossingAt_of_crossing_and_eventually_fiber_subset hgcont
        hAS hBS hA.isPolyhedron.isClosed hB.isPolyhedron.isClosed hAB
        (by rwa [hgA.image_eq]) (by rwa [hgB.image_eq])
        ((hdouble z (hWe hz.1)).mpr hz.2) hcrossz hcoverNear
    · refine Or.inr ⟨fun hz0 => hzb (hzBd.mpr hz0), ?_⟩
      exact hasPLDoubleCrossingAt_of_crossing_and_eventually_fiber_subset hgcont
        hAS hBS hA.isPolyhedron.isClosed hB.isPolyhedron.isClosed hAB
        (by rwa [hgA.image_eq]) (by rwa [hgB.image_eq])
        ((hdouble z (hWe hz.1)).mpr hz.2) hcrossz hcoverNear
  · rw [← hfBd]
    ext x
    exact and_congr_right (fun _ => hgBd x)
  · let T : Set (unitInterval × K.space) := {z | (z.2 : EuclideanSpace ℝ (Fin d)) ∈ P}
    let T' : Set (unitInterval × K.space) := {z | (z.2 : EuclideanSpace ℝ (Fin d)) ∈ Q}
    have hT : IsClosed T := hP.isPolyhedron.isClosed.preimage
      (continuous_subtype_val.comp continuous_snd)
    have hT' : IsClosed T' := hQ.isClosed.preimage
      (continuous_subtype_val.comp continuous_snd)
    have hc : Continuous (fun z : unitInterval × K.space => f z.2) :=
      hfc.domRestrict.comp continuous_snd
    have hcomp : Continuous (fun z : unitInterval × K.space => J (z.1, f z.2)) :=
      J.continuous_toFun.comp (continuous_fst.prodMk hc)
    have hseamJ : ∀ z ∈ frontier T, J (z.1, f z.2) = f z.2 := by
      intro z hz
      have hzP : (z.2 : EuclideanSpace ℝ (Fin d)) ∈ P := hT.frontier_subset hz
      have hcompl : Tᶜ ⊆ T' := by
        intro w hw
        have hwPQ : (w.2 : EuclideanSpace ℝ (Fin d)) ∈ P ∪ Q := hPQ.symm.subset w.2.property
        exact hwPQ.resolve_left hw
      have hzcl : z ∈ closure Tᶜ := by
        rw [frontier_eq_closure_inter_closure] at hz
        exact hz.2
      have hzQ : (z.2 : EuclideanSpace ℝ (Fin d)) ∈ Q :=
        closure_minimal hcompl hT' hzcl
      exact (hJ z.1).1 (fun hfxU => hseam z.2 ⟨hzP, hzQ⟩ (subset_closure hfxU))
    let H : ContinuousMap (unitInterval × K.space) X :=
      ⟨T.piecewise (fun z => J (z.1, f z.2)) (fun z => f z.2),
        Continuous.piecewise hseamJ hcomp hc⟩
    have hHP (t : unitInterval) (x : K.space) (hx : (x : EuclideanSpace ℝ (Fin d)) ∈ P) :
        H (t, x) = J (t, f x) := by
      change (if (x : EuclideanSpace ℝ (Fin d)) ∈ P then J (t, f x) else f x) = _
      exact ite_eq_left hx
    have hHOffP (t : unitInterval) (x : K.space)
        (hx : (x : EuclideanSpace ℝ (Fin d)) ∉ P) : H (t, x) = f x := by
      change (if (x : EuclideanSpace ℝ (Fin d)) ∈ P then J (t, f x) else f x) = _
      exact ite_eq_right hx
    refine ⟨H, ?_, ?_, ?_⟩
    · intro x
      by_cases hx : (x : EuclideanSpace ℝ (Fin d)) ∈ P
      · rw [hHP 0 x hx, J.apply_zero, ContinuousMap.id_apply]
      · exact hHOffP 0 x hx
    · intro x
      by_cases hx : (x : EuclideanSpace ℝ (Fin d)) ∈ P
      · rw [hHP 1 x hx, J.apply_one, hgP hx]
        rfl
      · exact (hHOffP 1 x hx).trans (hgOffP hx).symm
    · intro t x
      by_cases hx : (x : EuclideanSpace ℝ (Fin d)) ∈ P
      · rw [hHP t x hx]
        refine ⟨(hJclose t (f x)).trans_le (min_le_left _ _),
          (hJ t).2.2.2.1 (f x), (hJ t).2.2.2.2 (f x), ?_,
          fun hxV => (hJ t).1 (fun hxU => hxV (hUV (subset_closure hxU)).1)⟩
        by_cases hfx : f x ∈ U
        · exact iff_of_true (hUV (subset_closure ((hJ t).2.1 hfx))).1
            (hUV (subset_closure hfx)).1
        · have heq : J (t, f x) = f x := (hJ t).1 hfx
          rw [heq]
      · rw [hHOffP t x hx, dist_self]
        exact ⟨hε, Iff.rfl, Iff.rfl, Iff.rfl, fun _ => rfl⟩

open Classical in
theorem SingularTwoCell.exists_small_boundary_doubleCrossing_in_chart
    {X : Type*} [MetricSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    (D : SingularTwoCell X) {C : Set X}
    (hmap : MapsTo D D.domain C)
    (hproper : D.domain ∩ D ⁻¹' frontier C = frontier D.domain)
    (hloc : IsLocallyInjective (D.domain.domRestrict D))
    (hcard : ∀ z, (D.domain ∩ D ⁻¹' {z}).encard ≤ 2)
    (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)))
    (he : e ∈ (plGroupoid 3).maximalAtlas X)
    (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    (hC : ∀ x ∈ e.source, x ∈ C ↔ 0 ≤ ℓ (e x))
    (hBd : ∀ x ∈ e.source, x ∈ frontier C ↔ ℓ (e x) = 0)
    {y : X} (hy : y ∈ doublePointSet D D.domain) (hye : y ∈ e.source)
    {V : Set X} (hV : V ∈ 𝓝 y) :
    ∃ W : Set X, IsOpen W ∧ y ∈ W ∧ closure W ⊆ V ∧ W ⊆ e.source ∧
      ∀ ε : ℝ, 0 < ε → ∃ (A : SingularTwoCell X)
        (G : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))),
        A.domain = D.domain ∧ (∀ x, dist (A x) (D x) < ε) ∧
        MapsTo A A.domain C ∧ A.domain ∩ A ⁻¹' frontier C = frontier A.domain ∧
        A '' A.domain ∩ frontier C = range A.boundary ∧
        (∀ z ∉ V, A ⁻¹' {z} = D ⁻¹' {z}) ∧
        IsLocallyInjective (A.domain.domRestrict A) ∧
        (∀ z, (A.domain ∩ A ⁻¹' {z}).encard ≤ 2) ∧
        G.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 1 G ∧
        (∀ z ∈ W, z ∈ doublePointSet A A.domain ↔ e z ∈ G.space) ∧
        (∀ z ∈ W ∩ doublePointSet A A.domain,
          (z ∈ frontier C ∧ HasPLBoundaryDoubleCrossingAt (e ∘ A)
            (A.domain ∩ A ⁻¹' e.source) (e '' (e.source ∩ C)) (e z)) ∨
          (z ∉ frontier C ∧ HasPLDoubleCrossingAt (e ∘ A)
            (A.domain ∩ A ⁻¹' e.source) (e z))) ∧
        ∃ H : ContinuousMap (unitInterval × frontier D.domain) X,
          (∀ x, H (0, x) = D x) ∧ (∀ x, H (1, x) = A x) ∧
          ∀ t x, dist (H (t, x)) (D x) < ε ∧ H (t, x) ∈ frontier C ∧
            (H (t, x) ∈ V ↔ D x ∈ V) ∧ (D x ∉ V → H (t, x) = D x) := by
  obtain ⟨K, hKfin, hKP⟩ := D.isPLBall_domain.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hK : IsCombinatorialManifoldWithBoundary 2 K :=
    (hKP.symm ▸ D.isPLBall_domain).isCombinatorialManifoldWithBoundary
  have hKboundary : (boundaryComplex 2 K).space = frontier D.domain := by
    rw [← frontier_space_eq_boundaryComplex_space hK, hKP]
  have hproperK : K.space ∩ D ⁻¹' frontier C = (boundaryComplex 2 K).space := by
    rw [hKP, hKboundary]
    exact hproper
  obtain ⟨W, hW, hyW, hWV, hWe, hsmall⟩ :=
    exists_isOpen_forall_exists_small_isPLOn_boundary_crossing_in_chart K hK D
      (hKP.symm ▸ D.isPLOn) (hKP.symm ▸ hloc) (hKP.symm ▸ hcard) e he C (frontier C) ℓ hℓ
      hC hBd (hKP.symm ▸ hmap) hproperK (hKP.symm ▸ hy) hye hV
  refine ⟨W, hW, hyW, hWV, hWe, fun ε hε => ?_⟩
  obtain ⟨g, G, hg, hclose, hgloc, hgcard, hfiber, hGfin, hGman, hGspace, hcross,
    hgmap, hgpre, H, hHzero, hHone, hH⟩ := hsmall ε hε
  rw [hKboundary, hKP] at hgpre
  rw [hKP] at hg hgloc hgcard hgmap hGspace hcross
  let A : SingularTwoCell X :=
    { domain := D.domain
      isPLBall_domain := D.isPLBall_domain
      toFun := g
      isPLOn := hg }
  have hinter : A '' A.domain ∩ frontier C = range A.boundary := by
    rw [← image_inter_preimage]
    change g '' (D.domain ∩ g ⁻¹' frontier C) = range A.boundary
    rw [hgpre]
    ext z
    exact ⟨fun ⟨x, hx, hxz⟩ => ⟨⟨x, hx⟩, hxz⟩,
      fun ⟨x, hxz⟩ => ⟨x, x.2, hxz⟩⟩
  let ι : ContinuousMap (frontier D.domain) K.space :=
    ⟨fun x => ⟨x, hKP.symm.subset (D.frontier_subset_domain x.property)⟩,
      continuous_subtype_val.subtype_mk _⟩
  let H' : ContinuousMap (unitInterval × frontier D.domain) X :=
    H.comp ((ContinuousMap.id unitInterval).prodMap ι)
  refine ⟨A, G, rfl, hclose, hgmap, hgpre, hinter, hfiber, hgloc, hgcard,
    hGfin, hGman, hGspace, hcross, H', fun x => hHzero (ι x), fun x => hHone (ι x), ?_⟩
  intro t x
  have hb : D x ∈ frontier C := (hproper.superset x.property).2
  exact ⟨(hH t (ι x)).1, (hH t (ι x)).2.2.1.mpr hb,
    (hH t (ι x)).2.2.2.1, (hH t (ι x)).2.2.2.2⟩

end DifferentialGeometry.Topology.PiecewiseLinear
