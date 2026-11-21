/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.ConePairExtension
public import DifferentialGeometry.Topology.PiecewiseLinear.HeightLevelLink
public import DifferentialGeometry.Topology.PiecewiseLinear.VertexBranchChart
public import DifferentialGeometry.Topology.PiecewiseLinear.VertexChartTransport

@[expose] public section

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem closedStar_eq_coneSet_geometricLink [DecidableEq E]
    (K : Geometry.SimplicialComplex ℝ E) {p : E} (hp : {p} ∈ K.faces) :
    closedStar K p = coneSet p (SimplicialComplex.geometricLink K {p}).space :=
  (closedStar_eq_coneComplex_space K hp).trans
    (coneComplex_space_eq_coneSet (isConeBase_geometricLink K (p := p)))

omit [FiniteDimensional ℝ E] in
theorem exists_mem_geometricLink_smul_of_mem_closedStar [DecidableEq E]
    (K : Geometry.SimplicialComplex ℝ E) {p : E} (hp : {p} ∈ K.faces) {x : E}
    (hx : x ∈ closedStar K p) (hxp : x ≠ p) :
    ∃ z ∈ (SimplicialComplex.geometricLink K {p}).space, ∃ s : ℝ, 0 < s ∧
      x = p + s • (z - p) := by
  rw [closedStar_eq_coneSet_geometricLink K hp] at hx
  rcases mem_coneSet_iff.mp hx with rfl | ⟨z, hz, s, hs, -, rfl⟩
  · exact absurd rfl hxp
  · exact ⟨z, hz, s, hs, rfl⟩

omit [FiniteDimensional ℝ E] in
theorem exists_mem_geometricLink_apply_lt_of_mem_closedStar [DecidableEq E]
    (K : Geometry.SimplicialComplex ℝ E) {p : E} (hp : {p} ∈ K.faces) (ℓ : E →ₗ[ℝ] ℝ)
    {x : E} (hx : x ∈ closedStar K p) (hlt : ℓ x < ℓ p) :
    ∃ z ∈ (SimplicialComplex.geometricLink K {p}).space, ℓ z < ℓ p := by
  have hxp : x ≠ p := by
    rintro rfl
    exact lt_irrefl _ hlt
  obtain ⟨z, hz, s, hs, rfl⟩ := exists_mem_geometricLink_smul_of_mem_closedStar K hp hx hxp
  refine ⟨z, hz, ?_⟩
  rw [map_add, map_smul, map_sub, smul_eq_mul] at hlt
  nlinarith

omit [FiniteDimensional ℝ E] in
theorem exists_mem_geometricLink_lt_apply_of_mem_closedStar [DecidableEq E]
    (K : Geometry.SimplicialComplex ℝ E) {p : E} (hp : {p} ∈ K.faces) (ℓ : E →ₗ[ℝ] ℝ)
    {x : E} (hx : x ∈ closedStar K p) (hlt : ℓ p < ℓ x) :
    ∃ z ∈ (SimplicialComplex.geometricLink K {p}).space, ℓ p < ℓ z := by
  have hxp : x ≠ p := by
    rintro rfl
    exact lt_irrefl _ hlt
  obtain ⟨z, hz, s, hs, rfl⟩ := exists_mem_geometricLink_smul_of_mem_closedStar K hp hx hxp
  refine ⟨z, hz, ?_⟩
  rw [map_add, map_smul, map_sub, smul_eq_mul] at hlt
  nlinarith

theorem exists_pair_geometricLink_fiber_of_isPLSphere_one [DecidableEq E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {p : E} (hp : {p} ∈ K.faces)
    (ℓ : E →ₗ[ℝ] ℝ) (hfiber : IsPLSphere 1 (K.space ∩ {x | ℓ x = ℓ p})) :
    ∃ a b : E, a ≠ b ∧
      (SimplicialComplex.geometricLink K {p}).space ∩ {x | ℓ x = ℓ p} = {a, b} :=
  Set.encard_eq_two.mp (encard_geometricLink_fiber_of_isPLSphere_one K hp ℓ hfiber)

theorem exists_linearEquiv_normalForm_of_isPLSphere_one_fiber [DecidableEq E]
    (hn : Module.finrank ℝ E = 3) (K M : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] [Finite M.faces] (hM : M.faces ⊆ K.faces) {p : E} (hp : {p} ∈ M.faces)
    (hK : K.space ∈ 𝓝 p) (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    (hside : ∀ s ∈ K.faces, convexHull ℝ (s : Set E) ⊆ {x | ℓ x ≤ ℓ p} ∨
      convexHull ℝ (s : Set E) ⊆ {x | ℓ p ≤ ℓ x})
    (hlink : IsPLSphere 1 (SimplicialComplex.geometricLink M {p}).space)
    (hfiber : IsPLSphere 1 (M.space ∩ {x | ℓ x = ℓ p}))
    {u v : E} (hu : u ∈ closedStar M p) (hv : v ∈ closedStar M p)
    (hult : ℓ u < ℓ p) (hvlt : ℓ p < ℓ v) :
    ∃ (U V : Set E) (h : E → E) (L : E ≃ₗ[ℝ] ℝ × ℝ × ℝ),
      IsOpen U ∧ IsOpen V ∧ p ∈ U ∧ IsPLHomeomorphOn h U V ∧ h p = 0 ∧
        ∀ᶠ y in 𝓝 p, (y ∈ M.space → (L (h y)).2.2 = 0) ∧ (ℓ y = ℓ p → (L (h y)).2.1 = 0) := by
  obtain ⟨a, b, hab, hlevel⟩ :=
    exists_pair_geometricLink_fiber_of_isPLSphere_one M hp ℓ.toLinearMap hfiber
  exact exists_linearEquiv_normalForm_of_geometricLink_section hn K M hM hp hK ℓ hℓ hside hlink
    hab hlevel (exists_mem_geometricLink_lt_apply_of_mem_closedStar M hp ℓ.toLinearMap hv hvlt)
    (exists_mem_geometricLink_apply_lt_of_mem_closedStar M hp ℓ.toLinearMap hu hult)

theorem encard_geometricLink_fiber_le_two_of_isPLBall_one [DecidableEq E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {p : E} (hp : {p} ∈ K.faces)
    (ℓ : E →ₗ[ℝ] ℝ) (hfiber : IsPLBall 1 (K.space ∩ {x | ℓ x = ℓ p})) :
    ((SimplicialComplex.geometricLink K {p}).space ∩ {x | ℓ x = ℓ p}).encard ≤ 2 := by
  obtain ⟨F, f, hFfin, hFspace, hpF, hf⟩ := exists_isPLHomeomorphOn_geometricLink_fiber K hp ℓ
  let _ : Finite F.faces := hFfin.to_subtype
  have hF : IsPLBall 1 F.space := hFspace.symm ▸ hfiber
  rcases isPLSphere_or_isPLBall_geometricLink_of_isPLBall F hF hpF with h | h
  · obtain ⟨a, b, hab, hpair⟩ := isPLSphere_zero_iff.mp (h.of_isPLHomeomorphOn hf)
    rw [hpair, Set.encard_pair hab]
  · obtain ⟨z, hz⟩ := isPLBall_zero_iff.mp (h.of_isPLHomeomorphOn hf)
    rw [hz, Set.encard_singleton]
    norm_num

theorem geometricLink_fiber_eq_pair_of_isPLBall_one [DecidableEq E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {p : E} (hp : {p} ∈ K.faces)
    (ℓ : E →ₗ[ℝ] ℝ) (hfiber : IsPLBall 1 (K.space ∩ {x | ℓ x = ℓ p})) {a b : E} (hab : a ≠ b)
    (ha : a ∈ (SimplicialComplex.geometricLink K {p}).space ∩ {x | ℓ x = ℓ p})
    (hb : b ∈ (SimplicialComplex.geometricLink K {p}).space ∩ {x | ℓ x = ℓ p}) :
    (SimplicialComplex.geometricLink K {p}).space ∩ {x | ℓ x = ℓ p} = {a, b} := by
  have hsub : ({a, b} : Set E) ⊆
      (SimplicialComplex.geometricLink K {p}).space ∩ {x | ℓ x = ℓ p} := by
    rintro x (rfl | rfl)
    · exact ha
    · exact hb
  have hcard : ((SimplicialComplex.geometricLink K {p}).space ∩ {x | ℓ x = ℓ p}).encard ≤
      ({a, b} : Set E).encard := by
    rw [Set.encard_pair hab]
    exact encard_geometricLink_fiber_le_two_of_isPLBall_one K hp ℓ hfiber
  exact (((Set.finite_singleton b).insert a).eq_of_subset_of_encard_le hsub hcard).symm

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_linearEquiv_normalForm_of_geometricLink_pair [DecidableEq E]
    (hn : Module.finrank ℝ E = 3) (K M : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] (hM : M.faces ⊆ K.faces) {p : E} (hp : {p} ∈ M.faces)
    (hK : K.space ∈ 𝓝 p) (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    (hlinkM : IsPLSphere 1 (SimplicialComplex.geometricLink M {p}).space)
    {a b : E} (hab : a ≠ b)
    (hlevel : (SimplicialComplex.geometricLink M {p}).space ∩ {x | ℓ x = ℓ p} = {a, b})
    (hpos : ∃ x ∈ (SimplicialComplex.geometricLink M {p}).space, ℓ p < ℓ x)
    (hneg : ∃ x ∈ (SimplicialComplex.geometricLink M {p}).space, ℓ x < ℓ p) :
    ∃ (U V : Set E) (h : E → E) (L : E ≃ₗ[ℝ] ℝ × ℝ × ℝ),
      IsOpen U ∧ IsOpen V ∧ p ∈ U ∧ IsPLHomeomorphOn h U V ∧ h p = 0 ∧
        ∀ᶠ y in 𝓝 p, (y ∈ M.space → (L (h y)).2.2 = 0) ∧ (ℓ y = ℓ p → (L (h y)).2.1 = 0) := by
  obtain ⟨R, hRfin, -, hRK, -, hRside⟩ := exists_triangulation_union_with_halfSpace_faces K
    (isPolyhedron_space K) ℓ.toLinearMap.toAffineMap (ℓ p)
  let _ : Finite R.faces := hRfin.to_subtype
  change IsSubdivision (restrict R K.space) K at hRK
  let K₂ := restrict R K.space
  let _ : Finite K₂.faces := (restrict_faces_finite R K.space).to_subtype
  have hK₂space : K₂.space = K.space := hRK.space_eq
  have hside₂ : ∀ s ∈ K₂.faces, convexHull ℝ (s : Set E) ⊆ {x | ℓ x ≤ ℓ p} ∨
      convexHull ℝ (s : Set E) ⊆ {x | ℓ p ≤ ℓ x} := by
    intro s hs
    simpa only [LinearMap.coe_toAffineMap, ContinuousLinearMap.coe_coe] using
      hRside s (restrict_faces_subset R K.space hs)
  have hM₂ : IsSubdivision (restrict K₂ M.space) M := hRK.restrict M hM
  let M₂ := restrict K₂ M.space
  let _ : Finite M₂.faces := (restrict_faces_finite K₂ M.space).to_subtype
  have hM₂space : M₂.space = M.space := hM₂.space_eq
  have hM₂faces : M₂.faces ⊆ K₂.faces := restrict_faces_subset K₂ M.space
  have hpM₂ : ({p} : Finset E) ∈ M₂.faces := hM₂.singleton_mem hp
  have hsideM₂ : ∀ s ∈ M₂.faces, convexHull ℝ (s : Set E) ⊆ {x | ℓ.toLinearMap x ≤ ℓ.toLinearMap p}
      ∨ convexHull ℝ (s : Set E) ⊆ {x | ℓ.toLinearMap p ≤ ℓ.toLinearMap x} := by
    intro s hs
    simpa only [ContinuousLinearMap.coe_coe] using hside₂ s (hM₂faces hs)
  obtain ⟨f, hf, hfeq, hflt, hfgt⟩ :=
    exists_isPLHomeomorphOn_geometricLink_of_isSubdivision_preserving_height_sign hM₂ hp
      ℓ.toLinearMap hsideM₂
  simp only [ContinuousLinearMap.coe_coe] at hfeq hflt hfgt
  have hlink₂ : IsPLSphere 1 (SimplicialComplex.geometricLink M₂ {p}).space :=
    hlinkM.of_isPLHomeomorphOn hf.symm
  have hneg₂ : ∃ x ∈ (SimplicialComplex.geometricLink M₂ {p}).space, ℓ x < ℓ p := by
    obtain ⟨x, hx, hlt⟩ := hneg
    obtain ⟨y, hy, -⟩ := hflt.symm.subset ⟨hx, hlt⟩
    exact ⟨y, hy.1, hy.2⟩
  have hpos₂ : ∃ x ∈ (SimplicialComplex.geometricLink M₂ {p}).space, ℓ p < ℓ x := by
    obtain ⟨x, hx, hlt⟩ := hpos
    obtain ⟨y, hy, -⟩ := hfgt.symm.subset ⟨hx, hlt⟩
    exact ⟨y, hy.1, hy.2⟩
  have hinjf : Set.InjOn f
      ((SimplicialComplex.geometricLink M₂ {p}).space ∩ {x | ℓ x = ℓ p}) :=
    hf.bijOn.injOn.mono Set.inter_subset_left
  have hcard : ((SimplicialComplex.geometricLink M₂ {p}).space ∩
      {x | ℓ x = ℓ p}).encard = 2 := by
    rw [← hinjf.encard_image, hfeq, hlevel, Set.encard_pair hab]
  obtain ⟨a₂, b₂, hab₂, hlevel₂⟩ := Set.encard_eq_two.mp hcard
  obtain ⟨U, V, h, L, hU, hV, hpU, hPLh, hhp, hnear⟩ :=
    exists_linearEquiv_normalForm_of_geometricLink_section hn K₂ M₂ hM₂faces hpM₂
      (by rw [hK₂space]; exact hK) ℓ hℓ hside₂ hlink₂ hab₂ hlevel₂ hpos₂ hneg₂
  refine ⟨U, V, h, L, hU, hV, hpU, hPLh, hhp, ?_⟩
  rw [← hM₂space]
  exact hnear

theorem exists_linearEquiv_normalForm_of_isPLSphere_link [DecidableEq E]
    (hn : Module.finrank ℝ E = 3) (K M : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] [Finite M.faces] (hM : M.faces ⊆ K.faces) {p : E} (hp : {p} ∈ M.faces)
    (hK : K.space ∈ 𝓝 p) (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    (hlinkM : IsPLSphere 1 (SimplicialComplex.geometricLink M {p}).space)
    (hfiber : IsPLSphere 1 (M.space ∩ {x | ℓ x = ℓ p}))
    {u v : E} (hu : u ∈ closedStar M p) (hv : v ∈ closedStar M p)
    (hult : ℓ u < ℓ p) (hvlt : ℓ p < ℓ v) :
    ∃ (U V : Set E) (h : E → E) (L : E ≃ₗ[ℝ] ℝ × ℝ × ℝ),
      IsOpen U ∧ IsOpen V ∧ p ∈ U ∧ IsPLHomeomorphOn h U V ∧ h p = 0 ∧
        ∀ᶠ y in 𝓝 p, (y ∈ M.space → (L (h y)).2.2 = 0) ∧ (ℓ y = ℓ p → (L (h y)).2.1 = 0) := by
  obtain ⟨a, b, hab, hlevel⟩ :=
    exists_pair_geometricLink_fiber_of_isPLSphere_one M hp ℓ.toLinearMap hfiber
  refine exists_linearEquiv_normalForm_of_geometricLink_pair hn K M hM hp hK ℓ hℓ hlinkM hab
    (by simpa only [ContinuousLinearMap.coe_coe] using hlevel)
    (by
      simpa only [ContinuousLinearMap.coe_coe] using
        exists_mem_geometricLink_lt_apply_of_mem_closedStar M hp ℓ.toLinearMap hv hvlt)
    (by
      simpa only [ContinuousLinearMap.coe_coe] using
        exists_mem_geometricLink_apply_lt_of_mem_closedStar M hp ℓ.toLinearMap hu hult)

theorem exists_linearEquiv_normalForm_of_isCombinatorialManifold
    (hn : Module.finrank ℝ E = 3) (K M : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] [Finite M.faces] (hM : M.faces ⊆ K.faces) {p : E} (hp : {p} ∈ M.faces)
    (hK : K.space ∈ 𝓝 p) (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    (hMan : IsCombinatorialManifold 2 M)
    (hfiber : IsPLSphere 1 (M.space ∩ {x | ℓ x = ℓ p}))
    {u v : E} (hu : u ∈ closedStar M p) (hv : v ∈ closedStar M p)
    (hult : ℓ u < ℓ p) (hvlt : ℓ p < ℓ v) :
    ∃ (U V : Set E) (h : E → E) (L : E ≃ₗ[ℝ] ℝ × ℝ × ℝ),
      IsOpen U ∧ IsOpen V ∧ p ∈ U ∧ IsPLHomeomorphOn h U V ∧ h p = 0 ∧
        ∀ᶠ y in 𝓝 p, (y ∈ M.space → (L (h y)).2.2 = 0) ∧ (ℓ y = ℓ p → (L (h y)).2.1 = 0) := by
  classical
  exact exists_linearEquiv_normalForm_of_isPLSphere_link hn K M hM hp hK ℓ hℓ (hMan p hp) hfiber
    hu hv hult hvlt

theorem exists_linearEquiv_normalForm_two_sheets
    (K₁ N₁ : Geometry.SimplicialComplex ℝ (ℝ × ℝ × ℝ))
    [Finite K₁.faces] (hN : N₁.faces ⊆ K₁.faces)
    {q : ℝ × ℝ × ℝ} (hq : {q} ∈ N₁.faces) (hK : K₁.space ∈ 𝓝 q)
    (hlinkN : IsPLSphere 1 (SimplicialComplex.geometricLink N₁ {q}).space)
    {a b : ℝ × ℝ × ℝ} (hab : a ≠ b)
    (hlevel : (SimplicialComplex.geometricLink N₁ {q}).space ∩ {x | x.2.2 = q.2.2} = {a, b})
    (hpos : ∃ x ∈ (SimplicialComplex.geometricLink N₁ {q}).space, q.2.2 < x.2.2)
    (hneg : ∃ x ∈ (SimplicialComplex.geometricLink N₁ {q}).space, x.2.2 < q.2.2) :
    ∃ (U V : Set (ℝ × ℝ × ℝ)) (h : (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ)
      (L : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ × ℝ),
      IsOpen U ∧ IsOpen V ∧ q ∈ U ∧ IsPLHomeomorphOn h U V ∧ h q = 0 ∧
        ∀ᶠ y in 𝓝 q, (y ∈ N₁.space → (L (h y)).2.2 = 0) ∧
          (y.2.2 = q.2.2 → (L (h y)).2.1 = 0) := by
  classical
  have hn : Module.finrank ℝ (ℝ × ℝ × ℝ) = 3 := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self]
  have hℓne : (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) ≠ 0 := by
    intro h0
    have h1 : ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) = 0 := by
      rw [h0]
      rfl
    exact one_ne_zero h1
  exact exists_linearEquiv_normalForm_of_geometricLink_pair hn K₁ N₁ hN hq hK
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) hℓne hlinkN hab
    hlevel hpos hneg

theorem exists_pair_height_section_of_isPLSphere_one {S : Set (ℝ × ℝ × ℝ)}
    (hS : IsPLSphere 1 S) (ℓ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) (r : ℝ)
    (hneg : ∃ x ∈ S, ℓ x < r) (hpos : ∃ x ∈ S, r < ℓ x) :
    ∃ a b : ℝ × ℝ × ℝ, a ≠ b ∧ a ∈ S ∩ {x : ℝ × ℝ × ℝ | ℓ x = r} ∧
      b ∈ S ∩ {x : ℝ × ℝ × ℝ | ℓ x = r} := by
  obtain ⟨x, hxS, hx⟩ := hneg
  obtain ⟨y, hyS, hy⟩ := hpos
  obtain ⟨z, hzS, hz⟩ := hS.isConnected_one.isPreconnected.intermediate_value hxS hyS
    ℓ.continuous.continuousOn ⟨hx.le, hy.le⟩
  have hxz : x ≠ z := by
    rintro rfl
    exact hx.ne hz
  have hyz : y ≠ z := by
    rintro rfl
    exact hy.ne' hz
  obtain ⟨w, hw, hwlevel⟩ :=
    (hS.isConnected_sdiff_singleton_one z).isPreconnected.intermediate_value ⟨hxS, hxz⟩
      ⟨hyS, hyz⟩ ℓ.continuous.continuousOn ⟨hx.le, hy.le⟩
  exact ⟨z, w, fun h => hw.2 h.symm, ⟨hzS, hz⟩, ⟨hw.1, hwlevel⟩⟩

theorem exists_linearEquiv_normalForm_two_sheets_of_arc_section
    (K₁ N₁ : Geometry.SimplicialComplex ℝ (ℝ × ℝ × ℝ))
    [Finite K₁.faces] [Finite N₁.faces] (hN : N₁.faces ⊆ K₁.faces)
    {q : ℝ × ℝ × ℝ} (hq : {q} ∈ N₁.faces) (hK : K₁.space ∈ 𝓝 q)
    (hlinkN : IsPLSphere 1 (SimplicialComplex.geometricLink N₁ {q}).space)
    (harc : IsPLBall 1 (N₁.space ∩ {x : ℝ × ℝ × ℝ | x.2.2 = q.2.2}))
    (hpos : ∃ x ∈ (SimplicialComplex.geometricLink N₁ {q}).space, q.2.2 < x.2.2)
    (hneg : ∃ x ∈ (SimplicialComplex.geometricLink N₁ {q}).space, x.2.2 < q.2.2) :
    ∃ (U V : Set (ℝ × ℝ × ℝ)) (h : (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ)
      (L : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ × ℝ),
      IsOpen U ∧ IsOpen V ∧ q ∈ U ∧ IsPLHomeomorphOn h U V ∧ h q = 0 ∧
        ∀ᶠ y in 𝓝 q, (y ∈ N₁.space → (L (h y)).2.2 = 0) ∧
          (y.2.2 = q.2.2 → (L (h y)).2.1 = 0) := by
  classical
  obtain ⟨a, b, hab, ha, hb⟩ := exists_pair_height_section_of_isPLSphere_one hlinkN
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) q.2.2 hneg hpos
  have hlevel := geometricLink_fiber_eq_pair_of_isPLBall_one N₁ hq
    ((LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))) harc hab ha hb
  exact exists_linearEquiv_normalForm_two_sheets K₁ N₁ hN hq hK hlinkN hab hlevel hpos hneg

end DifferentialGeometry.Topology.PiecewiseLinear

end

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_transcription_of_transverse_vertex [DecidableEq E]
    (hn : Module.finrank ℝ E = 3)
    (K M N : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hM : M.faces ⊆ K.faces) (hN : N.faces ⊆ K.faces) {p : E}
    (hpM : {p} ∈ M.faces) (hpN : {p} ∈ N.faces) (hK : K.space ∈ 𝓝 p)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    (hlinkM : IsPLSphere 1 (SimplicialComplex.geometricLink M {p}).space)
    (hlinkN : IsPLSphere 1 (SimplicialComplex.geometricLink N {p}).space)
    {a b : E} (hab : a ≠ b)
    (hlevel : (SimplicialComplex.geometricLink M {p}).space ∩ {x | ℓ x = ℓ p} = {a, b})
    (hposM : ∃ x ∈ (SimplicialComplex.geometricLink M {p}).space, ℓ p < ℓ x)
    (hnegM : ∃ x ∈ (SimplicialComplex.geometricLink M {p}).space, ℓ x < ℓ p) :
    ∃ (K₁ N₁ : Geometry.SimplicialComplex ℝ (ℝ × ℝ × ℝ)) (φ : E → ℝ × ℝ × ℝ)
      (U : Set E) (W : Set (ℝ × ℝ × ℝ)),
      K₁.faces.Finite ∧ N₁.faces.Finite ∧ N₁.faces ⊆ K₁.faces ∧ φ p = 0 ∧
        ({φ p} : Finset (ℝ × ℝ × ℝ)) ∈ N₁.faces ∧ K₁.space ∈ 𝓝 (φ p) ∧
          IsPLSphere 1 (SimplicialComplex.geometricLink N₁ {φ p}).space ∧
            IsOpen U ∧ p ∈ U ∧ IsOpen W ∧ IsPLHomeomorphOn φ U W ∧
              (∀ᶠ y in 𝓝 p, y ∈ M.space → (φ y).2.2 = 0) ∧
                ∀ᶠ y in 𝓝 p, y ∈ N.space → φ y ∈ N₁.space := by
  classical
  obtain ⟨U, V, h₁, L₁, hU, hV, hpU, hPL₁, hh₁p, hnear₁⟩ :=
    exists_linearEquiv_normalForm_of_geometricLink_pair hn K M hM hpM hK ℓ hℓ hlinkM hab hlevel
      hposM hnegM
  have hWopen : IsOpen ((fun y => L₁ y) '' V) := by
    simpa using L₁.toContinuousLinearEquiv.toHomeomorph.isOpenMap V hV
  have hφhom : IsPLHomeomorphOn (fun y => L₁ (h₁ y)) U ((fun y => L₁ y) '' V) :=
    hPL₁.trans (isPLHomeomorphOn_linearEquiv L₁ hV)
  obtain ⟨hφpl, hφinj⟩ := isPiecewiseAffineOn_injOn_linearEquiv_comp hPL₁ L₁
  have hφp : L₁ (h₁ p) = 0 := by rw [hh₁p, map_zero]
  obtain ⟨R, K₁, M₁, N₁, hRK, hRfin, hpR, hstarU, hK₁fin, hM₁fin, hN₁fin, hMK₁, hNK₁, hpM₁,
    hpN₁, hK₁space, hM₁space, hN₁space, hlinkMmap, hlinkNmap⟩ :=
    exists_simplicialComplex_triple_image_closedStar_of_isPiecewiseAffineOn K M N hM hN hpM hpN
      (hU.mem_nhds hpU) hφpl hφinj
  let _ : Finite R.faces := hRfin.to_subtype
  let _ : Finite (restrict R N.space).faces := (restrict_faces_finite R N.space).to_subtype
  obtain ⟨gN, hgN⟩ := hlinkNmap
  have hlinkN₁ : IsPLSphere 1
      (SimplicialComplex.geometricLink N₁ {L₁ (h₁ p)}).space :=
    hlinkN.of_isPLHomeomorphOn hgN
  have hK₁nhds : K₁.space ∈ 𝓝 (L₁ (h₁ p)) := by
    rw [hK₁space]
    exact image_closedStar_mem_nhds_of_isPLHomeomorphOn R (by rw [hRK.space_eq]; exact hK)
      hWopen hφhom hpU
  have hB : ∀ᶠ y in 𝓝 p, y ∈ N.space → L₁ (h₁ y) ∈ N₁.space := by
    have hNspace : (restrict R N.space).space = N.space := (hRK.restrict N hN).space_eq
    have h := eventually_mem_image_closedStar_of_mem_space (restrict R N.space) p
      (fun y => L₁ (h₁ y))
    rw [hNspace] at h
    rw [hN₁space]
    exact h
  exact ⟨K₁, N₁, fun y => L₁ (h₁ y), U, (fun y => L₁ y) '' V, hK₁fin, hN₁fin, hNK₁, hφp, hpN₁,
    hK₁nhds, hlinkN₁, hU, hpU, hWopen, hφhom, hnear₁.mono fun y hy => hy.1, hB⟩

theorem exists_chart_two_sheets_of_transverse_vertex
    (K₁ N₁ : Geometry.SimplicialComplex ℝ (ℝ × ℝ × ℝ))
    (hK₁fin : K₁.faces.Finite) (hN₁fin : N₁.faces.Finite) (hNK₁ : N₁.faces ⊆ K₁.faces)
    {φ : E → ℝ × ℝ × ℝ} {p : E} (hφp : φ p = 0)
    (hpN₁ : ({φ p} : Finset (ℝ × ℝ × ℝ)) ∈ N₁.faces) (hK₁ : K₁.space ∈ 𝓝 (φ p))
    (hlinkN₁ : IsPLSphere 1 (SimplicialComplex.geometricLink N₁ {φ p}).space)
    {U : Set E} {W : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U) (hpU : p ∈ U) (hW : IsOpen W)
    (hφ : IsPLHomeomorphOn φ U W) {A B : Set E}
    (hA : ∀ᶠ y in 𝓝 p, y ∈ A → (φ y).2.2 = 0)
    (hB : ∀ᶠ y in 𝓝 p, y ∈ B → φ y ∈ N₁.space)
    {a₁ b₁ : ℝ × ℝ × ℝ} (hab₁ : a₁ ≠ b₁)
    (hlevel₁ : (SimplicialComplex.geometricLink N₁ {φ p}).space ∩
      {x : ℝ × ℝ × ℝ | x.2.2 = (φ p).2.2} = {a₁, b₁})
    (hpos₁ : ∃ x ∈ (SimplicialComplex.geometricLink N₁ {φ p}).space, (φ p).2.2 < x.2.2)
    (hneg₁ : ∃ x ∈ (SimplicialComplex.geometricLink N₁ {φ p}).space, x.2.2 < (φ p).2.2) :
    ∃ (U₀ : Set E) (V₀ : Set (ℝ × ℝ × ℝ)) (Ψ : E → ℝ × ℝ × ℝ),
      IsOpen U₀ ∧ p ∈ U₀ ∧ IsPLHomeomorphOn Ψ U₀ V₀ ∧ Ψ p = 0 ∧
        ∀ᶠ y in 𝓝 p, (y ∈ A → (Ψ y).2.1 = 0) ∧ (y ∈ B → (Ψ y).2.2 = 0) := by
  let _ : Finite K₁.faces := hK₁fin.to_subtype
  let _ : Finite N₁.faces := hN₁fin.to_subtype
  obtain ⟨U₂, V₂, h₂, L₂, hU₂, hV₂, hqU₂, hPL₂, hh₂q, hnear₂⟩ :=
    exists_linearEquiv_normalForm_two_sheets K₁ N₁ hNK₁ hpN₁ hK₁ hlinkN₁ hab₁ hlevel₁ hpos₁ hneg₁
  rw [hφp] at hqU₂ hh₂q hnear₂
  obtain ⟨U₀, V₀, hU₀, hpU₀, hPLΨ, hΨp, hnearΨ⟩ :=
    exists_isPLHomeomorphOn_comp_two_sheets hU hpU hW hφ hφp hU₂ hV₂ hqU₂ hPL₂ hh₂q L₂ hA hB
      hnear₂
  exact ⟨U₀, V₀, _, hU₀, hpU₀, hPLΨ, hΨp, hnearΨ⟩

end DifferentialGeometry.Topology.PiecewiseLinear
