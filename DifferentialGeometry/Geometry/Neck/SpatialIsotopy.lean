module

public import Mathlib.Topology.Homotopy.Basic
public import DifferentialGeometry.Geometry.Neck.FiniteSelection
public import DifferentialGeometry.Topology.Manifold.GraphIsotopy

public section
open DifferentialGeometry.Geometry.Neck

set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

theorem exists_spatial_neck_center_graph_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ eps : ℝ, eps ≤ eta →
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]
          (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) (p₀ p₁ : M)
          (nk₀ : SpatialNeck g eps p₀) (nk₁ : SpatialNeck g eps p₁),
          (nk₀.map '' (univ ×ˢ Icc (-1 : ℝ) 1) ∩
            nk₁.map '' (univ ×ˢ Icc (-1 : ℝ) 1)).Nonempty →
          ∃ (η : Sphere 2 ≃ₘ⟮SphereModel, SphereModel⟯ Sphere 2) (h : Sphere 2 → ℝ),
            ContMDiff SphereModel 𝓘(ℝ) ∞ h ∧
            (∀ q, (q, h q) ∈ univ ×ˢ Ioo (-eps⁻¹ + 1) (eps⁻¹ - 1)) ∧
            ∀ q, nk₁.map (q, h q) = nk₀.map (η q, 0) := by
  obtain ⟨eta₀, C, heta₀, _, hC, hvalue⟩ := exists_spatial_neck_anchored_overlap_estimates.{u}
  obtain ⟨eta₁, heta₁, _, hoverlap⟩ := exists_spatial_neck_intersection_tolerance.{u}
  let eta := min eta₀ (min eta₁ (1 / (4 * 369424)))
  have heta : 0 < eta := by dsimp only [eta]; positivity
  refine ⟨eta, heta, ?_⟩
  intro eps heps M _ _ _ _ g p₀ p₁ nk₀ nk₁ hmeet
  have heps₀ : eps ≤ eta₀ := heps.trans (min_le_left _ _)
  have heps₁ : eps ≤ eta₁ := heps.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hepsG : eps ≤ 1 / (4 * 369424) :=
    heps.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨z, hz₀, hz₁⟩ := hmeet
  obtain ⟨σ, hσ, hest⟩ := hvalue eps heps₀ M g p₀ p₁ nk₀ nk₁ z hz₀ hz₁
  obtain ⟨_, _, _, hsub₁, _⟩ := hoverlap eps heps₁ M g p₀ p₁ nk₀ nk₁ ⟨z, hz₀, hz₁⟩
  let c := nk₀.cylindricalChart.axial z - σ * nk₁.cylindricalChart.axial z
  have hunit : (1 : ℝ) < eps⁻¹ :=
    (one_lt_inv₀ nk₀.eps_pos).mpr (nk₀.eps_small.trans (by norm_num))
  have hsection (q : Sphere 2) : (q, (0 : ℝ)) ∈ nk₀.cylindricalChart.domain :=
    ⟨mem_univ _, by constructor <;> linarith⟩
  have htarget (q : Sphere 2) :
      (nk₀.cylindricalChart.chart ⟨(q, (0 : ℝ)), hsection q⟩ : M) ∈
        nk₁.cylindricalChart.target := by
    have hh := hsub₁ (Or.inl ⟨(q, (0 : ℝ)), ⟨mem_univ _, by norm_num⟩, rfl⟩)
    apply (image_mono (show (univ ×ˢ Ioo (-eps⁻¹ + 1) (eps⁻¹ - 1) : Set Cylinder) ⊆
        univ ×ˢ Ioo (-eps⁻¹) eps⁻¹ from ?_)) hh
    intro y hy
    exact ⟨hy.1, by constructor <;> linarith [hy.2.1, hy.2.2]⟩
  have hroot : Real.sqrt (1 + eps) ≤ 2 := by
    apply (Real.sqrt_le_left (by norm_num)).mpr
    linarith [nk₀.eps_small]
  have hgradsmall : (369424 * eps) * Real.sqrt (1 + eps) < 1 := by
    have hn := nk₀.eps_pos
    have hg := mul_le_mul_of_nonneg_left hroot (show 0 ≤ 369424 * eps by positivity)
    nlinarith
  obtain ⟨η, h, hh, hmem, heq, _⟩ :=
    nk₀.cylindricalChart.exists_graph_of_full_cross_section_and_gradient_close
      nk₁.cylindricalChart g 0 hsection htarget eps (by linarith [nk₀.eps_small])
      nk₁.cylindricalChart_metricCloseOn (fun _ => mem_univ _) σ c (369424 * eps)
      (C * eps / Real.sqrt (metricScalarAt g p₀)) hσ hgradsmall
      (fun q => (hest _ (Or.inl ⟨(q, (0 : ℝ)), ⟨mem_univ _, by norm_num⟩, rfl⟩)).2)
      (fun q => (hest _ (Or.inl ⟨(q, (0 : ℝ)), ⟨mem_univ _, by norm_num⟩, rfl⟩)).1)
  refine ⟨η, h, hh, ?_, heq⟩
  intro q
  have himage := hsub₁ (Or.inl ⟨(η q, (0 : ℝ)), ⟨mem_univ _, by norm_num⟩, rfl⟩)
  obtain ⟨y, hy, hyeq⟩ := himage
  have hySource : y ∈ nk₁.map.source := nk₁.domain
    ⟨hy.1, by constructor <;> linarith [hy.2.1, hy.2.2]⟩
  have hqSource : (q, h q) ∈ nk₁.map.source := nk₁.domain (hmem q)
  have he : y = (q, h q) := nk₁.map.injOn hySource hqSource (hyeq.trans (heq q).symm)
  exact he ▸ hy

theorem exists_spatial_neck_center_isotopy_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ eps : ℝ, eps ≤ eta →
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]
          (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) (p₀ p₁ : M)
          (nk₀ : SpatialNeck g eps p₀) (nk₁ : SpatialNeck g eps p₁),
          (nk₀.map '' (univ ×ˢ Icc (-1 : ℝ) 1) ∩
            nk₁.map '' (univ ×ˢ Icc (-1 : ℝ) 1)).Nonempty →
          ∃ (η : Sphere 2 ≃ₘ⟮SphereModel, SphereModel⟯ Sphere 2) (h : Sphere 2 → ℝ),
            ContMDiff SphereModel 𝓘(ℝ) ∞ h ∧
            let H := fun x : ℝ × Sphere 2 => nk₁.map (x.2, (1 - x.1) * h x.2)
            ContMDiffOn (𝓘(ℝ).prod SphereModel) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ H (Icc (0 : ℝ) 1 ×ˢ univ) ∧
            (∀ q, H (0, q) = nk₀.map (η q, 0)) ∧
            (∀ q, H (1, q) = nk₁.map (q, 0)) ∧
            (∀ s ∈ Icc (0 : ℝ) 1, _root_.Topology.IsEmbedding (fun q => H (s, q))) ∧
            (∀ s ∈ Icc (0 : ℝ) 1, ∀ q,
              Function.Injective (mfderiv SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (fun q => H (s, q)) q)) ∧
            ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ univ,
              H x ∈ nk₁.map '' (univ ×ˢ Ioo (-eps⁻¹ + 1) (eps⁻¹ - 1)) := by
  obtain ⟨eta, heta, hgraph⟩ := exists_spatial_neck_center_graph_tolerance.{u}
  refine ⟨eta, heta, ?_⟩
  intro eps heps M _ _ _ _ g p₀ p₁ nk₀ nk₁ hmeet
  obtain ⟨η, h, hh, hmem, heq⟩ := hgraph eps heps M g p₀ p₁ nk₀ nk₁ hmeet
  let a : ℝ := eps⁻¹ - 1
  have hlen : (1 : ℝ) < eps⁻¹ :=
    (one_lt_inv₀ nk₁.eps_pos).mpr (nk₁.eps_small.trans (by norm_num))
  have ha : 0 < a := by dsimp only [a]; linarith
  have hsource : univ ×ˢ Ioo (-a) a ⊆ nk₁.map.source := by
    intro z hz
    apply nk₁.domain
    exact ⟨mem_univ _, by constructor <;> linarith [hz.2.1, hz.2.2]⟩
  have hrange (q : Sphere 2) : h q ∈ Ioo (-a) a := by
    have hx := hmem q
    exact ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
  have hU : nk₁.map '' (univ ×ˢ Ioo (-a) a) ⊆
      nk₁.map '' (univ ×ˢ Ioo (-eps⁻¹ + 1) (eps⁻¹ - 1)) := by
    apply image_mono
    intro z hz
    exact ⟨hz.1, by constructor <;> linarith [hz.2.1, hz.2.2]⟩
  obtain ⟨H, hformula, hH, hzero, hone, hslice, hmemU⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_isotopy_graph_to_section
      (a := a) nk₁.map ha hsource h hh hrange hU
  have hHfun : H = (fun x : ℝ × Sphere 2 => nk₁.map (x.2, (1 - x.1) * h x.2)) :=
    funext hformula
  refine ⟨η, h, hh, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hHfun] at hH
    exact hH
  · intro q
    have h := (hzero q).trans (heq q)
    rw [hHfun] at h
    exact h
  · intro q
    have h := hone q
    rw [hHfun] at h
    exact h
  · intro s hs
    have h := (hslice s hs).isEmbedding
    rw [hHfun] at h
    exact h
  · intro s hs q
    have h := (hslice s hs).isImmersion.mfderiv_injective (by simp) q
    rw [hHfun] at h
    exact h
  · rintro ⟨s, q⟩ hx
    have h := hmemU (s, q) hx
    rw [hHfun] at h
    exact h

end DifferentialGeometry.Geometry.Neck

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel

theorem _root_.DifferentialGeometry.Geometry.Neck.SpatialNeck.continuous_center_sphere
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {eps : ℝ} {p : M} (nk : SpatialNeck g eps p) :
    Continuous (fun q : Sphere 2 => nk.map (q, 0)) := by
  apply nk.map.contMDiffOn_toFun.continuousOn.comp_continuous
    (continuous_id.prodMk continuous_const)
  intro q
  exact nk.domain ⟨mem_univ _, neg_lt_zero.mpr (inv_pos.mpr nk.eps_pos), inv_pos.mpr nk.eps_pos⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

theorem exists_spatial_neck_center_homotopy_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ eps : ℝ, eps ≤ eta →
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]
          (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) (p₀ p₁ : M)
          (nk₀ : SpatialNeck g eps p₀) (nk₁ : SpatialNeck g eps p₁),
          (nk₀.map '' (univ ×ˢ Icc (-1 : ℝ) 1) ∩
            nk₁.map '' (univ ×ˢ Icc (-1 : ℝ) 1)).Nonempty →
          ∃ η : Sphere 2 ≃ₘ⟮SphereModel, SphereModel⟯ Sphere 2,
            (⟨fun q => nk₀.map (η q, 0),
              (DifferentialGeometry.Geometry.Neck.SpatialNeck.continuous_center_sphere nk₀).comp η.continuous⟩ : C(Sphere 2, M)).Homotopic
                ⟨fun q => nk₁.map (q, 0), (DifferentialGeometry.Geometry.Neck.SpatialNeck.continuous_center_sphere nk₁)⟩ := by
  obtain ⟨eta, heta, hisotopy⟩ := exists_spatial_neck_center_isotopy_tolerance.{u}
  refine ⟨eta, heta, ?_⟩
  intro eps heps M _ _ _ _ g p₀ p₁ nk₀ nk₁ hmeet
  obtain ⟨η, h, _, hH, hzero, hone, _, _, _⟩ :=
    hisotopy eps heps M g p₀ p₁ nk₀ nk₁ hmeet
  refine ⟨η, ⟨{
    toFun := fun x => nk₁.map (x.2, (1 - (x.1 : ℝ)) * h x.2)
    continuous_toFun := ?_
    map_zero_left := hzero
    map_one_left := hone }⟩⟩
  exact hH.continuousOn.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    (fun x => ⟨x.1.property, mem_univ _⟩)

end DifferentialGeometry.Geometry.Neck

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel

private theorem _root_.DifferentialGeometry.Geometry.Neck.SpatialNeck.center_mem_buffer
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {eps : ℝ} {p : M} (nk : SpatialNeck g eps p)
    (q : Sphere 2) :
    nk.map (q, 0) ∈ nk.map '' (univ ×ˢ Ioo (-eps⁻¹ + 1) (eps⁻¹ - 1)) := by
  have hlen : (1 : ℝ) < eps⁻¹ :=
    (one_lt_inv₀ nk.eps_pos).mpr (nk.eps_small.trans (by norm_num))
  exact ⟨(q, 0), ⟨mem_univ _, by constructor <;> linarith⟩, rfl⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

set_option backward.isDefEq.respectTransparency false in
theorem exists_spatial_neck_centers_homotopic_in_region :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ eps : ℝ, eps ≤ eta →
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]
          (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) (C U : Set M), IsPreconnected C →
          ∀ (neck : ∀ p ∈ C, SpatialNeck g eps p),
          (∀ p (hp : p ∈ C), (neck p hp).map ''
            (univ ×ˢ Ioo (-eps⁻¹ + 1) (eps⁻¹ - 1)) ⊆ U) →
          ∀ a b : C, ∃ η : Sphere 2 ≃ₘ⟮SphereModel, SphereModel⟯ Sphere 2,
            ∃ H : ContinuousMap.Homotopy
              (⟨fun q => (neck a a.property).map (η q, 0),
                (DifferentialGeometry.Geometry.Neck.SpatialNeck.continuous_center_sphere (neck a a.property)).comp η.continuous⟩ : C(Sphere 2, M))
              ⟨fun q => (neck b b.property).map (q, 0),
                (DifferentialGeometry.Geometry.Neck.SpatialNeck.continuous_center_sphere (neck b b.property))⟩,
              ∀ x, H x ∈ U := by
  obtain ⟨eta, heta, hiso⟩ := exists_spatial_neck_center_isotopy_tolerance.{u}
  refine ⟨eta, heta, ?_⟩
  intro eps heps M _ _ _ _ g C U hC neck hbuffer a b
  let f (p : C) : C(Sphere 2, M) :=
    ⟨fun q => (neck p p.property).map (q, 0), (DifferentialGeometry.Geometry.Neck.SpatialNeck.continuous_center_sphere (neck p p.property))⟩
  have hstep (a b : C)
      (hinter : ((neck a a.property).map '' (univ ×ˢ Icc (-1 : ℝ) 1) ∩
        (neck b b.property).map '' (univ ×ˢ Icc (-1 : ℝ) 1)).Nonempty) :
      ∃ η : Sphere 2 ≃ₘ⟮SphereModel, SphereModel⟯ Sphere 2,
        ∃ H : ContinuousMap.Homotopy ((f a).comp ⟨η, η.continuous⟩) (f b), ∀ x, H x ∈ U := by
    obtain ⟨η, h, _, hH, hzero, hone, _, _, hmem⟩ :=
      hiso eps heps M g a b (neck a a.property) (neck b b.property) hinter
    let H : ContinuousMap.Homotopy ((f a).comp ⟨η, η.continuous⟩) (f b) := {
      toFun := fun x => (neck b b.property).map (x.2, (1 - (x.1 : ℝ)) * h x.2)
      continuous_toFun := hH.continuousOn.comp_continuous
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
        (fun x => ⟨x.1.property, mem_univ _⟩)
      map_zero_left := hzero
      map_one_left := hone }
    exact ⟨η, H, fun x => hbuffer b b.property (hmem ((x.1 : ℝ), x.2) ⟨x.1.property, mem_univ _⟩)⟩
  obtain ⟨n, p, hfirst, hlast, _, hmeet, _⟩ :=
    exists_spatial_neck_chain_with_disjoint_nonadjacent_slabs g hC neck a b
  have hind (k : ℕ) (hk : k ≤ n) :
      ∃ η : Sphere 2 ≃ₘ⟮SphereModel, SphereModel⟯ Sphere 2,
        ∃ H : ContinuousMap.Homotopy ((f (p 0)).comp ⟨η, η.continuous⟩)
          (f (p ⟨k, by omega⟩)), ∀ x, H x ∈ U := by
    induction k with
    | zero =>
      exact ⟨Diffeomorph.refl SphereModel (Sphere 2) ∞, ContinuousMap.Homotopy.refl (f (p 0)),
        fun x => hbuffer (p 0) (p 0).property ((DifferentialGeometry.Geometry.Neck.SpatialNeck.center_mem_buffer (neck (p 0) (p 0).property)) x.2)⟩
    | succ k ih =>
      obtain ⟨η, H, hH⟩ := ih (by omega)
      let j : Fin n := ⟨k, by omega⟩
      obtain ⟨ξ, G, hG⟩ := hstep (p j.castSucc) (p j.succ) (hmeet j)
      refine ⟨ξ.trans η, (H.compContinuousMap ⟨ξ, ξ.continuous⟩).trans G, ?_⟩
      intro x
      have hx := ContinuousMap.Homotopy.trans_apply
        (H.compContinuousMap (⟨ξ, ξ.continuous⟩ : C(Sphere 2, Sphere 2))) G x
      rw [hx]
      split_ifs
      · exact hH _
      · exact hG _
  obtain ⟨η, H, hH⟩ := hind n le_rfl
  have heq : (⟨n, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext rfl
  let HH := H.cast (by rw [hfirst]) (by rw [heq, hlast])
  refine ⟨η, HH, ?_⟩
  intro x
  simpa only [HH, ContinuousMap.Homotopy.cast_apply] using hH x

theorem exists_spatial_neck_centers_homotopic_of_preconnected :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ eps : ℝ, eps ≤ eta →
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]
          (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) (C : Set M), IsPreconnected C →
          ∀ (neck : ∀ p ∈ C, SpatialNeck g eps p) (a b : C),
          ∃ η : Sphere 2 ≃ₘ⟮SphereModel, SphereModel⟯ Sphere 2,
            (⟨fun q => (neck a a.property).map (η q, 0),
              (DifferentialGeometry.Geometry.Neck.SpatialNeck.continuous_center_sphere (neck a a.property)).comp η.continuous⟩ :
                C(Sphere 2, M)).Homotopic
                ⟨fun q => (neck b b.property).map (q, 0),
                  (DifferentialGeometry.Geometry.Neck.SpatialNeck.continuous_center_sphere (neck b b.property))⟩ := by
  obtain ⟨eta, heta, hhom⟩ := exists_spatial_neck_centers_homotopic_in_region.{u}
  refine ⟨eta, heta, ?_⟩
  intro eps heps M _ _ _ _ g C hC neck a b
  obtain ⟨η, H, _⟩ := hhom eps heps M g C univ hC neck (fun _ _ => subset_univ _) a b
  exact ⟨η, ⟨H⟩⟩

end DifferentialGeometry.Geometry.Neck
