module

public import DifferentialGeometry.Geometry.Neck.CollarMetricControl
public import DifferentialGeometry.Geometry.Neck.Oscillation
public import DifferentialGeometry.Geometry.Metric.Collar.CollarMetricControl
public import DifferentialGeometry.Geometry.Metric.Collar.TransverseShortcuts

public section

set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel

private theorem abs_sub_le_of_path_bound
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) {f : M → ℝ} {γ : ℝ → M} {a b L B : ℝ}
    (hab : a ≤ b) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hγ : ContMDiffOn 𝓘(ℝ) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 1 γ (Icc a b))
    (hf : ∀ t ∈ Icc a b, ContMDiffAt DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 𝓘(ℝ) 1 f (γ t))
    (hbound : ∀ t ∈ Ioo a b, ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (γ t),
      |(show ℝ from mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 𝓘(ℝ) f (γ t) v)| ≤ L * Real.sqrt (g.inner (γ t) v v))
    (hlen : metricPathELength g γ a b ≤ ENNReal.ofReal B) :
    |f (γ a) - f (γ b)| ≤ L * B := by
  exact DifferentialGeometry.Geometry.abs_sub_le_of_metric_path_length_le
    g hab hL hB hγ hf hbound hlen

universe u

theorem exists_spatial_neck_slab_oscillation_constant :
    ∃ D : ℝ, 0 < D ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) (eps : ℝ) (p : M)
        (nk : SpatialNeck g eps p) (f : M → ℝ) (L : ℝ), 0 ≤ L →
        (∀ x ∈ nk.map '' (univ ×ˢ Icc (-1 : ℝ) 1), ContMDiffAt DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 𝓘(ℝ) 1 f x) →
        (∀ x ∈ nk.map '' (univ ×ˢ Icc (-1 : ℝ) 1), ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x,
          |(show ℝ from mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 𝓘(ℝ) f x v)| ≤ L * Real.sqrt (g.inner x v v)) →
        ∀ x ∈ nk.map '' (univ ×ˢ Icc (-1 : ℝ) 1),
          ∀ y ∈ nk.map '' (univ ×ˢ Icc (-1 : ℝ) 1),
            |f x - f y| ≤ D * L / Real.sqrt (metricScalarAt g p) := by
  obtain ⟨D, hD, htrans⟩ := Geometry.Metric.exists_transverse_shortcuts_uniform_in_manifold.{u}
  have hshort : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
      [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) (eps : ℝ) (p : M)
      (nk : SpatialNeck g eps p), ∀ x ∈ nk.map '' (univ ×ˢ Icc (-1 : ℝ) 1),
        ∀ y ∈ nk.map '' (univ ×ˢ Icc (-1 : ℝ) 1),
          ∃ γ : ℝ → M, ∃ a b : ℝ, a ≤ b ∧ γ a = x ∧
            γ b ∈ nk.map '' (univ ×ˢ Icc (-1 : ℝ) 1) ∧
            (nk.map.symm (γ b)).1 = (nk.map.symm y).1 ∧
            (nk.map.symm (γ b)).2 = (nk.map.symm x).2 ∧
            ContMDiffOn 𝓘(ℝ) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 1 γ (Icc a b) ∧
            (∀ t ∈ Icc a b, γ t ∈ nk.map '' (univ ×ˢ Icc (-1 : ℝ) 1)) ∧
            metricPathELength
              (DifferentialGeometry.scaleMetric (metricScalarAt g p) nk.Q_pos g)
              γ a b ≤ ENNReal.ofReal D := by
    intro M _ _ _ g eps p nk x hx y hy
    obtain ⟨zx, hzx, rfl⟩ := hx
    obtain ⟨zy, hzy, rfl⟩ := hy
    have hlen : (1 : ℝ) < eps⁻¹ :=
      (one_lt_inv₀ nk.eps_pos).mpr (nk.eps_small.trans (by norm_num))
    have hunit : (univ ×ˢ Icc (-1 : ℝ) 1 : Set Cylinder) ⊆
        univ ×ˢ Ioo (-eps⁻¹) eps⁻¹ := by
      intro z hz
      exact ⟨hz.1, (neg_lt_neg hlen).trans_le hz.2.1, hz.2.2.trans_lt hlen⟩
    let gQ := DifferentialGeometry.scaleMetric (metricScalarAt g p) nk.Q_pos g
    obtain ⟨γ, hγ0, hγ1, hγ, hinside, hlength⟩ :=
      htrans M nk.cylinder (fun _ => nk.cylinder.metric 0) (fun _ => gQ) nk.map
        (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) {0} (⌈eps⁻¹⌉₊) eps zx.2 nk.comparison rfl
        nk.eps_pos.le (nk.eps_small.le.trans (by norm_num)) (by simp) nk.domain
        (fun u => hunit ⟨mem_univ _, hzx.2⟩) zx.1 zy.1
    have hsrc_x : (zx.1, zx.2) ∈ nk.map.source :=
      nk.domain (hunit ⟨mem_univ _, hzx.2⟩)
    have hsrc_y : (zy.1, zy.2) ∈ nk.map.source :=
      nk.domain (hunit ⟨mem_univ _, hzy.2⟩)
    have hsrc_mid : (zy.1, zx.2) ∈ nk.map.source :=
      nk.domain (hunit ⟨mem_univ _, hzx.2⟩)
    have hsymm_x : nk.map.symm (nk.map (zx.1, zx.2)) = (zx.1, zx.2) :=
      nk.map.left_inv' hsrc_x
    have hsymm_y : nk.map.symm (nk.map (zy.1, zy.2)) = (zy.1, zy.2) :=
      nk.map.left_inv' hsrc_y
    have hsymm_mid : nk.map.symm (nk.map (zy.1, zx.2)) = (zy.1, zx.2) :=
      nk.map.left_inv' hsrc_mid
    refine ⟨γ, 0, 1, by norm_num, hγ0, ?_, ?_, ?_, hγ, ?_, hlength⟩
    · rw [hγ1]
      exact ⟨(zy.1, zx.2), ⟨mem_univ _, hzx.2⟩, rfl⟩
    · rw [hγ1, hsymm_mid, hsymm_y]
    · rw [hγ1, hsymm_mid, hsymm_x]
    · intro t ht
      rcases hinside t ht with ⟨⟨q, s⟩, ⟨_, hs⟩, heq⟩
      have hs' : s = zx.2 := by simpa using hs
      exact ⟨(q, s), ⟨mem_univ _, by rw [hs']; exact hzx.2⟩, heq⟩
  have haxial : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
      [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) (eps : ℝ) (p : M)
      (nk : SpatialNeck g eps p), ∀ x ∈ nk.map '' (univ ×ˢ Icc (-1 : ℝ) 1),
        ∀ y ∈ nk.map '' (univ ×ˢ Icc (-1 : ℝ) 1),
          (nk.map.symm x).1 = (nk.map.symm y).1 →
          (nk.map.symm x).2 ≤ (nk.map.symm y).2 →
          ∃ γ : ℝ → M, ∃ a b : ℝ, a ≤ b ∧ γ a = x ∧ γ b = y ∧
            ContMDiffOn 𝓘(ℝ) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 1 γ (Icc a b) ∧
            (∀ t ∈ Icc a b, γ t ∈ nk.map '' (univ ×ˢ Icc (-1 : ℝ) 1)) ∧
            metricPathELength
              (DifferentialGeometry.scaleMetric (metricScalarAt g p) nk.Q_pos g)
              γ a b ≤
              ENNReal.ofReal (2 * ((nk.map.symm y).2 - (nk.map.symm x).2)) := by
    intro M _ _ _ g eps p nk x hx y hy hlevel hheight_le
    obtain ⟨zx, hzx, rfl⟩ := hx
    obtain ⟨zy, hzy, rfl⟩ := hy
    have hlen : (1 : ℝ) < eps⁻¹ :=
      (one_lt_inv₀ nk.eps_pos).mpr (nk.eps_small.trans (by norm_num))
    have hunit : (univ ×ˢ Icc (-1 : ℝ) 1 : Set Cylinder) ⊆
        univ ×ˢ Ioo (-eps⁻¹) eps⁻¹ := by
      intro z hz
      exact ⟨hz.1, (neg_lt_neg hlen).trans_le hz.2.1, hz.2.2.trans_lt hlen⟩
    have hsrc_x : (zx.1, zx.2) ∈ nk.map.source :=
      nk.domain (hunit ⟨mem_univ _, hzx.2⟩)
    have hsrc_y : (zy.1, zy.2) ∈ nk.map.source :=
      nk.domain (hunit ⟨mem_univ _, hzy.2⟩)
    have hsymm_x : nk.map.symm (nk.map (zx.1, zx.2)) = (zx.1, zx.2) :=
      nk.map.left_inv' hsrc_x
    have hsymm_y : nk.map.symm (nk.map (zy.1, zy.2)) = (zy.1, zy.2) :=
      nk.map.left_inv' hsrc_y
    have hlevel' : zx.1 = zy.1 := by
      have h := hlevel
      rw [hsymm_x, hsymm_y] at h
      exact h
    have hheight_le' : zx.2 ≤ zy.2 := by
      simpa only [hsymm_x, hsymm_y] using hheight_le
    let gQ := DifferentialGeometry.scaleMetric (metricScalarAt g p) nk.Q_pos g
    let γ : ℝ → M := fun t => nk.map (zx.1, t)
    have hcoord : ∀ t ∈ Icc zx.2 zy.2, t ∈ Ioo (-eps⁻¹) eps⁻¹ := by
      intro t ht
      constructor
      · have : -1 ≤ t := hzx.2.1.trans ht.1
        linarith
      · have : t ≤ 1 := ht.2.trans hzy.2.2
        linarith
    have hpairIoo : ∀ t ∈ Icc zx.2 zy.2, ((zx.1, t) : Cylinder) ∈
        univ ×ˢ Ioo (-eps⁻¹) eps⁻¹ := by
      intro t ht
      refine ⟨mem_univ _, ?_⟩
      simpa only using ⟨(hcoord t ht).1, (hcoord t ht).2⟩
    have hpairIcc : ∀ t ∈ Icc zx.2 zy.2, ((zx.1, t) : Cylinder) ∈
        univ ×ˢ Icc (-1 : ℝ) 1 := by
      intro t ht
      exact ⟨mem_univ _, ⟨by linarith [ht.1, hzx.2.1],
        by linarith [ht.2, hzy.2.2]⟩⟩
    have hcurve : ContMDiffOn 𝓘(ℝ) CylinderModel 1
        (fun t : ℝ => ((zx.1, t) : Cylinder)) (Icc zx.2 zy.2) :=
      contMDiffOn_const.prodMk contMDiffOn_id
    have hγ : ContMDiffOn 𝓘(ℝ) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 1 γ (Icc zx.2 zy.2) :=
      (nk.map.contMDiffOn_toFun.of_le (by simp)).comp hcurve
        (fun t ht => nk.domain (hunit (hpairIcc t ht)))
    have hγa : γ zx.2 = nk.map (zx.1, zx.2) := rfl
    have hγb : γ zy.2 = nk.map (zy.1, zy.2) := by
      dsimp only [γ]
      rw [hlevel']
    have hinside : ∀ t ∈ Icc zx.2 zy.2,
        γ t ∈ nk.map '' (univ ×ˢ Icc (-1 : ℝ) 1) := by
      intro t ht
      exact ⟨(zx.1, t), ⟨mem_univ _, ⟨by linarith [ht.1, hzx.2.1],
        by linarith [ht.2, hzy.2.2]⟩⟩, rfl⟩
    refine ⟨γ, zx.2, zy.2, hheight_le', hγa, hγb, hγ, hinside, ?_⟩
    have hpath := (DifferentialGeometry.Geometry.Metric.Collar.collar_pathELength_bounds nk.cylinder (fun _ => gQ) nk.map nk.comparison
      rfl nk.eps_pos.le (by simp) nk.domain hcurve
      (fun t ht => hunit (hpairIcc t ht))).2
    have hmodel := nk.cylinder.axial_metricPathELength_le zx.1 zx.2 zy.2
    have hs : Real.sqrt (1 + eps) ≤ 2 := by
      have he : 1 + eps ≤ (2 : ℝ) ^ 2 := by linarith [nk.eps_small]
      exact (Real.sqrt_le_left (by norm_num)).mpr he
    calc metricPathELength gQ γ zx.2 zy.2
        ≤ ENNReal.ofReal (Real.sqrt (1 + eps)) *
            metricPathELength (nk.cylinder.metric 0)
              (fun t : ℝ => ((zx.1, t) : Cylinder)) zx.2 zy.2 := hpath
      _ ≤ ENNReal.ofReal (Real.sqrt (1 + eps)) * ENNReal.ofReal (zy.2 - zx.2) :=
            mul_le_mul' le_rfl hmodel
      _ = ENNReal.ofReal (Real.sqrt (1 + eps) * (zy.2 - zx.2)) :=
            (ENNReal.ofReal_mul (Real.sqrt_nonneg _)).symm
      _ ≤ ENNReal.ofReal (2 * (zy.2 - zx.2)) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hheight_le'))
      _ = ENNReal.ofReal (2 * ((nk.map.symm (nk.map (zy.1, zy.2))).2 -
            (nk.map.symm (nk.map (zx.1, zx.2))).2)) := by
            rw [hsymm_y, hsymm_x]
  exact DifferentialGeometry.Geometry.Neck.exists_uniform_neck_slab_oscillation
    D 2 hD (by norm_num) hshort haxial

end DifferentialGeometry.Geometry.Neck
