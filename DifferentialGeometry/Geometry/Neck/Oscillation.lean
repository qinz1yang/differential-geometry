module

public import DifferentialGeometry.Geometry.Comparison.DistanceHessianLocal
public import DifferentialGeometry.Geometry.Neck.Spatial
public import DifferentialGeometry.Geometry.Metric.SmoothLipschitz

public section

set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped _root_.Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem abs_sub_le_of_metric_path_length_le
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {γ : ℝ → M} {a b L B : ℝ}
    (hab : a ≤ b) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc a b))
    (hf : ∀ t ∈ Icc a b, ContMDiffAt I 𝓘(ℝ) 1 f (γ t))
    (hbound : ∀ t ∈ Ioo a b, ∀ v : TangentSpace I (γ t),
      |(show ℝ from mfderiv I 𝓘(ℝ) f (γ t) v)| ≤ L * Real.sqrt (g.inner (γ t) v v))
    (hlen : metricPathELength g γ a b ≤ ENNReal.ofReal B) :
    |f (γ a) - f (γ b)| ≤ L * B := by
  have hh := edist_comp_le_lintegral_of_metric_mfderiv_bound g (a := a) (b := b) (L := L)
    hab hL hγ hf
    (fun t ht v => (Real.norm_eq_abs _).trans_le (hbound t ht v))
  have hpath : metricPathELength g γ a b =
      ∫⁻ t in Ioo a b, ENNReal.ofReal (Real.sqrt
        (g.inner (γ t) (mfderiv% γ t 1) (mfderiv% γ t 1))) :=
    metricPathELength_eq g γ a b
  have hh' : edist (f (γ a)) (f (γ b)) ≤ ENNReal.ofReal L * metricPathELength g γ a b := by
    rw [hpath]
    exact hh
  have hh'' := hh'.trans (mul_le_mul' le_rfl hlen)
  rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_mul hL] at hh''
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hL hB)).mp hh''

end DifferentialGeometry.Geometry

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.Manifold ContDiff ENNReal

universe u

private theorem SpatialNeck.slab_coordinates {M : Type*} [TopologicalSpace M]
    [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {eps : ℝ} {p : M} (nk : SpatialNeck g eps p)
    {x : M} (hx : x ∈ nk.map '' (univ ×ˢ Icc (-1 : ℝ) 1)) :
    ∃ q : Sphere 2, ∃ t : ℝ, t ∈ Icc (-1 : ℝ) 1 ∧ nk.map (q, t) = x ∧
      nk.map.symm x = (q, t) := by
  rcases hx with ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩
  have hlen : (1 : ℝ) < eps⁻¹ :=
    (one_lt_inv₀ nk.eps_pos).mpr (nk.eps_small.trans (by norm_num))
  have ht' : t ∈ Ioo (-eps⁻¹) eps⁻¹ :=
    ⟨(neg_lt_neg hlen).trans_le ht.1, ht.2.trans_lt hlen⟩
  exact ⟨q, t, ht, rfl, nk.map.left_inv' (nk.domain ⟨mem_univ q, ht'⟩)⟩

private theorem scale_mfderiv_bound
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) {Q L : ℝ} (hQ : 0 < Q) {f : M → ℝ} {x : M}
    (h : ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x,
      |(show ℝ from mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 𝓘(ℝ) f x v)| ≤ L * Real.sqrt (g.inner x v v)) :
    ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x,
      |(show ℝ from mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 𝓘(ℝ) f x v)| ≤
        (L / Real.sqrt Q) * Real.sqrt
          ((DifferentialGeometry.scaleMetric Q hQ g).inner x v v) := by
  intro v
  rw [DifferentialGeometry.scaleMetric_inner, Real.sqrt_mul hQ.le]
  convert h v using 1
  field_simp

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
private theorem abs_sub_le_of_neck_slab_shortcuts
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {eps : ℝ} {p : M}
    (nk : SpatialNeck g eps p) {D A L : ℝ} (hD : 0 ≤ D) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hshort : ∀ x ∈ nk.map '' (univ ×ˢ Icc (-1 : ℝ) 1),
      ∀ y ∈ nk.map '' (univ ×ˢ Icc (-1 : ℝ) 1),
        ∃ γ : ℝ → M, ∃ a b : ℝ, a ≤ b ∧ γ a = x ∧
          γ b ∈ nk.map '' (univ ×ˢ Icc (-1 : ℝ) 1) ∧
          (nk.map.symm (γ b)).1 = (nk.map.symm y).1 ∧
          (nk.map.symm (γ b)).2 = (nk.map.symm x).2 ∧
          ContMDiffOn 𝓘(ℝ) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 1 γ (Icc a b) ∧
          (∀ t ∈ Icc a b, γ t ∈ nk.map '' (univ ×ˢ Icc (-1 : ℝ) 1)) ∧
          metricPathELength
            (DifferentialGeometry.scaleMetric (metricScalarAt g p) nk.Q_pos g)
            γ a b ≤ ENNReal.ofReal D)
    (haxial : ∀ x ∈ nk.map '' (univ ×ˢ Icc (-1 : ℝ) 1),
      ∀ y ∈ nk.map '' (univ ×ˢ Icc (-1 : ℝ) 1),
        (nk.map.symm x).1 = (nk.map.symm y).1 →
        (nk.map.symm x).2 ≤ (nk.map.symm y).2 →
        ∃ γ : ℝ → M, ∃ a b : ℝ, a ≤ b ∧ γ a = x ∧ γ b = y ∧
          ContMDiffOn 𝓘(ℝ) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 1 γ (Icc a b) ∧
          (∀ t ∈ Icc a b, γ t ∈ nk.map '' (univ ×ˢ Icc (-1 : ℝ) 1)) ∧
          metricPathELength
            (DifferentialGeometry.scaleMetric (metricScalarAt g p) nk.Q_pos g)
            γ a b ≤ ENNReal.ofReal (A * ((nk.map.symm y).2 - (nk.map.symm x).2)))
    {f : M → ℝ}
    (hf : ∀ x ∈ nk.map '' (univ ×ˢ Icc (-1 : ℝ) 1), ContMDiffAt DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 𝓘(ℝ) 1 f x)
    (hbound : ∀ x ∈ nk.map '' (univ ×ˢ Icc (-1 : ℝ) 1), ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x,
      |(show ℝ from mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 𝓘(ℝ) f x v)| ≤ L * Real.sqrt (g.inner x v v))
    {x y : M} (hx : x ∈ nk.map '' (univ ×ˢ Icc (-1 : ℝ) 1))
    (hy : y ∈ nk.map '' (univ ×ˢ Icc (-1 : ℝ) 1)) :
    |f x - f y| ≤ (D + 2 * A) * L / Real.sqrt (metricScalarAt g p) := by
  let S := nk.map '' (univ ×ˢ Icc (-1 : ℝ) 1)
  let gQ := DifferentialGeometry.scaleMetric (metricScalarAt g p) nk.Q_pos g
  let C : ℝ := L / Real.sqrt (metricScalarAt g p)
  have hC : 0 ≤ C := div_nonneg hL (Real.sqrt_nonneg _)
  have hscaled : ∀ z ∈ S, ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z,
      |(show ℝ from mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 𝓘(ℝ) f z v)| ≤ C * Real.sqrt (gQ.inner z v v) := by
    intro z hz v
    exact scale_mfderiv_bound g nk.Q_pos (hbound z hz) v
  obtain ⟨γ₁, a₁, b₁, hab₁, hγ₁a, hγ₁S, hγ₁level, hγ₁height, hγ₁, hγ₁inside, hγ₁len⟩ :=
    hshort x hx y hy
  have hheight : |(nk.map.symm x).2 - (nk.map.symm y).2| ≤ 2 := by
    obtain ⟨qx, ax, hax, hxmap, hxsymm⟩ := SpatialNeck.slab_coordinates nk hx
    obtain ⟨qy, ay, hay, hymap, hysymm⟩ := SpatialNeck.slab_coordinates nk hy
    rw [hxsymm, hysymm]
    have : |ax - ay| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith [hax.1, hax.2, hay.1, hay.2]
    simpa only using this
  have hfirst : |f x - f (γ₁ b₁)| ≤ C * D := by
    have h := abs_sub_le_of_metric_path_length_le gQ (f := f) (γ := γ₁)
      (a := a₁) (b := b₁) (L := C) (B := D) hab₁ hC hD hγ₁
      (fun t ht => hf (γ₁ t) (hγ₁inside t ht))
      (fun t ht v => hscaled (γ₁ t) (hγ₁inside t ⟨ht.1.le, ht.2.le⟩) v)
      hγ₁len
    rwa [hγ₁a] at h
  have hstep : ∀ u ∈ S, ∀ v ∈ S, (nk.map.symm u).1 = (nk.map.symm v).1 →
      (nk.map.symm u).2 ≤ (nk.map.symm v).2 →
      |f u - f v| ≤ C * (A * ((nk.map.symm v).2 - (nk.map.symm u).2)) := by
    intro u hu v hv hlev hheight_le
    obtain ⟨γ, a, b, hab, hγa, hγb, hγ, hinside, hlen⟩ :=
      haxial u hu v hv hlev hheight_le
    have h := abs_sub_le_of_metric_path_length_le gQ (f := f) (γ := γ)
      (a := a) (b := b) (L := C) (B := A * ((nk.map.symm v).2 - (nk.map.symm u).2))
      hab hC (mul_nonneg hA (sub_nonneg.mpr hheight_le)) hγ
      (fun t ht => hf (γ t) (hinside t ht))
      (fun t ht w => hscaled (γ t) (hinside t ⟨ht.1.le, ht.2.le⟩) w) hlen
    simpa only [hγa, hγb] using h
  have hsecond : |f (γ₁ b₁) - f y| ≤ C * (2 * A) := by
    have hγ₁level' : (nk.map.symm (γ₁ b₁)).1 = (nk.map.symm y).1 := hγ₁level
    rcases le_total (nk.map.symm (γ₁ b₁)).2 (nk.map.symm y).2 with hle | hge
    · have h := hstep (γ₁ b₁) hγ₁S y hy hγ₁level' hle
      have hdiff : (nk.map.symm y).2 - (nk.map.symm (γ₁ b₁)).2 ≤ 2 := by
        rw [hγ₁height]
        linarith [(abs_le.mp hheight).1]
      have hbound : A * ((nk.map.symm y).2 - (nk.map.symm (γ₁ b₁)).2) ≤ 2 * A := by
        nlinarith [mul_le_mul_of_nonneg_left hdiff hA]
      exact h.trans (mul_le_mul_of_nonneg_left hbound hC)
    · have h := hstep y hy (γ₁ b₁) hγ₁S hγ₁level'.symm hge
      rw [abs_sub_comm] at h
      have hdiff : (nk.map.symm (γ₁ b₁)).2 - (nk.map.symm y).2 ≤ 2 := by
        rw [hγ₁height]
        linarith [(abs_le.mp hheight).2]
      have hbound : A * ((nk.map.symm (γ₁ b₁)).2 - (nk.map.symm y).2) ≤ 2 * A := by
        nlinarith [mul_le_mul_of_nonneg_left hdiff hA]
      exact h.trans (mul_le_mul_of_nonneg_left hbound hC)
  have htri : |f x - f y| ≤ |f x - f (γ₁ b₁)| + |f (γ₁ b₁) - f y| :=
    abs_sub_le _ _ _
  have hfinal : C * D + C * (2 * A) = (D + 2 * A) * C := by ring
  calc |f x - f y| ≤ C * D + C * (2 * A) := htri.trans (add_le_add hfirst hsecond)
    _ = (D + 2 * A) * C := hfinal
    _ = (D + 2 * A) * L / Real.sqrt (metricScalarAt g p) := by
      dsimp only [C]
      ring

end DifferentialGeometry.Geometry.Neck

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.Manifold ContDiff ENNReal

universe u

theorem exists_uniform_neck_slab_oscillation
    (D A : ℝ) (hD : 0 < D) (hA : 0 ≤ A)
    (hshort : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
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
              γ a b ≤ ENNReal.ofReal D)
    (haxial : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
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
              ENNReal.ofReal (A * ((nk.map.symm y).2 - (nk.map.symm x).2))) :
    ∃ D' : ℝ, 0 < D' ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) (eps : ℝ) (p : M)
        (nk : SpatialNeck g eps p) (f : M → ℝ) (L : ℝ), 0 ≤ L →
        (∀ x ∈ nk.map '' (univ ×ˢ Icc (-1 : ℝ) 1), ContMDiffAt DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 𝓘(ℝ) 1 f x) →
        (∀ x ∈ nk.map '' (univ ×ˢ Icc (-1 : ℝ) 1), ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x,
          |(show ℝ from mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 𝓘(ℝ) f x v)| ≤
            L * Real.sqrt (g.inner x v v)) →
        ∀ x ∈ nk.map '' (univ ×ˢ Icc (-1 : ℝ) 1),
          ∀ y ∈ nk.map '' (univ ×ˢ Icc (-1 : ℝ) 1),
            |f x - f y| ≤ D' * L / Real.sqrt (metricScalarAt g p) := by
  refine ⟨D + 2 * A, by linarith, ?_⟩
  intro M _ _ _ g eps p nk f L hL hf hb x hx y hy
  exact abs_sub_le_of_neck_slab_shortcuts nk hD.le hA hL
    (hshort M g eps p nk) (haxial M g eps p nk) hf hb hx hy

end DifferentialGeometry.Geometry.Neck
