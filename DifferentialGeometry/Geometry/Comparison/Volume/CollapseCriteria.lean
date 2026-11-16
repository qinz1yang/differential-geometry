module

public import DifferentialGeometry.Geometry.Comparison.Volume.FirstCrossingScale

@[expose] public section

noncomputable section

open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Collapse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

theorem ofReal_two_mul_firstVolumeScale_lt_of_collapsed (g : SmoothRiemannianMetric I M)
    (p : M) {n δ : ℝ} (hn : 1 ≤ n) (hδn : δ * (16 * n ^ 4) ≤ 1)
    (hcol : Riemannian.volumeCollapsedAtCurvatureScale g δ p) :
    ENNReal.ofReal (2 * n * firstVolumeScale g p n⁻¹) < curvatureRadius g p := by
  by_cases htop : curvatureRadius g p = ⊤
  · rw [htop]
    exact ENNReal.ofReal_lt_top
  have hnpos : 0 < n := zero_lt_one.trans_le hn
  set R := (curvatureRadius g p).toReal with hRdef
  have hRpos : 0 < R := ENNReal.toReal_pos (Riemannian.curvatureRadius_pos g p).ne' htop
  have hReq : curvatureRadius g p = ENNReal.ofReal R := (ENNReal.ofReal_toReal htop).symm
  have hvolR := hcol R hRpos hReq
  set s := 2 * R / (5 * n) with hsdef
  have hs : 0 < s := by positivity
  have hsR : s ≤ R := by
    rw [hsdef, div_le_iff₀ (by positivity)]
    nlinarith
  have hn4 : 0 < n ^ 4 := by positivity
  have hkey : δ * R ^ 3 ≤ n⁻¹ * s ^ 3 := by
    have hs3 : n⁻¹ * s ^ 3 = 8 / 125 * R ^ 3 * (n ^ 4)⁻¹ := by
      rw [hsdef]
      field_simp
      ring
    have hδ' : δ * n ^ 4 ≤ 1 / 16 := by linarith
    rw [hs3]
    calc δ * R ^ 3 = (δ * n ^ 4) * R ^ 3 * (n ^ 4)⁻¹ := by field_simp
      _ ≤ 1 / 16 * R ^ 3 * (n ^ 4)⁻¹ := by gcongr
      _ ≤ 8 / 125 * R ^ 3 * (n ^ 4)⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
          (by positivity)
  have hvol_s : (ballVolume g p s).toReal ≤ n⁻¹ * s ^ 3 := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((ballVolume_monotone g p hsR).trans hvolR)
    rw [ENNReal.toReal_ofReal'] at h1
    exact h1.trans (max_le hkey (by positivity))
  have hle : firstVolumeScale g p n⁻¹ ≤ s := csInf_le ⟨0, fun _ hr => hr.1.le⟩ ⟨hs, hvol_s⟩
  rw [hReq]
  apply (ENNReal.ofReal_lt_ofReal_iff hRpos).mpr
  have h2s : 2 * n * s = 4 / 5 * R := by
    rw [hsdef]
    field_simp
    ring
  nlinarith

end DifferentialGeometry.Geometry.Collapse
