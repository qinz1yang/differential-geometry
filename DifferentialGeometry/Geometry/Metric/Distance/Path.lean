import DifferentialGeometry.Geometry.Comparison.Distance.Continuity
import DifferentialGeometry.Geometry.Comparison.DistanceHessianLocal
import DifferentialGeometry.Geometry.Metric.Distance.Basic

set_option autoImplicit false

noncomputable section

open Bundle Set Manifold
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_riemannianEDistOf_lt_of_lt_add [T2Space M] (g : SmoothRiemannianMetric I M)
    {x z : M} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h : riemannianEDistOf (I := I) g x z < ENNReal.ofReal (r₁ + r₂)) :
    ∃ w, riemannianEDistOf (I := I) g x w < ENNReal.ofReal r₁ ∧
      riemannianEDistOf (I := I) g w z < ENNReal.ofReal r₂ := by
  by_cases hxz : riemannianEDistOf (I := I) g x z < ENNReal.ofReal r₁
  · refine ⟨z, hxz, ?_⟩
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr₂
  rw [not_lt] at hxz
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := exists_lt_of_edistOf_lt g h
  set L := metricPathELength (I := I) g γ 0 1 with hL
  have hLtop : L ≠ ⊤ := ne_top_of_lt hlen
  have hLr : L.toReal < r₁ + r₂ := by
    have h' := (ENNReal.toReal_lt_toReal hLtop ENNReal.ofReal_ne_top).mpr hlen
    rwa [ENNReal.toReal_ofReal (by linarith)] at h'
  set m : ℝ := max (L.toReal - r₂) 0 with hm
  have hmr : m < r₁ := max_lt (by linarith) hr₁
  set c : ℝ := (m + r₁) / 2 with hc
  have hc0 : 0 ≤ c := by
    have : 0 ≤ m := le_max_right _ _
    rw [hc]
    linarith
  have hcr₁ : c < r₁ := by
    rw [hc]
    linarith
  have hcL : L.toReal - r₂ < c := by
    have : L.toReal - r₂ ≤ m := le_max_left _ _
    rw [hc]
    linarith
  have hcont : ContinuousOn (fun s => riemannianEDistOf (I := I) g x (γ s)) (Icc 0 1) :=
    (Geometry.Riemannian.continuous_riemannianEDist g x).comp_continuousOn hγ.continuousOn
  have hmem : ENNReal.ofReal c ∈ Icc (riemannianEDistOf (I := I) g x (γ 0))
      (riemannianEDistOf (I := I) g x (γ 1)) := by
    rw [hγ0, hγ1, riemannianEDistOf_self]
    exact ⟨bot_le, (ENNReal.ofReal_le_ofReal hcr₁.le).trans hxz⟩
  obtain ⟨s, hs, hsc⟩ := intermediate_value_Icc zero_le_one hcont hmem
  refine ⟨γ s, ?_, ?_⟩
  · change riemannianEDistOf (I := I) g x (γ s) = _ at hsc
    rw [hsc]
    exact (ENNReal.ofReal_lt_ofReal_iff hr₁).mpr hcr₁
  · have h0 : riemannianEDistOf (I := I) g x (γ s) ≤ metricPathELength (I := I) g γ 0 s := by
      have h' := edistOf_le_metricPathELength g hs.1 (hγ.mono (Icc_subset_Icc le_rfl hs.2))
      rwa [hγ0] at h'
    have h1 : riemannianEDistOf (I := I) g (γ s) z ≤ metricPathELength (I := I) g γ s 1 := by
      have h' := edistOf_le_metricPathELength g hs.2 (hγ.mono (Icc_subset_Icc hs.1 le_rfl))
      rwa [hγ1] at h'
    have hadd : metricPathELength (I := I) g γ 0 s + metricPathELength (I := I) g γ s 1 = L := by
      let _ : RiemannianBundle (fun y : M => TangentSpace I y) := ⟨g.toRiemannianMetric⟩
      exact Manifold.pathELength_add (I := I) (γ := γ) hs.1 hs.2
    have hsum : ENNReal.ofReal c + riemannianEDistOf (I := I) g (γ s) z <
        ENNReal.ofReal c + ENNReal.ofReal r₂ := by
      calc
        _ ≤ metricPathELength (I := I) g γ 0 s + metricPathELength (I := I) g γ s 1 := by
          rw [← hsc]
          exact add_le_add h0 h1
        _ = L := hadd
        _ < ENNReal.ofReal (c + r₂) := by
          rw [← ENNReal.ofReal_toReal hLtop]
          exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
        _ = _ := ENNReal.ofReal_add hc0 hr₂.le
    exact (ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top).mp hsum

end DifferentialGeometry
