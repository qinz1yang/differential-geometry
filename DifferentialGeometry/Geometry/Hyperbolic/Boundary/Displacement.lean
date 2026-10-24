import DifferentialGeometry.Geometry.Hyperbolic.Hyperboloid.AsymptoticRays
import DifferentialGeometry.Geometry.Hyperbolic.Hyperboloid.Boundary
import DifferentialGeometry.Geometry.Hyperbolic.Hyperboloid.GeodesicBoundary
import DifferentialGeometry.Geometry.Hyperbolic.Hyperboloid.KleinCompactification
import DifferentialGeometry.Geometry.Hyperbolic.Hyperboloid.KleinConvergence
import DifferentialGeometry.Geometry.Hyperbolic.Hyperboloid.KleinGeodesic

set_option autoImplicit false
noncomputable section

open scoped Topology

namespace DifferentialGeometry.Geometry.Hyperbolic

open DifferentialGeometry.Hyperboloid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem boundaryHomeomorph_eq_self_of_tendsto_kleinHomeomorph_of_dist_bounded
    {α : Type*} {l : Filter α} [l.NeBot]
    (f : Hyperboloid E ≃ᵢ Hyperboloid E) {x : α → Hyperboloid E}
    {ξ : Metric.sphere (0 : E) 1} {C : ℝ}
    (hx : Filter.Tendsto (fun i => (kleinHomeomorph (x i) : E)) l (𝓝 (ξ : E)))
    (hdisp : ∀ᶠ i in l, dist (x i) (f (x i)) ≤ C) :
    boundaryHomeomorph f ξ = ξ := by
  apply Subtype.ext
  exact tendsto_nhds_unique (tendsto_kleinHomeomorph_isometry f hx)
    (tendsto_kleinHomeomorph_of_dist_bounded hdisp hx)

theorem boundaryMap_eq_self_iff_bounded_displacement
    (f : Hyperboloid E ≃ᵢ Hyperboloid E) (ξ : Metric.sphere (0 : E) 1) :
    boundaryHomeomorph f ξ = ξ ↔
      ∃ C : ℝ, ∃ x : ℕ → Hyperboloid E,
        Filter.Tendsto (fun n => (kleinHomeomorph (x n) : E)) Filter.atTop (𝓝 (ξ : E)) ∧
        ∀ n, dist (x n) (f (x n)) ≤ C := by
  constructor
  · intro hξ
    have hξne : (ξ : E) ≠ 0 := by
      intro hzero
      have hnorm : ‖(ξ : E)‖ = 1 := by
        simpa only [Metric.mem_sphere, dist_zero_right] using ξ.property
      rw [hzero, norm_zero] at hnorm
      exact zero_ne_one hnorm
    let η : Metric.sphere (0 : E) 1 := ⟨-(ξ : E), by simp⟩
    have hη : η ≠ ξ := by
      intro h
      apply hξne
      have h' : (-(ξ : E)) = (ξ : E) := congrArg (fun z : Metric.sphere (0 : E) 1 => (z : E)) h
      have h2 : (2 : ℝ) • (ξ : E) = 0 := by
        rw [two_smul]
        exact add_eq_zero_iff_eq_neg.mpr h'.symm
      rcases smul_eq_zero.mp h2 with hzero | hzero
      · norm_num at hzero
      · exact hzero
    obtain ⟨x, v, hv, ho, _, hplus, _⟩ :=
      exists_geodesicLine_with_endpoints η ξ hη
    let y : Hyperboloid E := f x
    let w : ℝ × E := lorentzExtension f v
    have hw : lorentzForm E w w = 1 := by
      rw [(lorentzExtension f).map_app]
      exact hv
    have how : lorentzForm E (y.time, y.space) w = 0 := by
      rw [show (y.time, y.space) = lorentzExtension f (x.time, x.space) from
        (lorentzExtension_apply f x).symm]
      rw [(lorentzExtension f).map_app]
      exact ho
    let xseq : ℕ → Hyperboloid E := fun n => geodesicLine x v hv ho (n : ℝ)
    let yseq : ℕ → Hyperboloid E := fun n => geodesicLine y w hw how (n : ℝ)
    have hxseq : Filter.Tendsto (fun n => (kleinHomeomorph (xseq n) : E)) Filter.atTop
        (𝓝 (ξ : E)) := by
      simpa only [xseq, hplus, Function.comp_def] using
        (tendsto_kleinHomeomorph_geodesicLine_atTop x v hv ho).comp
          tendsto_natCast_atTop_atTop
    have hyseq : Filter.Tendsto (fun n => (kleinHomeomorph (yseq n) : E)) Filter.atTop
        (𝓝 ((y.time + w.1)⁻¹ • (y.space + w.2))) := by
      simpa only [yseq, Function.comp_def] using
        (tendsto_kleinHomeomorph_geodesicLine_atTop y w hw how).comp
          tendsto_natCast_atTop_atTop
    have hyseq' : Filter.Tendsto (fun n => (kleinHomeomorph (yseq n) : E)) Filter.atTop
        (𝓝 (ξ : E)) := by
      have h := tendsto_kleinHomeomorph_isometry f hxseq
      rw [hξ] at h
      simpa only [xseq, yseq, isometryEquiv_geodesicLine] using h
    have hge : (x.time + v.1)⁻¹ • (x.space + v.2) =
        (y.time + w.1)⁻¹ • (y.space + w.2) := by
      rw [hplus, tendsto_nhds_unique hyseq hyseq']
    refine ⟨dist x y, xseq, hxseq, fun n => ?_⟩
    have hdisp := dist_geodesicLine_le_of_common_future_endpoint
      x y v w hv ho hw how hge (Nat.cast_nonneg n)
    simpa only [xseq, yseq, isometryEquiv_geodesicLine] using hdisp
  · rintro ⟨C, x, hx, hdisp⟩
    exact boundaryHomeomorph_eq_self_of_tendsto_kleinHomeomorph_of_dist_bounded f hx
      (Filter.Eventually.of_forall hdisp)

end DifferentialGeometry.Geometry.Hyperbolic
