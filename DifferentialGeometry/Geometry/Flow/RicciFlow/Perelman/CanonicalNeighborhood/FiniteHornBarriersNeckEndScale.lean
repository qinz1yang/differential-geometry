module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornStructure
public import DifferentialGeometry.Analysis.Real.SqrtBounds

public section


set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Analysis.Real
open DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.Manifold ContDiff ENNReal

universe u

attribute [local instance] DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.ambientMetric
attribute [local instance] DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.EndAngles.metric

variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W] [SigmaCompactSpace W]

omit [SigmaCompactSpace W] in
theorem _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.not_unrestricted_neckEndScale {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W} (H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g)
    (ray : Geometry.EndRay H.endpoint) (d : ℕ → ℝ) (hd : ∀ i, 0 < d i)
    (hzero : Filter.Tendsto d Filter.atTop (nhds 0)) :
    ¬ (∀ a b : ℝ, -1 < a → a < b → b < 1 / 10 → ∀ᶠ i in Filter.atTop, ∃ j : ℕ,
      {x : W | dist (x : UniformSpace.Completion W) H.endpoint < (1 - a) * d i} ⊆ H.subend j ∧
      H.subend j ⊆ {x : W | dist (x : UniformSpace.Completion W) H.endpoint < (1 + b) * d i} ∧
      (∀ x ∈ H.subend j, (neckTube g H ray d i).height x < 1 / 2)) := by
  intro hscale
  have hspec : ∀ᶠ i in Filter.atTop, ∃ j : ℕ,
      {x : W | dist (x : UniformSpace.Completion W) H.endpoint < (1 - (-0.9)) * d i} ⊆
        H.subend j ∧
      H.subend j ⊆ {x : W | dist (x : UniformSpace.Completion W) H.endpoint <
        (1 + 0.05) * d i} ∧
      (∀ x ∈ H.subend j, (neckTube g H ray d i).height x < 1 / 2) :=
    hscale (-0.9) 0.05 (by norm_num) (by norm_num) (by norm_num)
  have hlim : Filter.Tendsto (fun i => 1.2 * d i) Filter.atTop (nhds 0) := by
    simpa using hzero.const_mul (1.2 : ℝ)
  have hsmall : ∀ᶠ i in Filter.atTop, 1.2 * d i < H.axial.length :=
    hlim.eventually (eventually_lt_nhds H.axial.length_pos)
  obtain ⟨i, hsi, hi⟩ := (hspec.and hsmall).exists
  obtain ⟨j, hsub, hsup, _⟩ := hsi
  have hmem : 1.2 * d i ∈ Set.Ioc 0 H.axial.length := ⟨by linarith [hd i], hi.le⟩
  have hrad := H.axial.radial (1.2 * d i) hmem
  have hx1 : dist (H.axial.point (1.2 * d i) : UniformSpace.Completion W) H.endpoint <
      (1 - (-0.9)) * d i := by
    rw [hrad, show (1 - (-0.9)) * d i = 1.9 * d i by norm_num]
    linarith [hd i]
  have hx2 : dist (H.axial.point (1.2 * d i) : UniformSpace.Completion W) H.endpoint <
      (1 + 0.05) * d i := hsup (hsub hx1)
  rw [hrad, show (1 + 0.05) * d i = 1.05 * d i by norm_num] at hx2
  linarith [hd i]

omit [SigmaCompactSpace W] in
theorem _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.hornRadialExitPositionAtEndChart_of_neckEndScaleWindow
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W) (H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g) (ray : Geometry.EndRay H.endpoint)
    (d : ℕ → ℝ) (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length)
    (hlarge : Filter.Tendsto (fun i => metricScalarAt g (ray.point (d i)) * d i ^ 2)
      Filter.atTop Filter.atTop)
    (hscale : NeckEndScaleWindow g H ray d) :
    HornRadialExitPositionAtEndChart g H ray d := by
  intro e he he10
  filter_upwards [hscale.2 e he he10,
    hlarge.eventually_ge_atTop (max 1 ((2 * DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.transverseShortcutConstant W / e) ^ 2 + 1))]
    with i hj hbig
  obtain ⟨j, hsub, hsup⟩ := hj
  intro hx x hxfar
  set E := endChart g H (ray.point (d i)) hx
  have hdpos : 0 < d i := (hd i).1
  have hsmul : 1 ≤ metricScalarAt g (ray.point (d i)) * d i ^ 2 :=
    le_trans (le_max_left _ _) hbig
  have hs_pos : 0 < metricScalarAt g (ray.point (d i)) := by
    nlinarith [hsmul, sq_nonneg (d i), sq_pos_of_pos hdpos]
  have hspread : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.transverseShortcutConstant W /
      Real.sqrt (metricScalarAt g (ray.point (d i)) * d i ^ 2) < e / 2 := by
    refine div_sqrt_lt_half_of_sq_lt_mul (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.transverseShortcutConstant_pos W) he ?_
    have h2 : (2 * DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.transverseShortcutConstant W / e) ^ 2 + 1 ≤
        metricScalarAt g (ray.point (d i)) * d i ^ 2 := le_trans (le_max_right _ _) hbig
    linarith
  have hcenter : ∀ q : Sphere 2, E.F (q, 0) ∈ H.subend j := by
    intro q
    have hle : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.transverseShortcutConstant W /
        Real.sqrt (metricScalarAt g (ray.point (d i))) < d i * (e / 2) :=
      div_sqrt_lt_mul_of_div_sqrt_mul_sq_lt hs_pos hdpos hspread
    have hdiam := endChart_section_diameter_le g H (ray.point (d i)) hx (E.F (q, 0))
      (by
        rw [← DifferentialGeometry.Geometry.Comparison.Ends.GlobalNeckTube.range_sectionMap E.cross.tube (1 / 2),
          show (fun r : Sphere 2 => E.cross.tube.map (r, 1 / 2)) =
            (fun r : Sphere 2 => E.F (r, 0)) from funext E.cross.center_eq]
        exact ⟨q, rfl⟩)
    have hlt : dist (ray.point (d i)) (E.F (q, 0)) < (e / 2) * d i := by
      rw [mul_comm (e / 2) (d i)]
      exact lt_of_le_of_lt hdiam hle
    refine hsub ?_
    calc dist (E.F (q, 0) : UniformSpace.Completion W) H.endpoint
        ≤ dist (E.F (q, 0) : UniformSpace.Completion W)
            (ray.point (d i) : UniformSpace.Completion W) +
          dist (ray.point (d i) : UniformSpace.Completion W) H.endpoint := dist_triangle _ _ _
      _ = dist (ray.point (d i)) (E.F (q, 0)) + d i := by
            rw [UniformSpace.Completion.dist_eq, dist_comm (E.F (q, 0)) (ray.point (d i)),
              ray.radial (d i) (hd i)]
      _ < (e / 2) * d i + d i := by linarith
      _ = (1 + e / 2) * d i := by ring
  have hout : x ∉ H.subend j := fun hmem => absurd (hsup hmem) (not_lt.mpr hxfar.le)
  exact DifferentialGeometry.Geometry.Comparison.Ends.GlobalNeckCrossSection.outer_side_of_center_in_subend g H E.cross j hcenter x hout

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
