module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornStructure
public import DifferentialGeometry.Analysis.Real.SqrtBounds
public import DifferentialGeometry.Analysis.Pinching.Admissible

@[expose] public section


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

attribute [local instance] RealizedFiniteHorn.metricSpace RealizedFiniteHorn.charted
  RealizedFiniteHorn.smooth RealizedFiniteHorn.sigmaCompact

def BoundedAtDistanceShell (kappa sigma : ℝ) (Phi : ℝ → ℝ) : Prop :=
  ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
    ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, BoundedAtDistance X

theorem finite_horn_construction_of_boundedAtDistanceShell {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : BoundedAtDistanceShell.{u} kappa sigma Phi) :
    ∃ alphaMax collarMin : ℝ, 0 < alphaMax ∧ alphaMax < 1 / 11 ∧ 0 < collarMin ∧
      ∀ alpha : ℝ, 0 < alpha → alpha ≤ alphaMax → ∀ collar : ℝ, collarMin ≤ collar →
        ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
            FiniteControlledRadius X → ∃ H : RealizedFiniteHorn X.toFlowSequence,
              H.horn.neckPrecision = alpha ∧ collar ≤ H.horn.collarDepth := by
  obtain ⟨e₀, he₀, hb⟩ := h
  refine ⟨1 / 20, 1, by norm_num, by norm_num, by norm_num, ?_⟩
  intro alpha ha halp collar hcollar
  exact ⟨e₀, he₀, fun eps heps hle X hrad =>
    False.elim (finiteControlledRadius_false_of_boundedAtDistance X (hb eps heps hle X) hrad)⟩

variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W] [SigmaCompactSpace W]

def _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.SubendRadialNesting (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W) (H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g)
    (d : ℕ → ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → e < 1 / 10 → ∀ᶠ i in Filter.atTop, ∃ j : ℕ,
    {x : W | dist (x : UniformSpace.Completion W) H.endpoint < (1 + e / 2) * d i} ⊆ H.subend j ∧
    H.subend j ⊆ {x : W | dist (x : UniformSpace.Completion W) H.endpoint < (1 + e) * d i}

def _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.HornRadialOuterPosition (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W) (H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g)
    (ray : Geometry.EndRay H.endpoint) (d : ℕ → ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → e < 1 / 10 → ∀ᶠ i in Filter.atTop,
    ∀ x : W, (1 + e) * d i < dist (x : UniformSpace.Completion W) H.endpoint →
      (1 / 2 : ℝ) < (neckTube g H ray d i).height x

omit [SigmaCompactSpace W] in
theorem _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.subendRadialNesting_of_neckEndScale {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W}
    (H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g) (ray : Geometry.EndRay H.endpoint) (d : ℕ → ℝ)
    (hscale : NeckEndScale g H ray d) : SubendRadialNesting g H d :=
  And.right (neckEndScaleWindow_of_neckEndScale g H ray d hscale)

theorem _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.hornRadialPosition_iff_hornRadialOuterPosition {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W}
    (H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g) (ray : Geometry.EndRay H.endpoint) (d : ℕ → ℝ)
    (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length)
    (hzero : Filter.Tendsto d Filter.atTop (nhds 0))
    (hlarge : Filter.Tendsto (fun i => metricScalarAt g (ray.point (d i)) * d i ^ 2)
      Filter.atTop Filter.atTop) :
    HornRadialPosition g H ray d ↔ HornRadialOuterPosition g H ray d := by
  classical
  constructor
  · intro h e he he10
    filter_upwards [h e he he10] with i hi
    exact hi.2
  · intro h e he he10
    filter_upwards [endChart_height_lt_half_of_dist_lt H ray d hd hzero hlarge e he he10,
      eventually_mem_tail g H ray d hd hzero, h e he he10] with i htip hgood houter
    refine ⟨?_, ?_⟩
    · intro x hx
      have htube : neckTube g H ray d i = (endChart g H (ray.point (d i)) hgood).cross.tube := by
        rw [neckTube, dite_eq_left hgood]
      rw [htube]
      exact htip (endChart g H (ray.point (d i)) hgood) x hx
    · intro x hx
      exact houter x hx

omit [SigmaCompactSpace W] in
theorem _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.hornRadialOuterPosition_of_subendRadialNesting {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W}
    (H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g) (ray : Geometry.EndRay H.endpoint) (d : ℕ → ℝ)
    (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length)
    (hzero : Filter.Tendsto d Filter.atTop (nhds 0))
    (hlarge : Filter.Tendsto (fun i => metricScalarAt g (ray.point (d i)) * d i ^ 2)
      Filter.atTop Filter.atTop)
    (hnest : SubendRadialNesting g H d) : HornRadialOuterPosition g H ray d := by
  classical
  intro e he he10
  filter_upwards [hnest e he he10, eventually_mem_tail g H ray d hd hzero,
    hlarge.eventually_ge_atTop (max 1 ((2 * DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.transverseShortcutConstant W / e) ^ 2 + 1))]
    with i hnest_i hgood hbig
  obtain ⟨j1, hsub1, hsup1⟩ := hnest_i
  set E := endChart g H (ray.point (d i)) hgood with hE
  have htube : neckTube g H ray d i = E.cross.tube := by rw [neckTube, dite_eq_left hgood]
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
  have hcenter_ball : ∀ q : Sphere 2,
      dist (E.F (q, 0) : UniformSpace.Completion W) H.endpoint < (1 + e / 2) * d i := by
    intro q
    have hdiam := endChart_section_diameter_le g H (ray.point (d i)) hgood (E.F (q, 0))
      (by
        rw [← DifferentialGeometry.Geometry.Comparison.Ends.GlobalNeckTube.range_sectionMap E.cross.tube (1 / 2),
          show (fun r : Sphere 2 => E.cross.tube.map (r, 1 / 2)) =
            (fun r : Sphere 2 => E.F (r, 0)) from funext E.cross.center_eq]
        exact ⟨q, rfl⟩)
    have hle : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.transverseShortcutConstant W /
        Real.sqrt (metricScalarAt g (ray.point (d i))) < d i * (e / 2) :=
      div_sqrt_lt_mul_of_div_sqrt_mul_sq_lt hs_pos hdpos hspread
    have hlt : dist (ray.point (d i)) (E.F (q, 0)) < (e / 2) * d i := by
      rw [mul_comm (e / 2) (d i)]
      exact lt_of_le_of_lt hdiam hle
    calc dist (E.F (q, 0) : UniformSpace.Completion W) H.endpoint
        ≤ dist (E.F (q, 0) : UniformSpace.Completion W)
            (ray.point (d i) : UniformSpace.Completion W) +
          dist (ray.point (d i) : UniformSpace.Completion W) H.endpoint := dist_triangle _ _ _
      _ = dist (ray.point (d i)) (E.F (q, 0)) + d i := by
            rw [UniformSpace.Completion.dist_eq, dist_comm (E.F (q, 0)) (ray.point (d i)),
              ray.radial (d i) (hd i)]
      _ < (e / 2) * d i + d i := by linarith
      _ = (1 + e / 2) * d i := by ring
  have hcenter_sub1 : ∀ q : Sphere 2, E.F (q, 0) ∈ H.subend j1 :=
    fun q => hsub1 (hcenter_ball q)
  intro x hx
  have hout : x ∉ H.subend j1 := by
    intro hmem
    have h' : dist (x : UniformSpace.Completion W) H.endpoint < (1 + e) * d i := hsup1 hmem
    linarith
  have houter := DifferentialGeometry.Geometry.Comparison.Ends.GlobalNeckCrossSection.outer_side_of_center_in_subend g H E.cross j1
    hcenter_sub1 x hout
  rwa [htube]

theorem _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.hornRadialPosition_of_subendRadialNesting {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W}
    (H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g) (ray : Geometry.EndRay H.endpoint) (d : ℕ → ℝ)
    (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length)
    (hzero : Filter.Tendsto d Filter.atTop (nhds 0))
    (hlarge : Filter.Tendsto (fun i => metricScalarAt g (ray.point (d i)) * d i ^ 2)
      Filter.atTop Filter.atTop)
    (hnest : SubendRadialNesting g H d) : HornRadialPosition g H ray d :=
  (hornRadialPosition_iff_hornRadialOuterPosition H ray d hd hzero hlarge).mpr
    (hornRadialOuterPosition_of_subendRadialNesting H ray d hd hzero hlarge hnest)

theorem _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.finite_horn_barriers_of_subendRadialNesting {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W}
    (H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g) (ray : Geometry.EndRay H.endpoint) (d : ℕ → ℝ)
    (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length)
    (hzero : Filter.Tendsto d Filter.atTop (nhds 0))
    (hlarge : Filter.Tendsto (fun i => metricScalarAt g (ray.point (d i)) * d i ^ 2)
      Filter.atTop Filter.atTop)
    (hnest : SubendRadialNesting g H d) : Nonempty (DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.HornBarriers H ray d) :=
  finite_horn_barriers_of_hornRadialPosition H ray d hd hzero
    (hornRadialPosition_of_subendRadialNesting H ray d hd hzero hlarge hnest)

theorem _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.finite_horn_barriers_of_hornRadialOuterPosition {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W}
    (H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g) (ray : Geometry.EndRay H.endpoint) (d : ℕ → ℝ)
    (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length)
    (hzero : Filter.Tendsto d Filter.atTop (nhds 0))
    (hlarge : Filter.Tendsto (fun i => metricScalarAt g (ray.point (d i)) * d i ^ 2)
      Filter.atTop Filter.atTop)
    (hout : HornRadialOuterPosition g H ray d) : Nonempty (DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.HornBarriers H ray d) :=
  finite_horn_barriers_of_hornRadialPosition H ray d hd hzero
    ((hornRadialPosition_iff_hornRadialOuterPosition H ray d hd hzero hlarge).mpr hout)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
