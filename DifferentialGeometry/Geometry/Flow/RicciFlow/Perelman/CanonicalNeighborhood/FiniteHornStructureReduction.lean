module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.DistanceCurvatureEscape
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornBarriersMinimalFrontier

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Analysis.Real
open DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.Manifold ContDiff ENNReal

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  RealizedFiniteHorn.metricSpace RealizedFiniteHorn.charted RealizedFiniteHorn.smooth
  RealizedFiniteHorn.sigmaCompact

theorem not_nonempty_finiteControlledRadius_of_boundedAtDistanceShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} (h : BoundedAtDistanceShell.{u} kappa sigma Phi) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ¬ Nonempty (FiniteControlledRadius X) := by
  obtain ⟨e, he, hb⟩ := h
  exact ⟨e, he, fun eps hp hle X =>
    not_nonempty_finiteControlledRadius_of_boundedAtDistance X (hb eps hp hle X)⟩

theorem finite_horn_construction_of_realizedDistanceCurvatureEscapeShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : ∃ alphaMax collarMin : ℝ, 0 < alphaMax ∧ alphaMax < 1 / 11 ∧ 0 < collarMin ∧
      ∀ alpha : ℝ, 0 < alpha → alpha ≤ alphaMax → ∀ collar : ℝ, collarMin ≤ collar →
        ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
            RealizedDistanceCurvatureEscape X → ∃ H : RealizedFiniteHorn X.toFlowSequence,
              H.horn.neckPrecision = alpha ∧ collar ≤ H.horn.collarDepth) :
    ∃ alphaMax collarMin : ℝ, 0 < alphaMax ∧ alphaMax < 1 / 11 ∧ 0 < collarMin ∧
      ∀ alpha : ℝ, 0 < alpha → alpha ≤ alphaMax → ∀ collar : ℝ, collarMin ≤ collar →
        ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
            FiniteControlledRadius X → ∃ H : RealizedFiniteHorn X.toFlowSequence,
              H.horn.neckPrecision = alpha ∧ collar ≤ H.horn.collarDepth := by
  obtain ⟨a, c, ha, ha', hc, hmain⟩ := h
  refine ⟨a, c, ha, ha', hc, fun alpha halpha hle collar hcol => ?_⟩
  obtain ⟨e, he, hstep⟩ := hmain alpha halpha hle collar hcol
  exact ⟨e, he, fun eps hp hlep X hX =>
    hstep eps hp hlep X (realizedDistanceCurvatureEscape_of_finiteControlledRadius hX)⟩

theorem finite_horn_construction_iff_realizedDistanceCurvatureEscapeShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} :
    (∃ alphaMax collarMin : ℝ, 0 < alphaMax ∧ alphaMax < 1 / 11 ∧ 0 < collarMin ∧
      ∀ alpha : ℝ, 0 < alpha → alpha ≤ alphaMax → ∀ collar : ℝ, collarMin ≤ collar →
        ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
            RealizedDistanceCurvatureEscape X → ∃ H : RealizedFiniteHorn X.toFlowSequence,
              H.horn.neckPrecision = alpha ∧ collar ≤ H.horn.collarDepth) ↔
    (∃ alphaMax collarMin : ℝ, 0 < alphaMax ∧ alphaMax < 1 / 11 ∧ 0 < collarMin ∧
      ∀ alpha : ℝ, 0 < alpha → alpha ≤ alphaMax → ∀ collar : ℝ, collarMin ≤ collar →
        ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
            FiniteControlledRadius X → ∃ H : RealizedFiniteHorn X.toFlowSequence,
              H.horn.neckPrecision = alpha ∧ collar ≤ H.horn.collarDepth) := by
  constructor
  · rintro ⟨a, c, ha, ha', hc, hmain⟩
    exact ⟨a, c, ha, ha', hc, fun alpha halpha hle collar hcol =>
      (hmain alpha halpha hle collar hcol).imp fun e he =>
        ⟨he.1, fun eps hp hlep X hX =>
          he.2 eps hp hlep X (realizedDistanceCurvatureEscape_of_finiteControlledRadius hX)⟩⟩
  · rintro ⟨a, c, ha, ha', hc, hmain⟩
    refine ⟨a, c, ha, ha', hc, fun alpha halpha hle collar hcol => ?_⟩
    obtain ⟨e, he, hstep⟩ := hmain alpha halpha hle collar hcol
    refine ⟨e, he, fun eps hp hlep X hX => ?_⟩
    obtain ⟨F⟩ :=
      (nonempty_finiteControlledRadius_iff_realizedDistanceCurvatureEscape X).mpr hX
    exact hstep eps hp hlep X F

def NoSubsequenceCurvatureEscapeShell (kappa sigma : ℝ) (Phi : ℝ → ℝ) : Prop :=
  ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
    ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ¬ SubsequenceCurvatureEscape X

theorem subsequenceCurvatureEscape_of_finiteControlledRadius
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} {X : NormalizedSequence.{u} eps kappa sigma Phi}
    (h : FiniteControlledRadius X) : SubsequenceCurvatureEscape X :=
  (subsequenceCurvatureEscape_iff_not_boundedAtDistance_of_curvatureBoundedWithin X
    (half_pos h.radius_pos)
    (h.inner_bound (h.radius / 2) (half_pos h.radius_pos)
      (by linarith [h.radius_pos]))).mpr
    (not_boundedAtDistance_of_distanceCurvatureEscape X
      (distanceCurvatureEscape_of_finiteControlledRadius h))

theorem noSubsequenceCurvatureEscapeShell_of_boundedAtDistanceShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} (h : BoundedAtDistanceShell.{u} kappa sigma Phi) :
    NoSubsequenceCurvatureEscapeShell.{u} kappa sigma Phi := by
  obtain ⟨e, he, hb⟩ := h
  exact ⟨e, he, fun eps hp hle X hs =>
    not_boundedAtDistance_of_subsequenceCurvatureEscape hs (hb eps hp hle X)⟩

theorem boundedAtDistanceShell_of_noSubsequenceCurvatureEscapeShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hsmall : ∃ epsStar r : ℝ, 0 < epsStar ∧ 0 < r ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
        ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, CurvatureBoundedWithin X r)
    (h : NoSubsequenceCurvatureEscapeShell.{u} kappa sigma Phi) :
    BoundedAtDistanceShell.{u} kappa sigma Phi := by
  obtain ⟨e₁, r, he₁, hr, hs⟩ := hsmall
  obtain ⟨e₂, he₂, hn⟩ := h
  refine ⟨min e₁ e₂, lt_min he₁ he₂, fun eps hp hle X => ?_⟩
  by_contra hf
  exact hn eps hp (le_trans hle (min_le_right e₁ e₂)) X
    ((subsequenceCurvatureEscape_iff_not_boundedAtDistance_of_curvatureBoundedWithin X hr
      (hs eps hp (le_trans hle (min_le_left e₁ e₂)) X)).mpr hf)

theorem noSubsequenceCurvatureEscapeShell_iff_boundedAtDistanceShell_of_smallScale
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hsmall : ∃ epsStar r : ℝ, 0 < epsStar ∧ 0 < r ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
        ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, CurvatureBoundedWithin X r) :
    NoSubsequenceCurvatureEscapeShell.{u} kappa sigma Phi ↔
      BoundedAtDistanceShell.{u} kappa sigma Phi :=
  ⟨boundedAtDistanceShell_of_noSubsequenceCurvatureEscapeShell hsmall,
    noSubsequenceCurvatureEscapeShell_of_boundedAtDistanceShell⟩

variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W] [SigmaCompactSpace W]

def _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.EndChartSectionSubendCapture (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W) (H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g)
    (ray : Geometry.EndRay H.endpoint) (d : ℕ → ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → e < 1 / 10 → ∀ᶠ i in Filter.atTop, ∃ j : ℕ,
    H.subend j ⊆ {x : W | dist (x : UniformSpace.Completion W) H.endpoint < (1 + e) * d i} ∧
    ∀ (hx : ray.point (d i) ∈ H.subend (tailIndex g H)) (p : Sphere 2),
      (endChart g H (ray.point (d i)) hx).F (p, 0) ∈ H.subend j

omit [SigmaCompactSpace W] in
theorem _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.hornRadialExitPositionAtEndChart_of_endChartSectionSubendCapture
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W} (H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g) (ray : Geometry.EndRay H.endpoint)
    (d : ℕ → ℝ) (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length)
    (h : EndChartSectionSubendCapture g H ray d) :
    HornRadialExitPositionAtEndChart g H ray d := by
  intro e he he10
  filter_upwards [h (e / 2) (by linarith) (by linarith)] with i hi
  intro hx x hxfar
  obtain ⟨j, hjball, hjsec⟩ := hi
  by_contra hcon
  have hmem : x ∈ H.subend j := by
    by_contra hnot
    exact absurd (DifferentialGeometry.Geometry.Comparison.Ends.GlobalNeckCrossSection.outer_side_of_center_in_subend g H
      (endChart g H (ray.point (d i)) hx).cross j (hjsec hx) x hnot) hcon
  have hlt : dist (x : UniformSpace.Completion W) H.endpoint < (1 + e / 2) * d i := hjball hmem
  have hmul : (1 + e / 2) * d i < (1 + e) * d i :=
    mul_lt_mul_of_pos_right (by linarith) (hd i).1
  linarith

theorem _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.finite_horn_barriers_of_endChartSectionSubendCapture
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W} (H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g)
    (ray : Geometry.EndRay H.endpoint) (d : ℕ → ℝ) (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length)
    (hzero : Filter.Tendsto d Filter.atTop (nhds 0))
    (hlarge : Filter.Tendsto (fun i => metricScalarAt g (ray.point (d i)) * d i ^ 2)
      Filter.atTop Filter.atTop)
    (h : EndChartSectionSubendCapture g H ray d) : Nonempty (DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.HornBarriers H ray d) :=
  finite_horn_barriers_of_hornRadialExitPositionAtEndChart H ray d hd hzero hlarge
    (hornRadialExitPositionAtEndChart_of_endChartSectionSubendCapture H ray d hd h)

theorem _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.not_endChartTipSide_le_transverseScale {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W}
    (H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g) (ray : Geometry.EndRay H.endpoint) (d : ℕ → ℝ)
    (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length)
    (hzero : Filter.Tendsto d Filter.atTop (nhds 0))
    (hlarge : Filter.Tendsto (fun i => metricScalarAt g (ray.point (d i)) * d i ^ 2)
      Filter.atTop Filter.atTop) :
    ¬ (∀ᶠ i in Filter.atTop, ∀ (E : EndChart g H (ray.point (d i))), ∀ x : W,
        E.cross.tube.height x ≤ 1 / 2 →
          dist x (ray.point (d i)) ≤
            DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.transverseShortcutConstant W / Real.sqrt (metricScalarAt g (ray.point (d i)))) := by
  intro hcont
  obtain ⟨i, ⟨⟨⟨hpair, hbound⟩, hbig⟩, hgood⟩⟩ :=
    ((((endChart_tipSide_pair_height_and_dist H ray d hd hzero hlarge (3 / 4)
        (by norm_num) (by norm_num)).and hcont).and
      (hlarge.eventually_ge_atTop (max 1 ((DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.transverseShortcutConstant W / (3 / 4)) ^ 2 + 1)))).and
      (eventually_mem_tail g H ray d hd hzero)).exists
  obtain ⟨hxle, _hyeq, hdist⟩ := hpair (endChart g H (ray.point (d i)) hgood)
  have hle := hbound (endChart g H (ray.point (d i)) hgood)
    (ray.point ((1 - 3 / 4) * d i)) hxle
  have hdpos : 0 < d i := (hd i).1
  have hs_pos : 0 < metricScalarAt g (ray.point (d i)) := by
    have hone : 1 ≤ metricScalarAt g (ray.point (d i)) * d i ^ 2 :=
      le_trans (le_max_left _ _) hbig
    nlinarith [hone, sq_nonneg (d i), sq_pos_of_pos hdpos]
  have hchain : (3 / 4) * d i ≤
      DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.transverseShortcutConstant W / Real.sqrt (metricScalarAt g (ray.point (d i))) :=
    le_trans hdist hle
  have hmul : (3 / 4) * (d i * Real.sqrt (metricScalarAt g (ray.point (d i)))) ≤
      DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.transverseShortcutConstant W := by
    have h := (le_div_iff₀ (Real.sqrt_pos.mpr hs_pos)).mp hchain
    nlinarith [h]
  have hroot : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.transverseShortcutConstant W / (3 / 4) <
      Real.sqrt (metricScalarAt g (ray.point (d i))) * d i := by
    have hsqrt : Real.sqrt (metricScalarAt g (ray.point (d i)) * d i ^ 2) =
        Real.sqrt (metricScalarAt g (ray.point (d i))) * d i := by
      rw [Real.sqrt_mul hs_pos.le, Real.sqrt_sq hdpos.le]
    rw [← hsqrt, Real.lt_sqrt (div_nonneg (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.transverseShortcutConstant_pos W).le (by norm_num))]
    have hsq : (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.transverseShortcutConstant W / (3 / 4)) ^ 2 + 1 ≤
        metricScalarAt g (ray.point (d i)) * d i ^ 2 := le_trans (le_max_right _ _) hbig
    linarith
  have hgt : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.transverseShortcutConstant W <
      (3 / 4) * (d i * Real.sqrt (metricScalarAt g (ray.point (d i)))) := by
    have h := mul_lt_mul_of_pos_left hroot (by norm_num : (0 : ℝ) < 3 / 4)
    calc DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.transverseShortcutConstant W = (3 / 4) * (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.transverseShortcutConstant W / (3 / 4)) := by
          field_simp
      _ < (3 / 4) * (Real.sqrt (metricScalarAt g (ray.point (d i))) * d i) := h
      _ = (3 / 4) * (d i * Real.sqrt (metricScalarAt g (ray.point (d i)))) := by ring
  linarith

omit [SigmaCompactSpace W] in
theorem _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.endChartSectionSubendCapture_of_subendRadialNesting
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W} (H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g) (ray : Geometry.EndRay H.endpoint)
    (d : ℕ → ℝ) (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length)
    (hlarge : Filter.Tendsto (fun i => metricScalarAt g (ray.point (d i)) * d i ^ 2)
      Filter.atTop Filter.atTop)
    (hnest : SubendRadialNesting g H d) : EndChartSectionSubendCapture g H ray d := by
  intro e he he10
  filter_upwards [hnest (e / 2) (by linarith) (by linarith),
    hlarge.eventually_ge_atTop (max 1 ((4 * DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.transverseShortcutConstant W / e) ^ 2 + 1))]
    with i hnest_i hbig
  obtain ⟨j, hjsub, hjout⟩ := hnest_i
  have hdpos : 0 < d i := (hd i).1
  have hsmul : 1 ≤ metricScalarAt g (ray.point (d i)) * d i ^ 2 :=
    le_trans (le_max_left _ _) hbig
  have hspos : 0 < metricScalarAt g (ray.point (d i)) := by
    nlinarith [hsmul, sq_nonneg (d i), sq_pos_of_pos hdpos]
  have hspread : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.transverseShortcutConstant W /
      Real.sqrt (metricScalarAt g (ray.point (d i)) * d i ^ 2) < e / 4 := by
    have hT : 0 < DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.transverseShortcutConstant W := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.transverseShortcutConstant_pos W
    have hpos : 0 < 4 * DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.transverseShortcutConstant W / e := div_pos (by linarith) he
    have hlt : 4 * DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.transverseShortcutConstant W / e <
        Real.sqrt (metricScalarAt g (ray.point (d i)) * d i ^ 2) := by
      rw [Real.lt_sqrt hpos.le]
      have h2 : (4 * DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.transverseShortcutConstant W / e) ^ 2 + 1 ≤
          metricScalarAt g (ray.point (d i)) * d i ^ 2 := le_trans (le_max_right _ _) hbig
      linarith
    have hdiv := div_lt_div_of_pos_left hT hpos hlt
    have heq : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.transverseShortcutConstant W / (4 * DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.transverseShortcutConstant W / e) = e / 4 := by
      field_simp
    rwa [heq] at hdiv
  have hdiam : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.transverseShortcutConstant W /
      Real.sqrt (metricScalarAt g (ray.point (d i))) < d i * (e / 4) :=
    div_sqrt_lt_mul_of_div_sqrt_mul_sq_lt hspos hdpos hspread
  have hjout' : ∀ x : W, x ∈ H.subend j →
      dist (x : UniformSpace.Completion W) H.endpoint < (1 + e / 2) * d i := hjout
  refine ⟨j, fun x hx => ?_, fun hx p => ?_⟩
  · exact lt_of_lt_of_le (hjout' x hx) (mul_le_mul_of_nonneg_right (by linarith) hdpos.le)
  · refine hjsub ?_
    set E := endChart g H (ray.point (d i)) hx with hE
    have hsec : E.F (p, 0) ∈ E.cross.tube.sectionSet (1 / 2) := by
      rw [← DifferentialGeometry.Geometry.Comparison.Ends.GlobalNeckTube.range_sectionMap E.cross.tube (1 / 2)]
      exact ⟨p, E.cross.center_eq p⟩
    have hbound := EndChart.section_diameter_le E _ hsec
    have htri := dist_triangle ((E.F (p, 0)) : UniformSpace.Completion W)
      ((ray.point (d i)) : UniformSpace.Completion W) H.endpoint
    rw [UniformSpace.Completion.dist_eq, dist_comm (E.F (p, 0)) (ray.point (d i)),
      ray.radial (d i) (hd i)] at htri
    have hspread' : dist (ray.point (d i)) (E.F (p, 0)) < d i * (e / 4) :=
      lt_of_le_of_lt hbound hdiam
    have hrew : d i * (e / 4) + d i = (1 + e / 2 / 2) * d i := by ring
    have hgoal : dist ((E.F (p, 0) : UniformSpace.Completion W)) H.endpoint <
        (1 + e / 2 / 2) * d i := by
      rw [← hrew]
      linarith
    exact hgoal

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
