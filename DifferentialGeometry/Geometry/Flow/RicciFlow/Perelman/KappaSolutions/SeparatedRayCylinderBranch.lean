module

public import DifferentialGeometry.Geometry.Compactness.TerminalCurvatureTrichotomy
public import DifferentialGeometry.Geometry.Comparison.Toponogov.BoundedCrossAngle
public import DifferentialGeometry.Geometry.Curvature.SectionalLowerBound
public import DifferentialGeometry.Geometry.Neck.CylinderReference
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ModelWitness
public import DifferentialGeometry.Geometry.Metric.ConeChart.Defs
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornGeometry.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CylinderCoverScalarNormalization
public import DifferentialGeometry.Geometry.Comparison.Soul.PositiveEuclidean
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AscrFlowCompactness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AscrLimitGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.TerminalNormalizedNeck
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.UniformSpatialNeckCenters
public import DifferentialGeometry.Geometry.Neck.CollarMetricControl
public import DifferentialGeometry.Geometry.Neck.CylinderAxialDistance
public import DifferentialGeometry.Geometry.Neck.CylinderReferenceModel
public import DifferentialGeometry.Geometry.Neck.SpatialNeckRays
public import DifferentialGeometry.Topology.Homotopy.LoopModel

public section

section

noncomputable section
open Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology.Homotopy.LoopModel
open CanonicalNeighborhood CanonicalNeighborhood

universe u
attribute [local instance] PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.t2 PointedFlowData.sigmaCompact

variable {P : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Neck.ancientTimeInterval}

private theorem ShrinkingCylinderCover.projection_eq_diagonal (C : ShrinkingCylinderCover P)
    (hdiag : C.DiagonalModel) (z : Neck.Cylinder) :
    C.projection (DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalDiffeomorph z) = C.projection z := by
  have hd := (hdiag.2 DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalDiffeomorph.toHomeomorph).mpr (Or.inr rfl)
  exact congrFun hd z

private theorem ShrinkingCylinderCover.projection_edist_le_of_scalar_at_base_one
    (C : ShrinkingCylinderCover P) (hbase : PointedFlowScalarAtBase P 1) (z w : Neck.Cylinder) :
    riemannianEDistOf (P.S.metric 0) (C.projection z) (C.projection w) ≤
      riemannianEDistOf (Neck.cylinderReference.metric 0) z w := by
  have hmetric : ∀ q : Neck.Cylinder, ∀ v : TangentSpace Neck.CylinderModel q,
      (P.S.metric 0).inner (C.projection q)
        (mfderiv Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel C.projection q v) (mfderiv Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel C.projection q v) ≤
      (1 : ℝ) * (Neck.cylinderReference.metric 0).inner q v v := by
    rintro ⟨y, s⟩ ⟨v, a⟩
    have hh := C.projection_metric 0 le_rfl y s v v a a
    rw [C.extinctionTime_eq_one_of_scalar_at_base_one hbase] at hh
    rw [one_mul]
    have hcanon : (Neck.cylinderReference.metric 0).inner (y, s) (v, a) (v, a) =
        2 * (roundMetric (E := ThreeSpace) (n := 2)).inner y v v + a * a := by
      change (cylinderMetric (scaleMetric (max (2 * (1 - 0)) 1) _
        (roundMetric (E := ThreeSpace) (n := 2)))).inner (y, s) (v, a) (v, a) = _
      erw [cylinderMetric_inner, scaleMetric_inner]
      norm_num
    rw [hcanon]
    simp only [sub_zero, mul_one] at hh
    with_unfolding_all exact hh.le
  have hh := edistOf_le_of_quad_of_localDiffeomorph (Neck.cylinderReference.metric 0)
    (P.S.metric 0) C.projection C.projection_local zero_lt_one hmetric z w
  simpa only [Real.sqrt_one, _root_.ENNReal.ofReal_one, one_mul] using hh

private theorem exists_diagonal_projection_distance_upper_constant :
    ∃ D : ℝ, 0 < D ∧ ∀ (P : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Neck.ancientTimeInterval)
      (C : ShrinkingCylinderCover P), C.DiagonalModel → PointedFlowScalarAtBase P 1 →
      ∀ z w : Neck.Cylinder,
        (riemannianEDistOf (P.S.metric 0) (C.projection z) (C.projection w)).toReal ≤
          abs (|z.2| - |w.2|) + D := by
  obtain ⟨D, hD, hbound⟩ := Neck.exists_cylinderReference_axial_distance_error
  refine ⟨D, hD, ?_⟩
  intro P C hdiag hbase z w
  have hup (a b : Neck.Cylinder) :
      (riemannianEDistOf (P.S.metric 0) (C.projection a) (C.projection b)).toReal ≤
        |a.2 - b.2| + D := by
    have hfin : riemannianEDistOf (Neck.cylinderReference.metric 0) a b ≠ ⊤ :=
      riemannianEDistOf_ne_top (Neck.cylinderReference.metric 0) a b
    have hle := ENNReal.toReal_mono hfin
      (C.projection_edist_le_of_scalar_at_base_one hbase a b)
    have herr := (abs_le.mp (hbound Neck.cylinderReference a b)).2
    linarith
  rcases le_total 0 z.2 with hz | hz <;> rcases le_total 0 w.2 with hw | hw
  · simpa only [abs_of_nonneg hz, abs_of_nonneg hw] using hup z w
  · have hh := hup z (DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalDiffeomorph w)
    rw [C.projection_eq_diagonal hdiag w] at hh
    change _ ≤ |z.2 - -w.2| + D at hh
    simpa only [abs_of_nonneg hz, abs_of_nonpos hw] using hh
  · have hh := hup (DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalDiffeomorph z) w
    rw [C.projection_eq_diagonal hdiag z] at hh
    change _ ≤ |-z.2 - w.2| + D at hh
    simpa only [abs_of_nonpos hz, abs_of_nonneg hw] using hh
  · simpa only [abs_of_nonpos hz, abs_of_nonpos hw, neg_sub_neg, abs_sub_comm] using hup z w

private theorem ShrinkingCylinderCover.abs_height_eq_of_projection_eq_diagonal
    (C : ShrinkingCylinderCover P) (hdiag : C.DiagonalModel) {z w : Neck.Cylinder}
    (heq : C.projection z = C.projection w) : |z.2| = |w.2| := by
  obtain ⟨e, he⟩ := hdiag.1
  have hquot : DifferentialGeometry.Topology.ProjectiveSpace.CylinderDiagonalQuotient.proj z = DifferentialGeometry.Topology.ProjectiveSpace.CylinderDiagonalQuotient.proj w := by
    apply e.injective
    exact (he z).trans (heq.trans (he w).symm)
  rcases (DifferentialGeometry.Topology.ProjectiveSpace.CylinderDiagonalQuotient.proj_eq_iff z w).mp hquot with hw | hw
  · rw [hw]
  · rw [hw]
    exact (abs_neg z.2).symm

private theorem shrinkingCylinderCover_localPullMetric_eq_of_scalar_at_base_one
    (C : ShrinkingCylinderCover P) (hbase : PointedFlowScalarAtBase P 1) :
    localPullMetric (P.S.metric 0) C.projection C.projection_local =
      Neck.cylinderReference.metric 0 := by
  apply SmoothRiemannianMetric.ext_inner
  rintro ⟨y, s⟩ ⟨v, a⟩ ⟨u, b⟩
  apply (localPullMetric_inner (P.S.metric 0) C.projection C.projection_local
    (y, s) (v, a) (u, b)).trans
  have hh := C.projection_metric 0 le_rfl y s v u a b
  rw [C.extinctionTime_eq_one_of_scalar_at_base_one hbase] at hh
  have hcanon : (Neck.cylinderReference.metric 0).inner (y, s) (v, a) (u, b) =
      2 * (roundMetric (E := ThreeSpace) (n := 2)).inner y v u + a * b := by
    change (cylinderMetric (scaleMetric (max (2 * (1 - 0)) 1) _
      (roundMetric (E := ThreeSpace) (n := 2)))).inner (y, s) (v, a) (u, b) = _
    erw [cylinderMetric_inner, scaleMetric_inner]
    norm_num
  rw [hcanon]
  simp only [sub_zero, mul_one] at hh
  exact hh

private theorem ShrinkingCylinderCover.abs_height_sub_le_projection_distance
    (C : ShrinkingCylinderCover P) (hdiag : C.DiagonalModel)
    (hbase : PointedFlowScalarAtBase P 1) (z w : Neck.Cylinder) :
    abs (|z.2| - |w.2|) ≤
      (riemannianEDistOf (P.S.metric 0) (C.projection z) (C.projection w)).toReal := by
  have hpull := shrinkingCylinderCover_localPullMetric_eq_of_scalar_at_base_one C hbase
  have hlower : ENNReal.ofReal (abs (|z.2| - |w.2|)) ≤
      riemannianEDistOf (P.S.metric 0) (C.projection z) (C.projection w) := by
    apply le_edistOf_of_coveringMap_localPullMetric (Neck.cylinderReference.metric 0)
      (P.S.metric 0) C.projection_local C.projection_covering hpull z (C.projection w)
    intro q hq
    have hheight : |q.2| = |w.2| := C.abs_height_eq_of_projection_eq_diagonal hdiag hq
    calc
      ENNReal.ofReal (abs (|z.2| - |w.2|)) =
          ENNReal.ofReal (abs (|z.2| - |q.2|)) := by rw [hheight]
      _ ≤ ENNReal.ofReal |z.2 - q.2| := ENNReal.ofReal_le_ofReal (abs_abs_sub_abs_le _ _)
      _ ≤ riemannianEDistOf (Neck.cylinderReference.metric 0) z q :=
        Neck.cylinderReference.height_edist_le z q
  have hfin : riemannianEDistOf (P.S.metric 0) (C.projection z) (C.projection w) ≠ ⊤ :=
    ne_top_of_le_ne_top (riemannianEDistOf_ne_top (Neck.cylinderReference.metric 0) z w)
      (C.projection_edist_le_of_scalar_at_base_one hbase z w)
  have hh := ENNReal.toReal_mono hfin hlower
  simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using hh

private theorem ShrinkingCylinderCover.exists_nonnegative_height_lift
    (C : ShrinkingCylinderCover P) (hdiag : C.DiagonalModel) (x : P.M) :
    ∃ z : Neck.Cylinder, 0 ≤ z.2 ∧ C.projection z = x := by
  obtain ⟨z, hz⟩ := C.surjective x
  change C.projection z = x at hz
  by_cases hheight : 0 ≤ z.2
  · exact ⟨z, hheight, hz⟩
  · refine ⟨DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalDiffeomorph z, ?_, (C.projection_eq_diagonal hdiag z).trans hz⟩
    change 0 ≤ -z.2
    linarith

private theorem exists_diagonal_radial_error_constant :
    ∃ D : ℝ, 0 < D ∧ ∀ (P : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Neck.ancientTimeInterval)
      (C : ShrinkingCylinderCover P), C.DiagonalModel → PointedFlowScalarAtBase P 1 →
      ∀ z w : Neck.Cylinder, 0 ≤ z.2 → 0 ≤ w.2 →
        (riemannianEDistOf (P.S.metric 0) (C.projection z) (C.projection w)).toReal ≤
          |z.2 - w.2| + D := by
  obtain ⟨D, hD, hup⟩ := exists_diagonal_projection_distance_upper_constant
  exact ⟨D, hD, fun P C hdiag hbase z w hz hw => by
    simpa only [abs_of_nonneg hz, abs_of_nonneg hw] using hup P C hdiag hbase z w⟩

private theorem equal_radius_cross_distance_le_of_radial_distance_bounds
    {R a b s c D : ℝ} (hR : 0 ≤ R) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (has : |a - R| ≤ s) (hsa : s ≤ |a - R| + D)
    (hbs : |b - R| ≤ s) (hsb : s ≤ |b - R| + D)
    (hc : c ≤ |a - b| + D) : c ≤ 2 * D + 2 * R := by
  have hau : a ≤ s + R := by linarith [(abs_le.mp has).2]
  have hbu : b ≤ s + R := by linarith [(abs_le.mp hbs).2]
  have hal : s - D - R ≤ a := by
    have habs : |a - R| ≤ a + R := by
      rw [abs_le]
      constructor <;> linarith
    linarith
  have hbl : s - D - R ≤ b := by
    have habs : |b - R| ≤ b + R := by
      rw [abs_le]
      constructor <;> linarith
    linarith
  have hcross : |a - b| ≤ D + 2 * R := by
    rw [abs_le]
    constructor <;> linarith
  linarith

private theorem ShrinkingCylinderCover.exists_cross_distance_bound_of_diagonalModel
    (C : ShrinkingCylinderCover P) (hdiag : C.DiagonalModel)
    (hbase : PointedFlowScalarAtBase P 1) (p : P.M) :
    ∃ B : ℝ, 0 < B ∧ ∀ x y : P.M,
      Neck.metricDistance (P.S.metric 0) p x = Neck.metricDistance (P.S.metric 0) p y →
      Neck.metricDistance (P.S.metric 0) x y ≤ B := by
  obtain ⟨D, hD, hup⟩ := exists_diagonal_radial_error_constant
  obtain ⟨z, hz, hzp⟩ := C.exists_nonnegative_height_lift hdiag p
  refine ⟨2 * D + 2 * z.2, by positivity, ?_⟩
  intro x y hsame
  obtain ⟨a, ha, hax⟩ := C.exists_nonnegative_height_lift hdiag x
  obtain ⟨b, hb, hby⟩ := C.exists_nonnegative_height_lift hdiag y
  have hupA := hup P C hdiag hbase a z ha hz
  have hupB := hup P C hdiag hbase b z hb hz
  have hupAB := hup P C hdiag hbase a b ha hb
  have hloA := C.abs_height_sub_le_projection_distance hdiag hbase a z
  have hloB := C.abs_height_sub_le_projection_distance hdiag hbase b z
  simp only [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg hz] at hloA hloB
  rw [hax, hzp] at hupA hloA
  rw [hby, hzp] at hupB hloB
  rw [hax, hby] at hupAB
  have hcomm (u v : P.M) : Neck.metricDistance (P.S.metric 0) u v =
      Neck.metricDistance (P.S.metric 0) v u := by
    unfold Neck.metricDistance
    rw [riemannianEDistOf_comm]
  change Neck.metricDistance (P.S.metric 0) x p ≤ _ at hupA
  change Neck.metricDistance (P.S.metric 0) y p ≤ _ at hupB
  change _ ≤ Neck.metricDistance (P.S.metric 0) x p at hloA
  change _ ≤ Neck.metricDistance (P.S.metric 0) y p at hloB
  rw [hcomm x p] at hupA hloA
  rw [hcomm y p, ← hsame] at hupB hloB
  exact equal_radius_cross_distance_le_of_radial_distance_bounds hz ha hb
    hloA hupA hloB hupB hupAB

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

end

section

noncomputable section
open DifferentialGeometry.Topology.Homotopy.LoopModel

open Set Filter
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric
open CanonicalNeighborhood CanonicalNeighborhood

universe u
attribute [local instance] PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.t2 PointedFlowData.sigmaCompact

variable {P : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Neck.ancientTimeInterval}

private theorem ShrinkingCylinderCover.tendsto_rays_comparisonAngle_zero_of_diagonalModel
    (C : ShrinkingCylinderCover P) (hdiag : C.DiagonalModel)
    (hbase : PointedFlowScalarAtBase P 1) (p : P.M)
    (a b : ℝ≥0 → P.M)
    (ha : ∀ s, Neck.metricDistance (P.S.metric 0) p (a s) = s)
    (hb : ∀ s, Neck.metricDistance (P.S.metric 0) p (b s) = s) :
    Tendsto (fun s : ℝ≥0 => Geometry.Comparison.Toponogov.comparisonAngle s s
      (Neck.metricDistance (P.S.metric 0) (a s) (b s))) atTop (𝓝 0) := by
  obtain ⟨B, _, hB⟩ := C.exists_cross_distance_bound_of_diagonalModel hdiag hbase p
  exact Geometry.Comparison.Toponogov.tendsto_comparisonAngle_zero_of_bounded_cross_distance
    (fun _ => ENNReal.toReal_nonneg) (fun s => hB (a s) (b s) ((ha s).trans (hb s).symm))

private theorem ShrinkingCylinderCover.not_eventually_comparisonAngle_lower_of_diagonalModel
    (C : ShrinkingCylinderCover P) (hdiag : C.DiagonalModel)
    (hbase : PointedFlowScalarAtBase P 1) (p : P.M)
    (a b : ℝ≥0 → P.M)
    (ha : ∀ s, Neck.metricDistance (P.S.metric 0) p (a s) = s)
    (hb : ∀ s, Neck.metricDistance (P.S.metric 0) p (b s) = s)
    {theta : ℝ} (htheta : 0 < theta) :
    ¬ ∀ᶠ s : ℝ≥0 in atTop, theta ≤ Geometry.Comparison.Toponogov.comparisonAngle s s
      (Neck.metricDistance (P.S.metric 0) (a s) (b s)) := by
  intro hbound
  have hlim := C.tendsto_rays_comparisonAngle_zero_of_diagonalModel hdiag hbase p a b ha hb
  have hh : theta ≤ 0 := ge_of_tendsto hlim hbound
  exact (not_le_of_gt htheta) hh

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

end

section

noncomputable section
open Set Filter Bundle
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Comparison.HopfRinow
open DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.Topology.Homotopy.LoopModel
open CanonicalNeighborhood CanonicalNeighborhood

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem exists_trivial_shrinkingCylinderCover_of_rays_comparisonAngle_lower
    (P : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Neck.ancientTimeInterval) {kappa : ℝ}
    (hP : IsAncientKappaSolution kappa P) (hbase : PointedFlowScalarAtBase P 1)
    (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection P.M) (a b : ℝ≥0 → P.M)
    (ha : ∀ s t, Neck.metricDistance (P.S.metric 0) (a s) (a t) = dist s t)
    (hb : ∀ s t, Neck.metricDistance (P.S.metric 0) (b s) (b t) = dist s t)
    (ha0 : a 0 = P.basepoint) (hb0 : b 0 = P.basepoint)
    {theta : ℝ} (htheta : 0 < theta)
    (hangle : ∀ᶠ r : ℝ≥0 in atTop, theta ≤ comparisonAngle r r
      (Neck.metricDistance (P.S.metric 0) (a r) (b r))) :
    ∃ C : ShrinkingCylinderCover P, C.TrivialModel := by
  classical
  let _ : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  let _ : ConnectedSpace P.M := hP.connected
  let g := P.S.metric 0
  let _ : TopologicalSpace.MetrizableSpace P.M := Manifold.metrizableSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M
  let _ : T3Space P.M := inferInstance
  let _ : RiemannianBundle (fun z : P.M => TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle ThreeSpace (fun z : P.M => TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro z v w; rfl⟩⟩
  let _ : EMetricSpace P.M := EMetricSpace.ofRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M
  let _ : CompleteSpace P.M := hP.complete 0 (by simp)
  have hEnorm : IsMetricNorm (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g := fun z v =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g z v
  let _ : MetricSpace P.M := riemMetricSpace (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M)
  let _ : IsRiemannianManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M := ⟨fun z w => by
    rw [edist_dist, riemMetric_dist_eq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)]
    exact ENNReal.ofReal_toReal
      (DifferentialGeometry.Geometry.Exponential.riemannianEDist_ne_top
        (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) z w)⟩
  have hdist (z w : P.M) : dist z w = Neck.metricDistance g z w := by
    rw [riemMetric_dist_eq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel), Neck.metricDistance,
      riemannianEDistOf_eq_riemannianEDist g hEnorm]
  have ha' : Isometry a := Isometry.of_dist_eq fun s t => (hdist _ _).trans (ha s t)
  have hb' : Isometry b := Isometry.of_dist_eq fun s t => (hdist _ _).trans (hb s t)
  have harad (r : ℝ≥0) : Neck.metricDistance g P.basepoint (a r) = r := by
    rw [← ha0, ha]
    change |(0 : ℝ) - r| = r
    simp
  have hbrad (r : ℝ≥0) : Neck.metricDistance g P.basepoint (b r) = r := by
    rw [← hb0, hb]
    change |(0 : ℝ) - r| = r
    simp
  have hnoncompact : NoncompactSpace P.M := ⟨by
    intro hc
    obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall P.basepoint).mp hc.isBounded
    let r : ℝ≥0 := ⟨|B| + 1, by positivity⟩
    have hh : dist (a r) P.basepoint ≤ B := hB (mem_univ _)
    rw [dist_comm, hdist, harad] at hh
    change |B| + 1 ≤ B at hh
    linarith [le_abs_self B]⟩
  rcases (xor_iff_or_and_not_and _ _).mp
      (ancientKappa_three_dimensional_split_branch P hP (by simp [ThreeSpace])) with ⟨hbranch, _⟩
  rcases hbranch with hpositive | ⟨C, hmodel⟩
  · have hsec : HasPositiveSectionalCurvature g :=
      (Compactness.hasPositiveSectionalCurvature_iff_forall_curvatureOperatorPositiveAt
        g (by simp [ThreeSpace])).mpr (hpositive 0 le_rfl)
    obtain ⟨mark, centers, hnecks, hescape, hscaled⟩ :=
      ancient_kappa_three_exists_escaping_spatial_neck_centers_of_positive_sectional
        P hP hnoncompact hsec P.basepoint Neck.spatialNeckControlEpsilon_pos
    let W (i : ℕ) := Classical.choice (hnecks i)
    have hescape' : Tendsto (fun i => dist P.basepoint (centers i)) atTop atTop := by
      simpa only [hdist, Neck.metricDistance, g] using hescape
    have hscaled' : Tendsto (fun i => Real.sqrt (metricScalarAt g (centers i)) *
        dist P.basepoint (centers i)) atTop atTop := by
      simpa only [hdist, Neck.metricDistance, g, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar] using hscaled
    have hzero := Neck.tendsto_rays_comparisonAngle_zero_of_spatialNecks W hEnorm le_rfl hsec
      P.basepoint hescape' hscaled' ha' hb' ha0 hb0
    have hradii : Tendsto (fun i => nndist P.basepoint (centers i)) atTop atTop :=
      NNReal.tendsto_coe_atTop.mp hescape'
    have hlower : ∀ᶠ i in atTop, theta ≤ comparisonAngle
        (dist P.basepoint (centers i)) (dist P.basepoint (centers i))
        (dist (a (nndist P.basepoint (centers i))) (b (nndist P.basepoint (centers i)))) := by
      filter_upwards [hradii.eventually hangle] with i hi
      simpa only [coe_nndist, hdist, g] using hi
    exact (not_le_of_gt htheta (ge_of_tendsto hzero hlower)).elim
  · rcases hmodel with htrivial | hantipodal | hdiagonal
    · exact ⟨C, htrivial⟩
    · exact (ShrinkingCylinderCover.not_antipodalProductModel P C o hantipodal).elim
    · apply (C.not_eventually_comparisonAngle_lower_of_diagonalModel hdiagonal hbase
        P.basepoint a b harad hbrad htheta).elim
      exact hangle

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

end
