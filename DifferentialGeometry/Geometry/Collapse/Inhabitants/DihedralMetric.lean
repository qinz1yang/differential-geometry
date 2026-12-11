module

public import DifferentialGeometry.Geometry.Collapse.Inhabitants.SlimSphere
public import DifferentialGeometry.Geometry.Collapse.Inhabitants.SphereRechart
public import DifferentialGeometry.Geometry.Thurston.ProjectiveSumDihedral
public import DifferentialGeometry.Geometry.Thurston.SphericalProductOrientation
public import DifferentialGeometry.Geometry.Metric.Pullback.ProductReal
public import DifferentialGeometry.Geometry.Metric.PullbackScaling
public import DifferentialGeometry.Geometry.Metric.Quotient

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Function
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Thurston
open scoped Manifold ContDiff
open scoped EuclideanSpace

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

namespace DifferentialGeometry.Geometry.Collapse

universe u

private theorem dihedral_line_metric_invariant (b : SphereLine.LineIsometry) :
    DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (DifferentialGeometry.euclideanMetric (E := ℝ)) (lineDiffeo b) =
      DifferentialGeometry.euclideanMetric (E := ℝ) := by
  have heq : lineDiffeo b =
      b.linearIsometryEquiv.toContinuousLinearEquiv.toDiffeomorph.trans
        (Topology.translateDiffeomorph (b 0)) := by
    ext x
    change b x = b.linearIsometryEquiv x + b 0
    simpa only [vadd_eq_add, add_zero] using b.map_vadd (0 : ℝ) x
  rw [heq, ← DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_trans,
    DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_euclidean_translation,
    DifferentialGeometry.Geometry.Metric.Pullback.pullbackMetric_euclidean]

def dihedralThinCylinderMetric (ε L : ℝ) (hε : 0 < ε) (hL : 0 < L) :
    SmoothRiemannianMetric ((𝓡 2).prod 𝓘(ℝ, ℝ)) sphereCylinder :=
  (scaleMetric (ε ^ 2) (pow_pos hε 2)
    (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))).prod
    (scaleMetric ((2 * L) ^ 2) (pow_pos (mul_pos (by norm_num) hL) 2)
      (DifferentialGeometry.euclideanMetric (E := ℝ)))

theorem dihedralThinCylinderMetric_invariant (ε L : ℝ) (hε : 0 < ε) (hL : 0 < L)
    (γ : SphereLine.CylinderIsometry) :
    DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (dihedralThinCylinderMetric ε L hε hL)
      (cylinderActDiffeo γ) = dihedralThinCylinderMetric ε L hε hL := by
  rw [dihedralThinCylinderMetric, cylinderActDiffeo, DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_prodCongr]
  simp only [← DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_pullbackMetric,
    DifferentialGeometry.Geometry.Metric.Diffeomorph.pullbackMetricCross_scaleMetric]
  simp only [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_pullbackMetric,
    pullbackMetric_round_eq, dihedral_line_metric_invariant]

def dihedralRechartedMetric (ε L : ℝ) (hε : 0 < ε) (hL : 0 < L) :
    SmoothRiemannianMetric (𝓡 3) sphereCylinderRechart :=
  DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (dihedralThinCylinderMetric ε L hε hL)
    sphereCylinderRechartDiffeomorph.symm

def dihedralRechartedAction (γ : SphereLine.CylinderIsometry) :
    sphereCylinderRechart ≃ₘ⟮𝓡 3, 𝓡 3⟯ sphereCylinderRechart :=
  sphereCylinderRechartDiffeomorph.symm.trans
    ((cylinderActDiffeo γ).trans sphereCylinderRechartDiffeomorph)

theorem dihedralRechartedMetric_invariant (ε L : ℝ) (hε : 0 < ε) (hL : 0 < L)
    (γ : SphereLine.CylinderIsometry) :
    DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (dihedralRechartedMetric ε L hε hL)
      (dihedralRechartedAction γ) = dihedralRechartedMetric ε L hε hL := by
  have heq : (dihedralRechartedAction γ).trans sphereCylinderRechartDiffeomorph.symm =
      sphereCylinderRechartDiffeomorph.symm.trans (cylinderActDiffeo γ) := by
    apply Diffeomorph.ext
    intro x
    change sphereCylinderRechartDiffeomorph.symm
      (sphereCylinderRechartDiffeomorph (cylinderActDiffeo γ
        (sphereCylinderRechartDiffeomorph.symm x))) =
      cylinderActDiffeo γ (sphereCylinderRechartDiffeomorph.symm x)
    exact sphereCylinderRechartDiffeomorph.symm_apply_apply _
  have hγ : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (dihedralThinCylinderMetric ε L hε hL)
      (cylinderActDiffeo γ) = dihedralThinCylinderMetric ε L hε hL := by
    rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_pullbackMetric]
    exact dihedralThinCylinderMetric_invariant ε L hε hL γ
  calc
    DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (dihedralRechartedMetric ε L hε hL)
        (dihedralRechartedAction γ) =
        DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (dihedralRechartedMetric ε L hε hL)
          (dihedralRechartedAction γ) := by
      symm
      apply DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_pullbackMetric
    _ = DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (dihedralThinCylinderMetric ε L hε hL)
        ((dihedralRechartedAction γ).trans sphereCylinderRechartDiffeomorph.symm) := by
      apply DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_trans
    _ = DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (dihedralThinCylinderMetric ε L hε hL)
        (sphereCylinderRechartDiffeomorph.symm.trans (cylinderActDiffeo γ)) :=
      congrArg (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (dihedralThinCylinderMetric ε L hε hL)) heq
    _ = DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (dihedralThinCylinderMetric ε L hε hL)
          (cylinderActDiffeo γ)) sphereCylinderRechartDiffeomorph.symm := by
      symm
      apply DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_trans
    _ = dihedralRechartedMetric ε L hε hL :=
      congrArg (fun g => DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g
        sphereCylinderRechartDiffeomorph.symm) hγ

def dihedralStandardPresentation :
    CylinderQuotientPresentation (dihedralGroup 0 (1 / 2))
      (connectedSum projectiveThreeSpaceLift.{u} projectiveThreeSpaceLift.{u}).Carrier :=
  Classical.choice projectiveSumStandardDihedralPresentation.{u}

def dihedralProjection : sphereCylinderRechart →
    (connectedSum projectiveThreeSpaceLift.{u} projectiveThreeSpaceLift.{u}).Carrier :=
  dihedralStandardPresentation.proj ∘ sphereCylinderRechartDiffeomorph.symm

theorem dihedralProjection_localDiffeomorph :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ dihedralProjection.{u} :=
  isLocalDiffeomorph_comp dihedralStandardPresentation.isLocalDiffeomorph
    sphereCylinderRechartDiffeomorph.symm.isLocalDiffeomorph

theorem dihedralProjection_surjective : Surjective dihedralProjection.{u} :=
  dihedralStandardPresentation.surjective.comp sphereCylinderRechartDiffeomorph.symm.surjective

theorem dihedralProjection_fibre_invariant (γ : SphereLine.CylinderIsometry)
    (hγ : γ ∈ dihedralGroup 0 (1 / 2)) :
    dihedralProjection.{u} ∘ dihedralRechartedAction γ = dihedralProjection := by
  funext x
  change dihedralStandardPresentation.proj
    (sphereCylinderRechartDiffeomorph.symm (dihedralRechartedAction γ x)) =
      dihedralStandardPresentation.proj (sphereCylinderRechartDiffeomorph.symm x)
  change dihedralStandardPresentation.proj (sphereCylinderRechartDiffeomorph.symm
    (sphereCylinderRechartDiffeomorph (cylinderActDiffeo γ
      (sphereCylinderRechartDiffeomorph.symm x)))) = _
  rw [sphereCylinderRechartDiffeomorph.symm_apply_apply]
  exact (dihedralStandardPresentation.fibres _ _).mpr ⟨γ, hγ, rfl⟩ |>.symm

theorem dihedralProjection_metricFiberCompatible (ε L : ℝ) (hε : 0 < ε) (hL : 0 < L) :
    metricFiberCompatible (dihedralRechartedMetric ε L hε hL) dihedralProjection.{u}
      dihedralProjection_localDiffeomorph := by
  intro x y hxy
  obtain ⟨γ, hγ, hact⟩ := (dihedralStandardPresentation.fibres
    (sphereCylinderRechartDiffeomorph.symm y)
    (sphereCylinderRechartDiffeomorph.symm x)).mp hxy.symm
  have heq : dihedralRechartedAction γ y = x := by
    apply sphereCylinderRechartDiffeomorph.symm.injective
    change sphereCylinderRechartDiffeomorph.symm
      (sphereCylinderRechartDiffeomorph (cylinderActDiffeo γ
        (sphereCylinderRechartDiffeomorph.symm y))) = _
    rw [sphereCylinderRechartDiffeomorph.symm_apply_apply]
    exact hact
  subst x
  exact localPushInner_eq_of_fiber_preserving_isometry
    (dihedralRechartedMetric ε L hε hL) dihedralProjection
    dihedralProjection_localDiffeomorph (dihedralRechartedAction γ)
    (dihedralProjection_fibre_invariant γ hγ)
    (dihedralRechartedMetric_invariant ε L hε hL γ) y

def dihedralMetric (ε L : ℝ) (hε : 0 < ε) (hL : 0 < L) :
    SmoothRiemannianMetric (𝓡 3)
      (connectedSum projectiveThreeSpaceLift.{u} projectiveThreeSpaceLift.{u}).Carrier :=
  descendedMetric (dihedralRechartedMetric ε L hε hL) dihedralProjection
    dihedralProjection_localDiffeomorph dihedralProjection_surjective
    (dihedralProjection_metricFiberCompatible ε L hε hL)

theorem dihedralMetric_pullback (ε L : ℝ) (hε : 0 < ε) (hL : 0 < L) :
    localPullMetric (dihedralMetric.{u} ε L hε hL) dihedralProjection
      dihedralProjection_localDiffeomorph = dihedralRechartedMetric ε L hε hL :=
  localPullMetric_descendedMetric (dihedralRechartedMetric ε L hε hL) dihedralProjection
    dihedralProjection_localDiffeomorph dihedralProjection_surjective
    (dihedralProjection_metricFiberCompatible ε L hε hL)

end DifferentialGeometry.Geometry.Collapse
