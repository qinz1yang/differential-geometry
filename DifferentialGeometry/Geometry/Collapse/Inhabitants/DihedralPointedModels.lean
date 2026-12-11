module

public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Sequences
public import DifferentialGeometry.Topology.Order.NonnegativeSubsequence
public import DifferentialGeometry.Topology.Sequences.NestedSubsequence
public import DifferentialGeometry.Geometry.Metric.Sphere.Isometry.OrthogonalAction
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.Basic
public import DifferentialGeometry.Geometry.Collapse.Inhabitants.DihedralAxis
public import DifferentialGeometry.Geometry.Collapse.Inhabitants.DihedralModelMaps
public import DifferentialGeometry.Geometry.Metric.LocalIsometryBall
public import DifferentialGeometry.Geometry.Comparison.BallCapture
import all DifferentialGeometry.Geometry.Metric.DistancePullback
public import DifferentialGeometry.Geometry.Collapse.Inhabitants.DihedralEndMaps
public import DifferentialGeometry.Geometry.Metric.Approximation.TargetBasepointRepair
public import DifferentialGeometry.Geometry.Metric.Convergence.Restriction
public import DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorphCurves
public import DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorphDistance

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Comparison Bundle
open Filter Set
open scoped Topology Manifold ContDiff
open scoped EuclideanSpace
universe u

section DihedralCylinderLimit
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Topology.ThreeManifold
open Set
open scoped Manifold ContDiff NNReal ENNReal
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace
attribute [local instance] sphereCompact
open private edistOf_localPullMetric_le from DifferentialGeometry.Geometry.Metric.DistancePullback
open scoped EuclideanSpace
namespace DifferentialGeometry.Geometry.Collapse

theorem dihedralCylinderImage_contains_middle (L : ℝ) (hL : 0 < L) (s : ℝ)
    (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (q : (connectedSum projectiveThreeSpaceLift.{u} projectiveThreeSpaceLift.{u}).Carrier)
    (hq0 : 0 < dihedralAxis L q) (hqL : dihedralAxis L q < L) :
    q ∈ dihedralCylinderMap L hL s A '' dihedralCylinderDomain L s := by
  obtain ⟨p, hp, ht, haxis⟩ := exists_dihedralCanonicalLift q
  have ht0 : 0 < 2 * L * p.2 := by rwa [haxis L] at hq0
  have htL : 2 * L * p.2 < L := by rwa [haxis L] at hqL
  let z := sphereCylinderRechartDiffeomorph
    ((DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) A).symm p.1, 2 * L * p.2 - s)
  refine ⟨z, ?_, ?_⟩
  · change -s < 2 * L * p.2 - s ∧ 2 * L * p.2 - s < L - s
    constructor <;> linarith
  · change dihedralStandardPresentation.proj (sphereCylinderRechartDiffeomorph.symm
      (dihedralCylinderPhysicalDiffeo L hL s A z)) = q
    rw [dihedralCylinderPhysical_formula]
    have hfrac : (s + (2 * L * p.2 - s)) / (2 * L) = p.2 := by
      rw [show s + (2 * L * p.2 - s) = 2 * L * p.2 by ring, mul_div_assoc]
      exact mul_div_cancel₀ p.2 (ne_of_gt (by positivity))
    change dihedralStandardPresentation.proj
      ((DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) A) ((DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) A).symm p.1),
        (s + (2 * L * p.2 - s)) / (2 * L)) = q
    rw [(DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) A).apply_symm_apply, hfrac]
    exact hp
theorem dihedralCylinderMap_axis (L : ℝ) (hL : 0 < L) (s : ℝ)
    (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (z : sphereCylinderRechart) (hz : z ∈ dihedralCylinderDomain L s) :
    dihedralAxis L (dihedralCylinderMap.{u} L hL s A z) = s + z.point.2 := by
  change dihedralAxis L (dihedralProjection (dihedralCylinderPhysicalDiffeo L hL s A z)) = _
  rw [dihedralAxis_projection, dihedralCylinderPhysical_formula]
  have hden : 0 < 2 * L := mul_pos (by norm_num) hL
  have hnum : 0 < s + z.point.2 := by
    change -s < z.point.2 ∧ z.point.2 < L - s at hz
    linarith [hz.1]
  have hphase : (s + z.point.2) / (2 * L) < 1 / 2 := by
    apply (div_lt_iff₀ hden).mpr
    change -s < z.point.2 ∧ z.point.2 < L - s at hz
    linarith [hz.2]
  have hn : ‖((s + z.point.2) / (2 * L) : AddCircle (1 : ℝ))‖ =
      (s + z.point.2) / (2 * L) := by
    have h := (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr
      (by rw [abs_of_pos (div_pos hnum hden), abs_one]; exact hphase.le)
    simpa only [abs_of_pos (div_pos hnum hden)] using h
  rw [hn]
  exact mul_div_cancel₀ (s + z.point.2) (ne_of_gt hden)

theorem dihedralCylinderTargetBall_image (ε L s R : ℝ) (hε : 0 < ε) (hL : 0 < L)
    (hs : 0 < s) (hsL : s < L) (hR : 0 < R) (hRs : R ≤ s) (hRLs : R ≤ L - s)
    (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    riemannianBallOf (dihedralMetric.{u} ε L hε hL)
      (dihedralCylinderMap L hL s A
        (sphereCylinderRechartDiffeomorph (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.northPole, 0))) R ⊆
      dihedralCylinderMap L hL s A '' dihedralCylinderDomain L s := by
  let n := sphereCylinderRechartDiffeomorph (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.northPole, 0)
  have hn : n ∈ dihedralCylinderDomain L s := by
    change -s < (0 : ℝ) ∧ (0 : ℝ) < L - s
    constructor <;> linarith
  have haxis : dihedralAxis L (dihedralCylinderMap L hL s A n) = s := by
    simpa only [n, sphereCylinderRechartDiffeomorph_point, add_zero] using
      dihedralCylinderMap_axis L hL s A n hn
  intro q hq
  have hd := (dihedralAxis_distance_le ε L hε hL
    (dihedralCylinderMap L hL s A n) q).trans_lt hq
  rw [haxis] at hd
  have ht : |s - dihedralAxis L q| < R := (ENNReal.ofReal_lt_ofReal_iff hR).mp hd
  have hb := abs_lt.mp ht
  apply dihedralCylinderImage_contains_middle L hL s A q
  · linarith [hb.2]
  · linarith [hb.1]

private theorem dihedralCylinder_chart_ball_edist_eq
    (gM : SmoothRiemannianMetric (𝓡 3) sphereCylinderRechart)
    (gQ : SmoothRiemannianMetric (𝓡 3)
      (connectedSum projectiveThreeSpaceLift.{u} projectiveThreeSpaceLift.{u}).Carrier)
    (jm : PartialDiffeomorph (𝓡 3) (𝓡 3) sphereCylinderRechart
      (connectedSum projectiveThreeSpaceLift.{u} projectiveThreeSpaceLift.{u}).Carrier ∞)
    (hjm : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (jm : sphereCylinderRechart → _))
    (hmetric : localPullMetric gQ jm hjm = gM)
    (n x y : sphereCylinderRechart) (r : ℝ≥0)
    (hsource : {z | riemannianEDistOf gM n z < (3 * r : ℝ≥0)} ⊆ jm.source)
    (htarget : {q | riemannianEDistOf gQ (jm n) q < (3 * r : ℝ≥0)} ⊆
      (jm : sphereCylinderRechart → _) '' jm.source)
    (hxr : x ∈ jm.source) (hyr : y ∈ jm.source)
    (hxx : riemannianEDistOf gM n x < ((3 * r : ℝ≥0) / 3 : ℝ≥0))
    (hyy : riemannianEDistOf gM n y < ((3 * r : ℝ≥0) / 3 : ℝ≥0)) :
    riemannianEDistOf gM x y = riemannianEDistOf gQ (jm x) (jm y) := by
  have hxr_mem : x ∈ jm.source := hxr
  have hyr_mem : y ∈ jm.source := hyr
  have hcoe : ENNReal.ofReal (3 * (r : ℝ)) = ((3 * r : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    congr 1
  have hthird : ((3 * r : ℝ≥0) / 3 : ℝ≥0) = r := by
    ext
    rw [NNReal.coe_div]
    push_cast
    field_simp
  have hsource' : {z | riemannianEDistOf gM n z < ENNReal.ofReal (3 * (r : ℝ))} ⊆
      jm.source := by
    rw [hcoe]
    exact hsource
  have htarget' : {q | riemannianEDistOf gQ (jm n) q < ENNReal.ofReal (3 * (r : ℝ))} ⊆
      (jm : sphereCylinderRechart → _) '' jm.source := by
    rw [hcoe]
    exact htarget
  have hx' : riemannianEDistOf gM n x < ENNReal.ofReal (r : ℝ) := by
    rw [ENNReal.ofReal_coe_nnreal, ← hthird]
    exact hxx
  have hy' : riemannianEDistOf gM n y < ENNReal.ofReal (r : ℝ) := by
    rw [ENNReal.ofReal_coe_nnreal, ← hthird]
    exact hyy
  by_cases hr : 0 < r
  · exact DifferentialGeometry.Geometry.Metric.riemannianEDistOf_eq_of_localPullMetric_of_ball_subset
      gM gQ jm hjm hmetric n x y (r : ℝ) (by exact_mod_cast hr) hsource' htarget' hx' hy'
  · have h0 : r = 0 := le_antisymm (le_of_not_gt hr) r.property
    subst h0
    simp only [mul_zero, zero_div, ENNReal.coe_zero] at hxx
    exact absurd hxx (not_lt.mpr bot_le)

theorem dihedralCylinder_ball_edist_eq (ε L s : ℝ) (hε : 0 < ε) (hL : 0 < L)
    (r : ℝ≥0) (hr : 0 < r) (hrs : 3 * (r : ℝ) ≤ s) (hrLs : 3 * (r : ℝ) ≤ L - s)
    (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (x y : sphereCylinderRechart)
    (hx : x ∈ riemannianBallOf (dihedralRechartedMetric ε (1 / 2) hε (by norm_num))
      (sphereCylinderRechartDiffeomorph (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.northPole, 0)) r)
    (hy : y ∈ riemannianBallOf (dihedralRechartedMetric ε (1 / 2) hε (by norm_num))
      (sphereCylinderRechartDiffeomorph (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.northPole, 0)) r) :
    riemannianEDistOf (dihedralRechartedMetric ε (1 / 2) hε (by norm_num)) x y =
      riemannianEDistOf (dihedralMetric.{u} ε L hε hL)
        (dihedralCylinderMap L hL s A x) (dihedralCylinderMap L hL s A y) := by
  have hrR : 0 < (r : ℝ) := hr
  have hs : 0 < s := lt_of_lt_of_le (by positivity) hrs
  have hsL : s < L := by linarith
  let n := sphereCylinderRechartDiffeomorph (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.northPole, 0)
  let gM := dihedralRechartedMetric ε (1 / 2) hε (by norm_num)
  let gQ := dihedralMetric.{u} ε L hε hL
  obtain ⟨jm, hjm, hsrc, htgt, hfun, hn, hmetric, hballs⟩ :=
    exists_dihedralCylinderPointedMetricChart ε L hε hL s hs hsL A
  have hsource : {z | riemannianEDistOf gM n z < (3 * r : ℝ≥0)} ⊆ jm.source := by
    have h := hballs (3 * (r : ℝ)) (by positivity) hrs hrLs
    change riemannianBallOf gM n ((3 * r : ℝ≥0) : ℝ) ⊆ jm.source at h
    change {z | riemannianEDistOf gM n z < (3 * r : ℝ≥0)} ⊆ jm.source
    simpa only [riemannianBallOf, ENNReal.ofReal_coe_nnreal] using h
  have htarget : {q | riemannianEDistOf gQ (jm n) q < (3 * r : ℝ≥0)} ⊆ (jm : sphereCylinderRechart → _) '' jm.source := by
    have h := dihedralCylinderTargetBall_image ε L s (3 * (r : ℝ)) hε hL hs hsL
      (by positivity) hrs hrLs A
    change riemannianBallOf gQ (dihedralCylinderMap L hL s A n)
      ((3 * r : ℝ≥0) : ℝ) ⊆ dihedralCylinderMap L hL s A '' dihedralCylinderDomain L s at h
    change {q | riemannianEDistOf gQ (jm n) q < (3 * r : ℝ≥0)} ⊆
      (jm : sphereCylinderRechart → _) '' jm.source
    rw [hfun, hsrc]
    simpa only [riemannianBallOf, ENNReal.ofReal_coe_nnreal] using h
  have hxr : x ∈ jm.source := hballs r hrR (by linarith) (by linarith) hx
  have hyr : y ∈ jm.source := hballs r hrR (by linarith) (by linarith) hy
  have hthird : (3 * r : ℝ≥0) / 3 = r := by field_simp
  have hxx : riemannianEDistOf gM n x < ((3 * r : ℝ≥0) / 3 : ℝ≥0) := by
    rw [hthird]
    simpa only [gM, n, riemannianBallOf, Set.mem_ofPred_eq,
      ENNReal.ofReal_coe_nnreal] using hx
  have hyy : riemannianEDistOf gM n y < ((3 * r : ℝ≥0) / 3 : ℝ≥0) := by
    rw [hthird]
    simpa only [gM, n, riemannianBallOf, Set.mem_ofPred_eq,
      ENNReal.ofReal_coe_nnreal] using hy
  have heq := dihedralCylinder_chart_ball_edist_eq gM gQ jm hjm hmetric n x y r
    hsource htarget hxr hyr hxx hyy
  simpa only [hfun] using heq
theorem dihedralCylinder_ball_image (ε L s r : ℝ) (hε : 0 < ε) (hL : 0 < L)
    (hr : 0 < r) (hrs : 3 * r ≤ s) (hrLs : 3 * r ≤ L - s)
    (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    dihedralCylinderMap.{u} L hL s A ''
      riemannianBallOf (dihedralRechartedMetric ε (1 / 2) hε (by norm_num))
        (sphereCylinderRechartDiffeomorph (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.northPole, 0)) r =
      riemannianBallOf (dihedralMetric ε L hε hL)
        (dihedralCylinderMap L hL s A
          (sphereCylinderRechartDiffeomorph (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.northPole, 0))) r := by
  have hs : 0 < s := by linarith
  have hsL : s < L := by linarith
  let n := sphereCylinderRechartDiffeomorph (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.northPole, 0)
  let gM := dihedralRechartedMetric ε (1 / 2) hε (by norm_num)
  let gQ := dihedralMetric.{u} ε L hε hL
  obtain ⟨jm, hjm, hsrc, htgt, hfun, hn, hmetric, hballs⟩ :=
    exists_dihedralCylinderPointedMetricChart ε L hε hL s hs hsL A
  have hcpt : IsCompact (riemannianClosedBallOf gM n (2 * r)) := by
    have : SigmaCompactSpace sphereCylinderRechart :=
      sphereCylinderRechartDiffeomorph.symm.toHomeomorph.isClosedEmbedding.sigmaCompactSpace
    exact (dihedralRechartedMetric_complete ε (1 / 2) hε (by norm_num)).closedEBall_isCompact n (2 * r)
  have hsource : riemannianClosedBallOf gM n (2 * r) ⊆ jm.source := by
    intro z hz
    apply hballs (3 * r) (by positivity) hrs hrLs
    exact hz.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
  have hinner (z : sphereCylinderRechart) (hz : z ∈ riemannianClosedBallOf gM n (2 * r))
      (v : TangentSpace (𝓡 3) z) :
      gQ.inner (jm z) (mfderiv (𝓡 3) (𝓡 3) jm z v)
        (mfderiv (𝓡 3) (𝓡 3) jm z v) = gM.inner z v v := by
    have h := congrArg (fun g : SmoothRiemannianMetric (𝓡 3) sphereCylinderRechart =>
      g.inner z v v) hmetric
    rw [localPullMetric_inner (I := 𝓡 3) (J := 𝓡 3) gQ jm hjm z v v] at h
    exact h
  have himage : (jm : sphereCylinderRechart → _) '' riemannianBallOf gM n r =
      riemannianBallOf gQ (jm n) r := by
    apply Set.Subset.antisymm
    · rintro q ⟨z, hz, rfl⟩
      have hd := edistOf_localPullMetric_le gQ jm hjm n z
      rw [hmetric] at hd
      exact hd.trans_lt hz
    · intro q hq
      let d := (riemannianEDistOf gQ (jm n) q).toReal
      have hdr : d < r := ENNReal.toReal_lt_of_lt_ofReal hq
      have hfin : riemannianEDistOf gQ (jm n) q ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top hq.le
      have hqD : q ∈ riemannianClosedBallOf gQ (jm n) d := by
        change riemannianEDistOf gQ (jm n) q ≤ ENNReal.ofReal d
        rw [ENNReal.ofReal_toReal hfin]
      obtain ⟨hqt, hpre⟩ :=
        DifferentialGeometry.Geometry.Comparison.PartialDiffeomorph.symm_mem_riemannianClosedBall_of_metric_lower
          gM gQ jm n ENNReal.toReal_nonneg (by norm_num : (0 : ℝ) < 1)
          (by linarith : 1 * d < 2 * r) hcpt hsource
          (fun z hz v => by rw [one_pow, one_mul, hinner z hz v]) q hqD
      refine ⟨jm.symm q, ?_, jm.right_inv' hqt⟩
      have hpre' : riemannianEDistOf gM n (jm.symm q) ≤ ENNReal.ofReal d := by
        simpa only [one_mul, riemannianClosedBallOf, Set.mem_ofPred_eq, d] using hpre
      exact hpre'.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr hdr)
  rw [hfun] at himage
  exact himage

theorem exists_dihedralCylinderPointedApprox (ε L s R δ : ℝ) (hε : 0 < ε) (hL : 0 < L)
    (hδ : 0 < δ) (hδR : δ < R) (hRs : 9 * R ≤ s) (hRLs : 9 * R ≤ L - s)
    (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    let : MetricSpace sphereCylinderRechart :=
      inducedMetricSpace (dihedralRechartedMetric ε (1 / 2) hε (by norm_num))
    let _targetMetric : MetricSpace
        (connectedSum projectiveThreeSpaceLift.{u} projectiveThreeSpaceLift.{u}).Carrier :=
      inducedMetricSpace (dihedralMetric ε L hε hL)
    Nonempty (DifferentialGeometry.Geometry.Metric.Approximation.PointedBallApprox
      (dihedralCylinderMap L hL s A
        (sphereCylinderRechartDiffeomorph (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.northPole, 0)))
      (sphereCylinderRechartDiffeomorph (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.northPole, 0)) R δ) := by
  let gM := dihedralRechartedMetric ε (1 / 2) hε (by norm_num)
  let gQ := dihedralMetric.{u} ε L hε hL
  let : MetricSpace sphereCylinderRechart := inducedMetricSpace gM
  let _targetMetric : MetricSpace
      (connectedSum projectiveThreeSpaceLift.{u} projectiveThreeSpaceLift.{u}).Carrier :=
    inducedMetricSpace gQ
  let n := sphereCylinderRechartDiffeomorph (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.northPole, 0)
  let F := dihedralCylinderMap.{u} L hL s A
  have hR : 0 < R := hδ.trans hδR
  have hdist (x y : sphereCylinderRechart)
      (hx : dist x n ≤ 2 * R) (hy : dist y n ≤ 2 * R) : dist (F x) (F y) = dist x y := by
    have hxB : x ∈ riemannianBallOf gM n (3 * R) := by
      rw [← inducedMetricSpace_ball gM n]
      exact lt_of_le_of_lt hx (by linarith)
    have hyB : y ∈ riemannianBallOf gM n (3 * R) := by
      rw [← inducedMetricSpace_ball gM n]
      exact lt_of_le_of_lt hy (by linarith)
    have he := dihedralCylinder_ball_edist_eq ε L s hε hL ⟨3 * R, by positivity⟩
      (by change 0 < 3 * R; positivity)
      (by change 3 * (3 * R) ≤ s; linarith)
      (by change 3 * (3 * R) ≤ L - s; linarith) A x y hxB hyB
    exact congrArg ENNReal.toReal he.symm
  have himage : F '' Metric.ball n (2 * R) = Metric.ball (F n) (2 * R) := by
    rw [inducedMetricSpace_ball gM n, inducedMetricSpace_ball gQ (F n)]
    exact dihedralCylinder_ball_image ε L s (2 * R) hε hL (by positivity)
      (by linarith) (by linarith) A
  let f : DifferentialGeometry.Geometry.Metric.Approximation.PointedBallApprox n (F n) (2 * R) (δ / 4) := {
    error_pos := by positivity
    error_lt_radius := by linarith
    toFun := fun x => F x
    basepoint := rfl
    distortion := fun x y => by
      rw [hdist x y x.property y.property, sub_self, abs_zero]
      positivity
    coverage := fun y hy => by
      have hyB : y ∈ Metric.ball (F n) (2 * R) := by
        rw [Metric.mem_ball]
        linarith
      rw [← himage] at hyB
      obtain ⟨x, hx, heq⟩ := hyB
      refine ⟨⟨x, le_of_lt hx⟩, ?_⟩
      change dist y (F x) < δ / 4
      rw [heq, dist_self]
      positivity }
  have hrev := f.quasiInverse (s := R) (by linarith) (by linarith)
  have hfour : 4 * (δ / 4) = δ := by ring
  rw [hfour] at hrev
  exact ⟨hrev⟩
theorem dihedralCylinder_pointedGH (ε : ℝ) (hε : 0 < ε) (L s : ℕ → ℝ)
    (hL : ∀ i, 0 < L i) (hs : Filter.Tendsto s Filter.atTop Filter.atTop)
    (hLs : Filter.Tendsto (fun i => L i - s i) Filter.atTop Filter.atTop)
    (A : ℕ → EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    let modelMetric : MetricSpace sphereCylinderRechart :=
      inducedMetricSpace (dihedralRechartedMetric ε (1 / 2) hε (by norm_num))
    let targetMetrics : ∀ _i : ℕ, MetricSpace
        (connectedSum projectiveThreeSpaceLift.{u} projectiveThreeSpaceLift.{u}).Carrier :=
      fun i => inducedMetricSpace (dihedralMetric ε (L i) hε (hL i))
    @DifferentialGeometry.Geometry.Metric.Approximation.PointedGHConverges
      (fun _ : ℕ =>
        (connectedSum projectiveThreeSpaceLift.{u} projectiveThreeSpaceLift.{u}).Carrier)
      targetMetrics sphereCylinderRechart modelMetric
      (fun i => dihedralCylinderMap (L i) (hL i) (s i) (A i)
        (sphereCylinderRechartDiffeomorph (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.northPole, 0)))
      (sphereCylinderRechartDiffeomorph (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.northPole, 0)) := by
  let : MetricSpace sphereCylinderRechart :=
    inducedMetricSpace (dihedralRechartedMetric ε (1 / 2) hε (by norm_num))
  let targetMetrics : ∀ _i : ℕ, MetricSpace
      (connectedSum projectiveThreeSpaceLift.{u} projectiveThreeSpaceLift.{u}).Carrier :=
    fun i => inducedMetricSpace (dihedralMetric ε (L i) hε (hL i))
  let : SigmaCompactSpace sphereCylinderRechart :=
    sphereCylinderRechartDiffeomorph.symm.toHomeomorph.isClosedEmbedding.sigmaCompactSpace
  refine ⟨riemannianMetricComplete_iff_inducedMetricSpace.mp
    (dihedralRechartedMetric_complete ε (1 / 2) hε (by norm_num)), ?_⟩
  intro R δ hδ hδR
  filter_upwards [Filter.Tendsto.eventually_ge_atTop hs (9 * R),
    Filter.Tendsto.eventually_ge_atTop hLs (9 * R)] with i hsi hLsi
  exact exists_dihedralCylinderPointedApprox ε (L i) (s i) R δ hε (hL i) hδ hδR hsi hLsi (A i)

end DifferentialGeometry.Geometry.Collapse
end
end DihedralCylinderLimit

section DihedralEndLimit
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff NNReal ENNReal
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace
attribute [local instance] dihedralEndSigma dihedralEndMetrizable dihedralEndRawConnected
open private edistOf_localPullMetric_le from DifferentialGeometry.Geometry.Metric.DistancePullback
open scoped EuclideanSpace
namespace DifferentialGeometry.Geometry.Collapse

theorem dihedralEndImage_contains_half (L : ℝ) (hL : 0 < L) (b : Bool)
    (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (q : (connectedSum projectiveThreeSpaceLift.{u} projectiveThreeSpaceLift.{u}).Carrier)
    (hq : (if b then L - dihedralAxis L q else dihedralAxis L q) < L / 2) :
    q ∈ dihedralEndMap L hL b A '' dihedralEndDomain L := by
  obtain ⟨p, hp, ht, haxis⟩ := exists_dihedralCanonicalLift q
  let t := if b then L - 2 * L * p.2 else 2 * L * p.2
  let z := sphereCylinderRechartDiffeomorph ((DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) A).symm p.1, t)
  have ht0 : 0 ≤ t := by
    dsimp [t]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> nlinarith [ht.1, ht.2]
  have htL : t < L / 2 := by
    rw [haxis L] at hq
    exact hq
  refine ⟨dihedralEndProjection z, ?_, ?_⟩
  · change dihedralEndHeight (dihedralEndProjection z) < L / 2
    rw [dihedralEndHeight_projection]
    change |t| < L / 2
    rwa [abs_of_nonneg ht0]
  · rw [dihedralEndMap_projection_formula]
    change dihedralStandardPresentation.proj
      ((DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) A) ((DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) A).symm p.1),
        (if b then L - t else t) / (2 * L)) = q
    rw [(DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) A).apply_symm_apply]
    have hfrac : (if b then L - t else t) / (2 * L) = p.2 := by
      dsimp [t]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        field_simp
      · simp only [↓reduceIte]
        field_simp
        ring
    rw [hfrac]
    exact hp
theorem dihedralEndTargetBall_image (ε L R : ℝ) (hε : 0 < ε) (hL : 0 < L)
    (b : Bool) (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (p : dihedralEndCarrier) (hR : 0 < R) (hmargin : dihedralEndHeight p + R ≤ L / 2) :
    riemannianBallOf (dihedralMetric.{u} ε L hε hL) (dihedralEndMap L hL b A p) R ⊆
      dihedralEndMap L hL b A '' dihedralEndDomain L := by
  have hp : p ∈ dihedralEndDomain L := by change dihedralEndHeight p < L / 2; linarith
  have haxis := dihedralEndMap_axis L hL b A p hp
  intro q hq
  have hd := (dihedralAxis_distance_le ε L hε hL (dihedralEndMap L hL b A p) q).trans_lt hq
  rw [haxis] at hd
  have hb := abs_lt.mp ((ENNReal.ofReal_lt_ofReal_iff hR).mp hd)
  apply dihedralEndImage_contains_half L hL b A q
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hb ⊢ <;> linarith [hb.1, hb.2]
private theorem dihedralEndMap_inner (ε L : ℝ) (hε : 0 < ε) (hL : 0 < L) (b : Bool)
    (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (z : dihedralEndCarrier) (v : TangentSpace (𝓡 3) z) :
    (dihedralMetric.{u} ε L hε hL).inner (dihedralEndMap.{u} L hL b A z)
      (mfderiv (𝓡 3) (𝓡 3) (dihedralEndMap.{u} L hL b A) z v)
      (mfderiv (𝓡 3) (𝓡 3) (dihedralEndMap.{u} L hL b A) z v) =
      (dihedralEndMetric ε hε).inner z v v := by
  have h := congrArg (fun g : SmoothRiemannianMetric (𝓡 3) dihedralEndCarrier =>
    g.inner z v v) (dihedralEndMap_metric_pullback.{u} ε L hε hL b A)
  rw [localPullMetric_inner (I := 𝓡 3) (J := 𝓡 3) _ _ _ z v v] at h
  exact h
theorem dihedralEnd_ball_edist_eq (ε L : ℝ) (hε : 0 < ε) (hL : 0 < L) (b : Bool)
    (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (p : dihedralEndCarrier) (r : ℝ≥0) (hr : 0 < r)
    (hmargin : dihedralEndHeight p + 3 * (r : ℝ) ≤ L / 2)
    (x y : dihedralEndCarrier) (hx : x ∈ riemannianBallOf (dihedralEndMetric ε hε) p r)
    (hy : y ∈ riemannianBallOf (dihedralEndMetric ε hε) p r) :
    riemannianEDistOf (dihedralEndMetric ε hε) x y =
      riemannianEDistOf (dihedralMetric.{u} ε L hε hL)
        (dihedralEndMap L hL b A x) (dihedralEndMap L hL b A y) := by
  let gM := dihedralEndMetric ε hε
  let gQ := dihedralMetric.{u} ε L hε hL
  have hrR : 0 < (r : ℝ) := hr
  have hp : dihedralEndHeight p < L / 2 := by linarith
  obtain ⟨jm, hjm, hsrc, htgt, hfun, hpm, hmetric, hballs⟩ :=
    exists_dihedralEndPointedMetricChart ε L hε hL b A p hp
  have hfn : (jm.toPartialEquiv : dihedralEndCarrier →
      (connectedSum projectiveThreeSpaceLift.{u} projectiveThreeSpaceLift.{u}).Carrier) =
      dihedralEndMap.{u} L hL b A := hfun
  have hsource : {z : dihedralEndCarrier | riemannianEDistOf gM p z <
      ENNReal.ofReal (3 * (r : ℝ))} ⊆ jm.source := by
    change riemannianBallOf gM p (3 * (r : ℝ)) ⊆ jm.source
    exact hballs (3 * (r : ℝ)) (by positivity) hmargin
  have htarget0 : riemannianBallOf gQ (jm p) (3 * (r : ℝ)) ⊆ jm.target := by
    rw [hfun, htgt]
    exact dihedralEndTargetBall_image ε L (3 * (r : ℝ)) hε hL b A p (by positivity) hmargin
  have htarget : {q : (connectedSum projectiveThreeSpaceLift.{u}
      projectiveThreeSpaceLift.{u}).Carrier | riemannianEDistOf gQ (jm p) q <
      ENNReal.ofReal (3 * (r : ℝ))} ⊆
      (jm : dihedralEndCarrier → _) '' jm.source := by
    change riemannianBallOf gQ (jm p) (3 * (r : ℝ)) ⊆
      (jm : dihedralEndCarrier → _) '' jm.source
    rw [jm.toPartialEquiv.image_source_eq_target]
    exact htarget0
  simpa only [hfun] using
    (DifferentialGeometry.Geometry.Metric.riemannianEDistOf_eq_of_localPullMetric_of_ball_subset
      gM gQ jm hjm hmetric p x y (r : ℝ) hrR hsource htarget hx hy)

theorem dihedralEnd_ball_image (ε L r : ℝ) (hε : 0 < ε) (hL : 0 < L) (b : Bool)
    (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (p : dihedralEndCarrier) (hr : 0 < r) (hmargin : dihedralEndHeight p + 3 * r ≤ L / 2) :
    dihedralEndMap.{u} L hL b A '' riemannianBallOf (dihedralEndMetric ε hε) p r =
      riemannianBallOf (dihedralMetric ε L hε hL) (dihedralEndMap L hL b A p) r := by
  let gM := dihedralEndMetric ε hε
  let gQ := dihedralMetric.{u} ε L hε hL
  have hp : dihedralEndHeight p < L / 2 := by linarith
  obtain ⟨jm, hjm, hsrc, htgt, hfun, hpm, hmetric, hballs⟩ :=
    exists_dihedralEndPointedMetricChart ε L hε hL b A p hp
  have hfn : (jm.toPartialEquiv : dihedralEndCarrier →
      (connectedSum projectiveThreeSpaceLift.{u} projectiveThreeSpaceLift.{u}).Carrier) =
      dihedralEndMap.{u} L hL b A := hfun
  have htarget : riemannianBallOf gQ (jm p) (3 * r) ⊆ jm.target := by
    rw [hfun, htgt]
    exact dihedralEndTargetBall_image ε L (3 * r) hε hL b A p (by positivity) hmargin
  have hinverse := DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorph.metric_upper_symm_of_metric_lower
    jm gM gQ (V := jm.source) (L := 1) (fun _q hq => hq)
    (fun z _hz v => by
      rw [one_pow, one_mul, hfn]
      exact (dihedralEndMap_inner.{u} ε L hε hL b A z v).symm.le)
  have hsource : riemannianClosedBallOf gQ (jm p) (2 * r) ⊆ jm.symm.source := by
    intro z hz
    apply htarget
    exact hz.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
  have hupper (z : (connectedSum projectiveThreeSpaceLift.{u}
      projectiveThreeSpaceLift.{u}).Carrier) (hz : z ∈ riemannianClosedBallOf gQ (jm p) (2 * r))
      (v : TangentSpace (𝓡 3) z) :
      gM.inner (jm.symm z) (mfderiv (𝓡 3) (𝓡 3) jm.symm z v)
        (mfderiv (𝓡 3) (𝓡 3) jm.symm z v) ≤ 1 ^ 2 * gQ.inner z v v := by
    apply hinverse z
    have hz' := hsource hz
    change z ∈ jm.target at hz'
    rw [htgt, ← hfun, ← hsrc] at hz'
    exact hz'
  have himage : (jm : dihedralEndCarrier → _) '' riemannianBallOf gM p r =
      riemannianBallOf gQ (jm p) r := by
    apply Set.Subset.antisymm
    · rintro q ⟨z, hz, rfl⟩
      have hd := edistOf_localPullMetric_le gQ jm hjm p z
      rw [hmetric] at hd
      exact hd.trans_lt hz
    · intro q hq
      have hqt : q ∈ jm.target := htarget
        (hq.trans ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)))
      have hq2 : riemannianEDistOf gQ (jm p) q < ENNReal.ofReal (2 * r) :=
        hq.trans ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
      have hi := Metric.Comparison.edistOf_map_le_of_metric_upper_on_ball gQ gM jm.symm (jm p) q
        (by positivity : 0 < 2 * r) (by norm_num : (0 : ℝ) < 1) hsource hupper hq2
      have hip : jm.symm.toPartialEquiv (jm.toPartialEquiv p) = p := jm.left_inv hpm
      rw [hip, _root_.ENNReal.ofReal_one, one_mul] at hi
      exact ⟨jm.symm q, hi.trans_lt hq, jm.right_inv' hqt⟩
  simpa only [hfun] using himage
theorem exists_dihedralEndPointedApprox (ε L R δ : ℝ) (hε : 0 < ε) (hL : 0 < L)
    (b : Bool) (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (p : dihedralEndCarrier) (hδ : 0 < δ) (hδR : δ < R)
    (hmargin : dihedralEndHeight p + 9 * R ≤ L / 2) :
    let : MetricSpace dihedralEndCarrier := inducedMetricSpace (dihedralEndMetric ε hε)
    let _targetMetric : MetricSpace
        (connectedSum projectiveThreeSpaceLift.{u} projectiveThreeSpaceLift.{u}).Carrier :=
      inducedMetricSpace (dihedralMetric ε L hε hL)
    @Nonempty (DifferentialGeometry.Geometry.Metric.Approximation.PointedBallApprox (dihedralEndMap.{u} L hL b A p) p R δ) := by
  let gM := dihedralEndMetric ε hε
  let gQ := dihedralMetric.{u} ε L hε hL
  let : MetricSpace dihedralEndCarrier := inducedMetricSpace gM
  let _targetMetric : MetricSpace
      (connectedSum projectiveThreeSpaceLift.{u} projectiveThreeSpaceLift.{u}).Carrier :=
    inducedMetricSpace gQ
  let F := dihedralEndMap.{u} L hL b A
  have hR : 0 < R := hδ.trans hδR
  have hdist (x y : dihedralEndCarrier)
      (hx : dist x p ≤ 2 * R) (hy : dist y p ≤ 2 * R) : dist (F x) (F y) = dist x y := by
    have hxB : x ∈ riemannianBallOf gM p (3 * R) := by
      rw [← inducedMetricSpace_ball gM p]
      exact lt_of_le_of_lt hx (by linarith)
    have hyB : y ∈ riemannianBallOf gM p (3 * R) := by
      rw [← inducedMetricSpace_ball gM p]
      exact lt_of_le_of_lt hy (by linarith)
    have he := dihedralEnd_ball_edist_eq ε L hε hL b A p ⟨3 * R, by positivity⟩
      (by change 0 < 3 * R; positivity)
      (by change dihedralEndHeight p + 3 * (3 * R) ≤ L / 2; nlinarith) x y hxB hyB
    exact congrArg ENNReal.toReal he.symm
  have himage : F '' Metric.ball p (2 * R) = Metric.ball (F p) (2 * R) := by
    rw [inducedMetricSpace_ball gM p, inducedMetricSpace_ball gQ (F p)]
    exact dihedralEnd_ball_image ε L (2 * R) hε hL b A p (by positivity) (by linarith)
  let f : DifferentialGeometry.Geometry.Metric.Approximation.PointedBallApprox p (F p) (2 * R) (δ / 4) := {
    error_pos := by positivity
    error_lt_radius := by linarith
    toFun := fun x => F x
    basepoint := rfl
    distortion := fun x y => by
      rw [hdist x y x.property y.property, sub_self, abs_zero]
      positivity
    coverage := fun y hy => by
      have hyB : y ∈ Metric.ball (F p) (2 * R) := by rw [Metric.mem_ball]; linarith
      rw [← himage] at hyB
      obtain ⟨x, hx, heq⟩ := hyB
      refine ⟨⟨x, le_of_lt hx⟩, ?_⟩
      change dist y (F x) < δ / 4
      rw [heq, dist_self]
      positivity }
  have hrev := f.quasiInverse (s := R) (by linarith) (by linarith)
  have hfour : 4 * (δ / 4) = δ := by ring
  rw [hfour] at hrev
  exact ⟨hrev⟩
theorem dihedralEnd_pointedGH (ε : ℝ) (hε : 0 < ε) (L c : ℕ → ℝ) (hL : ∀ i, 0 < L i)
    (b : Bool) (σ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (cInf : ℝ)
    (hLt : Filter.Tendsto L Filter.atTop Filter.atTop)
    (hc : Filter.Tendsto c Filter.atTop (nhds cInf))
    (A : ℕ → EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    let modelMetric : MetricSpace dihedralEndCarrier := inducedMetricSpace (dihedralEndMetric ε hε)
    let targetMetrics : ∀ _i : ℕ, MetricSpace
        (connectedSum projectiveThreeSpaceLift.{u} projectiveThreeSpaceLift.{u}).Carrier :=
      fun i => inducedMetricSpace (dihedralMetric ε (L i) hε (hL i))
    @DifferentialGeometry.Geometry.Metric.Approximation.PointedGHConverges
      (fun _i : ℕ =>
        (connectedSum projectiveThreeSpaceLift.{u} projectiveThreeSpaceLift.{u}).Carrier)
      targetMetrics dihedralEndCarrier modelMetric
      (fun i => dihedralEndMap (L i) (hL i) b (A i)
        (dihedralEndProjection (sphereCylinderRechartDiffeomorph (σ, c i))))
      (dihedralEndProjection (sphereCylinderRechartDiffeomorph (σ, cInf))) := by
  let modelMetric : MetricSpace dihedralEndCarrier := inducedMetricSpace (dihedralEndMetric ε hε)
  let targetMetrics : ∀ _i : ℕ, MetricSpace
      (connectedSum projectiveThreeSpaceLift.{u} projectiveThreeSpaceLift.{u}).Carrier :=
    fun i => inducedMetricSpace (dihedralMetric ε (L i) hε (hL i))
  let p : ℝ → dihedralEndCarrier := fun t =>
    dihedralEndProjection (sphereCylinderRechartDiffeomorph (σ, t))
  have hp : Continuous p :=
    (dihedralEndProjection_localDiffeomorph.contMDiff.continuous.comp
      sphereCylinderRechartDiffeomorph.continuous).comp (continuous_const.prodMk continuous_id)
  have hpc : Filter.Tendsto (fun i => p (c i)) Filter.atTop (nhds (p cInf)) :=
    (hp.tendsto cInf).comp hc
  have hHt : Filter.Tendsto (fun i => dihedralEndHeight (p (c i))) Filter.atTop
      (nhds (dihedralEndHeight (p cInf))) :=
    (dihedralEndHeight_continuous.tendsto (p cInf)).comp hpc
  have hdist : Filter.Tendsto (fun i => dist (p (c i)) (p cInf)) Filter.atTop (nhds 0) :=
    tendsto_iff_dist_tendsto_zero.mp hpc
  refine ⟨riemannianMetricComplete_iff_inducedMetricSpace.mp (dihedralEndMetric_complete ε hε), ?_⟩
  intro R δ hδ hδR
  filter_upwards [Filter.Tendsto.eventually_ge_atTop hLt
      (2 * (dihedralEndHeight (p cInf) + 1 + 9 * R)),
    hHt.eventually (eventually_lt_nhds (by linarith :
      dihedralEndHeight (p cInf) < dihedralEndHeight (p cInf) + 1)),
    hdist.eventually (eventually_lt_nhds (by positivity : (0 : ℝ) < δ / 4))] with i hiL hiH hiD
  let _currentMetric : MetricSpace
      (connectedSum projectiveThreeSpaceLift.{u} projectiveThreeSpaceLift.{u}).Carrier :=
    targetMetrics i
  obtain ⟨f⟩ := exists_dihedralEndPointedApprox ε (L i) R (δ / 2) hε (hL i) b (A i)
    (p (c i)) (by positivity) (by linarith) (by linarith)
  have hE : δ / 2 + 2 * dist (p (c i)) (p cInf) < δ := by linarith
  let repaired := f.repairTarget (p cInf) dist_nonneg le_rfl (hE.trans hδR)
  exact ⟨repaired.enlargeError hE.le hδR⟩
def dihedralEndLimitPartial (L : ℝ) (hL : 0 < L) (b : Bool)
    (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (σ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (s : ℝ) :
    PartialDiffeomorph (𝓡 3) (𝓡 3) dihedralEndCarrier
      (connectedSum projectiveThreeSpaceLift.{u} projectiveThreeSpaceLift.{u}).Carrier ∞ :=
  Classical.choose (exists_dihedralEndMovingPartial.{u} L hL b A σ s)
theorem dihedralEndLimitPartial_spec (L : ℝ) (hL : 0 < L) (b : Bool)
    (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (σ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (s : ℝ) :
    (dihedralEndLimitPartial.{u} L hL b A σ s).source = dihedralEndMovingDomain L σ s ∧
    (dihedralEndLimitPartial.{u} L hL b A σ s).target =
      dihedralEndMovingMap L hL b A σ s '' dihedralEndMovingDomain L σ s ∧
    (dihedralEndLimitPartial.{u} L hL b A σ s : dihedralEndCarrier → _) =
      dihedralEndMovingMap L hL b A σ s :=
  Classical.choose_spec (exists_dihedralEndMovingPartial.{u} L hL b A σ s)
theorem dihedralEndLimitPartial_pullback_on (ε L : ℝ) (hε : 0 < ε) (hL : 0 < L) (b : Bool)
    (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (σ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (s : ℝ)
    (U : TopologicalSpace.Opens dihedralEndCarrier)
    (hU : (U : Set dihedralEndCarrier) ⊆ (dihedralEndLimitPartial.{u} L hL b A σ s).source) :
    DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn (dihedralEndLimitPartial.{u} L hL b A σ s) U hU
      (dihedralMetric ε L hε hL) =
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (dihedralEndMetric ε hε)
        (dihedralOddShearDiffeomorph σ s)).restrictOpen U := by
  let jm := dihedralEndLimitPartial.{u} L hL b A σ s
  have hfn : (jm.toPartialEquiv : dihedralEndCarrier →
      (connectedSum projectiveThreeSpaceLift.{u} projectiveThreeSpaceLift.{u}).Carrier) =
      dihedralEndMovingMap.{u} L hL b A σ s := (dihedralEndLimitPartial_spec.{u} L hL b A σ s).2.2
  have hjm : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (jm : dihedralEndCarrier → _) := by
    rw [hfn]
    exact dihedralEndMovingMap_localDiffeomorph L hL b A σ s
  have hmetric : localPullMetric (dihedralMetric ε L hε hL) jm hjm =
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (dihedralEndMetric ε hε)
        (dihedralOddShearDiffeomorph σ s) := by
    simpa only [hfn] using dihedralEndMovingMap_metric_pullback.{u} ε L hε hL b A σ s
  apply SmoothRiemannianMetric.ext_inner
  intro z v w
  rw [DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn_inner, SmoothRiemannianMetric.restrictOpen_inner]
  have h := congrArg (fun g : SmoothRiemannianMetric (𝓡 3) dihedralEndCarrier =>
    g.inner (z : dihedralEndCarrier) v w) hmetric
  rw [localPullMetric_inner (I := 𝓡 3) (J := 𝓡 3) _ jm hjm (z : dihedralEndCarrier) v w] at h
  exact h
theorem dihedralEndShear_metricCInfConvergence (ε : ℝ) (hε : 0 < ε)
    (σ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (s : ℕ → ℝ)
    (hs : Filter.Tendsto s Filter.atTop (nhds 0)) :
    DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts
      (fun i => DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (dihedralEndMetric ε hε)
        (dihedralOddShearDiffeomorph σ (s i)))
      (dihedralEndMetric ε hε) (dihedralEndMetric ε hε) := by
  intro K hK k δ hδ
  have ht := dihedralOddShear_metric_convergence ε hε σ s hs (dihedralEndMetric ε hε) K hK k
  exact Filter.eventually_atTop.mp (ht.eventually (eventually_lt_nhds hδ))
theorem exists_dihedralEnd_nativeCharts (ε : ℝ) (hε : 0 < ε) (L c : ℕ → ℝ) (hL : ∀ i, 0 < L i)
    (b : Bool) (σ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (cInf : ℝ)
    (hLt : Filter.Tendsto L Filter.atTop Filter.atTop)
    (hc : Filter.Tendsto c Filter.atTop (nhds cInf))
    (A : ℕ → EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    let : MetricSpace dihedralEndCarrier := inducedMetricSpace (dihedralEndMetric ε hε)
    ∃ jm : ∀ _i, PartialDiffeomorph (𝓡 3) (𝓡 3) dihedralEndCarrier
        (connectedSum projectiveThreeSpaceLift.{u} projectiveThreeSpaceLift.{u}).Carrier ∞,
      (∀ i, jm i (dihedralEndProjection (sphereCylinderRechartDiffeomorph (σ, cInf))) =
        dihedralEndMap (L i) (hL i) b (A i)
          (dihedralEndProjection (sphereCylinderRechartDiffeomorph (σ, c i)))) ∧
      ∀ r : ℝ, 0 < r → ∃ i0 : ℕ,
        ∃ hsub : ∀ l, ((⟨Metric.ball
          (dihedralEndProjection (sphereCylinderRechartDiffeomorph (σ, cInf))) r,
            Metric.isOpen_ball⟩ : TopologicalSpace.Opens dihedralEndCarrier) :
              Set dihedralEndCarrier)
              ⊆ (jm (l + i0)).source,
        ∀ K : Set (⟨Metric.ball
          (dihedralEndProjection (sphereCylinderRechartDiffeomorph (σ, cInf))) r,
            Metric.isOpen_ball⟩ : TopologicalSpace.Opens dihedralEndCarrier),
          IsCompact K → DifferentialGeometry.Geometry.Metric.Convergence.MetricCPConvergenceOn K 1
            (fun l => DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn (jm (l + i0)) _ (hsub l)
              (dihedralMetric ε (L (l + i0)) hε (hL (l + i0))))
            ((dihedralEndMetric ε hε).restrictOpen _)
            ((dihedralEndMetric ε hε).restrictOpen _) := by
  let : MetricSpace dihedralEndCarrier := inducedMetricSpace (dihedralEndMetric ε hε)
  let : ProperSpace dihedralEndCarrier :=
    inducedMetricSpace_properSpace_of_riemannianMetricComplete (dihedralEndMetric_complete ε hε)
  let : SecondCountableTopology dihedralEndCarrier :=
    EMetric.secondCountable_of_sigmaCompact dihedralEndCarrier
  let p := dihedralEndProjection (sphereCylinderRechartDiffeomorph (σ, cInf))
  let s : ℕ → ℝ := fun i => c i - cInf
  have hs : Filter.Tendsto s Filter.atTop (nhds 0) := by
    simpa only [s, sub_self] using hc.sub
      (tendsto_const_nhds : Filter.Tendsto (fun _i : ℕ => cInf) Filter.atTop (nhds cInf))
  let jm (i : ℕ) := dihedralEndLimitPartial.{u} (L i) (hL i) b (A i) σ (s i)
  have hanchor (i : ℕ) : jm i p =
      dihedralEndMap (L i) (hL i) b (A i)
        (dihedralEndProjection (sphereCylinderRechartDiffeomorph (σ, c i))) := by
    have hfn := (dihedralEndLimitPartial_spec.{u} (L i) (hL i) b (A i) σ (s i)).2.2
    calc
      _ = dihedralEndMovingMap (L i) (hL i) b (A i) σ (s i) p := congrFun hfn p
      _ = _ := by
        change dihedralEndMap (L i) (hL i) b (A i)
          (dihedralOddShearDiffeomorph σ (c i - cInf)
            (dihedralEndProjection (sphereCylinderRechartDiffeomorph (σ, cInf)))) = _
        have hshear :
            dihedralOddShearDiffeomorph σ (c i - cInf)
              (dihedralEndProjection (sphereCylinderRechartDiffeomorph (σ, cInf))) =
            dihedralEndProjection
              (sphereCylinderRechartDiffeomorph (σ, cInf + (c i - cInf))) := by
          apply dihedralOddShearDiffeomorph_anchor
        have ht : cInf + (c i - cInf) = c i := by ring
        exact congrArg (dihedralEndMap (L i) (hL i) b (A i))
          (hshear.trans (congrArg (fun t : ℝ =>
            dihedralEndProjection (sphereCylinderRechartDiffeomorph (σ, t))) ht))
  refine ⟨jm, hanchor, ?_⟩
  intro r hr
  let U : TopologicalSpace.Opens dihedralEndCarrier := ⟨Metric.ball p r, Metric.isOpen_ball⟩
  let : LocallyCompactSpace dihedralEndCarrier := inferInstance
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  let : SecondCountableTopology U := inferInstance
  let : SigmaCompactSpace U := sigmaCompactSpace_of_locallyCompact_secondCountable
  have hsmall : ∀ᶠ i in Filter.atTop, |s i| < 1 := by
    have h := (continuous_abs.tendsto (0 : ℝ)).comp hs
    exact h.eventually (by
      simpa only [abs_zero] using eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
  have hlarge := Filter.Tendsto.eventually_ge_atTop hLt (2 * (dihedralEndHeight p + r + 1))
  obtain ⟨i0, hi0⟩ := Filter.eventually_atTop.mp (hlarge.and hsmall)
  have hsub : ∀ l, (U : Set dihedralEndCarrier) ⊆ (jm (l + i0)).source := by
    intro l x hx
    have hbounds := hi0 (l + i0) (by omega)
    change x ∈ (dihedralEndLimitPartial.{u} (L (l + i0)) (hL (l + i0)) b (A (l + i0))
      σ (s (l + i0))).source
    rw [(dihedralEndLimitPartial_spec.{u} (L (l + i0)) (hL (l + i0)) b (A (l + i0))
      σ (s (l + i0))).1]
    apply dihedralEndMovingDomain_ball_subset ε (L (l + i0)) r hε σ (s (l + i0)) p hr
      (by linarith [hbounds.1, hbounds.2])
    change x ∈ Metric.ball p r at hx
    rwa [inducedMetricSpace_ball (dihedralEndMetric ε hε) p] at hx
  refine ⟨i0, hsub, ?_⟩
  intro K hK
  have hshift : StrictMono (fun l : ℕ => l + i0) := by
    intro i j hij
    exact Nat.add_lt_add_right hij i0
  have hconv := ((dihedralEndShear_metricCInfConvergence ε hε σ s hs).comp_subseq hshift).restrictOpen U
  have heq : (fun l => DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn (jm (l + i0)) U (hsub l)
        (dihedralMetric ε (L (l + i0)) hε (hL (l + i0)))) =
      (fun l => (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (dihedralEndMetric ε hε)
        (dihedralOddShearDiffeomorph σ (s (l + i0)))).restrictOpen U) := by
    funext l
    exact dihedralEndLimitPartial_pullback_on ε (L (l + i0)) hε (hL (l + i0)) b (A (l + i0))
      σ (s (l + i0)) U (hsub l)
  rw [heq]
  exact hconv K hK 1

end DifferentialGeometry.Geometry.Collapse
end
end DihedralEndLimit

namespace DifferentialGeometry.Geometry.Collapse

def dihedralInteriorPartial (ε L : ℝ) (hε : 0 < ε) (hL : 0 < L)
    (s : ℝ) (hs : 0 < s) (hsL : s < L)
    (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    PartialDiffeomorph (𝓡 3) (𝓡 3) sphereCylinderRechart
      (connectedSum projectiveThreeSpaceLift.{u} projectiveThreeSpaceLift.{u}).Carrier ∞ :=
  Classical.choose (exists_dihedralCylinderPointedMetricChart.{u} ε L hε hL s hs hsL A)
theorem dihedralInteriorPartial_data (ε L : ℝ) (hε : 0 < ε) (hL : 0 < L)
    (s : ℝ) (hs : 0 < s) (hsL : s < L)
    (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    ∃ hjm : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞
        (dihedralInteriorPartial.{u} ε L hε hL s hs hsL A : sphereCylinderRechart → _),
      (dihedralInteriorPartial.{u} ε L hε hL s hs hsL A : sphereCylinderRechart → _) =
        dihedralCylinderMap.{u} L hL s A ∧
      localPullMetric (dihedralMetric.{u} ε L hε hL)
        (dihedralInteriorPartial.{u} ε L hε hL s hs hsL A) hjm =
        dihedralRechartedMetric ε (1 / 2) hε (by norm_num) ∧
      ∀ R : ℝ, 0 < R → R ≤ s → R ≤ L - s →
        riemannianBallOf (dihedralRechartedMetric ε (1 / 2) hε (by norm_num))
          (sphereCylinderRechartDiffeomorph (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.northPole, 0)) R ⊆
            (dihedralInteriorPartial.{u} ε L hε hL s hs hsL A).source := by
  obtain ⟨hjm, _hsrc, _htgt, hfun, _hn, hmetric, hballs⟩ :=
    Classical.choose_spec (exists_dihedralCylinderPointedMetricChart.{u} ε L hε hL s hs hsL A)
  exact ⟨hjm, hfun, hmetric, hballs⟩
theorem dihedralInteriorPartial_pullback_on (ε L : ℝ) (hε : 0 < ε) (hL : 0 < L)
    (s : ℝ) (hs : 0 < s) (hsL : s < L)
    (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (U : TopologicalSpace.Opens sphereCylinderRechart)
    (hU : (U : Set sphereCylinderRechart) ⊆
      (dihedralInteriorPartial.{u} ε L hε hL s hs hsL A).source) :
    DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn (dihedralInteriorPartial.{u} ε L hε hL s hs hsL A) U hU
      (dihedralMetric.{u} ε L hε hL) =
      (dihedralRechartedMetric ε (1 / 2) hε (by norm_num)).restrictOpen U := by
  obtain ⟨hjm, _hfun, hmetric, _hballs⟩ := dihedralInteriorPartial_data.{u} ε L hε hL s hs hsL A
  rw [← hmetric]
  apply SmoothRiemannianMetric.ext_inner
  intro z v w
  rw [DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn_inner, SmoothRiemannianMetric.restrictOpen_inner,
    localPullMetric_inner (I := 𝓡 3) (J := 𝓡 3)
    _ _ hjm (z : sphereCylinderRechart) v w]

theorem dihedralInterior_nativeCharts : (∀ (ε : ℝ) (hε : 0 < ε) (L s : ℕ → ℝ) (hL : ∀ i, 0 < L i),
  (∀ i, 0 < s i) → (∀ i, s i < L i) →
  Filter.Tendsto s Filter.atTop Filter.atTop →
  Filter.Tendsto (fun i => L i - s i) Filter.atTop Filter.atTop →
  ∀ A : ℕ → EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
  let : MetricSpace sphereCylinderRechart :=
    inducedMetricSpace (dihedralRechartedMetric ε (1 / 2) hε (by norm_num))
  ∃ jm : ∀ _i, PartialDiffeomorph (𝓡 3) (𝓡 3) sphereCylinderRechart
    (connectedSum projectiveThreeSpaceLift.{u} projectiveThreeSpaceLift.{u}).Carrier ∞,
    (∀ i, jm i (sphereCylinderRechartDiffeomorph (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.northPole, 0)) =
      dihedralCylinderMap (L i) (hL i) (s i) (A i)
        (sphereCylinderRechartDiffeomorph (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.northPole, 0))) ∧
    ∀ r : ℝ, 0 < r → ∃ i0 : ℕ,
    ∃ hsub : ∀ l, ((⟨Metric.ball
      (sphereCylinderRechartDiffeomorph (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.northPole, 0)) r,
        Metric.isOpen_ball⟩ : TopologicalSpace.Opens sphereCylinderRechart) :
          Set sphereCylinderRechart)
          ⊆ (jm (l + i0)).source,
    ∀ K : Set (⟨Metric.ball
      (sphereCylinderRechartDiffeomorph (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.northPole, 0)) r,
        Metric.isOpen_ball⟩ : TopologicalSpace.Opens sphereCylinderRechart),
    IsCompact K → DifferentialGeometry.Geometry.Metric.Convergence.MetricCPConvergenceOn K 1
      (fun l => DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn (jm (l + i0)) _ (hsub l)
        (dihedralMetric ε (L (l + i0)) hε (hL (l + i0))))
      ((dihedralRechartedMetric ε (1 / 2) hε (by norm_num)).restrictOpen _)
      ((dihedralRechartedMetric ε (1 / 2) hε (by norm_num)).restrictOpen _)) := by
  intro ε hε L s hL hs hsL hst hLst A
  let : MetricSpace sphereCylinderRechart :=
    inducedMetricSpace (dihedralRechartedMetric ε (1 / 2) hε (by norm_num))
  let jm (i : ℕ) := dihedralInteriorPartial.{u} ε (L i) hε (hL i) (s i) (hs i) (hsL i) (A i)
  let n := sphereCylinderRechartDiffeomorph (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.northPole, 0)
  have hanchor (i : ℕ) : jm i n = dihedralCylinderMap (L i) (hL i) (s i) (A i) n :=
    congrFun (Classical.choose_spec (dihedralInteriorPartial_data.{u} ε (L i) hε (hL i)
      (s i) (hs i) (hsL i) (A i))).1 n
  refine ⟨jm, hanchor, ?_⟩
  intro r hr
  obtain ⟨i0, hi0⟩ := Filter.eventually_atTop.mp
    ((Filter.Tendsto.eventually_ge_atTop hst r).and
      (Filter.Tendsto.eventually_ge_atTop hLst r))
  let U : TopologicalSpace.Opens sphereCylinderRechart := ⟨Metric.ball n r, Metric.isOpen_ball⟩
  have hsub : ∀ l, (U : Set sphereCylinderRechart) ⊆ (jm (l + i0)).source := by
    intro l x hx
    have hb := hi0 (l + i0) (by omega)
    have hballs := (Classical.choose_spec
      (dihedralInteriorPartial_data.{u} ε (L (l + i0)) hε (hL (l + i0)) (s (l + i0))
        (hs (l + i0)) (hsL (l + i0)) (A (l + i0)))).2.2
    apply hballs r hr hb.1 hb.2
    change x ∈ Metric.ball n r at hx
    rwa [inducedMetricSpace_ball (dihedralRechartedMetric ε (1 / 2) hε (by norm_num)) n] at hx
  refine ⟨i0, hsub, ?_⟩
  intro K _hK δ hδ
  refine ⟨0, ?_⟩
  intro l _hl
  have heq := dihedralInteriorPartial_pullback_on.{u} ε (L (l + i0)) hε (hL (l + i0))
    (s (l + i0)) (hs (l + i0)) (hsL (l + i0)) (A (l + i0))
    ⟨Metric.ball n r, Metric.isOpen_ball⟩ (hsub l)
  dsimp only [jm]
  rw [heq, DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.metricDerivNormSupOn_self]
  exact hδ

theorem dihedralAxisRange (L : ℝ) (hL : 0 < L)
    (x : (connectedSum projectiveThreeSpaceLift.{u} projectiveThreeSpaceLift.{u}).Carrier) :
    0 ≤ dihedralAxis L x ∧ dihedralAxis L x ≤ L := by
  obtain ⟨p, _hp, ht, ha⟩ := exists_dihedralCanonicalLift x
  rw [ha L]
  constructor <;> nlinarith [ht.1, ht.2]
theorem dihedralMarginSubsequence (L : ℕ → ℝ) (hL : ∀ i, 0 < L i)
    (z : ℕ → (connectedSum projectiveThreeSpaceLift.{u}
      projectiveThreeSpaceLift.{u}).Carrier) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      (Tendsto (fun i => dihedralAxis (L (k i)) (z (k i))) atTop atTop ∧
        Tendsto (fun i => L (k i) - dihedralAxis (L (k i)) (z (k i))) atTop atTop ∨
      ∃ c : ℝ, 0 ≤ c ∧ Tendsto (fun i =>
        min (dihedralAxis (L (k i)) (z (k i)))
          (L (k i) - dihedralAxis (L (k i)) (z (k i)))) atTop (nhds c)) := by
  let m (i : ℕ) := min (dihedralAxis (L i) (z i)) (L i - dihedralAxis (L i) (z i))
  have hm : ∀ i, 0 ≤ m i := by
    intro i
    obtain ⟨h0, h1⟩ := dihedralAxisRange (L i) (hL i) (z i)
    exact le_min h0 (sub_nonneg.mpr h1)
  obtain ⟨k, hk, hd | hf⟩ := DifferentialGeometry.Topology.exists_strictMono_extraction_tendsto_atTop_or_tendsto_nhds (f := m) hm
  · refine ⟨k, hk, Or.inl ⟨?_, ?_⟩⟩
    · exact tendsto_atTop_mono (fun i => min_le_left _ _) hd
    · exact tendsto_atTop_mono (fun i => min_le_right _ _) hd
  · exact ⟨k, hk, Or.inr hf⟩

theorem dihedralCanonicalFrames (L : ℝ) (hL : 0 < L)
    (x : (connectedSum projectiveThreeSpaceLift.{u} projectiveThreeSpaceLift.{u}).Carrier)
    (σ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      dihedralCylinderMap L hL (dihedralAxis L x) A
        (sphereCylinderRechartDiffeomorph (σ, 0)) = x ∧
      ∀ b : Bool, dihedralEndMap L hL b A
        (dihedralEndProjection (sphereCylinderRechartDiffeomorph
          (σ, if b then L - dihedralAxis L x else dihedralAxis L x))) = x := by
  obtain ⟨p, hp, _ht, ha⟩ := exists_dihedralCanonicalLift x
  obtain ⟨A, hA⟩ := DifferentialGeometry.Geometry.Metric.exists_linearIsometry_sphereDiffeo_eq σ p.1
  have hdiv : dihedralAxis L x / (2 * L) = p.2 := by
    rw [ha L]
    field_simp
  have hpres : dihedralStandardPresentation.proj p = x := hp
  refine ⟨A, ?_, ?_⟩
  · have hphys := dihedralCylinderPhysical_formula L hL (dihedralAxis L x) A
      (sphereCylinderRechartDiffeomorph (σ, 0))
    have hz : dihedralCylinderPhysicalDiffeo L hL (dihedralAxis L x) A
        (sphereCylinderRechartDiffeomorph (σ, 0)) = sphereCylinderRechartDiffeomorph p := by
      apply sphereCylinderRechartDiffeomorph.symm.injective
      change sphereCylinderRechartDiffeomorph.symm
        (dihedralCylinderPhysicalDiffeo L hL (dihedralAxis L x) A
          (sphereCylinderRechartDiffeomorph (σ, 0))) =
        sphereCylinderRechartDiffeomorph.symm (sphereCylinderRechartDiffeomorph p)
      rw [hphys, sphereCylinderRechartDiffeomorph.symm_apply_apply]
      change ((DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) A) σ, (dihedralAxis L x + 0) / (2 * L)) = p
      rw [hA, add_zero, hdiv]
    change dihedralProjection _ = x
    rw [hz]
    exact hp
  · intro b
    rw [dihedralEndMap_projection_formula, hA]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [hdiv]
      exact hpres
    · rw [sub_sub_cancel, hdiv]
      exact hpres

theorem dihedralMovingPointClassification (L : ℕ → ℝ) (hL : ∀ i, 0 < L i)
    (z : ℕ → (connectedSum projectiveThreeSpaceLift.{u}
      projectiveThreeSpaceLift.{u}).Carrier) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      (Tendsto (fun i => dihedralAxis (L (k i)) (z (k i))) atTop atTop ∧
        Tendsto (fun i => L (k i) - dihedralAxis (L (k i)) (z (k i))) atTop atTop ∨
      ∃ b : Bool, ∃ c : ℝ, 0 ≤ c ∧ Tendsto (fun i =>
        if b then L (k i) - dihedralAxis (L (k i)) (z (k i))
        else dihedralAxis (L (k i)) (z (k i))) atTop (nhds c)) := by
  obtain ⟨k, hk, hd | hf⟩ := dihedralMarginSubsequence L hL z
  · exact ⟨k, hk, Or.inl hd⟩
  · obtain ⟨c, hc, ht⟩ := hf
    obtain ⟨b, q, hq, _heq, hb⟩ := DifferentialGeometry.Topology.Sequences.tendsto_min_subsequence
      (fun i => dihedralAxis (L (k i)) (z (k i)))
      (fun i => L (k i) - dihedralAxis (L (k i)) (z (k i))) c ht
    exact ⟨k ∘ q, hk.comp hq, Or.inr ⟨b, c, hc, hb⟩⟩
theorem dihedralMovingFrames (L : ℕ → ℝ) (hL : ∀ i, 0 < L i)
    (z : ℕ → (connectedSum projectiveThreeSpaceLift.{u}
      projectiveThreeSpaceLift.{u}).Carrier)
    (σ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ A : ℕ → EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      (∀ i, dihedralCylinderMap (L i) (hL i) (dihedralAxis (L i) (z i)) (A i)
        (sphereCylinderRechartDiffeomorph (σ, 0)) = z i) ∧
      ∀ (i : ℕ) (b : Bool), dihedralEndMap (L i) (hL i) b (A i)
        (dihedralEndProjection (sphereCylinderRechartDiffeomorph
          (σ, if b then L i - dihedralAxis (L i) (z i) else dihedralAxis (L i) (z i)))) = z i := by
  choose A hA using fun i => dihedralCanonicalFrames (L i) (hL i) (z i) σ
  exact ⟨A, fun i => (hA i).1, fun i => (hA i).2⟩

attribute [local instance] dihedralEndSigma dihedralEndMetrizable dihedralEndRawConnected

theorem dihedralMovingGH :
  ∀ (ε : ℝ) (hε : 0 < ε) (L : ℕ → ℝ) (hL : ∀ i, 0 < L i),
    Tendsto L atTop atTop →
    ∀ z : ℕ → (connectedSum projectiveThreeSpaceLift.{u}
      projectiveThreeSpaceLift.{u}).Carrier,
    ∃ k : ℕ → ℕ, StrictMono k ∧
      (@DifferentialGeometry.Geometry.Metric.Approximation.PointedGHConverges
        (fun _i : ℕ => (connectedSum projectiveThreeSpaceLift.{u}
          projectiveThreeSpaceLift.{u}).Carrier)
        (fun i => inducedMetricSpace (dihedralMetric ε (L (k i)) hε (hL (k i))))
        sphereCylinderRechart
        (inducedMetricSpace (dihedralRechartedMetric ε (1 / 2) hε (by norm_num)))
        (fun i => z (k i))
        (sphereCylinderRechartDiffeomorph (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.northPole, 0)) ∨
      ∃ c : ℝ, 0 ≤ c ∧ @DifferentialGeometry.Geometry.Metric.Approximation.PointedGHConverges
        (fun _i : ℕ => (connectedSum projectiveThreeSpaceLift.{u}
          projectiveThreeSpaceLift.{u}).Carrier)
        (fun i => inducedMetricSpace (dihedralMetric ε (L (k i)) hε (hL (k i))))
        dihedralEndCarrier (inducedMetricSpace (dihedralEndMetric ε hε))
        (fun i => z (k i))
        (dihedralEndProjection
          (sphereCylinderRechartDiffeomorph (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.northPole, c)))) := by
  intro ε hε L hL hLt z
  obtain ⟨k, hk, hd | hf⟩ := dihedralMovingPointClassification L hL z
  · obtain ⟨A, hA, _hEnd⟩ := dihedralMovingFrames (fun i => L (k i))
      (fun i => hL (k i)) (fun i => z (k i)) DifferentialGeometry.Topology.ThreeManifold.GraphManifold.northPole
    have hg := dihedralCylinder_pointedGH.{u} ε hε (fun i => L (k i))
      (fun i => dihedralAxis (L (k i)) (z (k i))) (fun i => hL (k i)) hd.1 hd.2 A
    have heq : (fun i => dihedralCylinderMap (L (k i)) (hL (k i))
        (dihedralAxis (L (k i)) (z (k i))) (A i)
        (sphereCylinderRechartDiffeomorph (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.northPole, 0))) =
        (fun i => z (k i)) := funext hA
    dsimp only at hg
    rw [heq] at hg
    exact ⟨k, hk, Or.inl hg⟩
  · obtain ⟨b, c, hc, ht⟩ := hf
    obtain ⟨A, _hCylinder, hA⟩ := dihedralMovingFrames (fun i => L (k i))
      (fun i => hL (k i)) (fun i => z (k i)) DifferentialGeometry.Topology.ThreeManifold.GraphManifold.northPole
    have hg := dihedralEnd_pointedGH.{u} ε hε (fun i => L (k i))
      (fun i => if b then L (k i) - dihedralAxis (L (k i)) (z (k i))
        else dihedralAxis (L (k i)) (z (k i))) (fun i => hL (k i)) b
      DifferentialGeometry.Topology.ThreeManifold.GraphManifold.northPole c (hLt.comp hk.tendsto_atTop) ht A
    have heq : (fun i => dihedralEndMap (L (k i)) (hL (k i)) b (A i)
        (dihedralEndProjection (sphereCylinderRechartDiffeomorph
          (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.northPole,
            if b then L (k i) - dihedralAxis (L (k i)) (z (k i))
            else dihedralAxis (L (k i)) (z (k i)))))) = (fun i => z (k i)) :=
      funext (fun i => hA i b)
    dsimp only at hg
    rw [heq] at hg
    exact ⟨k, hk, Or.inr ⟨c, hc, hg⟩⟩

theorem dihedralMovingPointClassification_positive (L : ℕ → ℝ) (hL : ∀ i, 0 < L i)
    (z : ℕ → (connectedSum projectiveThreeSpaceLift.{u}
      projectiveThreeSpaceLift.{u}).Carrier) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ((∀ i, 0 < dihedralAxis (L (k i)) (z (k i))) ∧
        (∀ i, dihedralAxis (L (k i)) (z (k i)) < L (k i)) ∧
        Tendsto (fun i => dihedralAxis (L (k i)) (z (k i))) atTop atTop ∧
        Tendsto (fun i => L (k i) - dihedralAxis (L (k i)) (z (k i))) atTop atTop ∨
      ∃ b : Bool, ∃ c : ℝ, 0 ≤ c ∧ Tendsto (fun i =>
        if b then L (k i) - dihedralAxis (L (k i)) (z (k i))
        else dihedralAxis (L (k i)) (z (k i))) atTop (nhds c)) := by
  obtain ⟨k, hk, hd | hf⟩ := dihedralMovingPointClassification L hL z
  · obtain ⟨i0, hi0⟩ := eventually_atTop.mp
      ((hd.1.eventually_ge_atTop 1).and (hd.2.eventually_ge_atTop 1))
    let q (i : ℕ) := i + i0
    have hq : StrictMono q := fun _i _j hij => Nat.add_lt_add_right hij i0
    refine ⟨k ∘ q, hk.comp hq, Or.inl ⟨?_, ?_, ?_, ?_⟩⟩
    · intro i
      have h := (hi0 (q i) (by dsimp [q]; omega)).1
      change 0 < dihedralAxis (L (k (q i))) (z (k (q i)))
      linarith
    · intro i
      have h := (hi0 (q i) (by dsimp [q]; omega)).2
      change dihedralAxis (L (k (q i))) (z (k (q i))) < L (k (q i))
      linarith
    · exact hd.1.comp hq.tendsto_atTop
    · exact hd.2.comp hq.tendsto_atTop
  · exact ⟨k, hk, Or.inr hf⟩

universe v
def dihedralNativeCharts {N : Type v} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    [T3Space N] [ConnectedSpace N] (gN : SmoothRiemannianMetric (𝓡 3) N) (n : N)
    (ε : ℝ) (hε : 0 < ε) (L : ℕ → ℝ) (hL : ∀ i, 0 < L i)
    (z : ℕ → (connectedSum projectiveThreeSpaceLift.{u}
      projectiveThreeSpaceLift.{u}).Carrier) : Prop :=
  let : MetricSpace N := inducedMetricSpace gN
  ∃ jm : ∀ _i, PartialDiffeomorph (𝓡 3) (𝓡 3) N
    (connectedSum projectiveThreeSpaceLift.{u} projectiveThreeSpaceLift.{u}).Carrier ∞,
    (∀ i, jm i n = z i) ∧ ∀ r : ℝ, 0 < r → ∃ i0 : ℕ,
    ∃ hsub : ∀ l, ((⟨Metric.ball n r, Metric.isOpen_ball⟩ : TopologicalSpace.Opens N) : Set N)
      ⊆ (jm (l + i0)).source,
    ∀ K : Set (⟨Metric.ball n r, Metric.isOpen_ball⟩ : TopologicalSpace.Opens N),
      IsCompact K → DifferentialGeometry.Geometry.Metric.Convergence.MetricCPConvergenceOn K 1
        (fun l => DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn (jm (l + i0)) _ (hsub l)
          (dihedralMetric ε (L (l + i0)) hε (hL (l + i0))))
        (gN.restrictOpen _) (gN.restrictOpen _)

theorem dihedralMovingSmooth :
  ∀ (ε : ℝ) (hε : 0 < ε) (L : ℕ → ℝ) (hL : ∀ i, 0 < L i),
    Tendsto L atTop atTop →
    ∀ z : ℕ → (connectedSum projectiveThreeSpaceLift.{u}
      projectiveThreeSpaceLift.{u}).Carrier,
    ∃ k : ℕ → ℕ, StrictMono k ∧
      (dihedralNativeCharts
        (dihedralRechartedMetric ε (1 / 2) hε (by norm_num))
        (sphereCylinderRechartDiffeomorph (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.northPole, 0))
        ε hε (fun i => L (k i)) (fun i => hL (k i)) (fun i => z (k i)) ∧
      @DifferentialGeometry.Geometry.Metric.Approximation.PointedGHConverges
        (fun _i : ℕ => (connectedSum projectiveThreeSpaceLift.{u}
          projectiveThreeSpaceLift.{u}).Carrier)
        (fun i => inducedMetricSpace (dihedralMetric ε (L (k i)) hε (hL (k i))))
        sphereCylinderRechart
        (inducedMetricSpace (dihedralRechartedMetric ε (1 / 2) hε (by norm_num)))
        (fun i => z (k i))
        (sphereCylinderRechartDiffeomorph (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.northPole, 0)) ∨
      ∃ c : ℝ, 0 ≤ c ∧ dihedralNativeCharts (dihedralEndMetric ε hε)
        (dihedralEndProjection
          (sphereCylinderRechartDiffeomorph (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.northPole, c)))
        ε hε (fun i => L (k i)) (fun i => hL (k i)) (fun i => z (k i)) ∧
      @DifferentialGeometry.Geometry.Metric.Approximation.PointedGHConverges
        (fun _i : ℕ => (connectedSum projectiveThreeSpaceLift.{u}
          projectiveThreeSpaceLift.{u}).Carrier)
        (fun i => inducedMetricSpace (dihedralMetric ε (L (k i)) hε (hL (k i))))
        dihedralEndCarrier (inducedMetricSpace (dihedralEndMetric ε hε))
        (fun i => z (k i))
        (dihedralEndProjection
          (sphereCylinderRechartDiffeomorph (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.northPole, c)))) := by
  intro ε hε L hL hLt z
  obtain ⟨k, hk, hd | hf⟩ := dihedralMovingPointClassification_positive L hL z
  · obtain ⟨A, hA, _hEnd⟩ := dihedralMovingFrames (fun i => L (k i))
      (fun i => hL (k i)) (fun i => z (k i)) DifferentialGeometry.Topology.ThreeManifold.GraphManifold.northPole
    have hg := dihedralCylinder_pointedGH.{u} ε hε (fun i => L (k i))
      (fun i => dihedralAxis (L (k i)) (z (k i))) (fun i => hL (k i)) hd.2.2.1 hd.2.2.2 A
    have heq : (fun i => dihedralCylinderMap (L (k i)) (hL (k i))
        (dihedralAxis (L (k i)) (z (k i))) (A i)
        (sphereCylinderRechartDiffeomorph (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.northPole, 0))) =
        (fun i => z (k i)) := funext hA
    have hj := dihedralInterior_nativeCharts.{u} ε hε (fun i => L (k i))
      (fun i => dihedralAxis (L (k i)) (z (k i))) (fun i => hL (k i))
      hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 A
    obtain ⟨jm, ha, hb⟩ := hj
    refine ⟨k, hk, Or.inl ⟨⟨jm, fun i => (ha i).trans (hA i), hb⟩, ?_⟩⟩
    exact heq ▸ hg
  · obtain ⟨b, c, hc, ht⟩ := hf
    obtain ⟨A, _hCylinder, hA⟩ := dihedralMovingFrames (fun i => L (k i))
      (fun i => hL (k i)) (fun i => z (k i)) DifferentialGeometry.Topology.ThreeManifold.GraphManifold.northPole
    let cs (i : ℕ) := if b then L (k i) - dihedralAxis (L (k i)) (z (k i))
      else dihedralAxis (L (k i)) (z (k i))
    have hg := dihedralEnd_pointedGH.{u} ε hε (fun i => L (k i)) cs
      (fun i => hL (k i)) b DifferentialGeometry.Topology.ThreeManifold.GraphManifold.northPole c
      (hLt.comp hk.tendsto_atTop) ht A
    have heq : (fun i => dihedralEndMap (L (k i)) (hL (k i)) b (A i)
        (dihedralEndProjection (sphereCylinderRechartDiffeomorph
          (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.northPole, cs i)))) = (fun i => z (k i)) :=
      funext (fun i => hA i b)
    have hj := exists_dihedralEnd_nativeCharts.{u} ε hε (fun i => L (k i)) cs
      (fun i => hL (k i)) b DifferentialGeometry.Topology.ThreeManifold.GraphManifold.northPole c
      (hLt.comp hk.tendsto_atTop) ht A
    obtain ⟨jm, ha, hb⟩ := hj
    refine ⟨k, hk, Or.inr ⟨c, hc, ⟨jm, fun i => (ha i).trans (hA i b), hb⟩, ?_⟩⟩
    exact heq ▸ hg

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace
abbrev dihedralModelCarrier : Unit ⊕ ℝ → Type
  | .inl _ => sphereCylinderRechart
  | .inr _ => dihedralEndCarrier
instance dihedralModelTopology (b : Unit ⊕ ℝ) : TopologicalSpace (dihedralModelCarrier b) := by
  cases b <;> exact inferInstance
instance dihedralModelCharts (b : Unit ⊕ ℝ) :
    ChartedSpace (EuclideanSpace ℝ (Fin 3)) (dihedralModelCarrier b) := by
  cases b <;> exact inferInstance
instance dihedralModelManifold (b : Unit ⊕ ℝ) : IsManifold (𝓡 3) ∞ (dihedralModelCarrier b) := by
  cases b <;> exact inferInstance
instance dihedralModelT3 (b : Unit ⊕ ℝ) : T3Space (dihedralModelCarrier b) := by
  cases b <;> exact inferInstance
instance dihedralModelConnected (b : Unit ⊕ ℝ) : ConnectedSpace (dihedralModelCarrier b) := by
  cases b <;> exact inferInstance
instance dihedralModelTangentT2 (b : Unit ⊕ ℝ) :
    T2Space (TangentBundle (𝓡 3) (dihedralModelCarrier b)) := inferInstance
instance dihedralModelSigma (b : Unit ⊕ ℝ) : SigmaCompactSpace (dihedralModelCarrier b) := by
  cases b with
  | inl _ =>
    exact sphereCylinderRechartDiffeomorph.symm.toHomeomorph.isClosedEmbedding.sigmaCompactSpace
  | inr _ => exact dihedralEndSigma
def dihedralModelMetric (ε : ℝ) (hε : 0 < ε) (b : Unit ⊕ ℝ) :
    SmoothRiemannianMetric (𝓡 3) (dihedralModelCarrier b) :=
  match b with
  | .inl _ => dihedralRechartedMetric ε (1 / 2) hε (by norm_num)
  | .inr _ => dihedralEndMetric ε hε
def dihedralModelBase (b : Unit ⊕ ℝ) : dihedralModelCarrier b :=
  match b with
  | .inl _ => sphereCylinderRechartDiffeomorph (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.northPole, 0)
  | .inr c => dihedralEndProjection
    (sphereCylinderRechartDiffeomorph (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.northPole, c))

@[instance_reducible] def dihedralModelMetricSpace (ε : ℝ) (hε : 0 < ε) (b : Unit ⊕ ℝ) :
    MetricSpace (dihedralModelCarrier b) := inducedMetricSpace (dihedralModelMetric ε hε b)
@[instance_reducible] def dihedralModelBundle (ε : ℝ) (hε : 0 < ε) (b : Unit ⊕ ℝ) :
    RiemannianBundle (fun x : dihedralModelCarrier b => TangentSpace (𝓡 3) x) :=
  ⟨(dihedralModelMetric ε hε b).toRiemannianMetric⟩
theorem dihedralModelRiemannian (ε : ℝ) (hε : 0 < ε) (b : Unit ⊕ ℝ) :
    letI := dihedralModelMetricSpace ε hε b
    letI := dihedralModelBundle ε hε b
    IsRiemannianManifold (𝓡 3) (dihedralModelCarrier b) :=
  inducedMetricSpace_isRiemannianManifold (dihedralModelMetric ε hε b)
theorem dihedralModelNorm (ε : ℝ) (hε : 0 < ε) (b : Unit ⊕ ℝ) :
    letI := dihedralModelBundle ε hε b
    DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := 𝓡 3) (dihedralModelMetric ε hε b) :=
  isMetricNorm_of_smoothRiemannianMetric (dihedralModelMetric ε hε b)
theorem dihedralModelComplete (ε : ℝ) (hε : 0 < ε) (b : Unit ⊕ ℝ) :
    DifferentialGeometry.RiemannianMetricComplete (dihedralModelMetric ε hε b) := by
  cases b with
  | inl _ => exact dihedralRechartedMetric_complete ε (1 / 2) hε (by norm_num)
  | inr _ => exact dihedralEndMetric_complete ε hε
theorem dihedralModelCompleteSpace (ε : ℝ) (hε : 0 < ε) (b : Unit ⊕ ℝ) :
    letI := dihedralModelMetricSpace ε hε b
    CompleteSpace (dihedralModelCarrier b) :=
  riemannianMetricComplete_iff_inducedMetricSpace.mp (dihedralModelComplete ε hε b)

theorem dihedralCylinderModelSectional (ε : ℝ) (hε : 0 < ε) (x : sphereCylinderRechart) :
    SectionalBoundedBelowAt (dihedralRechartedMetric ε (1 / 2) hε (by norm_num)) x 0 := by
  rw [← dihedralEndMetric_pullback ε hε]
  intro v w
  simp only [zero_mul]
  rw [Curvature.metricRm04StandardAt_localPullMetric]
  have h := dihedralEndMetric_sectional_nonneg ε hε (dihedralEndProjection x)
    (mfderiv (𝓡 3) (𝓡 3) dihedralEndProjection x v)
    (mfderiv (𝓡 3) (𝓡 3) dihedralEndProjection x w)
  simpa only [zero_mul] using h
theorem dihedralModelSectional (ε : ℝ) (hε : 0 < ε) (b : Unit ⊕ ℝ)
    (x : dihedralModelCarrier b) : SectionalBoundedBelowAt (dihedralModelMetric ε hε b) x 0 := by
  cases b with
  | inl _ => exact dihedralCylinderModelSectional ε hε x
  | inr _ => exact dihedralEndMetric_sectional_nonneg ε hε x
open DifferentialGeometry.Geometry.Metric

theorem dihedralModelCone :
  ∀ (ε : ℝ) (hε : 0 < ε) (b : Unit ⊕ ℝ),
  let modelMetric : MetricSpace (dihedralModelCarrier b) := dihedralModelMetricSpace ε hε b
  ∃ (C : Type) (mC : MetricSpace C) (o : C), Nonempty (RadialConeData o) ∧
    ProperSpace C ∧ ∀ τ : ℝ, 0 < τ → τ < 1 → ∃ R0 : ℝ,
    ∀ R : ℝ, ∀ hR : 0 < R, R0 ≤ R →
      Nonempty (@Approximation.KleinerLottApproximation.KleinerLottApprox (dihedralModelCarrier b) C
        (modelMetric.rescale R⁻¹ (inv_pos.mpr hR)) mC (dihedralModelBase b) o τ) := by
  intro ε hε b
  let modelMetric : MetricSpace (dihedralModelCarrier b) := dihedralModelMetricSpace ε hε b
  let : CompleteSpace (dihedralModelCarrier b) := dihedralModelCompleteSpace ε hε b
  obtain ⟨C, mC, o, hcone, hproper, _hcomplete, _hsegment, _hfour, _hdim, hKL⟩ :=
    exists_cone_at_infinity_package_of_sectional_nonneg (dihedralModelMetric ε hε b)
      (inducedMetricSpace_hmetric _) (dihedralModelSectional ε hε b) (dihedralModelBase b)
  exact ⟨C, mC, o, hcone, hproper, hKL⟩

theorem dihedralIndexedMoving :
  ∀ (ε : ℝ) (hε : 0 < ε) (L : ℕ → ℝ) (hL : ∀ i, 0 < L i),
    Tendsto L atTop atTop →
    ∀ z : ℕ → (connectedSum projectiveThreeSpaceLift.{u}
      projectiveThreeSpaceLift.{u}).Carrier,
    ∃ b : Unit ⊕ ℝ, ∃ k : ℕ → ℕ, StrictMono k ∧
      @DifferentialGeometry.Geometry.Metric.Approximation.PointedGHConverges
        (fun _i : ℕ => (connectedSum projectiveThreeSpaceLift.{u}
          projectiveThreeSpaceLift.{u}).Carrier)
        (fun i => inducedMetricSpace (dihedralMetric ε (L (k i)) hε (hL (k i))))
        (dihedralModelCarrier b) (dihedralModelMetricSpace ε hε b)
        (fun i => z (k i)) (dihedralModelBase b) ∧
      dihedralNativeCharts (dihedralModelMetric ε hε b) (dihedralModelBase b)
        ε hε (fun i => L (k i)) (fun i => hL (k i)) (fun i => z (k i)) ∧
      ∃ Hb : ℕ → ℝ, Tendsto Hb atTop atTop ∧ ∀ (j : ℕ)
        (y : (connectedSum projectiveThreeSpaceLift.{u} projectiveThreeSpaceLift.{u}).Carrier),
        SectionalBoundedBelowAt (dihedralMetric ε (L (k j)) hε (hL (k j))) y
          (-((Hb j)⁻¹ ^ 2)) := by
  intro ε hε L hL hLt z
  have hcurv (k : ℕ → ℕ) : ∃ Hb : ℕ → ℝ, Tendsto Hb atTop atTop ∧
      ∀ (j : ℕ) (y : (connectedSum projectiveThreeSpaceLift.{u}
        projectiveThreeSpaceLift.{u}).Carrier),
      SectionalBoundedBelowAt (dihedralMetric ε (L (k j)) hε (hL (k j))) y
        (-((Hb j)⁻¹ ^ 2)) := by
    let Hb (j : ℕ) : ℝ := (j : ℝ) + 1
    refine ⟨Hb, tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop, ?_⟩
    intro j y
    exact SectionalBoundedBelowAt.mono
      (dihedralMetric_sectional_nonneg ε (L (k j)) hε (hL (k j)) y)
      (neg_nonpos.mpr (sq_nonneg ((Hb j)⁻¹)))
  obtain ⟨k, hk, hi | he⟩ := dihedralMovingSmooth.{u} ε hε L hL hLt z
  · exact ⟨Sum.inl (), k, hk, hi.2, hi.1, hcurv k⟩
  · obtain ⟨c, _hc, hm, hg⟩ := he
    exact ⟨Sum.inr c, k, hk, hg, hm, hcurv k⟩

end DifferentialGeometry.Geometry.Collapse
