module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import DifferentialGeometry.Topology.SigmaCompactOpen
public import DifferentialGeometry.Geometry.Metric.Product.UnitCylinderMetric
public import DifferentialGeometry.Geometry.Metric.Completeness
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Continuity
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Balls
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Scaling
public import DifferentialGeometry.Geometry.Curvature.Metric.DerivativeNormBridge
public import DifferentialGeometry.Geometry.Metric.Scaling.Volume
public import DifferentialGeometry.Geometry.Measure.RoundCylinderVolume
public import DifferentialGeometry.Geometry.Neck.BallVolume
public import DifferentialGeometry.Geometry.Neck.SpatialOverlap
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle _root_.Manifold Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

def spatialNeckBuffer (epsilon : ℝ) : TopologicalSpace.Opens SpatialNeckCylinder :=
  ⟨{x | -epsilon⁻¹ - 1 < x.2 ∧ x.2 < epsilon⁻¹ + 1},
    (isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_snd continuous_const)⟩

def spatialNeckClosedCore (epsilon : ℝ) : Set (spatialNeckBuffer epsilon) :=
  {x | -epsilon⁻¹ ≤ x.1.2 ∧ x.1.2 ≤ epsilon⁻¹}

def spatialNeckCentralDomain (epsilon : ℝ) : Set (spatialNeckBuffer epsilon) :=
  {x | x.1.2 = 0}

def spatialNeckCentralPoint (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (y : SpatialNeckSphere) : spatialNeckBuffer epsilon :=
  ⟨(y, 0), by
    have hinv : 0 < epsilon⁻¹ := inv_pos.mpr hepsilon
    constructor <;> linarith⟩

theorem spatialNeckCentralPoint_mem (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (y : SpatialNeckSphere) :
    spatialNeckCentralPoint epsilon hepsilon y ∈ spatialNeckCentralDomain epsilon := rfl

theorem spatialNeckCentralDomain_subset_core (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    spatialNeckCentralDomain epsilon ⊆ spatialNeckClosedCore epsilon := by
  intro x hx
  change x.1.2 = 0 at hx
  change -epsilon⁻¹ ≤ x.1.2 ∧ x.1.2 ≤ epsilon⁻¹
  rw [hx]
  have hinv : 0 < epsilon⁻¹ := inv_pos.mpr hepsilon
  constructor <;> linarith

theorem spatialNeckClosedCore_isCompact (epsilon : ℝ) :
    IsCompact (spatialNeckClosedCore epsilon) := by
  have hcompact : IsCompact
      ((Set.univ : Set SpatialNeckSphere) ×ˢ Set.Icc (-epsilon⁻¹) epsilon⁻¹) :=
    isCompact_univ.prod isCompact_Icc
  have hsubset :
      ((Set.univ : Set SpatialNeckSphere) ×ˢ Set.Icc (-epsilon⁻¹) epsilon⁻¹) ⊆
        Set.range (Subtype.val : spatialNeckBuffer epsilon → SpatialNeckCylinder) := by
    intro x hx
    have hxlo : -epsilon⁻¹ ≤ x.2 := hx.2.1
    have hxhi : x.2 ≤ epsilon⁻¹ := hx.2.2
    exact ⟨⟨x, by constructor <;> linarith⟩, rfl⟩
  have hpre := Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
    hcompact hsubset
  simpa only [spatialNeckClosedCore, Set.preimage, Set.mem_prod,
    Set.mem_univ, true_and, Set.mem_Icc] using hpre

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type u} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N]

def spatialNeckScale (h : SmoothRiemannianMetric I N) (p : N) : ℝ :=
  Real.sqrt 2 / Real.sqrt (metricScalarAt (I := I) h p)

omit [T2Space N] [SigmaCompactSpace N] in
theorem spatialNeckScale_pos (h : SmoothRiemannianMetric I N) (p : N)
    (hscalar : 0 < metricScalarAt (I := I) h p) : 0 < spatialNeckScale h p :=
  div_pos (by positivity) (Real.sqrt_pos.mpr hscalar)

omit [T2Space N] [SigmaCompactSpace N] in
theorem spatialNeckScale_inv_sq (h : SmoothRiemannianMetric I N) (p : N)
    (hscalar : 0 < metricScalarAt (I := I) h p) :
    ((spatialNeckScale h p) ^ 2)⁻¹ = metricScalarAt (I := I) h p / 2 := by
  rw [spatialNeckScale, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Real.sq_sqrt hscalar.le, inv_div]

structure SpatialNeckWitness (h : SmoothRiemannianMetric I N)
    (yStar : SpatialNeckSphere) (p : N) (epsilon : ℝ) where
  dimension_three : Module.finrank ℝ E = 3
  complete : RiemannianMetricComplete (I := I) h
  epsilon_pos : 0 < epsilon
  scalar_pos : 0 < metricScalarAt (I := I) h p
  embedding : C(spatialNeckBuffer epsilon, N)
  smooth_embedding : IsSmoothEmbedding SpatialNeckCylinderModel I ∞ embedding
  marked : embedding (spatialNeckCentralPoint epsilon epsilon_pos yStar) = p
  normalizedMetric :
    SmoothRiemannianMetric SpatialNeckCylinderModel (spatialNeckBuffer epsilon)
  normalized_inner : ∀ (x : spatialNeckBuffer epsilon)
      (V W : TangentSpace SpatialNeckCylinderModel x),
    normalizedMetric.inner x V W = ((spatialNeckScale h p) ^ 2)⁻¹ *
      h.inner (embedding x)
        (mfderiv SpatialNeckCylinderModel I embedding x V)
        (mfderiv SpatialNeckCylinderModel I embedding x W)
  closeness : metricDerivNormSupOn (I := SpatialNeckCylinderModel)
    (spatialNeckClosedCore epsilon) (Nat.ceil epsilon⁻¹) normalizedMetric
    (unitCylinderMetric.restrictOpen (spatialNeckBuffer epsilon))
    (unitCylinderMetric.restrictOpen (spatialNeckBuffer epsilon)) < epsilon

def IsSpatialNeckCenter (h : SmoothRiemannianMetric I N)
    (yStar : SpatialNeckSphere) (p : N) (epsilon : ℝ) : Prop :=
  Nonempty (SpatialNeckWitness h yStar p epsilon)

namespace SpatialNeckWitness

variable {h : SmoothRiemannianMetric I N} {yStar : SpatialNeckSphere}
  {p : N} {epsilon : ℝ} (W : SpatialNeckWitness h yStar p epsilon)

def image : Set N := Set.range W.embedding

def core : Set N := W.embedding '' spatialNeckClosedCore epsilon

def centralSphere : Set N := W.embedding '' spatialNeckCentralDomain epsilon

def centralMap (y : SpatialNeckSphere) : N :=
  W.embedding (spatialNeckCentralPoint epsilon W.epsilon_pos y)

theorem centralMap_marked : W.centralMap yStar = p := W.marked

theorem core_subset_image : W.core ⊆ W.image := by
  rintro q ⟨x, _hx, rfl⟩
  exact ⟨x, rfl⟩

theorem centralSphere_subset_core : W.centralSphere ⊆ W.core :=
  Set.image_mono (spatialNeckCentralDomain_subset_core epsilon W.epsilon_pos)

theorem marked_mem_centralSphere : p ∈ W.centralSphere :=
  ⟨spatialNeckCentralPoint epsilon W.epsilon_pos yStar,
    spatialNeckCentralPoint_mem epsilon W.epsilon_pos yStar, W.marked⟩

theorem marked_mem_core : p ∈ W.core :=
  W.centralSphere_subset_core W.marked_mem_centralSphere

theorem marked_mem_image : p ∈ W.image := W.core_subset_image W.marked_mem_core

theorem centralSphere_eq_range : W.centralSphere = Set.range W.centralMap := by
  ext q
  constructor
  · rintro ⟨x, hx, hq⟩
    change x.1.2 = 0 at hx
    refine ⟨x.1.1, ?_⟩
    have hpoint : spatialNeckCentralPoint epsilon W.epsilon_pos x.1.1 = x :=
      Subtype.ext (Prod.ext rfl hx.symm)
    change W.embedding (spatialNeckCentralPoint epsilon W.epsilon_pos x.1.1) = q
    rw [hpoint]
    exact hq
  · rintro ⟨y, rfl⟩
    exact ⟨spatialNeckCentralPoint epsilon W.epsilon_pos y,
      spatialNeckCentralPoint_mem epsilon W.epsilon_pos y, rfl⟩

theorem centralMap_injective : Function.Injective W.centralMap := by
  intro y z hyz
  have hpoint := W.smooth_embedding.isEmbedding.injective hyz
  exact congrArg (fun x : spatialNeckBuffer epsilon => x.1.1) hpoint

theorem normalizedMetric_unique
    (g : SmoothRiemannianMetric SpatialNeckCylinderModel (spatialNeckBuffer epsilon))
    (hg : ∀ (x : spatialNeckBuffer epsilon)
      (V Z : TangentSpace SpatialNeckCylinderModel x),
      g.inner x V Z = ((spatialNeckScale h p) ^ 2)⁻¹ * h.inner (W.embedding x)
        (mfderiv SpatialNeckCylinderModel I W.embedding x V)
        (mfderiv SpatialNeckCylinderModel I W.embedding x Z)) :
    g = W.normalizedMetric := by
  apply SmoothRiemannianMetric.ext_inner
  intro x V Z
  exact (hg x V Z).trans (W.normalized_inner x V Z).symm

theorem differential_injective (x : spatialNeckBuffer epsilon) :
    Function.Injective (mfderiv SpatialNeckCylinderModel I W.embedding x) := by
  intro V Z hVZ
  apply sub_eq_zero.mp
  by_contra hnonzero
  have hpositive := W.normalizedMetric.pos x (V - Z) hnonzero
  have hzero : mfderiv SpatialNeckCylinderModel I W.embedding x (V - Z) = 0 := by
    rw [map_sub, hVZ, sub_self]
  rw [W.normalized_inner, hzero] at hpositive
  simp at hpositive

theorem metricDerivNorm_lt (a : ℕ) (ha : a ≤ Nat.ceil epsilon⁻¹)
    (x : spatialNeckBuffer epsilon) (hx : x ∈ spatialNeckClosedCore epsilon) :
    metricDerivNorm (I := SpatialNeckCylinderModel) a W.normalizedMetric
      (unitCylinderMetric.restrictOpen (spatialNeckBuffer epsilon))
      (unitCylinderMetric.restrictOpen (spatialNeckBuffer epsilon)) x < epsilon :=
  (derivNorm_le_sup (I := SpatialNeckCylinderModel)
    (spatialNeckClosedCore_isCompact epsilon) ha W.normalizedMetric
    (unitCylinderMetric.restrictOpen (spatialNeckBuffer epsilon))
    (unitCylinderMetric.restrictOpen (spatialNeckBuffer epsilon)) hx).trans_lt W.closeness

end SpatialNeckWitness

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open scoped _root_.Manifold ContDiff _root_.Topology
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open Set MeasureTheory
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Measure

instance instSigmaCompactSpaceSpatialNeckBuffer (epsilon : ℝ) :
    SigmaCompactSpace (spatialNeckBuffer epsilon) :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (_root_.DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen SpatialNeckCylinderModel
      (spatialNeckBuffer epsilon).isOpen)


theorem spatialNeck_ball_volume_lt {M : Type*} [TopologicalSpace M]
    [ChartedSpace ThreeSpace M] [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M} {eps : ℝ} {p : M}
    (nk : SpatialNeck g eps p) (heps : eps < 1 / 100) :
    ballVolume g p (30 / Real.sqrt (metricScalarAt g p)) <
      ENNReal.ofReal ((30 / Real.sqrt (metricScalarAt g p)) ^ 3) := by
  set Q := metricScalarAt g p with hQdef
  have hQ : 0 < Q := nk.Q_pos
  have hsQ : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  set gn := scaleMetric Q nk.Q_pos g with hgn
  set ρ := 30 / Real.sqrt Q with hρ
  have hρpos : 0 < ρ := by positivity
  have hsρ : Real.sqrt Q * ρ = 30 := by rw [hρ]; field_simp
  have hdimM : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  have hscale := DifferentialGeometry.Geometry.Riemannian.ballVolume_scaleMetric_finrank Q nk.Q_pos g p ρ
  rw [hdimM, hsρ] at hscale
  have hepspos := nk.eps_pos
  have hinv : (100 : ℝ) < eps⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hepspos]; linarith
  have hball : riemannianBallOf gn p 30 ⊆ nk.map '' (univ ×ˢ Icc (-60) 60) := by
    have h := nk.ball_subset_closed_slab (r := 60) (by norm_num) (by linarith)
    have h30 : (60 : ℝ) / 2 = 30 := by norm_num
    rw [h30] at h
    exact h
  let K : Set Cylinder := univ ×ˢ Icc (-60 : ℝ) 60
  have hK : IsCompact K := isCompact_univ.prod isCompact_Icc
  have hKV : K ⊆ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹ := by
    rintro z ⟨-, hz1, hz2⟩
    exact ⟨mem_univ _, by linarith, by linarith⟩
  have hle := Metric.Comparison.MetricComparisonOn.volume_image_le nk.map nk.comparison
    (by simp : (0 : ℝ) ∈ ({0} : Set ℝ)) hepspos.le (by linarith)
    (isOpen_univ.prod isOpen_Ioo) Subset.rfl nk.domain hK hKV
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by simp
  rw [hdim] at hle
  have hcyl : riemannianVolumeMeasure CylinderModel Cylinder (nk.cylinder.metric 0) K =
      ENNReal.ofReal (8 * Real.pi) * ENNReal.ofReal (60 - (-60)) := by
    rw [CylinderReference.metric_zero_eq_roundCylinder nk.cylinder]
    simpa only [CylinderModel, Cylinder, SphereModel, Sphere, RoundCylinderVolume.E3] using
      (Geometry.Measure.riemannianVolumeMeasure_roundCylinder_interval (-60) 60)
  rw [hcyl] at hle
  have hfac : Real.sqrt ((1 + eps) ^ 3) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    have h1 : 1 + eps ≤ 101 / 100 := by linarith
    have h0 : 0 ≤ 1 + eps := by linarith
    have := pow_le_pow_left₀ h0 h1 3
    nlinarith
  have hpi : Real.pi < 4 := by linarith [Real.pi_lt_d2]
  have hupper : ENNReal.ofReal (Real.sqrt Q) ^ 3 * ballVolume g p ρ ≤ ENNReal.ofReal 7680 := by
    rw [← hscale]
    calc ballVolume gn p 30
        ≤ riemannianVolumeMeasure Topology.Manifold.ThreeSpaceModel M gn (nk.map '' K) := measure_mono hball
      _ ≤ _ := hle
      _ = ENNReal.ofReal (Real.sqrt ((1 + eps) ^ 3) * (8 * Real.pi) * (60 - (-60))) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
          ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal 7680 := by
        apply ENNReal.ofReal_le_ofReal
        have h8 : 8 * Real.pi ≤ 32 := by linarith
        calc Real.sqrt ((1 + eps) ^ 3) * (8 * Real.pi) * (60 - (-60))
            ≤ 2 * 32 * 120 := by
              have := Real.sqrt_nonneg ((1 + eps) ^ 3)
              have hp := Real.pi_pos
              nlinarith
          _ = 7680 := by norm_num
  have htarget : ENNReal.ofReal (Real.sqrt Q) ^ 3 * ENNReal.ofReal (ρ ^ 3) =
      ENNReal.ofReal 27000 := by
    rw [← ENNReal.ofReal_pow hsQ.le, ← ENNReal.ofReal_mul (by positivity), ← mul_pow, hsρ]
    norm_num
  have hlt : ENNReal.ofReal (Real.sqrt Q) ^ 3 * ballVolume g p ρ <
      ENNReal.ofReal (Real.sqrt Q) ^ 3 * ENNReal.ofReal (ρ ^ 3) := by
    rw [htarget]
    exact hupper.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))
  have h0 : ENNReal.ofReal (Real.sqrt Q) ^ 3 ≠ 0 :=
    pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr hsQ))
  have htop : ENNReal.ofReal (Real.sqrt Q) ^ 3 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  exact (ENNReal.mul_lt_mul_iff_right h0 htop).1 hlt

end DifferentialGeometry.Geometry.Neck

end
