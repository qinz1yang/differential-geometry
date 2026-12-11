module

public import DifferentialGeometry.Geometry.Metric.Cylinder.ShrinkingCylinderMetric
public import DifferentialGeometry.Geometry.Neck.SpatialNeck
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Scaling.Parabolic
public import DifferentialGeometry.Geometry.Metric.Construction.Immersion
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Geometry.Manifold.Sheaf.Basic
public import DifferentialGeometry.Topology.Order.Interval

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle _root_.Manifold Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open scoped _root_.Manifold ContDiff

universe u uE uH

def strongNeckBackgroundMetric (epsilon s : ℝ) :
    SmoothRiemannianMetric DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel (DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon) :=
  (Geometry.Metric.Cylinder.scalarOneShrinkingCylinderMetric (min s 0)
    ((min_le_right s 0).trans_lt (by norm_num))).restrictOpen (DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon)

theorem strongNeckBackgroundMetric_of_nonpos (epsilon s : ℝ) (hs : s ≤ 0) :
    strongNeckBackgroundMetric epsilon s =
      (Geometry.Metric.Cylinder.scalarOneShrinkingCylinderMetric s (hs.trans_lt (by norm_num))).restrictOpen
        (DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon) := by
  simp only [strongNeckBackgroundMetric, min_eq_left hs]

def StrongNeckJetControl (epsilon : ℝ)
    (jet : ℕ → ℝ → Tensor0SField (I := DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel)
      (M := DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon) (n := ∞) 2) : Prop :=
  ∃ delta : ℝ, 0 ≤ delta ∧ delta < epsilon ∧
    ∀ a b : ℕ, a + 2 * b ≤ Nat.ceil epsilon⁻¹ →
      ∀ s ∈ Icc (-1 : ℝ) 0, ∀ x ∈ DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckClosedCore epsilon,
        tensor02CovDerivNormWith a (jet b s)
          (strongNeckBackgroundMetric epsilon s) (strongNeckBackgroundMetric epsilon s) x ≤ delta

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {D : Analysis.TimeInterval.RealTimeInterval}

def strongNeckNormalizedMetric (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (p : M) (t : ℝ) (hQ : 0 < S.scalar t p) {epsilon : ℝ}
    {Phi : C(DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon, M)}
    (hPhi : IsSmoothEmbedding DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel I ∞ Phi) (s : ℝ) :
    SmoothRiemannianMetric DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel (DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon) :=
  scaleMetric (S.scalar t p) hQ
    (Geometry.Metric.immersionInducedMetric (S.metric (parabolicTime t (S.scalar t p) s)) hPhi.isImmersion)

omit [T2Space M] in
theorem strongNeckNormalizedMetric_inner (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (p : M) (t : ℝ) (hQ : 0 < S.scalar t p) {epsilon : ℝ}
    {Phi : C(DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon, M)}
    (hPhi : IsSmoothEmbedding DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel I ∞ Phi) (s : ℝ)
    (x : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon) (v w : TangentSpace DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel x) :
    (strongNeckNormalizedMetric S p t hQ hPhi s).inner x v w =
      S.scalar t p * (S.metric (t + s / S.scalar t p)).inner (Phi x)
        (mfderiv DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel I Phi x v)
        (mfderiv DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel I Phi x w) := by
  rfl

structure StrongNeckWitness (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval)
    (yStar : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckSphere) (p : M) (t epsilon : ℝ) where
  dimension_three : Module.finrank ℝ E = 3
  isSolution : IsSolutionOn S D
  epsilon_pos : 0 < epsilon
  epsilon_lt_one : epsilon < 1
  scalar_pos : 0 < S.scalar t p
  time_window : Icc (t - (S.scalar t p)⁻¹) t ⊆ D.carrier
  embedding : C(DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon, M)
  smooth_embedding : IsSmoothEmbedding DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel I ∞ embedding
  marked : embedding (DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckCentralPoint epsilon epsilon_pos yStar) = p
  jet : ℕ → ℝ → Tensor0SField (I := DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel)
    (M := DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon) (n := ∞) 2
  jet_zero : ∀ s ∈ Icc (-1 : ℝ) 0, ∀ x v,
    jet 0 s x v =
      (strongNeckNormalizedMetric S p t scalar_pos smooth_embedding s).inner x (v 0) (v 1) -
        (strongNeckBackgroundMetric epsilon s).inner x (v 0) (v 1)
  jet_succ : ∀ b s, s ∈ Icc (-1 : ℝ) 0 → ∀ (x : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon)
      (v : Fin 2 → TangentSpace DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel x),
    HasDerivWithinAt (fun r => jet b r x v) (jet (b + 1) s x v) (Icc (-1 : ℝ) 0) s
  closeness : StrongNeckJetControl epsilon jet

def IsStrongNeckCenter (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval)
    (yStar : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckSphere) (p : M) (t epsilon : ℝ) : Prop :=
  Nonempty (StrongNeckWitness S D yStar p t epsilon)

namespace StrongNeckWitness

variable {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)} {yStar : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckSphere}
  {p : M} {t epsilon : ℝ} (W : StrongNeckWitness S D yStar p t epsilon)

include W in
theorem normalized_time_mem {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 0) :
    parabolicTime t (S.scalar t p) s ∈ D.carrier := by
  have hlo : -(S.scalar t p)⁻¹ ≤ s / S.scalar t p := by
    simpa only [neg_div, one_div] using
      (div_le_div_of_nonneg_right hs.1 W.scalar_pos.le)
  have hhi : s / S.scalar t p ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hs.2 W.scalar_pos.le
  apply W.time_window
  change t - (S.scalar t p)⁻¹ ≤ t + s / S.scalar t p ∧ t + s / S.scalar t p ≤ t
  constructor <;> linarith

theorem jet_eq_iteratedDerivWithin (q : ℕ) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 0)
    (x : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon) (v : Fin 2 → TangentSpace DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel x) :
    W.jet q s x v = iteratedDerivWithin q
      (fun r =>
        (strongNeckNormalizedMetric S p t W.scalar_pos W.smooth_embedding r).inner x (v 0) (v 1) -
          (strongNeckBackgroundMetric epsilon r).inner x (v 0) (v 1)) (Icc (-1 : ℝ) 0) s := by
  induction q generalizing s with
  | zero => simpa only [iteratedDerivWithin_zero] using W.jet_zero s hs x v
  | succ q ih =>
    have hd := W.jet_succ q s hs x v
    rw [iteratedDerivWithin_succ]
    exact (hd.derivWithin (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 0) s hs)).symm.trans
      (derivWithin_congr (fun r hr => ih hr) (ih hs))

end StrongNeckWitness
end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
