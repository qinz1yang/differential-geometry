module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NormalizedReindexing
public import DifferentialGeometry.Analysis.Calculus.EscapeRadius

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.Manifold ContDiff ENNReal

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

structure FiniteControlledRadius {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) where
  radius : ℝ
  radius_pos : 0 < radius
  inner_bound : ∀ r : ℝ, 0 < r → r < radius → ∃ C : ℝ, ∀ i y,
    DifferentialGeometry.Geometry.Neck.metricDistance ((X.term i).S.metric 0) (X.term i).basepoint y < r →
      (X.term i).S.scalar 0 y ≤ C
  points : ∀ i, (X.term i).M
  distance_limit : Filter.Tendsto (fun i => DifferentialGeometry.Geometry.Neck.metricDistance
    ((X.term i).S.metric 0) (X.term i).basepoint (points i)) Filter.atTop (nhds radius)
  curvature_limit : Filter.Tendsto (fun i => (X.term i).S.scalar 0 (points i))
    Filter.atTop Filter.atTop

def CurvatureBoundedWithin {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (r : ℝ) : Prop :=
  ∃ C : ℝ, ∀ i : ℕ, ∀ y : (X.term i).M,
    DifferentialGeometry.Geometry.Neck.metricDistance ((X.term i).S.metric 0) (X.term i).basepoint y < r →
      (X.term i).S.scalar 0 y ≤ C

def DistanceCurvatureEscape {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) : Prop :=
  ∃ radius : ℝ, 0 ≤ radius ∧
    (∀ r : ℝ, 0 < r → r < radius → CurvatureBoundedWithin X r) ∧
    (∀ r : ℝ, radius < r → ∀ C : ℝ, ∃ i : ℕ, ∃ y : (X.term i).M,
      DifferentialGeometry.Geometry.Neck.metricDistance ((X.term i).S.metric 0) (X.term i).basepoint y < r ∧
        C < (X.term i).S.scalar 0 y)

def PositiveDistanceCurvatureEscape {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) : Prop :=
  ∃ radius : ℝ, 0 < radius ∧
    (∀ r : ℝ, 0 < r → r < radius → CurvatureBoundedWithin X r) ∧
    (∀ r : ℝ, radius < r → ∀ C : ℝ, ∃ i : ℕ, ∃ y : (X.term i).M,
      DifferentialGeometry.Geometry.Neck.metricDistance ((X.term i).S.metric 0) (X.term i).basepoint y < r ∧
        C < (X.term i).S.scalar 0 y)

def RealizedDistanceCurvatureEscape {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) : Prop :=
  ∃ radius : ℝ, 0 < radius ∧
    (∀ r : ℝ, 0 < r → r < radius → CurvatureBoundedWithin X r) ∧
    ∃ points : ∀ i : ℕ, (X.term i).M,
      Filter.Tendsto (fun i : ℕ => DifferentialGeometry.Geometry.Neck.metricDistance ((X.term i).S.metric 0)
          (X.term i).basepoint (points i)) Filter.atTop (nhds radius) ∧
      Filter.Tendsto (fun i : ℕ => (X.term i).S.scalar 0 (points i))
        Filter.atTop Filter.atTop

theorem curvatureBoundedWithin_mono {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) {r r' : ℝ} (hr : r' ≤ r)
    (h : CurvatureBoundedWithin X r) : CurvatureBoundedWithin X r' := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun i y hy => hC i y (lt_of_lt_of_le hy hr)⟩

theorem boundedAtDistance_iff_forall_curvatureBoundedWithin {eps kappa sigma : ℝ}
    {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi) :
    BoundedAtDistance X ↔ ∀ r : ℝ, 0 < r → CurvatureBoundedWithin X r := by
  constructor
  · intro h r hr
    obtain ⟨C, hC⟩ := h r hr
    exact ⟨C, fun i y hy => hC i y hy.le⟩
  · intro h rho hrho
    obtain ⟨C, hC⟩ := h (rho + 1) (by linarith)
    exact ⟨C, fun i y hy => hC i y (lt_of_le_of_lt hy (by linarith))⟩

theorem distanceCurvatureEscape_of_not_boundedAtDistance {eps kappa sigma : ℝ}
    {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi)
    (h : ¬ BoundedAtDistance X) : DistanceCurvatureEscape X := by
  classical
  simp only [BoundedAtDistance] at h
  push Not at h
  obtain ⟨rho, _hrho, hfail⟩ := h
  obtain ⟨radius, hnonneg, hinner, houter⟩ :=
    DifferentialGeometry.Analysis.exists_escapeRadius_of_unbounded_at_distance
      (fun i (y : (X.term i).M) =>
        DifferentialGeometry.Geometry.Neck.metricDistance ((X.term i).S.metric 0) (X.term i).basepoint y)
      (fun i (y : (X.term i).M) => (X.term i).S.scalar 0 y)
      (fun i y => ENNReal.toReal_nonneg) hfail
  exact ⟨radius, hnonneg, hinner, houter⟩

theorem positiveDistanceCurvatureEscape_of_curvatureBoundedWithin {eps kappa sigma : ℝ}
    {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi)
    (h : ¬ BoundedAtDistance X) {r : ℝ} (hr : 0 < r) (hb : CurvatureBoundedWithin X r) :
    PositiveDistanceCurvatureEscape X := by
  classical
  simp only [BoundedAtDistance] at h
  push Not at h
  obtain ⟨rho, _hrho, hfail⟩ := h
  obtain ⟨radius, _hnonneg, hinner, houter⟩ :=
    DifferentialGeometry.Analysis.exists_escapeRadius_of_unbounded_at_distance
      (fun i (y : (X.term i).M) =>
        DifferentialGeometry.Geometry.Neck.metricDistance ((X.term i).S.metric 0) (X.term i).basepoint y)
      (fun i (y : (X.term i).M) => (X.term i).S.scalar 0 y)
      (fun i y => ENNReal.toReal_nonneg) hfail
  have hle : r ≤ radius := by
    by_contra hcon
    have hlt : radius < r := lt_of_not_ge hcon
    obtain ⟨C, hC⟩ := hb
    obtain ⟨i, y, hy, hcy⟩ := houter ((radius + r) / 2) (by linarith) C
    exact absurd (hC i y (lt_trans hy (by linarith))) (not_le.mpr hcy)
  exact ⟨radius, lt_of_lt_of_le hr hle, hinner, houter⟩

def SubsequenceCurvatureEscape {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) : Prop :=
  ∃ (radius : ℝ) (subseq : ℕ → ℕ),
    0 < radius ∧ StrictMono subseq ∧
    (∀ r : ℝ, 0 < r → r < radius → CurvatureBoundedWithin X r) ∧
    ∃ points : ∀ k : ℕ, (X.term (subseq k)).M,
      Filter.Tendsto (fun k : ℕ =>
          DifferentialGeometry.Geometry.Neck.metricDistance ((X.term (subseq k)).S.metric 0)
            (X.term (subseq k)).basepoint (points k)) Filter.atTop (nhds radius) ∧
      Filter.Tendsto (fun k : ℕ => (X.term (subseq k)).S.scalar 0 (points k))
        Filter.atTop Filter.atTop

theorem scalar_le_of_rmNormSqBounded {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (i : ℕ) {C : ℝ}
    (hC : PointedFlowRmNormSqBounded (X.term i) C) (y : (X.term i).M) :
    (X.term i).S.scalar 0 y ≤ (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * Real.sqrt (max C 0) := by
  have h0 : (0 : ℝ) ∈ (X.interval i).carrier := by
    rw [X.carrier_eq i]
    exact ⟨by linarith [X.depth_pos i], le_rfl⟩
  have hrm : DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric 0) y 4
      (metricRm04At (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric 0) y) ≤ max C 0 :=
    le_trans (hC 0 h0 y) (le_max_left _ _)
  have hscal := DifferentialGeometry.Geometry.Curvature.scalar_abs_le_rm
    (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric 0) y
  have hdim : Module.finrank ℝ (TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y) = Module.finrank ℝ ThreeSpace := rfl
  rw [hdim] at hscal
  exact le_trans (le_abs_self _) (le_trans hscal
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrm) (by positivity)))

theorem exists_scalar_le_on_finite_prefix {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (N : ℕ) :
    ∃ C : ℝ, ∀ i : ℕ, i < N → ∀ y : (X.term i).M, (X.term i).S.scalar 0 y ≤ C := by
  induction N with
  | zero => exact ⟨0, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ N ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨C', hC'⟩ := X.source_bound N
    refine ⟨max C ((Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * Real.sqrt (max C' 0)),
      fun i hi y => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact le_trans (hC i hlt y) (le_max_left _ _)
    · subst i
      exact le_trans (scalar_le_of_rmNormSqBounded X N hC' y) (le_max_right _ _)

theorem subsequenceCurvatureEscape_of_positiveDistanceCurvatureEscape
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (h : PositiveDistanceCurvatureEscape X) :
    SubsequenceCurvatureEscape X := by
  obtain ⟨R, hR, hinner, houter⟩ := h
  obtain ⟨I, hI, pts, hdist, hcurv⟩ :=
    DifferentialGeometry.Analysis.exists_subsequence_escape_points
      (fun i (y : (X.term i).M) =>
        DifferentialGeometry.Geometry.Neck.metricDistance ((X.term i).S.metric 0) (X.term i).basepoint y)
      (fun i (y : (X.term i).M) => (X.term i).S.scalar 0 y)
      hR hinner houter (exists_scalar_le_on_finite_prefix X)
  exact ⟨R, I, hR, hI, hinner, pts, hdist, hcurv⟩

theorem not_boundedAtDistance_of_subsequenceCurvatureEscape
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} {X : NormalizedSequence.{u} eps kappa sigma Phi}
    (h : SubsequenceCurvatureEscape X) : ¬ BoundedAtDistance X := by
  obtain ⟨R, sub, hR, _hmono, _hinner, pts, hdist, hscal⟩ := h
  intro hb
  obtain ⟨C, hC⟩ := hb (R + 1) (by linarith)
  have hd : ∀ᶠ k in Filter.atTop,
      DifferentialGeometry.Geometry.Neck.metricDistance ((X.term (sub k)).S.metric 0) (X.term (sub k)).basepoint (pts k) <
        R + 1 :=
    hdist.eventually (eventually_lt_nhds (by linarith))
  have hs : ∀ᶠ k in Filter.atTop, C < (X.term (sub k)).S.scalar 0 (pts k) :=
    hscal.eventually (Filter.eventually_gt_atTop C)
  obtain ⟨k, hdk, hsk⟩ := (hd.and hs).exists
  exact absurd (hC (sub k) (pts k) hdk.le) (not_le.mpr hsk)

theorem subsequenceCurvatureEscape_iff_not_boundedAtDistance_of_curvatureBoundedWithin
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi)
    {r : ℝ} (hr : 0 < r) (hb : CurvatureBoundedWithin X r) :
    SubsequenceCurvatureEscape X ↔ ¬ BoundedAtDistance X :=
  ⟨not_boundedAtDistance_of_subsequenceCurvatureEscape,
    fun h => subsequenceCurvatureEscape_of_positiveDistanceCurvatureEscape X
      (positiveDistanceCurvatureEscape_of_curvatureBoundedWithin X h hr hb)⟩

theorem curvatureBoundedWithin_reindex {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (k : ℕ → ℕ) (hk : StrictMono k) {r : ℝ}
    (h : CurvatureBoundedWithin X r) : CurvatureBoundedWithin (X.reindex k hk) r := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun i y hy => hC (k i) y hy⟩

theorem exists_reindex_not_boundedAtDistance_of_subsequenceCurvatureEscape
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} {X : NormalizedSequence.{u} eps kappa sigma Phi}
    (h : SubsequenceCurvatureEscape X) :
    ∃ k : ℕ → ℕ, ∃ hk : StrictMono k, ¬ BoundedAtDistance (X.reindex k hk) := by
  obtain ⟨radius, I, hradius, hI, _hinner, pts, hdist, hscal⟩ := h
  refine ⟨I, hI, fun hbdd => ?_⟩
  obtain ⟨C, hC⟩ := hbdd (radius + 1) (by linarith)
  have hd : ∀ᶠ i in Filter.atTop,
      DifferentialGeometry.Geometry.Neck.metricDistance ((X.term (I i)).S.metric 0) (X.term (I i)).basepoint (pts i) <
        radius + 1 :=
    hdist.eventually (eventually_lt_nhds (by linarith))
  have hs : ∀ᶠ i in Filter.atTop, C < (X.term (I i)).S.scalar 0 (pts i) :=
    hscal.eventually_gt_atTop C
  obtain ⟨i, hdi, hsi⟩ := (hd.and hs).exists
  exact absurd (hC i (pts i) hdi.le) (not_le.mpr hsi)

theorem exists_reindex_nonempty_finiteControlledRadius_of_subsequenceCurvatureEscape
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} {X : NormalizedSequence.{u} eps kappa sigma Phi}
    (h : SubsequenceCurvatureEscape X) :
    ∃ k : ℕ → ℕ, ∃ hk : StrictMono k, Nonempty (FiniteControlledRadius (X.reindex k hk)) := by
  obtain ⟨radius, I, hradius, hI, hinner, pts, hdist, hscal⟩ := h
  refine ⟨I, hI, ⟨⟨radius, hradius, ?_, pts, hdist, hscal⟩⟩⟩
  intro r hr hrlt
  exact curvatureBoundedWithin_reindex X I hI (hinner r hr hrlt)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
