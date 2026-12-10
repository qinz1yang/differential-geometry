module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.PositiveSectionalLowerBound
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.ScalarLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SlabRicciCoefficientLimit
public import DifferentialGeometry.Analysis.Pinching.Admissible

public section


set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Compactness.Limits.ConvergesOn

open Set Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open scoped _root_.Manifold ContDiff _root_.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

variable {X : Foundations.FlowSequence.{u}} {P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel}
  {f : ℕ → ℕ} {F : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps (X.atTime 0) P f}
  {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M)}

theorem eventually_mem_carrier
    (hconv : ConvergesOn F S D) {t : ℝ} (ht : t ∈ D.carrier) :
    ∀ᶠ i in atTop, t ∈ (X.interval (f i)).carrier := by
  have hsub : Icc t t ⊆ D.carrier := by
    intro s hs
    have heq : s = t := le_antisymm hs.2 hs.1
    simpa only [heq] using ht
  exact (hconv {P.basepoint} isCompact_singleton t t le_rfl hsub 0 1 zero_lt_one).mono
    fun _ hi => hi.1 ⟨le_rfl, le_rfl⟩

theorem scalar_le_of_eventually_le
    (hconv : ConvergesOn F S D) (hf : StrictMono f) {B : ℝ}
    (hbound : ∀ᶠ i in atTop, ∀ t ∈ (X.interval i).carrier,
      ∀ x : (X.term i).M, (X.term i).S.scalar t x ≤ B)
    {t : ℝ} (ht : t ∈ D.carrier) (x : P.M) :
    S.scalar t x ≤ B := by
  obtain ⟨C, hcanonical⟩ := hconv.exists_canonical_metric_convergence ht
  apply DifferentialGeometry.Geometry.Compactness.CheegerGromov.metricScalarAt_limit_le_of_eventually_le
    (X.sliceMaps F S.metric t)
    C hcanonical B _ x
  intro y
  filter_upwards [hf.tendsto_atTop.eventually hbound,
    hconv.eventually_mem_carrier ht] with i hi hit
  exact hi t hit _

theorem secLower_zero_of_admissible_pinching
    (hconv : ConvergesOn F S D) (hf : StrictMono f)
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (Q : ℕ → ℝ) (hQpos : ∀ i, 0 < Q i) (hQ : Tendsto Q atTop atTop)
    (hpinching : ∀ i, Perelman.PhiAlmostNonnegative (X.term i).S (X.interval i).carrier
      (DifferentialGeometry.Analysis.rescalePinchingFunction (Q i) Phi))
    {t : ℝ} (ht : t ∈ D.carrier) :
    SecLower (S.metric t) 0 Set.univ := by
  obtain ⟨C, hcanonical⟩ := hconv.exists_canonical_metric_convergence ht
  have hpin : ∀ᶠ i in atTop, ∀ y : ((X.atTime t).obj (f i)).M,
      curvatureOperatorLowerBoundAt ((X.atTime t).obj (f i)).metric y
        (metricAlgebraicCurvatureTensorAt ((X.atTime t).obj (f i)).metric y)
        (DifferentialGeometry.Analysis.rescalePinchingFunction (Q (f i)) Phi
          (metricScalarAt ((X.atTime t).obj (f i)).metric y)) := by
    filter_upwards [hconv.eventually_mem_carrier ht] with i hi
    intro y
    have h : curvatureOperatorLowerBoundAt ((X.term (f i)).S.metric t) y
        ⟨(X.term (f i)).S.rm04 t y,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term (f i)).S.metric t) y⟩
        (DifferentialGeometry.Analysis.rescalePinchingFunction (Q (f i)) Phi ((X.term (f i)).S.scalar t y)) :=
      hpinching (f i) t hi y
    have hval : (X.term (f i)).S.rm04 t y =
        metricRm04At ((X.term (f i)).S.metric t) y := by
      simp only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04]
      exact metricRm04_apply _ _
    have hK : (X.term (f i)).S.scalar t y =
        metricScalarAt ((X.term (f i)).S.metric t) y := by
      simp only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar]
    simp only [Foundations.FlowSequence.atTime, PointedFlowData.atTime]
    intro n c v w
    have hh := h n c v w
    simp only [algebraicCurvatureOperatorQuadraticEval, algebraicCurvatureIdentityQuadraticEval,
      hval, hK] at hh ⊢
    exact hh
  have hmain := DifferentialGeometry.Geometry.Compactness.CheegerGromov.sectional_nonnegative_of_pointed_admissible_pinching_eventually
    C hcanonical hPhi Q hQpos (hQ.comp hf.tendsto_atTop) hpin
  intro x _ v w
  have hvec : (fun i => ![v, w, w, v] i) = vec4 (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) v w w v := by
    funext i
    fin_cases i <;> simp [vec4]
  simpa only [SecLower, zero_mul, metricRm04StandardAt_apply, hvec] using hmain x v w

theorem scalar_nonneg_of_admissible_pinching
    (hconv : ConvergesOn F S D) (hf : StrictMono f)
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (Q : ℕ → ℝ) (hQpos : ∀ i, 0 < Q i) (hQ : Tendsto Q atTop atTop)
    (hpinching : ∀ i, Perelman.PhiAlmostNonnegative (X.term i).S (X.interval i).carrier
      (DifferentialGeometry.Analysis.rescalePinchingFunction (Q i) Phi))
    {t : ℝ} (ht : t ∈ D.carrier) (x : P.M) :
    0 ≤ S.scalar t x :=
  Perelman.CanonicalNeighborhood.scalar_nonneg_of_secLower_zero S
    (hconv.secLower_zero_of_admissible_pinching hf hPhi Q hQpos hQ hpinching ht) (mem_univ x)

theorem rmNormSq_le_of_admissible_pinching_of_scalar_le
    (hconv : ConvergesOn F S D) (hf : StrictMono f)
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (Q : ℕ → ℝ) (hQpos : ∀ i, 0 < Q i) (hQ : Tendsto Q atTop atTop)
    (hpinching : ∀ i, Perelman.PhiAlmostNonnegative (X.term i).S (X.interval i).carrier
      (DifferentialGeometry.Analysis.rescalePinchingFunction (Q i) Phi)) {B : ℝ}
    (hbound : ∀ᶠ i in atTop, ∀ t ∈ (X.interval i).carrier,
      ∀ x : (X.term i).M, (X.term i).S.scalar t x ≤ B)
    {t : ℝ} (ht : t ∈ D.carrier) (x : P.M) :
    Noncollapsing.FlowMetricBall.rmNormSq S t x ≤ 3 * B ^ 2 :=
  Perelman.CanonicalNeighborhood.rmNormSq_le_of_secLower_zero_of_scalar_le S
    (hconv.secLower_zero_of_admissible_pinching hf hPhi Q hQpos hQ hpinching ht)
    (mem_univ x) (hconv.scalar_le_of_eventually_le hf hbound ht x)

end DifferentialGeometry.RicciFlow.Compactness.Limits.ConvergesOn
