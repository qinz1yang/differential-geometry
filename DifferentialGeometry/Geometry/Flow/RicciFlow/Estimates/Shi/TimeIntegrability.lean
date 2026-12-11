module

public import DifferentialGeometry.Analysis.Integration.SqrtIntegrability
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Restriction
public import DifferentialGeometry.Analysis.Matrix.Continuity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Regularity.NormJoint

public section

noncomputable section

namespace DifferentialGeometry.RicciFlow

open Set MeasureTheory Filter
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem continuousOn_nablaKRm04NormSqIntrinsic_regular
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S D) {J : Set ℝ} (hregular : J ⊆ D.regular) (k : ℕ) (x : M) :
    ContinuousOn (fun t => nablaKRm04NormSqIntrinsic S k t x) J := by
  intro t ht
  obtain ⟨a, b, hab, hsub⟩ := D.exists_Icc_regular (hregular ht)
  let Dco := Analysis.TimeInterval.RealTimeInterval.closedOpen a b (hab.1.trans hab.2)
  let Sco : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M) := S
  have hSco : IsSolutionOn Sco Dco := by
    apply isSolutionOn_timeRestrict hS
    · exact fun q hq => D.regular_subset (hsub ⟨hq.1, hq.2.le⟩)
    · exact fun q hq => hsub ⟨hq.1.le, hq.2.le⟩
  have hfun : (fun q : ℝ × M => nablaKRm04NormSqIntrinsic S k q.1 q.2) =
      (fun q : ℝ × M => nablaKRm04NormSqIntrinsic Sco k q.1 q.2) := by
    rfl
  have hc : ContinuousAt (fun q : ℝ × M => nablaKRm04NormSqIntrinsic S k q.1 q.2)
      (t, x) := by
    rw [hfun]
    exact (towerNorm_joint hSco k).continuousOn.continuousAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hab, mem_univ _⟩)
  have htx : ContinuousAt (fun s : ℝ => (s, x)) t :=
    continuousAt_id.prodMk continuousAt_const
  have htime : ContinuousAt (fun s : ℝ => nablaKRm04NormSqIntrinsic S k s x) t :=
    hc.comp (x := t) (f := fun s : ℝ => (s, x)) htx
  exact htime.continuousWithinAt

theorem intervalIntegrable_sqrt_nablaKRm04NormSqIntrinsic_of_sub_mul_le
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S D) {a b A : ℝ} (hab : a ≤ b)
    (hregular : Ioc a b ⊆ D.regular) (k : ℕ) (x : M)
    (hbound : ∀ t ∈ Ioc a b, (t - a) * nablaKRm04NormSqIntrinsic S k t x ≤ A) :
    IntervalIntegrable (fun t => Real.sqrt (nablaKRm04NormSqIntrinsic S k t x))
      volume a b := by
  have hf := continuousOn_nablaKRm04NormSqIntrinsic_regular S hS hregular k x
  exact Analysis.intervalIntegrable_sqrt_of_sub_mul_le hab
    (hf.aestronglyMeasurable measurableSet_Ioc)
    (ae_restrict_of_forall_mem measurableSet_Ioc hbound)

theorem integral_sqrt_nablaKRm04NormSqIntrinsic_le_of_sub_mul_le
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S D) {a b A : ℝ} (hab : a ≤ b)
    (hregular : Ioc a b ⊆ D.regular) (k : ℕ) (x : M)
    (hbound : ∀ t ∈ Ioc a b, (t - a) * nablaKRm04NormSqIntrinsic S k t x ≤ A) :
    (∫ t in a..b, Real.sqrt (nablaKRm04NormSqIntrinsic S k t x)) ≤
      2 * Real.sqrt A * Real.sqrt (b - a) := by
  have hf := continuousOn_nablaKRm04NormSqIntrinsic_regular S hS hregular k x
  exact Analysis.integral_sqrt_le_of_sub_mul_le hab
    (hf.aestronglyMeasurable measurableSet_Ioc)
    (ae_restrict_of_forall_mem measurableSet_Ioc hbound)

end DifferentialGeometry.RicciFlow

end
