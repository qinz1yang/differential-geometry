module

public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.VolumePushforward
public import DifferentialGeometry.Geometry.Comparison.BonnetMyers.LengthBound
public import DifferentialGeometry.Geometry.Comparison.Variation.PerpendicularFrame.Basic
public import DifferentialGeometry.Geometry.Comparison.Volume.Segment.Ball.EuclideanUpper
public import DifferentialGeometry.Geometry.Comparison.Volume.Segment.Polar.Rigidity
public import DifferentialGeometry.Geometry.Curvature.Coordinates.RiemannTensorBridge
public import DifferentialGeometry.Geometry.Curvature.Metric.SectionalCone

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry.Analysis.Convex
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Riemannian.BonnetMyers

open _root_.Bundle
open scoped _root_.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
theorem ricci_nonneg_of_sec
    (g : SmoothRiemannianMetric I M) (x : M)
    (hsec : metricRm04At (I := I) (M := M) g x ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    (v : TangentSpace I x) :
    0 ≤ ricciTensor (I := I) g x v v := by
  by_cases hv : v = 0
  · subst v
    simp
  let : Nontrivial E := ⟨⟨v, 0, hv⟩⟩
  let : NeZero (Module.finrank ℝ E) :=
    ⟨(Module.finrank_pos (R := ℝ) (M := E)).ne'⟩
  have hvpos : 0 < g.inner x v v := g.pos x v hv
  obtain ⟨e, hON, hperp⟩ := exists_perp_pos (I := I) g x v hvpos
  rw [← ricci_eq_sum_perp (I := I) g x v hvpos e hON hperp]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hcurv :=
    (metricRm04At_mem_tensor04SectionalNonnegativeCone_iff
      (I := I) (M := M) g x).mp hsec (e i) v
  calc
    0 ≤ metricRm04StandardAt (I := I) (M := M) g x (e i) v v (e i) := hcurv
    _ = g.inner x (e i)
        (riemannOp (leviCivitaConnection (I := I) g) x (e i) v v) :=
      eq_inner_riem (I := I) (M := M) g x (e i) v v (e i)
    _ = g.inner x
        (riemannOp (leviCivitaConnection (I := I) g) x (e i) v v) (e i) :=
      g.symm x (e i) _

omit [SigmaCompactSpace M] in
theorem ricci_pos_of_sec
    (g : SmoothRiemannianMetric I M) (x : M)
    (hd : 0 < Module.finrank ℝ E - 1)
    (hsec : ∀ a b : TangentSpace I x,
      a ≠ 0 → b ≠ 0 → g.inner x a b = 0 →
        0 < metricRm04StandardAt (I := I) (M := M) g x a b b a)
    {v : TangentSpace I x} (hv : v ≠ 0) :
    0 < ricciTensor (I := I) g x v v := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hvpos : 0 < g.inner x v v := g.pos x v hv
  obtain ⟨e, hON, hperp⟩ := exists_perp_pos (I := I) g x v hvpos
  calc
    0 < ∑ i : Fin (Module.finrank ℝ E - 1),
        g.inner x (riemannOp (leviCivitaConnection (I := I) g) x (e i) v v) (e i) := by
      refine Finset.sum_pos (fun i _ ↦ ?_) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
      have hei : e i ≠ 0 := by
        intro hei
        have hii := hON i i
        simp [hei] at hii
      calc
        0 < metricRm04StandardAt (I := I) (M := M) g x (e i) v v (e i) :=
          hsec (e i) v hei hv (hperp i)
        _ = g.inner x (e i)
            (riemannOp (leviCivitaConnection (I := I) g) x (e i) v v) :=
          eq_inner_riem (I := I) (M := M) g x (e i) v v (e i)
        _ = g.inner x
            (riemannOp (leviCivitaConnection (I := I) g) x (e i) v v) (e i) :=
          g.symm x (e i) _
    _ = ricciTensor (I := I) g x v v :=
      ricci_eq_sum_perp (I := I) g x v hvpos e hON hperp

omit [SigmaCompactSpace M] in
theorem ricciLower_of_sec
    (g : SmoothRiemannianMetric I M)
    (hsec : ∀ x : M, metricRm04At (I := I) (M := M) g x ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M)) :
    RicciBoundedBelow (I := I) g 0 := by
  intro x v
  simpa only [zero_mul] using
    ricci_nonneg_of_sec (I := I) (M := M) g x (hsec x) v

end DifferentialGeometry.Geometry.Riemannian.BonnetMyers

end

noncomputable section

open DifferentialGeometry.Geometry.Curvature
open Set Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
variable [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]

attribute [local instance] borelMeasurableSpace
local instance EuclideanStrict.instBorelSpace_differentialGeometry : BorelSpace E := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem segmentBall_vol_lt_eucl
    [ConnectedSpace M] [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (y : M) ↦ TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (x : M) {R : ℝ} (hR : 0 < R)
    (hd : 0 < Module.finrank ℝ E - 1)
    (hRicPos : ∀ (y : M) (u : TangentSpace I y), u ≠ 0 →
      0 < ricciTensor (I := I) g y u u) :
    riemannianVolumeMeasure (I := I) (M := M) g
        {y : M | riemannianEDist I x y < ENNReal.ofReal R}
      < (volume : Measure E) (Metric.ball (0 : E) R) := by
  exact lt_of_lt_of_le
    (segmentBall_vol_lt (I := I) g hEnorm x hR hd hRicPos)
    (le_of_eq (gBall_model_eucl (I := I) g x hR))

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem segmentBall_lt_of_sec
    [ConnectedSpace M] [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (y : M) ↦ TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (x : M) {R : ℝ} (hR : 0 < R)
    (hd : 0 < Module.finrank ℝ E - 1)
    (hsec : ∀ (y : M) (a b : TangentSpace I y),
      a ≠ 0 → b ≠ 0 → g.inner y a b = 0 →
        0 < metricRm04StandardAt (I := I) (M := M) g y a b b a) :
    riemannianVolumeMeasure (I := I) (M := M) g
        {y : M | riemannianEDist I x y < ENNReal.ofReal R}
      < (volume : Measure E) (Metric.ball (0 : E) R) :=
  segmentBall_vol_lt_eucl (I := I) g hEnorm x hR hd fun y _ hu ↦
    ricci_pos_of_sec (I := I) g y hd (hsec y) hu

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison

end
