module

public import DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed.Coordinates
public import DifferentialGeometry.Geometry.Exponential.NormalBall.Defs
public import DifferentialGeometry.Geometry.TensorField.Defs

public section

set_option autoImplicit false

noncomputable section

open Bundle Set
open scoped Manifold ContDiff Topology Bundle

namespace DifferentialGeometry.Geometry.Exponential.NormalBall.NormalBallChart





attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)]
variable [RiemannianBundle (fun x : M => TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem norm_inv_eq_riemannianEDist
    [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt ((g.inner x) v v)))
    {p : M} (c : NormalBallChart (I := I) p)
    (hhom : EqOn c.hom (Intrinsic.Framed.Coordinates.intrinsicFramedExp (I := I) g hEnorm p)
      (Metric.ball (0 : E) c.radius))
    {y : M}
    (hy : Manifold.riemannianEDist I p y < ENNReal.ofReal c.radius) :
    y ∈ c.hom '' Metric.ball 0 c.radius ∧
      ‖c.hom.symm y‖ = (Manifold.riemannianEDist I p y).toReal := by
  obtain ⟨v, hvExp, hvLen⟩ :=
    Exponential.hopf_rinow_expMapIntrinsic_surjective_minimizing
      (I := I) g hEnorm p y
  let z : E := (NormalCoordinates.normalFrame (I := I) g p).symm v
  have hzFrame : NormalCoordinates.normalFrame (I := I) g p z = v := by
    exact (NormalCoordinates.normalFrame (I := I) g p).apply_symm_apply v
  have hzNorm : ‖z‖ = Real.sqrt (g.inner p v v) := by
    have h := NormalCoordinates.normalFrame_sqrt (I := I) g p z
    rw [hzFrame] at h
    exact h.symm
  have hyFin : Manifold.riemannianEDist I p y ≠ (⊤ : ENNReal) :=
    ne_of_lt (hy.trans ENNReal.ofReal_lt_top)
  have hyReal : (Manifold.riemannianEDist I p y).toReal < c.radius :=
    (ENNReal.lt_ofReal_iff_toReal_lt hyFin).mp hy
  have hzBall : z ∈ Metric.ball (0 : E) c.radius := by
    rw [Metric.mem_ball, dist_zero_right, hzNorm, hvLen]
    exact hyReal
  have hmap : c.hom z = y := by
    calc
      c.hom z = Intrinsic.Framed.Coordinates.intrinsicFramedExp (I := I) g hEnorm p z := hhom hzBall
      _ = Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p
          (NormalCoordinates.normalFrame (I := I) g p z) := by
        rw [Intrinsic.Framed.intrinsicFrame_apply]
      _ = Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p v := by
        rw [hzFrame]
      _ = y := hvExp
  refine ⟨⟨z, hzBall, hmap⟩, ?_⟩
  have hinv : c.hom.symm y = z := by
    rw [← hmap]
    exact c.hom.left_inv (c.ball_subset hzBall)
  rw [hinv, hzNorm, hvLen]





end DifferentialGeometry.Geometry.Exponential.NormalBall.NormalBallChart
