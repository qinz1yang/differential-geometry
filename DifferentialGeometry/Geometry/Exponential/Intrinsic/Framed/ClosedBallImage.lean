import DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed.Coordinates
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed.BallImage

section

set_option autoImplicit false
noncomputable section
open Bundle Set Manifold
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [CompleteSpace E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
variable [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
variable (g : SmoothRiemannianMetric I M)
variable (hEnorm : forall x : M, forall v : TangentSpace I x, ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))

omit [CompleteSpace E] [ConnectedSpace M] in
theorem intrinsicFramedExp_image_closedBall (p : M) {R : Real} (hR : 0 ≤ R) :
    intrinsicFramedExp (I := I) g hEnorm p '' Metric.closedBall (0 : E) R =
      {q : M | riemannianEDist I p q ≤ ENNReal.ofReal R} := by
  ext q
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (riemannianEDist_intrinsicFramedExp_le_ofReal_norm (I := I) g hEnorm p z).trans
      (ENNReal.ofReal_le_ofReal
        (by simpa only [Metric.mem_closedBall, dist_zero_right] using hz))
  · intro hq
    have hfin : riemannianEDist I p q ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt hq ENNReal.ofReal_lt_top)
    obtain ⟨z, hzexp, hz⟩ :=
      exists_intrinsicFramedExp_eq_of_riemannianEDist_ne_top (I := I) g hEnorm p q hfin
    refine ⟨z, ?_, hzexp⟩
    rw [Metric.mem_closedBall, dist_zero_right, hz]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hq).trans_eq
      (ENNReal.toReal_ofReal hR)
end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

end

end
