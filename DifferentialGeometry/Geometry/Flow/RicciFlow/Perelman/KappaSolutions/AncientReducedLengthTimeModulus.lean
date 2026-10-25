import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientReducedLengthTimeRatio
import DifferentialGeometry.Geometry.Neck.ModelWitness
import DifferentialGeometry.Analysis.Real.TimeRatio

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

theorem ancient_abs_redLength_sub_le_mul_abs_sub_of_le
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p q : F.M)
    {a b s t U : ℝ} (ha : 0 < a) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hU : 0 ≤ U) (hsbound : redLength F.S 0 p q s ≤ U)
    (htbound : redLength F.S 0 p q t ≤ U) :
    |redLength F.S 0 p q s - redLength F.S 0 p q t| ≤
      ((2 * max b 0 / a ^ 2) * U) * |s - t| := by
  apply Analysis.Real.abs_sub_le_of_max_sq_div_sq ha hs ht hU hsbound htbound
  · exact ancient_redLength_le_mul_time_ratio F hF p q
      (ha.trans_le ht.1) (ha.trans_le hs.1)
  · have h := ancient_redLength_le_mul_time_ratio F hF p q
      (ha.trans_le hs.1) (ha.trans_le ht.1)
    simpa only [max_comm ((t / s) ^ 2) ((s / t) ^ 2)] using h

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
