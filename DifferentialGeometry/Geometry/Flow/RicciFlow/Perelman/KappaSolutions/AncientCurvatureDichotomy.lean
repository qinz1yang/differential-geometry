import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperator.Positivity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ModelWitness
import DifferentialGeometry.Geometry.Metric.SolutionBasic
import DifferentialGeometry.Geometry.Neck.ModelWitness

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Bundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

private local instance ancientPositiveTopology : TopologicalSpace F.M := F.topology
private local instance ancientPositiveCharted : ChartedSpace H F.M := F.charted
private local instance ancientPositiveSmooth : IsManifold I ∞ F.M := F.smooth
private local instance ancientPositiveT2 : T2Space F.M := F.t2

def AncientPositiveCurvatureOperator : Prop :=
  ∀ t : ℝ, t ≤ 0 → ∀ x : F.M, CurvatureOperatorPositiveAt (F.S.family.metric t) x

omit [I.Boundaryless] in
theorem ancientKappa_positive_or_null_plane {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) (hdim : Module.finrank ℝ E = 3) :
    AncientPositiveCurvatureOperator F ∨
      ∃ t : ℝ, t ≤ 0 ∧ ∃ x : F.M, ∃ a b : TangentSpace I x,
        0 < (F.S.family.metric t).inner x a a * (F.S.family.metric t).inner x b b -
          ((F.S.family.metric t).inner x a b) ^ 2 ∧
        F.S.base.rm04 t x (vec4 (I := I) a b b a) = 0 := by
  classical
  by_cases hpositive : AncientPositiveCurvatureOperator F
  · exact Or.inl hpositive
  · right
    change ¬ ∀ t : ℝ, t ≤ 0 → ∀ x : F.M,
      CurvatureOperatorPositiveAt (F.S.family.metric t) x at hpositive
    push Not at hpositive
    obtain ⟨t, ht, x, hx⟩ := hpositive
    have hR : metricAlgebraicCurvatureTensorAt (I := I) (M := F.M)
        (F.S.base.metric t) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := F.M) := by
      apply mem_algebraicCurvatureOperatorNonnegativeCone.mpr
      intro n c v w
      simpa only [algebraicCurvatureOperatorQuadraticEval, metricAlgebraicCurvatureTensorAt,
        tensor04StandardAt, SolutionFamily.rm04, metricRm04_apply] using
        hF.nonnegativeCurvatureOperator t (by simpa using ht) x n c v w
    obtain ⟨a, b, hgram, hzero⟩ :=
      (DifferentialGeometry.Geometry.Curvature.DimensionThree.curvatureOperatorPositiveAt_or_exists_nullPlane
        (I := I) (M := F.M) (F.S.base.metric t) x hdim hR).resolve_left hx
    refine ⟨t, ht, x, a, b, hgram, ?_⟩
    simpa only [SolutionFamily.rm04, metricRm04_apply] using hzero


omit [I.Boundaryless] in
theorem ancientPositiveCurvatureOperator_not_null_plane
    (hF : AncientPositiveCurvatureOperator F) (hdim : Module.finrank ℝ E = 3)
    (t : ℝ) (ht : t ≤ 0) (x : F.M) (a b : TangentSpace I x)
    (hgram : 0 <
      (F.S.family.metric t).inner x a a * (F.S.family.metric t).inner x b b -
        ((F.S.family.metric t).inner x a b) ^ 2)
    (hnull : F.S.base.rm04 t x (vec4 (I := I) a b b a) = 0) : False := by
  have hpos := (curvatureOperatorPositiveAt_iff_sectional
    (F.S.family.metric t) x hdim).mp (hF t ht x) a b hgram
  exact (ne_of_gt hpos) hnull

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
