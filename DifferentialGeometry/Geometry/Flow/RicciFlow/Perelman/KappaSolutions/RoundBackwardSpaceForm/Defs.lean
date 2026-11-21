module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.Defs
public import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.Descent
public import DifferentialGeometry.Geometry.Neck.ModelWitness

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

local instance defsRoundSpaceFormTopology : TopologicalSpace F.M := F.topology
local instance defsRoundSpaceFormCharted : ChartedSpace H F.M := F.charted
local instance defsRoundSpaceFormSmooth : IsManifold I ∞ F.M := F.smooth
local instance defsRoundSpaceFormC1 : IsManifold I 1 F.M := IsManifold.of_le (n := ∞) (by decide)
local instance defsRoundSpaceFormT2 : T2Space F.M := F.t2
local instance defsRoundSpaceFormSigma : SigmaCompactSpace F.M := F.sigmaCompact

def IsShrinkingSphericalSpaceFormFlow : Prop :=
  ∃ (T : ℝ) (hT : 0 < T),
    ∃ D : RoundSphereQuotient.{0, u} (EuclideanSpace ℝ (Fin 4)) 3,
      ∃ e : F.M ≃ₘ⟮I, 𝓡 3⟯ D.Q,
        ∀ (t : ℝ) (ht : t ≤ 0), F.S.family.metric t =
          scaleMetric (4 * (T - t)) (mul_pos (by norm_num) (by linarith))
            (Diffeomorph.pullbackMetricCross D.gQuot e)

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
