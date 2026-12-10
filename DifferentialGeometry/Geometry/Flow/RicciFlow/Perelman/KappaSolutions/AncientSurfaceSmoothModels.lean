module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientSurfaceFixedCover
public import DifferentialGeometry.Topology.ThreeManifold.AntipodalPresentation
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Descent
public import DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotientSmoothModels
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

local notation "SphereTwo" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) Neck.ancientTimeInterval)

local instance ancientSurfaceModelsTopology : TopologicalSpace F.M := F.topology
local instance ancientSurfaceModelsCharted : ChartedSpace H F.M := F.charted
local instance ancientSurfaceModelsSmooth : IsManifold I ∞ F.M := F.smooth

theorem ancientKappaSurface_fixed_smooth_models
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (hdim : Module.finrank ℝ E = 2) :
    ∃ T : ℝ, 0 < T ∧ ∃ pi : SphereTwo → F.M,
      IsLocalDiffeomorph (𝓡 2) I ∞ pi ∧ IsCoveringMap pi ∧ Function.Surjective pi ∧
      (∀ t : ℝ, t ≤ 0 → ∀ (x : SphereTwo) (v w : TangentSpace (𝓡 2) x),
        (F.S.metric t).inner (pi x)
            (mfderiv (𝓡 2) I pi x v) (mfderiv (𝓡 2) I pi x w) =
          (2 * (T - t)) * (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner
            x v w) ∧
      ((∃ d : SphereTwo ≃ₘ⟮𝓡 2, I⟯ F.M, ∀ x : SphereTwo, d x = pi x) ∨
        ∃ d : DifferentialGeometry.Topology.ProjectiveSpace.SphereAntipodalQuotient ≃ₘ⟮𝓡 2, I⟯ F.M,
          ∀ x : SphereTwo, d (DifferentialGeometry.Topology.ProjectiveSpace.SphereAntipodalQuotient.proj x) = pi x) ∧
      (∀ d : SphereTwo ≃ₜ SphereTwo, pi ∘ d = pi →
        d = Homeomorph.refl SphereTwo ∨ ∀ x : SphereTwo, d x = -x) := by
  let _ : CompactSpace F.M := ancientKappaSurface_compact F hF hdim
  obtain ⟨hT, pi, hlocal, hcover, hsurj, hmetric, hcases, hdeck⟩ :=
    ancientKappaSurface_fixed_round_cover F hF hdim
  refine ⟨_, hT, pi, hlocal, hcover, hsurj, hmetric, ?_, hdeck⟩
  rcases hcases with hsphere | hfibres
  · exact Or.inl hsphere
  · exact Or.inr (DifferentialGeometry.Topology.exists_antipodal_quotient_diffeomorph pi hlocal hsurj hfibres)

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
