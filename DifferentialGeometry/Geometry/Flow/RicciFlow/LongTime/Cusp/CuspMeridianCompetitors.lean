module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.MeridianTop
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SpanningDiskCompetitorExistence
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.MorreyDisk

@[expose] public section

set_option autoImplicit false
noncomputable section

open Bundle Filter Manifold Set TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
  {cores : PersistentHyperbolicCores F K}

theorem PrescribedCuspMeridianTop.competitors_nonempty
    (M : PrescribedCuspMeridianTop cores) :
    ∀ (t : ℝ) (ht : M.exterior.start ≤ t)
      (U : Opens (postStage F.observation t).Carrier)
      (G : SmoothRiemannianMetric (𝓡 3) U) (γU : freeLoop U),
      (⟨Subtype.val, continuous_subtype_val⟩ :
        C(U, (postStage F.observation t).Carrier)).comp γU = M.transported t ht →
      IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γU →
      M.exterior.region t ⊆ U → (spanningDiskCompetitors G γU).Nonempty := by
  intro t ht U G γU hγeq hγ hWU
  obtain ⟨u, hu, hrange⟩ := M.fills t ht
  have hmem (z : closedDisk) : u z ∈ U := hWU (hrange (mem_range_self z))
  let u' : C(closedDisk, U) := ⟨fun z => ⟨u z, hmem z⟩, u.continuous.subtype_mk hmem⟩
  have hu' : diskTrace u' = γU := by
    ext θ
    have h1 := congrArg (fun η : freeLoop (postStage F.observation t).Carrier => η θ) hγeq
    have h2 := congrArg (fun η : freeLoop (postStage F.observation t).Carrier => η θ) hu
    exact h2.trans h1.symm
  exact MinimalSurface.Plateau.spanningDiskCompetitors_nonempty_of_filling G hγ.smooth ⟨u', hu'⟩

end DifferentialGeometry.RicciFlow.LongTime
