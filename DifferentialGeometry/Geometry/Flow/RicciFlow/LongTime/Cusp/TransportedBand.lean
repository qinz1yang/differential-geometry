module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.MeridianTop
public import DifferentialGeometry.Topology.Closure

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Function Filter Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
  {cores : PersistentHyperbolicCores F K}

theorem isOpen_collar (i : Fin cores.count) {s : ℝ} (hs : cores.start ≤ s) :
    IsOpen (cores.map i s hs '' riemannianBallOf (cores.model i).metric
      (cores.model i).basepoint (cores.accuracy s)⁻¹) := by
  have hemb := cores.embedding i s hs
  have hoe : Topology.IsOpenEmbedding
      (fun x : cores.domain i s => cores.map i s hs x) :=
    ⟨hemb.isEmbedding, Manifold.isOpen_range_of_isSmoothEmbedding (by simp) hemb⟩
  have hball : riemannianBallOf (cores.model i).metric (cores.model i).basepoint
      (cores.accuracy s)⁻¹ ⊆ cores.domain i s := cores.advertised_ball i s hs
  have himg : cores.map i s hs '' riemannianBallOf (cores.model i).metric
      (cores.model i).basepoint (cores.accuracy s)⁻¹ =
      (fun x : cores.domain i s => cores.map i s hs x) ''
        (Subtype.val ⁻¹' riemannianBallOf (cores.model i).metric
          (cores.model i).basepoint (cores.accuracy s)⁻¹) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hball hx⟩, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
  rw [himg]
  exact hoe.isOpenMap _ ((Metric.isOpen_riemannianBallOf _ _ _).preimage continuous_subtype_val)

theorem transported_mem_collar (M : PrescribedCuspMeridianTop cores) {s : ℝ}
    (hs : M.exterior.start ≤ s) (θ : loopCircle) :
    M.transported s hs θ ∈ cores.map M.model s (M.exterior.after_cores.trans hs) ''
      riemannianBallOf (cores.model M.model).metric (cores.model M.model).basepoint
        (cores.accuracy s)⁻¹ := by
  rw [M.prescribed s hs θ]
  refine mem_image_of_mem _ (M.exterior.in_ball M.model s hs ?_)
  exact ⟨(M.exterior.truncation M.model).boundary.torusMap M.port (M.loop θ),
    ((M.exterior.truncation M.model).cusp_zero M.port (M.loop θ)).symm⟩

end DifferentialGeometry.RicciFlow.LongTime
