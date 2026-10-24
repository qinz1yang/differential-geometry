import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.MeridianTop
import DifferentialGeometry.Geometry.Metric.NoncollapseLocalization
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Topology.Closure

set_option autoImplicit false
noncomputable section

open Set Function Filter Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem not_mem_closure_of_open_neg {X : Type*} [TopologicalSpace X] (S : X → ℝ)
    {O B : Set X} (hO : IsOpen O) (hneg : ∀ x ∈ O, S x < 0) (hB : ∀ p ∈ B, 1 / 2 ≤ S p)
    {x : X} (hx : x ∈ O) : x ∉ closure B := by
  exact Set.not_mem_closure_of_isOpen_of_lt_of_le (S := S) (O := O) (B := B)
    (a := 0) (b := 1 / 2) hO (by norm_num) hneg hB hx

theorem image_subset_interior_closure {D X : Type*} [TopologicalSpace D] (ι : D → X)
    {C D' : Set D} (hCD : C ⊆ D') (hD' : IsOpen D') :
    ι '' C ⊆ ι '' interior (closure D') :=
  image_mono (hCD.trans (interior_maximal subset_closure hD'))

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
  exact hoe.isOpenMap _ ((isOpen_riemannianBallOf _ _ _).preimage continuous_subtype_val)

theorem transported_mem_collar (M : PrescribedCuspMeridianTop cores) {s : ℝ}
    (hs : M.exterior.start ≤ s) (θ : loopCircle) :
    M.transported s hs θ ∈ cores.map M.model s (M.exterior.after_cores.trans hs) ''
      riemannianBallOf (cores.model M.model).metric (cores.model M.model).basepoint
        (cores.accuracy s)⁻¹ := by
  rw [M.prescribed s hs θ]
  refine mem_image_of_mem _ (M.exterior.in_ball M.model s hs ?_)
  exact ⟨(M.exterior.truncation M.model).boundary.torusMap M.port (M.loop θ),
    ((M.exterior.truncation M.model).cusp_zero M.port (M.loop θ)).symm⟩

theorem transported_not_mem_band (M : PrescribedCuspMeridianTop cores) {s : ℝ}
    (hs : M.exterior.start ≤ s)
    (hneg : ∀ p ∈ cores.map M.model s (M.exterior.after_cores.trans hs) ''
      riemannianBallOf (cores.model M.model).metric (cores.model M.model).basepoint
        (cores.accuracy s)⁻¹, metricScalarAt (postMetric F.observation s) p < 0)
    {ι : Type*} (N : ι → Set (postStage F.observation s).Carrier)
    (Z : ι → (postStage F.observation s).Carrier → ℝ)
    (hR : ∀ b, ∀ p ∈ N b, |Z b p| < 20 → 1 / 2 ≤ metricScalarAt (postMetric F.observation s) p)
    (b : ι) (θ : loopCircle) :
    M.transported s hs θ ∉ closure {p | p ∈ N b ∧ |Z b p| < 20} :=
  Set.not_mem_closure_of_isOpen_of_lt_of_le
    (S := metricScalarAt (postMetric F.observation s))
    (O := cores.map M.model s (M.exterior.after_cores.trans hs) ''
      riemannianBallOf (cores.model M.model).metric (cores.model M.model).basepoint
        (cores.accuracy s)⁻¹)
    (B := {p | p ∈ N b ∧ |Z b p| < 20}) (a := 0) (b := 1 / 2)
    (isOpen_collar M.model (M.exterior.after_cores.trans hs)) (by norm_num)
    hneg (fun p hp => hR b p hp.1 hp.2) (transported_mem_collar M hs θ)

end DifferentialGeometry.RicciFlow.LongTime
