import Mathlib.Topology.VectorBundle.Hom
import DifferentialGeometry.Geometry.Measure.Area.Positivity
import DifferentialGeometry.Geometry.Metric.Pullback.Immersion
import DifferentialGeometry.Geometry.MinimalSurface.Curvature.DiskTensionTrace
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.DiskTensionSmoothness
import DifferentialGeometry.Geometry.Submanifold.MeanCurvature

set_option autoImplicit false
noncomputable section

open Bundle Filter Manifold Set DifferentialGeometry
open scoped Topology Manifold ContDiff BigOperators

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

private theorem continuous_restricted_diskMapCovariantPartial
    (N : TopologicalSpace.Opens ℂ)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (U : ℂ → M)
    (hU : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (fun q : N => U q))
    (v w : ℂ) :
    Continuous (fun q : N =>
      (⟨U q, diskMapCovariantPartial g U q v w⟩ : TangentBundle 𝓘(ℝ, E) M)) := by
  have hUon : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U (N : Set ℂ) := by
    intro z hz
    exact (contMDiffAt_subtype_iff.mp
      (hU.contMDiffAt (x := (⟨z, hz⟩ : N)))).contMDiffWithinAt
  apply continuous_iff_continuousAt.mpr
  intro q₀
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨hU.continuous.continuousAt, ?_⟩
  let α : M := U q₀
  let s : Set ℂ := (N : Set ℂ) ∩ U ⁻¹' (chartAt E α).source
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) α
  have hs : IsOpen s :=
    hUon.continuousOn.isOpen_inter_preimage N.isOpen (chartAt E α).open_source
  have hq₀ : (q₀ : ℂ) ∈ s := ⟨q₀.property, mem_chart_source E (U q₀)⟩
  have hUs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s := hUon.mono inter_subset_left
  have hsrc : ∀ z ∈ s, U z ∈ (chartAt E α).source := fun _ hz => hz.2
  have hc : ContDiffAt ℝ ∞
      (fun z : ℂ => e.continuousLinearMapAt ℝ (U z)
        (diskMapCovariantPartial g U z v w)) q₀ :=
    (contDiffOn_diskMapCovariantPartial_trivAt g hs hUs hsrc v w).contDiffAt
      (hs.mem_nhds hq₀)
  have hcN : ContinuousAt
      (fun q : N => e.continuousLinearMapAt ℝ (U q)
        (diskMapCovariantPartial g U q v w)) q₀ :=
    hc.continuousAt.comp continuous_subtype_val.continuousAt
  change ContinuousAt
    (fun q : N => (e (⟨U q, diskMapCovariantPartial g U q v w⟩ :
      TangentBundle 𝓘(ℝ, E) M)).2) q₀
  refine hcN.congr_of_eventuallyEq ?_
  have hpre : ∀ᶠ q : N in 𝓝 q₀, U q ∈ (chartAt E α).source :=
    hU.continuous.continuousAt
      ((chartAt E α).open_source.mem_nhds (mem_chart_source E (U q₀)))
  filter_upwards [hpre] with q hq
  have hb : U q ∈ e.baseSet := by
    change U q ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) α).baseSet
    rw [TangentBundle.trivializationAt_baseSet]
    exact hq
  exact (Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hb
    (diskMapCovariantPartial g U q v w)).symm

theorem continuous_normal_scalar_secondFundamentalForm_disk_trace
    (N : TopologicalSpace.Opens ℂ)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (U : ℂ → M)
    (hU : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (fun q : N => U q))
    (hi : ∀ q : N, Function.Injective
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun p : N => U p) q))
    (ν : ∀ q : N, TangentSpace 𝓘(ℝ, E) (U q))
    (hν : Continuous
      (fun q : N => (⟨U q, ν q⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (hnormal : ∀ (q : N) (v : ℂ),
      g.inner (U q) (ν q)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun p : N => U p) q v) = 0) :
    let f : N → M := fun q => U q
    let gN := g.pullback f hU hi
    let H : N → ℝ := fun q =>
      let II := secondFundamentalFormAmbientAt gN g f q
      let A := g.inner (U q) (diskMapPartial U q 1) (diskMapPartial U q 1)
      let B := g.inner (U q) (diskMapPartial U q 1) (diskMapPartial U q Complex.I)
      let C := g.inner (U q) (diskMapPartial U q Complex.I) (diskMapPartial U q Complex.I)
      (C * g.inner (U q) (ν q) (II (1 : ℂ) (1 : ℂ)) +
          A * g.inner (U q) (ν q) (II Complex.I Complex.I) -
          2 * B * g.inner (U q) (ν q) (II (1 : ℂ) Complex.I)) /
        (A * C - B ^ 2)
    Continuous H := by
  exact continuous_meanCurvature_of_continuous_unitNormal N g U hU hi ν hν hnormal

end DifferentialGeometry.Geometry
