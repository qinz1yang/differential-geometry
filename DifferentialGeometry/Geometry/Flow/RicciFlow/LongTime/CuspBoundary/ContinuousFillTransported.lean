import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspBoundary.ContinuousFillLength
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspBoundary.ContinuousFillLoopRegular
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspBoundary.Length

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Topology.ThreeManifold Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
  {cores : PersistentHyperbolicCores F K}

theorem PrescribedCuspMeridianTop.slice_contMDiff
    (M : PrescribedCuspMeridianTop cores) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun s : ℝ => (M.exterior.truncation M.model).cuspMap M.port
      (loopLift M.loop s, halfZero)) :=
  ((M.exterior.truncation M.model).cuspEmbedding M.port).contMDiff.comp
    (M.smooth.prodMk contMDiff_const)

theorem PrescribedCuspMeridianTop.transported_contMDiff
    (M : PrescribedCuspMeridianTop cores)
    (t : ℝ) (ht : M.exterior.start ≤ t) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (loopLift (M.transported t ht)) := by
  have ht' : cores.start ≤ t := M.exterior.after_cores.trans ht
  rw [M.transported_eq_comp t ht]
  exact (cores.smooth M.model t ht').comp_contMDiff M.slice_contMDiff
    (fun s => cores.advertised_ball M.model t ht' (M.slice_mem_ball t ht s))

theorem PrescribedCuspMeridianTop.transported_periodic
    (M : PrescribedCuspMeridianTop cores)
    (t : ℝ) (ht : M.exterior.start ≤ t) (x : ℝ) :
    loopLift (M.transported t ht) (x + 1) = loopLift (M.transported t ht) x := by
  have := loopLift_add_intCast (M.transported t ht) x 1
  rwa [Int.cast_one] at this

theorem PrescribedCuspMeridianTop.transported_velocity_ne_zero
    (M : PrescribedCuspMeridianTop cores)
    (t : ℝ) (ht : M.exterior.start ≤ t) (hacc : cores.accuracy t < 1) (s : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (loopLift (M.transported t ht)) s 1 ≠ 0 := by
  have ht' : cores.start ≤ t := M.exterior.after_cores.trans ht
  have hball := M.slice_mem_ball t ht s
  have hdomain := cores.advertised_ball M.model t ht' hball
  have hdf : MDifferentiableAt (𝓡 3) (𝓡 3) (cores.map M.model t ht')
      ((M.exterior.truncation M.model).cuspMap M.port (loopLift M.loop s, halfZero)) :=
    ((cores.smooth M.model t ht').mdifferentiableOn (by simp)).mdifferentiableAt
      ((cores.domain M.model t).isOpen.mem_nhds hdomain)
  have hdβ := (M.slice_contMDiff s).mdifferentiableAt (by simp)
  rw [M.transported_eq_comp t ht, mfderiv_comp s hdf hdβ]
  have hβ0 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => (M.exterior.truncation M.model).cuspMap M.port
      (loopLift M.loop s, halfZero)) s 1 ≠ 0 := by
    intro h0
    have h2 := DifferentialGeometry.RicciFlow.LongTime.truncation_slice_inner_eq (M.exterior.truncation M.model) M.port M.loop
      M.smooth s
    rw [h0] at h2
    have h3 : ((M.exterior.truncation M.model).cusp M.port).torusMetric.inner
        (loopLift M.loop s) (mfderiv 𝓘(ℝ, ℝ) torusModel (loopLift M.loop) s 1)
        (mfderiv 𝓘(ℝ, ℝ) torusModel (loopLift M.loop) s 1) = 0 := by
      rw [← h2]
      simp
    exact (((M.exterior.truncation M.model).cusp M.port).torusMetric.pos _ _
      (M.loop_velocity_ne_zero s)).ne' h3
  intro h0
  have hpos := cores.pullback_inner_pos M.model t ht' hacc hball _ hβ0
  have h4 : (mfderiv (𝓡 3) (𝓡 3) (cores.map M.model t ht')
      ((M.exterior.truncation M.model).cuspMap M.port (loopLift M.loop s, halfZero)))
      ((mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => (M.exterior.truncation M.model).cuspMap M.port
        (loopLift M.loop s, halfZero)) s) 1) = 0 := h0
  rw [h4] at hpos
  simp at hpos

end DifferentialGeometry.RicciFlow.LongTime
