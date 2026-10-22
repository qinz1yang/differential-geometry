import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspBoundaryBD.BallNaturality
import DifferentialGeometry.Topology.Manifold.Quotient
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspP1.MeridianTop
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspBoundaryBD.TransportedTopWA

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Hyperbolic TopologicalSpace Set
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
  {cores : PersistentHyperbolicCores F K}

def PrescribedCuspMeridianTop_CPQ.sliceBall_TBD (M : PrescribedCuspMeridianTop_CPQ cores) (t : ℝ)
    (ht : M.exterior.start ≤ t) (s : ℝ) : ↥(cores.ballOpen_BD M.model t) :=
  ⟨(M.exterior.truncation M.model).cuspMap M.port (loopLift M.loop s, halfZero),
    M.slice_mem_ball_TBD t ht s⟩

theorem PrescribedCuspMeridianTop_CPQ.sliceBall_contMDiff_TBD
    (M : PrescribedCuspMeridianTop_CPQ cores) (t : ℝ)
    (ht : M.exterior.start ≤ t) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (M.sliceBall_TBD t ht) :=
  (isLocalDiffeomorph_subtype_val (I := 𝓡 3)
    (cores.ballOpen_BD M.model t)).contMDiff_of_continuous_of_comp
    (h := M.sliceBall_TBD t ht) (m := ∞)
    (continuous_induced_rng.mpr M.slice_contMDiff_TBD.continuous) M.slice_contMDiff_TBD le_rfl

theorem PrescribedCuspMeridianTop_CPQ.mapBall_comp_sliceBall_TBD
    (M : PrescribedCuspMeridianTop_CPQ cores)
    (t : ℝ) (ht : M.exterior.start ≤ t) :
    cores.mapBall_BD M.model t (M.exterior.after_cores.trans ht) ∘ M.sliceBall_TBD t ht =
      ⇑(loopLift (M.transported t ht)) := by
  rw [M.transported_eq_comp_TBD t ht]
  rfl

theorem PrescribedCuspMeridianTop_CPQ.slice_velocity_ne_zero_TBD
    (M : PrescribedCuspMeridianTop_CPQ cores)
    (s : ℝ) : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => (M.exterior.truncation M.model).cuspMap
      M.port (loopLift M.loop s, halfZero)) s 1 ≠ 0 := by
  intro h0
  have h2 := truncation_slice_inner_eq_TBD (M.exterior.truncation M.model) M.port M.loop M.smooth s
  rw [h0] at h2
  have h3 : ((M.exterior.truncation M.model).cusp M.port).torusMetric.inner
      (loopLift M.loop s) (mfderiv 𝓘(ℝ, ℝ) torusModel (loopLift M.loop) s 1)
      (mfderiv 𝓘(ℝ, ℝ) torusModel (loopLift M.loop) s 1) = 0 := by
    rw [← h2]
    simp
  exact (((M.exterior.truncation M.model).cusp M.port).torusMetric.pos _ _
    (M.loop_velocity_ne_zero_TBD s)).ne' h3

theorem PrescribedCuspMeridianTop_CPQ.sliceBall_velocity_ne_zero_TBD
    (M : PrescribedCuspMeridianTop_CPQ cores)
    (t : ℝ) (ht : M.exterior.start ≤ t) (s : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (M.sliceBall_TBD t ht) s 1 ≠ 0 := by
  intro h0
  apply M.slice_velocity_ne_zero_TBD s
  have hval : MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : ↥(cores.ballOpen_BD M.model t) →
      (cores.model M.model).Carrier) (M.sliceBall_TBD t ht s) :=
    (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  have hβ := (M.sliceBall_contMDiff_TBD t ht s).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) (I'' := 𝓡 3) s hval hβ
  change (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Subtype.val ∘ M.sliceBall_TBD t ht) s) 1 = 0
  rw [hcomp]
  change (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : ↥(cores.ballOpen_BD M.model t) →
      (cores.model M.model).Carrier) (M.sliceBall_TBD t ht s))
    ((mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (M.sliceBall_TBD t ht) s) 1) = 0
  rw [h0]
  exact map_zero _

theorem PrescribedCuspMeridianTop_CPQ.sqrt_curvature_transported_eq_TBD
    (M : PrescribedCuspMeridianTop_CPQ cores)
    (t : ℝ) (ht : M.exterior.start ≤ t) (hacc : cores.accuracy t < 1) (s : ℝ) :
    Real.sqrt ((postMetric F.observation t).inner (loopLift (M.transported t ht) s)
        (riemannianCurveCurvature (postMetric F.observation t) (loopLift (M.transported t ht)) s)
        (riemannianCurveCurvature (postMetric F.observation t) (loopLift (M.transported t ht)) s))
      = (Real.sqrt t)⁻¹ *
        Real.sqrt ((cores.pulledMetric_BD M.model t (M.exterior.after_cores.trans ht) hacc).inner
          (M.sliceBall_TBD t ht s)
          (riemannianCurveCurvature
            (cores.pulledMetric_BD M.model t (M.exterior.after_cores.trans ht) hacc)
            (M.sliceBall_TBD t ht) s)
          (riemannianCurveCurvature
            (cores.pulledMetric_BD M.model t (M.exterior.after_cores.trans ht) hacc)
            (M.sliceBall_TBD t ht) s)) := by
  have ht' : cores.start ≤ t := M.exterior.after_cores.trans ht
  have htpos : 0 < t := cores.start_pos.trans_le ht'
  have hld := cores.isLocalDiffeomorph_mapBall_BD M.model t ht' hacc
  have hβ := M.sliceBall_contMDiff_TBD t ht
  have hκ := riemannianCurveCurvature_comp_localPull_BD (postMetric F.observation t) hld hβ
    (M.sliceBall_velocity_ne_zero_TBD t ht) s
  rw [← M.mapBall_comp_sliceBall_TBD t ht]
  have h1 := sqrt_curvature_comp_localPull_BD (postMetric F.observation t) hld s hκ
  have h2 := sqrt_curvature_scaleMetric_BD t⁻¹ (inv_pos.mpr htpos)
    (localPullMetric (I := 𝓡 3) (J := 𝓡 3) (postMetric F.observation t)
      (cores.mapBall_BD M.model t ht') hld) (M.sliceBall_TBD t ht) s
  have hdef : cores.pulledMetric_BD M.model t ht' hacc =
      scaleMetric t⁻¹ (inv_pos.mpr htpos)
        (localPullMetric (I := 𝓡 3) (J := 𝓡 3) (postMetric F.observation t)
          (cores.mapBall_BD M.model t ht') hld) := rfl
  rw [h1, hdef, h2, Real.sqrt_inv, inv_inv, ← mul_assoc,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr htpos).ne', one_mul]

end DifferentialGeometry.RicciFlow.LongTime
