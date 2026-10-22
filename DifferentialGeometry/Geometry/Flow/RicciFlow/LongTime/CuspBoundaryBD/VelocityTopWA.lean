import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspBoundaryBD.LengthTopWA
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspP1.MeridianTop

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

theorem sqrt_mul_sqrt_lt_of_lt_div_TBD {Q a t : ℝ} (hQ : 0 ≤ Q) (ha : 0 < a) (ht : 0 < t)
    (h : Q < a ^ 2 / t) : Real.sqrt Q * Real.sqrt t < a := by
  rw [← Real.sqrt_mul hQ, Real.sqrt_lt' ha]
  exact (lt_div_iff₀ ht).mp h

theorem PrescribedCuspMeridianTop_CPQ.velocity_transported_TBD
    (M : PrescribedCuspMeridianTop_CPQ cores)
    (t : ℝ) (ht : M.exterior.start ≤ t) (s : ℝ) :
    ∃ P : PersistentModelPatch F (cores.model M.model) cores.start cores.accuracy
        (cores.domain M.model) (cores.map M.model) t
        ((M.exterior.truncation M.model).cuspMap M.port (loopLift M.loop s, halfZero)),
      ∃ (hI : t ∈ Icc (0 : ℝ) (F.tower.history P.n).horizon) (hm : t ∈ Ioo P.a P.b),
        let history := (F.tower.history P.n).toHistory;
        let track := history.backwardSurvivorMap P.first P.last P.ordered
          (history.activeStage ⟨t, hI⟩) (P.stages ⟨t, hI⟩ hm).1 (P.stages ⟨t, hI⟩ hm).2 ∘ P.map;
        let v := mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) track (t,
          (M.exterior.truncation M.model).cuspMap M.port (loopLift M.loop s, halfZero)) (1, 0);
        HEq (track (t, (M.exterior.truncation M.model).cuspMap M.port
          (loopLift M.loop s, halfZero))) (loopLift (M.transported t ht) s) ∧
        (history.stageMetric (history.activeStage ⟨t, hI⟩) t).inner
          (track (t, (M.exterior.truncation M.model).cuspMap M.port (loopLift M.loop s, halfZero)))
          v v < cores.accuracy t ^ 2 / t ∧
        Real.sqrt ((history.stageMetric (history.activeStage ⟨t, hI⟩) t).inner
          (track (t, (M.exterior.truncation M.model).cuspMap M.port (loopLift M.loop s, halfZero)))
          v v) * Real.sqrt t < cores.accuracy t := by
  have ht' : cores.start ≤ t := M.exterior.after_cores.trans ht
  have htpos : 0 < t := cores.start_pos.trans_le ht'
  have hball := M.slice_mem_ball_TBD t ht s
  have hdomain := cores.advertised_ball M.model t ht' hball
  obtain ⟨P⟩ := cores.static_patches M.model t ht' _ hdomain
  have hm : t ∈ Ioo P.a P.b := ⟨P.before, P.after⟩
  have hI : t ∈ Icc (0 : ℝ) (F.tower.history P.n).horizon :=
    ⟨P.a_nonneg.trans P.before.le, P.after.le.trans P.horizon⟩
  refine ⟨P, hI, hm, ?_⟩
  have hagree := P.agrees ⟨t, hI⟩ hm ht' _ P.mem_neighborhood
  have hsp := P.speed ⟨t, hI⟩ hm ht' _ P.mem_neighborhood
  have heq : (loopLift (M.transported t ht) s) =
      cores.map M.model t ht' ((M.exterior.truncation M.model).cuspMap M.port
        (loopLift M.loop s, halfZero)) := congrFun (M.transported_eq_comp_TBD t ht) s
  refine ⟨hagree.trans (heq_of_eq heq.symm), hsp, ?_⟩
  exact sqrt_mul_sqrt_lt_of_lt_div_TBD (metric_inner_self_nonneg _ _ _)
    (cores.accuracy_pos t ht') htpos hsp

theorem PrescribedCuspMeridianTop_CPQ.eventually_velocity_small_TBD
    (M : PrescribedCuspMeridianTop_CPQ cores)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℝ, ∀ t : ℝ, M.exterior.start ≤ t → T ≤ t → ∀ s : ℝ,
      ∃ P : PersistentModelPatch F (cores.model M.model) cores.start cores.accuracy
          (cores.domain M.model) (cores.map M.model) t
          ((M.exterior.truncation M.model).cuspMap M.port (loopLift M.loop s, halfZero)),
        ∃ (hI : t ∈ Icc (0 : ℝ) (F.tower.history P.n).horizon) (hm : t ∈ Ioo P.a P.b),
          let history := (F.tower.history P.n).toHistory;
          let track := history.backwardSurvivorMap P.first P.last P.ordered
            (history.activeStage ⟨t, hI⟩) (P.stages ⟨t, hI⟩ hm).1 (P.stages ⟨t, hI⟩ hm).2 ∘ P.map;
          let v := mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) track (t,
            (M.exterior.truncation M.model).cuspMap M.port (loopLift M.loop s, halfZero)) (1, 0);
          Real.sqrt ((history.stageMetric (history.activeStage ⟨t, hI⟩) t).inner
            (track (t, (M.exterior.truncation M.model).cuspMap M.port
              (loopLift M.loop s, halfZero))) v v) * Real.sqrt t < ε := by
  obtain ⟨T, hT⟩ := cores.accuracy_decay ε hε
  refine ⟨T, fun t ht hTt s => ?_⟩
  obtain ⟨P, hI, hm, h⟩ := M.velocity_transported_TBD t ht s
  exact ⟨P, hI, hm, h.2.2.trans (hT t hTt)⟩

end DifferentialGeometry.RicciFlow.LongTime
