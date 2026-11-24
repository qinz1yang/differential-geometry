module

public import DifferentialGeometry.Analysis.Estimates.ElementaryBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspBoundary.MetricComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspExterior
public import DifferentialGeometry.Geometry.Geodesic.ClosedLoop
public import DifferentialGeometry.Geometry.Hyperbolic.Truncation
public import DifferentialGeometry.Geometry.Metric.CurveLength

@[expose] public section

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

theorem PrescribedCuspMeridian.transported_eq_comp (M : PrescribedCuspMeridian cores)
    (t : ℝ) (ht : M.exterior.start ≤ t) :
    ⇑(loopLift (M.transported t ht)) =
      cores.map M.model t (M.exterior.after_cores.trans ht) ∘
        (fun s : ℝ => (M.exterior.truncation M.model).cuspMap M.port
          (loopLift M.loop s, halfZero)) := by
  funext s
  rw [loopLift_apply, M.prescribed t ht]
  rfl

theorem PrescribedCuspMeridian.slice_mem_ball (M : PrescribedCuspMeridian cores)
    (t : ℝ) (ht : M.exterior.start ≤ t) (s : ℝ) :
    (M.exterior.truncation M.model).cuspMap M.port (loopLift M.loop s, halfZero) ∈
      riemannianBallOf (cores.model M.model).metric (cores.model M.model).basepoint
        (cores.accuracy t)⁻¹ := by
  refine M.exterior.in_ball M.model t ht ?_
  rw [(M.exterior.truncation M.model).cusp_zero M.port]
  exact ⟨_, rfl⟩

theorem PrescribedCuspMeridian.speed_transported_le (M : PrescribedCuspMeridian cores) :
    ∃ L : ℝ, 0 < L ∧ L < 1 ∧ ∀ (t : ℝ) (ht : M.exterior.start ≤ t) (s : ℝ),
      riemannianCurveSpeed (postMetric F.observation t) (loopLift (M.transported t ht)) s ≤
        Real.sqrt (t * (1 + cores.accuracy t)) * L := by
  obtain ⟨L, hL0, hL1, hshort⟩ := M.short
  refine ⟨L, hL0, hL1, fun t ht s => ?_⟩
  have ht' : cores.start ≤ t := M.exterior.after_cores.trans ht
  have hβ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞
      (fun s : ℝ => (M.exterior.truncation M.model).cuspMap M.port
        (loopLift M.loop s, halfZero)) :=
    ((M.exterior.truncation M.model).cuspEmbedding M.port).contMDiff.comp
      (M.smooth.prodMk contMDiff_const)
  have hball := M.slice_mem_ball t ht s
  have hdomain := cores.advertised_ball M.model t ht' hball
  have hdf : MDifferentiableAt (𝓡 3) (𝓡 3) (cores.map M.model t ht')
      ((M.exterior.truncation M.model).cuspMap M.port (loopLift M.loop s, halfZero)) :=
    ((cores.smooth M.model t ht').mdifferentiableOn (by simp)).mdifferentiableAt
      ((cores.domain M.model t).isOpen.mem_nhds hdomain)
  have hdβ := (hβ s).mdifferentiableAt (by simp)
  rw [M.transported_eq_comp t ht]
  unfold riemannianCurveSpeed
  rw [mfderiv_comp s hdf hdβ]
  have h1 := cores.sqrt_pullback_inner_le M.model t ht' hball
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => (M.exterior.truncation M.model).cuspMap M.port
      (loopLift M.loop s, halfZero)) s 1)
  have h2 := HyperbolicTruncation.cuspSlice_inner_eq (M.exterior.truncation M.model) M.port M.loop M.smooth s
  have h3 : ((M.exterior.truncation M.model).cusp M.port).torusMetric.inner (loopLift M.loop s)
      (mfderiv 𝓘(ℝ, ℝ) torusModel (loopLift M.loop) s 1)
      (mfderiv 𝓘(ℝ, ℝ) torusModel (loopLift M.loop) s 1) ≤ L ^ 2 := hshort s
  rw [h2] at h1
  have h4 : Real.sqrt (((M.exterior.truncation M.model).cusp M.port).torusMetric.inner
      (loopLift M.loop s) (mfderiv 𝓘(ℝ, ℝ) torusModel (loopLift M.loop) s 1)
      (mfderiv 𝓘(ℝ, ℝ) torusModel (loopLift M.loop) s 1)) ≤ L := by
    calc _ ≤ Real.sqrt (L ^ 2) := Real.sqrt_le_sqrt h3
      _ = L := Real.sqrt_sq hL0.le
  exact h1.trans (mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg _))

theorem PrescribedCuspMeridian.length_transported_le (M : PrescribedCuspMeridian cores) :
    ∃ L : ℝ, 0 < L ∧ L < 1 ∧ ∀ (t : ℝ) (ht : M.exterior.start ≤ t),
      Geometry.riemannianCurveLength (postMetric F.observation t)
        (loopLift (M.transported t ht)) 0 1 ≤
        Real.sqrt (t * (1 + cores.accuracy t)) * L := by
  obtain ⟨L, hL0, hL1, hsp⟩ := M.speed_transported_le
  refine ⟨L, hL0, hL1, fun t ht => ?_⟩
  have hC : 0 ≤ Real.sqrt (t * (1 + cores.accuracy t)) * L :=
    mul_nonneg (Real.sqrt_nonneg _) hL0.le
  have hE := riemannianCurveELength_le (g := postMetric F.observation t)
    (γ := ⇑(loopLift (M.transported t ht)))
    (C := (Real.sqrt (t * (1 + cores.accuracy t)) * L).toNNReal) (a := 0) (b := 1)
    (fun s _ => by rw [Real.coe_toNNReal _ hC]; exact hsp t ht s)
  rw [sub_zero, _root_.ENNReal.ofReal_one, mul_one] at hE
  exact ENNReal.toReal_le_of_le_ofReal hC hE

theorem PrescribedCuspMeridian.eventually_length_transported_le
    (M : PrescribedCuspMeridian cores) :
    ∃ L : ℝ, 0 < L ∧ L < 1 ∧ ∀ ℓ : ℝ, L < ℓ → ∃ T : ℝ, ∀ (t : ℝ) (ht : M.exterior.start ≤ t),
      T ≤ t → Geometry.riemannianCurveLength (postMetric F.observation t)
        (loopLift (M.transported t ht)) 0 1 ≤ ℓ * Real.sqrt t := by
  obtain ⟨L, hL0, hL1, hlen⟩ := M.length_transported_le
  refine ⟨L, hL0, hL1, fun ℓ hℓ => ?_⟩
  have hℓ0 : 0 < ℓ := hL0.trans hℓ
  have hL2 : 0 < L ^ 2 := by positivity
  have hε : 0 < ℓ ^ 2 / L ^ 2 - 1 := by
    rw [sub_pos, lt_div_iff₀ hL2, one_mul]
    exact pow_lt_pow_left₀ hℓ hL0.le (by norm_num)
  obtain ⟨T, hT⟩ := cores.accuracy_decay _ hε
  refine ⟨T, fun t ht hTt => (hlen t ht).trans ?_⟩
  have htpos : 0 < t := (cores.start_pos).trans_le (M.exterior.after_cores.trans ht)
  have hacc := hT t hTt
  have h1 : (1 + cores.accuracy t) * L ^ 2 < ℓ ^ 2 := by
    rw [← lt_div_iff₀ hL2]
    linarith
  have haccpos := cores.accuracy_pos t (M.exterior.after_cores.trans ht)
  refine (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hL0.le)
    (mul_nonneg hℓ0.le (Real.sqrt_nonneg _))).mp ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt htpos.le]
  nlinarith


theorem PrescribedCuspMeridian.loop_velocity_ne_zero (M : PrescribedCuspMeridian cores)
    (s : ℝ) : mfderiv 𝓘(ℝ, ℝ) torusModel (loopLift M.loop) s 1 ≠ 0 :=
  DifferentialGeometry.Geometry.Riemannian.Geodesic.loop_velocity_ne_zero_of_isEmbedding _ M.loop M.smooth M.geodesic M.embedded s

theorem PrescribedCuspMeridian.velocity_transported (M : PrescribedCuspMeridian cores)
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
  have hball := M.slice_mem_ball t ht s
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
        (loopLift M.loop s, halfZero)) := congrFun (M.transported_eq_comp t ht) s
  refine ⟨hagree.trans (heq_of_eq heq.symm), hsp, ?_⟩
  exact DifferentialGeometry.Analysis.Estimates.sqrt_mul_sqrt_lt_of_lt_div (metric_inner_self_nonneg _ _ _)
    (cores.accuracy_pos t ht') htpos hsp

theorem PrescribedCuspMeridian.eventually_velocity_small (M : PrescribedCuspMeridian cores)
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
  obtain ⟨P, hI, hm, h⟩ := M.velocity_transported t ht s
  exact ⟨P, hI, hm, h.2.2.trans (hT t hTt)⟩

theorem PrescribedCuspMeridian.slice_contMDiff (M : PrescribedCuspMeridian cores) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun s : ℝ => (M.exterior.truncation M.model).cuspMap M.port
      (loopLift M.loop s, halfZero)) :=
  ((M.exterior.truncation M.model).cuspEmbedding M.port).contMDiff.comp
    (M.smooth.prodMk contMDiff_const)

theorem PrescribedCuspMeridian.transported_contMDiff (M : PrescribedCuspMeridian cores)
    (t : ℝ) (ht : M.exterior.start ≤ t) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (loopLift (M.transported t ht)) := by
  have ht' : cores.start ≤ t := M.exterior.after_cores.trans ht
  rw [M.transported_eq_comp t ht]
  exact (cores.smooth M.model t ht').comp_contMDiff M.slice_contMDiff
    (fun s => cores.advertised_ball M.model t ht' (M.slice_mem_ball t ht s))

theorem PrescribedCuspMeridian.transported_periodic (M : PrescribedCuspMeridian cores)
    (t : ℝ) (ht : M.exterior.start ≤ t) (x : ℝ) :
    loopLift (M.transported t ht) (x + 1) = loopLift (M.transported t ht) x := by
  have := loopLift_add_intCast (M.transported t ht) x 1
  rwa [Int.cast_one] at this

theorem PrescribedCuspMeridian.transported_velocity_ne_zero (M : PrescribedCuspMeridian cores)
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
    have h2 := HyperbolicTruncation.cuspSlice_inner_eq (M.exterior.truncation M.model) M.port M.loop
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
