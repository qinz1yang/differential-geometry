module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Mathlib.Topology.MetricSpace.Cauchy
public import DifferentialGeometry.Analysis.Elliptic.WithBoundary.DirichletH1EigenBasis
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.ContinuousRepresentative

@[expose] public section

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal
  RealInnerProductSpace Topology

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

open DifferentialGeometry.Analysis.Elliptic.WithBoundary
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

abbrev DirichletL2
    (q : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M) :=
  Lp ℝ 2 (riemannianVolumeMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) q)

private noncomputable def dirichletMassPartialSum
    (q : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
    (s : Finset (DirichletLaplacianEigenIndex q)) :
    H1ComplDirichlet q →L[ℝ] DirichletL2 q :=
  ∑ i ∈ s, (Real.sqrt i.1.1)⁻¹ •
    InnerProductSpace.rankOne ℝ (dirichletLaplacianHilbertBasis q i)
      (dirichletH1HilbertBasis q i)

private noncomputable def dirichletL2PartialSum
    (q : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
    (s : Finset (DirichletLaplacianEigenIndex q)) :
    DirichletL2 q →L[ℝ] DirichletL2 q :=
  ∑ i ∈ s, InnerProductSpace.rankOne ℝ (dirichletLaplacianHilbertBasis q i)
    (dirichletLaplacianHilbertBasis q i)

private theorem dirichletMassPartialSum_apply
    (q : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
    (s : Finset (DirichletLaplacianEigenIndex q))
    (v : H1ComplDirichlet q) :
    dirichletMassPartialSum q s v =
      ∑ i ∈ s, ((Real.sqrt i.1.1)⁻¹ *
        inner ℝ (dirichletH1HilbertBasis q i) v) •
          dirichletLaplacianHilbertBasis q i := by
  classical
  rw [dirichletMassPartialSum, _root_.sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [smul_apply, InnerProductSpace.rankOne_apply, smul_smul]

private theorem dirichletL2PartialSum_apply
    (q : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
    (s : Finset (DirichletLaplacianEigenIndex q))
    (f : DirichletL2 q) :
    dirichletL2PartialSum q s f =
      ∑ i ∈ s, inner ℝ (dirichletLaplacianHilbertBasis q i) f •
        dirichletLaplacianHilbertBasis q i := by
  classical
  rw [dirichletL2PartialSum, _root_.sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  exact InnerProductSpace.rankOne_apply _ _ _

private theorem tendsto_dirichletL2PartialSum
    (q : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
    (f : DirichletL2 q) :
    Tendsto (fun s : Finset (DirichletLaplacianEigenIndex q) =>
      dirichletL2PartialSum q s f) atTop (𝓝 f) := by
  have h := (dirichletLaplacianHilbertBasis q).hasSum_repr f
  change Tendsto (fun s : Finset (DirichletLaplacianEigenIndex q) =>
    ∑ i ∈ s, (dirichletLaplacianHilbertBasis q).repr f i •
      dirichletLaplacianHilbertBasis q i) atTop (𝓝 f) at h
  simpa only [dirichletL2PartialSum_apply,
    (dirichletLaplacianHilbertBasis q).repr_apply_apply] using h

private theorem dirichletMassPartialSum_resolventDirichlet
    (q : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
    (s : Finset (DirichletLaplacianEigenIndex q))
    (f : DirichletL2 q) :
    dirichletMassPartialSum q s (resolventDirichlet q f) =
      dirichletL2PartialSum q s f := by
  classical
  rw [dirichletMassPartialSum_apply, dirichletL2PartialSum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [show inner ℝ (dirichletH1HilbertBasis q i)
      (resolventDirichlet q f) =
        inner ℝ (resolventDirichlet q f)
          (dirichletH1HilbertBasis q i) from real_inner_comm _ _,
    resolventDirichlet_inner_eq_lpFunctional,
    dirichletH1HilbertBasis_apply,
    (H1ComplDirichletToLp q).map_smul,
    H1ComplDirichletToLp_dirichletLaplacianEigenvector,
    real_inner_smul_left]
  congr 1
  have hsqrt : Real.sqrt i.1.1 ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr
      (resolvent_eigenvalue_pos q i.1.property))
  rw [← mul_assoc, inv_mul_cancel₀ hsqrt, one_mul]

private noncomputable def dirichletMassPartialTimeCurve
    (q : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
    {T : ℝ} (s : Finset (DirichletLaplacianEigenIndex q))
    (w : timeH1 (H1ComplDirichlet q) T) :
    timeH1 (DirichletL2 q) T :=
  timeH1.mk (dirichletMassPartialSum q s w.initial)
    ((dirichletMassPartialSum q s).compLpL 2 (timeMeasure T) w.deriv)

private theorem dirichletMassPartialTimeCurve_toFun
    (q : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
    {T : ℝ} (s : Finset (DirichletLaplacianEigenIndex q))
    (w : timeH1 (H1ComplDirichlet q) T)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    (dirichletMassPartialTimeCurve q s w).toFun t =
      dirichletMassPartialSum q s (w.toFun t) := by
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) T :=
    ⟨le_rfl, ht.1.trans ht.2⟩
  have hsub : uIoc (0 : ℝ) t ⊆ Icc (0 : ℝ) T :=
    uIoc_subset_uIcc.trans (uIcc_subset_Icc hzero ht)
  have hcoe := (dirichletMassPartialSum q s).coeFn_compLpL
    (p := 2) (μ := timeMeasure T) w.deriv
  have hcoeTime :
      ((dirichletMassPartialSum q s).compLpL 2
        (timeMeasure T) w.deriv : ℝ → DirichletL2 q) =ᵐ[timeMeasure T]
      fun r => dirichletMassPartialSum q s (w.deriv r) := by
    simpa only [Function.comp_apply] using hcoe
  have hcoeVolume :
      ((dirichletMassPartialSum q s).compLpL 2
        (timeMeasure T) w.deriv : ℝ → DirichletL2 q) =ᵐ[
          volume.restrict (Icc (0 : ℝ) T)]
      fun r => dirichletMassPartialSum q s (w.deriv r) := by
    simpa only [timeMeasure] using hcoeTime
  have hcoeInterval := hcoeVolume.filter_mono
    (ae_mono (Measure.restrict_mono hsub le_rfl))
  have hintegral :
      (∫ r in (0 : ℝ)..t,
          ((dirichletMassPartialSum q s).compLpL 2
            (timeMeasure T) w.deriv) r) =
        ∫ r in (0 : ℝ)..t,
          dirichletMassPartialSum q s (w.deriv r) :=
    intervalIntegral.integral_congr_ae
      (ae_imp_of_ae_restrict hcoeInterval)
  have hmap := (dirichletMassPartialSum q s).intervalIntegral_comp_comm
    (w.intervalIntegrable_deriv hzero ht)
  rw [timeH1.toFun_apply, dirichletMassPartialTimeCurve,
    timeH1.initial_mk, timeH1.deriv_mk,
    hintegral, timeH1.toFun_apply, map_add, ← hmap]

private theorem dirichletMassPartialTimeCurve_init
    (q : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
    {T : ℝ} (s : Finset (DirichletLaplacianEigenIndex q))
    (w : timeH1 (H1ComplDirichlet q) T) (f₀ : DirichletL2 q)
    (hinit : w.initial = resolventDirichlet q f₀) :
    (dirichletMassPartialTimeCurve q s w).initial =
      dirichletL2PartialSum q s f₀ := by
  rw [dirichletMassPartialTimeCurve, timeH1.initial_mk, hinit,
    dirichletMassPartialSum_resolventDirichlet]

private theorem exists_dirichletMassTrace_uniformLimit
    (q : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
    {T : ℝ} (u : timeL2 (H1ComplDirichlet q) T)
    (w : timeH1 (H1ComplDirichlet q) T)
    (f₀ : DirichletL2 q)
    (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) T)
    (hmass : (fun t => resolventDirichlet q
      (H1ComplDirichletToLp q (u t))) =ᵐ[timeMeasure T] w.toFun)
    (htrace : w.toFun τ = resolventDirichlet q f₀) :
    ∃ U : ℝ → DirichletL2 q,
      TendstoUniformlyOn
        (fun s : Finset (DirichletLaplacianEigenIndex q) =>
          (dirichletMassPartialTimeCurve q s w).toFun)
        U atTop (Icc (0 : ℝ) T) := by
  classical
  by_cases hT : 0 < T
  · obtain ⟨U, hU, -, -, -, -⟩ :=
      exists_continuous_representative_of_timeH1_of_ae_eq
        (S := resolventDirichlet q) (T := H1ComplDirichletToLp q)
        (fun x y => resolventDirichlet_inner_eq_lpFunctional q x y)
        (dirichletH1HilbertBasis q) (dirichletLaplacianHilbertBasis q)
        (fun i => i.1.1) (fun i => resolvent_eigenvalue_pos q i.1.property)
        (fun i => by
          rw [dirichletH1HilbertBasis_apply, map_smul,
            H1ComplDirichletToLp_dirichletLaplacianEigenvector])
        hT u w hmass.symm
    refine ⟨U, ?_⟩
    exact hU.congr (Eventually.of_forall fun s => by
      intro r hr
      rw [dirichletMassPartialTimeCurve_toFun q s w hr,
        dirichletMassPartialSum_apply])
  · have hTnonpos : T ≤ 0 := le_of_not_gt hT
    by_cases hTzero : T = 0
    · subst T
      refine ⟨fun _ => f₀, ?_⟩
      rw [show Icc (0 : ℝ) 0 = {0} by simp]
      rw [tendstoUniformlyOn_singleton_iff_tendsto]
      have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 0 := ⟨le_rfl, le_rfl⟩
      have hτ0 : τ = 0 := by simpa only [Icc_self, mem_singleton_iff] using hτ
      have hinit : w.initial = resolventDirichlet q f₀ := by
        rw [← timeH1.toFun_zero]
        simpa only [hτ0] using htrace
      have hcurve (s : Finset (DirichletLaplacianEigenIndex q)) :
          (dirichletMassPartialTimeCurve q s w).toFun 0 =
            dirichletL2PartialSum q s f₀ := by
        rw [timeH1.toFun_zero,
          dirichletMassPartialTimeCurve_init q s w f₀ hinit]
      exact (tendsto_dirichletL2PartialSum q f₀).congr'
        (Eventually.of_forall fun s => (hcurve s).symm)
    · have hEmpty : Icc (0 : ℝ) T = ∅ := Icc_eq_empty (not_le.mpr (lt_of_le_of_ne hTnonpos hTzero))
      refine ⟨fun _ => f₀, ?_⟩
      rw [hEmpty]
      exact tendstoUniformlyOn_empty

private theorem exists_continuous_l2_representative_of_mass_timeH1_of_pos
    (q : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
    {T : ℝ} (hT : 0 < T)
    (u : timeL2 (H1ComplDirichlet q) T)
    (w : timeH1 (H1ComplDirichlet q) T)
    (hmass : (fun t => resolventDirichlet q
      (H1ComplDirichletToLp q (u t))) =ᵐ[timeMeasure T] w.toFun) :
    ∃ U : ℝ → DirichletL2 q,
      ContinuousOn U (Icc (0 : ℝ) T) ∧
      (U =ᵐ[timeMeasure T] fun t => H1ComplDirichletToLp q (u t)) ∧
      ∀ a b, a ∈ Icc (0 : ℝ) T → b ∈ Icc (0 : ℝ) T →
        ‖U b‖ ^ 2 - ‖U a‖ ^ 2 =
          ∫ t in a..b, 2 * inner ℝ (u t) (w.deriv t) := by
  obtain ⟨U, -, hcont, hae, henergy, -⟩ :=
    exists_continuous_representative_of_timeH1_of_ae_eq
      (S := resolventDirichlet q) (T := H1ComplDirichletToLp q)
      (fun x y => resolventDirichlet_inner_eq_lpFunctional q x y)
      (dirichletH1HilbertBasis q) (dirichletLaplacianHilbertBasis q)
      (fun i => i.1.1) (fun i => resolvent_eigenvalue_pos q i.1.property)
      (fun i => by
        rw [dirichletH1HilbertBasis_apply, map_smul,
          H1ComplDirichletToLp_dirichletLaplacianEigenvector])
      hT u w hmass.symm
  refine ⟨U, hcont, hae, fun a b ha hb => ?_⟩
  rw [henergy a b ha hb, ← intervalIntegral.integral_const_mul]

theorem exists_continuous_l2_representative_of_resolvent_timeH1
    (q : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
    {T : ℝ}
    (u : timeL2 (H1ComplDirichlet q) T)
    (w : timeH1 (H1ComplDirichlet q) T)
    (hmass : (fun t => resolventDirichlet q
      (H1ComplDirichletToLp q (u t))) =ᵐ[timeMeasure T] w.toFun) :
    ∃ U : ℝ → DirichletL2 q,
      ContinuousOn U (Icc (0 : ℝ) T) ∧
      (U =ᵐ[timeMeasure T] fun t => H1ComplDirichletToLp q (u t)) ∧
      ∀ a b, a ∈ Icc (0 : ℝ) T → b ∈ Icc (0 : ℝ) T →
        ‖U b‖ ^ 2 - ‖U a‖ ^ 2 =
          ∫ t in a..b, 2 * inner ℝ (u t) (w.deriv t) := by
  by_cases hT : 0 < T
  · exact exists_continuous_l2_representative_of_mass_timeH1_of_pos q hT u w hmass
  · have hT' : T ≤ 0 := le_of_not_gt hT
    refine ⟨fun _ => 0, continuousOn_const, ?_, ?_⟩
    · have hbot : ae (timeMeasure T) = ⊥ :=
        MeasureTheory.ae_eq_bot.mpr (timeMeasure_eq_zero_of_nonpos hT')
      change ∀ᶠ t in ae (timeMeasure T),
        (0 : DirichletL2 q) = H1ComplDirichletToLp q (u t)
      rw [hbot]
      exact Filter.mem_bot
    · intro a b ha hb
      have hab : a = b := by
        rcases ha with ⟨ha, haT⟩
        rcases hb with ⟨hb, hbT⟩
        linarith
      subst b
      simp only [sub_self, intervalIntegral.integral_same]

theorem exists_continuous_l2_representative_of_mass_timeH1
    (q : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
    {T : ℝ} (hT : 0 ≤ T)
    (u : timeL2 (H1ComplDirichlet q) T)
    (w : timeH1 (H1ComplDirichlet q) T)
    (f₀ : DirichletL2 q)
    (hmass : (fun t => resolventDirichlet q
      (H1ComplDirichletToLp q (u t))) =ᵐ[timeMeasure T] w.toFun)
    (hinit : w.initial = resolventDirichlet q f₀) :
    ∃ U : ℝ → DirichletL2 q,
      ContinuousOn U (Icc (0 : ℝ) T) ∧
      (U =ᵐ[timeMeasure T] fun t => H1ComplDirichletToLp q (u t)) ∧
      U 0 = f₀ ∧
      ∀ a b, a ∈ Icc (0 : ℝ) T → b ∈ Icc (0 : ℝ) T →
        ‖U b‖ ^ 2 - ‖U a‖ ^ 2 =
          ∫ t in a..b, 2 * inner ℝ (u t) (w.deriv t) := by
  by_cases hTpos : 0 < T
  · obtain ⟨U, -, hcont, hae, henergy, hinitU⟩ :=
      exists_continuous_representative_of_timeH1_of_ae_eq
        (S := resolventDirichlet q) (T := H1ComplDirichletToLp q)
        (fun x y => resolventDirichlet_inner_eq_lpFunctional q x y)
        (dirichletH1HilbertBasis q) (dirichletLaplacianHilbertBasis q)
        (fun i => i.1.1) (fun i => resolvent_eigenvalue_pos q i.1.property)
        (fun i => by
          rw [dirichletH1HilbertBasis_apply, map_smul,
            H1ComplDirichletToLp_dirichletLaplacianEigenvector])
        hTpos u w hmass.symm
    have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hTpos.le⟩
    have hU0 : U 0 = f₀ :=
      hinitU 0 hzero f₀ (by simpa only [timeH1.toFun_zero] using hinit)
    refine ⟨U, hcont, hae, hU0, fun a b ha hb => ?_⟩
    rw [henergy a b ha hb, ← intervalIntegral.integral_const_mul]
  · have hT0 : T = 0 := le_antisymm (le_of_not_gt hTpos) hT
    subst T
    refine ⟨fun _ => f₀, continuousOn_const, ?_, rfl, ?_⟩
    · have hbot : ae (timeMeasure 0) = ⊥ :=
        MeasureTheory.ae_eq_bot.mpr (timeMeasure_eq_zero_of_nonpos le_rfl)
      change ∀ᶠ t in ae (timeMeasure 0),
        f₀ = H1ComplDirichletToLp q (u t)
      rw [hbot]
      exact Filter.mem_bot
    · intro a b ha hb
      have hab : a = b := by
        rcases ha with ⟨ha, haT⟩
        rcases hb with ⟨hb, hbT⟩
        linarith
      subst b
      simp only [sub_self, intervalIntegral.integral_same]

end DifferentialGeometry.Analysis.Parabolic.Dirichlet

end
