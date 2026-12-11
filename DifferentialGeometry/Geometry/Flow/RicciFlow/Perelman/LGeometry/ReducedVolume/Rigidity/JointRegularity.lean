module

public import DifferentialGeometry.Analysis.Calculus.Cutoff.Clamp.RadialBump
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Estimates.ScalarGradientSlab
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Ray.CompleteDomain
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Ray.TerminalVariation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedLength.FinitePoleRegularity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume.Rigidity.GaussianJacobian
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.MinVector
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open _root_.Bundle Filter Set
open scoped ContDiff _root_.Manifold _root_.Topology

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {D : Analysis.TimeInterval.RealTimeInterval}

theorem contDiffAt_lRegularizedAction_lRegularizedCurve
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (T : ℝ) (x : M) {Z : E} {b : ℝ}
    (hb0 : 0 < b) (hb : b ∈ lRegularizedDomain S D T x Z) :
    ContDiffAt ℝ ∞
      (fun q : E × ℝ => lRegularizedAction S T (lRegularizedCurve S D T x q.1) 0 q.2)
      (Z, b) := by
  obtain ⟨J, hJopen, hJconn, h0J, hbJ, hchosen⟩ :=
    lRegularizedChosen_spec S T x Z hb
  obtain ⟨V, hVopen, hZV, K, hKopen, hKconn, h0K, hbK,
      alpha, _halpha, hcurves⟩ :=
    lRegularizedFamily_extend S hS T hJopen hJconn h0J hbJ hchosen
  obtain ⟨rho, a, d, ha0, hbd, hrho, hrho_id, _hrhoDeriv, hrhoK⟩ :=
    DifferentialGeometry.exists_smooth_time_clamp_range_subset
      hKopen hb0 (hKconn.ordConnected.out h0K hbK)
  let z : E × ℝ := (Z, b)
  let O : Set (E × ℝ) := V ×ˢ Ioo 0 d
  have hO : IsOpen O := hVopen.prod isOpen_Ioo
  have hzO : z ∈ O := ⟨hZV, hb0, hbd⟩
  obtain ⟨eps, heps, hball⟩ := (Metric.isOpen_iff.mp hO) z hzO
  let bump : ContDiffBump (0 : E × ℝ) :=
    { rIn := eps / 2
      rOut := eps
      rIn_pos := half_pos heps
      rIn_lt_rOut := half_lt_self heps }
  let phi : E × ℝ → E × ℝ := fun q => z + bump.radial (q - z)
  have hphi : ContDiff ℝ ∞ phi :=
    contDiff_const.add (bump.radial_contDiff.comp (contDiff_id.sub contDiff_const))
  have hphiO : ∀ q : E × ℝ, phi q ∈ O := by
    intro q
    apply hball
    have hq := bump.radial_mapsTo (Set.mem_univ (q - z))
    rw [Metric.mem_ball] at hq ⊢
    change dist (z + bump.radial (q - z)) z < eps
    simpa only [dist_eq_norm, add_sub_cancel_left, sub_zero] using hq
  have hVK : V ×ˢ K ⊆ lRegularizedJointDom S D T x := by
    intro q hq
    change q.2 ∈ lRegularizedDomain S D T x q.1
    exact ⟨fun s => alpha (q.1, s), K, hKopen, hKconn, h0K, hq.2,
      hcurves q.1 hq.1⟩
  have hlag := (contDiffOn_lRegularizedLagrangian_lRegularizedCurve S hS T x).mono hVK
  let G : (E × ℝ) → ℝ → ℝ := fun q u =>
    (phi q).2 * lRegularizedLagrangian S T
      (lRegularizedCurve S D T x (phi q).1) (rho ((phi q).2 * u))
  have hG : ContDiffOn ℝ ∞
      (fun q : (E × ℝ) × ℝ => G q.1 q.2) Set.univ := by
    intro q _hq
    have hp : ContDiffAt ℝ ∞ (fun r : (E × ℝ) × ℝ => phi r.1) q :=
      hphi.contDiffAt.comp q contDiffAt_fst
    have ht : ContDiffAt ℝ ∞
        (fun r : (E × ℝ) × ℝ => rho ((phi r.1).2 * r.2)) q :=
      hrho.contDiffAt.comp q (hp.snd.mul contDiffAt_snd)
    have hpair := hp.fst.prodMk ht
    have hmem : ((phi q.1).1, rho ((phi q.1).2 * q.2)) ∈ V ×ˢ K :=
      ⟨(hphiO q.1).1, hrhoK _⟩
    have hc := (hlag.contDiffAt
      ((hVopen.prod hKopen).mem_nhds hmem)).comp q hpair
    exact (hp.snd.mul hc).contDiffWithinAt
  let A : E × ℝ → ℝ := fun q => ∫ u in (0 : ℝ)..1, G q u
  have hA : ContDiffOn ℝ ∞ A Set.univ :=
    DifferentialGeometry.Analysis.Calculus.contDiffOn_paramIntervalIntegral
      (E₀ := E × ℝ) G hG
  let U : Set (E × ℝ) := Metric.ball z (eps / 2)
  have hU : IsOpen U := Metric.isOpen_ball
  have hzU : z ∈ U := by
    change z ∈ Metric.ball z (eps / 2)
    simpa only [Metric.mem_ball, dist_self] using half_pos heps
  have heq : A =ᶠ[𝓝 z] fun q =>
      lRegularizedAction S T (lRegularizedCurve S D T x q.1) 0 q.2 := by
    filter_upwards [hU.mem_nhds hzU] with q hq
    have hrad : bump.radial (q - z) = q - z := by
      apply bump.radial_eq_self
      rw [Metric.mem_closedBall, dist_zero_right]
      simpa only [Metric.mem_ball, dist_eq_norm] using
        (Metric.mem_ball.mp hq).le
    have hphiq : phi q = q := by
      change z + bump.radial (q - z) = q
      rw [hrad]
      abel
    have hqO : q ∈ O := by simpa only [hphiq] using hphiO q
    have hclamp : Set.EqOn (fun u : ℝ => rho (q.2 * u))
        (fun u : ℝ => q.2 * u) (Icc 0 1) := by
      intro u hu
      apply hrho_id
      exact ⟨ha0.le.trans (mul_nonneg hqO.2.1.le hu.1),
        (mul_le_of_le_one_right hqO.2.1.le hu.2).trans hqO.2.2.le⟩
    have hcongr : A q = ∫ u in (0 : ℝ)..1,
        q.2 * lRegularizedLagrangian S T (lRegularizedCurve S D T x q.1) (q.2 * u) := by
      apply intervalIntegral.integral_congr
      intro u hu
      have hu' : u ∈ Icc (0 : ℝ) 1 := by
        simpa only [Set.uIcc_of_le zero_le_one] using hu
      simp only [G, hphiq, hclamp hu']
    rw [hcongr]
    simp only [lRegularizedAction]
    simpa only [smul_eq_mul, zero_mul, one_mul, mul_zero, mul_one,
      intervalIntegral.integral_const_mul] using
      (intervalIntegral.smul_integral_comp_mul_left
        (a := (0 : ℝ)) (b := (1 : ℝ))
        (fun r => lRegularizedLagrangian S T (lRegularizedCurve S D T x q.1) r) q.2)
  exact ((hA z (Set.mem_univ z)).contDiffAt Filter.univ_mem).congr_of_eventuallyEq heq.symm

theorem contDiffAt_lRegularizedAction_lRegularizedCurve_sqrt
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (T : ℝ) (x : M) {Z : E} {tau : ℝ}
    (hdom : (Z, tau) ∈ lExpPosDom S D T x) :
    ContDiffAt ℝ ∞
      (fun q : E × ℝ => lRegularizedAction S T (lRegularizedCurve S D T x q.1)
        0 (Real.sqrt q.2)) (Z, tau) := by
  have htau := ((mem_lExpPosDom S T x Z tau).mp hdom).1
  have hb := ((mem_lExpPosDom S T x Z tau).mp hdom).2.2
  have hA := contDiffAt_lRegularizedAction_lRegularizedCurve
    S hS T x (Real.sqrt_pos.mpr htau) hb
  have hpair : ContDiffAt ℝ ∞ (fun q : E × ℝ => (q.1, Real.sqrt q.2)) (Z, tau) :=
    contDiffAt_fst.prodMk ((Real.contDiffAt_sqrt htau.ne').comp (Z, tau) contDiffAt_snd)
  exact hA.comp (Z, tau) hpair

end DifferentialGeometry.RicciFlow.Perelman
end

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open _root_.Bundle Filter Set
open scoped ContDiff _root_.Manifold _root_.Topology

variable {E H M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval}

theorem lCost_joint_contMDiffAt_of_rm
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (T : ℝ) (hg : RiemannianMetricComplete (S.metric T)) (x : M)
    (hRm : ∀ sigma : ℝ, 0 < sigma → Icc (T - sigma) T ⊆ D.regular →
      ∃ K : ℝ, ∀ t ∈ Icc (T - sigma) T, ∀ z : M,
        DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (S.metric t) z 4 (S.rm04 t z) ≤ K)
    {Z : E} {tau : ℝ} (htau : 0 < tau) (hZ : Z ∈ lInjDomain S D T x tau) :
    ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun q : M × ℝ => lCost S T x q.1 q.2) (lExp S D T x Z tau, tau) := by
  obtain ⟨sigma, hsigma, hmin⟩ := hZ
  have hminTau : (Z, tau) ∈ lMinDomain S D T x :=
    lMinDomain_down_of_slab_bounds S hS T x hRm Z hmin htau hsigma.le
  have hdom : (Z, tau) ∈ lExpPosDom S D T x :=
    ((mem_lMinDomain S T x Z tau).1 hminTau).1
  have hnconj : ¬ IsLConjugate S D T x Z tau :=
    lMinimizingVector_nconj_lt_of_slab_bounds S hS T x hRm hmin hsigma
  let J := (modelWithCornersSelf ℝ E).prod (modelWithCornersSelf ℝ ℝ)
  let K := I.prod (modelWithCornersSelf ℝ ℝ)
  let F : E × ℝ → M × ℝ := fun q => (lExp S D T x q.1 q.2, q.2)
  let hloc : IsLocalDiffeomorphAt J K ∞ F (Z, tau) :=
    lExpTime_local S hS T x Z tau hdom hnconj
  let p : M × ℝ → E × ℝ := hloc.localInverse
  let y : M × ℝ := (lExp S D T x Z tau, tau)
  let A : E × ℝ → ℝ := fun q =>
    lRegularizedAction S T (lRegularizedCurve S D T x q.1) 0 (Real.sqrt q.2)
  have hp0 : p y = (Z, tau) := hloc.localInverse_left_inv hloc.localInverse_mem_target
  have hp : ContMDiffAt K J ∞ p y := hloc.contMDiffAt_localInverse
  have hA : ContMDiffAt J 𝓘(ℝ) ∞ A (Z, tau) := by
    have h := contDiffAt_lRegularizedAction_lRegularizedCurve_sqrt S hS T x hdom
    rw [← contMDiffAt_iff_contDiffAt, modelWithCornersSelf_prod,
      ← chartedSpaceSelf_prod] at h
    exact h
  have hAp : ContMDiffAt K 𝓘(ℝ) ∞ (A ∘ p) y := by
    have hA' : ContMDiffAt J 𝓘(ℝ) ∞ A (p y) := by rw [hp0]; exact hA
    exact hA'.comp y hp
  have heq : A ∘ p =ᶠ[𝓝 y] fun q : M × ℝ => lCost S T x q.1 q.2 := by
    let rho : ℝ := (tau + sigma) / 2
    have htRho : tau < rho := by dsimp only [rho]; linarith only [hsigma]
    have hRhoS : rho < sigma := by dsimp only [rho]; linarith only [hsigma]
    have hZrho : Z ∈ lInjDomain S D T x rho := ⟨sigma, hRhoS, hmin⟩
    have hsrc : hloc.localInverse.source ∈ 𝓝 y :=
      hloc.localInverse_open_source.mem_nhds hloc.localInverse_mem_source
    have htime : ∀ᶠ q : M × ℝ in 𝓝 y, q.2 ∈ Ioo (0 : ℝ) rho :=
      continuousAt_snd.eventually (isOpen_Ioo.mem_nhds ⟨htau, htRho⟩)
    have hinj : ∀ᶠ q : M × ℝ in 𝓝 y, (p q).1 ∈ lInjDomain S D T x rho := by
      apply hp.continuousAt.fst.eventually
      change lInjDomain S D T x rho ∈ 𝓝 (p y).1
      rw [hp0]
      exact (lInj_isOpen_of_rm S hS T hg x hRm rho).mem_nhds hZrho
    filter_upwards [hsrc, htime, hinj] with q hqSource hqTime hqInj
    have hright := hloc.localInverse_right_inv hqSource
    have hp2 : (p q).2 = q.2 := by
      simpa only [F, p] using congrArg Prod.snd hright
    have hend : lExp S D T x (p q).1 q.2 = q.1 := by
      have hh : lExp S D T x (p q).1 (p q).2 = q.1 := by
        simpa only [F, p] using congrArg Prod.fst hright
      rwa [hp2] at hh
    obtain ⟨theta, hRhoTheta, hWmin⟩ := hqInj
    have hminq : ((p q).1, q.2) ∈ lMinDomain S D T x :=
      lMinDomain_down_of_slab_bounds S hS T x hRm (p q).1 hWmin hqTime.1
        (hqTime.2.trans hRhoTheta).le
    have hcost := ((mem_lMinDomain S T x (p q).1 q.2).mp hminq).2
    change lRegularizedAction S T (lRegularizedCurve S D T x (p q).1)
      0 (Real.sqrt (p q).2) = lCost S T x q.1 q.2
    rw [hp2]
    calc
      lRegularizedAction S T (lRegularizedCurve S D T x (p q).1) 0 (Real.sqrt q.2) =
          lLength S T (fun r => lExp S D T x (p q).1 r) 0 q.2 :=
        (lLength_squareRootReparametrization_eq_lRegularizedAction S T
          (lRegularizedCurve S D T x (p q).1) q.2 hqTime.1.le).symm
      _ = lCost S T x (lExp S D T x (p q).1 q.2) q.2 := hcost
      _ = lCost S T x q.1 q.2 := by rw [hend]
  exact hAp.congr_of_eventuallyEq heq.symm

theorem redLength_joint_contMDiffAt_of_rm
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (T : ℝ) (hg : RiemannianMetricComplete (S.metric T)) (x : M)
    (hRm : ∀ sigma : ℝ, 0 < sigma → Icc (T - sigma) T ⊆ D.regular →
      ∃ K : ℝ, ∀ t ∈ Icc (T - sigma) T, ∀ z : M,
        DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (S.metric t) z 4 (S.rm04 t z) ≤ K)
    {Z : E} {tau : ℝ} (htau : 0 < tau) (hZ : Z ∈ lInjDomain S D T x tau) :
    ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun q : M × ℝ => redLength S T x q.1 q.2) (lExp S D T x Z tau, tau) := by
  have hc := lCost_joint_contMDiffAt_of_rm S hS T hg x hRm htau hZ
  have hsqrt : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun q : M × ℝ => Real.sqrt q.2) (lExp S D T x Z tau, tau) :=
    (Real.contDiffAt_sqrt htau.ne').contMDiffAt.comp _ contMDiffAt_snd
  have hden : (2 : ℝ) * Real.sqrt tau ≠ 0 :=
    mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr htau).ne'
  exact hc.div₀ ((contMDiffAt_const (c := (2 : ℝ))).mul hsqrt) hden

theorem isOpen_lInjDomain_spacetime_image_of_rm
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (T : ℝ) (hg : RiemannianMetricComplete (S.metric T)) (x : M)
    (hRm : ∀ sigma : ℝ, 0 < sigma → Icc (T - sigma) T ⊆ D.regular →
      ∃ K : ℝ, ∀ t ∈ Icc (T - sigma) T, ∀ z : M,
        DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (S.metric t) z 4 (S.rm04 t z) ≤ K) :
    IsOpen {q : M × ℝ | 0 < q.2 ∧
      ∃ Z ∈ lInjDomain S D T x q.2, lExp S D T x Z q.2 = q.1} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨y, tau⟩ ⟨htau, Z, hZ, hend⟩
  dsimp only at htau hZ hend
  subst y
  obtain ⟨sigma, hsigma, hmin⟩ := hZ
  have hminTau : (Z, tau) ∈ lMinDomain S D T x :=
    lMinDomain_down_of_slab_bounds S hS T x hRm Z hmin htau hsigma.le
  have hdom := ((mem_lMinDomain S T x Z tau).mp hminTau).1
  have hnconj := lMinimizingVector_nconj_lt_of_slab_bounds S hS T x hRm hmin hsigma
  let J := (modelWithCornersSelf ℝ E).prod (modelWithCornersSelf ℝ ℝ)
  let K := I.prod (modelWithCornersSelf ℝ ℝ)
  let F : E × ℝ → M × ℝ := fun q => (lExp S D T x q.1 q.2, q.2)
  let hloc : IsLocalDiffeomorphAt J K ∞ F (Z, tau) :=
    lExpTime_local S hS T x Z tau hdom hnconj
  let p : M × ℝ → E × ℝ := hloc.localInverse
  let y : M × ℝ := (lExp S D T x Z tau, tau)
  have hp0 : p y = (Z, tau) := hloc.localInverse_left_inv hloc.localInverse_mem_target
  have hp : ContinuousAt p y := hloc.contMDiffAt_localInverse.continuousAt
  let rho : ℝ := (tau + sigma) / 2
  have htRho : tau < rho := by dsimp only [rho]; linarith only [hsigma]
  have hRhoS : rho < sigma := by dsimp only [rho]; linarith only [hsigma]
  have hZrho : Z ∈ lInjDomain S D T x rho := ⟨sigma, hRhoS, hmin⟩
  have hsrc : hloc.localInverse.source ∈ 𝓝 y :=
    hloc.localInverse_open_source.mem_nhds hloc.localInverse_mem_source
  have htime : ∀ᶠ q : M × ℝ in 𝓝 y, q.2 ∈ Ioo (0 : ℝ) rho :=
    continuousAt_snd.eventually (isOpen_Ioo.mem_nhds ⟨htau, htRho⟩)
  have hinj : ∀ᶠ q : M × ℝ in 𝓝 y, (p q).1 ∈ lInjDomain S D T x rho := by
    apply hp.fst.eventually
    change lInjDomain S D T x rho ∈ 𝓝 (p y).1
    rw [hp0]
    exact (lInj_isOpen_of_rm S hS T hg x hRm rho).mem_nhds hZrho
  filter_upwards [hsrc, htime, hinj] with q hqSource hqTime hqInj
  refine ⟨hqTime.1, (p q).1, ?_, ?_⟩
  · obtain ⟨theta, hRhoTheta, hWmin⟩ := hqInj
    exact ⟨theta, hqTime.2.trans hRhoTheta, hWmin⟩
  · have hright := hloc.localInverse_right_inv hqSource
    have hp2 : (p q).2 = q.2 := by
      simpa only [F, p] using congrArg Prod.snd hright
    have hh : lExp S D T x (p q).1 (p q).2 = q.1 := by
      simpa only [F, p] using congrArg Prod.fst hright
    rwa [hp2] at hh

theorem redLength_joint_contMDiffOn_of_rm
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (T : ℝ) (hg : RiemannianMetricComplete (S.metric T)) (x : M)
    (hRm : ∀ sigma : ℝ, 0 < sigma → Icc (T - sigma) T ⊆ D.regular →
      ∃ K : ℝ, ∀ t ∈ Icc (T - sigma) T, ∀ z : M,
        DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (S.metric t) z 4 (S.rm04 t z) ≤ K) :
    ContMDiffOn (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun q : M × ℝ => redLength S T x q.1 q.2)
      {q : M × ℝ | 0 < q.2 ∧
        ∃ Z ∈ lInjDomain S D T x q.2, lExp S D T x Z q.2 = q.1} := by
  rintro ⟨y, tau⟩ ⟨htau, Z, hZ, hend⟩
  dsimp only at htau hZ hend
  subst y
  exact (redLength_joint_contMDiffAt_of_rm S hS T hg x hRm htau hZ).contMDiffWithinAt

theorem exists_lInjDomain_spacetime_rectangle_of_rm
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (T : ℝ) (hg : RiemannianMetricComplete (S.metric T)) (x : M)
    (hRm : ∀ sigma : ℝ, 0 < sigma → Icc (T - sigma) T ⊆ D.regular →
      ∃ K : ℝ, ∀ t ∈ Icc (T - sigma) T, ∀ z : M,
        DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (S.metric t) z 4 (S.rm04 t z) ≤ K)
    {Z : E} {tau : ℝ} (htau : 0 < tau) (hZ : Z ∈ lInjDomain S D T x tau) :
    ∃ U : TopologicalSpace.Opens M, lExp S D T x Z tau ∈ U ∧
      ∃ a b : ℝ, 0 < a ∧ a < tau ∧ tau < b ∧
        ∀ r ∈ Icc a b, ∀ y ∈ U,
          ∃ W ∈ lInjDomain S D T x r, lExp S D T x W r = y := by
  have hO := isOpen_lInjDomain_spacetime_image_of_rm S hS T hg x hRm
  have hmem : (lExp S D T x Z tau, tau) ∈ {q : M × ℝ | 0 < q.2 ∧
      ∃ W ∈ lInjDomain S D T x q.2, lExp S D T x W q.2 = q.1} :=
    ⟨htau, Z, hZ, rfl⟩
  obtain ⟨U, V, hU, hyU, hV, htV, hUV⟩ :=
    mem_nhds_prod_iff'.mp (hO.mem_nhds hmem)
  have htime : V ∩ Ioi (0 : ℝ) ∈ 𝓝 tau :=
    (hV.inter isOpen_Ioi).mem_nhds ⟨htV, htau⟩
  obtain ⟨l, u, hlt, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.mp htime
  let a : ℝ := (l + tau) / 2
  let b : ℝ := (tau + u) / 2
  have hla : l < a := by dsimp only [a]; linarith only [hlt.1]
  have hat : a < tau := by dsimp only [a]; linarith only [hlt.1]
  have htb : tau < b := by dsimp only [b]; linarith only [hlt.2]
  have hbu : b < u := by dsimp only [b]; linarith only [hlt.2]
  have ha0 : 0 < a := (hlu ⟨hla, hat.trans hlt.2⟩).2
  refine ⟨⟨U, hU⟩, hyU, a, b, ha0, hat, htb, ?_⟩
  intro r hr y hy
  have hrV : r ∈ V := (hlu ⟨hla.trans_le hr.1, hr.2.trans_lt hbu⟩).1
  exact (hUV (show (y, r) ∈ U ×ˢ V from ⟨hy, hrV⟩)).2

end DifferentialGeometry.RicciFlow.Perelman
end

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E H M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval}

theorem lMinSlice_closed_of_rm
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (T : ℝ) (hg : RiemannianMetricComplete (S.metric T)) (x : M)
    (hRm : ∀ sigma : ℝ, 0 < sigma → Icc (T - sigma) T ⊆ D.regular →
      ∃ K : ℝ, ∀ t ∈ Icc (T - sigma) T, ∀ y : M,
        normSq0S (S.metric t) y 4 (S.rm04 t y) ≤ K)
    {tau : ℝ} (htau : 0 < tau) (hslab : Icc (T - tau) T ⊆ D.regular) :
    IsClosed {Z : E | (Z, tau) ∈ lMinDomain S D T x} := by
  have hleft : T - tau ∈ D.regular := hslab ⟨le_rfl, sub_le_self T htau.le⟩
  obtain ⟨a, ha, hareg⟩ := mem_nhdsLE_iff_exists_Icc_subset.mp
    (nhdsWithin_le_nhds (D.regular_isOpen.mem_nhds hleft))
  have hwide : Icc a T ⊆ D.regular := by
    intro t ht
    rcases le_total t (T - tau) with htl | hlt
    · exact hareg ⟨ht.1, htl⟩
    · exact hslab ⟨hlt, ht.2⟩
  have hsig : 0 < T - a := by linarith
  have hwide' : Icc (T - (T - a)) T ⊆ D.regular := by
    simpa only [sub_sub_cancel] using hwide
  obtain ⟨K, hK'⟩ := hRm (T - a) hsig hwide'
  have hK : ∀ t ∈ Icc a T, ∀ y : M,
      normSq0S (S.metric t) y 4 (S.rm04 t y) ≤ K := by
    simpa only [sub_sub_cancel] using hK'
  have hcomplete : ∀ t ∈ Icc a T, RiemannianMetricComplete (S.metric t) := by
    intro t ht
    exact complete_of_curvature_bound S hS
      (fun r hr => D.regular_subset (hwide hr))
      (fun r hr => hwide ⟨hr.1.le, hr.2.le⟩) hK ht
      ⟨by linarith, le_rfl⟩ hg
  obtain ⟨G, hG, hgrad⟩ := exists_uniform_scalar_gradient_bound_on_Icc hS ha hwide
    hcomplete hK
  have hKsmall : ∀ t ∈ Icc (T - tau) T, ∀ y : M,
      normSq0S (S.metric t) y 4 (S.rm04 t y) ≤ K :=
    fun t ht y => hK t ⟨ha.le.trans ht.1, ht.2⟩ y
  rw [← isSeqClosed_iff_isClosed]
  intro Z Z₀ hmin hZ
  have hb : 0 < Real.sqrt tau := Real.sqrt_pos.mpr htau
  have hb2 : (Real.sqrt tau) ^ 2 = tau := Real.sq_sqrt htau.le
  have hregSq : Icc (T - (Real.sqrt tau) ^ 2) T ⊆ D.regular := by
    simpa only [hb2] using hslab
  have hKsq : ∀ t ∈ Icc (T - (Real.sqrt tau) ^ 2) T, ∀ y : M,
      normSq0S (S.metric t) y 4 (S.rm04 t y) ≤ K := by
    simpa only [hb2] using hKsmall
  have hgradsq : ∀ t ∈ Icc (T - (Real.sqrt tau) ^ 2) T,
      ∀ y : M, ∀ v : TangentSpace I y,
        |(S.metric t).inner y (gradientFun (S.metric t) (S.scalar t) y) v| ≤
          G * Real.sqrt ((S.metric t).inner y v v) := by
    simpa only [hb2] using hgrad
  have hdom : (Z₀, tau) ∈ lExpPosDom S D T x := by
    apply (mem_lExpPosDom S T x Z₀ tau).mpr
    refine ⟨htau, htau.le, ?_⟩
    exact mem_lRegularizedDomain_of_complete_of_scalar_gradient_bound S hS T x Z₀ hg
      hb.le hG hregSq hKsq hgradsq
  apply lMinVec_lim_of_bdd S hS T x hmin hZ hdom
  intro y
  exact lRegularizedCosts_bdd_rm S hS K T 0 (Real.sqrt tau) le_rfl hb.le
    hregSq hKsq x y

end DifferentialGeometry.RicciFlow.Perelman
end

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open _root_.Bundle Filter Set MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Chart
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E H M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  [ConnectedSpace M] {D : Analysis.TimeInterval.RealTimeInterval}

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

theorem lMinDomain_slice_eq_univ_of_redVolume_eq_one
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (T : ℝ) (hg : RiemannianMetricComplete (S.metric T)) (x : M)
    (hRm : ∀ sigma : ℝ, 0 < sigma → Icc (T - sigma) T ⊆ D.regular →
      ∃ K : ℝ, ∀ t ∈ Icc (T - sigma) T, ∀ y : M,
        normSq0S (S.metric t) y 4 (S.rm04 t y) ≤ K)
    {tau : ℝ} (htau : 0 < tau) (hslab : Icc (T - tau) T ⊆ D.regular)
    (hvol : redVolume S T x tau = 1) :
    {Z : E | (Z, tau) ∈ lMinDomain S D T x} = univ := by
  have hclosed := lMinSlice_closed_of_rm S hS T hg x hRm htau hslab
  apply (hclosed.ae_eq_univ_iff_eq (μ := modelHaar)).mp
  filter_upwards [ae_mem_lInjDomain_of_redVolume_eq_one S hS T hg x hRm htau hslab hvol]
    with Z hZ
  have hmin : (Z, tau) ∈ lMinDomain S D T x := by
    obtain ⟨sigma, hsigma, hmin⟩ := hZ
    have hdom := ((mem_lMinDomain S T x Z sigma).mp hmin).1
    have hreg : Icc (T - sigma) T ⊆ D.regular := by
      intro t ht
      have ht0 : 0 ≤ T - t := sub_nonneg.mpr ht.2
      have htS : T - t ≤ sigma := by linarith only [ht.1]
      have hsqrt : Real.sqrt (T - t) ∈ Icc (0 : ℝ) (Real.sqrt sigma) :=
        ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt htS⟩
      have h := lExpPosDom_regularity S T x Z hdom hsqrt
      have heq : T - (Real.sqrt (T - t)) ^ 2 = t := by
        rw [Real.sq_sqrt ht0]
        ring
      simpa only [heq] using h
    obtain ⟨K, hK⟩ := hRm sigma (htau.trans hsigma) hreg
    exact lMinDomain_down_of_rm S hS K T x Z hmin htau hsigma.le hK
  exact (iff_of_true hmin (mem_univ Z))

theorem lInjDomain_eq_univ_of_redVolume_eq_one
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (T : ℝ) (hg : RiemannianMetricComplete (S.metric T)) (x : M)
    (hRm : ∀ sigma : ℝ, 0 < sigma → Icc (T - sigma) T ⊆ D.regular →
      ∃ K : ℝ, ∀ t ∈ Icc (T - sigma) T, ∀ y : M,
        normSq0S (S.metric t) y 4 (S.rm04 t y) ≤ K)
    {tau s : ℝ} (htau : 0 < tau) (hstau : s < tau)
    (hslab : Icc (T - tau) T ⊆ D.regular)
    (hvol : redVolume S T x tau = 1) :
    lInjDomain S D T x s = univ := by
  have hmin := lMinDomain_slice_eq_univ_of_redVolume_eq_one S hS T hg x hRm
    htau hslab hvol
  apply Set.eq_univ_of_forall
  intro Z
  refine ⟨tau, hstau, ?_⟩
  have hZ : Z ∈ {W : E | (W, tau) ∈ lMinDomain S D T x} := by
    rw [hmin]
    exact mem_univ Z
  exact hZ

end DifferentialGeometry.RicciFlow.Perelman
end

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open _root_.Bundle Set
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped _root_.Manifold ContDiff

variable {E H M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  [ConnectedSpace M] {D : Analysis.TimeInterval.RealTimeInterval}

theorem lExp_inj_image_eq_univ_of_redVolume_eq_one
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (T : ℝ) (hg : RiemannianMetricComplete (S.metric T)) (x : M)
    (hRm : ∀ sigma : ℝ, 0 < sigma → Icc (T - sigma) T ⊆ D.regular →
      ∃ K : ℝ, ∀ t ∈ Icc (T - sigma) T, ∀ y : M,
        normSq0S (S.metric t) y 4 (S.rm04 t y) ≤ K)
    {tau s : ℝ} (hs : 0 < s) (hstau : s < tau)
    (hslab : Icc (T - tau) T ⊆ D.regular)
    (hvol : redVolume S T x tau = 1) :
    (fun Z : E => lExp S D T x Z s) '' lInjDomain S D T x s = univ := by
  have hslabs : Icc (T - s) T ⊆ D.regular :=
    (Icc_subset_Icc (sub_le_sub_left hstau.le T) le_rfl).trans hslab
  obtain ⟨K, hK⟩ := hRm s hs hslabs
  have hinj := lInjDomain_eq_univ_of_redVolume_eq_one S hS T hg x hRm
    (hs.trans hstau) hstau hslab hvol
  apply Set.eq_univ_of_forall
  intro y
  obtain ⟨Z, _hmin, hend⟩ := exists_lMin_slab_of_rm S hS K T hg x y s hs hslabs hK
  refine ⟨(Z : E), ?_, hend⟩
  rw [hinj]
  exact mem_univ Z

end DifferentialGeometry.RicciFlow.Perelman
end

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open _root_.Bundle Set
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped _root_.Manifold ContDiff

variable {E H M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  [ConnectedSpace M] {D : Analysis.TimeInterval.RealTimeInterval}

theorem redLength_joint_contMDiffOn_of_redVolume_eq_one
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (T : ℝ) (hg : RiemannianMetricComplete (S.metric T)) (x : M)
    (hRm : ∀ sigma : ℝ, 0 < sigma → Icc (T - sigma) T ⊆ D.regular →
      ∃ K : ℝ, ∀ t ∈ Icc (T - sigma) T, ∀ y : M,
        normSq0S (S.metric t) y 4 (S.rm04 t y) ≤ K)
    {tau : ℝ} (hslab : Icc (T - tau) T ⊆ D.regular)
    (hvol : redVolume S T x tau = 1) :
    ContMDiffOn (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun q : M × ℝ => redLength S T x q.1 q.2) (univ ×ˢ Ioo 0 tau) := by
  apply (redLength_joint_contMDiffOn_of_rm S hS T hg x hRm).mono
  rintro ⟨y, s⟩ ⟨_hy, hs, hstau⟩
  refine ⟨hs, ?_⟩
  have hcoverage := lExp_inj_image_eq_univ_of_redVolume_eq_one S hS T hg x hRm
    hs hstau hslab hvol
  have hy : y ∈ (fun Z : E => lExp S D T x Z s) '' lInjDomain S D T x s := by
    rw [hcoverage]
    exact mem_univ y
  exact hy

end DifferentialGeometry.RicciFlow.Perelman
