module

public import DifferentialGeometry.Geometry.Comparison.BallCapture
public import DifferentialGeometry.Geometry.Comparison.DistanceHessianLocal
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
public import DifferentialGeometry.Geometry.Metric.Comparison.IntrinsicBallImage
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.SourceTarget

public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped _root_.Topology ContDiff Manifold ENNReal

namespace DifferentialGeometry.Geometry.Metric.Comparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem metricPathELength_comp_le
    (h : SmoothRiemannianMetric I N) (g : SmoothRiemannianMetric J M)
    (F : PartialDiffeomorph I J N M (∞ : WithTop ℕ∞))
    {gamma : ℝ → N} {a b L : ℝ} (hL : 0 ≤ L)
    (hgamma : ContMDiffOn 𝓘(ℝ, ℝ) I 1 gamma (Icc a b))
    (hsource : ∀ s ∈ Icc a b, gamma s ∈ F.source)
    (hupper : ∀ s ∈ Ioo a b, ∀ v : TangentSpace I (gamma s),
      g.inner (F (gamma s)) (mfderiv I J (F : N → M) (gamma s) v)
        (mfderiv I J (F : N → M) (gamma s) v) ≤
      L ^ 2 * h.inner (gamma s) v v) :
    metricPathELength (I := J) g ((F : N → M) ∘ gamma) a b ≤
      ENNReal.ofReal L * metricPathELength (I := I) h gamma a b := by
  rw [metricPathELength_eq, metricPathELength_eq, ← lintegral_const_mul' _ _
    ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
  have hFd := (F.contMDiffOn_toFun.contMDiffAt
    (F.open_source.mem_nhds (hsource s ⟨hs.1.le, hs.2.le⟩))).mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hgd := (hgamma.contMDiffAt (Icc_mem_nhds hs.1 hs.2)).mdifferentiableAt
    (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  rw [← ENNReal.ofReal_mul hL]
  apply ENNReal.ofReal_le_ofReal
  change Real.sqrt (g.inner (F (gamma s))
      (mfderiv 𝓘(ℝ, ℝ) J ((F : N → M) ∘ gamma) s 1)
      (mfderiv 𝓘(ℝ, ℝ) J ((F : N → M) ∘ gamma) s 1)) ≤ _
  rw [mfderiv_comp_apply s hFd hgd]
  calc
    _ ≤ Real.sqrt (L ^ 2 * h.inner (gamma s)
        (mfderiv 𝓘(ℝ, ℝ) I gamma s 1) (mfderiv 𝓘(ℝ, ℝ) I gamma s 1)) :=
      Real.sqrt_le_sqrt (hupper s hs _)
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL]

theorem edistOf_map_le_of_metric_upper_on_ball
    (h : SmoothRiemannianMetric I N) (g : SmoothRiemannianMetric J M)
    (F : PartialDiffeomorph I J N M (∞ : WithTop ℕ∞)) (p y : N)
    {R L : ℝ} (hR : 0 < R) (hL : 0 < L)
    (hsource : riemannianClosedBallOf (I := I) h p R ⊆ F.source)
    (hupper : ∀ z ∈ riemannianClosedBallOf (I := I) h p R,
      ∀ v : TangentSpace I z,
      g.inner (F z) (mfderiv I J (F : N → M) z v)
        (mfderiv I J (F : N → M) z v) ≤ L ^ 2 * h.inner z v v)
    (hy : riemannianEDistOf (I := I) h p y < ENNReal.ofReal R) :
    riemannianEDistOf (I := J) g (F p) (F y) ≤
      ENNReal.ofReal L * riemannianEDistOf (I := I) h p y := by
  let d : ℝ := (riemannianEDistOf (I := I) h p y).toReal
  have hfin : riemannianEDistOf (I := I) h p y ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hy.le
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  have hdR : d < R := by
    have hh := (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).2 hy
    simpa only [ENNReal.toReal_ofReal hR.le] using hh
  have hdeq : ENNReal.ofReal d = riemannianEDistOf (I := I) h p y :=
    ENNReal.ofReal_toReal hfin
  apply ENNReal.le_of_forall_pos_le_add
  intro epsilon hepsilon _
  have heps : 0 < (epsilon : ℝ) := hepsilon
  let eta : ℝ := min ((epsilon : ℝ) / (L + 1)) ((R - d) / 2)
  have heta : 0 < eta := lt_min (div_pos heps (by linarith)) (by linarith)
  have hetale : eta ≤ (epsilon : ℝ) / (L + 1) := min_le_left _ _
  have hLenEta : L * eta ≤ (epsilon : ℝ) := by
    have hh := (le_div_iff₀ (by linarith : 0 < L + 1)).1 hetale
    nlinarith
  have hdeta : d + eta < R := by
    have hh : eta ≤ (R - d) / 2 := min_le_right _ _
    linarith
  have hshort : riemannianEDistOf (I := I) h p y < ENNReal.ofReal (d + eta) := by
    rw [← hdeq]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < d + eta)).2 (by linarith)
  obtain ⟨gamma, hzero, hone, hgamma, hlength⟩ := exists_lt_of_edistOf_lt h hshort
  have hstay : ∀ s ∈ Icc (0 : ℝ) 1,
      gamma s ∈ riemannianClosedBallOf (I := I) h p R := by
    intro s hs
    have hprefix := edistOf_le_metricPathELength h hs.1
      (hgamma.mono (Icc_subset_Icc le_rfl hs.2))
    rw [hzero] at hprefix
    exact ((hprefix.trans (metricPathELength_mono h gamma le_rfl hs.2)).trans
      hlength.le).trans (ENNReal.ofReal_le_ofReal hdeta.le)
  have hmap : ContMDiffOn 𝓘(ℝ, ℝ) J 1 ((F : N → M) ∘ gamma) (Icc 0 1) :=
    (F.contMDiffOn_toFun.of_le (by simp)).comp hgamma
      (fun s hs => hsource (hstay s hs))
  have hdist := edistOf_le_metricPathELength g (by norm_num : (0 : ℝ) ≤ 1) hmap
  simp only [Function.comp_apply, hzero, hone] at hdist
  have hlengthMap := metricPathELength_comp_le h g F hL.le hgamma
    (fun s hs => hsource (hstay s hs))
    (fun s hs => hupper (gamma s) (hstay s ⟨hs.1.le, hs.2.le⟩))
  calc
    _ ≤ ENNReal.ofReal L * metricPathELength (I := I) h gamma 0 1 :=
      hdist.trans hlengthMap
    _ ≤ ENNReal.ofReal L * ENNReal.ofReal (d + eta) := mul_le_mul' le_rfl hlength.le
    _ = ENNReal.ofReal (L * d + L * eta) := by
      rw [← ENNReal.ofReal_mul hL.le, mul_add]
    _ ≤ ENNReal.ofReal (L * d + (epsilon : ℝ)) :=
      ENNReal.ofReal_le_ofReal (add_le_add le_rfl hLenEta)
    _ = ENNReal.ofReal L * riemannianEDistOf (I := I) h p y + epsilon := by
      rw [ENNReal.ofReal_add (mul_nonneg hL.le hd) epsilon.coe_nonneg,
        ENNReal.ofReal_mul hL.le, hdeq]
      simp

theorem edistOf_map_le_of_metric_upper_on_buffered_ball
    (h : SmoothRiemannianMetric I N) (g : SmoothRiemannianMetric J M)
    (F : PartialDiffeomorph I J N M (∞ : WithTop ℕ∞)) (p x y : N)
    {R r L : ℝ} (hr : 0 ≤ r) (hbuffer : 3 * r < R) (hL : 0 < L)
    (hsource : riemannianClosedBallOf (I := I) h p R ⊆ F.source)
    (hupper : ∀ z ∈ riemannianClosedBallOf (I := I) h p R,
      ∀ v : TangentSpace I z,
      g.inner (F z) (mfderiv I J (F : N → M) z v)
        (mfderiv I J (F : N → M) z v) ≤ L ^ 2 * h.inner z v v)
    (hx : x ∈ riemannianClosedBallOf (I := I) h p r)
    (hy : y ∈ riemannianClosedBallOf (I := I) h p r) :
    riemannianEDistOf (I := J) g (F x) (F y) ≤
      ENNReal.ofReal L * riemannianEDistOf (I := I) h x y := by
  have hmargin : 0 < R - r := by linarith
  have hball : riemannianClosedBallOf (I := I) h x (R - r) ⊆
      riemannianClosedBallOf (I := I) h p R := by
    intro z hz
    calc
      riemannianEDistOf (I := I) h p z ≤
          riemannianEDistOf (I := I) h p x + riemannianEDistOf (I := I) h x z :=
        riemannianEDistOf_triangle h p x z
      _ ≤ ENNReal.ofReal r + ENNReal.ofReal (R - r) := add_le_add hx hz
      _ = ENNReal.ofReal R := by
        rw [← ENNReal.ofReal_add hr hmargin.le]
        congr 1
        ring
  have hxy : riemannianEDistOf (I := I) h x y < ENNReal.ofReal (R - r) := by
    have hxp : riemannianEDistOf (I := I) h x p ≤ ENNReal.ofReal r := by
      rw [riemannianEDistOf_comm h x p]
      exact hx
    calc
      _ ≤ riemannianEDistOf (I := I) h x p + riemannianEDistOf (I := I) h p y :=
        riemannianEDistOf_triangle h x p y
      _ ≤ ENNReal.ofReal r + ENNReal.ofReal r := add_le_add hxp hy
      _ = ENNReal.ofReal (2 * r) := by rw [← ENNReal.ofReal_add hr hr, two_mul]
      _ < ENNReal.ofReal (R - r) :=
        (ENNReal.ofReal_lt_ofReal_iff hmargin).2 (by linarith)
  exact edistOf_map_le_of_metric_upper_on_ball h g F x y hmargin hL
    (hball.trans hsource) (fun z hz => hupper z (hball hz)) hxy

theorem riemannianEDistOf_map_le_two_mul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N M : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (h : SmoothRiemannianMetric I N) (g : SmoothRiemannianMetric I M)
    (j : PartialDiffeomorph I I N M ∞) (hsrc : j.source = univ)
    (hupper : ∀ z (v : TangentSpace I z),
      g.inner (j z) (mfderiv I I (j : N → M) z v) (mfderiv I I (j : N → M) z v) ≤
        4 * h.inner z v v)
    (n x : N) :
    riemannianEDistOf g (j n) (j x) ≤ 2 * riemannianEDistOf h n x := by
  by_cases htop : riemannianEDistOf h n x = ⊤
  · rw [htop, ENNReal.mul_top two_ne_zero]
    exact le_top
  · set R := (riemannianEDistOf h n x).toReal + 1 with hR
    have hR0 : 0 < R := by rw [hR]; positivity
    have hlt : riemannianEDistOf h n x < ENNReal.ofReal R := by
      rw [← ENNReal.ofReal_toReal htop]
      exact (ENNReal.ofReal_lt_ofReal_iff hR0).mpr (by rw [hR]; linarith)
    have hmain := edistOf_map_le_of_metric_upper_on_ball
      h g j n x hR0 (by norm_num : (0 : ℝ) < 2) (by rw [hsrc]; exact subset_univ _)
      (fun z _ v => by
        have := hupper z v
        norm_num
        linarith) hlt
    rwa [show ENNReal.ofReal 2 = 2 by norm_num] at hmain

end DifferentialGeometry.Geometry.Metric.Comparison

namespace DifferentialGeometry.Geometry.Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]

theorem abs_edist_map_sub_le_of_metric_close
    (gL : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (Φ : PartialDiffeomorph I J M N ∞) {O x : M} {ε R D : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hcpt : IsCompact (riemannianClosedBallOf gL O R))
    (hsub : riemannianClosedBallOf gL O R ⊆ Φ.source)
    (hmet : ∀ z ∈ Φ.source, ∀ v : TangentSpace I z,
      (1 - ε) * gL.inner z v v ≤
          h.inner (Φ z) (mfderiv I J Φ z v) (mfderiv I J Φ z v) ∧
        h.inner (Φ z) (mfderiv I J Φ z v) (mfderiv I J Φ z v) ≤
          (1 + ε) * gL.inner z v v)
    (hx : x ∈ Φ.source) (hfin : riemannianEDistOf gL O x ≠ ⊤)
    (hD : (riemannianEDistOf gL O x).toReal ≤ D)
    (hDR : (1 + ε) * D < (1 - ε) * R) :
    riemannianEDistOf h (Φ O) (Φ x) ≠ ⊤ ∧
      |(riemannianEDistOf h (Φ O) (Φ x)).toReal -
        (riemannianEDistOf gL O x).toReal| ≤ ε * D := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional J
  set d := (riemannianEDistOf gL O x).toReal with hd_def
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  have hD0 : 0 ≤ D := hd0.trans hD
  have hR0 : 0 < R := by nlinarith
  have hDR' : D < R := by nlinarith
  have hdR : riemannianEDistOf gL O x < ENNReal.ofReal R := by
    rw [← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff hR0).mpr (lt_of_le_of_lt hD hDR')
  have hU := Comparison.edistOf_map_le_of_metric_upper_on_ball
    gL h Φ O x hR0 (Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < 1 + ε)) hsub
    (fun z hz v => by
      rw [Real.sq_sqrt (by linarith)]
      exact (hmet z (hsub hz) v).2) hdR
  have hfinh : riemannianEDistOf h (Φ O) (Φ x) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hU
  set a := (riemannianEDistOf h (Φ O) (Φ x)).toReal with ha_def
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hsq1 : Real.sqrt (1 + ε) ≤ 1 + ε := by
    calc Real.sqrt (1 + ε) ≤ Real.sqrt ((1 + ε) ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hε0])
      _ = 1 + ε := Real.sqrt_sq (by linarith)
  have hsq2 : 1 - ε ≤ Real.sqrt (1 - ε) := by
    calc 1 - ε = Real.sqrt ((1 - ε) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt (1 - ε) := Real.sqrt_le_sqrt (by nlinarith only [hε0, hε1])
  have hau : a ≤ Real.sqrt (1 + ε) * d := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hU
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at this
  set c := Real.sqrt (1 - ε) with hc_def
  have hc0 : 0 < c := Real.sqrt_pos.mpr (by linarith)
  have hstep : ∀ η : ℝ, 0 < η → (a + η) / c + 2 * η ≤ R → d ≤ (a + η) / c + 2 * η := by
    intro η hη hηR
    set R' := (a + η) / c + 2 * η with hR'_def
    have hcpt' : IsCompact (riemannianClosedBallOf gL O R') :=
      hcpt.of_isClosed_subset
        (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf gL O R')
        (fun _ hz => le_trans hz (ENNReal.ofReal_le_ofReal hηR))
    have hsub' : riemannianClosedBallOf gL O R' ⊆ Φ.source :=
      fun z hz => hsub (le_trans hz (ENNReal.ofReal_le_ofReal hηR))
    have hlower : ∀ z ∈ riemannianClosedBallOf gL O R', ∀ v : TangentSpace I z,
        gL.inner z v v ≤ (1 / c) ^ 2 * h.inner (Φ z)
          (mfderiv I J (Φ : M → N) z v)
          (mfderiv I J (Φ : M → N) z v) := by
      intro z hz v
      have h1 := (hmet z (hsub' hz) v).1
      rw [div_pow, one_pow, hc_def, Real.sq_sqrt (by linarith), one_div_mul_eq_div,
        le_div_iff₀ (by linarith)]
      nlinarith only [h1]
    have hO : O ∈ riemannianBallOf gL O η := by
      change riemannianEDistOf gL O O < ENNReal.ofReal η
      rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.mpr hη
    have himg := DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorph.riemannianBallOf_subset_image_of_metric_lower
      gL h Φ (C := 1 / c) (A := a + η) (by positivity) hcpt' hsub' hlower hO
      (by rw [hR'_def, one_div_mul_eq_div]; linarith)
    have hmem : Φ x ∈ riemannianBallOf h (Φ O) (a + η) := by
      change riemannianEDistOf h (Φ O) (Φ x) < ENNReal.ofReal (a + η)
      rw [← ENNReal.ofReal_toReal hfinh]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    obtain ⟨z, hz, hzx⟩ := himg hmem
    have hzx' : z = x := Φ.toPartialEquiv.injOn (hsub' hz) hx hzx
    subst hzx'
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hz
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hac : a / c < R := by
    have h1 : a ≤ (1 + ε) * D :=
      hau.trans ((mul_le_mul_of_nonneg_right hsq1 hd0).trans
        (mul_le_mul_of_nonneg_left hD (by linarith only [hε0])))
    have h2 : (1 + ε) * D < c * R :=
      hDR.trans_le (mul_le_mul_of_nonneg_right hsq2 hR0.le)
    rw [div_lt_iff₀ hc0]
    simpa only [mul_comm c R] using h1.trans_lt h2
  have hlow : c * d ≤ a := by
    have hle : d ≤ a / c := by
      apply le_of_forall_pos_le_add
      intro δ hδ
      set K := 1 / c + 2 with hK
      have hKpos : 0 < K := by positivity
      set η := min δ (R - a / c) / K with hη_def
      have hmin : 0 < min δ (R - a / c) := lt_min hδ (by linarith)
      have hη : 0 < η := div_pos hmin hKpos
      have hexp : (a + η) / c + 2 * η = a / c + min δ (R - a / c) := by
        rw [hη_def, hK]; field_simp; ring
      have := hstep η hη (by rw [hexp]; linarith [min_le_right δ (R - a / c)])
      rw [hexp] at this
      linarith [min_le_left δ (R - a / c)]
    rwa [le_div_iff₀ hc0, mul_comm] at hle
  have hεd : ε * d ≤ ε * D := mul_le_mul_of_nonneg_left hD hε0.le
  have hau' : a ≤ (1 + ε) * d :=
    hau.trans (mul_le_mul_of_nonneg_right hsq1 hd0)
  have hal : (1 - ε) * d ≤ a :=
    (mul_le_mul_of_nonneg_right hsq2 hd0).trans hlow
  refine ⟨hfinh, abs_sub_le_iff.mpr ⟨?_, ?_⟩⟩
  · nlinarith only [hau', hεd]
  · nlinarith only [hal, hεd]

namespace Comparison

open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace ThreeSpace N]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ N] [T2Space N] [SigmaCompactSpace N]
variable {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M}
variable {h : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N}

omit [SigmaCompactSpace M] [SigmaCompactSpace N] in
theorem metricDistance_le_of_isometryOn
    (e : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞)
    (hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z,
      g.inner (e z) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z w) = h.inner z v w)
    {x : N} {R : ℝ} (hcpt : IsCompact (riemannianClosedBallOf h x R))
    (hsrc : riemannianClosedBallOf h x R ⊆ e.source) {y : N} (hy : y ∈ e.source)
    (hyR : e y ∈ riemannianBallOf g (e x) R) :
    Neck.metricDistance h x y ≤ Neck.metricDistance g (e x) (e y) := by
  have hlt : riemannianEDistOf g (e x) (e y) < ENNReal.ofReal R := hyR
  have hfin : riemannianEDistOf g (e x) (e y) ≠ ⊤ := ne_top_of_lt hlt
  let d := (riemannianEDistOf g (e x) (e y)).toReal
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  have hdR : d < R := ENNReal.toReal_lt_of_lt_ofReal hlt
  have hmem : e y ∈ riemannianClosedBallOf g (e x) d := by
    change riemannianEDistOf g (e x) (e y) ≤ ENNReal.ofReal d
    rw [show ENNReal.ofReal d = riemannianEDistOf g (e x) (e y) from
      ENNReal.ofReal_toReal hfin]
  have hres := DifferentialGeometry.Geometry.Comparison.PartialDiffeomorph.symm_mem_riemannianClosedBall_of_metric_lower
    h g e x (r := d) (L := 1) (R := R) hd (by norm_num) (by simpa using hdR) hcpt hsrc
    (fun z hz v => by
      rw [one_pow, one_mul]
      exact (hiso z (hsrc hz) v v).symm.le) (e y) hmem
  have hy' := hres.2
  have hyy : e.symm (e y) = y := e.left_inv' hy
  rw [hyy, one_mul] at hy'
  exact ENNReal.toReal_le_of_le_ofReal hd hy'

end Comparison

end DifferentialGeometry.Geometry.Metric
