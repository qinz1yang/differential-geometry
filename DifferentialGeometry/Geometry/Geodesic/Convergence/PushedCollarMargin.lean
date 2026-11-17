module

public import DifferentialGeometry.Geometry.Geodesic.Convergence.BufferedMinimizingLimit
public import DifferentialGeometry.Geometry.Metric.Convergence.Metric.MovingPairingLimit

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Bundle
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.CheegerGromovCompactness

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [SigmaCompactSpace N]
  [RiemannianBundle (fun x : N => TangentSpace I x)] [IsRiemannianManifold I N]
  [CompleteSpace N] [IsContinuousRiemannianBundle E (fun x : N => TangentSpace I x)]
  {M : ℕ → Type*} [∀ i, MetricSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold I ∞ (M i)] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, RiemannianBundle (fun x : M i => TangentSpace I x)]
  [∀ i, IsRiemannianManifold I (M i)] [∀ i, CompleteSpace (M i)]
  [∀ i, IsContinuousRiemannianBundle E (fun x : M i => TangentSpace I x)]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem mfderiv_apply_mfderiv_symm_of_mem_target {X Y : Type*} [TopologicalSpace X]
    [ChartedSpace H X] [TopologicalSpace Y] [ChartedSpace H Y]
    (j : PartialDiffeomorph I I X Y ∞) {y : Y} (hy : y ∈ j.target)
    (u : TangentSpace I y) :
    mfderiv I I (j : X → Y) (j.symm y) (mfderiv I I (j.symm : Y → X) y u) = u := by
  have heq : (fun z : Y => j (j.symm z)) =ᶠ[𝓝 y] id :=
    j.toOpenPartialHomeomorph.eventually_right_inverse hy
  have hc := mfderiv_comp_apply y
    (j.mdifferentiableAt (by simp) (j.map_target hy))
    (j.symm.mdifferentiableAt (by simp) hy) u
  have hh := congrArg (fun L : TangentSpace I y →L[ℝ] TangentSpace I y => L u)
    (heq.mfderiv_eq (I := I) (I' := I))
  rw [mfderiv_id] at hh
  exact hc.symm.trans hh

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem metricCPConvergenceOn_zero_of_one {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold I ∞ X] [T2Space X] {hSeq : ℕ → SmoothRiemannianMetric I X}
    {hInf : SmoothRiemannianMetric I X} {D : Set X} (hD : IsCompact D)
    (hconv : MetricCPConvergenceOn D 1 hSeq hInf hInf) :
    MetricCPConvergenceOn D 0 hSeq hInf hInf := by
  intro epsilon hepsilon
  obtain ⟨i0, hi0⟩ := hconv (epsilon / 2) (half_pos hepsilon)
  refine ⟨i0, fun i hi => lt_of_le_of_lt ?_ (half_lt_self hepsilon)⟩
  apply metricDerivNormSupOn_le_of_forall D 0 (hSeq i) hInf hInf
    (epsilon / 2) (half_pos hepsilon).le
  intro a ha x hx
  exact (derivNorm_le_sup hD (by omega : a ≤ 1) (hSeq i) hInf hInf hx).trans (hi0 i hi).le

theorem eventually_pushed_field_collar_margin
    (g : SmoothRiemannianMetric I N) (hNorm : IsMetricNorm g)
    (U : TopologicalSpace.Opens N) (n : U)
    (hbuffer : Metric.closedBall (n : N) 10 ⊆ U)
    (hSeq : ℕ → SmoothRiemannianMetric I U)
    (gSeq : ∀ i, SmoothRiemannianMetric I (M i))
    (hSeqNorm : ∀ i, IsMetricNorm (gSeq i))
    (j : ∀ i, PartialDiffeomorph I I U (M i) ∞)
    (hj : ∀ i, (j i).source = univ)
    (hmetric : ∀ i, ∀ x : U, ∀ v w : TangentSpace I x,
      (hSeq i).inner x v w = (gSeq i).inner (j i x)
        (mfderiv I I (j i : U → M i) x v) (mfderiv I I (j i : U → M i) x w))
    (hconv : ∀ C : Set U, IsCompact C →
      MetricCPConvergenceOn C 1 hSeq (g.restrictOpen U) (g.restrictOpen U))
    {C : Set U} (hC : IsCompact C)
    (hCnear : ∀ q ∈ C, (q : N) ∈ Metric.ball (n : N) 3)
    (hCaway : ∀ q ∈ C, (q : N) ≠ (n : N))
    (V : (x : U) → TangentSpace I x)
    (hV : ContinuousOn (fun x => (⟨x, V x⟩ : TangentBundle I U)) C)
    {α B : ℝ} (hα : 0 < α) (hB : 0 ≤ B)
    (hVB : ∀ q ∈ C, g.inner (q : N) (V q) (V q) ≤ B ^ 2)
    (hdir : ∀ q ∈ C, ∀ v ∈ inwardMinimizingDirections g hNorm (n : N) (q : N),
      g.inner (q : N) (V q) v ≤ -(2 * α)) :
    ∀ᶠ i in atTop, ∀ q ∈ C,
      √((gSeq i).inner (j i q) (mfderiv I I (j i : U → M i) q (V q))
          (mfderiv I I (j i : U → M i) q (V q))) ≤ 2 * B ∧
      ∀ w ∈ inwardMinimizingDirections (gSeq i) (hSeqNorm i) (j i n) (j i q),
        (gSeq i).inner (j i q) (mfderiv I I (j i : U → M i) q (V q)) w ≤ -α := by
  let hInf := g.restrictOpen U
  have hconv0 : MetricCPConvergenceOn C 0 hSeq hInf hInf :=
    metricCPConvergenceOn_zero_of_one hC (hconv C hC)
  have hnorm : ∀ᶠ i in atTop, ∀ q ∈ C,
      √((gSeq i).inner (j i q) (mfderiv I I (j i : U → M i) q (V q))
          (mfderiv I I (j i : U → M i) q (V q))) ≤ 2 * B := by
    filter_upwards [hconv0.eventually_quadratic_bounds hC one_pos] with i hi q hq
    have hup := (hi q hq (V q)).2
    rw [hmetric i q (V q) (V q)] at hup
    have hinf : hInf.inner q (V q) (V q) = g.inner (q : N) (V q) (V q) := rfl
    rw [hinf] at hup
    have hsq : (gSeq i).inner (j i q) (mfderiv I I (j i : U → M i) q (V q))
        (mfderiv I I (j i : U → M i) q (V q)) ≤ (2 * B) ^ 2 := by
      nlinarith [hVB q hq]
    calc _ ≤ √((2 * B) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 2 * B := Real.sqrt_sq (by positivity)
  have hmargin : ∀ᶠ i in atTop, ∀ q ∈ C,
      ∀ w ∈ inwardMinimizingDirections (gSeq i) (hSeqNorm i) (j i n) (j i q),
        (gSeq i).inner (j i q) (mfderiv I I (j i : U → M i) q (V q)) w ≤ -α := by
    by_contra hcon
    rw [Filter.not_eventually] at hcon
    obtain ⟨psi, hpsi, hbad⟩ := Filter.extraction_of_frequently_atTop hcon
    have hbad' : ∀ k, ∃ q ∈ C, ∃ w ∈ inwardMinimizingDirections (gSeq (psi k))
        (hSeqNorm (psi k)) (j (psi k) n) (j (psi k) q),
        -α < (gSeq (psi k)).inner (j (psi k) q)
          (mfderiv I I (j (psi k) : U → M (psi k)) q (V q)) w := by
      intro k
      have hk := hbad k
      push Not at hk
      exact hk
    choose qS hqS wS hwS hlt using hbad'
    have hconvPsi : ∀ D : Set U, IsCompact D →
        MetricCPConvergenceOn D 1 (fun k => hSeq (psi k)) hInf hInf := by
      intro D hD epsilon hepsilon
      obtain ⟨k0, hk0⟩ := hconv D hD epsilon hepsilon
      exact ⟨k0, fun k hk => hk0 (psi k) (hk.trans (hpsi.id_le k))⟩
    obtain ⟨xInf, hxC, hxDir, phi, hphi, hlim⟩ :=
      exists_subseq_inward_direction_limit (M := fun k => M (psi k)) g hNorm U n hbuffer
        (fun k => hSeq (psi k)) (fun k => gSeq (psi k)) (fun k => hSeqNorm (psi k))
        (fun k => j (psi k)) (fun k => hj (psi k)) (fun k => hmetric (psi k)) hconvPsi
        hC hCnear hCaway qS hqS wS hwS
    have hconvSub : MetricCPConvergenceOn C 0 (fun k => hSeq (psi (phi k))) hInf hInf := by
      intro epsilon hepsilon
      obtain ⟨k0, hk0⟩ := hconv0 epsilon hepsilon
      exact ⟨k0, fun k hk => hk0 (psi (phi k))
        (hk.trans ((hpsi.comp hphi).id_le k))⟩
    have hpair := MetricCPConvergenceOn.tendsto_inner_section_of_tendsto
      (fun k => hSeq (psi (phi k))) hInf hC hconvSub V hV _ xInf
      (fun k => hqS (phi k)) hlim
    have hterm : ∀ k, -α ≤ (hSeq (psi (phi k))).inner (qS (phi k)) (V (qS (phi k)))
        (mfderiv I I ((j (psi (phi k))).symm : M (psi (phi k)) → U)
          (j (psi (phi k)) (qS (phi k))) (wS (phi k))) := by
      intro k
      set i := psi (phi k)
      set q := qS (phi k)
      have hsrc : q ∈ (j i).source := (hj i).symm ▸ mem_univ q
      have htgt : j i q ∈ (j i).target := (j i).map_source hsrc
      have hleft : (j i).symm (j i q) = q := (j i).left_inv hsrc
      have hinv := mfderiv_apply_mfderiv_symm_of_mem_target (j i) htgt (wS (phi k))
      have hrw : mfderiv I I (j i : U → M i) q
          (mfderiv I I ((j i).symm : M i → U) (j i q) (wS (phi k))) = wS (phi k) := by
        have h2 := hinv
        rw [hleft] at h2
        exact h2
      have hm := hmetric i q (V q)
        (mfderiv I I ((j i).symm : M i → U) (j i q) (wS (phi k)))
      rw [hrw] at hm
      exact (hlt (phi k)).le.trans_eq hm.symm
    have hge : -α ≤ hInf.inner xInf.proj (V xInf.proj) xInf.snd :=
      ge_of_tendsto hpair (Eventually.of_forall hterm)
    have hle : hInf.inner xInf.proj (V xInf.proj) xInf.snd ≤ -(2 * α) :=
      hdir xInf.proj hxC xInf.snd hxDir
    linarith
  filter_upwards [hnorm, hmargin] with i hi hi' q hq
  exact ⟨hi q hq, hi' q hq⟩

theorem real_inwardMinimizingDirections_one {v : TangentSpace 𝓘(ℝ, ℝ) (1 : ℝ)}
    (hv : v ∈ inwardMinimizingDirections (euclideanMetric (E := ℝ)) Geodesic.isMetricNorm_euclideanMetric 0 1) :
    (v : ℝ) = -1 := by
  obtain ⟨hunit, hend⟩ := hv
  let g := euclideanMetric (E := ℝ)
  let γ : ℝ → ℝ := intrinsicGeodesic g Geodesic.isMetricNorm_euclideanMetric (1 : ℝ) v
  let x : ℝ := v
  have hpm : x = 1 ∨ x = -1 := by
    have h : inner ℝ x x = 1 := hunit
    simpa using h
  have hd01 : dist (0 : ℝ) 1 = 1 := by norm_num [Real.dist_eq]
  rw [hd01] at hend
  have hsqrt : Real.sqrt (g.inner (1 : ℝ) v v) = 1 := by
    change Real.sqrt (euclideanMetric.inner (1 : ℝ) v v) = 1
    rw [hunit, Real.sqrt_one]
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1, γ t + t ≤ 1 := by
    intro t ht
    have h := dist_intrinsicGeodesic_le_mul g Geodesic.isMetricNorm_euclideanMetric (1 : ℝ) v ht.2
    rw [hsqrt, one_mul] at h
    change dist (γ t) (γ 1) ≤ 1 - t at h
    have h1 : γ 1 = 0 := hend
    rw [h1, Real.dist_eq, sub_zero] at h
    linarith [le_abs_self (γ t)]
  have hdiff : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) γ 0 :=
    ((intrinsicGeodesic_contMDiffOn g Geodesic.isMetricNorm_euclideanMetric (1 : ℝ) v).contMDiffAt
      univ_mem).mdifferentiableAt one_ne_zero
  have hvel : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) γ 0 : ℝ →L[ℝ] ℝ) 1 = x :=
    intrinsicGeodesic_mfderiv_zero g Geodesic.isMetricNorm_euclideanMetric (1 : ℝ) v
  have hderiv : deriv γ 0 = x := by
    rw [← hvel, mfderiv_eq_fderiv]
    rfl
  have hD : HasDerivAt γ x 0 := hderiv ▸ hdiff.differentiableAt.hasDerivAt
  have h0 : γ 0 = 1 := intrinsicGeodesic_zero g Geodesic.isMetricNorm_euclideanMetric (1 : ℝ) v
  have hslope : Tendsto (slope γ 0) (𝓝[>] 0) (𝓝 x) := by
    have h := hasDerivWithinAt_iff_tendsto_slope.mp (hD.hasDerivWithinAt (s := Ioi 0))
    have hs : Ioi (0 : ℝ) \ {0} = Ioi 0 := sdiff_singleton_eq_self (lt_irrefl (0 : ℝ))
    rwa [hs] at h
  have hle : x ≤ -1 := by
    apply le_of_tendsto hslope
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
    rw [slope_def_field, h0, sub_zero, div_le_iff₀ ht.1]
    linarith [hbound t ⟨ht.1.le, ht.2.le⟩]
  change x = -1
  rcases hpm with h | h
  · linarith
  · exact h

theorem realOpen_pushed_field_collar_margin :
    let U : TopologicalSpace.Opens ℝ := ⟨Ioo (-11) 11, isOpen_Ioo⟩
    let n : U := ⟨0, by constructor <;> norm_num⟩
    let q : U := ⟨1, by constructor <;> norm_num⟩
    let j := DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (I := 𝓘(ℝ, ℝ)) U ⟨q⟩
    ∀ᶠ _i : ℕ in atTop,
      √((euclideanMetric (E := ℝ)).inner (j q) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (j : U → ℝ) q (1 : ℝ))
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (j : U → ℝ) q (1 : ℝ))) ≤ (2 : ℝ) * 1 ∧
      ∀ w ∈ inwardMinimizingDirections (euclideanMetric (E := ℝ)) Geodesic.isMetricNorm_euclideanMetric (j n) (j q),
        (euclideanMetric (E := ℝ)).inner (j q)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (j : U → ℝ) q (1 : ℝ)) w ≤ -(1 / 2) := by
  intro U n q j
  let g := euclideanMetric (E := ℝ)
  have hbuffer : Metric.closedBall (n : ℝ) 10 ⊆ U := by
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hV : ContinuousOn (fun x : U => (⟨x, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) U)) {q} :=
    continuousOn_singleton _ _
  filter_upwards [eventually_pushed_field_collar_margin (M := fun _i : ℕ => ℝ) g Geodesic.isMetricNorm_euclideanMetric U n
    hbuffer (fun _i : ℕ => g.restrictOpen U) (fun _i : ℕ => g)
    (fun _i : ℕ => Geodesic.isMetricNorm_euclideanMetric) (fun _i : ℕ => j) (fun _i : ℕ => rfl)
    (fun _i x v u => by
      change g.inner (x : ℝ) v u = g.inner (x : ℝ)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : U → ℝ) x v)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : U → ℝ) x u)
      rw [DifferentialGeometry.mfderiv_subtype_val_apply,
        DifferentialGeometry.mfderiv_subtype_val_apply])
    (fun C _hC epsilon hepsilon => ⟨0, fun _i _hi => by
      rw [metricDerivNormSupOn_self]; exact hepsilon⟩)
    (C := {q}) isCompact_singleton
    (fun x hx => by rw [mem_singleton_iff] at hx; subst x; norm_num [Metric.mem_ball, n, q])
    (fun x hx => by rw [mem_singleton_iff] at hx; subst x; norm_num [n, q])
    (fun _x => (1 : ℝ)) hV (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) ≤ 1)
    (fun x hx => by
      rw [mem_singleton_iff] at hx; subst x
      change inner ℝ (1 : ℝ) (1 : ℝ) ≤ 1 ^ 2
      simp)
    (fun x hx v hv => by
      rw [mem_singleton_iff] at hx; subst x
      have hv' := real_inwardMinimizingDirections_one hv
      have key : ∀ y : ℝ, y = -1 → inner ℝ (1 : ℝ) y ≤ -(2 * (1 / 2)) := by
        rintro y rfl
        simp
      exact key v hv')] with i hi
  exact hi q (mem_singleton q)

end DifferentialGeometry.CheegerGromovCompactness
