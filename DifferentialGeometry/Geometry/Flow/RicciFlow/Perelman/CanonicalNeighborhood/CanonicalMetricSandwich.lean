module

public import DifferentialGeometry.Geometry.Comparison.MetricDistanceTransfer
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CompactDomainTransport
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.BoundedGeometry

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u v

variable {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace ThreeSpace M] [ChartedSpace ThreeSpace N]
  [IsManifold ThreeSpaceModel ∞ M] [IsManifold ThreeSpaceModel ∞ N] [T2Space M] [T2Space N]

omit [T2Space M] [T2Space N] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem image_ball_subset_ball_of_metric_upper
    (h : SmoothRiemannianMetric ThreeSpaceModel N) (g : SmoothRiemannianMetric ThreeSpaceModel M)
    (F : PartialDiffeomorph ThreeSpaceModel ThreeSpaceModel N M ∞) (p : N) {R L : ℝ} (hL : 0 < L)
    (hsource : riemannianBallOf h p R ⊆ F.source)
    (hupper : ∀ y ∈ riemannianBallOf h p R, ∀ v : TangentSpace ThreeSpaceModel y,
      g.inner (F y) (mfderiv ThreeSpaceModel ThreeSpaceModel F y v) (mfderiv ThreeSpaceModel ThreeSpaceModel F y v) ≤
        L ^ 2 * h.inner y v v) :
    F '' riemannianBallOf h p R ⊆ riemannianBallOf g (F p) (L * R) := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨gamma, hstart, hend, hgamma, hlen⟩ := exists_lt_of_edistOf_lt h hy
  have hstay : ∀ s ∈ Icc (0 : ℝ) 1, gamma s ∈ riemannianBallOf h p R := by
    intro s hs
    have hd := edistOf_le_metricPathELength h hs.1
      (hgamma.mono (Icc_subset_Icc le_rfl hs.2))
    rw [hstart] at hd
    exact (hd.trans (metricPathELength_mono h gamma le_rfl hs.2)).trans_lt hlen
  have hFgamma : ContMDiffOn 𝓘(ℝ, ℝ) ThreeSpaceModel 1 (F ∘ gamma) (Icc 0 1) :=
    (F.contMDiffOn_toFun.of_le (by simp)).comp hgamma
      (fun s hs => hsource (hstay s hs))
  have hlength := metricPathELength_map_le h g (F : N → M) hL.le hgamma
    (fun s hs => F.mdifferentiableAt (by simp) (hsource (hstay s ⟨hs.1.le, hs.2.le⟩)))
    (fun s hs => hupper (gamma s) (hstay s ⟨hs.1.le, hs.2.le⟩))
  have hd := edistOf_le_metricPathELength g (by norm_num : (0 : ℝ) ≤ 1) hFgamma
  simp only [Function.comp_apply, hstart, hend] at hd
  change riemannianEDistOf g (F p) (F y) < ENNReal.ofReal (L * R)
  calc
    _ ≤ ENNReal.ofReal L * metricPathELength h gamma 0 1 := hd.trans hlength
    _ < ENNReal.ofReal L * ENNReal.ofReal R :=
      ENNReal.mul_lt_mul_right (ENNReal.ofReal_ne_zero_iff.mpr hL)
        ENNReal.ofReal_ne_top hlen
    _ = _ := (ENNReal.ofReal_mul hL.le).symm

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem CompactDomain.map_strict_ball_sandwich
    (U : CompactDomain N) (h : SmoothRiemannianMetric ThreeSpaceModel N)
    (g : SmoothRiemannianMetric ThreeSpaceModel M) (F : PartialDiffeomorph ThreeSpaceModel ThreeSpaceModel N M ∞)
    (p : N) (hU : U.carrier ⊆ F.source) {a b A L : ℝ}
    (ha : 0 < a) (hA : 0 < A) (hL : 0 < L)
    (hinner : riemannianClosedBallOf h p a ⊆ U.carrier)
    (houter : U.carrier ⊆ riemannianBallOf h p b)
    (hsource : riemannianBallOf h p b ⊆ F.source)
    (hlower : ∀ y ∈ riemannianClosedBallOf h p a, ∀ v : TangentSpace ThreeSpaceModel y,
      h.inner y v v ≤ A ^ 2 *
        g.inner (F y) (mfderiv ThreeSpaceModel ThreeSpaceModel F y v) (mfderiv ThreeSpaceModel ThreeSpaceModel F y v))
    (hupper : ∀ y ∈ riemannianBallOf h p b, ∀ v : TangentSpace ThreeSpaceModel y,
      g.inner (F y) (mfderiv ThreeSpaceModel ThreeSpaceModel F y v) (mfderiv ThreeSpaceModel ThreeSpaceModel F y v) ≤
        L ^ 2 * h.inner y v v)
    (hreserve : L * b < 2 * (a / A)) :
    ∃ margin : ℝ, 0 < margin ∧ L * b < (2 - margin) * (a / A) ∧
      riemannianBallOf g (F p) (a / A) ⊆ (U.map F hU).carrier ∧
      (U.map F hU).carrier ⊆ riemannianBallOf g (F p) (L * b) := by
  have hc : IsCompact (riemannianClosedBallOf h p a) :=
    U.compact.of_isClosed_subset
      (isClosed_le (continuous_riemannianEDist h p) continuous_const) hinner
  have hcapture : riemannianBallOf g (F p) (a / A) ⊆ (U.map F hU).carrier :=
    (PartialDiffeomorph.ball_subset_image_closedBall_of_metric_lower h g F p ha hA hc
      (hinner.trans hU) hlower).trans (image_mono hinner)
  have hmap : (U.map F hU).carrier ⊆ riemannianBallOf g (F p) (L * b) :=
    (image_mono houter).trans (image_ball_subset_ball_of_metric_upper h g F p hL hsource hupper)
  have hr : 0 < a / A := div_pos ha hA
  let margin := (2 * (a / A) - L * b) / (2 * (a / A))
  have hm : 0 < margin := div_pos (sub_pos.mpr hreserve) (by positivity)
  have hmul : margin * (a / A) = (2 * (a / A) - L * b) / 2 := by
    dsimp only [margin]
    field_simp [hr.ne']
  exact ⟨margin, hm, by nlinarith, hcapture, hmap⟩

theorem MetricComparisonOn.map_strict_ball_sandwich
    [SigmaCompactSpace N]
    {h : ℝ → SmoothRiemannianMetric ThreeSpaceModel N} {g : ℝ → SmoothRiemannianMetric ThreeSpaceModel M}
    {F : PartialDiffeomorph ThreeSpaceModel ThreeSpaceModel N M ∞} {V : Set N} {times : Set ℝ}
    {order : ℕ} {eps s : ℝ} (cmp : MetricComparisonOn h g F V times order eps)
    (hs : s ∈ times) (U : CompactDomain N) (p : N) {a b A L : ℝ}
    (ha : 0 < a) (hA : 0 < A) (hL : 0 < L)
    (hinner : riemannianClosedBallOf (h s) p a ⊆ U.carrier)
    (houter : U.carrier ⊆ riemannianBallOf (h s) p b)
    (hsource : riemannianBallOf (h s) p b ⊆ F.source)
    (hcompare : riemannianBallOf (h s) p b ⊆ V)
    (hreserve : L * b < 2 * (a / A))
    (hAcomp : 1 ≤ (1 - eps) * A ^ 2) (hLcomp : 1 + eps ≤ L ^ 2) :
    ∃ margin : ℝ, 0 < margin ∧ L * b < (2 - margin) * (a / A) ∧
      riemannianBallOf (g s) (F p) (a / A) ⊆ F '' U.carrier ∧
      F '' U.carrier ⊆ riemannianBallOf (g s) (F p) (L * b) := by
  have hlow : ∀ y ∈ riemannianClosedBallOf (h s) p a, ∀ v : TangentSpace ThreeSpaceModel y,
      (h s).inner y v v ≤ A ^ 2 *
        (g s).inner (F y) (mfderiv ThreeSpaceModel ThreeSpaceModel F y v) (mfderiv ThreeSpaceModel ThreeSpaceModel F y v) := by
    intro y hy v
    have hmem := hcompare (houter (hinner hy))
    have he := (cmp.equivalence s hs y hmem v).1
    rw [cmp.pullback_eq s y hmem (fun _ => v)] at he
    calc
      _ = 1 * (h s).inner y v v := by ring
      _ ≤ ((1 - eps) * A ^ 2) * (h s).inner y v v :=
        mul_le_mul_of_nonneg_right hAcomp (CheegerGromovCompactness.HasCurvDerivBound.inner_self_nonneg (h s) y v)
      _ = A ^ 2 * ((1 - eps) * (h s).inner y v v) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he (sq_nonneg A)
  have hupp : ∀ y ∈ riemannianBallOf (h s) p b, ∀ v : TangentSpace ThreeSpaceModel y,
      (g s).inner (F y) (mfderiv ThreeSpaceModel ThreeSpaceModel F y v) (mfderiv ThreeSpaceModel ThreeSpaceModel F y v) ≤
        L ^ 2 * (h s).inner y v v := by
    intro y hy v
    have he := (cmp.equivalence s hs y (hcompare hy) v).2
    rw [cmp.pullback_eq s y (hcompare hy) (fun _ => v)] at he
    exact he.trans (mul_le_mul_of_nonneg_right hLcomp (CheegerGromovCompactness.HasCurvDerivBound.inner_self_nonneg (h s) y v))
  exact U.map_strict_ball_sandwich (h s) (g s) F p (houter.trans hsource)
    ha hA hL hinner houter hsource hlow hupp hreserve

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end
