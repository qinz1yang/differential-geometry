import DifferentialGeometry.Geometry.Comparison.OpenEmbeddingBallCapture
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullbackScaling
import DifferentialGeometry.Geometry.Curvature.Metric.Defs
import DifferentialGeometry.Geometry.Metric.Convergence.Defs
import DifferentialGeometry.Geometry.Metric.Distance
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import DifferentialGeometry.Geometry.Metric.Distance.SublevelMinimizer
import DifferentialGeometry.Geometry.Metric.Distance.Topology
import DifferentialGeometry.Geometry.Metric.Pullback.Local
import DifferentialGeometry.Geometry.Metric.PullbackScaling
import DifferentialGeometry.Geometry.Metric.Scaling
import DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.NormDiamond
import DifferentialGeometry.Topology.Manifold.Background

set_option autoImplicit false

noncomputable section

open Bundle Function Manifold MeasureTheory Set
open scoped Manifold ContDiff ENNReal Topology
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.PDE.RicciFlow

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem ball_subset_of_inner_le_mul_local
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g h : SmoothRiemannianMetric I M) (p : M) {r Q : ℝ} (hQ : 0 < Q)
    (hlocal : ∀ q ∈ riemannianBallOf g p r, ∀ v : TangentSpace I q,
      h.inner q v v ≤ Q * g.inner q v v) :
    riemannianBallOf g p r ⊆ riemannianBallOf h p (Real.sqrt Q * r) := by
  intro z hz
  have hlen : ∀ (k : SmoothRiemannianMetric I M) (γ : ℝ → M) (a b : ℝ),
      (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨k.toRiemannianMetric⟩;
        pathELength I γ a b) =
        ∫⁻ s in Ioo a b, ENNReal.ofReal (Real.sqrt (k.inner (γ s)
          (mfderiv (modelWithCornersSelf ℝ ℝ) I γ s 1)
          (mfderiv (modelWithCornersSelf ℝ ℝ) I γ s 1))) := by
    intro k γ a b
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨k.toRiemannianMetric⟩
    rw [pathELength_eq_lintegral_mfderiv_Ioo]
    apply lintegral_congr
    intro s
    exact Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm k (γ s) _
  obtain ⟨γ, h0, h1, hγ, hγlen⟩ : ∃ γ : ℝ → M, γ 0 = p ∧ γ 1 = z ∧
      ContMDiffOn (modelWithCornersSelf ℝ ℝ) I 1 γ (Icc 0 1) ∧
      (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩;
        pathELength I γ 0 1) < ENNReal.ofReal r := by
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    change riemannianEDist I p z < ENNReal.ofReal r at hz
    exact exists_lt_of_riemannianEDist_lt hz
  have hstay : ∀ s ∈ Ioo (0 : ℝ) 1, γ s ∈ riemannianBallOf g p r := by
    intro s hs
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    change riemannianEDist I p (γ s) < ENNReal.ofReal r
    calc
      riemannianEDist I p (γ s) ≤ pathELength I γ 0 s :=
        riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc le_rfl hs.2.le)) h0 rfl
          hs.1.le
      _ ≤ pathELength I γ 0 1 := pathELength_mono le_rfl hs.2.le
      _ < ENNReal.ofReal r := hγlen
  have hcomp :
      (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨h.toRiemannianMetric⟩;
        pathELength I γ 0 1) ≤ ENNReal.ofReal (Real.sqrt Q) *
      (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩;
        pathELength I γ 0 1) := by
    rw [hlen h, hlen g, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_mono' measurableSet_Ioo
    intro s hs
    have hroot := Real.sqrt_le_sqrt
      (hlocal (γ s) (hstay s hs) (mfderiv (modelWithCornersSelf ℝ ℝ) I γ s 1))
    rw [Real.sqrt_mul hQ.le] at hroot
    simpa only [ENNReal.ofReal_mul (Real.sqrt_nonneg Q)] using ENNReal.ofReal_le_ofReal hroot
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨h.toRiemannianMetric⟩
  change riemannianEDist I p z < ENNReal.ofReal (Real.sqrt Q * r)
  calc
    riemannianEDist I p z ≤ pathELength I γ 0 1 :=
      riemannianEDist_le_pathELength hγ h0 h1 zero_le_one
    _ ≤ ENNReal.ofReal (Real.sqrt Q) *
        (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩;
          pathELength I γ 0 1) := hcomp
    _ < ENNReal.ofReal (Real.sqrt Q) * ENNReal.ofReal r :=
      ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hQ)).ne'
        ENNReal.ofReal_ne_top hγlen
    _ = ENNReal.ofReal (Real.sqrt Q * r) := (ENNReal.ofReal_mul (Real.sqrt_nonneg Q)).symm

theorem scalar_le_of_forward_ball_bound
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [T2Space M] [CompactSpace M]
    (g : ℝ → SmoothRiemannianMetric ThreeModel M) (R : ℝ → M → ℝ)
    {v b e Rn A A' Dd D' C1 Q η : ℝ}
    (hRn : 1 ≤ Rn) (hA : A + 1 ≤ A')
    (hQ : 0 < Q) (hD' : Real.sqrt Q * Dd ≤ D') (he : 0 < e) (hvbe : v + e ≤ b)
    (hclose : ∀ t ∈ Icc v (v + e), ∀ x, |R t x - R v x| ≤ η)
    (hηRn : η ≤ Rn)
    (hmetric : ∀ t ∈ Icc v (v + e), ∀ x (w : TangentSpace ThreeModel x),
      (g t).inner x w w ≤ Q * (g v).inner x w w)
    (hforward : ∀ τ, v < τ → τ < v + e → τ < b → ∀ z x,
      R τ z ≤ A' * Rn →
      riemannianEDistOf (g τ) z x < ENNReal.ofReal (D' / Real.sqrt Rn) →
      R τ x ≤ C1 * Rn)
    (z x : M) (hz : R v z ≤ A * Rn)
    (hzx : riemannianEDistOf (g v) z x < ENNReal.ofReal (Dd / Real.sqrt Rn)) :
    R v x ≤ (C1 + 1) * Rn := by
  set τ : ℝ := v + e / 2 with hτdef
  have hvτ : v < τ := by rw [hτdef]; linarith
  have hτe : τ < v + e := by rw [hτdef]; linarith
  have hτb : τ < b := lt_of_lt_of_le hτe hvbe
  have hτmem : τ ∈ Icc v (v + e) := ⟨hvτ.le, hτe.le⟩
  have hsRn : 0 < Real.sqrt Rn := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hRn)
  have hτz : R τ z ≤ A' * Rn := by
    have hh := (abs_le.mp (hclose τ hτmem z)).2
    have h1 : R τ z ≤ A * Rn + η := by linarith
    have h2 : A * Rn + η ≤ (A + 1) * Rn := by nlinarith
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right hA (by linarith)))
  have hxball : x ∈ riemannianBallOf (g v) z (Dd / Real.sqrt Rn) := hzx
  have hball := ball_subset_of_inner_le_mul_local (g v) (g τ) z hQ
    (fun q _ w => hmetric τ hτmem q w) hxball
  have hrad : Real.sqrt Q * (Dd / Real.sqrt Rn) ≤ D' / Real.sqrt Rn := by
    have hEq : Real.sqrt Q * (Dd / Real.sqrt Rn) =
        (Real.sqrt Q * Dd) / Real.sqrt Rn := by ring
    rw [hEq]
    exact div_le_div_of_nonneg_right hD' hsRn.le
  have hxτ : riemannianEDistOf (g τ) z x < ENNReal.ofReal (D' / Real.sqrt Rn) :=
    lt_of_lt_of_le hball (ENNReal.ofReal_le_ofReal hrad)
  have hxτle : R τ x ≤ C1 * Rn := hforward τ hvτ hτe hτb z x hτz hxτ
  have hxv := (abs_le.mp (hclose τ hτmem x)).1
  have h1 : R v x ≤ C1 * Rn + η := by linarith
  have h2 : C1 * Rn + η ≤ (C1 + 1) * Rn := by nlinarith
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith)))

theorem scalar_le_of_capWindow_dichotomy
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric ThreeModel M) (CWP : M → Prop)
    (U : TopologicalSpace.Opens ThreeSpace)
    (model : SmoothRiemannianMetric (𝓡 3) ThreeSpace)
    {Rn A D QB AB D1 r eta3 Cup Lc : ℝ}
    (hRn : 0 < Rn) (hA : 1 ≤ A) (hD : 0 < D) (hQB : 0 ≤ QB)
    (hCup : 0 < Cup) (hLc : 0 < Lc) (hAB : 2 * D * Real.sqrt A ≤ AB)
    (hr : 2 * D * Lc * Real.sqrt (2 * A) < r)
    (hB3e : ∀ w, ¬ CWP w → Rn ≤ metricScalarAt g w → ∀ x,
      riemannianEDistOf g w x < ENNReal.ofReal (AB / Real.sqrt (metricScalarAt g w)) →
        metricScalarAt g x ≤ QB * metricScalarAt g w)
    (hP1 : ∀ w, CWP w →
      ∃ (ref : SmoothRiemannianMetric (𝓡 3) U)
        (Ξ : U → M) (hΞ : IsLocalDiffeomorph ThreeModel ThreeModel ∞ Ξ)
        (z0 : U), Injective Ξ ∧ Ξ z0 = w ∧ ‖z0.val‖ < D1 + 1 ∧
        IsCompact (riemannianClosedBallOf model z0.val r) ∧
        riemannianClosedBallOf model z0.val r ⊆ (U : Set ThreeSpace) ∧
        (∀ (h : SmoothRiemannianMetric (𝓡 3) U) (u : U),
          (∀ j : ℕ, j ≤ 2 →
            metricDerivNorm j h ref (model.restrictOpen U) u ≤ eta3) →
            1 / 2 ≤ metricScalarAt h u ∧ metricScalarAt h u ≤ Cup ∧
            ∀ v : TangentSpace (𝓡 3) u,
              (model.restrictOpen U).inner u v v ≤ Lc ^ 2 * h.inner u v v) ∧
        ∃ (lam : ℝ) (hlam : 0 < lam),
          ∀ (u : U) (m : ℕ), m ≤ 2 →
            metricDerivNorm m (localPullMetric (scaleMetric lam hlam g) Ξ hΞ)
              ref (model.restrictOpen U) u < eta3)
    (z x : M) (hz : metricScalarAt g z ≤ A * Rn)
    (hzx : riemannianEDistOf g z x < ENNReal.ofReal (D / Real.sqrt Rn)) :
    metricScalarAt g x ≤ A * (QB + 2 * Cup + 1) * Rn := by
  set R := metricScalarAt g with hRdef
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hRAn : Rn ≤ A * Rn := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hA hRn.le
  have hbound : A * Rn ≤ A * (QB + 2 * Cup + 1) * Rn := by
    have : A * 1 * Rn ≤ A * (QB + 2 * Cup + 1) * Rn :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith only [hQB, hCup]) hA0.le) hRn.le
    simpa using this
  by_cases hx : R x ≤ A * Rn
  · exact hx.trans hbound
  push Not at hx
  have hsRn : 0 < Real.sqrt Rn := Real.sqrt_pos.mpr hRn
  obtain ⟨w, hRw, hzw⟩ : ∃ w, R w = max Rn (R z) ∧
      riemannianEDistOf g z w ≤ riemannianEDistOf g z x := by
    by_cases hzR : Rn ≤ R z
    · refine ⟨z, by rw [max_eq_right hzR], ?_⟩
      rw [riemannianEDistOf_self]
      exact bot_le
    · push Not at hzR
      have hcont : Continuous R := (metricScalar_smooth g).continuous
      have hK : IsCompact {w | R w ≤ Rn} := (isClosed_le hcont continuous_const).isCompact
      have hRxn : Rn ≤ R x := hRAn.trans hx.le
      obtain ⟨w, -, hw, -, hwz, -⟩ :=
        DifferentialGeometry.Geometry.exists_minimizing_segment_to_level_of_isCompact_sublevel g R hcont hK z x hzR
          hRxn (ne_top_of_lt hzx)
      exact ⟨w, by rw [hw, max_eq_left hzR.le], hwz⟩
  set L := R w with hLdef
  have hLn : Rn ≤ L := by rw [hRw]; exact le_max_left _ _
  have hLA : L ≤ A * Rn := by
    rw [hRw]
    exact max_le hRAn hz
  have hL : 0 < L := hRn.trans_le hLn
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hwx : riemannianEDistOf g w x < ENNReal.ofReal (2 * D / Real.sqrt Rn) := by
    have h1 := riemannianEDistOf_triangle g w z x
    rw [riemannianEDistOf_comm g w z] at h1
    have h2 : riemannianEDistOf g z w + riemannianEDistOf g z x <
        ENNReal.ofReal (D / Real.sqrt Rn) + ENNReal.ofReal (D / Real.sqrt Rn) :=
      ENNReal.add_lt_add (hzw.trans_lt hzx) hzx
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at h2
    refine h1.trans_lt (h2.trans_le (le_of_eq ?_))
    congr 1
    ring
  have hsqL : Real.sqrt L ≤ Real.sqrt A * Real.sqrt Rn := by
    rw [← Real.sqrt_mul hA0.le]
    exact Real.sqrt_le_sqrt hLA
  by_cases hcw : CWP w
  · obtain ⟨ref, Ξ, hΞ, z0, hinj, hz0, hnorm, hcomp, hsource, hscalar, lam, hlam, hcl⟩ :=
      hP1 w hcw
    set gt := localPullMetric (scaleMetric lam hlam g) Ξ hΞ with hgt
    have hP3u := fun u : U => hscalar gt u (fun m hm => (hcl u m hm).le)
    have hRz0 : metricScalarAt gt z0 = lam⁻¹ * L := by
      rw [hgt, metricScalarAt_localPullMetric_scaleMetric, hz0]
    have hlamL : lam ≤ 2 * L := by
      have h := (hP3u z0).1
      rw [hRz0] at h
      have h' : lam * (1 / 2) ≤ lam * (lam⁻¹ * L) := mul_le_mul_of_nonneg_left h hlam.le
      rw [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul] at h'
      linarith only [h']
    have hlamA : lam ≤ 2 * A * Rn := by linarith only [hlamL, hLA]
    have hr0 : 0 < r := lt_of_le_of_lt (by positivity) hr
    have hsl : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
    have hslam : Real.sqrt lam ≤ Real.sqrt (2 * A) * Real.sqrt Rn := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt hlamA
    have hcap := DifferentialGeometry.Geometry.Metric.ball_subset_image_of_metric_lower_on_opens
      g model U Ξ hΞ hinj z0 hr0 (mul_pos hLc hsl) hcomp hsource ?_
    · have hxball : x ∈ riemannianBallOf g (Ξ z0) (r / (Lc * Real.sqrt lam)) := by
        change riemannianEDistOf g (Ξ z0) x <
          ENNReal.ofReal (r / (Lc * Real.sqrt lam))
        rw [hz0]
        refine hwx.trans_le (ENNReal.ofReal_le_ofReal ?_)
        rw [div_le_div_iff₀ hsRn (mul_pos hLc hsl)]
        have h1 : 2 * D * (Lc * Real.sqrt lam) ≤
            2 * D * Lc * Real.sqrt (2 * A) * Real.sqrt Rn := by
          have := mul_le_mul_of_nonneg_left hslam (by positivity : (0 : ℝ) ≤ 2 * D * Lc)
          linarith only [this]
        have h2 := mul_le_mul_of_nonneg_right hr.le hsRn.le
        linarith only [h1, h2]
      obtain ⟨u, hu, rfl⟩ := hcap hxball
      have hRu : metricScalarAt gt u = lam⁻¹ * R (Ξ u) := by
        rw [hgt, metricScalarAt_localPullMetric_scaleMetric]
      have hup := (hP3u u).2.1
      rw [hRu] at hup
      have hRx : R (Ξ u) ≤ lam * Cup := by
        have h' := mul_le_mul_of_nonneg_left hup hlam.le
        rwa [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul] at h'
      have hlamCup : lam * Cup ≤ 2 * A * Cup * Rn := by
        have h := mul_le_mul_of_nonneg_right hlamA hCup.le
        linarith only [h]
      have hcoef : 2 * Cup ≤ QB + 2 * Cup + 1 := by linarith only [hQB]
      have hupper := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcoef hA0.le) hRn.le
      linarith only [hRx, hlamCup, hupper]
    · intro u hu v
      have hp3 := (hP3u u).2.2 v
      rw [SmoothRiemannianMetric.restrictOpen_inner] at hp3
      have hgtinner : gt.inner u v v =
          lam * g.inner (Ξ u) (mfderiv ThreeModel ThreeModel Ξ u v)
            (mfderiv ThreeModel ThreeModel Ξ u v) := by
        rw [hgt, localPullMetric_inner, scaleMetric_inner]
      rw [hgtinner] at hp3
      have hsq : (Lc * Real.sqrt lam) ^ 2 = Lc ^ 2 * lam := by
        rw [mul_pow, Real.sq_sqrt hlam.le]
      calc
        model.inner u.val v v ≤
            Lc ^ 2 * (lam * g.inner (Ξ u) (mfderiv ThreeModel ThreeModel Ξ u v)
              (mfderiv ThreeModel ThreeModel Ξ u v)) := hp3
        _ = (Lc * Real.sqrt lam) ^ 2 *
            g.inner (Ξ u) (mfderiv ThreeModel ThreeModel Ξ u v)
              (mfderiv ThreeModel ThreeModel Ξ u v) := by rw [hsq]; ring
  · have hxw : riemannianEDistOf g w x < ENNReal.ofReal (AB / Real.sqrt L) := by
      refine hwx.trans_le (ENNReal.ofReal_le_ofReal ?_)
      rw [div_le_div_iff₀ hsRn hsL]
      have h1 := mul_le_mul_of_nonneg_left hsqL (by positivity : (0 : ℝ) ≤ 2 * D)
      have h2 := mul_le_mul_of_nonneg_right hAB hsRn.le
      linarith only [h1, h2]
    have h := hB3e w hcw hLn x hxw
    have hQL : QB * L ≤ QB * (A * Rn) := mul_le_mul_of_nonneg_left hLA hQB
    have hcoef : QB ≤ QB + 2 * Cup + 1 := by linarith only [hCup]
    have hupper := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcoef hA0.le) hRn.le
    linarith only [h, hQL, hupper]

end DifferentialGeometry.PDE.RicciFlow
