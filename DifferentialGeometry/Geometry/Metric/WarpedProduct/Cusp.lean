import DifferentialGeometry.Geometry.Metric.WarpedProduct.Exponential
import DifferentialGeometry.Geometry.Metric.Comparison.ScalarBarrier
import DifferentialGeometry.Geometry.Metric.CurveSpeed
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import DifferentialGeometry.Topology.Manifold.HalfLine

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry.Metric.Cusp

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
private theorem contMDiff_height :
    ContMDiff (I.prod (𝓡∂ 1)) 𝓘(ℝ) ∞
      (fun q : M × EuclideanHalfSpace 1 => q.2.val 0) :=
  Topology.Manifold.contMDiff_halfSpaceOneCoordinate.comp contMDiff_snd

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
private theorem mvfderiv_height
    (q : M × EuclideanHalfSpace 1) (v : TangentSpace (I.prod (𝓡∂ 1)) q) :
    mvfderiv (I.prod (𝓡∂ 1)) (fun q : M × EuclideanHalfSpace 1 => q.2.val 0) q v =
      v.2 0 := by
  rw [mvfderiv_real_eq_mfderiv]
  change mfderiv (I.prod (𝓡∂ 1)) 𝓘(ℝ)
    ((fun t : EuclideanHalfSpace 1 => t.val 0) ∘
      (Prod.snd : M × EuclideanHalfSpace 1 → EuclideanHalfSpace 1)) q v = v.2 0
  rw [mfderiv_comp_apply q
    (Topology.Manifold.hasMFDerivAt_halfSpaceOneCoordinate q.2).mdifferentiableAt
    mdifferentiableAt_snd]
  rw [mfderiv_snd,
    (Topology.Manifold.hasMFDerivAt_halfSpaceOneCoordinate q.2).mfderiv]
  rfl

private theorem abs_mvfderiv_height_le
    (g : SmoothRiemannianMetric I M) (κ : ℝ)
    (q : M × EuclideanHalfSpace 1) (v : TangentSpace (I.prod (𝓡∂ 1)) q) :
    |mvfderiv (I.prod (𝓡∂ 1)) (fun q : M × EuclideanHalfSpace 1 => q.2.val 0) q v| ≤
      1 * Real.sqrt ((g.exponentialWarpedEnd κ).inner q v v) := by
  rw [mvfderiv_height]
  rw [SmoothRiemannianMetric.exponentialWarpedEnd_inner]
  have hn := metric_inner_self_nonneg g q.1 v.1
  have he := mul_nonneg (Real.exp_pos (-2 * κ * q.2.val 0)).le hn
  calc
    |v.2 0| = Real.sqrt ((v.2 0) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((v.2 0) * (v.2 0) +
        Real.exp (-2 * κ * q.2.val 0) * g.inner q.1 v.1 v.1) :=
      Real.sqrt_le_sqrt (by nlinarith)
    _ = 1 * Real.sqrt ((v.2 0) * (v.2 0) +
        Real.exp (-2 * κ * q.2.val 0) * g.inner q.1 v.1 v.1) := by ring

private theorem ofReal_abs_height_sub_le_edist_of_le
    (g : SmoothRiemannianMetric I M) (κ : ℝ)
    (q₁ q₂ : M × EuclideanHalfSpace 1) (hle : q₁.2.val 0 ≤ q₂.2.val 0) :
    ENNReal.ofReal |q₂.2.val 0 - q₁.2.val 0| ≤
      riemannianEDistOf (g.exponentialWarpedEnd κ) q₁ q₂ := by
  by_cases heq : q₁.2.val 0 = q₂.2.val 0
  · rw [heq, sub_self, abs_zero, ENNReal.ofReal_zero]
    exact bot_le
  · have hlt : q₁.2.val 0 < q₂.2.val 0 := lt_of_le_of_ne hle heq
    let A : Set (M × EuclideanHalfSpace 1) :=
      {q | q.2.val 0 < q₂.2.val 0}
    let f : M × EuclideanHalfSpace 1 → ℝ := fun q => q.2.val 0
    have hA : IsOpen A :=
      isOpen_lt (contMDiff_height (M := M) (I := I)).continuous continuous_const
    have hV : IsOpen (Set.univ : Set (M × EuclideanHalfSpace 1)) := isOpen_univ
    have hAV : closure A ⊆ (Set.univ : Set (M × EuclideanHalfSpace 1)) :=
      subset_univ _
    have hf : ContMDiffOn (I.prod (𝓡∂ 1)) 𝓘(ℝ) 1 f Set.univ :=
      ((contMDiff_height (M := M) (I := I)).contMDiffOn).of_le (by norm_num)
    have hdf : ∀ q ∈ interior A, ∀ v : TangentSpace (I.prod (𝓡∂ 1)) q,
        |mvfderiv (I.prod (𝓡∂ 1)) f q v| ≤
          (1 : ℝ) * Real.sqrt ((g.exponentialWarpedEnd κ).inner q v v) :=
      fun q _ v => abs_mvfderiv_height_le g κ q v
    have hp : q₁ ∈ interior A := by
      rw [hA.interior_eq]
      exact hlt
    have hd : 0 < q₂.2.val 0 - q₁.2.val 0 := sub_pos.mpr hlt
    have hfront : ∀ q ∈ frontier A, q₂.2.val 0 - q₁.2.val 0 ≤ |f q - f q₁| := by
      intro q hq
      have hb : q.2.val 0 ∈ frontier (Set.Iio (q₂.2.val 0)) :=
        (contMDiff_height (M := M) (I := I)).continuous.frontier_preimage_subset
          (Set.Iio (q₂.2.val 0)) hq
      have hqe : q.2.val 0 = q₂.2.val 0 := by
        rw [frontier_Iio, Set.mem_singleton_iff] at hb
        exact hb
      change q₂.2.val 0 - q₁.2.val 0 ≤ |q.2.val 0 - q₁.2.val 0|
      rw [hqe, abs_of_pos hd]
    have hbar := riemannianEDistOf_ball_subset_of_frontier_gap
      (g.exponentialWarpedEnd κ) hV hAV f hf 1 hdf hp
      (d := q₂.2.val 0 - q₁.2.val 0) (r := q₂.2.val 0 - q₁.2.val 0)
      hd hfront (by simp)
    by_contra hnot
    have hnot' : ¬ ENNReal.ofReal (q₂.2.val 0 - q₁.2.val 0) ≤
        riemannianEDistOf (g.exponentialWarpedEnd κ) q₁ q₂ := by
      simpa only [abs_of_pos hd] using hnot
    have hlt' : riemannianEDistOf (g.exponentialWarpedEnd κ) q₁ q₂ <
        ENNReal.ofReal (q₂.2.val 0 - q₁.2.val 0) := lt_of_not_ge hnot'
    have hmem : q₂ ∈ interior A := hbar hlt'
    rw [hA.interior_eq] at hmem
    have hbad : q₂.2.val 0 < q₂.2.val 0 := hmem
    exact lt_irrefl _ hbad

theorem ofReal_abs_height_sub_le_edist
    (g : SmoothRiemannianMetric I M) (κ : ℝ)
    (q₁ q₂ : M × EuclideanHalfSpace 1) :
    ENNReal.ofReal |q₂.2.val 0 - q₁.2.val 0| ≤
      riemannianEDistOf (g.exponentialWarpedEnd κ) q₁ q₂ := by
  rcases le_total (q₁.2.val 0) (q₂.2.val 0) with hle | hle
  · exact ofReal_abs_height_sub_le_edist_of_le g κ q₁ q₂ hle
  · rw [riemannianEDistOf_comm, abs_sub_comm]
    exact ofReal_abs_height_sub_le_edist_of_le g κ q₂ q₁ hle

private theorem halfSpaceOneLift_eq_self (v : EuclideanHalfSpace 1) :
    Topology.Manifold.halfSpaceOneLift (v.val 0) = v := by
  rw [Topology.Manifold.halfSpaceOneLift_eq]
  have heq : (⟨max 0 (v.val 0), le_max_left 0 (v.val 0)⟩ : Ici (0 : ℝ)) =
      Topology.Manifold.halfSpaceOneHomeomorph v := Subtype.ext (max_eq_right v.property)
  rw [heq]
  exact Topology.Manifold.halfSpaceOneHomeomorph.symm_apply_apply v

theorem radial_speed_eq_one (g : SmoothRiemannianMetric I M) (κ : ℝ) (p : M)
    {t : ℝ} (ht : 0 < t) :
    (g.exponentialWarpedEnd κ).inner
        (p, Topology.Manifold.halfSpaceOneLift t)
        (mfderiv 𝓘(ℝ) (I.prod (𝓡∂ 1))
          (fun t : ℝ => (p, Topology.Manifold.halfSpaceOneLift t)) t 1)
        (mfderiv 𝓘(ℝ) (I.prod (𝓡∂ 1))
          (fun t : ℝ => (p, Topology.Manifold.halfSpaceOneLift t)) t 1) = 1 := by
  have ht0 : 0 < t := ht
  let L : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).symm
  have hmaps : MapsTo L (Ici 0) (range (𝓡∂ 1)) := by
    intro r hr
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact hr
  have hdwithin := ((𝓡∂ 1).hasMFDerivWithinAt_symm (hmaps ht0.le)).comp t
    L.toContinuousLinearMap.hasMFDerivWithinAt hmaps
  have hd : HasMFDerivAt 𝓘(ℝ) (𝓡∂ 1) Topology.Manifold.halfSpaceOneLift t
      L.toContinuousLinearMap := by
    have h := hdwithin.hasMFDerivAt (Ici_mem_nhds ht0)
    change HasMFDerivAt 𝓘(ℝ) (𝓡∂ 1) Topology.Manifold.halfSpaceOneLift t
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).comp
        L.toContinuousLinearMap) at h
    exact h.congr_mfderiv (by ext r; rfl)
  have hp : MDifferentiableAt 𝓘(ℝ) (I.prod (𝓡∂ 1))
      (fun r => (p, Topology.Manifold.halfSpaceOneLift r)) t :=
    mdifferentiableAt_const.prodMk hd.mdifferentiableAt
  let v : TangentSpace (I.prod (𝓡∂ 1)) (p, Topology.Manifold.halfSpaceOneLift t) :=
    (0, L 1)
  have hpair : mfderiv 𝓘(ℝ) (I.prod (𝓡∂ 1))
      (fun r => (p, Topology.Manifold.halfSpaceOneLift r)) t 1 = v := by
    rw [mfderiv_prodMk mdifferentiableAt_const hd.mdifferentiableAt,
      mfderiv_const, hd.mfderiv]
    rfl
  have hL1 : (L 1).ofLp 0 = 1 := by
    simp [L]
  have hsq : (g.exponentialWarpedEnd κ).inner
      (p, Topology.Manifold.halfSpaceOneLift t)
      (mfderiv 𝓘(ℝ) (I.prod (𝓡∂ 1))
        (fun t : ℝ => (p, Topology.Manifold.halfSpaceOneLift t)) t 1)
      (mfderiv 𝓘(ℝ) (I.prod (𝓡∂ 1))
        (fun t : ℝ => (p, Topology.Manifold.halfSpaceOneLift t)) t 1) = 1 := by
    rw [hpair, SmoothRiemannianMetric.exponentialWarpedEnd_inner]
    simp only [v, hL1]
    have hzero : g.inner p (0 : TangentSpace I p) (0 : TangentSpace I p) = 0 := by simp
    change 1 * 1 + Real.exp (-2 * κ * (Topology.Manifold.halfSpaceOneLift t).val 0) *
      g.inner p (0 : TangentSpace I p) (0 : TangentSpace I p) = 1
    rw [hzero]
    ring
  exact hsq

private theorem edist_le_abs_height_sub_of_le (g : SmoothRiemannianMetric I M) (κ : ℝ)
    (p : M) (a b : EuclideanHalfSpace 1) (hab : a.val 0 ≤ b.val 0) :
    riemannianEDistOf (g.exponentialWarpedEnd κ) (p, a) (p, b) ≤
      ENNReal.ofReal |a.val 0 - b.val 0| := by
  have hlift : ContMDiffOn 𝓘(ℝ) (𝓡∂ 1) ∞
      Topology.Manifold.halfSpaceOneLift (Icc (a.val 0) (b.val 0)) :=
    Topology.Manifold.contMDiffOn_halfSpaceOneLift.mono
      (fun t ht => a.property.trans ht.1)
  have hlift1 : ContMDiffOn 𝓘(ℝ) (𝓡∂ 1) 1
      Topology.Manifold.halfSpaceOneLift (Icc (a.val 0) (b.val 0)) :=
    hlift.of_le (by norm_num)
  have hγ : ContMDiffOn 𝓘(ℝ) (I.prod (𝓡∂ 1)) 1
      (fun t : ℝ => (p, Topology.Manifold.halfSpaceOneLift t))
      (Icc (a.val 0) (b.val 0)) :=
    (contMDiffOn_const (c := p)).prodMk hlift1
  have hspeed : ∀ t ∈ Ioo (a.val 0) (b.val 0),
      Real.sqrt ((g.exponentialWarpedEnd κ).inner
        (p, Topology.Manifold.halfSpaceOneLift t)
        (mfderiv 𝓘(ℝ) (I.prod (𝓡∂ 1))
          (fun t : ℝ => (p, Topology.Manifold.halfSpaceOneLift t)) t 1)
        (mfderiv 𝓘(ℝ) (I.prod (𝓡∂ 1))
          (fun t : ℝ => (p, Topology.Manifold.halfSpaceOneLift t)) t 1)) ≤ 1 := by
    intro t ht
    have ht0 : 0 < t := a.property.trans_lt ht.1
    rw [radial_speed_eq_one g κ p ht0, Real.sqrt_one]
  have hdist := riemannianEDistOf_le_of_curve_speed_bound
    (g.exponentialWarpedEnd κ) hab hγ hspeed
  have ha : Topology.Manifold.halfSpaceOneLift (a.val 0) = a := halfSpaceOneLift_eq_self a
  have hb : Topology.Manifold.halfSpaceOneLift (b.val 0) = b := halfSpaceOneLift_eq_self b
  simpa only [ha, hb, _root_.ENNReal.ofReal_one, one_mul,
    abs_of_nonpos (sub_nonpos.mpr hab), neg_sub] using hdist

private theorem edist_le_abs_height_sub (g : SmoothRiemannianMetric I M) (κ : ℝ)
    (p : M) (a b : EuclideanHalfSpace 1) :
    riemannianEDistOf (g.exponentialWarpedEnd κ) (p, a) (p, b) ≤
      ENNReal.ofReal |a.val 0 - b.val 0| := by
  rcases le_total (a.val 0) (b.val 0) with hab | hba
  · exact edist_le_abs_height_sub_of_le g κ p a b hab
  · rw [riemannianEDistOf_comm]
    simpa only [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hba)] using
      edist_le_abs_height_sub_of_le g κ p b a hba

theorem edist_eq_abs_height_sub (g : SmoothRiemannianMetric I M) (κ : ℝ)
    (p : M) (a b : EuclideanHalfSpace 1) :
    riemannianEDistOf (g.exponentialWarpedEnd κ) (p, a) (p, b) =
      ENNReal.ofReal |a.val 0 - b.val 0| :=
  le_antisymm (edist_le_abs_height_sub g κ p a b)
    (by simpa only [abs_sub_comm] using ofReal_abs_height_sub_le_edist g κ (p, a) (p, b))

theorem ofReal_abs_height_sub_le_edist_of_mem_closedBall
    (g : SmoothRiemannianMetric I M) (κ : ℝ) (q : M × EuclideanHalfSpace 1)
    {p : M × EuclideanHalfSpace 1} {R : ℝ}
    (hq : q ∈ riemannianClosedBallOf (g.exponentialWarpedEnd κ) p R) :
    ENNReal.ofReal |q.2.val 0 - p.2.val 0| ≤ ENNReal.ofReal R :=
  (ofReal_abs_height_sub_le_edist g κ p q).trans hq

theorem mem_height_band_of_mem_closedBall
    (g : SmoothRiemannianMetric I M) (κ : ℝ) (p : M × EuclideanHalfSpace 1)
    {R : ℝ} (hR : 0 ≤ R) :
    riemannianClosedBallOf (g.exponentialWarpedEnd κ) p R ⊆
      {q : M × EuclideanHalfSpace 1 |
        q.2.val 0 ∈ Icc (p.2.val 0 - R) (p.2.val 0 + R)} := by
  intro q hq
  have h := ofReal_abs_height_sub_le_edist_of_mem_closedBall g κ q hq
  have habs : |q.2.val 0 - p.2.val 0| ≤ R :=
    (ENNReal.ofReal_le_ofReal_iff hR).mp (by simpa using h)
  rw [abs_le] at habs
  exact ⟨by linarith [habs.1], by linarith [habs.2]⟩

theorem ball_subset_height_gt
    (g : SmoothRiemannianMetric I M) (κ : ℝ) (p : M × EuclideanHalfSpace 1)
    {r : ℝ} (hr : 0 < r) :
    riemannianBallOf (g.exponentialWarpedEnd κ) p r ⊆
      {q : M × EuclideanHalfSpace 1 | p.2.val 0 - r < q.2.val 0} := by
  intro q hq
  have hlt : riemannianEDistOf (g.exponentialWarpedEnd κ) p q < ENNReal.ofReal r := hq
  have h := (ofReal_abs_height_sub_le_edist g κ p q).trans_lt hlt
  have habs : |q.2.val 0 - p.2.val 0| < r :=
    (ENNReal.ofReal_lt_ofReal_iff hr).mp (by simpa using h)
  rw [abs_lt] at habs
  change p.2.val 0 - r < q.2.val 0
  linarith [habs.1]

end DifferentialGeometry.Geometry.Metric.Cusp
