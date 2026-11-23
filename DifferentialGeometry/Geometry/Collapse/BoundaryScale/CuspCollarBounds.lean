module

public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspFirstExit
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspProductLowerApplications
public import DifferentialGeometry.Geometry.Hyperbolic.CuspTorusArea

@[expose] public section

set_option autoImplicit false

noncomputable section

section MoveCuspCollarBalls

open Set Filter Function Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Collapse

universe u

variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ}
  {δ : ℝ} {X : Set W.Carrier}

theorem inv_sqrt_one_sub_le_of_le_hundredth (hδ : δ ≤ 1 / 100) :
    (Real.sqrt (1 - δ))⁻¹ ≤ 101 / 100 := by
  have hs : (100 / 101 : ℝ) ≤ Real.sqrt (1 - δ) := Real.le_sqrt_of_sq_le (by nlinarith)
  rw [inv_le_comm₀ (Real.sqrt_pos.mpr (by linarith)) (by norm_num)]
  calc ((101 / 100 : ℝ))⁻¹ = 100 / 101 := by norm_num
    _ ≤ _ := hs

theorem div_sqrt_one_sub_le_of_le_hundredth (hδ : δ ≤ 1 / 100) {r : ℝ} (hr : 0 ≤ r) :
    r / Real.sqrt (1 - δ) ≤ 101 / 100 * r := by
  rw [div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right (inv_sqrt_one_sub_le_of_le_hundredth hδ) hr

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem CuspEmbedding.riemannianBallOf_subset_image_height_window (e : CuspEmbedding W g K δ X)
    (hδ : δ < 1) {p : CuspHalfSpace} {r : ℝ}
    (hp : p.2.val 0 + r / Real.sqrt (1 - δ) < cuspDepth) :
    riemannianBallOf g (e.toFun p) r ⊆
      e.toFun '' {q : CuspHalfSpace | p.2.val 0 - r / Real.sqrt (1 - δ) < q.2.val 0 ∧
        q.2.val 0 < p.2.val 0 + r / Real.sqrt (1 - δ)} := by
  intro y hy
  let : RiemannianBundle (fun x : W.Carrier => TangentSpace W.model x) := ⟨g.toRiemannianMetric⟩
  have hy' : Manifold.riemannianEDist W.model (e.toFun p) y < ENNReal.ofReal r := hy
  have hr : 0 < r := ENNReal.ofReal_pos.mp (lt_of_le_of_lt zero_le hy')
  set m := Real.sqrt (1 - δ) with hm
  have hmpos : 0 < m := Real.sqrt_pos.mpr (by linarith)
  have hrm : 0 < r / m := div_pos hr hmpos
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hy'
  by_contra hnot
  obtain ⟨q, -, hqside, hq⟩ := e.exists_exit_le_pathELength hγ hp
    (show p.2.val 0 - r / m < p.2.val 0 by linarith)
    (show p.2.val 0 < p.2.val 0 + r / m by linarith) hγ0 (by rw [hγ1]; exact hnot)
  have habs : |q.2.val 0 - p.2.val 0| = r / m := by
    rcases hqside with h | h
    · rw [h, show p.2.val 0 - r / m - p.2.val 0 = -(r / m) by ring, abs_neg, abs_of_pos hrm]
    · rw [h, show p.2.val 0 + r / m - p.2.val 0 = r / m by ring, abs_of_pos hrm]
  rw [habs, mul_div_cancel₀ _ hmpos.ne'] at hq
  exact absurd (hq.trans_lt hlen) (lt_irrefl _)

theorem CuspEmbedding.riemannianBallOf_subset_image_window_of_le_hundredth
    (e : CuspEmbedding W g K δ X) (hδ : δ ≤ 1 / 100) {p : CuspHalfSpace} (hp : p.2.val 0 ≤ 96)
    {r : ℝ} (hr : r ≤ 1) :
    riemannianBallOf g (e.toFun p) r ⊆
      e.toFun '' {q : CuspHalfSpace | |q.2.val 0 - p.2.val 0| < 101 / 100 * r ∧
        q.2.val 0 < 98} := by
  rcases le_or_gt r 0 with hr0 | hr0
  · intro y hy
    have hy' : riemannianEDistOf g (e.toFun p) y < ENNReal.ofReal r := hy
    rw [ENNReal.ofReal_of_nonpos hr0] at hy'
    exact absurd hy' (not_lt.mpr zero_le)
  have hw := div_sqrt_one_sub_le_of_le_hundredth hδ hr0.le
  have hsub := e.riemannianBallOf_subset_image_height_window (by linarith) (p := p) (r := r)
    (by change _ < (100 : ℝ); linarith)
  refine hsub.trans (image_mono fun q hq => ?_)
  obtain ⟨h1, h2⟩ := hq
  refine ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, by linarith⟩

theorem CuspEmbedding.riemannianBallOf_subset_image_height_lt (e : CuspEmbedding W g K δ X)
    (hδ : δ ≤ 1 / 100) {p : CuspHalfSpace} (hp : p.2.val 0 ≤ 96) {r : ℝ} (hr : r ≤ 1) :
    riemannianBallOf g (e.toFun p) r ⊆ e.toFun '' {q : CuspHalfSpace | q.2.val 0 < 98} :=
  (e.riemannianBallOf_subset_image_window_of_le_hundredth hδ hp hr).trans
    (image_mono fun _ hq => hq.2)

end DifferentialGeometry.Geometry.Collapse

end MoveCuspCollarBalls

section MoveCuspCollarLowerDistance

open Set Filter Function Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry.Collapse

universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem CuspEmbedding.exists_slab_lift_of_pathELength_lt {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ} {X : Set W.Carrier}
    (e : CuspEmbedding W g K δ X) {γ : ℝ → W.Carrier}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) W.model 1 γ (Icc 0 1)) {z₀ a : ℝ} (hup : z₀ + a < cuspDepth)
    {p : CuspHalfSpace} (hp : |p.2.val 0 - z₀| ≤ a / 2) (h0 : γ 0 = e.toFun p) :
    letI : RiemannianBundle (fun x : W.Carrier => TangentSpace W.model x) :=
      ⟨g.toRiemannianMetric⟩
    pathELength W.model γ 0 1 < ENNReal.ofReal (Real.sqrt (1 - δ) * (a / 2)) →
    ∃ c : ℝ → CuspHalfSpace, ContMDiffOn 𝓘(ℝ, ℝ) halfCollarModel 1 c (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, c t ∈ cuspDomain ∧ |(c t).2.val 0 - z₀| < a) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, e.toFun (c t) = γ t := by
  let : RiemannianBundle (fun x : W.Carrier => TangentSpace W.model x) := ⟨g.toRiemannianMetric⟩
  intro hlen
  have hapos : 0 < a := by
    by_contra hle
    push Not at hle
    have : Real.sqrt (1 - δ) * (a / 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (by linarith)
    rw [ENNReal.ofReal_of_nonpos this] at hlen
    exact absurd hlen (not_lt.mpr bot_le)
  set V : Set CuspHalfSpace := {q | z₀ - a < q.2.val 0 ∧ q.2.val 0 < z₀ + a} with hV
  have hVd : V ⊆ cuspDomain := fun q hq => lt_trans hq.2 hup
  obtain ⟨hpl, hpu⟩ := abs_le.mp hp
  have hpV : z₀ - a < p.2.val 0 ∧ p.2.val 0 < z₀ + a := ⟨by linarith, by linarith⟩
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ e.toFun '' V := by
    intro t₁ ht₁
    by_contra hout
    have ht₁0 : 0 < t₁ := by
      rcases ht₁.1.lt_or_eq with hlt | heq
      · exact hlt
      · exfalso
        rw [← heq, h0] at hout
        exact hout ⟨p, hpV, rfl⟩
    let f : ℝ → ℝ := fun t => t₁ * t
    have hfmaps : MapsTo f (Icc 0 1) (Icc 0 1) := fun t ht =>
      ⟨mul_nonneg ht₁0.le ht.1, by nlinarith [ht.2, ht₁.2, ht.1]⟩
    have hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f := (contDiff_const.mul contDiff_id).contMDiff
    have hγf : ContMDiffOn 𝓘(ℝ, ℝ) W.model 1 (γ ∘ f) (Icc 0 1) :=
      hγ.comp hf.contMDiffOn hfmaps
    have hf0 : (γ ∘ f) 0 = e.toFun p := by simp [f, h0]
    have hf1 : (γ ∘ f) 1 ∉ e.toFun '' V := by simpa [f] using hout
    obtain ⟨q, -, hqside, hq⟩ := e.exists_exit_le_pathELength hγf hup hpV.1 hpV.2 hf0 hf1
    have hlenf : pathELength W.model (γ ∘ f) 0 1 ≤ pathELength W.model γ 0 1 := by
      have hmono : MonotoneOn f (Icc 0 1) := fun x _ y _ hxy => mul_le_mul_of_nonneg_left hxy
        ht₁0.le
      have hdiff : DifferentiableOn ℝ f (Icc 0 1) :=
        ((differentiable_id.const_mul t₁ : Differentiable ℝ fun t : ℝ => t₁ * t)).differentiableOn
      have hmd : MDifferentiableOn 𝓘(ℝ, ℝ) W.model γ (Icc (f 0) (f 1)) := by
        refine (hγ.mono ?_).mdifferentiableOn one_ne_zero
        simp only [f, mul_zero, mul_one]
        exact Icc_subset_Icc le_rfl ht₁.2
      rw [pathELength_comp_of_monotoneOn zero_le_one hmono hdiff hmd]
      simp only [f, mul_zero, mul_one]
      exact pathELength_mono le_rfl ht₁.2
    have hcost : Real.sqrt (1 - δ) * (a / 2) ≤
        Real.sqrt (1 - δ) * |q.2.val 0 - p.2.val 0| := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      rcases hqside with hq1 | hq2
      · rw [hq1, abs_of_neg (by linarith)]
        linarith
      · rw [hq2, abs_of_pos (by linarith)]
        linarith
    have := (ENNReal.ofReal_le_ofReal hcost).trans (hq.trans hlenf)
    exact absurd hlen (not_lt.mpr this)
  obtain ⟨c, hc, hcd, hce⟩ := e.exists_lift hγ fun t ht => image_mono hVd (hin t ht)
  refine ⟨c, hc, fun t ht => ⟨hcd ht, ?_⟩, hce⟩
  obtain ⟨q, hqV, hqγ⟩ := hin t ht
  have hcq : c t = q := e.injOn_cuspDomain (hcd ht) (hVd hqV) ((hce t ht).trans hqγ.symm)
  rw [hcq]
  exact abs_lt.mpr ⟨by linarith [hqV.1], by linarith [hqV.2]⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem CuspEmbedding.frozen_le_riemannianEDistOf {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ} {X : Set W.Carrier}
    (e : CuspEmbedding W g K δ X) {p p' : CuspHalfSpace} {z₀ a : ℝ} (hup : z₀ + a < cuspDepth)
    (hp : |p.2.val 0 - z₀| ≤ a / 2) (hp' : |p'.2.val 0 - z₀| ≤ a / 2)
    (hd : riemannianEDistOf g (e.toFun p) (e.toFun p') <
      ENNReal.ofReal (Real.sqrt (1 - δ) * (a / 2))) :
    ENNReal.ofReal (Real.sqrt (1 - δ) * (Real.exp (-a / 2) *
        Real.sqrt ((p'.2.val 0 - p.2.val 0) ^ 2 +
          Real.exp (-z₀) * (riemannianEDistOf e.cusp.torusMetric p.1 p'.1).toReal ^ 2))) ≤
      riemannianEDistOf g (e.toFun p) (e.toFun p') := by
  let : RiemannianBundle (fun x : W.Carrier => TangentSpace W.model x) := ⟨g.toRiemannianMetric⟩
  refine le_of_forall_gt fun r hr => ?_
  have hr' : riemannianEDistOf g (e.toFun p) (e.toFun p') <
      min r (ENNReal.ofReal (Real.sqrt (1 - δ) * (a / 2))) := lt_min hr hd
  change Manifold.riemannianEDist W.model (e.toFun p) (e.toFun p') < _ at hr'
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hr'
  obtain ⟨c, hc, hcd, hce⟩ := e.exists_slab_lift_of_pathELength_lt hγ hup hp hγ0
    (hlen.trans_le (min_le_right _ _))
  have hc0 : c 0 = p := e.injOn_cuspDomain (hcd 0 ⟨le_rfl, zero_le_one⟩).1
    (lt_of_le_of_lt (by have := abs_le.mp hp; linarith) hup)
    ((hce 0 ⟨le_rfl, zero_le_one⟩).trans hγ0)
  have hc1 : c 1 = p' := e.injOn_cuspDomain (hcd 1 ⟨zero_le_one, le_rfl⟩).1
    (lt_of_le_of_lt (by have := abs_le.mp hp'; linarith) hup)
    ((hce 1 ⟨zero_le_one, le_rfl⟩).trans hγ1)
  have hlow := e.frozen_le_pathELength_comp hc (fun t ht => (hcd t ht).1)
    (fun t ht => (hcd t ht).2.le)
  rw [hc0, hc1] at hlow
  calc _ ≤ pathELength W.model (e.toFun ∘ c) 0 1 := hlow
    _ = pathELength W.model γ 0 1 := pathELength_congr fun t ht => hce t ht
    _ < min r _ := hlen
    _ ≤ r := min_le_left _ _

end DifferentialGeometry.Geometry.Collapse

end MoveCuspCollarLowerDistance

section MoveCuspTorusDiameter

open Set Filter Function Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry.Collapse

universe u

variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ}
  {δ : ℝ} {X : Set W.Carrier}

theorem CuspEmbedding.delta_nonneg (e : CuspEmbedding W g K δ X) : 0 ≤ δ := by
  have hp : (((1 : Circle), (1 : Circle)), halfZero) ∈ cuspDomain := by
    change (halfZero : EuclideanHalfSpace 1).val 0 < cuspDepth
    change (0 : ℝ) < 100
    norm_num
  exact (Real.sqrt_nonneg _).trans (e.metric_error 0 (Nat.zero_le _) _ hp)

theorem CuspEmbedding.torus_inner_le_four_mul_pullback (e : CuspEmbedding W g K δ X)
    (hδ : δ ≤ 1 / 100) {p : CuspHalfSpace} (hp : p ∈ cuspDomain) (hz : p.2.val 0 ≤ 1)
    (v : TangentSpace halfCollarModel p) :
    e.cusp.torusMetric.inner p.1 v.1 v.1 ≤
      4 * g.inner (e.toFun p) (mfderiv halfCollarModel W.model e.toFun p v)
        (mfderiv halfCollarModel W.model e.toFun p v) := by
  have hG := e.one_sub_mul_le_pullback_inner hp v
  have hH := e.cusp.metric_formula p v v
  have hT0 : 0 ≤ e.cusp.torusMetric.inner p.1 v.1 v.1 := metric_inner_self_nonneg _ _ _
  have hexp : Real.exp (p.2.val 0) ≤ 2.7182818286 :=
    (Real.exp_le_exp.mpr hz).trans Real.exp_one_lt_d9.le
  have hprod : Real.exp (p.2.val 0) * Real.exp (-p.2.val 0) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hTH : e.cusp.torusMetric.inner p.1 v.1 v.1 ≤
      Real.exp (p.2.val 0) * e.cusp.metric.inner p v v := by
    rw [hH]
    have hsq := sq_nonneg (v.2 0)
    have hepos := Real.exp_pos (p.2.val 0)
    nlinarith
  have hH0 : 0 ≤ e.cusp.metric.inner p v v := metric_inner_self_nonneg _ _ _
  nlinarith [Real.exp_pos (p.2.val 0)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem CuspEmbedding.torus_riemannianEDistOf_le_of_lt (e : CuspEmbedding W g K δ X)
    (hδ : δ ≤ 1 / 100) {x y : Topology.Torus} {r : ℝ} (hr : r ≤ 1 / 2)
    (hxy : riemannianEDistOf g (e.toFun (x, halfZero)) (e.toFun (y, halfZero)) <
      ENNReal.ofReal r) :
    riemannianEDistOf e.cusp.torusMetric x y ≤ ENNReal.ofReal (2 * r) := by
  let : RiemannianBundle (fun z : W.Carrier => TangentSpace W.model z) := ⟨g.toRiemannianMetric⟩
  have hxy' : Manifold.riemannianEDist W.model (e.toFun (x, halfZero)) (e.toFun (y, halfZero)) <
      ENNReal.ofReal r := hxy
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hxy'
  have hm : (100 / 101 : ℝ) ≤ Real.sqrt (1 - δ) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hdom0 : ∀ t : Topology.Torus, ((t, halfZero) : CuspHalfSpace) ∈ cuspDomain := by
    intro t
    change (halfZero : EuclideanHalfSpace 1).val 0 < cuspDepth
    change (0 : ℝ) < 100
    norm_num
  have hstay : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ e.toFun '' {q : CuspHalfSpace | q.2.val 0 < 1} := by
    intro t ht
    by_contra hnot
    have h0 : ((x, halfZero) : CuspHalfSpace).2.val 0 = 0 := rfl
    have h1 := e.ofReal_le_riemannianEDistOf_of_not_mem_image_height_lt (h := 1)
      (by change (1 : ℝ) < 100; norm_num) (p := (x, halfZero)) (by rw [h0]; norm_num) hnot
    rw [h0, sub_zero, mul_one] at h1
    have h2 : riemannianEDistOf g (e.toFun (x, halfZero)) (γ t) ≤ pathELength W.model γ 0 1 := by
      change Manifold.riemannianEDist W.model _ _ ≤ _
      rw [← hγ0]
      exact (riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc le_rfl ht.2)) rfl rfl
        ht.1).trans (pathELength_mono le_rfl ht.2)
    have h3 := (ENNReal.ofReal_lt_ofReal_iff'.mp ((h1.trans h2).trans_lt hlen)).1
    linarith
  have hmaps : MapsTo γ (Icc 0 1) (e.toFun '' cuspDomain) := by
    intro t ht
    obtain ⟨q, hq, hqt⟩ := hstay t ht
    exact ⟨q, lt_trans (show q.2.val 0 < 1 from hq) (by change (1 : ℝ) < 100; norm_num), hqt⟩
  obtain ⟨c, hc, hcd, hce⟩ := e.exists_lift hγ hmaps
  have hz : ∀ t ∈ Icc (0 : ℝ) 1, (c t).2.val 0 < 1 := by
    intro t ht
    obtain ⟨q, hq, hqt⟩ := hstay t ht
    have hqd : q ∈ cuspDomain := lt_trans (show q.2.val 0 < 1 from hq)
      (by change (1 : ℝ) < 100; norm_num)
    rw [← e.injOn_cuspDomain hqd (hcd ht) (hqt.trans (hce t ht).symm)]
    exact hq
  have hc0 : c 0 = (x, halfZero) :=
    e.injOn_cuspDomain (hcd ⟨le_rfl, zero_le_one⟩) (hdom0 x)
      ((hce 0 ⟨le_rfl, zero_le_one⟩).trans hγ0)
  have hc1 : c 1 = (y, halfZero) :=
    e.injOn_cuspDomain (hcd ⟨zero_le_one, le_rfl⟩) (hdom0 y)
      ((hce 1 ⟨zero_le_one, le_rfl⟩).trans hγ1)
  have hlen' : pathELength W.model (e.toFun ∘ c) 0 1 < ENNReal.ofReal r :=
    (pathELength_congr (γ := e.toFun ∘ c) fun t ht => hce t ht).trans_lt hlen
  rw [pathELength_eq_lintegral_mfderiv_Ioo] at hlen'
  let : RiemannianBundle (fun z : Topology.Torus => TangentSpace torusModel z) :=
    ⟨e.cusp.torusMetric.toRiemannianMetric⟩
  have hfst : ContMDiffOn 𝓘(ℝ, ℝ) torusModel 1 (Prod.fst ∘ c) (Icc 0 1) :=
    contMDiff_fst.comp_contMDiffOn hc
  have hT := riemannianEDist_le_pathELength hfst (x := x) (y := y)
    (by simp only [comp_apply, hc0]) (by simp only [comp_apply, hc1]) zero_le_one
  change riemannianEDist torusModel x y ≤ _
  refine hT.trans ?_
  rw [pathELength_eq_lintegral_mfderiv_Ioo]
  have hpt : ∀ t ∈ Ioo (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ, ℝ) torusModel (Prod.fst ∘ c) t 1‖ₑ ≤
      ENNReal.ofReal 2 * ‖mfderiv 𝓘(ℝ, ℝ) W.model (e.toFun ∘ c) t 1‖ₑ := by
    intro t ht
    have htI : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have hdiff : MDifferentiableAt 𝓘(ℝ, ℝ) halfCollarModel c t :=
      (hc.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero
    have hed : MDifferentiableAt halfCollarModel W.model e.toFun (c t) :=
      (e.contMDiffOn.contMDiffAt (isOpen_cuspDomain.mem_nhds (hcd htI))).mdifferentiableAt
        (by simp)
    have hfd : mfderiv 𝓘(ℝ, ℝ) torusModel (Prod.fst ∘ c) t 1 =
        (mfderiv 𝓘(ℝ, ℝ) halfCollarModel c t 1).1 := by
      rw [mfderiv_comp t mdifferentiableAt_fst hdiff, mfderiv_fst]
      rfl
    rw [← ofReal_norm, ← ofReal_norm, norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner,
      mfderiv_comp t hed hdiff, hfd, ← ENNReal.ofReal_mul (by norm_num)]
    set v := mfderiv 𝓘(ℝ, ℝ) halfCollarModel c t 1 with hv
    have h4 := e.torus_inner_le_four_mul_pullback hδ (hcd htI) (hz t htI).le v
    apply ENNReal.ofReal_le_ofReal
    change Real.sqrt (e.cusp.torusMetric.inner (c t).1 v.1 v.1) ≤
      2 * Real.sqrt (g.inner (e.toFun (c t)) (mfderiv halfCollarModel W.model e.toFun (c t) v)
        (mfderiv halfCollarModel W.model e.toFun (c t) v))
    calc Real.sqrt (e.cusp.torusMetric.inner (c t).1 v.1 v.1)
        ≤ Real.sqrt (4 * g.inner (e.toFun (c t))
            (mfderiv halfCollarModel W.model e.toFun (c t) v)
            (mfderiv halfCollarModel W.model e.toFun (c t) v)) := Real.sqrt_le_sqrt h4
      _ = 2 * Real.sqrt (g.inner (e.toFun (c t))
            (mfderiv halfCollarModel W.model e.toFun (c t) v)
            (mfderiv halfCollarModel W.model e.toFun (c t) v)) := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
  calc ∫⁻ t in Ioo (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ, ℝ) torusModel (Prod.fst ∘ c) t 1‖ₑ
      ≤ ∫⁻ t in Ioo (0 : ℝ) 1,
          ENNReal.ofReal 2 * ‖mfderiv 𝓘(ℝ, ℝ) W.model (e.toFun ∘ c) t 1‖ₑ :=
        setLIntegral_mono' measurableSet_Ioo hpt
    _ = ENNReal.ofReal 2 *
          ∫⁻ t in Ioo (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ, ℝ) W.model (e.toFun ∘ c) t 1‖ₑ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal r := by gcongr
    _ = ENNReal.ofReal (2 * r) := by rw [ENNReal.ofReal_mul (by norm_num)]

theorem NearlyCuspidalBoundary.torus_riemannianEDistOf_le_two_mul
    (B : NearlyCuspidalBoundary W g K δ) (hδ : δ ≤ 1 / 100) (i : Fin B.count) (x y : Topology.Torus) :
    riemannianEDistOf (B.collar i).cusp.torusMetric x y ≤ ENNReal.ofReal (2 * δ) := by
  have hδ0 : 0 ≤ δ := (B.collar i).delta_nonneg
  have hmem : ∀ t : Topology.Torus, (B.collar i).toFun (t, halfZero) ∈ B.component i := by
    intro t
    exact (B.collar i).boundary_image.subset (mem_range_self t)
  have hd := B.diameter i _ (hmem x) _ (hmem y)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  set s : ℝ := min ((ε : ℝ) / 2) (1 / 4) with hs
  have hs0 : 0 < s := lt_min (by positivity) (by norm_num)
  have hs1 : s ≤ (ε : ℝ) / 2 := min_le_left _ _
  have hs2 : s ≤ 1 / 4 := min_le_right _ _
  have hlt : riemannianEDistOf g ((B.collar i).toFun (x, halfZero))
      ((B.collar i).toFun (y, halfZero)) < ENNReal.ofReal (δ + s) :=
    hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
  refine ((B.collar i).torus_riemannianEDistOf_le_of_lt hδ (r := δ + s) (by linarith) hlt).trans ?_
  rw [show 2 * (δ + s) = 2 * δ + 2 * s by ring, ENNReal.ofReal_add (by linarith) (by linarith)]
  gcongr
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem NearlyCuspidalBoundary.torus_area_le_four_pi_mul_sq (B : NearlyCuspidalBoundary W g K δ)
    (hδ : δ ≤ 1 / 100) (i : Fin B.count) :
    (Integral.Measure.riemannianVolumeMeasure torusModel Topology.Torus
      (B.collar i).cusp.torusMetric univ).toReal ≤ 4 * Real.pi * δ ^ 2 :=
  torus_area_le_four_pi_mul_sq_of_dist_le_two_mul (B.collar i).cusp
    (B.torus_riemannianEDistOf_le_two_mul hδ i)

end DifferentialGeometry.Geometry.Collapse

end MoveCuspTorusDiameter

end
