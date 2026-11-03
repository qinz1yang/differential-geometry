module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import DifferentialGeometry.Topology.Manifold.InverseFunction.ContDiffOn
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.PartialDiffeomorph
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Product
public import DifferentialGeometry.Topology.Manifold.SpherePolarCoordinates

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

def radialPushProfile (η r : ℝ) : ℝ :=
  r + η * (1 - Real.smoothTransition (2 * (r - 1)))

theorem contDiff_radialPushProfile (η : ℝ) : ContDiff ℝ ∞ (radialPushProfile η) := by
  unfold radialPushProfile
  have := (Real.smoothTransition.contDiff (n := ⊤)).comp
    ((contDiff_const.mul (contDiff_id.sub contDiff_const)) : ContDiff ℝ ∞ fun r : ℝ => 2 * (r - 1))
  exact contDiff_id.add (contDiff_const.mul (contDiff_const.sub this))

theorem radialPushProfile_of_le_one (η : ℝ) {r : ℝ} (hr : r ≤ 1) :
    radialPushProfile η r = r + η := by
  unfold radialPushProfile
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem radialPushProfile_of_ge (η : ℝ) {r : ℝ} (hr : 3 / 2 ≤ r) : radialPushProfile η r = r := by
  unfold radialPushProfile
  rw [Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem hasDerivAt_radialPushProfile (η r : ℝ) :
    HasDerivAt (radialPushProfile η)
      (1 - η * (deriv Real.smoothTransition (2 * (r - 1)) * 2)) r := by
  have hτ : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (2 * (r - 1)))
      (2 * (r - 1)) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
  have hin : HasDerivAt (fun r : ℝ => 2 * (r - 1)) 2 r := by
    simpa using ((hasDerivAt_id r).sub_const 1).const_mul (2 : ℝ)
  have hcomp := hτ.comp r hin
  have h := (hasDerivAt_id r).add ((hcomp.const_sub 1).const_mul η)
  have hfun : radialPushProfile η =
      fun x => id x + η * (1 - (Real.smoothTransition ∘ fun r : ℝ => 2 * (r - 1)) x) := rfl
  rw [hfun]
  convert h using 1
  ring

theorem half_le_deriv_radialPushProfile {B η : ℝ} (hB : ∀ x, |deriv Real.smoothTransition x| ≤ B)
    (hη : 0 ≤ η) (hηB : η * B ≤ 1 / 4) (r : ℝ) :
    1 / 2 ≤ 1 - η * (deriv Real.smoothTransition (2 * (r - 1)) * 2) := by
  have h1 := hB (2 * (r - 1))
  have h2 : η * deriv Real.smoothTransition (2 * (r - 1)) ≤ η * B :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans h1) hη
  nlinarith

theorem strictMono_radialPushProfile {B η : ℝ}
    (hB : ∀ x, |deriv Real.smoothTransition x| ≤ B) (hη : 0 ≤ η) (hηB : η * B ≤ 1 / 4) :
    StrictMono (radialPushProfile η) := by
  apply strictMono_of_deriv_pos
  intro r
  rw [(hasDerivAt_radialPushProfile η r).deriv]
  linarith [half_le_deriv_radialPushProfile hB hη hηB r]

theorem radialPushProfile_three_halves (η : ℝ) : radialPushProfile η (3 / 2) = 3 / 2 :=
  radialPushProfile_of_ge η le_rfl

theorem isLocalDiffeomorphAt_radialPushProfile {B η : ℝ}
    (hB : ∀ x, |deriv Real.smoothTransition x| ≤ B) (hη : 0 ≤ η) (hηB : η * B ≤ 1 / 4) (r : ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (radialPushProfile η) r := by
  set d := 1 - η * (deriv Real.smoothTransition (2 * (r - 1)) * 2) with hd
  have hd0 : d ≠ 0 := by
    have := half_le_deriv_radialPushProfile hB hη hηB r
    rw [← hd] at this
    linarith
  let A : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 d hd0)
  have hA : (A : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d := by
    ext
    simp [A]
  have hder : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (radialPushProfile η) r (A : ℝ →L[ℝ] ℝ) := by
    rw [hA]
    exact (hasDerivAt_radialPushProfile η r).hasFDerivAt.hasMFDerivAt
  exact Topology.Manifold.isLocalDiffeomorphAt_of_contMDiffOn_of_hasMFDerivAt_equiv
    _ (contDiff_radialPushProfile η).contMDiff.contMDiffOn isOpen_univ r (mem_univ r) A hder

variable {n : ℕ}

def radialPush (η : ℝ) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  (radialPushProfile η ‖v‖ / ‖v‖) • v

theorem radialPush_of_ge (η : ℝ) {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : 3 / 2 ≤ ‖v‖) :
    radialPush η v = v := by
  have hv0 : ‖v‖ ≠ 0 := by linarith
  rw [radialPush, radialPushProfile_of_ge η hv, div_self hv0, one_smul]

theorem radialPush_eq_polar (η : ℝ) (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : v ≠ 0) :
    radialPush η v =
      radialPushProfile η ‖v‖ • (sphereDirection z v :
        EuclideanSpace ℝ (Fin (n + 1))) := by
  have h := norm_smul_sphereDirection z hv
  calc radialPush η v = (radialPushProfile η ‖v‖ / ‖v‖) •
        (‖v‖ • (sphereDirection z v : EuclideanSpace ℝ (Fin (n + 1)))) := by rw [h]; rfl
    _ = _ := by rw [smul_smul, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)]

theorem le_radialPushProfile {η : ℝ} (hη : 0 ≤ η) (r : ℝ) : r ≤ radialPushProfile η r := by
  unfold radialPushProfile
  have := Real.smoothTransition.le_one (2 * (r - 1))
  nlinarith

theorem norm_radialPush {η : ℝ} (hη : 0 ≤ η) {v : EuclideanSpace ℝ (Fin (n + 1))}
    (hv : v ≠ 0) : ‖radialPush η v‖ = radialPushProfile η ‖v‖ := by
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hg : 0 < radialPushProfile η ‖v‖ := lt_of_lt_of_le hn (le_radialPushProfile hη _)
  rw [radialPush, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hg hn),
    div_mul_cancel₀ _ hn.ne']

theorem injOn_radialPush {B η : ℝ} (hB : ∀ x, |deriv Real.smoothTransition x| ≤ B)
    (hη : 0 ≤ η) (hηB : η * B ≤ 1 / 4) :
    InjOn (radialPush (n := n) η) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  intro v hv w hw h
  have hv' : v ≠ 0 := hv
  have hw' : w ≠ 0 := hw
  have hn : ‖v‖ = ‖w‖ := (strictMono_radialPushProfile hB hη hηB).injective
    ((norm_radialPush hη hv').symm.trans ((congrArg norm h).trans (norm_radialPush hη hw')))
  have hc : radialPushProfile η ‖v‖ / ‖v‖ ≠ 0 :=
    div_ne_zero (lt_of_lt_of_le (norm_pos_iff.mpr hv') (le_radialPushProfile hη _)).ne'
      (norm_ne_zero_iff.mpr hv')
  have h' : (radialPushProfile η ‖v‖ / ‖v‖) • v = (radialPushProfile η ‖v‖ / ‖v‖) • w := by
    have := h
    rw [radialPush, radialPush, ← hn] at this
    exact this
  exact smul_right_injective _ hc h'

theorem isLocalDiffeomorphAt_radialPush {B η : ℝ} (hB : ∀ x, |deriv Real.smoothTransition x| ≤ B)
    (hη : 0 ≤ η) (hηB : η * B ≤ 1 / 4) {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : v ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ (radialPush η) v := by
  let z₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  let pol :=
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
    spherePolarChart (n := n) z₀
  have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞ pol.symm v := pol.symm.isLocalDiffeomorphAt _ _ _ (show v ∈ ({0}ᶜ : Set _) from hv)
  have h2 : IsLocalDiffeomorphAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (Diffeomorph.refl (𝓡 n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∞)
        (radialPushProfile η)) (pol.symm v) :=
    IsLocalDiffeomorphAt.prodMap
      ((Diffeomorph.refl (𝓡 n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∞).isLocalDiffeomorph
        _) (isLocalDiffeomorphAt_radialPushProfile hB hη hηB _)
  have hpos : 0 < (Prod.map (Diffeomorph.refl (𝓡 n)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∞) (radialPushProfile η)
        (pol.symm v)).2 := by
    change 0 < radialPushProfile η ‖v‖
    exact lt_of_lt_of_le (norm_pos_iff.mpr hv) (le_radialPushProfile hη _)
  have h3 : IsLocalDiffeomorphAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 n + 1) ∞
      (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × ℝ =>
        p.2 • (p.1 : EuclideanSpace ℝ (Fin (n + 1))))
      (Prod.map (Diffeomorph.refl (𝓡 n)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∞) (radialPushProfile η)
        (pol.symm v)) :=
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
    isLocalDiffeomorphAt_sphere_smul (n := n) _ hpos
  have htot := (h1.comp _ _ h2).comp _ _ h3
  refine DifferentialGeometry.IsLocalDiffeomorphAt.of_eventuallyEq ?_ htot
  filter_upwards [isOpen_compl_singleton.mem_nhds hv] with w hw
  rw [radialPush_eq_polar η z₀ hw]
  rfl

theorem norm_radialPush_lt_two {B η : ℝ} (hB : ∀ x, |deriv Real.smoothTransition x| ≤ B)
    (hη : 0 ≤ η) (hηB : η * B ≤ 1 / 4) {v : EuclideanSpace ℝ (Fin (n + 1))} (hv0 : v ≠ 0)
    (hv : ‖v‖ < 2) : ‖radialPush η v‖ < 2 := by
  rcases le_or_gt (3 / 2) ‖v‖ with h | h
  · rw [radialPush_of_ge η h]
    exact hv
  · rw [norm_radialPush hη hv0]
    have := (strictMono_radialPushProfile hB hη hηB).monotone h.le
    rw [radialPushProfile_three_halves] at this
    linarith

theorem radialPush_of_norm_eq_one (η : ℝ) {v : EuclideanSpace ℝ (Fin (n + 1))}
    (hv : ‖v‖ = 1) : radialPush η v = (1 + η) • v := by
  rw [radialPush, hv, radialPushProfile_of_le_one η le_rfl, div_one]

section ChartPush

variable {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) Y]
  (c : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
    (𝓡 (n + 1)) (EuclideanSpace ℝ (Fin (n + 1))) Y ∞)

open Classical in
def chartPush (η : ℝ) (y : Y) : Y :=
  if y ∈ c.target ∧ ‖c.symm y‖ < 2 then c (radialPush η (c.symm y)) else y

variable {c}

theorem chartPush_chart (hc : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 2 ⊆ c.source)
    (η : ℝ) {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : ‖v‖ < 2) :
    chartPush c η (c v) = c (radialPush η v) := by
  have hvs : v ∈ c.source := hc (mem_closedBall_zero_iff.mpr hv.le)
  have hl : c.symm (c v) = v := c.toPartialEquiv.left_inv hvs
  unfold chartPush
  rw [ite_eq_left ⟨c.map_source hvs, by rw [hl]; exact hv⟩, hl]

theorem chartPush_of_not_mem (η : ℝ) {y : Y}
    (hy : y ∉ c '' Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 2) :
    chartPush c η y = y := by
  unfold chartPush
  rw [ite_eq_right]
  rintro ⟨hyt, hy2⟩
  exact hy ⟨c.symm y, mem_ball_zero_iff.mpr hy2, c.toPartialEquiv.right_inv hyt⟩

theorem chartPush_eq_self (η : ℝ) {y : Y}
    (hy : y ∉ c '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (3 / 2)) :
    chartPush c η y = y := by
  unfold chartPush
  split_ifs with h
  · obtain ⟨hyt, hy2⟩ := h
    have hr : c (c.symm y) = y := c.toPartialEquiv.right_inv hyt
    have h32 : 3 / 2 < ‖c.symm y‖ := by
      by_contra hle
      exact hy ⟨c.symm y, mem_closedBall_zero_iff.mpr (not_lt.mp hle), hr⟩
    rw [radialPush_of_ge η h32.le]
    exact hr
  · rfl

theorem isOpen_chart_image_ball
    (hc : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 2 ⊆ c.source) :
    IsOpen (c '' Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 2) :=
  c.toOpenPartialHomeomorph.isOpen_image_of_subset_source Metric.isOpen_ball
    (Metric.ball_subset_closedBall.trans hc)

theorem isClosed_chart_image_closedBall [T2Space Y]
    (hc : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 2 ⊆ c.source)
    {r : ℝ} (hr : r ≤ 2) :
    IsClosed (c '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) r) :=
  ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) r).image_of_continuousOn
    (c.contMDiffOn.continuousOn.mono ((Metric.closedBall_subset_closedBall hr).trans hc))).isClosed

theorem isLocalDiffeomorphAt_chartPush [T2Space Y]
    (hc : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 2 ⊆ c.source) {B η : ℝ}
    (hB : ∀ x, |deriv Real.smoothTransition x| ≤ B) (hη : 0 ≤ η) (hηB : η * B ≤ 1 / 4) {y : Y}
    (hy : y ∉ c '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2)) :
    IsLocalDiffeomorphAt (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ (chartPush c η) y := by
  by_cases hin : y ∈ c '' Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 2
  · obtain ⟨v, hv, rfl⟩ := hin
    have hv2 : ‖v‖ < 2 := mem_ball_zero_iff.mp hv
    have hvs : v ∈ c.source := hc (Metric.ball_subset_closedBall hv)
    have hl : c.symm (c v) = v := c.toPartialEquiv.left_inv hvs
    have hv0 : v ≠ 0 := by
      rintro rfl
      exact hy ⟨0, Metric.mem_closedBall_self (by norm_num), rfl⟩
    have h1 : IsLocalDiffeomorphAt (𝓡 (n + 1))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ c.symm (c v) :=
      c.symm.isLocalDiffeomorphAt _ _ _ (c.map_source hvs)
    have h2 : IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ (radialPush η) (c.symm (c v)) := by
      rw [hl]
      exact isLocalDiffeomorphAt_radialPush hB hη hηB hv0
    have hρs : radialPush η (c.symm (c v)) ∈ c.source := by
      rw [hl]
      exact hc (mem_closedBall_zero_iff.mpr (norm_radialPush_lt_two hB hη hηB hv0 hv2).le)
    have h3 : IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        (𝓡 (n + 1)) ∞ c (radialPush η (c.symm (c v))) := c.isLocalDiffeomorphAt _ _ _ hρs
    have htot := (h1.comp _ _ h2).comp _ _ h3
    refine DifferentialGeometry.IsLocalDiffeomorphAt.of_eventuallyEq ?_ htot
    filter_upwards [(isOpen_chart_image_ball hc).mem_nhds ⟨v, hv, rfl⟩] with z hz
    obtain ⟨w, hw, rfl⟩ := hz
    rw [chartPush_chart hc η (mem_ball_zero_iff.mp hw)]
    have hlw : c.symm (c w) = w :=
      c.toPartialEquiv.left_inv (hc (Metric.ball_subset_closedBall hw))
    change c (radialPush η w) = c (radialPush η (c.symm (c w)))
    rw [hlw]
  · have hy32 : y ∉ c '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (3 / 2) := fun h =>
      hin (image_mono (Metric.closedBall_subset_ball (by norm_num)) h)
    have hid : IsLocalDiffeomorphAt (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ (id : Y → Y) y :=
      (Diffeomorph.refl (𝓡 (n + 1)) Y ∞).isLocalDiffeomorph y
    refine DifferentialGeometry.IsLocalDiffeomorphAt.of_eventuallyEq ?_ hid
    filter_upwards [(isClosed_chart_image_closedBall hc (by norm_num)).isOpen_compl.mem_nhds hy32]
      with z hz
    exact chartPush_eq_self η hz

theorem mem_chart_image_ball_chartPush
    (hc : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 2 ⊆ c.source) {B η : ℝ}
    (hB : ∀ x, |deriv Real.smoothTransition x| ≤ B) (hη : 0 ≤ η) (hηB : η * B ≤ 1 / 4)
    {v : EuclideanSpace ℝ (Fin (n + 1))} (hv0 : v ≠ 0) (hv : ‖v‖ < 2) :
    chartPush c η (c v) ∈ c '' Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 2 := by
  rw [chartPush_chart hc η hv]
  exact ⟨_, mem_ball_zero_iff.mpr (norm_radialPush_lt_two hB hη hηB hv0 hv), rfl⟩

theorem injOn_chartPush
    (hc : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 2 ⊆ c.source) {B η : ℝ}
    (hB : ∀ x, |deriv Real.smoothTransition x| ≤ B) (hη : 0 ≤ η) (hηB : η * B ≤ 1 / 4) :
    InjOn (chartPush c η) (c '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2))ᶜ := by
  have hnz : ∀ {v : EuclideanSpace ℝ (Fin (n + 1))},
      c v ∉ c '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2) → v ≠ 0 := by
    intro v hv h
    rw [h] at hv
    exact hv ⟨0, Metric.mem_closedBall_self (by norm_num), rfl⟩
  intro y hy y' hy' h
  by_cases hin : y ∈ c '' Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 2 <;>
    by_cases hin' : y' ∈ c '' Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 2
  · obtain ⟨v, hv, rfl⟩ := hin
    obtain ⟨w, hw, rfl⟩ := hin'
    have hv2 := mem_ball_zero_iff.mp hv
    have hw2 := mem_ball_zero_iff.mp hw
    rw [chartPush_chart hc η hv2, chartPush_chart hc η hw2] at h
    have h' := c.toOpenPartialHomeomorph.injOn
      (hc (mem_closedBall_zero_iff.mpr (norm_radialPush_lt_two hB hη hηB (hnz hy) hv2).le))
      (hc (mem_closedBall_zero_iff.mpr (norm_radialPush_lt_two hB hη hηB (hnz hy') hw2).le)) h
    rw [injOn_radialPush hB hη hηB (hnz hy) (hnz hy') h']
  · obtain ⟨v, hv, rfl⟩ := hin
    have hm := mem_chart_image_ball_chartPush hc hB hη hηB (hnz hy) (mem_ball_zero_iff.mp hv)
    rw [h, chartPush_of_not_mem η hin'] at hm
    exact (hin' hm).elim
  · obtain ⟨w, hw, rfl⟩ := hin'
    have hm := mem_chart_image_ball_chartPush hc hB hη hηB (hnz hy') (mem_ball_zero_iff.mp hw)
    rw [← h, chartPush_of_not_mem η hin] at hm
    exact (hin hm).elim
  · rwa [chartPush_of_not_mem η hin, chartPush_of_not_mem η hin'] at h

theorem chartPush_not_mem (hc : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 2 ⊆ c.source)
    {B η : ℝ} (hB : ∀ x, |deriv Real.smoothTransition x| ≤ B) (hη : 0 ≤ η)
    (hηB : η * B ≤ 1 / 4) (hη2 : η < 1 / 2) {y : Y}
    (hy : y ∉ c '' Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    chartPush c η y ∉ c '' Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 + η) := by
  by_cases hin : y ∈ c '' Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 2
  · obtain ⟨v, hv, rfl⟩ := hin
    have hv2 := mem_ball_zero_iff.mp hv
    have hv1 : 1 ≤ ‖v‖ := not_lt.mp fun h => hy ⟨v, mem_ball_zero_iff.mpr h, rfl⟩
    have hv0 : v ≠ 0 := norm_pos_iff.mp (by linarith)
    have hnorm : 1 + η ≤ ‖radialPush η v‖ := by
      rcases le_or_gt (3 / 2) ‖v‖ with h | h
      · rw [radialPush_of_ge η h]
        linarith
      · rw [norm_radialPush hη hv0]
        have := (strictMono_radialPushProfile hB hη hηB).monotone hv1
        rw [radialPushProfile_of_le_one η le_rfl] at this
        exact this
    rw [chartPush_chart hc η hv2]
    rintro ⟨w, hw, hcw⟩
    have hρs : radialPush η v ∈ c.source :=
      hc (mem_closedBall_zero_iff.mpr (norm_radialPush_lt_two hB hη hηB hv0 hv2).le)
    have hws : w ∈ c.source := hc (mem_closedBall_zero_iff.mpr
      (le_of_lt (lt_trans (mem_ball_zero_iff.mp hw) (by linarith))))
    have := c.toOpenPartialHomeomorph.injOn hws hρs hcw
    rw [← this] at hnorm
    linarith [mem_ball_zero_iff.mp hw]
  · rw [chartPush_of_not_mem η hin]
    exact fun h => hin (image_mono (Metric.ball_subset_ball (by linarith)) h)

theorem exists_chartPush_eq (hc : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 2 ⊆ c.source)
    {η : ℝ} (hη : 0 ≤ η) {y : Y}
    (hy : y ∉ c '' Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 + η)) :
    ∃ y', y' ∉ c '' Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ∧ chartPush c η y' = y := by
  by_cases hin : y ∈ c '' Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 2
  · obtain ⟨w, hw, rfl⟩ := hin
    have hw2 := mem_ball_zero_iff.mp hw
    have hw1 : 1 + η ≤ ‖w‖ := not_lt.mp fun h => hy ⟨w, mem_ball_zero_iff.mpr h, rfl⟩
    have hwpos : 0 < ‖w‖ := by linarith
    have hnot1 : ∀ v : EuclideanSpace ℝ (Fin (n + 1)), 1 ≤ ‖v‖ → ‖v‖ < 2 →
        c v ∉ c '' Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
      rintro v hv1 hv2 ⟨u, hu, hcu⟩
      have hus : u ∈ c.source := hc (mem_closedBall_zero_iff.mpr
        (le_of_lt (lt_trans (mem_ball_zero_iff.mp hu) (by norm_num))))
      have hvs : v ∈ c.source := hc (mem_closedBall_zero_iff.mpr hv2.le)
      have := c.toOpenPartialHomeomorph.injOn hus hvs hcu
      rw [this] at hu
      linarith [mem_ball_zero_iff.mp hu]
    rcases le_or_gt (3 / 2) ‖w‖ with h | h
    · refine ⟨c w, hnot1 w (by linarith) hw2, ?_⟩
      rw [chartPush_chart hc η hw2, radialPush_of_ge η h]
    · have hcont : ContinuousOn (radialPushProfile η) (Icc 1 (3 / 2)) :=
        (contDiff_radialPushProfile η).continuous.continuousOn
      have hmem : ‖w‖ ∈ Icc (radialPushProfile η 1) (radialPushProfile η (3 / 2)) := by
        rw [radialPushProfile_of_le_one η le_rfl, radialPushProfile_three_halves]
        exact ⟨hw1, h.le⟩
      obtain ⟨r, ⟨hr1, hr2⟩, hgr⟩ := intermediate_value_Icc (by norm_num) hcont hmem
      have hrpos : 0 < r := by linarith
      set v : EuclideanSpace ℝ (Fin (n + 1)) := (r / ‖w‖) • w with hvdef
      have hvn : ‖v‖ = r := by
        rw [hvdef, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hrpos hwpos),
          div_mul_cancel₀ _ hwpos.ne']
      have hv2 : ‖v‖ < 2 := by rw [hvn]; linarith
      refine ⟨c v, hnot1 v (by rw [hvn]; exact hr1) hv2, ?_⟩
      rw [chartPush_chart hc η hv2]
      congr 1
      rw [radialPush, hvn, hgr, hvdef, smul_smul, div_mul_div_cancel₀ hrpos.ne', div_self hwpos.ne',
        one_smul]
  · refine ⟨y, fun h => hin (image_mono (Metric.ball_subset_ball (by norm_num)) h), ?_⟩
    exact chartPush_of_not_mem η hin

end ChartPush

end DifferentialGeometry.Topology.Manifold
