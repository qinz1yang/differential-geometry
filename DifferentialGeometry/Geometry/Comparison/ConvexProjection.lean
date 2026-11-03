module

public import DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Metric
public import DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Geodesic.Interpolation

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Hyperbolic

open Filter HyperbolicConvexity
open scoped Topology

variable {n : ℕ}

noncomputable def hyperbolicSegment (a b : HUpper n) (t : ℝ) : HUpper n := by
  classical
  exact if h : a = b then a else geodFromTo a b h t

theorem hyperbolicSegment_of_ne {a b : HUpper n} (h : a ≠ b) (t : ℝ) :
    hyperbolicSegment a b t = geodFromTo a b h t := by
  classical
  unfold hyperbolicSegment
  exact dite_eq_right h

def IsGeodesicallyConvex (C : Set (HUpper n)) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, ∀ t ∈ Set.Icc 0 (dist a b), hyperbolicSegment a b t ∈ C

theorem exists_nearest_point {C : Set (HUpper n)} (hC : IsClosed C) (hne : C.Nonempty)
    (x : HUpper n) :
    ∃ p ∈ C, ∀ a ∈ C, dist x p ≤ dist x a := by
  obtain ⟨a₀, ha₀⟩ := hne
  let K : Set (HUpper n) := C ∩ Metric.closedBall x (dist x a₀)
  have hKne : K.Nonempty :=
    ⟨a₀, ha₀, by rw [Metric.mem_closedBall']⟩
  have hKclosed : IsClosed K := hC.inter Metric.isClosed_closedBall
  have hKcompact : IsCompact K :=
    (isCompact_closedBall x (dist x a₀)).of_isClosed_subset hKclosed Set.inter_subset_right
  obtain ⟨p, hpK, hpmin⟩ :=
    hKcompact.exists_isMinOn hKne (continuous_const.dist continuous_id).continuousOn
  refine ⟨p, hpK.1, fun a ha => ?_⟩
  by_cases haK : a ∈ K
  · exact hpmin haK
  · have hnot : ¬ dist x a ≤ dist x a₀ := fun hle =>
      haK ⟨ha, Metric.mem_closedBall'.mpr hle⟩
    have hlt : dist x a₀ < dist x a := lt_of_not_ge hnot
    exact (hpmin ⟨ha₀, by rw [Metric.mem_closedBall']⟩).trans hlt.le


noncomputable def convexProjection {C : Set (HUpper n)} (hC : IsClosed C) (hne : C.Nonempty)
    (x : HUpper n) : HUpper n :=
  Classical.choose (exists_nearest_point hC hne x)

theorem convexProjection_mem {C : Set (HUpper n)} (hC : IsClosed C) (hne : C.Nonempty)
    (x : HUpper n) : convexProjection hC hne x ∈ C :=
  (Classical.choose_spec (exists_nearest_point hC hne x)).1

theorem convexProjection_dist_le {C : Set (HUpper n)} (hC : IsClosed C) (hne : C.Nonempty)
    (x : HUpper n) {a : HUpper n} (ha : a ∈ C) :
    dist x (convexProjection hC hne x) ≤ dist x a :=
  (Classical.choose_spec (exists_nearest_point hC hne x)).2 a ha

private theorem cosh_midpoint_lt (c r : ℝ) (hc : 0 < c) :
    Real.cosh (c / 2) * Real.cosh r +
        Real.sinh (c / 2) * ((Real.cosh r - Real.cosh c * Real.cosh r) / Real.sinh c)
      < Real.cosh r := by
  have hc' : 0 < c / 2 := by linarith
  have hsh : Real.sinh (c / 2) ≠ 0 := (Real.sinh_pos_iff.mpr hc').ne'
  have hch : 0 < Real.cosh (c / 2) := Real.cosh_pos _
  have hsinh_c : Real.sinh c = 2 * Real.sinh (c / 2) * Real.cosh (c / 2) := by
    have h := Real.sinh_add (c / 2) (c / 2)
    rw [add_halves] at h
    rw [h]
    ring
  have hcosh_c : Real.cosh c = 2 * Real.cosh (c / 2) ^ 2 - 1 := by
    have h := Real.cosh_add (c / 2) (c / 2)
    rw [add_halves] at h
    rw [h]
    nlinarith [Real.cosh_sq_sub_sinh_sq (c / 2)]
  have hch1 : 1 < Real.cosh (c / 2) := by
    rw [Real.one_lt_cosh]
    exact ne_of_gt hc'
  rw [hsinh_c, hcosh_c]
  field_simp [hsh, hch.ne']
  nlinarith [Real.cosh_sq_sub_sinh_sq (c / 2), Real.cosh_pos r, sq_nonneg (Real.sinh (c / 2))]

theorem eq_convexProjection_of_forall_dist_le {C : Set (HUpper n)}
    (hconv : IsGeodesicallyConvex C) {x p q : HUpper n} (hp : p ∈ C) (hq : q ∈ C)
    (hpmin : ∀ a ∈ C, dist x p ≤ dist x a)
    (hqmin : ∀ a ∈ C, dist x q ≤ dist x a) : p = q := by
  by_contra hpq
  have hcpos : 0 < dist p q := dist_pos.mpr hpq
  have hr : dist x p = dist x q := le_antisymm (hpmin q hq) (hqmin p hp)
  let m : HUpper n := geodFromTo p q hpq (dist p q / 2)
  have hmC : m ∈ C := by
    have h := hconv p hp q hq (dist p q / 2) ⟨by positivity, by linarith⟩
    rwa [hyperbolicSegment_of_ne hpq] at h
  have hminm : dist x p ≤ dist x m := hpmin m hmC
  have hform := cosh_dist_geodFromTo hpq x (dist p q / 2)
  rw [← hr] at hform
  have hlt : Real.cosh (dist x m) < Real.cosh (dist x p) := by
    rw [hform]
    exact cosh_midpoint_lt (dist p q) (dist x p) hcpos
  have hdistlt : dist x m < dist x p := by
    have h := (Real.cosh_lt_cosh).mp hlt
    simpa only [abs_of_nonneg dist_nonneg] using h
  linarith

private theorem one_sub_cosh_div_sinh (t : ℝ) :
    (1 - Real.cosh t) / Real.sinh t = - Real.tanh (t / 2) := by
  by_cases ht : t = 0
  · subst t
    simp
  · have hsh : Real.sinh (t / 2) ≠ 0 := by
      intro h
      rw [Real.sinh_eq_zero] at h
      exact ht (by linarith)
    have hsinh_t : Real.sinh t = 2 * Real.sinh (t / 2) * Real.cosh (t / 2) := by
      have h := Real.sinh_add (t / 2) (t / 2)
      rw [add_halves] at h
      rw [h]
      ring
    have hcosh_t : Real.cosh t = 2 * Real.cosh (t / 2) ^ 2 - 1 := by
      have h := Real.cosh_add (t / 2) (t / 2)
      rw [add_halves] at h
      rw [h]
      nlinarith [Real.cosh_sq_sub_sinh_sq (t / 2)]
    rw [Real.tanh_eq_sinh_div_cosh, hsinh_t, hcosh_t]
    field_simp [hsh]
    nlinarith [Real.cosh_sq_sub_sinh_sq (t / 2)]

private theorem tanh_half_tendsto_zero :
    Filter.Tendsto (fun t : ℝ => Real.tanh (t / 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hcont' : Continuous fun t : ℝ =>
      Real.sinh (t / 2) / Real.cosh (t / 2) :=
    (Real.continuous_sinh.comp (continuous_id.div_const 2)).div
      (Real.continuous_cosh.comp (continuous_id.div_const 2))
      (fun t => (Real.cosh_pos (t / 2)).ne')
  have hcont : Continuous fun t : ℝ => Real.tanh (t / 2) :=
    hcont'.congr (fun t => (Real.tanh_eq_sinh_div_cosh (t / 2)).symm)
  simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

theorem convexProjection_pythagorean {C : Set (HUpper n)}
    (hconv : IsGeodesicallyConvex C) (hC : IsClosed C) (hne : C.Nonempty)
    (x : HUpper n) {a : HUpper n} (ha : a ∈ C) :
    Real.cosh (dist x (convexProjection hC hne x)) *
        Real.cosh (dist (convexProjection hC hne x) a) ≤ Real.cosh (dist x a) := by
  let p := convexProjection hC hne x
  have hp : p ∈ C := convexProjection_mem hC hne x
  have hmin : ∀ b ∈ C, dist x p ≤ dist x b := fun b hb =>
    convexProjection_dist_le hC hne x hb
  by_cases hpa : p = a
  · subst a
    have hzero : dist p p = 0 := dist_self p
    rw [hzero, Real.cosh_zero, mul_one]
  · let c : ℝ := dist p a
    let A : ℝ := Real.cosh (dist x p)
    let B : ℝ := (Real.cosh (dist x a) - Real.cosh c * A) / Real.sinh c
    have hc : 0 < c := dist_pos.mpr hpa
    have hform : ∀ t : ℝ,
        Real.cosh (dist x (geodFromTo p a hpa t)) = Real.cosh t * A + Real.sinh t * B := by
      intro t
      rw [cosh_dist_geodFromTo hpa x t]
    have hineq : ∀ t ∈ Set.Ioo (0 : ℝ) c, A ≤ Real.cosh t * A + Real.sinh t * B := by
      intro t ht
      have hmem : hyperbolicSegment p a t ∈ C :=
        hconv p hp a ha t ⟨ht.1.le, ht.2.le⟩
      rw [hyperbolicSegment_of_ne hpa] at hmem
      have hnear : dist x p ≤ dist x (geodFromTo p a hpa t) := hmin _ hmem
      have hcosh := Real.cosh_strictMonoOn.monotoneOn dist_nonneg dist_nonneg hnear
      rwa [hform t] at hcosh
    have hB : 0 ≤ B := by
      by_contra hBneg
      have hApos : 0 < A := Real.cosh_pos _
      have hlim : Filter.Tendsto
          (fun t : ℝ => A * (1 - Real.cosh t) / Real.sinh t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h0 : Filter.Tendsto (fun t : ℝ => -A * Real.tanh (t / 2))
            (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have h := tanh_half_tendsto_zero.const_mul (-A)
          simpa using h
        refine h0.congr (fun t => ?_)
        rw [show A * (1 - Real.cosh t) / Real.sinh t =
          A * ((1 - Real.cosh t) / Real.sinh t) by ring]
        rw [one_sub_cosh_div_sinh t]
        ring
      have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          A * (1 - Real.cosh t) / Real.sinh t ≤ B := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Iio_mem_nhds hc)] with t ht0 htc
        have htpos : 0 < t := ht0
        have hsinh : 0 < Real.sinh t := Real.sinh_pos_iff.mpr htpos
        have h := hineq t ⟨htpos, htc⟩
        rw [div_le_iff₀ hsinh]
        nlinarith
      have hnonneg : 0 ≤ B := le_of_tendsto hlim hev
      linarith
    have hnum : 0 ≤ Real.cosh (dist x a) - Real.cosh c * A := by
      have hsinh : 0 < Real.sinh c := Real.sinh_pos_iff.mpr hc
      rcases (div_nonneg_iff.mp hB) with ⟨hn, _⟩ | ⟨_, hb⟩
      · exact hn
      · linarith
    have hmain : A * Real.cosh c ≤ Real.cosh (dist x a) := by linarith
    simpa only [p, A, c, mul_comm] using hmain

private theorem lorB_le_sqrt_of_normal_frames {p q : HUpper n} {u v : LorVec n}
    (hup : lorB u p.val = 0) (hvq : lorB v q.val = 0)
    (huq : lorB u q.val ≤ 0) (hvp : lorB v p.val ≤ 0) :
    lorB u v ≤ Real.sqrt (lorB u u * lorB v v) := by
  by_cases hpq : p = q
  · subst q
    have hcs : lorB u v ^ 2 ≤ lorB u u * lorB v v :=
      lorB_sq_le_of_orth p.is_unit hup hvq
    calc
      lorB u v ≤ |lorB u v| := le_abs_self _
      _ = Real.sqrt ((lorB u v) ^ 2) := by rw [Real.sqrt_sq_eq_abs]
      _ ≤ Real.sqrt (lorB u u * lorB v v) := Real.sqrt_le_sqrt hcs
  · let c : ℝ := dist p q
    let S : ℝ := Real.sinh c
    let P : ℝ := Real.cosh c
    let e : LorVec n := dirVec p q
    have hc : 0 < c := dist_pos.mpr hpq
    have hS : 0 < S := Real.sinh_pos_iff.mpr hc
    have hP : 0 < P := Real.cosh_pos c
    have hee : lorB e e = 1 := lorB_dirVec_self hpq
    have hep : lorB e p.val = 0 := lorB_dirVec_left p q
    have hq_decomp : q.val = P • p.val + S • e := by
      dsimp [P, S, e, c, dirVec]
      rw [smul_smul, mul_inv_cancel₀ (Real.sinh_pos_iff.mpr hc).ne', one_smul]
      abel
    let δ : ℝ := lorB u e
    let z : LorVec n := u - δ • e
    let α : ℝ := - lorB v p.val
    let β : ℝ := α * P / S
    let w : LorVec n := v - α • p.val - β • e
    have huq_eq : lorB u q.val = S * δ := by
      rw [hq_decomp]
      simp only [lorB_add_right, lorB_smul_right]
      rw [hup, mul_zero, zero_add]
    have hδ : δ ≤ 0 := by
      have h := huq
      rw [huq_eq] at h
      rw [mul_comm] at h
      exact nonpos_of_mul_nonpos_left h hS
    have hα : 0 ≤ α := by
      dsimp [α]
      linarith
    have hβ : 0 ≤ β := by
      dsimp [β]
      exact div_nonneg (mul_nonneg hα hP.le) hS.le
    have hz_p : lorB z p.val = 0 := by
      dsimp [z]
      rw [lorB_sub_left, lorB_smul_left, hup, hep]
      ring
    have hw_p : lorB w p.val = 0 := by
      dsimp [w, α]
      rw [lorB_sub_left, lorB_sub_left, lorB_smul_left, lorB_smul_left,
        p.is_unit, hep]
      ring
    have hz_e : lorB z e = 0 := by
      dsimp [z, δ]
      rw [lorB_sub_left, lorB_smul_left, hee]
      ring
    have hve : lorB v e = β := by
      have h0 : lorB v q.val = 0 := hvq
      rw [hq_decomp] at h0
      simp only [lorB_add_right, lorB_smul_right] at h0
      dsimp [β, α]
      rw [eq_div_iff hS.ne']
      linarith
    have hw_e : lorB w e = 0 := by
      dsimp [w]
      rw [lorB_sub_left, lorB_sub_left, lorB_smul_left, lorB_smul_left,
        lorB_comm p.val e, hep, hee, hve]
      ring
    have hzz : lorB z z = lorB u u - δ ^ 2 := by
      dsimp [z]
      rw [lorB_sub_smul_self, hee]
      dsimp [δ]
      ring
    have hvap : lorB (v - α • p.val) (v - α • p.val) = lorB v v + α ^ 2 := by
      rw [lorB_sub_smul_self, p.is_unit]
      dsimp [α]
      ring
    have hve' : lorB (v - α • p.val) e = β := by
      rw [lorB_sub_left, lorB_smul_left, lorB_comm p.val e, hep, hve]
      ring
    have hww : lorB w w = lorB v v - α ^ 2 / S ^ 2 := by
      dsimp [w]
      rw [lorB_sub_smul_self, hvap, hve', hee]
      dsimp [β]
      field_simp [hS.ne']
      nlinarith [Real.cosh_sq_sub_sinh_sq c]
    have hu_decomp : u = δ • e + z := by
      dsimp [z]
      abel
    have hv_decomp : v = α • p.val + β • e + w := by
      dsimp [w]
      abel
    have h_e_w : lorB e w = 0 := by rw [lorB_comm]; exact hw_e
    have h_z_p : lorB z p.val = 0 := hz_p
    have huv_eq : lorB u v = δ * β + lorB z w := by
      conv_lhs => rw [hu_decomp, hv_decomp]
      simp only [lorB_add_left, lorB_add_right, lorB_smul_left, lorB_smul_right,
        hep, hee, hz_e, h_z_p, h_e_w]
      ring
    have hzw_cs : lorB z w ^ 2 ≤ lorB z z * lorB w w :=
      lorB_sq_le_of_orth p.is_unit hz_p hw_p
    have hz_norm : lorB z z ≤ lorB u u := by
      rw [hzz]
      nlinarith [sq_nonneg δ]
    have hw_norm : lorB w w ≤ lorB v v := by
      rw [hww]
      exact sub_le_self _ (div_nonneg (sq_nonneg α) (sq_nonneg S))
    have hzw_le : lorB z w ≤ Real.sqrt (lorB u u * lorB v v) := by
      calc
        lorB z w ≤ |lorB z w| := le_abs_self _
        _ = Real.sqrt ((lorB z w) ^ 2) := by rw [Real.sqrt_sq_eq_abs]
        _ ≤ Real.sqrt (lorB z z * lorB w w) := Real.sqrt_le_sqrt hzw_cs
        _ ≤ Real.sqrt (lorB u u * lorB v v) := by
          apply Real.sqrt_le_sqrt
          exact mul_le_mul hz_norm hw_norm
            (lorB_self_nonneg_of_orth p.is_unit hw_p)
            (lorB_self_nonneg_of_orth p.is_unit hup)
    have hδβ : δ * β ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hδ hβ
    rw [huv_eq]
    linarith

theorem dist_convexProjection_le {C : Set (HUpper n)}
    (hconv : IsGeodesicallyConvex C) (hC : IsClosed C) (hne : C.Nonempty)
    (x y : HUpper n) :
    dist (convexProjection hC hne x) (convexProjection hC hne y) ≤ dist x y := by
  let p := convexProjection hC hne x
  let q := convexProjection hC hne y
  by_cases hpq : p = q
  · rw [show convexProjection hC hne x = p from rfl,
      show convexProjection hC hne y = q from rfl, hpq, dist_self]
    exact dist_nonneg
  · let A : ℝ := Real.cosh (dist x p)
    let B : ℝ := Real.cosh (dist y q)
    let P : ℝ := Real.cosh (dist p q)
    let u : LorVec n := x.val - A • p.val
    let v : LorVec n := y.val - B • q.val
    have hp : p ∈ C := convexProjection_mem hC hne x
    have hq : q ∈ C := convexProjection_mem hC hne y
    have hc : 0 < dist p q := dist_pos.mpr hpq
    have hxp : lorB x.val p.val = -A := by
      have h := HyperbolicConvexity.cosh_dist x p
      dsimp [A]
      linarith
    have hyq : lorB y.val q.val = -B := by
      have h := HyperbolicConvexity.cosh_dist y q
      dsimp [B]
      linarith
    have hpq_lor : lorB p.val q.val = -P := by
      have h := HyperbolicConvexity.cosh_dist p q
      dsimp [P]
      linarith
    have hup : lorB u p.val = 0 := by
      dsimp [u]
      rw [lorB_sub_left, lorB_smul_left, hxp, p.is_unit]
      ring
    have hvq : lorB v q.val = 0 := by
      dsimp [v]
      rw [lorB_sub_left, lorB_smul_left, hyq, q.is_unit]
      ring
    have huu : lorB u u = A ^ 2 - 1 := by
      dsimp [u]
      rw [lorB_sub_smul_self, x.is_unit, p.is_unit, hxp]
      ring
    have hvv : lorB v v = B ^ 2 - 1 := by
      dsimp [v]
      rw [lorB_sub_smul_self, y.is_unit, q.is_unit, hyq]
      ring
    have huq : lorB u q.val ≤ 0 := by
      have hpyth := convexProjection_pythagorean hconv hC hne x hq
      have hpyth' : A * P ≤ Real.cosh (dist x q) := by
        simpa only [p, q, A, P, mul_comm] using hpyth
      have hxq : lorB x.val q.val = -Real.cosh (dist x q) := by
        linarith [HyperbolicConvexity.cosh_dist x q]
      have hpyth'' : A * P ≤ -lorB x.val q.val := by
        simpa [hxq] using hpyth'
      dsimp [u]
      rw [lorB_sub_left, lorB_smul_left, hpq_lor]
      linarith
    have hvp : lorB v p.val ≤ 0 := by
      have hpyth := convexProjection_pythagorean hconv hC hne y hp
      have hpyth' : B * P ≤ Real.cosh (dist y p) := by
        simpa only [p, q, B, P, mul_comm, dist_comm] using hpyth
      have hyp : lorB y.val p.val = -Real.cosh (dist y p) := by
        linarith [HyperbolicConvexity.cosh_dist y p]
      have hpyth'' : B * P ≤ -lorB y.val p.val := by
        simpa [hyp] using hpyth'
      dsimp [v]
      rw [lorB_sub_left, lorB_smul_left, lorB_comm q.val p.val, hpq_lor]
      linarith
    have huv := lorB_le_sqrt_of_normal_frames hup hvq huq hvp
    have hsqrt : Real.sqrt (lorB u u * lorB v v) =
        Real.sinh (dist x p) * Real.sinh (dist y q) := by
      rw [huu, hvv]
      have hxcosh : A ^ 2 - 1 = Real.sinh (dist x p) ^ 2 := by
        dsimp [A]
        linarith [Real.cosh_sq_sub_sinh_sq (dist x p)]
      have hycosh : B ^ 2 - 1 = Real.sinh (dist y q) ^ 2 := by
        dsimp [B]
        linarith [Real.cosh_sq_sub_sinh_sq (dist y q)]
      rw [hxcosh, hycosh,
        Real.sqrt_mul (sq_nonneg (Real.sinh (dist x p))) (Real.sinh (dist y q) ^ 2),
        Real.sqrt_sq (Real.sinh_nonneg_iff.mpr dist_nonneg),
        Real.sqrt_sq (Real.sinh_nonneg_iff.mpr dist_nonneg)]
    have huv' : lorB u v ≤ Real.sinh (dist x p) * Real.sinh (dist y q) := by
      rwa [hsqrt] at huv
    have hxy_expand : lorB x.val y.val =
        A * B * lorB p.val q.val + A * lorB p.val v + B * lorB u q.val + lorB u v := by
      have hx_decomp : x.val = A • p.val + u := by
        dsimp [u]
        abel
      have hy_decomp : y.val = B • q.val + v := by
        dsimp [v]
        abel
      conv_lhs => rw [hx_decomp, hy_decomp]
      simp only [lorB_add_left, lorB_add_right, lorB_smul_left, lorB_smul_right]
      ring
    have hA : 0 ≤ A := (Real.cosh_pos _).le
    have hB : 0 ≤ B := (Real.cosh_pos _).le
    have hpv : lorB p.val v ≤ 0 := by rw [lorB_comm]; exact hvp
    have hcrossA : A * lorB p.val v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hA hpv
    have hcrossB : B * lorB u q.val ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hB huq
    have hsinh_le : Real.sinh (dist x p) * Real.sinh (dist y q) ≤ A * B - 1 := by
      have h := Real.cosh_sub (dist x p) (dist y q)
      have h1 := Real.one_le_cosh (dist x p - dist y q)
      dsimp [A, B] at h ⊢
      linarith
    have hPone : 1 ≤ P := by
      dsimp [P]
      exact Real.one_le_cosh _
    have hAB : 0 ≤ A * B - 1 := by
      have hsinh : 0 ≤ Real.sinh (dist x p) * Real.sinh (dist y q) :=
        mul_nonneg (Real.sinh_nonneg_iff.mpr dist_nonneg)
          (Real.sinh_nonneg_iff.mpr dist_nonneg)
      linarith
    have hxy : lorB x.val y.val ≤ -P := by
      rw [hxy_expand, hpq_lor]
      nlinarith [hcrossA, hcrossB, huv', hsinh_le, hPone, hAB]
    have hcosh_ge : Real.cosh (dist p q) ≤ Real.cosh (dist x y) := by
      rw [HyperbolicConvexity.cosh_dist p q, HyperbolicConvexity.cosh_dist x y]
      linarith
    exact (Real.cosh_strictMonoOn.le_iff_le dist_nonneg dist_nonneg).mp hcosh_ge

theorem convexProjection_lipschitz {C : Set (HUpper n)}
    (hconv : IsGeodesicallyConvex C) (hC : IsClosed C) (hne : C.Nonempty) :
    LipschitzWith 1 (convexProjection hC hne) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul]
  exact dist_convexProjection_le hconv hC hne x y

theorem exists_lipschitzWith_projection_of_convex {C : Set (HUpper n)}
    (hC : IsClosed C) (hconv : IsGeodesicallyConvex C) (hne : C.Nonempty) :
    ∃ p : HUpper n → HUpper n,
      (∀ x, p x ∈ C) ∧
      (∀ x a, a ∈ C → dist x (p x) ≤ dist x a) ∧
      LipschitzWith 1 p ∧
      (∀ x a, a ∈ C →
        Real.cosh (dist x (p x)) * Real.cosh (dist (p x) a) ≤ Real.cosh (dist x a)) ∧
      (∀ x q, q ∈ C → (∀ a ∈ C, dist x q ≤ dist x a) → q = p x) := by
  refine ⟨convexProjection hC hne, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun x => convexProjection_mem hC hne x
  · exact fun x a ha => convexProjection_dist_le hC hne x ha
  · exact convexProjection_lipschitz hconv hC hne
  · exact fun x a ha => convexProjection_pythagorean hconv hC hne x ha
  · intro x q hqC hq
    exact eq_convexProjection_of_forall_dist_le (x := x)
      (p := convexProjection hC hne x) (q := q) hconv
      (convexProjection_mem hC hne x) hqC
      (fun a ha => convexProjection_dist_le hC hne x ha) hq |>.symm

end DifferentialGeometry.Hyperbolic
