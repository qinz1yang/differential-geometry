module

public import Mathlib.Topology.MetricSpace.Completion

@[expose] public section

noncomputable section

open Set

namespace DifferentialGeometry
namespace Geometry

universe u

variable {W : Type u} [MetricSpace W]

structure EndRay (E : UniformSpace.Completion W) where
  length : ℝ
  length_pos : 0 < length
  point : ℝ → W
  radial : ∀ s ∈ Ioc 0 length,
    dist (point s : UniformSpace.Completion W) E = s
  minimizing : ∀ s ∈ Ioc 0 length, ∀ t ∈ Ioc 0 length,
    dist (point s) (point t) = |s - t|

namespace EndRay

variable {E : UniformSpace.Completion W}

theorem dist_eq_sub_of_meet (a b : EndRay E) {s r t : ℝ}
    (ht : t ∈ Ioc 0 a.length) (htb : t ≤ b.length)
    (hcontact : a.point t = b.point t)
    (hs : s ∈ Ioc 0 a.length) (hr : r ∈ Ioc 0 b.length)
    (hrt : r ≤ t) (hts : t ≤ s) :
    dist (a.point s) (b.point r) = s - r := by
  have hupper := dist_triangle (a.point s) (a.point t) (b.point r)
  rw [a.minimizing s hs t ht, hcontact, b.minimizing t ⟨ht.1, htb⟩ r hr,
    abs_of_nonneg (sub_nonneg.mpr hts), abs_of_nonneg (sub_nonneg.mpr hrt)] at hupper
  have hlower := dist_triangle (a.point s : UniformSpace.Completion W)
    (b.point r : UniformSpace.Completion W) E
  rw [UniformSpace.Completion.dist_eq, a.radial s hs, b.radial r hr] at hlower
  linarith

def splice (a b : EndRay E) {t : ℝ} (ht : t ∈ Ioc 0 a.length)
    (htb : t ≤ b.length) (hcontact : a.point t = b.point t) : EndRay E where
  length := a.length
  length_pos := a.length_pos
  point s := if s ≤ t then b.point s else a.point s
  radial := by
    intro s hs
    split_ifs with hst
    · exact b.radial s ⟨hs.1, hst.trans htb⟩
    · exact a.radial s hs
  minimizing := by
    intro s hs r hr
    by_cases hst : s ≤ t
    · by_cases hrt : r ≤ t
      · simp only [ite_eq_left hst, ite_eq_left hrt]
        exact b.minimizing s ⟨hs.1, hst.trans htb⟩ r ⟨hr.1, hrt.trans htb⟩
      · simp only [ite_eq_left hst, ite_eq_right hrt]
        rw [dist_comm, dist_eq_sub_of_meet a b ht htb hcontact hr
          ⟨hs.1, hst.trans htb⟩ hst (not_le.mp hrt).le,
          abs_of_nonpos (by linarith : s - r ≤ 0)]
        ring
    · by_cases hrt : r ≤ t
      · simp only [ite_eq_right hst, ite_eq_left hrt]
        rw [dist_eq_sub_of_meet a b ht htb hcontact hs
          ⟨hr.1, hrt.trans htb⟩ hrt (not_le.mp hst).le,
          abs_of_nonneg (by linarith : 0 ≤ s - r)]
      · simp only [ite_eq_right hst, ite_eq_right hrt]
        exact a.minimizing s hs r hr


private theorem clamp_gap_bound {r R s : ℝ} (hrR : r ≤ R) (hsR : s ≤ R) :
    |min s r - s| ≤ R - r := by
  by_cases hsr : s ≤ r
  · rw [min_eq_left hsr, sub_self, abs_zero]
    exact sub_nonneg.mpr hrR
  · rw [min_eq_right (not_le.mp hsr).le, abs_of_nonpos (by linarith : r - s ≤ 0)]
    linarith

theorem clamped_ray_parameter_mem {L r s : ℝ} (hL : 0 ≤ L) (hr : 0 < r) (hs : 0 ≤ s) :
    L * (min s r / r) ∈ Icc (0 : ℝ) L := by
  have hmin : 0 ≤ min s r := le_min hs hr.le
  refine ⟨mul_nonneg hL (div_nonneg hmin hr.le), ?_⟩
  have hfrac : min s r / r ≤ 1 := (div_le_one hr).mpr (min_le_right _ _)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hfrac hL

theorem clamped_ray_parameter_monotone {L r : ℝ} (hL : 0 ≤ L) (hr : 0 < r) :
    Monotone (fun s : ℝ => L * (min s r / r)) := by
  intro s t hst
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (min_le_min_right r hst) hr.le) hL

theorem clamped_ray_parameter_error {L r R s : ℝ} (hr : 0 < r)
    (hrR : r ≤ R) (hs : s ∈ Icc (0 : ℝ) R) :
    |L * (min s r / r) - s| ≤ |L - r| + (R - r) := by
  have hfrac0 : 0 ≤ min s r / r := div_nonneg (le_min hs.1 hr.le) hr.le
  have hfrac1 : min s r / r ≤ 1 := (div_le_one hr).mpr (min_le_right _ _)
  have heq : L * (min s r / r) - s = (L - r) * (min s r / r) + (min s r - s) := by
    field_simp [hr.ne']
    ring
  calc
    _ = |(L - r) * (min s r / r) + (min s r - s)| := congrArg abs heq
    _ ≤ |(L - r) * (min s r / r)| + |min s r - s| := abs_add_le _ _
    _ = |L - r| * (min s r / r) + |min s r - s| := by rw [abs_mul, abs_of_nonneg hfrac0]
    _ ≤ |L - r| + (R - r) := add_le_add
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hfrac1 (abs_nonneg (L - r)))
      (clamp_gap_bound hrR hs.2)

theorem dist_lt_of_clamped_approximation {E : UniformSpace.Completion W}
    (a : EndRay E) {r R L eps : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hR : R ≤ a.length)
    (gamma : ℝ → W)
    (happrox : ∀ t ∈ Ioc (0 : ℝ) r, dist (gamma (L * (t / r))) (a.point t) < eps)
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) R) :
    dist (gamma (L * (min s r / r))) (a.point s) < eps + (R - r) := by
  have hm : min s r ∈ Ioc (0 : ℝ) r := ⟨lt_min hs.1 hr, min_le_right _ _⟩
  have hma : min s r ∈ Ioc (0 : ℝ) a.length := ⟨hm.1, hm.2.trans (hrR.trans hR)⟩
  have hsa : s ∈ Ioc (0 : ℝ) a.length := ⟨hs.1, hs.2.trans hR⟩
  have hgap : dist (a.point (min s r)) (a.point s) ≤ R - r := by
    rw [a.minimizing _ hma _ hsa]
    exact clamp_gap_bound hrR hs.2
  exact (dist_triangle _ (a.point (min s r)) _).trans_lt
    (add_lt_add_of_lt_of_le (happrox _ hm) hgap)

theorem of_isometric_completionSegment {U : Set W} {e : UniformSpace.Completion W}
    (hU : ∀ z, z ∈ closure ((fun x : W => (x : UniformSpace.Completion W)) '' U) →
      z ≠ e → ∃ x : W, (x : UniformSpace.Completion W) = z)
    {r : ℝ} (hr : 0 < r) {x : W}
    (f : Icc (0 : ℝ) 1 → UniformSpace.Completion W)
    (hf0 : f ⟨0, by norm_num⟩ = e) (hf1 : f ⟨1, by norm_num⟩ = x)
    (hfU : ∀ s, f s ∈ closure ((fun x : W => (x : UniformSpace.Completion W)) '' U))
    (hfDist : ∀ s t, dist (f s) (f t) = r * dist s t) :
    ∃ a : EndRay e, a.length = r ∧ a.point r = x ∧
      ∀ s : Icc (0 : ℝ) 1, 0 < (s : ℝ) →
        (a.point (r * s) : UniformSpace.Completion W) = f s := by
  classical
  let tau (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) r) : Icc (0 : ℝ) 1 :=
    ⟨s / r, ⟨div_nonneg hs.1.le hr.le, (div_le_one hr).mpr hs.2⟩⟩
  have htau (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) r) :
      dist (f (tau s hs)) e = s := by
    have h := hfDist (tau s hs) ⟨0, by norm_num⟩
    rw [hf0] at h
    change dist (f (tau s hs)) e = r * |s / r - 0| at h
    rw [sub_zero, abs_of_nonneg (div_nonneg hs.1.le hr.le)] at h
    simpa only [mul_div_cancel₀ _ hr.ne'] using h
  have hrealized (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) r) :
      ∃ z : W, (z : UniformSpace.Completion W) = f (tau s hs) := by
    apply hU _ (hfU (tau s hs))
    intro heq
    have h := htau s hs
    rw [heq, dist_self] at h
    exact hs.1.ne' h.symm
  let point (s : ℝ) : W := if hs : s ∈ Ioc (0 : ℝ) r then
      Classical.choose (hrealized s hs) else x
  have hpoint (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) r) :
      (point s : UniformSpace.Completion W) = f (tau s hs) := by
    dsimp only [point]
    rw [dite_eq_left hs]
    exact Classical.choose_spec (hrealized s hs)
  let a : EndRay e := {
    length := r
    length_pos := hr
    point := point
    radial := by
      intro s hs
      rw [hpoint s hs]
      exact htau s hs
    minimizing := by
      intro s hs t ht
      calc
        dist (point s) (point t) =
            dist (point s : UniformSpace.Completion W) (point t : UniformSpace.Completion W) := by
              rw [UniformSpace.Completion.dist_eq]
        _ = dist (f (tau s hs)) (f (tau t ht)) := by rw [hpoint s hs, hpoint t ht]
        _ = r * |s / r - t / r| := hfDist _ _
        _ = |s - t| := by
          rw [← sub_div, abs_div, abs_of_pos hr]
          exact mul_div_cancel₀ _ hr.ne'
  }
  have hparam (s : Icc (0 : ℝ) 1) (hs : 0 < (s : ℝ)) : r * s ∈ Ioc (0 : ℝ) r :=
    ⟨mul_pos hr hs, by simpa only [mul_one] using mul_le_mul_of_nonneg_left s.property.2 hr.le⟩
  have hall (s : Icc (0 : ℝ) 1) (hs : 0 < (s : ℝ)) :
      (a.point (r * s) : UniformSpace.Completion W) = f s := by
    have htau_eq : tau (r * s) (hparam s hs) = s := by
      apply Subtype.ext
      exact mul_div_cancel_left₀ (s : ℝ) hr.ne'
    exact (hpoint (r * s) (hparam s hs)).trans (congrArg f htau_eq)
  refine ⟨a, rfl, ?_, hall⟩
  apply UniformSpace.Completion.coe_injective W
  have h := hall ⟨1, by norm_num⟩ (by norm_num)
  rw [mul_one, hf1] at h
  exact h

end EndRay

end Geometry
end DifferentialGeometry
