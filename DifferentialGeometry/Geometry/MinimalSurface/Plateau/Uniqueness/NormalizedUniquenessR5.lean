import DifferentialGeometry.Geometry.Measure.Area.EuclideanDisk
import DifferentialGeometry.Analysis.Calculus.DiskTraceApproximation
import DifferentialGeometry.Analysis.Complex.DiskAutomorphism.Basic
import DifferentialGeometry.Analysis.Complex.DiskAutomorphism.Rigidity

set_option autoImplicit false
noncomputable section

open Set Function ComplexConjugate
open DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry

def diskMobius (a c : ℂ) (z : ℂ) : ℂ := c * (z - a) / (1 - conj a * z)

theorem conj_mul_self_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : conj z * z = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  norm_num

theorem norm_one_sub_conj_mul {a z : ℂ} (hz : ‖z‖ = 1) :
    ‖1 - conj a * z‖ = ‖z - a‖ := by
  have hzz := conj_mul_self_of_norm_eq_one hz
  have hfac : 1 - conj a * z = z * conj (z - a) := by
    rw [map_sub, mul_sub, mul_comm z (conj z), hzz, mul_comm z (conj a)]
  rw [hfac, norm_mul, Complex.norm_conj, hz, one_mul]

theorem norm_diskMobius {a c z : ℂ} (ha : ‖a‖ < 1) (hc : ‖c‖ = 1) (hz : ‖z‖ = 1) :
    ‖diskMobius a c z‖ = 1 := by
  have hden := Complex.diskMoebius_denominator_ne_zero ha hz.le
  have hza : ‖z - a‖ ≠ 0 := by
    rw [← norm_one_sub_conj_mul hz]
    exact norm_ne_zero_iff.mpr hden
  unfold diskMobius
  rw [norm_div, norm_mul, hc, one_mul, norm_one_sub_conj_mul hz]
  exact div_self hza

theorem quadratic_coeff_eq_zero_of_three_roots {α β γ : ℂ} {z : Fin 3 → ℂ}
    (hz : Injective z) (h : ∀ j, α * z j ^ 2 + β * z j + γ = 0) :
    α = 0 ∧ β = 0 ∧ γ = 0 :=
  Complex.quadratic_coeff_eq_zero_of_three_roots hz h

theorem diskMobius_fixed_quadratic {a c z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ = 1)
    (hfix : diskMobius a c z = z) :
    conj a * z ^ 2 + (c - 1) * z + -(c * a) = 0 := by
  have hfix' : c * Complex.diskMoebius a z = z := by
    simpa only [diskMobius, Complex.diskMoebius, mul_div_assoc] using hfix
  exact Complex.diskMoebius_fixed_quadratic ha hz hfix'

theorem diskMobius_conj_fixed_quadratic {a c z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ = 1)
    (hfix : diskMobius a c (conj z) = z) :
    1 * z ^ 2 + (c * a - conj a) * z + -c = 0 := by
  have hfix' : c * Complex.diskMoebius a (conj z) = z := by
    simpa only [diskMobius, Complex.diskMoebius, mul_div_assoc] using hfix
  simpa only [one_mul] using Complex.diskMoebius_conj_fixed_quadratic ha hz hfix'

theorem diskBoundary_coe_injective : Injective (fun θ : loopCircle => (diskBoundary θ : ℂ)) := by
  intro θ θ' h
  apply AddCircle.injective_toCircle (T := (1 : ℝ)) one_ne_zero
  exact Subtype.ext h

theorem eq_diskBoundary_of_diskTrace_injective {Q : Type*} [TopologicalSpace Q]
    {q₂ : C(closedDisk, Q)} (hinj : Injective (diskTrace q₂)) {w : ℂ} (hw : ‖w‖ = 1)
    {θ : loopCircle} (hval : diskExtension q₂ w = diskTrace q₂ θ) :
    w = (diskBoundary θ : ℂ) := by
  obtain ⟨θ', hθ'⟩ := exists_diskBoundary_eq_of_norm_eq_one hw
  have hmem : w ∈ closedDisk := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hw.le
  have hpt : (⟨w, hmem⟩ : closedDisk) = diskBoundary θ' := Subtype.ext hθ'.symm
  have hext : diskExtension q₂ w = q₂ (diskBoundary θ') := by
    rw [← hpt]
    exact diskExtension_coe q₂ ⟨w, hmem⟩
  have htr : diskTrace q₂ θ' = diskTrace q₂ θ := by
    rw [← hval, hext]
    rfl
  rw [← hθ', hinj htr]

theorem normalized_uniqueness_of_unique_up_to_mobius {Q : Type*} [TopologicalSpace Q]
    {q₂ u : C(closedDisk, Q)} (hinj : Injective (diskTrace q₂))
    (hmob : ∃ a c : ℂ, ‖a‖ < 1 ∧ ‖c‖ = 1 ∧
      ((∀ z : closedDisk, u z = diskExtension q₂ (diskMobius a c z)) ∨
        (∀ z : closedDisk, u z = diskExtension q₂ (diskMobius a c (conj (z : ℂ))))))
    (θ : Fin 3 → loopCircle) (hθ : Injective θ)
    (hmark : ∀ j, diskTrace u (θ j) = diskTrace q₂ (θ j)) : u = q₂ := by
  obtain ⟨a, c, ha, hc, hbranch⟩ := hmob
  let e : Fin 3 → ℂ := fun j => (diskBoundary (θ j) : ℂ)
  have he : Injective e := diskBoundary_coe_injective.comp hθ
  have hen : ∀ j, ‖e j‖ = 1 := fun j => DifferentialGeometry.Geometry.diskBoundary_norm_coe (θ j)
  rcases hbranch with hu | hu
  · have hfix : ∀ j, c * Complex.diskMoebius a (e j) = e j := by
      intro j
      have hval : diskExtension q₂ (diskMobius a c (e j)) = diskTrace q₂ (θ j) := by
        rw [← hmark j, ← hu (diskBoundary (θ j))]
        rfl
      have hbd := eq_diskBoundary_of_diskTrace_injective hinj
        (norm_diskMobius ha hc (hen j)) hval
      simpa only [diskMobius, Complex.diskMoebius, mul_div_assoc] using hbd
    obtain ⟨ha0, hc1⟩ :=
      Complex.scale_diskMoebius_eq_id_of_three_fixed_points ha hc he hen hfix
    ext z
    rw [hu z, ha0, hc1]
    simp [diskMobius]
  · have hfix : ∀ j, c * Complex.diskMoebius a (conj (e j)) = e j := by
      intro j
      have hval : diskExtension q₂ (diskMobius a c (conj (e j))) = diskTrace q₂ (θ j) := by
        rw [← hmark j, ← hu (diskBoundary (θ j))]
        rfl
      have hn : ‖diskMobius a c (conj (e j))‖ = 1 :=
        norm_diskMobius ha hc (by rw [Complex.norm_conj, hen j])
      have hbd := eq_diskBoundary_of_diskTrace_injective hinj hn hval
      simpa only [diskMobius, Complex.diskMoebius, mul_div_assoc] using hbd
    exact ((Complex.not_forall_scale_diskMoebius_conj_eq_of_three_fixed_points ha hc he hen) hfix).elim

end DifferentialGeometry.Geometry
