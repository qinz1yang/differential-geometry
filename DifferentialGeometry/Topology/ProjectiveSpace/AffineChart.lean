module

public import DifferentialGeometry.Topology.ProjectiveSpace.Manifold
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ProjectiveSpace

noncomputable def projectiveLift {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  (WithLp.equiv 2 (Fin (n + 1) → ℝ)).symm (Fin.snoc (fun i => v i) 1)

theorem projectiveLift_last {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    projectiveLift v (Fin.last n) = 1 := by
  simp [projectiveLift, Fin.snoc_last]

theorem projectiveLift_ne_zero {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    projectiveLift v ≠ 0 := by
  intro h
  have hlast := projectiveLift_last v
  rw [h] at hlast
  exact zero_ne_one hlast

theorem norm_sq_projectiveLift {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖projectiveLift v‖ ^ 2 = ‖v‖ ^ 2 + 1 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  simp [projectiveLift, EuclideanSpace.real_norm_sq_eq]

theorem contDiff_projectiveLift {n : ℕ} :
    ContDiff ℝ ∞ (projectiveLift (n := n)) := by
  rw [contDiff_piLp]
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [projectiveLift, Fin.snoc_last] using contDiff_const
  · simpa [projectiveLift, Fin.snoc_castSucc] using
      (EuclideanSpace.proj (j : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff

noncomputable def projectiveChart {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    RealProjectiveSpace (EuclideanSpace ℝ (Fin (n + 1))) :=
  realProjectiveSpaceQuotientMap
    ⟨NormedSpace.normalize (projectiveLift v), by
      rw [mem_sphere_zero_iff_norm, NormedSpace.norm_normalize]
      exact projectiveLift_ne_zero v⟩

noncomputable def bandFunction {n : ℕ}
    (y : RealProjectiveSpace (EuclideanSpace ℝ (Fin (n + 1)))) : ℝ :=
  Quotient.lift
    (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
      ((x : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n)) ^ 2)
    (by
      intro x y hxy
      have hq : realProjectiveSpaceQuotientMap x = realProjectiveSpaceQuotientMap y :=
        Quotient.sound hxy
      rcases realProjectiveSpaceQuotientMap_eq_iff.mp hq with h | h
      · rw [h]
      · rw [h]
        simp) y

theorem bandFunction_projectiveChart {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    bandFunction (projectiveChart v) = (1 + ‖v‖ ^ 2)⁻¹ := by
  rw [bandFunction, projectiveChart]
  change ((NormedSpace.normalize (projectiveLift v) :
    EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n)) ^ 2 = _
  rw [NormedSpace.normalize, PiLp.smul_apply, projectiveLift_last, smul_eq_mul, mul_one,
    inv_pow, norm_sq_projectiveLift]
  ring

attribute [local instance] EuclideanSpace.instFactEqNatFinrankFin

theorem contMDiff_projectiveChart {n : ℕ} :
    ContMDiff (𝓡 n) (𝓡 n) ∞ (projectiveChart (n := n)) := by
  have hlift : ContDiff ℝ ∞ (projectiveLift (n := n)) := contDiff_projectiveLift
  have hsq : ContDiff ℝ ∞
      (fun v : EuclideanSpace ℝ (Fin n) => ‖projectiveLift v‖ ^ 2) :=
    (contDiff_norm_sq (𝕜 := ℝ)).comp hlift
  have hsqpos : ∀ v : EuclideanSpace ℝ (Fin n), 0 < ‖projectiveLift v‖ ^ 2 := by
    intro v
    exact pow_pos (norm_pos_iff.mpr (projectiveLift_ne_zero v)) 2
  have hsqrt : ContDiff ℝ ∞
      (fun v : EuclideanSpace ℝ (Fin n) => Real.sqrt (‖projectiveLift v‖ ^ 2)) :=
    hsq.sqrt fun v => (hsqpos v).ne'
  have hnorm : ContDiff ℝ ∞
      (fun v : EuclideanSpace ℝ (Fin n) => (Real.sqrt (‖projectiveLift v‖ ^ 2))⁻¹) :=
    hsqrt.inv fun v => (Real.sqrt_pos.mpr (hsqpos v)).ne'
  have hnormal : ContDiff ℝ ∞
      (fun v : EuclideanSpace ℝ (Fin n) => NormedSpace.normalize (projectiveLift v)) := by
    have h := hnorm.smul hlift
    convert h using 1
    ext v i
    simp [NormedSpace.normalize, Real.sqrt_sq (norm_nonneg _)]
  have hsphere : ContMDiff (𝓡 n) (𝓡 n) ∞
      (fun v : EuclideanSpace ℝ (Fin n) =>
        (⟨NormedSpace.normalize (projectiveLift v), by
          rw [mem_sphere_zero_iff_norm, NormedSpace.norm_normalize]
          exact projectiveLift_ne_zero v⟩ : Metric.sphere
            (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :=
    hnormal.contMDiff.codRestrict_sphere fun v => by
      rw [mem_sphere_zero_iff_norm, NormedSpace.norm_normalize]
      exact projectiveLift_ne_zero v
  exact (realProjectiveSpaceQuotientMap_isLocalDiffeomorph (E := EuclideanSpace ℝ (Fin (n + 1)))
    (n := n)).contMDiff.comp hsphere

theorem projectiveChart_injective {n : ℕ} : Function.Injective (projectiveChart (n := n)) := by
  intro v w h
  have hvl : (NormedSpace.normalize (projectiveLift v) :
      EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) = ‖projectiveLift v‖⁻¹ := by
    rw [NormedSpace.normalize, PiLp.smul_apply, projectiveLift_last, smul_eq_mul, mul_one]
  have hwl : (NormedSpace.normalize (projectiveLift w) :
      EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) = ‖projectiveLift w‖⁻¹ := by
    rw [NormedSpace.normalize, PiLp.smul_apply, projectiveLift_last, smul_eq_mul, mul_one]
  have h' : (⟨NormedSpace.normalize (projectiveLift v), by
        rw [mem_sphere_zero_iff_norm, NormedSpace.norm_normalize]
        exact projectiveLift_ne_zero v⟩ : Metric.sphere
          (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) =
      ⟨NormedSpace.normalize (projectiveLift w), by
        rw [mem_sphere_zero_iff_norm, NormedSpace.norm_normalize]
        exact projectiveLift_ne_zero w⟩ := by
    rcases realProjectiveSpaceQuotientMap_eq_iff.mp h with h | h
    · exact h
    · exfalso
      have hlast := congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) =>
        z (Fin.last n)) h
      simp only [PiLp.neg_apply] at hlast
      rw [hvl, hwl] at hlast
      have hpv : 0 < ‖projectiveLift v‖⁻¹ :=
        inv_pos.mpr (norm_pos_iff.mpr (projectiveLift_ne_zero v))
      have hpw : 0 < ‖projectiveLift w‖⁻¹ :=
        inv_pos.mpr (norm_pos_iff.mpr (projectiveLift_ne_zero w))
      linarith
  have hvec : NormedSpace.normalize (projectiveLift v) =
      NormedSpace.normalize (projectiveLift w) := congrArg Subtype.val h'
  have hv' : ‖projectiveLift v‖ • NormedSpace.normalize (projectiveLift w) =
      projectiveLift v := by
    simpa [hvec] using NormedSpace.norm_smul_normalize (projectiveLift v)
  have hw' : ‖projectiveLift w‖ • NormedSpace.normalize (projectiveLift w) =
      projectiveLift w := NormedSpace.norm_smul_normalize (projectiveLift w)
  have hcoef : ‖projectiveLift v‖ / ‖projectiveLift w‖ = 1 := by
    have hlast := congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) => z (Fin.last n)) hv'
    rw [PiLp.smul_apply, hwl, projectiveLift_last, smul_eq_mul] at hlast
    rwa [div_eq_mul_inv]
  have hnormeq : ‖projectiveLift v‖ = ‖projectiveLift w‖ := by
    have hwpos : ‖projectiveLift w‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (projectiveLift_ne_zero w)
    rw [div_eq_iff hwpos] at hcoef
    simpa using hcoef
  have hvw : projectiveLift v = projectiveLift w := by
    calc projectiveLift v = ‖projectiveLift v‖ • NormedSpace.normalize (projectiveLift w) := hv'.symm
      _ = ‖projectiveLift w‖ • NormedSpace.normalize (projectiveLift w) := by rw [hnormeq]
      _ = projectiveLift w := hw'
  ext i
  have hi := congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) => z i.castSucc) hvw
  simpa [projectiveLift, Fin.snoc_castSucc] using hi

theorem projectiveChart_image {n : ℕ} :
    projectiveChart '' univ = {y : RealProjectiveSpace (EuclideanSpace ℝ (Fin (n + 1))) |
      bandFunction y ≠ 0} := by
  ext y
  constructor
  · rintro ⟨v, -, rfl⟩
    change bandFunction (projectiveChart v) ≠ 0
    rw [bandFunction_projectiveChart]
    positivity
  · intro hy
    obtain ⟨x, rfl⟩ := realProjectiveSpaceQuotientMap_surjective y
    have hxlast : (x : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) ≠ 0 := by
      intro hx
      apply hy
      change ((x : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n)) ^ 2 = 0
      rw [hx]
      norm_num
    let x' : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
      if 0 < (x : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) then x else -x
    have hx'last : 0 < (x' : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) := by
      by_cases hpos : 0 < (x : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n)
      · simp [x', hpos]
      · have hneg : (x : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) < 0 :=
          lt_of_le_of_ne (le_of_not_gt hpos) hxlast
        simp [x', hpos]
        linarith
    have hx'quot : realProjectiveSpaceQuotientMap x' = realProjectiveSpaceQuotientMap x := by
      by_cases hpos : 0 < (x : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n)
      · simp [x', hpos]
      · simp [x', hpos, realProjectiveSpaceQuotientMap_eq_iff]
    have hx'norm : ‖(x' : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 :=
      mem_sphere_zero_iff_norm.mp x'.2
    let a : ℝ := ((x' : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n))⁻¹
    have ha : 0 < a := inv_pos.mpr hx'last
    let w : EuclideanSpace ℝ (Fin (n + 1)) := a • (x' : EuclideanSpace ℝ (Fin (n + 1)))
    have hwlast : w (Fin.last n) = 1 := by
      simp [w, a, hx'last.ne']
    let v : EuclideanSpace ℝ (Fin n) :=
      (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i => w i.castSucc)
    have hproj : projectiveLift v = w := by
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [projectiveLift, v, Fin.snoc_last, hwlast]
      · simp [projectiveLift, v, Fin.snoc_castSucc]
    have hnormal : NormedSpace.normalize w = (x' : EuclideanSpace ℝ (Fin (n + 1))) := by
      change NormedSpace.normalize (a • (x' : EuclideanSpace ℝ (Fin (n + 1)))) = _
      rw [NormedSpace.normalize_smul_of_pos ha,
        NormedSpace.normalize_eq_self_of_norm_eq_one hx'norm]
    refine ⟨v, mem_univ _, ?_⟩
    have hchart : projectiveChart v = realProjectiveSpaceQuotientMap x' := by
      change realProjectiveSpaceQuotientMap
        ⟨NormedSpace.normalize (projectiveLift v), _⟩ = _
      apply congrArg realProjectiveSpaceQuotientMap
      apply Subtype.ext
      change NormedSpace.normalize (projectiveLift v) =
        (x' : EuclideanSpace ℝ (Fin (n + 1)))
      rw [hproj]
      exact hnormal
    rw [hchart, hx'quot]

theorem projectiveChart_image_ball {n : ℕ} :
    projectiveChart '' Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 =
      {y : RealProjectiveSpace (EuclideanSpace ℝ (Fin (n + 1))) |
        1 / 2 < bandFunction y} := by
  ext y
  constructor
  · rintro ⟨v, hv, rfl⟩
    change 1 / 2 < bandFunction (projectiveChart v)
    rw [bandFunction_projectiveChart]
    rw [mem_ball_zero_iff] at hv
    have h1 : ‖v‖ ^ 2 < 1 := by nlinarith [norm_nonneg v]
    rw [lt_inv_comm₀ (by norm_num) (by positivity)]
    linarith
  · intro hy
    have hy' : 1 / 2 < bandFunction y := hy
    have hyne : bandFunction y ≠ 0 := by linarith
    have hyim : y ∈ projectiveChart '' univ := by
      rw [projectiveChart_image]
      exact hyne
    obtain ⟨v, -, hvy⟩ := hyim
    rw [← hvy] at hy' ⊢
    refine ⟨v, ?_, rfl⟩
    rw [bandFunction_projectiveChart] at hy'
    rw [mem_ball_zero_iff]
    have hpos : 0 < 1 + ‖v‖ ^ 2 := by positivity
    have h2 : 1 + ‖v‖ ^ 2 < 2 := by
      rw [lt_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 2) hpos] at hy'
      norm_num at hy'
      exact hy'
    nlinarith [norm_nonneg v]

theorem projectiveChart_image_sphere {n : ℕ} :
    projectiveChart '' Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =
      {y : RealProjectiveSpace (EuclideanSpace ℝ (Fin (n + 1))) |
        bandFunction y = 1 / 2} := by
  ext y
  constructor
  · rintro ⟨v, hv, rfl⟩
    change bandFunction (projectiveChart v) = 1 / 2
    rw [bandFunction_projectiveChart, mem_sphere_zero_iff_norm.mp hv]
    norm_num
  · intro hy
    have hy' : bandFunction y = 1 / 2 := hy
    have hyne : bandFunction y ≠ 0 := by linarith
    have hyim : y ∈ projectiveChart '' univ := by
      rw [projectiveChart_image]
      exact hyne
    obtain ⟨v, -, hvy⟩ := hyim
    rw [← hvy] at hy' ⊢
    refine ⟨v, ?_, rfl⟩
    rw [bandFunction_projectiveChart] at hy'
    rw [mem_sphere_zero_iff_norm]
    have hpos : 0 < 1 + ‖v‖ ^ 2 := by positivity
    have h1 : (1 + ‖v‖ ^ 2)⁻¹ = 1 / 2 := hy'
    have h2 : 1 + ‖v‖ ^ 2 = 2 := by
      rw [inv_eq_iff_eq_inv] at h1
      norm_num at h1
      exact h1
    nlinarith [norm_nonneg v]

end DifferentialGeometry.Topology.ProjectiveSpace

end
