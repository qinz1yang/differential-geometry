module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveSplitCappedProfile
public import DifferentialGeometry.Topology.ThreeManifold.StandardSphere.CliffordCoordinates

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set Filter Function Metric
open scoped Manifold ContDiff Topology

open DifferentialGeometry.Topology.Manifold
  (isLocalDiffeomorphAt_of_contMDiffOn_of_hasMFDerivAt_equiv)

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveSplitCappedCharts

def tubeFibre (e : ℤ) (s : Bool) (h : ℝ) : Circle :=
  Circle.exp (e * (if s then 1 else -1) * MoveSplitCappedProfile.hostTheta h)

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

def sgnR (s : Bool) : ℝ := if s then 1 else -1

theorem sgnR_mul_self (s : Bool) : sgnR s * sgnR s = 1 := by
  cases s <;> norm_num [sgnR]

theorem sgnR_eq (s : Bool) : sgnR s = 1 ∨ sgnR s = -1 := by
  cases s <;> simp [sgnR]

def splitCoords : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℂ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (⟨x 0, x 1⟩, x 2)
      invFun := fun z => !₂[z.1.re, z.1.im, z.2]
      map_add' := fun x y => by
        refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp
      map_smul' := fun c x => by
        refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp
      left_inv := fun x => by ext i; fin_cases i <;> simp
      right_inv := fun z => by ext <;> simp }

theorem splitCoords_apply (x : EuclideanSpace ℝ (Fin 3)) :
    splitCoords x = (⟨x 0, x 1⟩, x 2) := rfl

theorem norm_sq_eq_splitCoords (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = ‖(splitCoords x).1‖ ^ 2 + (splitCoords x).2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Complex.sq_norm, Complex.normSq_apply]
  simp only [splitCoords_apply, Real.norm_eq_abs, sq_abs]
  ring

theorem norm_sq_splitCoords_symm (z : ℂ × ℝ) :
    ‖splitCoords.symm z‖ ^ 2 = ‖z.1‖ ^ 2 + z.2 ^ 2 := by
  rw [norm_sq_eq_splitCoords, ContinuousLinearEquiv.apply_symm_apply]

def planeOf (p : S2) : ℂ := (splitCoords (p : E3)).1

def heightOf (p : S2) : ℝ := (splitCoords (p : E3)).2

theorem planeOf_sq_add (p : S2) : ‖planeOf p‖ ^ 2 + heightOf p ^ 2 = 1 := by
  have h := norm_sq_eq_splitCoords (p : E3)
  rw [norm_eq_of_mem_sphere p, one_pow] at h
  exact h.symm

theorem norm_planeOf (p : S2) : ‖planeOf p‖ = MoveSplitCappedProfile.latRadius (heightOf p) := by
  rw [MoveSplitCappedProfile.latRadius, ← planeOf_sq_add p, add_sub_cancel_right, Real.sqrt_sq (norm_nonneg _)]

theorem eq_of_planeOf_heightOf {p q : S2} (h1 : planeOf p = planeOf q)
    (h2 : heightOf p = heightOf q) : p = q := by
  apply Subtype.ext
  apply splitCoords.injective
  exact Prod.ext h1 h2

theorem contMDiff_planeOf : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ planeOf :=
  ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp
    (splitCoords : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℝ)).contDiff.contMDiff.comp
    contMDiff_coe_sphere

theorem contMDiff_heightOf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ heightOf :=
  ((ContinuousLinearMap.snd ℝ ℂ ℝ).comp
    (splitCoords : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℝ)).contDiff.contMDiff.comp
    contMDiff_coe_sphere

def northPole : S2 := ⟨splitCoords.symm (0, 1), by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    norm_sq_splitCoords_symm]
  simp⟩

def capPoint (s : Bool) (z : ℂ) : S2 :=
  if hz : ‖z‖ < 1 then ⟨splitCoords.symm (z, sgnR s * Real.sqrt (1 - ‖z‖ ^ 2)), by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      norm_sq_splitCoords_symm, mul_pow, Real.sq_sqrt (by nlinarith [norm_nonneg z]), one_pow]
    have := sgnR_mul_self s
    nlinarith⟩
  else northPole

theorem coe_capPoint (s : Bool) {z : ℂ} (hz : ‖z‖ < 1) :
    (capPoint s z : E3) = splitCoords.symm (z, sgnR s * Real.sqrt (1 - ‖z‖ ^ 2)) := by
  rw [capPoint, dite_eq_left hz]

theorem planeOf_capPoint (s : Bool) {z : ℂ} (hz : ‖z‖ < 1) : planeOf (capPoint s z) = z := by
  rw [planeOf, coe_capPoint s hz, ContinuousLinearEquiv.apply_symm_apply]

theorem heightOf_capPoint (s : Bool) {z : ℂ} (hz : ‖z‖ < 1) :
    heightOf (capPoint s z) = sgnR s * Real.sqrt (1 - ‖z‖ ^ 2) := by
  rw [heightOf, coe_capPoint s hz, ContinuousLinearEquiv.apply_symm_apply]

def capChart (s : Bool) : PartialDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) S2 ℂ ∞ where
  toFun := planeOf
  invFun := capPoint s
  source := {p | 0 < sgnR s * heightOf p}
  target := ball 0 1
  map_source' := by
    intro p hp
    have hp' : 0 < sgnR s * heightOf p := hp
    rw [mem_ball_zero_iff]
    have h := planeOf_sq_add p
    have hh : 0 < heightOf p ^ 2 := by
      have : heightOf p ≠ 0 := fun h0 => by rw [h0, mul_zero] at hp'; exact lt_irrefl 0 hp'
      positivity
    nlinarith [norm_nonneg (planeOf p)]
  map_target' := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    change 0 < sgnR s * heightOf (capPoint s z)
    rw [heightOf_capPoint s hz, ← mul_assoc, sgnR_mul_self, one_mul]
    apply Real.sqrt_pos.mpr
    nlinarith [norm_nonneg z]
  left_inv' := by
    intro p hp
    have hp' : 0 < sgnR s * heightOf p := hp
    have hz : ‖planeOf p‖ < 1 := by
      have h := planeOf_sq_add p
      have hh : 0 < heightOf p ^ 2 := by
        have : heightOf p ≠ 0 := fun h0 => by rw [h0, mul_zero] at hp'; exact lt_irrefl 0 hp'
        positivity
      nlinarith [norm_nonneg (planeOf p)]
    apply eq_of_planeOf_heightOf (planeOf_capPoint s hz)
    rw [heightOf_capPoint s hz, ← planeOf_sq_add p, add_sub_cancel_left,
      Real.sqrt_sq_eq_abs]
    rcases sgnR_eq s with h1 | h1 <;> rw [h1] at hp' ⊢
    · rw [one_mul, abs_of_pos (by linarith)]
    · rw [abs_of_neg (by linarith)]
      ring
  right_inv' := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    exact planeOf_capPoint s hz
  open_source := isOpen_lt continuous_const (continuous_const.mul contMDiff_heightOf.continuous)
  open_target := isOpen_ball
  contMDiffOn_toFun := contMDiff_planeOf.contMDiffOn
  contMDiffOn_invFun := by
    refine ThreeManifold.contMDiffOn_sphere_of_val (k := 2) isOpen_ball ?_
    intro z hz
    have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hpos : (1 : ℝ) - ‖z‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg z]
    have hsmooth : ContDiffAt ℝ ∞
        (fun w : ℂ => splitCoords.symm (w, sgnR s * Real.sqrt (1 - ‖w‖ ^ 2))) z :=
      (splitCoords.symm : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)).contDiff.contDiffAt.comp
        z (contDiffAt_id.prodMk (contDiffAt_const.mul
          ((contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).sqrt hpos)))
    exact hsmooth.contMDiffAt.contMDiffWithinAt.congr
      (fun w hw => coe_capPoint s (mem_ball_zero_iff.mp hw)) (coe_capPoint s hz')

def bandPoint (q : ℝ × Circle) : S2 :=
  if hq : |q.1| < 1 then ⟨splitCoords.symm (MoveSplitCappedProfile.latRadius q.1 • (q.2 : ℂ), q.1), by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      norm_sq_splitCoords_symm, norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, sq_abs,
      latRadius_sq hq.le]
    ring⟩
  else northPole

theorem coe_bandPoint {q : ℝ × Circle} (hq : |q.1| < 1) :
    (bandPoint q : E3) = splitCoords.symm (MoveSplitCappedProfile.latRadius q.1 • (q.2 : ℂ), q.1) := by
  rw [bandPoint, dite_eq_left hq]

theorem heightOf_bandPoint {q : ℝ × Circle} (hq : |q.1| < 1) : heightOf (bandPoint q) = q.1 := by
  rw [heightOf, coe_bandPoint hq, ContinuousLinearEquiv.apply_symm_apply]

theorem planeOf_bandPoint {q : ℝ × Circle} (hq : |q.1| < 1) :
    planeOf (bandPoint q) = MoveSplitCappedProfile.latRadius q.1 • (q.2 : ℂ) := by
  rw [planeOf, coe_bandPoint hq, ContinuousLinearEquiv.apply_symm_apply]

theorem planeOf_ne_zero {p : S2} (hp : |heightOf p| < 1) : planeOf p ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_planeOf]
  exact (latRadius_pos hp).ne'

def bandChart : PartialDiffeomorph (𝓡 2) (𝓘(ℝ, ℝ).prod (𝓡 1)) S2 (ℝ × Circle) ∞ where
  toFun p := (heightOf p, ThreeManifold.unitOf (planeOf p))
  invFun := bandPoint
  source := {p | |heightOf p| < 1}
  target := {q | |q.1| < 1}
  map_source' := fun _ hp => hp
  map_target' := by
    intro q hq
    change |heightOf (bandPoint q)| < 1
    rw [heightOf_bandPoint hq]
    exact hq
  left_inv' := by
    intro p hp
    have hp' : |heightOf p| < 1 := hp
    apply eq_of_planeOf_heightOf
    · rw [planeOf_bandPoint hp']
      change MoveSplitCappedProfile.latRadius (heightOf p) • (ThreeManifold.unitOf (planeOf p) : ℂ) = planeOf p
      rw [← norm_planeOf]
      exact ThreeManifold.norm_smul_unitOf _
    · exact heightOf_bandPoint hp'
  right_inv' := by
    intro q hq
    have hq' : |q.1| < 1 := hq
    refine Prod.ext (heightOf_bandPoint hq') ?_
    change ThreeManifold.unitOf (planeOf (bandPoint q)) = q.2
    rw [planeOf_bandPoint hq']
    exact ThreeManifold.unitOf_smul (latRadius_pos hq') q.2
  open_source := isOpen_lt (continuous_abs.comp contMDiff_heightOf.continuous) continuous_const
  open_target := isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
  contMDiffOn_toFun := by
    refine contMDiff_heightOf.contMDiffOn.prodMk ?_
    exact ThreeManifold.contMDiffOn_unitOf.comp contMDiff_planeOf.contMDiffOn
      fun p hp => planeOf_ne_zero hp
  contMDiffOn_invFun := by
    have hU : IsOpen {q : ℝ × Circle | |q.1| < 1} :=
      isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
    refine ThreeManifold.contMDiffOn_sphere_of_val (k := 2) hU ?_
    intro q hq
    have hq' : |q.1| < 1 := hq
    have hr : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × Circle => MoveSplitCappedProfile.latRadius q.1) q :=
      (contDiffAt_latRadius hq').contMDiffAt.comp q contMDiffAt_fst
    have hu : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ (fun q : ℝ × Circle => (q.2 : ℂ)) q :=
      ThreeManifold.contMDiff_circle_coe.contMDiffAt.comp q contMDiffAt_snd
    have hpair : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ × ℝ) ∞
        (fun q : ℝ × Circle => (MoveSplitCappedProfile.latRadius q.1 • (q.2 : ℂ), q.1)) q :=
      (hr.smul hu).prodMk_space contMDiffAt_fst
    have hsm := ((splitCoords.symm : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)).contDiff.contMDiff
      _).comp q hpair
    exact hsm.contMDiffWithinAt.congr (fun q' hq' => coe_bandPoint hq') (coe_bandPoint hq')

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveSplitCappedCharts
