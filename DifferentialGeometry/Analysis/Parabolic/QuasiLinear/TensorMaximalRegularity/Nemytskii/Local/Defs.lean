module

public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Bochner.L2

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
variable {T : ℝ}

def aeSetLift {S : Set X} (hzero : (0 : X) ∈ S) (f : timeL2 X T) : ℝ → S :=
  by
    classical
    exact fun t => if ht : f t ∈ S then ⟨f t, ht⟩ else ⟨0, hzero⟩

omit [NormedSpace ℝ X] [CompleteSpace X] in
theorem aeSetLift_coe_ae {S : Set X} (hzero : (0 : X) ∈ S)
    (f : timeL2 X T) (hf : ∀ᵐ t ∂(timeMeasure T), f t ∈ S) :
    (fun t => ((aeSetLift hzero f t : S) : X)) =ᵐ[timeMeasure T] fun t => f t := by
  filter_upwards [hf] with t ht
  simp only [aeSetLift, dite_eq_left ht]

omit [NormedSpace ℝ X] [CompleteSpace X] in
theorem aeSetLift_aesm {S : Set X} (hzero : (0 : X) ∈ S)
    (f : timeL2 X T) (hf : ∀ᵐ t ∂(timeMeasure T), f t ∈ S) :
    AEStronglyMeasurable (aeSetLift hzero f) (timeMeasure T) := by
  apply (Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff).mp
  exact (Lp.aestronglyMeasurable f).congr
    (aeSetLift_coe_ae hzero f hf).symm

omit [NormedSpace ℝ Y] [CompleteSpace Y] in
omit [NormedSpace ℝ X] [CompleteSpace X] in
theorem memLp_on {S : Set X} (hzero : (0 : X) ∈ S)
    {N : S → Y} {L : ℝ≥0} (hN : LipschitzWith L N)
    (f : timeL2 X T) (hf : ∀ᵐ t ∂(timeMeasure T), f t ∈ S) :
    MemLp (fun t => N (aeSetLift hzero f t)) 2 (timeMeasure T) := by
  let z : S := ⟨0, hzero⟩
  have hlift := aeSetLift_aesm hzero f hf
  have hshiftMeas : AEStronglyMeasurable
      (fun t => N (aeSetLift hzero f t) - N z) (timeMeasure T) :=
    (hN.continuous.comp_aestronglyMeasurable hlift).sub
      aestronglyMeasurable_const
  have hshift : MemLp (fun t => N (aeSetLift hzero f t) - N z) 2
      (timeMeasure T) := by
    refine (Lp.memLp f).of_le_mul (c := (L : ℝ)) hshiftMeas ?_
    filter_upwards [hf] with t ht
    have hdist := hN.dist_le_mul (aeSetLift hzero f t) z
    rw [dist_eq_norm] at hdist
    simpa only [aeSetLift, dite_eq_left ht, z, Subtype.dist_eq, dist_zero_right] using hdist
  have hconst : MemLp (fun _ : ℝ => N z) 2 (timeMeasure T) :=
    memLp_const (N z)
  have hsum := hshift.add hconst
  have hfun : (fun t => N (aeSetLift hzero f t)) =
      fun t => (N (aeSetLift hzero f t) - N z) + N z := by
    funext t
    abel
  rw [hfun]
  exact hsum

def nemytskiiOn {S : Set X} (hzero : (0 : X) ∈ S)
    {N : S → Y} {L : ℝ≥0} (hN : LipschitzWith L N)
    (f : timeL2 X T) (hf : ∀ᵐ t ∂(timeMeasure T), f t ∈ S) :
    timeL2 Y T :=
  (memLp_on hzero hN f hf).toLp (fun t => N (aeSetLift hzero f t))

omit [NormedSpace ℝ Y] [CompleteSpace Y] in
omit [CompleteSpace X] in
theorem memLp_tame {S : Set X} (hzero : (0 : X) ∈ S) {R : ℝ} (hR : 0 ≤ R)
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (J : X →L[ℝ] Z) (hstate : ∀ u : S, ‖J (u : X)‖ ≤ R)
    (N : S → Y) (hN : Continuous N) (A B C : ℝ≥0)
    (htame : ∀ u v : S,
      ‖N u - N v‖ ≤
        (A : ℝ) * R * ‖(u : X) - (v : X)‖ +
          (B : ℝ) * ‖J ((u : X) - (v : X))‖ +
          (C : ℝ) * (‖(u : X)‖ + ‖(v : X)‖) *
            ‖J ((u : X) - (v : X))‖)
    (f : timeL2 X T) (hf : ∀ᵐ t ∂(timeMeasure T), f t ∈ S) :
    MemLp (fun t => N (aeSetLift hzero f t)) 2 (timeMeasure T) := by
  let z : S := ⟨0, hzero⟩
  let K : ℝ := (A : ℝ) * R + (C : ℝ) * R
  let Q : ℝ := (B : ℝ) * R + ‖N z‖
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hlift := aeSetLift_aesm hzero f hf
  have hmeas : AEStronglyMeasurable
      (fun t => N (aeSetLift hzero f t)) (timeMeasure T) :=
    hN.comp_aestronglyMeasurable hlift
  let major : ℝ → ℝ := fun t => K * ‖f t‖ + Q
  have hmajor : MemLp major 2 (timeMeasure T) := by
    have hnorm : MemLp (fun t => ‖f t‖) 2 (timeMeasure T) := (Lp.memLp f).norm
    have hscaled : MemLp (K • fun t => ‖f t‖) 2 (timeMeasure T) := hnorm.const_smul K
    have hconst : MemLp (fun _ : ℝ => Q) 2 (timeMeasure T) := memLp_const Q
    have hadd := hscaled.add hconst
    apply (memLp_congr_ae ?_).1 hadd
    filter_upwards with t
    rfl
  refine hmajor.of_le hmeas ?_
  filter_upwards [hf] with t ht
  let u : S := ⟨f t, ht⟩
  have huJ : ‖J (f t)‖ ≤ R := by
    simpa only [u] using hstate u
  have hdiff : ‖N u - N z‖ ≤ K * ‖f t‖ + (B : ℝ) * R := by
    have hraw := htame u z
    have hraw' : ‖N u - N z‖ ≤
        (A : ℝ) * R * ‖f t‖ + (B : ℝ) * ‖J (f t)‖ +
          (C : ℝ) * ‖f t‖ * ‖J (f t)‖ := by
      simpa only [u, z, Subtype.coe_mk, sub_zero, map_zero, norm_zero, add_zero] using hraw
    calc
      ‖N u - N z‖ ≤
          (A : ℝ) * R * ‖f t‖ + (B : ℝ) * ‖J (f t)‖ +
            (C : ℝ) * ‖f t‖ * ‖J (f t)‖ := hraw'
      _ ≤ (A : ℝ) * R * ‖f t‖ + (B : ℝ) * R +
            (C : ℝ) * ‖f t‖ * R := by
        gcongr
      _ = K * ‖f t‖ + (B : ℝ) * R := by
        dsimp only [K]
        ring
  have hn : ‖N u‖ ≤ major t := by
    calc
      ‖N u‖ = ‖(N u - N z) + N z‖ := by rw [sub_add_cancel]
      _ ≤ ‖N u - N z‖ + ‖N z‖ := norm_add_le _ _
      _ ≤ (K * ‖f t‖ + (B : ℝ) * R) + ‖N z‖ :=
        add_le_add hdiff le_rfl
      _ = major t := by
        dsimp only [major, Q]
        ring
  have hmajor0 : 0 ≤ major t := by
    dsimp only [major]
    exact add_nonneg (mul_nonneg hK (norm_nonneg _)) hQ
  change ‖N (aeSetLift hzero f t)‖ ≤ ‖major t‖
  have hu : aeSetLift hzero f t = u := by
    simp only [aeSetLift, dite_eq_left ht, u]
  rw [hu, Real.norm_eq_abs, abs_of_nonneg hmajor0]
  exact hn

def nemytskiiTameOn {S : Set X} (hzero : (0 : X) ∈ S) {R : ℝ} (hR : 0 ≤ R)
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (J : X →L[ℝ] Z) (hstate : ∀ u : S, ‖J (u : X)‖ ≤ R)
    {N : S → Y} (hN : Continuous N) {A B C : ℝ≥0}
    (htame : ∀ u v : S,
      ‖N u - N v‖ ≤
        (A : ℝ) * R * ‖(u : X) - (v : X)‖ +
          (B : ℝ) * ‖J ((u : X) - (v : X))‖ +
          (C : ℝ) * (‖(u : X)‖ + ‖(v : X)‖) *
            ‖J ((u : X) - (v : X))‖)
    (f : timeL2 X T) (hf : ∀ᵐ t ∂(timeMeasure T), f t ∈ S) :
    timeL2 Y T :=
  (memLp_tame hzero hR J hstate N hN A B C htame f hf).toLp
    (fun t => N (aeSetLift hzero f t))

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear

end
