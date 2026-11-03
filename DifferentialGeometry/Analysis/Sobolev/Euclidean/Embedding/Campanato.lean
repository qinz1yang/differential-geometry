module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Poincare
public import DifferentialGeometry.External.DeGiorgi.Oscillation.Campanato
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}

theorem campanato_bound_of_scaled_mean_square_decay
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemLp u 2 (volume.restrict Ω)) {x₀ : EuclideanSpace ℝ (Fin d)}
    {R α C : ℝ} (hball : Metric.ball x₀ R ⊆ Ω) (hC : 0 ≤ C)
    (hvar : ∀ b : DeGiorgi.CampanatoBall x₀ R,
      ∫ x in Metric.ball b.center b.radius,
        (u x - ⨍ y in Metric.ball b.center b.radius, u y) ^ 2 ≤
          C * b.radius ^ ((d : ℝ) + 2 * α)) :
    DeGiorgi.HasCampanatoBound u x₀ R α
      (Real.sqrt (C / volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))) := by
  let V1 : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hV1pos : 0 < V1 := by
    have hpos := Metric.measure_ball_pos (μ := volume) (x := (0 : EuclideanSpace ℝ (Fin d)))
      zero_lt_one
    have htop := measure_ball_lt_top (μ := volume) (x := (0 : EuclideanSpace ℝ (Fin d)))
      (r := 1)
    dsimp only [V1]
    rw [Measure.real_def, ENNReal.toReal_pos_iff]
    exact ⟨hpos, htop⟩
  intro b
  let r : ℝ := b.radius
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball b.center r
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict B
  have hr : 0 < r := b.radius_pos
  have hBΩ : B ⊆ Ω := b.subset_ball.trans hball
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have huLp : MemLp u 2 μ := hu.mono_measure (Measure.restrict_mono_set volume hBΩ)
  have huInt : IntegrableOn u B := huLp.integrable (by norm_num)
  refine ⟨huInt, ?_⟩
  let m : ℝ := ⨍ y in B, u y
  let J : ℝ := ∫ x in B, |u x - m|
  let Q : ℝ := ∫ x in B, (u x - m) ^ 2
  let t : ℝ := r ^ α
  have hosc : MemLp (fun x => u x - m) 2 μ := huLp.sub (memLp_const m)
  have hsq : IntegrableOn (fun x => (u x - m) ^ 2) B := hosc.integrable_sq
  have hIone : (∫ x in B, (1 : ℝ)) = volume.real B := by simp
  have hcs : J ^ 2 ≤ volume.real B * Q := by
    have hh := DeGiorgi.weighted_power_mean_setIntegral
      (μ := volume) (s := B) (show MeasurableSet B from Metric.isOpen_ball.measurableSet)
      (p := (2 : ℝ)) (by norm_num)
      (f := fun x => |u x - m|) (w := fun _ => (1 : ℝ))
      (fun x => abs_nonneg _) (fun _ => zero_le_one)
      (by simpa only [Real.norm_eq_abs] using hosc.norm.aemeasurable)
      (show IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℝ)) B from
        integrable_const 1)
      (by simpa only [Real.rpow_two, mul_one, sq_abs] using hsq)
    simp only [mul_one, Real.rpow_two, sq_abs,
      show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, hIone] at hh
    exact hh
  have hvolume : volume.real B = r ^ d * V1 := by
    dsimp only [B, V1]
    exact DeGiorgi.volumeReal_ball_eq b.center hr
  have hrpow : r ^ ((d : ℝ) + 2 * α) = r ^ d * t ^ 2 := by
    dsimp only [t]
    rw [Real.rpow_add hr, Real.rpow_natCast, mul_comm (2 : ℝ) α,
      Real.rpow_mul hr.le, Real.rpow_two]
  have hQ : Q ≤ r ^ d * C * t ^ 2 := by
    have hh := hvar b
    change Q ≤ C * r ^ ((d : ℝ) + 2 * α) at hh
    rw [hrpow] at hh
    calc
      Q ≤ C * (r ^ d * t ^ 2) := hh
      _ = r ^ d * C * t ^ 2 := by ring
  have hJnonneg : 0 ≤ J := integral_nonneg fun x => abs_nonneg _
  have hJsq : J ^ 2 ≤
      (Real.sqrt (C / V1) * t * (r ^ d * V1)) ^ 2 := by
    calc
      J ^ 2 ≤ (r ^ d * V1) * Q := by simpa only [hvolume] using hcs
      _ ≤ (r ^ d * V1) * (r ^ d * C * t ^ 2) :=
        mul_le_mul_of_nonneg_left hQ (mul_nonneg (pow_nonneg hr.le d) hV1pos.le)
      _ = _ := by
        simp only [mul_pow, Real.sq_sqrt (div_nonneg hC hV1pos.le)]
        field_simp [hV1pos.ne']
  have hJ : J ≤ Real.sqrt (C / V1) * t * (r ^ d * V1) :=
    (sq_le_sq₀ hJnonneg (by positivity)).mp hJsq
  change r⁻¹ ^ α * (⨍ x in B, |u x - m|) ≤ Real.sqrt (C / V1)
  rw [setAverage_eq, hvolume, smul_eq_mul]
  change r⁻¹ ^ α * ((r ^ d * V1)⁻¹ * J) ≤ _
  calc
    _ ≤ r⁻¹ ^ α * ((r ^ d * V1)⁻¹ *
        (Real.sqrt (C / V1) * t * (r ^ d * V1))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hJ (by positivity))
        (Real.rpow_nonneg (inv_nonneg.mpr hr.le) α)
    _ = Real.sqrt (C / V1) := by
      rw [Real.inv_rpow hr.le α]
      dsimp only [t]
      field_simp [hr.ne', hV1pos.ne', pow_ne_zero d hr.ne',
        (Real.rpow_pos_of_pos hr α).ne']

theorem campanato_bound_of_scaled_gradient_energy
    [NeZero d] {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : DeGiorgi.MemW1pWitness 2 u Ω) {x₀ : EuclideanSpace ℝ (Fin d)}
    {R α C : ℝ} (hball : Metric.ball x₀ R ⊆ Ω) (hC : 0 ≤ C)
    (hgrad : ∀ b : DeGiorgi.CampanatoBall x₀ R,
      ∫ x in Metric.ball b.center b.radius, ‖hu.weakGrad x‖ ^ 2 ≤
        C * b.radius ^ ((d : ℝ) - 2 + 2 * α)) :
    ∃ Ccamp, 0 ≤ Ccamp ∧ DeGiorgi.HasCampanatoBound u x₀ R α Ccamp := by
  let Cp : ℝ := (DeGiorgi.CPoincVal d) ^ 2 * C
  have hCp : 0 ≤ Cp := mul_nonneg (sq_nonneg _) hC
  have hcamp := campanato_bound_of_scaled_mean_square_decay hu.memLp hball hCp (by
    intro b
    have hr : 0 < b.radius := b.radius_pos
    have hpoinc := integral_sub_average_sq_le_radius_sq_mul_weakGrad hr
      (hu.restrict Metric.isOpen_ball (b.subset_ball.trans hball))
    have hpoinc' : (∫ x in Metric.ball b.center b.radius,
        (u x - ⨍ y in Metric.ball b.center b.radius, u y) ^ 2) ≤
        (DeGiorgi.CPoincVal d) ^ 2 * b.radius ^ 2 *
          ∫ x in Metric.ball b.center b.radius, ‖hu.weakGrad x‖ ^ 2 := by
      simpa only [DeGiorgi.MemW1pWitness.restrict] using hpoinc
    have hg := hgrad b
    have hrpow : b.radius ^ ((d : ℝ) - 2 + 2 * α) * b.radius ^ 2 =
        b.radius ^ ((d : ℝ) + 2 * α) := by
      rw [← Real.rpow_two, ← Real.rpow_add hr]
      congr 1
      ring
    have hmain : (∫ x in Metric.ball b.center b.radius,
        (u x - ⨍ y in Metric.ball b.center b.radius, u y) ^ 2) ≤
        (DeGiorgi.CPoincVal d) ^ 2 * b.radius ^ 2 *
          (C * b.radius ^ ((d : ℝ) - 2 + 2 * α)) := by
      apply hpoinc'.trans
      exact mul_le_mul_of_nonneg_left hg (by positivity)
    calc
      (∫ x in Metric.ball b.center b.radius,
          (u x - ⨍ y in Metric.ball b.center b.radius, u y) ^ 2)
          ≤ (DeGiorgi.CPoincVal d) ^ 2 * b.radius ^ 2 *
              (C * b.radius ^ ((d : ℝ) - 2 + 2 * α)) := hmain
      _ = (DeGiorgi.CPoincVal d) ^ 2 * C *
            (b.radius ^ ((d : ℝ) - 2 + 2 * α) * b.radius ^ 2) := by ring
      _ = (DeGiorgi.CPoincVal d) ^ 2 * C * b.radius ^ ((d : ℝ) + 2 * α) := by rw [hrpow]
      _ = Cp * b.radius ^ ((d : ℝ) + 2 * α) := by dsimp only [Cp])
  exact ⟨Real.sqrt (Cp / volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)),
    Real.sqrt_nonneg _, hcamp⟩

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ} [NeZero d]
variable {ι : Type*} [Fintype ι]

omit [NeZero d] in
theorem exists_holder_representative_of_campanato_bound_constants
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι}
    {x₀ : EuclideanSpace ℝ (Fin d)} {R α : ℝ}
    (hR : 0 < R) (hα : 0 < α) (hα1 : α ≤ 1)
    (C : ι → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hcamp : ∀ i, DeGiorgi.HasCampanatoBound (fun x => w x i) x₀ R α (C i)) :
    ∃ v, v =ᵐ[volume.restrict (Metric.ball x₀ R)] w ∧
      ∀ x ∈ Metric.ball x₀ (R / 2), ∀ y ∈ Metric.ball x₀ (R / 2),
        ‖v x - v y‖ ≤ Real.sqrt (∑ i, (DeGiorgi.CCampanatoHolder d α * C i) ^ 2) *
          ‖x - y‖ ^ α := by
  classical
  have hden : 0 < 1 - (2 : ℝ) ^ (-α) := by
    rw [sub_pos]
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hα)
  have hCCpos : 0 < DeGiorgi.CCampanatoHolder d α := by
    unfold DeGiorgi.CCampanatoHolder
    exact div_pos (by positivity) hden
  choose vi hviAE hviH using fun i =>
    DeGiorgi.campanato_implies_holder hα hα1 hR (hcamp i)
  let v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι :=
    fun x => WithLp.toLp 2 fun i => vi i x
  have hbc (i : ι) : 0 ≤ DeGiorgi.CCampanatoHolder d α * C i :=
    mul_nonneg hCCpos.le (hC i)
  refine ⟨v, ?_, ?_⟩
  · filter_upwards [ae_all_iff.mpr hviAE] with x hx
    ext i
    exact hx i
  · intro x hx y hy
    have hbound (i : ι) :
        |vi i x - vi i y| ≤ (DeGiorgi.CCampanatoHolder d α * C i) * ‖x - y‖ ^ α :=
      hviH i x hx y hy
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
      (Real.rpow_nonneg (norm_nonneg _) _))).mp
    rw [EuclideanSpace.real_norm_sq_eq]
    change (∑ i : ι, (vi i x - vi i y) ^ 2) ≤
      (Real.sqrt (∑ i, (DeGiorgi.CCampanatoHolder d α * C i) ^ 2) *
        ‖x - y‖ ^ α) ^ 2
    calc
      (∑ i : ι, (vi i x - vi i y) ^ 2)
          ≤ ∑ i : ι, ((DeGiorgi.CCampanatoHolder d α * C i) * ‖x - y‖ ^ α) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have hh := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (hbc i)
          (Real.rpow_nonneg (norm_nonneg _) _))).mpr (hbound i)
        simpa only [sq_abs] using hh
      _ = (Real.sqrt (∑ i, (DeGiorgi.CCampanatoHolder d α * C i) ^ 2) *
            ‖x - y‖ ^ α) ^ 2 := by
        simp only [mul_pow]
        rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ =>
          mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        rw [Finset.sum_mul]

omit [NeZero d] in
theorem exists_holder_representative_of_campanato_bounds
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι}
    {x₀ : EuclideanSpace ℝ (Fin d)} {R α : ℝ}
    (hR : 0 < R) (hα : 0 < α) (hα1 : α ≤ 1)
    (hcamp : ∀ i : ι, ∃ C : ℝ, DeGiorgi.HasCampanatoBound (fun x => w x i) x₀ R α C) :
    ∃ (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) (C : ℝ), 0 ≤ C ∧
      (v =ᵐ[volume.restrict (Metric.ball x₀ R)] w) ∧
      ∀ x ∈ Metric.ball x₀ (R / 2), ∀ y ∈ Metric.ball x₀ (R / 2),
        ‖v x - v y‖ ≤ C * ‖x - y‖ ^ α := by
  classical
  choose C hC using hcamp
  have hCnonneg : ∀ i, 0 ≤ C i := fun i => (hC i).nonneg hα hR
  obtain ⟨v, hvae, hvh⟩ :=
    exists_holder_representative_of_campanato_bound_constants hR hα hα1 C hCnonneg hC
  exact ⟨v, _, Real.sqrt_nonneg _, hvae, hvh⟩

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem exists_campanato_bound_of_weak_gradient_energy
    {Ω : Set E} {u : E → ℝ} (hu : DeGiorgi.MemW1pWitness 2 u Ω)
    {x₀ : E} {R α C : ℝ} (hball : Metric.ball x₀ R ⊆ Ω) (hC : 0 ≤ C)
    (henergy : ∀ b : DeGiorgi.CampanatoBall x₀ R,
      (∫ x in Metric.ball b.center b.radius, ‖hu.weakGrad x‖ ^ 2) ≤
        C * b.radius ^ (2 * α)) :
    ∃ Ccamp : ℝ, 0 ≤ Ccamp ∧ DeGiorgi.HasCampanatoBound u x₀ R α Ccamp := by
  obtain ⟨Ccamp, hCcamp, hcamp⟩ :=
    campanato_bound_of_scaled_gradient_energy (α := α) hu hball hC (by
      intro b
      have h := henergy b
      have heq : ((2 : ℕ) : ℝ) - 2 + 2 * α = 2 * α := by norm_num
      simpa only [heq] using h)
  exact ⟨Ccamp, hCcamp, hcamp⟩

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {ι : Type*} [Fintype ι]
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "F" => EuclideanSpace ℝ ι

theorem exists_holder_representative_of_component_campanato_bounds
    {w : V → F} {x₀ : V} {R α : ℝ}
    (hR : 0 < R) (hα : 0 < α) (hα1 : α ≤ 1)
    (hcamp : ∀ i : ι, ∃ C : ℝ, DeGiorgi.HasCampanatoBound (fun x => w x i) x₀ R α C) :
    ∃ (v : V → F) (C : ℝ), 0 ≤ C ∧
      (v =ᵐ[volume.restrict (Metric.ball x₀ R)] w) ∧
      ∀ x ∈ Metric.ball x₀ (R / 2), ∀ y ∈ Metric.ball x₀ (R / 2),
        ‖v x - v y‖ ≤ C * ‖x - y‖ ^ α := by
  exact exists_holder_representative_of_campanato_bounds hR hα hα1 hcamp

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end
