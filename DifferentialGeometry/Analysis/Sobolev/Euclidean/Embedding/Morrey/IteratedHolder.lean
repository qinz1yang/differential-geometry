module

public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Morrey.Basic
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Morrey.HigherOrder
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Multiplication.MultiplyQuantK

public section

noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal NNReal ContDiff

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Euclidean

open DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Morrey

variable {d : ℕ} [NeZero d]

local notation "EuclN" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
private lemma eucl_norm_le_sum (v : EuclN) :
    ‖v‖ ≤ ∑ i : Fin d, ‖v i‖ := by
  classical
  have hv : v = ∑ i : Fin d, EuclideanSpace.single i (v i) := by
    ext j
    simp [Finset.sum_apply]
  conv_lhs => rw [hv]
  refine (norm_sum_le _ _).trans ?_
  exact Finset.sum_le_sum fun i _ => by simp

omit [NeZero d] in
private theorem chosen_cont_ae
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set EuclN} (hΩ : IsOpen Ω)
    {u : EuclN → ℝ} (huC1 : ContDiff ℝ 1 u)
    (huW1 : DeGiorgi.MemW1p p u Ω) (i : Fin d) :
    chosenWeakPartialOrZero p i u Ω =ᵐ[volume.restrict Ω]
      fun x => (fderiv ℝ u x) (EuclideanSpace.single i 1) := by
  have hchosen : DeGiorgi.HasWeakPartialDeriv i
      (chosenWeakPartialOrZero p i u Ω) u Ω :=
    chosenWeakPartialOrZero_isWeakPartial_of_mem huW1 i
  have hclass : DeGiorgi.HasWeakPartialDeriv i
      (fun x => (fderiv ℝ u x) (EuclideanSpace.single i 1)) u Ω :=
    DeGiorgi.HasWeakPartialDeriv.of_contDiff hΩ huC1
  have hchosen_local : LocallyIntegrable (chosenWeakPartialOrZero p i u Ω)
      (volume.restrict Ω) :=
    (chosenWeakPartialOrZero_memLp_of_mem huW1 i).locallyIntegrable hp
  have hclass_local : LocallyIntegrable
      (fun x => (fderiv ℝ u x) (EuclideanSpace.single i 1))
      (volume.restrict Ω) := by
    have hc : Continuous
        (fun x => (fderiv ℝ u x) (EuclideanSpace.single i 1)) :=
      (huC1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact hc.locallyIntegrable.mono_measure Measure.restrict_le_self
  exact DeGiorgi.HasWeakPartialDeriv.ae_eq hΩ hchosen hclass
    hchosen_local hclass_local

omit [NeZero d] in
private theorem weakGrad_real_le
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set EuclN}
    {v : EuclN → ℝ} (hv : MemWkp 1 p v Ω) :
    let hw := (MemWkp.one_iff_memW1p.mp hv).someWitness
    (eLpNorm (fun x => ‖hw.weakGrad x‖) p (volume.restrict Ω)).toReal ≤
      ∑ _i : Fin d, (iteratedWeakSobolevNorm 1 p v Ω).toReal := by
  classical
  dsimp only
  let hW1 : DeGiorgi.MemW1p p v Ω := MemWkp.one_iff_memW1p.mp hv
  let hw := hW1.someWitness
  let G : ℝ≥0∞ := eLpNorm (fun x => ‖hw.weakGrad x‖) p
    (volume.restrict Ω)
  have hcomp : ∀ i : Fin d,
      (fun x => hw.weakGrad x i) = chosenWeakPartialOrZero p i v Ω := by
    intro i
    funext x
    unfold chosenWeakPartialOrZero
    simp only [dite_eq_left hW1]
    rfl
  have hmono : G ≤ eLpNorm (fun x => ∑ i : Fin d, ‖hw.weakGrad x i‖) p
      (volume.restrict Ω) := by
    refine eLpNorm_mono hw.weakGrad_memLp.aestronglyMeasurable.norm ?_
    intro x
    rw [Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)]
    exact eucl_norm_le_sum (d := d) (hw.weakGrad x)
  have hsum : eLpNorm (fun x => ∑ i : Fin d, ‖hw.weakGrad x i‖) p
      (volume.restrict Ω) ≤
      ∑ i : Fin d, eLpNorm (fun x => ‖hw.weakGrad x i‖) p
        (volume.restrict Ω) := by
    have heq : (fun x => ∑ i : Fin d, ‖hw.weakGrad x i‖) =
        ∑ i : Fin d, (fun x => ‖hw.weakGrad x i‖) := by
      ext x
      simp [Finset.sum_apply]
    rw [heq]
    exact eLpNorm_sum_le hp
  have hterm : ∀ i : Fin d,
      eLpNorm (fun x => ‖hw.weakGrad x i‖) p (volume.restrict Ω) ≤
        iteratedWeakSobolevNorm 1 p v Ω := by
    intro i
    rw [eLpNorm_norm _ (hw.weakGrad_component_memLp i).aestronglyMeasurable, hcomp i]
    simpa only [iterWeakPartial_succ, iterWeakPartial_zero] using
      (eLpNorm_iterWeakPartial_le_wkpNorm (d := d) p v Ω 1 le_rfl
        (fun _ : Fin 1 => i))
  have hG : G ≤ ∑ _i : Fin d, iteratedWeakSobolevNorm 1 p v Ω :=
    hmono.trans (hsum.trans (Finset.sum_le_sum fun i _ => hterm i))
  have hfinite : iteratedWeakSobolevNorm 1 p v Ω ≠ ⊤ :=
    (wkpNorm_lt_top_of_memWkp hv).ne
  have hsum_finite : (∑ _i : Fin d, iteratedWeakSobolevNorm 1 p v Ω) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ => hfinite
  have hreal := ENNReal.toReal_mono hsum_finite hG
  rw [ENNReal.toReal_sum (fun i _ => hfinite)] at hreal
  exact hreal

omit [NeZero d] in
private theorem iterWeakPartial_mem_one
    {p : ℝ≥0∞} {Ω : Set EuclN} {m : ℕ} {u : EuclN → ℝ}
    (hu : MemWkp (m + 1) p u Ω) (β : Fin m → Fin d) :
    MemWkp 1 p (iterWeakPartial p m β u Ω) Ω := by
  induction m generalizing u with
  | zero => simpa only [iterWeakPartial_zero] using hu
  | succ m ih =>
      rw [iterWeakPartial_succ]
      exact ih (hu.chosenWeakPartial_mem (β 0)) (fun i => β i.succ)

omit [NeZero d] in
private theorem iterWeakPartial_norm_le
    {p : ℝ≥0∞} {Ω : Set EuclN} (u : EuclN → ℝ) (m : ℕ) (β : Fin m → Fin d) :
    iteratedWeakSobolevNorm 1 p (iterWeakPartial p m β u Ω) Ω ≤
      iteratedWeakSobolevNorm (m + 1) p u Ω := by
  induction m generalizing u with
  | zero =>
      rw [iterWeakPartial_zero]
  | succ m ih =>
      rw [iterWeakPartial_succ]
      exact (ih (chosenWeakPartialOrZero p (β 0) u Ω) (fun i => β i.succ)).trans
        (wkpNorm_chosenWeakPartial_le_wkpNorm_succ (m + 1) u (β 0))

omit [NeZero d] in
private theorem iterWeakPartial_classical_ae
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set EuclN} (hΩ : IsOpen Ω)
    {m : ℕ} {v : EuclN → ℝ} (hv : MemWkp (m + 1) p v Ω)
    (hvC : ContDiff ℝ m v) (β : Fin m → Fin d) :
    iterWeakPartial p m β v Ω =ᵐ[volume.restrict Ω]
      iterClassicalPartial m β v := by
  induction m generalizing v with
  | zero => simpa only [iterWeakPartial_zero, iterClassicalPartial_zero] using
      (Filter.EventuallyEq.rfl : v =ᵐ[volume.restrict Ω] v)
  | succ m ih =>
      rw [iterWeakPartial_succ, iterClassicalPartial_succ]
      let i : Fin d := β 0
      let c : EuclN → ℝ := fun x => (fderiv ℝ v x) (EuclideanSpace.single i 1)
      have hvC1 : ContDiff ℝ 1 v :=
        hvC.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m))
      have h1 : chosenWeakPartialOrZero p i v Ω =ᵐ[volume.restrict Ω] c :=
        chosen_cont_ae hp hΩ hvC1 hv.memW1p i
      have h2 : iterWeakPartial p m (fun j => β j.succ)
            (chosenWeakPartialOrZero p i v Ω) Ω =ᵐ[volume.restrict Ω]
          iterWeakPartial p m (fun j => β j.succ) c Ω :=
        iterWeakPartial_ae_congr hp hΩ m (fun j => β j.succ) h1
      have hc_mem : MemWkp (m + 1) p c Ω :=
        (MemWkp_congr_ae hp hΩ h1).mp (hv.chosenWeakPartial_mem i)
      have hcC : ContDiff ℝ m c :=
        (hvC.fderiv_right (m := m) (by exact_mod_cast Nat.lt_succ_self m)).clm_apply
          contDiff_const
      exact h2.trans (ih hc_mem hcC (fun j => β j.succ))

omit [NeZero d] in
private theorem contDiff_iterClassicalPartial_zero
    {v : EuclN → ℝ} (n : ℕ) (hv : ContDiff ℝ n v) (β : Fin n → Fin d) :
    ContDiff ℝ 0 (iterClassicalPartial n β v) := by
  induction n generalizing v with
  | zero => simpa using hv
  | succ n ih =>
      rw [iterClassicalPartial_succ]
      have hv' : ContDiff ℝ n
          (fun x => (fderiv ℝ v x) (EuclideanSpace.single (β 0) 1)) :=
        (hv.fderiv_right (m := n) (by exact_mod_cast le_rfl)).clm_apply contDiff_const
      exact ih hv' (fun i => β i.succ)

theorem exists_contDiff_representative_iteratedFDeriv_holder
    {p : ℝ} (hp : (d : ℝ) < p) {x₀ : EuclN} {R : ℝ} (hR : 0 < R)
    (m : ℕ) {u : EuclN → ℝ}
    (hu : MemWkp (m + 1) (ENNReal.ofReal p) u (Metric.ball x₀ R)) :
    ∃ v : EuclN → ℝ,
      ContDiff ℝ m v ∧
      u =ᵐ[volume.restrict (Metric.ball x₀ (R / 4))] v ∧
      ∀ β : Fin m → Fin d, ∃ C : ℝ, 0 ≤ C ∧
        ∀ x ∈ Metric.ball x₀ (R / 16),
          ∀ y ∈ Metric.ball x₀ (R / 16),
          ‖iterClassicalPartial m β v x -
              iterClassicalPartial m β v y‖ ≤
            C * (dist x y) ^ (1 - (d : ℝ) / p) *
              (iteratedWeakSobolevNorm (m + 1) (ENNReal.ofReal p) u
                (Metric.ball x₀ R)).toReal := by
  classical
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hp_pos : 0 < p := lt_trans hd_pos hp
  have hp_one_real : (1 : ℝ) ≤ p := by
    have hd_one : (1 : ℝ) ≤ d := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
    linarith only [hd_one, hp]
  have hp_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
    exact ENNReal.ofReal_le_ofReal hp_one_real
  obtain ⟨v, hvC, huv⟩ :=
    morrey_iteratedFDeriv_representative (d := d) hp hR m hu
  refine ⟨v, hvC, huv, ?_⟩
  let Ω : Set EuclN := Metric.ball x₀ R
  let Ω₄ : Set EuclN := Metric.ball x₀ (R / 4)
  let Ω₁₆ : Set EuclN := Metric.ball x₀ ((R / 4) / 4)
  have hR₄ : 0 < R / 4 := div_pos hR (by norm_num)
  have hΩ₄Ω : Ω₄ ⊆ Ω := by
    intro z hz
    change dist z x₀ < R / 4 at hz
    change dist z x₀ < R
    linarith only [hz, hR]
  have hΩ₁₆Ω₄ : Ω₁₆ ⊆ Ω₄ := by
    intro z hz
    change dist z x₀ < (R / 4) / 4 at hz
    change dist z x₀ < R / 4
    linarith only [hz, hR₄]
  have hu₄ : MemWkp (m + 1) (ENNReal.ofReal p) u Ω₄ :=
    hu.mono_set hp_one Metric.isOpen_ball hΩ₄Ω
  have hv₄ : MemWkp (m + 1) (ENNReal.ofReal p) v Ω₄ :=
    (MemWkp_congr_ae hp_one Metric.isOpen_ball huv).mp hu₄
  intro β
  let wm : EuclN → ℝ :=
    iterWeakPartial (ENNReal.ofReal p) m β u Ω₄
  have hwmW : MemWkp 1 (ENNReal.ofReal p) wm Ω₄ :=
    iterWeakPartial_mem_one hu₄ β
  let hwm : DeGiorgi.MemW1pWitness (ENNReal.ofReal p) wm Ω₄ :=
    (MemWkp.one_iff_memW1p.mp hwmW).someWitness
  obtain ⟨w, C₀, hw_cont, hC₀, hw_ae, hw_holder⟩ :=
    morrey_holder_representative (d := d) hp hR₄ hwm
  have hweak_congr : wm =ᵐ[volume.restrict Ω₄]
      iterWeakPartial (ENNReal.ofReal p) m β v Ω₄ :=
    iterWeakPartial_ae_congr hp_one Metric.isOpen_ball m β huv
  have hweak_class :
      iterWeakPartial (ENNReal.ofReal p) m β v Ω₄ =ᵐ[volume.restrict Ω₄]
        iterClassicalPartial m β v :=
    iterWeakPartial_classical_ae hp_one Metric.isOpen_ball hv₄ hvC β
  have hae : w =ᵐ[volume.restrict Ω₁₆]
      iterClassicalPartial m β v := by
    have htail := ae_restrict_of_ae_restrict_of_subset
      (μ := volume) hΩ₁₆Ω₄ (hweak_congr.trans hweak_class)
    exact Filter.EventuallyEq.trans hw_ae htail
  have hclass_cont : Continuous (iterClassicalPartial m β v) :=
    (contDiff_iterClassicalPartial_zero (d := d) m hvC β).continuous
  have heqOn : Set.EqOn w (iterClassicalPartial m β v) Ω₁₆ :=
    MeasureTheory.Measure.eqOn_of_ae_eq hae hw_cont.continuousOn
      hclass_cont.continuousOn (by
        rw [Metric.isOpen_ball.interior_eq]
        exact subset_closure)
  have hG :
      (eLpNorm (fun x => ‖hwm.weakGrad x‖) (ENNReal.ofReal p)
        (volume.restrict Ω₄)).toReal ≤
        ∑ _i : Fin d, (iteratedWeakSobolevNorm 1 (ENNReal.ofReal p) wm Ω₄).toReal :=
    weakGrad_real_le hp_one hwmW
  have hwm_norm : iteratedWeakSobolevNorm 1 (ENNReal.ofReal p) wm Ω₄ ≤
      iteratedWeakSobolevNorm (m + 1) (ENNReal.ofReal p) u Ω :=
    (iterWeakPartial_norm_le u m β).trans
      (wkpNorm_mono_set hp_one Metric.isOpen_ball hΩ₄Ω hu)
  have htotal_finite :
      iteratedWeakSobolevNorm (m + 1) (ENNReal.ofReal p) u Ω ≠ ⊤ :=
    (wkpNorm_lt_top_of_memWkp hu).ne
  have hweak_real :
      (iteratedWeakSobolevNorm 1 (ENNReal.ofReal p) wm Ω₄).toReal ≤
        (iteratedWeakSobolevNorm (m + 1) (ENNReal.ofReal p) u Ω).toReal :=
    ENNReal.toReal_mono htotal_finite hwm_norm
  let D : ℝ := ∑ _i : Fin d, (1 : ℝ)
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => zero_le_one
  have hG_total :
      (eLpNorm (fun x => ‖hwm.weakGrad x‖) (ENNReal.ofReal p)
        (volume.restrict Ω₄)).toReal ≤
        D * (iteratedWeakSobolevNorm (m + 1) (ENNReal.ofReal p) u Ω).toReal := by
    refine hG.trans ?_
    calc
      ∑ _i : Fin d, (iteratedWeakSobolevNorm 1 (ENNReal.ofReal p) wm Ω₄).toReal ≤
      ∑ _i : Fin d, (iteratedWeakSobolevNorm (m + 1) (ENNReal.ofReal p) u Ω).toReal :=
        Finset.sum_le_sum fun i _ => hweak_real
      _ = D * (iteratedWeakSobolevNorm (m + 1) (ENNReal.ofReal p) u Ω).toReal := by
        dsimp [D]
        rw [Finset.sum_mul]
        simp only [one_mul]
  refine ⟨C₀ * D, mul_nonneg hC₀ hD, ?_⟩
  intro x hx y hy
  have hR16 : R / 16 = (R / 4) / 4 := by ring
  have hx' : x ∈ Metric.ball x₀ ((R / 4) / 4) := by
    simpa only [hR16] using hx
  have hy' : y ∈ Metric.ball x₀ ((R / 4) / 4) := by
    simpa only [hR16] using hy
  have hholder := hw_holder x hx' y hy'
  calc
    ‖iterClassicalPartial m β v x - iterClassicalPartial m β v y‖ = ‖w x - w y‖ := by
      rw [← heqOn hx', ← heqOn hy']
    _ ≤ C₀ * (dist x y) ^ (1 - (d : ℝ) / p) *
        (eLpNorm (fun z => ‖hwm.weakGrad z‖) (ENNReal.ofReal p)
          (volume.restrict Ω₄)).toReal := hholder
    _ ≤ C₀ * (dist x y) ^ (1 - (d : ℝ) / p) *
        (D * (iteratedWeakSobolevNorm (m + 1) (ENNReal.ofReal p) u Ω).toReal) := by
      exact mul_le_mul_of_nonneg_left hG_total
        (mul_nonneg hC₀ (Real.rpow_nonneg (dist_nonneg : 0 ≤ dist x y)
          (1 - (d : ℝ) / p)))
    _ = (C₀ * D) * (dist x y) ^ (1 - (d : ℝ) / p) *
        (iteratedWeakSobolevNorm (m + 1) (ENNReal.ofReal p) u Ω).toReal := by ring

end Euclidean
end Sobolev
end Analysis
end DifferentialGeometry

end
