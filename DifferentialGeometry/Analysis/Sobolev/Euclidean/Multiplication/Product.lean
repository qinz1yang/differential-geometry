module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Multiplication.MultiplyQuantK
public import Mathlib.Topology.UniformSpace.Uniformizable

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem wkpNorm_mul_le_of_hasCompactSupport
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Ω : Set E} (hΩ : IsOpen Ω) :
    ∀ {u v : E → ℝ} {uMax vMax : ℝ},
      0 ≤ uMax → 0 ≤ vMax →
      ContDiff ℝ ∞ u → ContDiff ℝ ∞ v →
      HasCompactSupport u → HasCompactSupport v →
      (∀ x ∈ Ω, |u x| ≤ uMax) → (∀ x ∈ Ω, |v x| ≤ vMax) →
      iteratedWeakSobolevNorm 1 p (fun x => u x * v x) Ω ≤
        ENNReal.ofReal vMax * iteratedWeakSobolevNorm 1 p u Ω +
        ENNReal.ofReal uMax * iteratedWeakSobolevNorm 1 p v Ω := by
  classical
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  let _ : NeZero (1 : ℕ) := ⟨one_ne_zero⟩
  intro u v uMax vMax huMax hvMax hu hv hu_comp hv_comp hu_bound hv_bound
  have huv_comp : HasCompactSupport (fun x => u x * v x) := hu_comp.mul_right
  have hu_mem : DeGiorgi.MemW1p p u Ω := by
    refine ⟨(hu.continuous.memLp_of_hasCompactSupport hu_comp).restrict Ω, ?_⟩
    intro i
    refine ⟨fun x => fderiv ℝ u x (EuclideanSpace.single i 1), ?_, ?_⟩
    · exact (((hu.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hu_comp.fderiv_apply ℝ (EuclideanSpace.single i 1))).restrict Ω
    · exact DeGiorgi.HasWeakPartialDeriv.of_contDiff hΩ (hu.of_le (by simp))
  have hv_mem : DeGiorgi.MemW1p p v Ω := by
    refine ⟨(hv.continuous.memLp_of_hasCompactSupport hv_comp).restrict Ω, ?_⟩
    intro i
    refine ⟨fun x => fderiv ℝ v x (EuclideanSpace.single i 1), ?_, ?_⟩
    · exact (((hv.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hv_comp.fderiv_apply ℝ (EuclideanSpace.single i 1))).restrict Ω
    · exact DeGiorgi.HasWeakPartialDeriv.of_contDiff hΩ (hv.of_le (by simp))
  have huv_mem : DeGiorgi.MemW1p p (fun x => u x * v x) Ω := by
    refine ⟨(hu.continuous.mul hv.continuous).memLp_of_hasCompactSupport huv_comp |>.restrict Ω, ?_⟩
    intro i
    refine ⟨fun x => fderiv ℝ (fun x => u x * v x) x (EuclideanSpace.single i 1), ?_, ?_⟩
    · exact ((((hu.mul hv).continuous_fderiv (by simp)).clm_apply
        continuous_const).memLp_of_hasCompactSupport
        (huv_comp.fderiv_apply ℝ (EuclideanSpace.single i 1))).restrict Ω
    · exact DeGiorgi.HasWeakPartialDeriv.of_contDiff hΩ
        ((hu.mul hv).of_le (by simp))
  have hclass (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
      (hmem : DeGiorgi.MemW1p p f Ω) (i : Fin d) :
      chosenWeakPartialOrZero p i f Ω =ᵐ[volume.restrict Ω]
        (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) := by
    have hweak : DeGiorgi.HasWeakPartialDeriv i
        (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) f Ω :=
      DeGiorgi.HasWeakPartialDeriv.of_contDiff hΩ (hf.of_le (by simp))
    have hchosen : DeGiorgi.HasWeakPartialDeriv i
        (chosenWeakPartialOrZero p i f Ω) f Ω :=
      chosenWeakPartialOrZero_isWeakPartial_of_mem hmem i
    have hderiv_cont : Continuous
        (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) :=
      (hf.continuous_fderiv (by simp)).clm_apply continuous_const
    exact DeGiorgi.HasWeakPartialDeriv.ae_eq hΩ hchosen hweak
      ((chosenWeakPartialOrZero_memLp_of_mem hmem i).locallyIntegrable hp)
      ((hderiv_cont.memLp_of_hasCompactSupport
        (hfc.fderiv_apply ℝ (EuclideanSpace.single i 1))).restrict Ω |>.locallyIntegrable hp)
  have hderiv_eq (i : Fin d) : (fun x => fderiv ℝ (fun x => u x * v x) x
      (EuclideanSpace.single i 1)) =ᵐ[volume.restrict Ω]
      (fun x => v x * fderiv ℝ u x (EuclideanSpace.single i 1) +
        u x * fderiv ℝ v x (EuclideanSpace.single i 1)) := by
    filter_upwards with x
    rw [fderiv_fun_mul (hu.differentiable (by simp) x) (hv.differentiable (by simp) x)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hprincipal :
      eLpNorm (fun x => u x * v x) p (volume.restrict Ω) ≤
        ENNReal.ofReal vMax * eLpNorm u p (volume.restrict Ω) := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := u) (c := vMax)
      (hu.continuous.mul hv.continuous).aestronglyMeasurable ?_ p
    refine (ae_restrict_iff' hΩ.measurableSet).mpr ?_
    refine Eventually.of_forall fun x hx => ?_
    calc
      ‖u x * v x‖ = ‖v x‖ * ‖u x‖ := by rw [norm_mul, mul_comm]
      _ ≤ vMax * ‖u x‖ := mul_le_mul_of_nonneg_right (by
          simpa only [Real.norm_eq_abs] using hv_bound x hx) (norm_nonneg _)
  have hgrad (i : Fin d) :
      eLpNorm (chosenWeakPartialOrZero p i (fun x => u x * v x) Ω) p
          (volume.restrict Ω) ≤
        ENNReal.ofReal vMax *
            eLpNorm (chosenWeakPartialOrZero p i u Ω) p (volume.restrict Ω) +
          ENNReal.ofReal uMax *
            eLpNorm (chosenWeakPartialOrZero p i v Ω) p (volume.restrict Ω) := by
    rw [eLpNorm_congr_ae (hclass (fun x => u x * v x) (hu.mul hv) huv_comp
      huv_mem i)]
    rw [eLpNorm_congr_ae (hclass u hu hu_comp hu_mem i)]
    rw [eLpNorm_congr_ae (hclass v hv hv_comp hv_mem i)]
    rw [eLpNorm_congr_ae (hderiv_eq i)]
    have htri := eLpNorm_add_le (μ := volume.restrict Ω) (p := p)
      (f := fun x => v x * fderiv ℝ u x (EuclideanSpace.single i 1))
      (g := fun x => u x * fderiv ℝ v x (EuclideanSpace.single i 1)) hp
    refine htri.trans ?_
    have h1 : eLpNorm (fun x => v x * fderiv ℝ u x (EuclideanSpace.single i 1)) p
        (volume.restrict Ω) ≤ ENNReal.ofReal vMax *
          eLpNorm (fun x => fderiv ℝ u x (EuclideanSpace.single i 1)) p
            (volume.restrict Ω) := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        ((hv.continuous.mul ((hu.continuous_fderiv (by simp)).clm_apply
          continuous_const)).aestronglyMeasurable) ?_ p
      refine (ae_restrict_iff' hΩ.measurableSet).mpr ?_
      refine Eventually.of_forall fun x hx => ?_
      calc
        ‖v x * fderiv ℝ u x (EuclideanSpace.single i 1)‖ =
            ‖v x‖ * ‖fderiv ℝ u x (EuclideanSpace.single i 1)‖ := norm_mul _ _
        _ ≤ vMax * ‖fderiv ℝ u x (EuclideanSpace.single i 1)‖ :=
          mul_le_mul_of_nonneg_right (by
            simpa only [Real.norm_eq_abs] using hv_bound x hx) (norm_nonneg _)
    have h2 : eLpNorm (fun x => u x * fderiv ℝ v x (EuclideanSpace.single i 1)) p
        (volume.restrict Ω) ≤ ENNReal.ofReal uMax *
          eLpNorm (fun x => fderiv ℝ v x (EuclideanSpace.single i 1)) p
            (volume.restrict Ω) := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        ((hu.continuous.mul ((hv.continuous_fderiv (by simp)).clm_apply
          continuous_const)).aestronglyMeasurable) ?_ p
      refine (ae_restrict_iff' hΩ.measurableSet).mpr ?_
      refine Eventually.of_forall fun x hx => ?_
      calc
        ‖u x * fderiv ℝ v x (EuclideanSpace.single i 1)‖ =
            ‖u x‖ * ‖fderiv ℝ v x (EuclideanSpace.single i 1)‖ := norm_mul _ _
        _ ≤ uMax * ‖fderiv ℝ v x (EuclideanSpace.single i 1)‖ :=
          mul_le_mul_of_nonneg_right (by
            simpa only [Real.norm_eq_abs] using hu_bound x hx) (norm_nonneg _)
    exact add_le_add h1 h2
  rw [wkpNorm_succ_eq_eLpNorm_add_sum_partial (d := d) (k := 0) p Ω
      (fun x => u x * v x),
    wkpNorm_succ_eq_eLpNorm_add_sum_partial (d := d) (k := 0) p Ω u,
    wkpNorm_succ_eq_eLpNorm_add_sum_partial (d := d) (k := 0) p Ω v]
  simp only [wkpNorm_zero]
  have hsum :
      (∑ i : Fin d, eLpNorm (chosenWeakPartialOrZero p i (fun x => u x * v x) Ω) p
        (volume.restrict Ω)) ≤
      ∑ i : Fin d,
        (ENNReal.ofReal vMax * eLpNorm (chosenWeakPartialOrZero p i u Ω) p
            (volume.restrict Ω) +
          ENNReal.ofReal uMax * eLpNorm (chosenWeakPartialOrZero p i v Ω) p
            (volume.restrict Ω)) :=
    Finset.sum_le_sum fun i _ => hgrad i
  refine (add_le_add hprincipal hsum).trans ?_
  simp only [Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have h :
      ENNReal.ofReal vMax * eLpNorm u p (volume.restrict Ω) +
          (ENNReal.ofReal vMax *
              ∑ i, eLpNorm (chosenWeakPartialOrZero p i u Ω) p (volume.restrict Ω) +
            ENNReal.ofReal uMax *
              ∑ i, eLpNorm (chosenWeakPartialOrZero p i v Ω) p (volume.restrict Ω)) ≤
        (ENNReal.ofReal vMax * eLpNorm u p (volume.restrict Ω) +
            ENNReal.ofReal vMax *
              ∑ i, eLpNorm (chosenWeakPartialOrZero p i u Ω) p (volume.restrict Ω)) +
          (ENNReal.ofReal uMax * eLpNorm v p (volume.restrict Ω) +
            ENNReal.ofReal uMax *
              ∑ i, eLpNorm (chosenWeakPartialOrZero p i v Ω) p (volume.restrict Ω)) := by
    rw [add_assoc]
    have h' : ENNReal.ofReal uMax *
          ∑ i, eLpNorm (chosenWeakPartialOrZero p i v Ω) p (volume.restrict Ω) ≤
        ENNReal.ofReal uMax * eLpNorm v p (volume.restrict Ω) +
          ENNReal.ofReal uMax *
            ∑ i, eLpNorm (chosenWeakPartialOrZero p i v Ω) p (volume.restrict Ω) :=
      calc
        ENNReal.ofReal uMax *
            ∑ i, eLpNorm (chosenWeakPartialOrZero p i v Ω) p (volume.restrict Ω) =
            0 + ENNReal.ofReal uMax *
              ∑ i, eLpNorm (chosenWeakPartialOrZero p i v Ω) p (volume.restrict Ω) := by
          rw [zero_add]
        _ ≤ ENNReal.ofReal uMax * eLpNorm v p (volume.restrict Ω) +
              ENNReal.ofReal uMax *
                ∑ i, eLpNorm (chosenWeakPartialOrZero p i v Ω) p (volume.restrict Ω) :=
          add_le_add_left (show (0 : ℝ≥0∞) ≤
            ENNReal.ofReal uMax * eLpNorm v p (volume.restrict Ω) from zero_le) _
    exact add_le_add_right
      (add_le_add_right h'
        (ENNReal.ofReal vMax *
          ∑ i, eLpNorm (chosenWeakPartialOrZero p i u Ω) p (volume.restrict Ω)))
      (ENNReal.ofReal vMax * eLpNorm u p (volume.restrict Ω))
  simpa only [mul_add] using h

theorem wkpNorm_mul_le_zero
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Ω K : Set E} (hΩ : IsOpen Ω) (hK : IsCompact K) (_hKΩ : K ⊆ Ω) :
    ∀ {u v : E → ℝ} {uMax vMax : ℝ},
      0 ≤ uMax → 0 ≤ vMax →
      ContDiff ℝ ∞ u → ContDiff ℝ ∞ v →
      (∀ x ∈ Ω, |u x| ≤ uMax) → (∀ x ∈ Ω, |v x| ≤ vMax) →
      tsupport u ⊆ K → tsupport v ⊆ K →
      iteratedWeakSobolevNorm 1 p (fun x => u x * v x) Ω ≤
        ENNReal.ofReal vMax * iteratedWeakSobolevNorm 1 p u Ω +
        ENNReal.ofReal uMax * iteratedWeakSobolevNorm 1 p v Ω := by
  intro u v uMax vMax huMax hvMax hu hv hu_bound hv_bound huK hvK
  exact wkpNorm_mul_le_of_hasCompactSupport (d := d) (p := p) hp hΩ
    huMax hvMax hu hv
    (HasCompactSupport.of_support_subset_isCompact hK
      ((subset_tsupport u).trans huK))
    (HasCompactSupport.of_support_subset_isCompact hK
      ((subset_tsupport v).trans hvK))
    hu_bound hv_bound

theorem wkpNorm_mul_le
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {Ω K : Set E} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ {u v : E → ℝ} {uMax vMax : ℝ},
        0 ≤ uMax → 0 ≤ vMax →
        ContDiff ℝ ∞ u → ContDiff ℝ ∞ v →
        (∀ x ∈ Ω, |u x| ≤ uMax) → (∀ x ∈ Ω, |v x| ≤ vMax) →
        tsupport u ⊆ K → tsupport v ⊆ K →
        iteratedWeakSobolevNorm 1 p (fun x => u x * v x) Ω ≤
          ENNReal.ofReal vMax * iteratedWeakSobolevNorm 1 p u Ω +
          ENNReal.ofReal uMax * iteratedWeakSobolevNorm 1 p v Ω +
          ENNReal.ofReal (B * uMax * vMax) := by
  let _ := hp_top
  refine ⟨0, le_rfl, ?_⟩
  intro u v uMax vMax huMax hvMax hu hv hu_bound hv_bound huK hvK
  simpa only [zero_mul, ENNReal.ofReal_zero, add_zero] using
    wkpNorm_mul_le_zero (d := d) (p := p) hp hΩ hK hKΩ
      huMax hvMax hu hv hu_bound hv_bound huK hvK

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end
