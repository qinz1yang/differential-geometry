module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import DifferentialGeometry.Analysis.Integration.Measure.ComplexNullLines

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter
open scoped ComplexConjugate Topology

namespace DifferentialGeometry.Analysis

theorem setIntegral_closedBall_eq_add_setIntegral_ball_inter_upper_comp_conj
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E) (p : ℝ) (r : ℝ)
    (hf : IntegrableOn f (Metric.closedBall (p : ℂ) r)) :
    ∫ z in Metric.closedBall (p : ℂ) r, f z =
      (∫ z in Metric.ball (p : ℂ) r ∩ {z : ℂ | 0 < z.im}, f z) +
        ∫ z in Metric.ball (p : ℂ) r ∩ {z : ℂ | 0 < z.im}, f (conj z) := by
  let K : Set ℂ := Metric.closedBall (p : ℂ) r
  let S : Set ℂ := Metric.ball (p : ℂ) r ∩ {z : ℂ | 0 < z.im}
  let T : Set ℂ := Metric.ball (p : ℂ) r ∩ {z : ℂ | z.im < 0}
  have hS : MeasurableSet S :=
    (Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)).measurableSet
  have hT : MeasurableSet T :=
    (Metric.isOpen_ball.inter (isOpen_lt Complex.continuous_im continuous_const)).measurableSet
  have hSK : S ⊆ K := inter_subset_left.trans Metric.ball_subset_closedBall
  have hTK : T ⊆ K := inter_subset_left.trans Metric.ball_subset_closedBall
  have hpc : conj (p : ℂ) = (p : ℂ) := by simp
  have hconjdist (z : ℂ) : dist (conj z) (p : ℂ) = dist z (p : ℂ) := by
    calc
      dist (conj z) (p : ℂ) = dist (conj z) (conj (p : ℂ)) := by rw [hpc]
      _ = dist z (p : ℂ) := Complex.dist_conj_conj z (p : ℂ)
  have hpre : (conj : ℂ → ℂ) ⁻¹' T = S := by
    ext z
    simp only [T, S, mem_preimage, mem_inter_iff, Metric.mem_ball, mem_ofPred_eq,
      hconjdist, Complex.conj_im, neg_lt_zero]
  have hnosphere : ∀ᵐ z : ℂ ∂volume, z ∉ Metric.sphere (p : ℂ) r := by
    rw [ae_iff]
    have hset : {z : ℂ | ¬ z ∉ Metric.sphere (p : ℂ) r} = Metric.sphere (p : ℂ) r := by
      ext z
      simp
    rw [hset]
    exact Measure.addHaar_sphere volume (p : ℂ) r
  have hcover : K =ᵐ[volume] S ∪ T := by
    filter_upwards [hnosphere, ae_complex_im_ne 0] with z hz hzi
    apply propext
    change dist z (p : ℂ) ≤ r ↔
      (dist z (p : ℂ) < r ∧ 0 < z.im) ∨ (dist z (p : ℂ) < r ∧ z.im < 0)
    constructor
    · intro hk
      have hb : dist z (p : ℂ) < r := lt_of_le_of_ne hk hz
      rcases lt_or_gt_of_ne hzi with hm | hp
      · exact Or.inr ⟨hb, hm⟩
      · exact Or.inl ⟨hb, hp⟩
    · rintro (⟨hb, _⟩ | ⟨hb, _⟩) <;> exact le_of_lt hb
  have hdisj : Disjoint S T := by
    apply Set.disjoint_left.mpr
    intro z hz ht
    have hp : 0 < z.im := hz.2
    have hm : z.im < 0 := ht.2
    exact lt_asymm hp hm
  have hQS : IntegrableOn f S := hf.mono_set hSK
  have hQT : IntegrableOn f T := hf.mono_set hTK
  have hsplit : (∫ z in K, f z) = (∫ z in S, f z) + ∫ z in T, f z := by
    calc
      _ = ∫ z in S ∪ T, f z := setIntegral_congr_set hcover
      _ = (∫ z in S, f z) + ∫ z in T, f z :=
        setIntegral_union hdisj hT hQS hQT
  have hchange := Complex.conjLIE.measurePreserving.setIntegral_preimage_emb
    Complex.conjLIE.toMeasurableEquiv.measurableEmbedding f T
  change (∫ z in (conj : ℂ → ℂ) ⁻¹' T, f (conj z)) = ∫ z in T, f z at hchange
  rw [hpre] at hchange
  rw [hsplit, ← hchange]

theorem integral_closedBall_eq_two_mul_integral_upperHalf_of_conj_invariant
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E}
    (hf : IntegrableOn f (Metric.closedBall (0 : ℂ) 1))
    (hsym : ∀ᵐ z ∂volume.restrict (Metric.closedBall (0 : ℂ) 1), f (conj z) = f z) :
    ∫ z in Metric.closedBall (0 : ℂ) 1, f z =
      (2 : ℝ) • ∫ z in Metric.closedBall (0 : ℂ) 1 ∩ {z : ℂ | 0 < z.im}, f z := by
  let U : Set ℂ := Metric.ball (0 : ℂ) 1 ∩ {z : ℂ | 0 < z.im}
  let V : Set ℂ := Metric.closedBall (0 : ℂ) 1 ∩ {z : ℂ | 0 < z.im}
  have hUmeas : MeasurableSet U :=
    (Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)).measurableSet
  have hUV : U ⊆ V := fun z hz =>
    ⟨Metric.ball_subset_closedBall hz.1, hz.2⟩
  have hsymU : ∀ᵐ z ∂volume.restrict U, f (conj z) = f z :=
    ae_restrict_of_ae_restrict_of_subset
      (fun z hz => Metric.ball_subset_closedBall hz.1) hsym
  have hcomp : (∫ z in U, f (conj z)) = ∫ z in U, f z := by
    apply setIntegral_congr_ae hUmeas
    exact (ae_restrict_iff' hUmeas).mp hsymU
  have hsphere : volume (Metric.sphere (0 : ℂ) 1) = 0 :=
    Measure.addHaar_sphere volume (0 : ℂ) 1
  have hdiff : volume (V \ U) = 0 := by
    apply measure_mono_null _ hsphere
    intro z hz
    have hzK : dist z (0 : ℂ) ≤ 1 := by
      simpa only [V, Set.mem_sdiff, mem_inter_iff, Metric.mem_closedBall] using hz.1.1
    have hznot : ¬ dist z (0 : ℂ) < 1 := by
      intro hlt
      exact hz.2 ⟨hlt, hz.1.2⟩
    have hdist : dist z (0 : ℂ) = 1 := le_antisymm hzK (le_of_not_gt hznot)
    simp only [Metric.mem_sphere, hdist]
  have hae : V =ᵐ[volume] U := by
    rw [ae_eq_set]
    exact ⟨hdiff, by rw [Set.sdiff_eq_empty.mpr hUV, measure_empty]⟩
  have hUVint : (∫ z in U, f z) = ∫ z in V, f z :=
    (setIntegral_congr_set hae).symm
  have hdecomp := setIntegral_closedBall_eq_add_setIntegral_ball_inter_upper_comp_conj
    f 0 1 hf
  change (∫ z in Metric.closedBall (0 : ℂ) 1, f z) =
    (∫ z in U, f z) + ∫ z in U, f (conj z) at hdecomp
  calc
    ∫ z in Metric.closedBall (0 : ℂ) 1, f z = (∫ z in U, f z) + ∫ z in U, f (conj z) :=
      hdecomp
    _ = (∫ z in U, f z) + ∫ z in U, f z := by rw [hcomp]
    _ = (∫ z in V, f z) + ∫ z in V, f z := by rw [hUVint]
    _ = (2 : ℝ) • ∫ z in Metric.closedBall (0 : ℂ) 1 ∩ {z : ℂ | 0 < z.im}, f z := by
      rw [show V = Metric.closedBall (0 : ℂ) 1 ∩ {z : ℂ | 0 < z.im} from rfl]
      module

end DifferentialGeometry.Analysis
