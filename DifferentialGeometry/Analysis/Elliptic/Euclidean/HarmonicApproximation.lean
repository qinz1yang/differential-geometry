/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.Elliptic.Euclidean.Harmonic.Decay
public import DifferentialGeometry.Analysis.Elliptic.Regularity.GradientDecayTransfer
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Rellich.UnitBall
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.WeakLimit
public import DifferentialGeometry.External.DeGiorgi.PositivePart
public import DifferentialGeometry.External.DeGiorgi.SobolevPoincare

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter Topology InnerProductSpace
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Elliptic.Euclidean

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem lintegral_enorm_sq_eq_eLpNorm_sq {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {μ : Measure α} {g : α → F} (hg : AEStronglyMeasurable g μ) :
    ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ = eLpNorm g 2 μ ^ 2 := by
  rw [show eLpNorm g 2 μ = (∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) from by
    simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] using
      eLpNorm_nnreal_eq_lintegral (p := 2) two_ne_zero hg,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private theorem exists_harmonicOnNhd_ae_eq_of_forall_radius (w : E → ℝ)
    (hw : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ v : E → ℝ,
      HarmonicOnNhd v (ball (0 : E) (1 - ε)) ∧
        ∀ᵐ x ∂(volume.restrict (ball (0 : E) (1 - 2 * ε))), v x = w x) :
    ∃ u : E → ℝ, HarmonicOnNhd u (ball (0 : E) 1) ∧
      ∀ᵐ x ∂(volume.restrict (ball (0 : E) 1)), u x = w x := by
  have hw' : ∀ ε : ℝ, ∃ v : E → ℝ, 0 < ε → ε < 1 / 2 →
      HarmonicOnNhd v (ball (0 : E) (1 - ε)) ∧
        ∀ᵐ x ∂(volume.restrict (ball (0 : E) (1 - 2 * ε))), v x = w x := by
    intro ε
    by_cases h : 0 < ε ∧ ε < 1 / 2
    · obtain ⟨v, hv⟩ := hw ε h.1 h.2
      exact ⟨v, fun _ _ => hv⟩
    · exact ⟨w, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose v hv using hw'
  have compat : ∀ ε ε' : ℝ, 0 < ε → ε < 1 / 2 → 0 < ε' → ε' < 1 / 2 →
      ∀ x ∈ ball (0 : E) (1 - 2 * max ε ε'), v ε x = v ε' x := by
    intro ε ε' hε hε2 hε' hε'2
    have hU : ball (0 : E) (1 - 2 * max ε ε') ⊆ ball 0 (1 - 2 * ε) :=
      ball_subset_ball (by linarith [le_max_left ε ε'])
    have hU' : ball (0 : E) (1 - 2 * max ε ε') ⊆ ball 0 (1 - 2 * ε') :=
      ball_subset_ball (by linarith [le_max_right ε ε'])
    have hc : ContinuousOn (v ε) (ball (0 : E) (1 - 2 * max ε ε')) :=
      (hv ε hε hε2).1.continuousOn.mono (hU.trans (ball_subset_ball (by linarith)))
    have hc' : ContinuousOn (v ε') (ball (0 : E) (1 - 2 * max ε ε')) :=
      (hv ε' hε' hε'2).1.continuousOn.mono (hU'.trans (ball_subset_ball (by linarith)))
    have h1 : v ε =ᵐ[volume.restrict (ball (0 : E) (1 - 2 * max ε ε'))] w :=
      ae_restrict_of_ae_restrict_of_subset hU (hv ε hε hε2).2
    have h2 : v ε' =ᵐ[volume.restrict (ball (0 : E) (1 - 2 * max ε ε'))] w :=
      ae_restrict_of_ae_restrict_of_subset hU' (hv ε' hε' hε'2).2
    exact fun x hx => Measure.eqOn_open_of_ae_eq (h1.trans h2.symm) isOpen_ball hc hc' hx
  refine ⟨fun x => v ((1 - ‖x‖) / 4) x, ?_, ?_⟩
  · intro x₀ hx₀
    rw [mem_ball_zero_iff] at hx₀
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 - ‖x₀‖ := ⟨_, rfl⟩
    have hε₀ : 0 < r / 4 := by linarith
    have hε₀' : r / 4 < 1 / 2 := by linarith [norm_nonneg x₀]
    have heq : (fun x => v ((1 - ‖x‖) / 4) x) =ᶠ[𝓝 x₀] v (r / 4) := by
      filter_upwards [ball_mem_nhds x₀ hε₀] with x hx
      rw [mem_ball_iff_norm] at hx
      have h1 : ‖x‖ - ‖x₀‖ ≤ ‖x - x₀‖ := norm_sub_norm_le x x₀
      have h2 : ‖x₀‖ - ‖x‖ ≤ ‖x₀ - x‖ := norm_sub_norm_le x₀ x
      rw [norm_sub_rev] at h2
      have hex : 0 < (1 - ‖x‖) / 4 := by linarith
      have hex' : (1 - ‖x‖) / 4 < 1 / 2 := by linarith [norm_nonneg x]
      refine compat _ _ hex hex' hε₀ hε₀' x ?_
      rw [mem_ball_zero_iff]
      have hmax : max ((1 - ‖x‖) / 4) (r / 4) < 5 * r / 16 :=
        max_lt (by linarith) (by linarith)
      linarith
    exact (harmonicAt_congr_nhds heq).2
      ((hv (r / 4) hε₀ hε₀').1 x₀ (by rw [mem_ball_zero_iff]; linarith))
  · have hmem : ∀ m : ℕ, 0 < 1 / ((m : ℝ) + 3) ∧ 1 / ((m : ℝ) + 3) < 1 / 2 := by
      intro m
      have hm : (0 : ℝ) ≤ m := m.cast_nonneg
      exact ⟨by positivity, one_div_lt_one_div_of_lt (by norm_num) (by linarith)⟩
    have hall : ∀ᵐ x ∂(volume : Measure E), ∀ m : ℕ,
        x ∈ ball (0 : E) (1 - 2 * (1 / ((m : ℝ) + 3))) → v (1 / ((m : ℝ) + 3)) x = w x := by
      rw [ae_all_iff]
      intro m
      exact (ae_restrict_iff' measurableSet_ball).1 (hv _ (hmem m).1 (hmem m).2).2
    rw [ae_restrict_iff' measurableSet_ball]
    filter_upwards [hall] with x hx hxB
    rw [mem_ball_zero_iff] at hxB
    have hex : 0 < (1 - ‖x‖) / 4 := by linarith
    have hex' : (1 - ‖x‖) / 4 < 1 / 2 := by linarith [norm_nonneg x]
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hex
    have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
    have hm3 : 1 / ((m : ℝ) + 3) < (1 - ‖x‖) / 4 :=
      lt_of_le_of_lt (one_div_le_one_div_of_le (by linarith) (by linarith)) hm
    rw [compat _ _ hex hex' (hmem m).1 (hmem m).2 x
      (by rw [mem_ball_zero_iff, max_eq_left hm3.le]; linarith)]
    exact hx m (by rw [mem_ball_zero_iff]; linarith)

theorem exists_harmonicOnNhd_unitBall_ae_eq_of_weakly_harmonic [NeZero d] {w : E → ℝ}
    (hw : DeGiorgi.MemW1pWitness 2 w (ball (0 : E) 1))
    (hharm : ∀ φ : E → ℝ, DeGiorgi.IsSmoothTestOn (ball (0 : E) 1) φ →
      ∫ x in ball (0 : E) 1, inner ℝ (hw.weakGrad x) (gradient φ x) = 0) :
    ∃ u : E → ℝ, HarmonicOnNhd u (ball (0 : E) 1) ∧
      (∀ᵐ x ∂(volume.restrict (ball (0 : E) 1)), u x = w x) ∧
      ∀ᵐ x ∂(volume.restrict (ball (0 : E) 1)), gradient u x = hw.weakGrad x := by
  have hEuler : ∀ φ : E → ℝ, DeGiorgi.IsSmoothTestOn (ball (0 : E) 1) φ →
      ∫ x in ball (0 : E) 1, inner ℝ (hw.weakGrad x) (DeGiorgi.smoothGradField φ x) = 0 := by
    intro φ hφ
    simp_rw [DifferentialGeometry.Analysis.smoothGradField_eq_gradient]
    exact hharm φ hφ
  have hloc : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ v : E → ℝ,
      HarmonicOnNhd v (ball (0 : E) (1 - ε)) ∧
        ∀ᵐ x ∂(volume.restrict (ball (0 : E) (1 - 2 * ε))), v x = w x := by
    intro ε hε hε2
    have hpos : 0 < 1 - ε := by linarith
    have hSc : IsCompact (closure (ball (0 : E) (1 - ε))) := by
      rw [closure_ball (0 : E) hpos.ne']
      exact isCompact_closedBall _ _
    have hSsub : closure (ball (0 : E) (1 - ε)) ⊆ ball (0 : E) 1 := by
      rw [closure_ball (0 : E) hpos.ne']
      exact closedBall_subset_ball (by linarith)
    obtain ⟨f, hf, hueq⟩ :=
      Analysis.Sobolev.Euclidean.exists_contDiffOn_ae_eq_of_integral_inner_weakGrad_smoothGrad_eq_zero
        isOpen_ball isOpen_ball hSc hSsub hw hEuler
    refine ⟨f, Analysis.Sobolev.Euclidean.harmonicOnNhd_of_contDiffOn_ae_eq_weakly_harmonic
      isOpen_ball (subset_closure.trans hSsub) hw (hf.of_le (by norm_cast)) hueq.symm hEuler, ?_⟩
    exact ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith)) hueq.symm
  obtain ⟨u, hu, huw⟩ := exists_harmonicOnNhd_ae_eq_of_forall_radius w hloc
  refine ⟨u, hu, huw, ?_⟩
  have hu1 : ContDiffOn ℝ 1 u (ball (0 : E) 1) := fun x hx =>
    ((hu x hx).1.of_le (by norm_num)).contDiffWithinAt
  have hcont : ContinuousOn (fderiv ℝ u) (ball (0 : E) 1) :=
    hu1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  have hr : ∀ r : ℝ, 0 < r → r < 1 →
      ∀ᵐ x ∂(volume.restrict (ball (0 : E) r)), gradient u x = hw.weakGrad x := by
    intro r hr0 hr1
    have hsub : ball (0 : E) r ⊆ ball (0 : E) 1 := ball_subset_ball hr1.le
    have hcsub : closedBall (0 : E) r ⊆ ball (0 : E) 1 := closedBall_subset_ball hr1
    have hcomp : ∀ j : Fin d, (fun x => hw.weakGrad x j) =ᵐ[volume.restrict (ball (0 : E) r)]
        (fun x => fderiv ℝ u x (EuclideanSpace.single j 1)) := by
      intro j
      have hweakf := Analysis.Sobolev.Euclidean.hasWeakPartialDeriv_of_contDiffOn
        isOpen_ball (hu1.mono hsub) j
      have hweakU := DeGiorgi.HasWeakPartialDeriv.restrict isOpen_ball hsub (hw.isWeakGrad j)
      have hEq : w =ᵐ[volume.restrict (ball (0 : E) r)] u :=
        (ae_restrict_of_ae_restrict_of_subset hsub huw).mono fun x hx => hx.symm
      have hweakU' := hweakU.congr_ae hEq Filter.EventuallyEq.rfl
      have hc : ContinuousOn (fun x => fderiv ℝ u x (EuclideanSpace.single j 1))
          (closedBall (0 : E) r) :=
        (hcont.mono hcsub).clm_apply continuousOn_const
      have hi : IntegrableOn (fun x => fderiv ℝ u x (EuclideanSpace.single j 1))
          (closedBall (0 : E) r) :=
        hc.integrableOn_compact (isCompact_closedBall _ _)
      exact DeGiorgi.HasWeakPartialDeriv.ae_eq isOpen_ball hweakU' hweakf
        (((hw.weakGrad_component_memLp j).mono_measure
          (Measure.restrict_mono_set volume hsub)).locallyIntegrable (by norm_num))
        (hi.mono_set ball_subset_closedBall).locallyIntegrable
    filter_upwards [ae_all_iff.mpr hcomp] with x hx
    rw [← DifferentialGeometry.Analysis.smoothGradField_eq_gradient]
    ext j
    exact (hx j).symm
  have hall : ∀ᵐ x ∂(volume : Measure E), ∀ m : ℕ,
      x ∈ ball (0 : E) (1 - 1 / ((m : ℝ) + 2)) → gradient u x = hw.weakGrad x := by
    rw [ae_all_iff]
    intro m
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    have h1 : 1 / ((m : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    have h0 : 0 < 1 / ((m : ℝ) + 2) := by positivity
    exact (ae_restrict_iff' measurableSet_ball).1 (hr _ (by linarith) (by linarith))
  rw [ae_restrict_iff' measurableSet_ball]
  filter_upwards [hall] with x hx hxB
  rw [mem_ball_zero_iff] at hxB
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < 1 - ‖x‖ by linarith)
  have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
  have hm2 : 1 / ((m : ℝ) + 2) < 1 - ‖x‖ :=
    lt_of_le_of_lt (one_div_le_one_div_of_le (by linarith) (by linarith)) hm
  exact hx m (by rw [mem_ball_zero_iff]; linarith)

theorem exists_harmonic_close_of_almost_weakly_harmonic [NeZero d] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (f : E → ℝ) (hf : DeGiorgi.MemW1pWitness 2 f (ball (0 : E) 1)),
      ∫⁻ x in ball (0 : E) 1, ‖hf.weakGrad x‖ₑ ^ 2 ≤ 1 →
      (∀ ζ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ζ → HasCompactSupport ζ → tsupport ζ ⊆ ball 0 1 →
        ∀ M : ℝ, (∀ x, ‖gradient ζ x‖ ≤ M) →
          |∫ x in ball (0 : E) 1, inner ℝ (hf.weakGrad x) (gradient ζ x)| ≤ δ * M) →
      ∃ u : E → ℝ, HarmonicOnNhd u (ball (0 : E) 1) ∧
        ∫⁻ x in ball (0 : E) 1, ‖gradient u x‖ₑ ^ 2 ≤ 1 ∧
        ∫⁻ x in ball (0 : E) 1, ‖u x - f x‖ₑ ^ 2 ≤ ENNReal.ofReal ε := by
  by_contra hcon
  push Not at hcon
  choose F H hHle hHδ hFu using fun k : ℕ => hcon (1 / ((k : ℝ) + 1)) (by positivity)
  have : IsFiniteMeasure (volume.restrict (ball (0 : E) 1)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have htop : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  have hgradCont : ∀ ζ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ζ → Continuous (gradient ζ) :=
    fun ζ hζ => (toDual ℝ E).symm.continuous.comp (hζ.continuous_fderiv htop)
  have hgradSupp : ∀ ζ : E → ℝ, HasCompactSupport ζ → HasCompactSupport (gradient ζ) :=
    fun ζ hζc => (hζc.fderiv (𝕜 := ℝ)).comp_left (g := (toDual ℝ E).symm) (map_zero _)
  let lam : ℕ → ℝ := fun k => ⨍ y in ball (0 : E) 1, F k y
  let H' : ∀ k, DeGiorgi.MemW1pWitness 2 (fun x => F k x - lam k) (ball (0 : E) 1) :=
    fun k => (H k).subConst isOpen_ball (lam k)
  have hgrad1 : ∀ k, eLpNorm (H k).weakGrad 2 (volume.restrict (ball (0 : E) 1)) ≤ 1 := by
    intro k
    rw [show eLpNorm (H k).weakGrad 2 (volume.restrict (ball (0 : E) 1)) =
        (∫⁻ x, ‖(H k).weakGrad x‖ₑ ^ 2 ∂(volume.restrict (ball (0 : E) 1))) ^ (1 / 2 : ℝ) from by
      simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] using
        eLpNorm_nnreal_eq_lintegral (p := 2) two_ne_zero
          (H k).weakGrad_memLp.aestronglyMeasurable]
    exact ENNReal.rpow_le_one (hHle k) (by norm_num)
  let C : ℝ := max (DeGiorgi.CPoincVal d) 1
  have hC1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal C := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  have hfun : ∀ k, eLpNorm (fun x => F k x - lam k) 2 (volume.restrict (ball (0 : E) 1)) ≤
      ENNReal.ofReal C := by
    intro k
    let hu2 : DeGiorgi.MemW1pWitness (ENNReal.ofReal (2 : ℝ)) (F k) (ball (0 : E) 1) :=
      { memLp := by simpa using (H k).memLp
        weakGrad := (H k).weakGrad
        weakGrad_component_memLp := fun i => by simpa using (H k).weakGrad_component_memLp i
        isWeakGrad := (H k).isWeakGrad }
    have hP := DeGiorgi.poincare_unitBall_W1p_public (p := (2 : ℝ)) (by norm_num) hu2
    norm_num only [ENNReal.ofReal_ofNat] at hP
    change eLpNorm (fun x => F k x - lam k) 2 (volume.restrict (ball (0 : E) 1)) ≤
      ENNReal.ofReal (DeGiorgi.CPoincVal d) *
        eLpNorm (fun x => ‖(H k).weakGrad x‖) 2 (volume.restrict (ball (0 : E) 1)) at hP
    rw [eLpNorm_norm _ (H k).weakGrad_memLp.aestronglyMeasurable] at hP
    refine hP.trans ?_
    calc ENNReal.ofReal (DeGiorgi.CPoincVal d) *
          eLpNorm (H k).weakGrad 2 (volume.restrict (ball (0 : E) 1))
        ≤ ENNReal.ofReal (DeGiorgi.CPoincVal d) * 1 := by gcongr; exact hgrad1 k
      _ ≤ ENNReal.ofReal C := by
        rw [mul_one]
        exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  obtain ⟨φ1, w, hφ1, hw2, hwconv⟩ :=
    Analysis.Sobolev.rellich_kondrachov_W12_seq_unitBall (fun k x => F k x - lam k) H'
      hfun (fun k => (hgrad1 k).trans hC1)
  have hbound : ∀ n, ‖DeGiorgi.gradLpOfWitness (H' (φ1 n))‖ ≤ 1 := by
    intro n
    rw [DeGiorgi.gradLpOfWitness, Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by rw [ENNReal.ofReal_one]; exact hgrad1 (φ1 n))
  obtain ⟨σ, hw, hσ, hwC, hweak⟩ :=
    Analysis.Sobolev.Euclidean.exists_memW1pWitness_of_tendsto_L2_norm_bounded
      (fun n => H' (φ1 n)) hw2 hbound hwconv
  have hpair : ∀ {v : E → ℝ} (hv : DeGiorgi.MemW1pWitness 2 v (ball (0 : E) 1))
      {z : E → E} (hz : MemLp z 2 (volume.restrict (ball (0 : E) 1))),
      inner ℝ (DeGiorgi.gradLpOfWitness hv) (hz.toLp z) =
        ∫ x in ball (0 : E) 1, inner ℝ (hv.weakGrad x) (z x) := by
    intro v hv z hz
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv.weakGrad_memLp.coeFn_toLp, hz.coeFn_toLp] with x h1 h2
    simp only [DeGiorgi.gradLpOfWitness]
    rw [h1, h2]
  have hharm : ∀ φ : E → ℝ, DeGiorgi.IsSmoothTestOn (ball (0 : E) 1) φ →
      ∫ x in ball (0 : E) 1, inner ℝ (hw.weakGrad x) (gradient φ x) = 0 := by
    intro ζ ⟨hζ, hζc, hζB⟩
    obtain ⟨M, hM⟩ := (hgradCont ζ hζ).norm.bounded_above_of_compact_support
      (hgradSupp ζ hζc).norm
    have hz : MemLp (gradient ζ) 2 (volume.restrict (ball (0 : E) 1)) :=
      ((hgradCont ζ hζ).memLp_of_hasCompactSupport (hgradSupp ζ hζc)).restrict _
    have hlim := hweak (hz.toLp (gradient ζ))
    rw [hpair hw hz] at hlim
    have hψ : Tendsto (fun n => φ1 (σ n)) atTop atTop :=
      hφ1.tendsto_atTop.comp hσ.tendsto_atTop
    have hδ : Tendsto (fun n => 1 / ((φ1 (σ n) : ℝ) + 1) * M) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ).mul_const M
      rw [zero_mul] at this
      exact this
    have hzero : Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness (H' (φ1 (σ n))))
        (hz.toLp (gradient ζ))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) hδ
      rw [hpair (H' (φ1 (σ n))) hz, Real.norm_eq_abs]
      exact hHδ (φ1 (σ n)) ζ hζ hζc hζB M fun x => by simpa using hM x
    exact tendsto_nhds_unique hlim hzero
  obtain ⟨u0, hu0, hu0w, hu0g⟩ := exists_harmonicOnNhd_unitBall_ae_eq_of_weakly_harmonic hw hharm
  have hconv2 : Tendsto (fun n => ∫⁻ x in ball (0 : E) 1,
      ‖F (φ1 (σ n)) x - lam (φ1 (σ n)) - w x‖ₑ ^ 2) atTop (𝓝 0) := by
    have h1 := ((ENNReal.continuous_pow 2).tendsto 0).comp (hwconv.comp hσ.tendsto_atTop)
    rw [zero_pow two_ne_zero] at h1
    refine h1.congr fun n => ?_
    exact (lintegral_enorm_sq_eq_eLpNorm_sq
      (((H' (φ1 (σ n))).memLp.sub hw2).aestronglyMeasurable)).symm
  obtain ⟨n, hn⟩ := ((tendsto_order.1 hconv2).2 (ENNReal.ofReal ε)
    (ENNReal.ofReal_pos.2 hε)).exists
  have hharmc : HarmonicOnNhd (fun x => u0 x + lam (φ1 (σ n))) (ball (0 : E) 1) :=
    hu0.add (harmonicOnNhd_const _)
  have henergy : ∫⁻ x in ball (0 : E) 1,
      ‖gradient (fun x => u0 x + lam (φ1 (σ n))) x‖ₑ ^ 2 ≤ 1 := by
    have hgradu : ∀ x, gradient (fun x => u0 x + lam (φ1 (σ n))) x = gradient u0 x := by
      intro x
      simp only [gradient, fderiv_add_const]
    simp_rw [hgradu]
    calc ∫⁻ x in ball (0 : E) 1, ‖gradient u0 x‖ₑ ^ 2
        = ∫⁻ x in ball (0 : E) 1, ‖hw.weakGrad x‖ₑ ^ 2 :=
          lintegral_congr_ae (hu0g.mono fun x hx => by dsimp only; rw [hx])
      _ = eLpNorm hw.weakGrad 2 (volume.restrict (ball (0 : E) 1)) ^ 2 :=
          lintegral_enorm_sq_eq_eLpNorm_sq hw.weakGrad_memLp.aestronglyMeasurable
      _ ≤ 1 := by
          have h1 : eLpNorm hw.weakGrad 2 (volume.restrict (ball (0 : E) 1)) ≤ 1 := by
            rw [← ENNReal.ofReal_toReal hw.weakGrad_memLp.eLpNorm_lt_top.ne, ← ENNReal.ofReal_one]
            refine ENNReal.ofReal_le_ofReal ?_
            have := hwC
            rwa [DeGiorgi.gradLpOfWitness, Lp.norm_toLp] at this
          calc eLpNorm hw.weakGrad 2 (volume.restrict (ball (0 : E) 1)) ^ 2 ≤ 1 ^ 2 := by gcongr
            _ = 1 := one_pow 2
  have hclose := hFu (φ1 (σ n)) _ hharmc henergy
  have heq : ∫⁻ x in ball (0 : E) 1, ‖u0 x + lam (φ1 (σ n)) - F (φ1 (σ n)) x‖ₑ ^ 2 =
      ∫⁻ x in ball (0 : E) 1, ‖F (φ1 (σ n)) x - lam (φ1 (σ n)) - w x‖ₑ ^ 2 := by
    refine lintegral_congr_ae (hu0w.mono fun x hx => ?_)
    dsimp only
    rw [hx, show w x + lam (φ1 (σ n)) - F (φ1 (σ n)) x =
      -(F (φ1 (σ n)) x - lam (φ1 (σ n)) - w x) by ring, enorm_neg]
  rw [heq] at hclose
  exact lt_irrefl _ (hclose.trans hn)

end DifferentialGeometry.Analysis.Elliptic.Euclidean

end
