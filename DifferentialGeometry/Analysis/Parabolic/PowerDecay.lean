module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Scalar.Weak

@[expose] public section

noncomputable section

open DifferentialGeometry.Geometry.Curvature
open Filter Topology Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Parabolic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M]

private theorem rpowBarrier_hasDerivAt {Tst p K s : ℝ} (hs : s < Tst) :
    HasDerivAt (fun r : ℝ => K * (Tst - r) ^ p)
      ((-p) / (Tst - s) * (K * (Tst - s) ^ p)) s := by
  have hpos : 0 < Tst - s := sub_pos.mpr hs
  have hd : HasDerivAt (fun r : ℝ => Tst - r) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub Tst
  have h := (hd.rpow_const (p := p) (Or.inl hpos.ne')).const_mul K
  convert h using 1
  rw [Real.rpow_sub_one hpos.ne']
  field_simp

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] in
private theorem contMDiff_slice_of_contMDiffOn {u : ℝ → M → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => u q.1 q.2) (U ×ˢ univ))
    {t : ℝ} (ht : t ∈ U) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) := by
  intro x
  have hat : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => u q.1 q.2) (t, x) :=
    hu.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)
  have hpair : ContMDiffAt I (𝓘(ℝ, ℝ).prod I) ∞ (fun y : M => (t, y)) x :=
    contMDiffAt_const.prodMk contMDiffAt_id
  exact hat.comp x hpair

private def shiftMetricConnectionFamily
    (G : MetricConnectionFamily (I := I) (M := M) ℝ) (tau : ℝ) :
    MetricConnectionFamily (I := I) (M := M) ℝ where
  metric := fun s => G.metric (s + tau)
  connection := fun s => G.connection (s + tau)
  metricCompatible := fun s => G.metricCompatible (s + tau)

omit [I.Boundaryless] [CompactSpace M] in
private theorem isHeatPotSubsolutionOn_timeShift
    {Dsub Dsub' : RealTimeInterval}
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (V u : ℝ → M → ℝ) (tau : ℝ)
    (hsub : IsHeatPotSubsolutionOn Dsub G V u)
    (hcar : ∀ s : ℝ, s ∈ Dsub'.carrier → s + tau ∈ Dsub.carrier)
    (hreg : ∀ s : ℝ, s ∈ Dsub'.regular → s + tau ∈ Dsub.regular) :
    IsHeatPotSubsolutionOn Dsub' (shiftMetricConnectionFamily G tau)
      (fun s x => V (s + tau) x) (fun s x => u (s + tau) x) where
  jointSmooth := by
    have hshift : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I)
        (∞ : WithTop ℕ∞) (fun q : ℝ × M => (q.1 + tau, q.2)) :=
      ContMDiff.prodMk (contMDiff_fst.add contMDiff_const) contMDiff_snd
    have hmaps : Dsub'.regular ×ˢ (Set.univ : Set M) ⊆
        (fun q : ℝ × M => (q.1 + tau, q.2)) ⁻¹'
          (Dsub.regular ×ˢ (Set.univ : Set M)) := by
      intro q hq
      exact ⟨hreg q.1 hq.1, trivial⟩
    exact hsub.jointSmooth.comp hshift.contMDiffOn hmaps
  jointCont := by
    have hcont : Continuous (fun q : ℝ × M => (q.1 + tau, q.2)) := by
      fun_prop
    have hmaps : Dsub'.carrier ×ˢ (Set.univ : Set M) ⊆
        (fun q : ℝ × M => (q.1 + tau, q.2)) ⁻¹'
          (Dsub.carrier ×ˢ (Set.univ : Set M)) := by
      intro q hq
      exact ⟨hcar q.1 hq.1, trivial⟩
    exact hsub.jointCont.comp hcont.continuousOn hmaps
  sliceSmooth := fun s hs => hsub.sliceSmooth (s + tau) (hcar s hs)
  timeDiff := by
    intro t ht x
    have h2 := (hsub.timeDiff (t + tau) (hreg t ht) x).hasDerivAt
    exact (HasDerivAt.comp_add_const t tau h2).differentiableAt
  equation_le := by
    intro t ht x
    have h2 := (hsub.timeDiff (t + tau) (hreg t ht) x).hasDerivAt
    have h3 : HasDerivAt (fun r : ℝ => u (r + tau) x)
        (deriv (fun s : ℝ => u s x) (t + tau)) t :=
      HasDerivAt.comp_add_const t tau h2
    have hgoal : deriv (fun r : ℝ => u (r + tau) x) t ≤
        laplacianAt (I := I) (shiftMetricConnectionFamily G tau) t
          (fun y => u (t + tau) y) x + V (t + tau) x * u (t + tau) x := by
      rw [h3.deriv]
      change deriv (fun s : ℝ => u s x) (t + tau) ≤
        laplacianAt (I := I) G (t + tau) (u (t + tau)) x +
          V (t + tau) x * u (t + tau) x
      exact hsub.equation_le (t + tau) (hreg t ht) x
    exact hgoal

theorem le_rpow_of_heat_subsolution [Nonempty M]
    {T : ℝ}
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    {u : ℝ → M → ℝ} {R : ℝ → M → ℝ} {Tst c : ℝ}
    (hTT : T ≤ Tst)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => u q.1 q.2) (Ioo 0 T ×ˢ univ))
    (hnonneg : ∀ t ∈ Ioo 0 T, ∀ x, 0 ≤ u t x)
    (hevol : ∀ t ∈ Ioo 0 T, ∀ x, ∃ d : ℝ, HasDerivAt (fun s => u s x) d t ∧
      d ≤ laplacianAt (I := I) G t (u t) x + (2 / (Tst - t) - 2 * R t x) * u t x)
    (hlow : ∀ t ∈ Ioo 0 T, ∀ x, c ≤ R t x * (2 * (Tst - t)))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T) :
    ∃ C : ℝ, ∀ t ∈ Ico t₀ T, ∀ x,
      (Tst - t) ^ 2 * u t x ≤ C * (Tst - t) ^ c := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hslice : ∀ t ∈ Ioo 0 T, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) := fun t ht =>
    contMDiff_slice_of_contMDiffOn isOpen_Ioo hu ht
  obtain ⟨xm, -, hxm⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α := M))
    (hslice t₀ ht₀).continuous.continuousOn
  set K₀ := max (u t₀ xm) 0 with hK₀
  have hK₀nn : 0 ≤ K₀ := le_max_right _ _
  have hu₀ : ∀ x, u t₀ x ≤ K₀ := fun x => (hxm (mem_univ x)).trans (le_max_left _ _)
  have hgap₀ : 0 < Tst - t₀ := by linarith [ht₀.2]
  set K₁ := K₀ * (Tst - t₀) ^ (2 - c) with hK₁
  refine ⟨K₁, fun t ht x => ?_⟩
  have hgap : 0 < Tst - t := by linarith [ht.2]
  let V : ℝ → M → ℝ := fun s y => 2 / (Tst - s) - 2 * R s y
  suffices hmain : u t x ≤ K₁ * (Tst - t) ^ (c - 2) by
    have hsq : (Tst - t) ^ 2 * (Tst - t) ^ (c - 2) = (Tst - t) ^ c := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hgap]
      norm_num
    calc (Tst - t) ^ 2 * u t x ≤ (Tst - t) ^ 2 * (K₁ * (Tst - t) ^ (c - 2)) :=
          mul_le_mul_of_nonneg_left hmain (by positivity)
      _ = K₁ * (Tst - t) ^ c := by rw [← hsq]; ring
  rcases ht.1.eq_or_lt with h0 | htt
  · rw [← h0, hK₁, mul_assoc, ← Real.rpow_add hgap₀]
    norm_num
    exact hu₀ x
  have hsub : IsHeatPotSubsolutionOn (RealTimeInterval.closed t₀ t htt.le) G V u :=
    { jointSmooth := hu.mono (prod_mono (fun s hs =>
        (⟨ht₀.1.trans hs.1, hs.2.trans ht.2⟩ : s ∈ Ioo 0 T)) le_rfl)
      jointCont := hu.continuousOn.mono (prod_mono (fun s hs =>
        (⟨ht₀.1.trans_le hs.1, hs.2.trans_lt ht.2⟩ : s ∈ Ioo 0 T)) le_rfl)
      sliceSmooth := fun s hs => hslice s ⟨ht₀.1.trans_le hs.1, hs.2.trans_lt ht.2⟩
      timeDiff := fun s hs y => by
        obtain ⟨d, hd, -⟩ := hevol s ⟨ht₀.1.trans hs.1, hs.2.trans ht.2⟩ y
        exact hd.differentiableAt
      equation_le := fun s hs y => by
        obtain ⟨d, hd, hle⟩ := hevol s ⟨ht₀.1.trans hs.1, hs.2.trans ht.2⟩ y
        rw [hd.deriv]
        exact hle }
  have hT' : (0 : ℝ) ≤ t - t₀ := sub_nonneg.mpr htt.le
  have hsh := isHeatPotSubsolutionOn_timeShift
    (Dsub' := RealTimeInterval.closed 0 (t - t₀) hT') G V u t₀ hsub
    (fun s hs => (⟨by linarith [hs.1], by linarith [hs.2]⟩ : s + t₀ ∈ Icc t₀ t))
    (fun s hs => (⟨by linarith [hs.1], by linarith [hs.2]⟩ : s + t₀ ∈ Ioo t₀ t))
  let b : ℝ → ℝ := fun s => K₁ * (Tst - t₀ - s) ^ (c - 2)
  let F : ℝ → ℝ → ℝ := fun β s => (2 - c) / (Tst - t₀ - s) * β
  have hden : ∀ s ∈ Icc 0 (t - t₀), Tst - t ≤ Tst - t₀ - s := fun s hs => by linarith [hs.2]
  have hb_deriv : ∀ s ∈ Icc 0 (t - t₀), HasDerivAt b (F (b s) s) s := by
    intro s hs
    have hlt : s < Tst - t₀ := by linarith [hden s hs]
    have h := rpowBarrier_hasDerivAt (Tst := Tst - t₀) (p := c - 2) (K := K₁) hlt
    convert h using 1
    simp only [F, b]
    ring
  set L : NNReal := Real.toNNReal (|2 - c| / (Tst - t)) with hL
  have hcmp := scalar_weak_maximum_principle_ode_compare_subsolution_of_heat_pot
    (shiftMetricConnectionFamily G t₀) (t - t₀) hT' (fun s y => u (s + t₀) y) b F L
    (fun s y => V (s + t₀) y) hsh
    (fun s hs => (hb_deriv s hs).continuousAt.continuousWithinAt)
    (fun s hs _ => (hb_deriv s hs).differentiableAt.differentiableWithinAt)
    (fun s hs y => by
      have hτ : s + t₀ ∈ Ioo 0 T := ⟨by linarith [hs.1, ht₀.1], by linarith [hs.2, ht.2]⟩
      have hpos : 0 < Tst - t₀ - s := by linarith [hden s hs]
      have hR := hlow (s + t₀) hτ y
      have hu0 := hnonneg (s + t₀) hτ y
      simp only [V, F]
      have heq : Tst - (s + t₀) = Tst - t₀ - s := by ring
      rw [heq] at hR ⊢
      have h2R : c / (Tst - t₀ - s) ≤ 2 * R (s + t₀) y := by
        rw [div_le_iff₀ hpos]
        linarith
      have : 2 / (Tst - t₀ - s) - 2 * R (s + t₀) y ≤ (2 - c) / (Tst - t₀ - s) := by
        rw [sub_div]
        linarith
      exact mul_le_mul_of_nonneg_right this hu0)
    (fun s hs hs0 => (hb_deriv s hs).hasDerivWithinAt.derivWithin
      ((uniqueDiffOn_Icc (lt_of_lt_of_le hs0 hs.2)) s hs))
    (fun y => by
      change u (0 + t₀) y ≤ K₁ * (Tst - t₀ - 0) ^ (c - 2)
      rw [zero_add, sub_zero, hK₁, mul_assoc, ← Real.rpow_add hgap₀]
      norm_num
      exact hu₀ y)
    (fun s hs => by
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro β _ β' _
      have hpos : 0 < Tst - t₀ - s := by linarith [hden s hs]
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
      simp only [F]
      rw [← mul_sub, abs_mul, abs_div, abs_of_pos hpos]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      exact div_le_div_of_nonneg_left (abs_nonneg _) hgap (hden s hs))
  have h := hcmp (t - t₀) ⟨hT', le_rfl⟩ x
  change u (t - t₀ + t₀) x ≤ K₁ * (Tst - t₀ - (t - t₀)) ^ (c - 2) at h
  rwa [sub_add_cancel, show Tst - t₀ - (t - t₀) = Tst - t by ring] at h

end DifferentialGeometry.Analysis.Parabolic
