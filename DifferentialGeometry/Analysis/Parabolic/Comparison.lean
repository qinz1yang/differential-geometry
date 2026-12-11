module

public import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Scalar.Weak

@[expose] public section

noncomputable section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open Filter Topology Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Parabolic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]

private noncomputable def timeShiftFamily (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) ℝ)
    (τ : ℝ) : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) ℝ where
  metric s := G.metric (s + τ)
  connection s := G.connection (s + τ)
  metricCompatible s := G.metricCompatible (s + τ)

omit [I.Boundaryless] [CompactSpace M] in
private theorem isHeatPotSubsolutionOn_timeShift
    {Dsub Dsub' : TimeInterval.RealTimeInterval}
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) ℝ)
    (V u : ℝ → M → ℝ) (τ : ℝ)
    (hsub : IsHeatPotSubsolutionOn Dsub G V u)
    (hcar : ∀ s : ℝ, s ∈ Dsub'.carrier → s + τ ∈ Dsub.carrier)
    (hreg : ∀ s : ℝ, s ∈ Dsub'.regular → s + τ ∈ Dsub.regular) :
    IsHeatPotSubsolutionOn Dsub' (timeShiftFamily G τ)
      (fun s x => V (s + τ) x) (fun s x => u (s + τ) x) where
  jointSmooth := by
    have hshift : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I)
        (∞ : WithTop ℕ∞) (fun q : ℝ × M => (q.1 + τ, q.2)) :=
      ContMDiff.prodMk (contMDiff_fst.add contMDiff_const) contMDiff_snd
    have hmaps : Dsub'.regular ×ˢ (Set.univ : Set M) ⊆
        (fun q : ℝ × M => (q.1 + τ, q.2)) ⁻¹'
          (Dsub.regular ×ˢ (Set.univ : Set M)) := by
      intro q hq
      exact ⟨hreg q.1 hq.1, trivial⟩
    exact hsub.jointSmooth.comp hshift.contMDiffOn hmaps
  jointCont := by
    have hcont : Continuous (fun q : ℝ × M => (q.1 + τ, q.2)) := by fun_prop
    have hmaps : Dsub'.carrier ×ˢ (Set.univ : Set M) ⊆
        (fun q : ℝ × M => (q.1 + τ, q.2)) ⁻¹'
          (Dsub.carrier ×ˢ (Set.univ : Set M)) := by
      intro q hq
      exact ⟨hcar q.1 hq.1, trivial⟩
    exact hsub.jointCont.comp hcont.continuousOn hmaps
  sliceSmooth := fun s hs => hsub.sliceSmooth (s + τ) (hcar s hs)
  timeDiff := by
    intro t ht x
    have h2 := (hsub.timeDiff (t + τ) (hreg t ht) x).hasDerivAt
    exact (HasDerivAt.comp_add_const t τ h2).differentiableAt
  equation_le := by
    intro t ht x
    have h2 := (hsub.timeDiff (t + τ) (hreg t ht) x).hasDerivAt
    have h3 : HasDerivAt (fun r : ℝ => u (r + τ) x)
        (deriv (fun s : ℝ => u s x) (t + τ)) t :=
      HasDerivAt.comp_add_const t τ h2
    have hgoal : deriv (fun r : ℝ => u (r + τ) x) t ≤
        Family.laplacianAt (I := I) G (t + τ) (u (t + τ)) x + V (t + τ) x * u (t + τ) x := by
      rw [h3.deriv]
      exact hsub.equation_le (t + τ) (hreg t ht) x
    exact hgoal

theorem heat_subsolution_window_le
    {a b t₁ t₂ : ℝ} (ha : a < t₁) (h12 : t₁ ≤ t₂) (hb : t₂ < b)
    {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) ℝ} {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => u q.1 q.2)
      (Ioo a b ×ˢ univ))
    {K B : ℝ}
    (hevol : ∀ t ∈ Ioo t₁ t₂, ∀ x, ∃ d : ℝ, HasDerivAt (fun s => u s x) d t ∧
      d ≤ Family.laplacianAt G t (u t) x + K)
    (hinit : ∀ y, u t₁ y ≤ B) :
    ∀ x, u t₂ x ≤ B + K * (t₂ - t₁) := by
  have hslice : ∀ t ∈ Ioo a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) := by
    intro t ht x
    have hat : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => u q.1 q.2) (t, x) :=
      hu.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)
    exact hat.comp x (contMDiffAt_const.prodMk contMDiffAt_id)
  have hIcc : ∀ s ∈ Icc t₁ t₂, s ∈ Ioo a b := fun s hs =>
    ⟨ha.trans_le hs.1, hs.2.trans_lt hb⟩
  let w : ℝ → M → ℝ := fun s y => u s y - K * (s - t₁)
  have hlin : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => K * (q.1 - t₁)) :=
    contMDiff_const.mul (contMDiff_fst.sub contMDiff_const)
  have hsub : IsHeatPotSubsolutionOn (TimeInterval.RealTimeInterval.closed t₁ t₂ h12) G
      (fun _ _ => 0) w :=
    { jointSmooth := (hu.mono (prod_mono (fun s (hs : s ∈ Ioo t₁ t₂) =>
          (⟨ha.trans hs.1, lt_trans hs.2 hb⟩ : s ∈ Ioo a b)) le_rfl)).sub hlin.contMDiffOn
      jointCont := (hu.continuousOn.mono (prod_mono (fun s (hs : s ∈ Icc t₁ t₂) => hIcc s hs)
          le_rfl)).sub
          hlin.continuous.continuousOn
      sliceSmooth := fun s hs => (hslice s (hIcc s hs)).sub contMDiff_const
      timeDiff := fun s hs y => by
        obtain ⟨d, hd, -⟩ := hevol s hs y
        exact hd.differentiableAt.sub
          ((differentiableAt_id.sub_const t₁).const_mul K)
      equation_le := fun s hs y => by
        obtain ⟨d, hd, hle⟩ := hevol s hs y
        have hw : HasDerivAt (fun r => w r y) (d - K) s := by
          have h2 : HasDerivAt (fun r : ℝ => K * (r - t₁)) K s := by
            simpa using ((hasDerivAt_id s).sub_const t₁).const_mul K
          exact hd.sub h2
        rw [hw.deriv]
        have hlap : Family.laplacianAt G s (w s) y = Family.laplacianAt G s (u s) y := by
          unfold Family.laplacianAt
          exact laplacian_sub_const _ _ (K * (s - t₁))
            (fun z => ((hslice s (hIcc s ⟨hs.1.le, hs.2.le⟩)).mdifferentiableAt
              (by simp))) y
        rw [hlap]
        linarith }
  have hT' : (0 : ℝ) ≤ t₂ - t₁ := sub_nonneg.mpr h12
  have hsh : IsHeatPotSubsolutionOn (TimeInterval.RealTimeInterval.closed 0 (t₂ - t₁) hT')
      (timeShiftFamily G t₁) (fun _ _ => 0) (fun s x => w (s + t₁) x) :=
    isHeatPotSubsolutionOn_timeShift (Dsub' := TimeInterval.RealTimeInterval.closed 0 (t₂ - t₁) hT')
      G (fun _ _ => 0) w t₁ hsub
      (fun s hs => (⟨by linarith [hs.1], by linarith [hs.2]⟩ : s + t₁ ∈ Icc t₁ t₂))
      (fun s hs => (⟨by linarith [hs.1], by linarith [hs.2]⟩ : s + t₁ ∈ Ioo t₁ t₂))
  have hcmp := scalar_weak_maximum_principle_ode_compare_subsolution_of_heat_pot
    (timeShiftFamily G t₁) (t₂ - t₁) hT' (fun s y => w (s + t₁) y) (fun _ => B)
    (fun _ _ => 0) 0 (fun _ _ => 0) hsh continuousOn_const
    (fun _ _ _ => differentiableWithinAt_const B)
    (fun _ _ _ => by simp)
    (fun s hs hs0 => by simp)
    (fun y => by
      change u (0 + t₁) y - K * (0 + t₁ - t₁) ≤ B
      rw [zero_add, sub_self, mul_zero, sub_zero]
      exact hinit y)
    (fun _ _ => LipschitzWith.lipschitzOnWith (LipschitzWith.const 0))
  intro x
  have h := hcmp (t₂ - t₁) ⟨hT', le_rfl⟩ x
  change u (t₂ - t₁ + t₁) x - K * (t₂ - t₁ + t₁ - t₁) ≤ B at h
  rw [sub_add_cancel] at h
  linarith

end DifferentialGeometry.Analysis.Parabolic
