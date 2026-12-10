module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.SmoothRegularLoopFamily

public section

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [hBoundary : I.Boundaryless] [hT2 : T2Space M] [hCompact : CompactSpace M]
  [hNonempty : Nonempty M]
  {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}

theorem rfs_csf_immersed_area_of_embedded_area_of_generic_curves
    (B : RicciBackground (I := I) (M := M) D a b)
    (hdim : Module.finrank ℝ E = 3) {N : ℕ}
    (e : DifferentialGeometry.Topology.LoopSpace.SmoothLoopEmbedding (I := I) (Q := M) N)
    (γ : ℝ → ContinuousFreeLoop M)
    (hγ : (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hi : (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).ImmersedOn (I := I) (Icc a b))
    (hctr : ∀ t ∈ Icc a b, IsContractibleLoop (γ t))
    (hEmbedded : ∀ {a b : ℝ} (B' : RicciBackground (I := I) (M := M) D a b)
        (_ : Module.finrank ℝ E = 3) (γ' : ℝ → ContinuousFreeLoop M),
      (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ').SmoothOn (I := I) (Icc a b) →
      (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ').ImmersedOn (I := I) (Icc a b) →
      (∀ t ∈ Icc a b, IsContractibleLoop (γ' t)) →
      (∀ t ∈ Icc a b, Topology.IsEmbedding (γ' t)) →
      ∀ t ∈ Ico a b, ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ, t + h ≤ b →
        (DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B'.family.metric γ' (t + h) -
            DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B'.family.metric γ' t) / h ≤
          -2 * Real.pi - DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.scalarMinimum B'.family t *
              DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B'.family.metric γ' t / 2 +
            (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ').areaError B'.family.metric (Icc a b) t + ε)
    (hGeneric : ∃ approximants : ℕ → ℝ → ContinuousFreeLoop M,
      (∀ j, (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily (approximants j)).SmoothOn (I := I) (Icc a b) ∧
        (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily (approximants j)).ImmersedOn (I := I) (Icc a b) ∧
        ∃ exceptional : Finset ℝ, ∀ t ∈ Icc a b,
          t ∉ exceptional → Topology.IsEmbedding (approximants j t)) ∧
      (∀ ε > 0, ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ m : ℕ, m ≤ 2 →
        ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b,
          ‖iteratedFDerivWithin ℝ m
              (fun q : ℝ × ℝ => e.map (approximants j q.2 (q.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)))
              (univ ×ˢ Icc a b) p -
            iteratedFDerivWithin ℝ m
              (fun q : ℝ × ℝ => e.map (γ q.2 (q.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)))
              (univ ×ˢ Icc a b) p‖ < ε) ∧
      (∀ ε > 0, ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ t ∈ Icc a b,
        |(DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily (approximants j)).areaError B.family.metric (Icc a b) t -
          (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).areaError B.family.metric (Icc a b) t| < ε) ∧
      ((∀ t ∈ Icc a b, IsContractibleLoop (γ t)) →
        (∀ j t, t ∈ Icc a b → IsContractibleLoop (approximants j t)) ∧
        ∀ ε > 0, ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ t ∈ Icc a b,
          |DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric (approximants j) t -
            DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ t| < ε)) :
    ContinuousOn (DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ) (Icc a b) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc s b,
        DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.areaIntegratingFactor B.family s t * DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ t ≤
          DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ s +
            ∫ v in s..t, DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.areaIntegratingFactor B.family s v *
              (-2 * Real.pi + (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).areaError B.family.metric (Icc a b) v)) ∧
      (∀ t ∈ Ico a b, ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ, t + h ≤ b →
        (DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ (t + h) -
            DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ t) / h ≤
          -2 * Real.pi - DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.scalarMinimum B.family t * DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ t / 2 +
            (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).areaError B.family.metric (Icc a b) t + ε) := by
  let restrict : ∀ {a' b' : ℝ}, a ≤ a' → a' < b' → b' ≤ b →
      RicciBackground (I := I) (M := M) D a' b' := fun {a' b'} ha' hlt hb' =>
    { family := B.family, smooth := B.smooth, lt := hlt,
      regular := fun t ht => B.regular ⟨le_trans ha' ht.1, le_trans ht.2 hb'⟩,
      equation := B.equation, B₀ := B.B₀, B₁ := B.B₁, B₂ := B.B₂,
      B₀_nonneg := B.B₀_nonneg, B₁_nonneg := B.B₁_nonneg, B₂_nonneg := B.B₂_nonneg,
      ricci_bound := fun t ht p => B.ricci_bound t ⟨le_trans ha' ht.1, le_trans ht.2 hb'⟩ p,
      riemann_bound := fun t ht p =>
        B.riemann_bound t ⟨le_trans ha' ht.1, le_trans ht.2 hb'⟩ p,
      nablaRicci_bound := fun t ht p =>
        B.nablaRicci_bound t ⟨le_trans ha' ht.1, le_trans ht.2 hb'⟩ p }
  obtain ⟨app, happ, hconv, herr, hcl⟩ :=
    hGeneric
  obtain ⟨hctrApp, hAconv⟩ := hcl hctr
  choose exc hexc using fun j => (happ j).2.2
  have hAj : ∀ j : ℕ,
      ContinuousOn (DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric (app j)) (Icc a b) := fun j =>
    continuousOn_loopFamilyLeastArea_of_smoothOn (I := I) (M := M) B (app j) (happ j).1
      (fun t ht => hctrApp j t ht)
  have hdini : ∀ j : ℕ, ∀ v ∈ Ioo a b, v ∉ exc j → ∀ ε > 0, ∃ δ > 0,
      ∀ h ∈ Ioo (0 : ℝ) δ, v + h ≤ b →
      (DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric (app j) (v + h) -
          DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric (app j) v) / h ≤
        -2 * Real.pi - DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.scalarMinimum B.family v *
            DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric (app j) v / 2 +
          (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily (app j)).areaError B.family.metric (Icc a b) v + ε := by
    intro j v hv hvexc ε hε
    have hclosed : IsClosed ((exc j : Set ℝ)) := (exc j).finite_toSet.isClosed
    obtain ⟨δ₀, hδ₀pos, hδ₀⟩ :=
      Metric.mem_nhds_iff.mp ((hclosed.isOpen_compl).mem_nhds (by simpa using hvexc))
    set a' : ℝ := max a (v - δ₀ / 2) with ha'def
    set b' : ℝ := min b (v + δ₀ / 2) with hb'def
    have ha_le : a ≤ a' := le_max_left _ _
    have hb'_le : b' ≤ b := min_le_left _ _
    have hva' : a' < v := by
      rw [ha'def, max_lt_iff]
      exact ⟨hv.1, by linarith only [hδ₀pos]⟩
    have hvb' : v < b' := by
      rw [hb'def, lt_min_iff]
      exact ⟨hv.2, by linarith only [hδ₀pos]⟩
    have ha'b' : a' < b' := lt_trans hva' hvb'
    have hmem_ball : ∀ t ∈ Icc a' b', t ∈ Metric.ball v δ₀ := by
      intro t ht
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      refine ⟨?_, ?_⟩
      · have h1 : v - δ₀ < a' := by
          rw [ha'def, lt_max_iff]
          exact Or.inr (by linarith only [hδ₀pos])
        linarith only [ht.1, h1]
      · have h1 : b' < v + δ₀ := by
          rw [hb'def, min_lt_iff]
          exact Or.inr (by linarith only [hδ₀pos])
        linarith only [ht.2, h1]
    have hemb' : ∀ t ∈ Icc a' b', Topology.IsEmbedding (app j t) := by
      intro t ht
      refine hexc j t ⟨le_trans ha_le ht.1, le_trans ht.2 hb'_le⟩ ?_
      exact fun hc => hδ₀ (hmem_ball t ht) hc
    have hnhd' : Icc a' b' ∈ 𝓝 v := Icc_mem_nhds hva' hvb'
    have hnhd : Icc a b ∈ 𝓝 v := Icc_mem_nhds hv.1 hv.2
    let hB' : RicciBackground (I := I) (M := M) D a' b' := restrict ha_le ha'b' hb'_le
    have hfam : hB'.family = B.family := rfl
    have hsub : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha_le hb'_le
    have hγ' : (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily (app j)).SmoothOn (I := I) (Icc a' b') :=
      (happ j).1.mono (Set.prod_mono (subset_univ _) hsub)
    have hi' : (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily (app j)).ImmersedOn (I := I) (Icc a' b') :=
      fun x t ht => (happ j).2.1 x t (hsub ht)
    have hctr' : ∀ t ∈ Icc a' b', IsContractibleLoop (app j t) :=
      fun t ht => hctrApp j t (hsub ht)
    have hvel : ∀ x : ℝ, (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily (app j)).velocity (I := I) (Icc a' b') x v =
        (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily (app j)).velocity (I := I) (Icc a b) x v := by
      intro x
      simp only [DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.velocity]
      rw [mfderivWithin_of_mem_nhds (I := 𝓘(ℝ, ℝ)) (I' := I) hnhd',
        mfderivWithin_of_mem_nhds (I := 𝓘(ℝ, ℝ)) (I' := I) hnhd]
    have hErr : (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily (app j)).areaError B.family.metric (Icc a' b') v =
        (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily (app j)).areaError B.family.metric (Icc a b) v := by
      simp only [DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.areaError, DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.integral]
      refine intervalIntegral.integral_congr fun x _ => ?_
      have hnv : (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily (app j)).normalVelocityError B.family.metric
            (Icc a' b') x v =
          (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily (app j)).normalVelocityError B.family.metric (Icc a b) x v := by
        simp only [DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.normalVelocityError, hvel x]
      simp only [DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.normSq, hnv]
    have hres := hEmbedded hB' hdim (app j) hγ' hi' hctr' hemb'
    have hv' : v ∈ Ico a' b' := ⟨hva'.le, hvb'⟩
    obtain ⟨δ, hδpos, hδ⟩ := hres v hv' ε hε
    refine ⟨min δ (b' - v), lt_min hδpos (sub_pos.mpr hvb'), fun h hh hb => ?_⟩
    have hhδ : h < δ := lt_of_lt_of_le hh.2 (min_le_left _ _)
    have hhb' : h < b' - v := lt_of_lt_of_le hh.2 (min_le_right _ _)
    have hbbb : v + h ≤ b' := by linarith only [hhb']
    have h1 := hδ h ⟨hh.1, hhδ⟩ hbbb
    rw [hfam, hErr] at h1
    exact h1
  have hconvA : TendstoUniformlyOn
      (fun j => DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric (app j))
      (DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ) atTop (Icc a b) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨j₀, hj₀⟩ := hAconv ε hε
    filter_upwards [Filter.eventually_ge_atTop j₀] with j hj t ht
    rw [Real.dist_eq, abs_sub_comm]
    exact hj₀ j hj t ht
  have hconvF : TendstoUniformlyOn
      (fun j v => -2 * Real.pi +
        (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily (app j)).areaError B.family.metric (Icc a b) v)
      (fun v => -2 * Real.pi +
        (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).areaError B.family.metric (Icc a b) v) atTop (Icc a b) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨j₀, hj₀⟩ := herr ε hε
    filter_upwards [Filter.eventually_ge_atTop j₀] with j hj v hv
    rw [Real.dist_eq]
    have h := hj₀ j hj v hv
    have heq : (-2 * Real.pi +
          (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).areaError B.family.metric (Icc a b) v) -
        (-2 * Real.pi +
          (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily (app j)).areaError B.family.metric (Icc a b) v) =
        (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).areaError B.family.metric (Icc a b) v -
          (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily (app j)).areaError B.family.metric (Icc a b) v := by ring
    rw [heq, abs_sub_comm]
    exact h
  have hdini' : ∀ n : ℕ, ∃ E : Finset ℝ, ∀ v ∈ Ioo a b, v ∉ E → ∀ ε > 0,
      ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ, v + h ≤ b →
        (DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric (app n) (v + h) -
            DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric (app n) v) / h ≤
          -(DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.scalarMinimum B.family v / 2) * DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric (app n) v +
            (-2 * Real.pi +
              (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily (app n)).areaError B.family.metric (Icc a b) v) + ε := by
    intro n
    refine ⟨exc n, fun v hv hvexc ε hε => ?_⟩
    obtain ⟨δ, hδpos, hδ⟩ := hdini n v hv hvexc ε hε
    refine ⟨δ, hδpos, fun h hh hb => ?_⟩
    have h2 : -2 * Real.pi - DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.scalarMinimum B.family v *
          DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric (app n) v / 2 +
          (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily (app n)).areaError B.family.metric (Icc a b) v + ε =
        -(DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.scalarMinimum B.family v / 2) * DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric (app n) v +
          (-2 * Real.pi +
            (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily (app n)).areaError B.family.metric (Icc a b) v) + ε := by
      ring
    exact (hδ h hh hb).trans_eq h2
  have hwindow := DifferentialGeometry.Analysis.ODE.integral_comparison_of_uniform_limit
    (A := fun j => DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric (app j))
    (F := fun j v => -2 * Real.pi +
      (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily (app j)).areaError B.family.metric (Icc a b) v)
    (Ainf := DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ)
    (Finf := fun v => -2 * Real.pi +
      (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).areaError B.family.metric (Icc a b) v)
    (rho := fun v => DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.scalarMinimum B.family v / 2)
    hconvA hconvF hAj
    (fun j => continuousOn_const.add
      (continuousOn_loopFamily_areaError B (app j) (happ j).1 (happ j).2.1))
    ((RicciBackground.continuousOn_scalarMinimum B).div_const 2) hdini'
  have hA : ContinuousOn (DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ) (Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
    intro τ
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨j₀, hj₀⟩ := hAconv (ε / 3) (by linarith only [hε])
    have hcontj : ContinuousAt
        (fun t : Icc a b => DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric (app j₀) t) τ :=
      (continuousOn_iff_continuous_domRestrict.mp (hAj j₀)).continuousAt
    obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hcontj (ε / 3) (by linarith only [hε])
    refine ⟨δ, hδpos, fun t ht => ?_⟩
    have h1 := hδ ht
    have h2 := hj₀ j₀ le_rfl t t.2
    have h3 := hj₀ j₀ le_rfl τ τ.2
    rw [Real.dist_eq] at h1 ⊢
    simp only [Set.domRestrict_apply] at ⊢
    rw [abs_lt] at h1 h2 h3 ⊢
    constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  exact rfs_csf_immersed_area_of_continuousOn_leastArea_of_window (I := I) (M := M) B γ
    hγ hi hA (fun s hs u hu => hwindow s u hs.1 hu.1 hu.2)

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening
