import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import DifferentialGeometry.Topology.Manifold.FiberHeightCoordinate
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.PartialDiffeomorph
import DifferentialGeometry.Analysis.Integration.ImproperIntegral
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Topology.Manifold.OpenGraphStraightening

set_option autoImplicit false

noncomputable section

open Set Filter Function MeasureTheory
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse

theorem exists_lt_add_integral_weight {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {c H : ℝ} (hcH : c < H)
    (hpos : ∀ s < H, 0 < g s) (hH : g H = 0) (B : ℝ) :
    ∃ u, c ≤ u ∧ u < H ∧
      B < c + ∫ s in c..u, (1 + Real.smoothTransition (s - c) / g s) := by
  set w : ℝ → ℝ := fun s => 1 + Real.smoothTransition (s - c) / g s with hw
  set s₀ := (c + H) / 2 with hs₀
  have hcs₀ : c < s₀ := by rw [hs₀]; linarith
  have hs₀H : s₀ < H := by rw [hs₀]; linarith
  have hdiv := DifferentialGeometry.Analysis.intervalIntegral_tendsto_atTop_inv_of_contDiffOn
    hg hcH hpos hH
  have hgc : ContinuousOn (fun s => (g s)⁻¹) (Iio H) :=
    (hg.continuous.continuousOn.mono (subset_univ _)).inv₀
      (fun s hs => (hpos s hs).ne')
  have hint : ∀ a b : ℝ, a < H → b < H →
      IntervalIntegrable (fun s => (g s)⁻¹) volume a b := by
    intro a b ha hb
    refine (hgc.mono ?_).intervalIntegrable
    intro s hs
    rcases le_total a b with hab | hab
    · rw [uIcc_of_le hab] at hs
      exact lt_of_le_of_lt hs.2 hb
    · rw [uIcc_of_ge hab] at hs
      exact lt_of_le_of_lt hs.2 ha
  have hshift : Tendsto (fun u => ∫ s in s₀..u, (g s)⁻¹) (𝓝[<] H) atTop := by
    have hsub : Tendsto
        (fun u => (∫ s in c..u, (g s)⁻¹) + (-(∫ s in c..s₀, (g s)⁻¹)))
        (𝓝[<] H) atTop :=
      tendsto_atTop_add_const_right _ _ hdiv
    refine hsub.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hs₀H), self_mem_nhdsWithin]
      with u hu huH
    change s₀ < u at hu
    change u < H at huH
    have h1 := hint c s₀ hcH hs₀H
    have h2 := hint s₀ u hs₀H huH
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    ring
  set κ := Real.smoothTransition (s₀ - c) with hκ
  have hκpos : 0 < κ := Real.smoothTransition.pos_of_pos (by linarith)
  have hlarge : Tendsto (fun u => c + κ * ∫ s in s₀..u, (g s)⁻¹)
      (𝓝[<] H) atTop := by
    have h1 : Tendsto (fun u => κ * ∫ s in s₀..u, (g s)⁻¹) (𝓝[<] H) atTop :=
      hshift.const_mul_atTop hκpos
    simpa only [add_comm] using tendsto_atTop_add_const_right _ c h1
  have hwc : ContinuousOn w (Iio H) := by
    refine continuousOn_const.add ?_
    refine ContinuousOn.div ?_ hg.continuous.continuousOn fun s hs => (hpos s hs).ne'
    exact (Real.smoothTransition.continuous.comp (continuous_id.sub continuous_const)).continuousOn
  have hintw : ∀ a b : ℝ, a < H → b < H → IntervalIntegrable w volume a b := by
    intro a b ha hb
    refine (hwc.mono ?_).intervalIntegrable
    intro s hs
    rcases le_total a b with hab | hab
    · rw [uIcc_of_le hab] at hs
      exact lt_of_le_of_lt hs.2 hb
    · rw [uIcc_of_ge hab] at hs
      exact lt_of_le_of_lt hs.2 ha
  have hbound : ∀ᶠ u in 𝓝[<] H,
      c + κ * ∫ s in s₀..u, (g s)⁻¹ ≤ c + ∫ s in c..u, w s := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hs₀H), self_mem_nhdsWithin]
      with u hs₀u huH
    change s₀ < u at hs₀u
    change u < H at huH
    have hmono : (∫ s in s₀..u, κ * (g s)⁻¹) ≤ ∫ s in s₀..u, w s := by
      refine intervalIntegral.integral_mono_on hs₀u.le ?_ (hintw s₀ u hs₀H huH) ?_
      · refine (hgc.mono ?_).intervalIntegrable.const_mul κ
        intro s hs
        rw [uIcc_of_le hs₀u.le] at hs
        exact lt_of_le_of_lt hs.2 huH
      · intro s hs
        have hsH : s < H := lt_of_le_of_lt hs.2 huH
        have hgs : 0 < g s := hpos s hsH
        have hχ : κ ≤ Real.smoothTransition (s - c) :=
          Real.smoothTransition.monotone (by linarith [hs.1])
        have h1 : κ / g s ≤ Real.smoothTransition (s - c) / g s :=
          div_le_div_of_nonneg_right hχ hgs.le
        calc
          κ * (g s)⁻¹ = κ / g s := by ring
          _ ≤ Real.smoothTransition (s - c) / g s := h1
          _ ≤ w s := by
            rw [hw]
            linarith
    have hsplit : (∫ s in c..u, w s) = (∫ s in c..s₀, w s) + ∫ s in s₀..u, w s :=
      (intervalIntegral.integral_add_adjacent_intervals (hintw c s₀ hcH hs₀H)
        (hintw s₀ u hs₀H huH)).symm
    have hnonneg : 0 ≤ ∫ s in c..s₀, w s := by
      refine intervalIntegral.integral_nonneg hcs₀.le ?_
      intro s hs
      have hsH : s < H := lt_of_le_of_lt hs.2 hs₀H
      rw [hw]
      have hgs : 0 < g s := hpos s hsH
      have hχ : 0 ≤ Real.smoothTransition (s - c) / g s :=
        div_nonneg (Real.smoothTransition.nonneg _) hgs.le
      linarith
    calc
      c + κ * ∫ s in s₀..u, (g s)⁻¹
          = c + ∫ s in s₀..u, κ * (g s)⁻¹ := by
        rw [intervalIntegral.integral_const_mul]
      _ ≤ c + ∫ s in s₀..u, w s := by gcongr
      _ ≤ c + ∫ s in c..u, w s := by
        rw [hsplit]
        linarith
  have hlarge' : Tendsto (fun u => c + ∫ s in c..u, w s) (𝓝[<] H) atTop :=
    tendsto_atTop_mono' _ hbound hlarge
  have hev : ∀ᶠ u in 𝓝[<] H, B < c + ∫ s in c..u, w s ∧ c < u ∧ u < H := by
    filter_upwards [hlarge'.eventually_gt_atTop B,
      nhdsWithin_le_nhds (Ioi_mem_nhds hcH), self_mem_nhdsWithin] with u hB hcu huH
    exact ⟨hB, hcu, huH⟩
  obtain ⟨u, hBu, hcu, huH⟩ := hev.exists
  exact ⟨u, hcu.le, huH, by simpa only [hw] using hBu⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {HX : Type*} [TopologicalSpace HX] {J : ModelWithCorners ℝ F HX}
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]

theorem exists_openSubgraph_heightCoordinate [FiniteDimensional ℝ F] [J.Boundaryless]
    [IsManifold J ∞ X] [CompactSpace X] [T2Space X] {c : ℝ} (h : X → ℝ) (hh : Continuous h)
    (hch : ∀ x, c < h x) :
    ∃ Φ : PartialDiffeomorph (J.prod 𝓘(ℝ, ℝ)) (J.prod 𝓘(ℝ, ℝ)) (X × ℝ) (X × ℝ) ∞,
      Φ.source = {z | z.2 < h z.1} ∧ Φ.target = univ ∧ (∀ z, (Φ z).1 = z.1) ∧
      (∀ z, z.2 ≤ c → Φ z = z) ∧ ∀ x, StrictMonoOn (fun u => (Φ (x, u)).2) (Iio (h x)) := by
  exact DifferentialGeometry.Topology.exists_partialDiffeomorph_openSubgraph_prod
    (J := J) h hh hch

theorem exists_openGraph_straightening [FiniteDimensional ℝ F] [J.Boundaryless]
    [IsManifold J ∞ X] [CompactSpace X] [T2Space X] {a c r : ℝ} (hac : a < c) (hcr : c < r)
    (h : X → ℝ) (hh : Continuous h) (hch : ∀ x, c < h x) :
    ∃ P : PartialDiffeomorph (J.prod 𝓘(ℝ, ℝ)) (J.prod 𝓘(ℝ, ℝ)) (X × ℝ) (X × ℝ) ∞,
      P.source = {z | a < z.2 ∧ z.2 < r} ∧ P.target = {z | a < z.2 ∧ z.2 < h z.1} ∧
      (∀ z ∈ P.source, (P z).1 = z.1) ∧ (∀ z ∈ P.source, z.2 ≤ c → P z = z) ∧
      ∀ x, StrictMonoOn (fun u => (P (x, u)).2) (Ioo a r) := by
  exact DifferentialGeometry.Topology.exists_partialDiffeomorph_openGraph_band
    (J := J) hac hcr h hh hch

end DifferentialGeometry.Geometry.Collapse

end
