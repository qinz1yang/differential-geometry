module

public import DifferentialGeometry.Geometry.Metric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set
open scoped Manifold ContDiff Topology Interval

namespace DifferentialGeometry.Analysis.Calculus.Variation

theorem exists_const_tail_action_lt_of_continuous
    {L : ℝ → ℝ} {W : ℝ → ℝ → ℝ} {a v : ℝ} (hav : a < v)
    (hL : ContinuousOn L (Ioc a v))
    (hW : ContinuousOn (fun q : ℝ × ℝ => W q.1 q.2) (Ioc a v ×ˢ Ioc a v))
    (hpos : 0 < L v - W v v) :
    ∃ c₀ ∈ Ioo a v, ∀ c ∈ Ioo c₀ v,
      IntervalIntegrable L volume c v ∧
      IntervalIntegrable (fun r => W c r) volume c v ∧
      (∫ r in c..v, W c r) < ∫ r in c..v, L r := by
  classical
  have hFcont : ContinuousWithinAt (fun q : ℝ × ℝ => L q.2 - W q.1 q.2)
      (Ioc a v ×ˢ Ioc a v) (v, v) := by
    have h1on : ContinuousOn (fun q : ℝ × ℝ => L q.2) (Ioc a v ×ˢ Ioc a v) :=
      hL.comp continuous_snd.continuousOn (fun q hq => hq.2)
    have h1 : ContinuousWithinAt (fun q : ℝ × ℝ => L q.2)
        (Ioc a v ×ˢ Ioc a v) (v, v) :=
      h1on.continuousWithinAt ⟨⟨hav, le_rfl⟩, ⟨hav, le_rfl⟩⟩
    have h2 : ContinuousWithinAt (fun q : ℝ × ℝ => W q.1 q.2)
        (Ioc a v ×ˢ Ioc a v) (v, v) :=
      hW.continuousWithinAt ⟨⟨hav, le_rfl⟩, ⟨hav, le_rfl⟩⟩
    exact h1.sub h2
  obtain ⟨U, hU, hUv, hUsub⟩ := mem_nhdsWithin.mp (hFcont.eventually (Ioi_mem_nhds hpos))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU (v, v) hUv
  refine ⟨max (v - ε / 2) ((a + v) / 2), ⟨?_, ?_⟩, ?_⟩
  · have h1 : a < (a + v) / 2 := by linarith
    exact lt_of_lt_of_le h1 (le_max_right _ _)
  · exact max_lt (by linarith) (by linarith)
  · intro c hc
    have hac : a < c := by
      have h1 : a < (a + v) / 2 := by linarith
      have h2 : (a + v) / 2 ≤ c := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hc.1)
      linarith
    have hcv : c < v := hc.2
    have hc_lo : v - ε / 2 < c := lt_of_le_of_lt (le_max_left _ _) hc.1
    have hcIoc : c ∈ Ioc a v := ⟨hac, hcv.le⟩
    have hstrict : ∀ r ∈ Icc c v, W c r < L r := by
      intro r hr
      have hrIoc : r ∈ Ioc a v := ⟨lt_of_lt_of_le hac hr.1, hr.2⟩
      have hmem : (c, r) ∈ Metric.ball ((v, v) : ℝ × ℝ) ε := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        constructor
        · rw [Real.dist_eq, abs_lt]
          constructor <;> linarith
        · rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [hr.1, hr.2]
      have hWmem := hUsub ⟨hball hmem, ⟨hcIoc, hrIoc⟩⟩
      exact sub_pos.mp hWmem
    have hLcont : ContinuousOn L (Icc c v) :=
      hL.mono (fun s hs => ⟨lt_of_lt_of_le hac hs.1, hs.2⟩)
    have hWcont : ContinuousOn (fun r => W c r) (Icc c v) :=
      hW.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun r hr => ⟨hcIoc, ⟨lt_of_lt_of_le hac hr.1, hr.2⟩⟩)
    refine ⟨hLcont.intervalIntegrable_of_Icc hcv.le,
      hWcont.intervalIntegrable_of_Icc hcv.le, ?_⟩
    exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hcv
      hWcont hLcont (fun r hr => (hstrict r (Ioc_subset_Icc_self hr)).le)
      ⟨v, ⟨hcv.le, le_rfl⟩, hstrict v ⟨hcv.le, le_rfl⟩⟩

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [I.Boundaryless] in
theorem exists_const_tail_action_lt
    {g : ℝ → SmoothRiemannianMetric I M} {V : ℝ → M → ℝ} {a v : ℝ} (hav : a < v)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ)
    (hV : ContinuousOn (fun p : ℝ × M => V p.1 p.2) (Icc a v ×ˢ univ))
    (hcont : ContinuousOn (fun s => (1 / 2 : ℝ) *
      (g s).inner (γ s) ((mfderiv% γ s) (1 : ℝ))
        ((mfderiv% γ s) (1 : ℝ)) + V s (γ s)) (Ioc a v))
    (hvel : (mfderiv% γ v) (1 : ℝ) ≠ 0) :
    ∃ c₀ ∈ Ioo a v, ∀ c ∈ Ioo c₀ v,
      IntervalIntegrable (fun s => (1 / 2 : ℝ) *
        (g s).inner (γ s) ((mfderiv% γ s) (1 : ℝ))
          ((mfderiv% γ s) (1 : ℝ)) + V s (γ s)) volume c v ∧
      IntervalIntegrable (fun s => V s (γ c)) volume c v ∧
      (∫ s in c..v, V s (γ c)) <
        ∫ s in c..v, ((1 / 2 : ℝ) *
          (g s).inner (γ s) ((mfderiv% γ s) (1 : ℝ))
            ((mfderiv% γ s) (1 : ℝ)) + V s (γ s)) := by
  classical
  let L : ℝ → ℝ := fun s =>
    (1 / 2 : ℝ) * (g s).inner (γ s) ((mfderiv% γ s) (1 : ℝ))
      ((mfderiv% γ s) (1 : ℝ)) + V s (γ s)
  let W : ℝ → ℝ → ℝ := fun c r => V r (γ c)
  have hL : ContinuousOn L (Ioc a v) := hcont
  have hW : ContinuousOn (fun q : ℝ × ℝ => W q.1 q.2) (Ioc a v ×ˢ Ioc a v) := by
    have hmap : ContinuousOn (fun q : ℝ × ℝ => (q.2, γ q.1)) (Ioc a v ×ˢ Ioc a v) :=
      (continuous_snd.prodMk (hγ.continuous.comp continuous_fst)).continuousOn
    exact hV.comp hmap (fun q hq => ⟨⟨hq.2.1.le, hq.2.2⟩, trivial⟩)
  have hpos : 0 < L v - W v v := by
    have hp := (g v).pos (γ v) ((mfderiv% γ v) (1 : ℝ)) hvel
    simp only [L, W]
    nlinarith
  exact exists_const_tail_action_lt_of_continuous hav hL hW hpos

end DifferentialGeometry.Analysis.Calculus.Variation
