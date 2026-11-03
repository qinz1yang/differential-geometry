module

public import Mathlib.Topology.Order.IntermediateValue
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.WindowGluing
public import DifferentialGeometry.Analysis.ODE.Uniqueness.Interval

@[expose] public section

open Set
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

theorem curveShorteningLocalUniqueness_of_short_time
    {D : RealTimeInterval} {a b : ℝ}
    (B : SmoothMetricWindow (I := I) (M := M) D a b)
    (hshort : ∀ (s T : ℝ), a ≤ s → s < T → T ≤ b →
      ∀ c₁ c₂ : CurveMap M,
        c₁.IsSolutionOn B.family.metric (Icc s T) →
        c₂.IsSolutionOn B.family.metric (Icc s T) →
        (∀ z, c₁ z s = c₂ z s) →
        ∃ δ > 0, ∀ z t, t ∈ Icc s (min T (s + δ)) → c₁ z t = c₂ z t) :
    curveShorteningLocalUniqueness (I := I) (M := M) B := by
  intro s t₁ t₂ has _ _ hb₁ _ c₁ c₂ hc₁ hc₂ h₀
  let L := min t₁ t₂
  have hLt₁ : L ≤ t₁ := min_le_left t₁ t₂
  have hLt₂ : L ≤ t₂ := min_le_right t₁ t₂
  have hLb : L ≤ b := hLt₁.trans hb₁
  have hcont (c : CurveMap M) {T : ℝ}
      (hc : c.SmoothOn (I := I) (Icc s T)) (hLT : L ≤ T) :
      ContinuousOn (fun t => fun z => c z t) (Icc s L) := by
    apply continuousOn_pi.2
    intro z
    obtain ⟨x, -, hx⟩ := AddCircle.eq_coe_Ico (p := (1 : ℝ)) z
    rw [← hx]
    exact (c.time_slice_contMDiffOn (Icc s T) hc x).continuousOn.mono
      (Icc_subset_Icc le_rfl hLT)
  have hlocal : ∀ t ∈ Icc s L, (fun z => c₁ z t) = (fun z => c₂ z t) →
      ∃ δ > 0, ∀ τ ∈ Icc t (min L (t + δ)),
        (fun z => c₁ z τ) = (fun z => c₂ z τ) := by
    intro t ht hagree
    rcases eq_or_lt_of_le ht.2 with htL | htLt
    · refine ⟨1, one_pos, fun τ hτ => ?_⟩
      have hmin : min L (t + 1) = L := by
        rw [htL]
        exact min_eq_left (by linarith)
      have hτL : τ = L := le_antisymm (by simpa [hmin] using hτ.2) (by simpa [htL] using hτ.1)
      subst τ
      simpa [htL] using hagree
    · have hrestrict₁ : c₁.IsSolutionOn B.family.metric (Icc t L) :=
        hc₁.mono_Icc ht.1 hLt₁ htLt
      have hrestrict₂ : c₂.IsSolutionOn B.family.metric (Icc t L) :=
        hc₂.mono_Icc ht.1 hLt₂ htLt
      obtain ⟨δ, hδ, hagree'⟩ :=
        hshort t L (has.trans ht.1) htLt hLb c₁ c₂ hrestrict₁ hrestrict₂
          (fun z => congrFun hagree z)
      exact ⟨δ, hδ, fun τ hτ => funext fun z => hagree' z τ hτ⟩
  have hEq := DifferentialGeometry.Analysis.eqOn_Icc_of_local_forward_eq
    (u := fun t => fun z => c₁ z t) (v := fun t => fun z => c₂ z t)
    (hcont c₁ hc₁.smooth hLt₁) (hcont c₂ hc₂.smooth hLt₂) (funext h₀) hlocal
  intro z t ht
  exact congrFun (hEq ht) z

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening
