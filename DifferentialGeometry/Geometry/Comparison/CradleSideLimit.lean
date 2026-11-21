module

public import DifferentialGeometry.Geometry.Comparison.CradleSequence
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import DifferentialGeometry.Geometry.Comparison.ModelSide

@[expose] public section

set_option autoImplicit false

open Set Filter Real Metric Topology

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem tendsto_modelSideNegCurvature_deficit_of_cradle_recurrence
    {κ ℓ : ℝ} (hκ : 0 ≤ κ) (hℓ : 0 < ℓ) {a b c α : ℕ → ℝ}
    (hwindow : ∀ n, 0 ≤ a n ∧ a n ≤ b n ∧ 2 * ℓ / 3 ≤ a n + b n ∧ a n + b n < ℓ)
    (hc : ∀ n, 0 ≤ c n ∧ c n ≤ a n + (2 * ℓ / 3 - a n) / 3)
    (harec : ∀ n, a (n + 1) = min (c n) (b n - (2 * ℓ / 3 - a n) / 3))
    (hbrec : ∀ n, b (n + 1) = max (c n) (b n - (2 * ℓ / 3 - a n) / 3))
    (hα : ∀ n, α n ∈ Icc (0 : ℝ) Real.pi)
    (hangle : ∀ n, comparisonAngleNegCurvature κ (a n)
      ((2 * ℓ / 3 - a n) / 3) (c n) ≤ α n) :
    Tendsto (fun n => a n + b n - modelSideNegCurvature κ (a n) (b n) (α n)) atTop (𝓝 0) := by
  have hmodel := tendsto_comparisonAngleNegCurvature_pi_of_cradle_recurrence
    hκ hℓ hwindow hc harec hbrec
  have hαlim : Tendsto α atTop (𝓝 Real.pi) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hmodel tendsto_const_nhds hangle (fun n => (hα n).2)
  apply tendsto_modelSideNegCurvature_deficit_of_angle_pi (L := ℓ) hκ _ hαlim
  apply Eventually.of_forall
  intro n
  have hn := hwindow n
  exact ⟨⟨hn.1, by linarith [hn.2.1, hn.2.2.2]⟩,
    ⟨hn.1.trans hn.2.1, by linarith [hn.2.2.2]⟩, hα n⟩

theorem le_modelSideNegCurvature_of_cradle_recurrence
    {κ ℓ D : ℝ} (hκ : 0 ≤ κ) (hℓ : 0 < ℓ) {a b c α : ℕ → ℝ}
    (hwindow : ∀ n, 0 ≤ a n ∧ a n ≤ b n ∧ 2 * ℓ / 3 ≤ a n + b n ∧ a n + b n < ℓ)
    (hc : ∀ n, 0 ≤ c n ∧ c n ≤ a n + (2 * ℓ / 3 - a n) / 3)
    (harec : ∀ n, a (n + 1) = min (c n) (b n - (2 * ℓ / 3 - a n) / 3))
    (hbrec : ∀ n, b (n + 1) = max (c n) (b n - (2 * ℓ / 3 - a n) / 3))
    (hα : ∀ n, α n ∈ Icc (0 : ℝ) Real.pi)
    (hangle : ∀ n, comparisonAngleNegCurvature κ (a n)
      ((2 * ℓ / 3 - a n) / 3) (c n) ≤ α n)
    (hmono : Antitone (fun n => modelSideNegCurvature κ (a n) (b n) (α n)))
    (hD : ∀ n, D ≤ a n + b n) :
    ∀ n, D ≤ modelSideNegCurvature κ (a n) (b n) (α n) := by
  have hlim := tendsto_modelSideNegCurvature_deficit_of_cradle_recurrence
    hκ hℓ hwindow hc harec hbrec hα hangle
  intro N
  have hle : D - modelSideNegCurvature κ (a N) (b N) (α N) ≤ 0 := by
    apply ge_of_tendsto hlim
    apply eventually_atTop.mpr
    refine ⟨N, ?_⟩
    intro n hn
    linarith [hmono hn, hD n]
  linarith

end DifferentialGeometry.Geometry.Comparison.Toponogov

section
open Set Real

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem le_modelSideNegCurvature_of_cradle_steps
    {Q : Type*} {κ ℓ D : ℝ} (hκ : 0 ≤ κ) (hℓ : 0 < ℓ) (a b α : Q → ℝ)
    (hwindow : ∀ q, modelSideNegCurvature κ (a q) (b q) (α q) < D →
      0 ≤ a q ∧ a q ≤ b q ∧ 2 * ℓ / 3 ≤ a q + b q ∧ a q + b q < ℓ)
    (hα : ∀ q, α q ∈ Icc (0 : ℝ) Real.pi)
    (hD : ∀ q, D ≤ a q + b q)
    (hstep : ∀ q, modelSideNegCurvature κ (a q) (b q) (α q) < D →
      ∃ q' c, 0 ≤ c ∧ c ≤ a q + (2 * ℓ / 3 - a q) / 3 ∧
        a q' = min c (b q - (2 * ℓ / 3 - a q) / 3) ∧
        b q' = max c (b q - (2 * ℓ / 3 - a q) / 3) ∧
        modelSideNegCurvature κ (a q') (b q') (α q') ≤
          modelSideNegCurvature κ (a q) (b q) (α q) ∧
        comparisonAngleNegCurvature κ (a q) ((2 * ℓ / 3 - a q) / 3) c ≤ α q) :
    ∀ q, D ≤ modelSideNegCurvature κ (a q) (b q) (α q) := by
  classical
  intro q
  by_contra hn
  have hbad : modelSideNegCurvature κ (a q) (b q) (α q) < D := lt_of_not_ge hn
  let B := {q : Q // modelSideNegCurvature κ (a q) (b q) (α q) < D}
  have hs : ∀ z : B, ∃ z' : B, ∃ c, 0 ≤ c ∧ c ≤ a z.val + (2 * ℓ / 3 - a z.val) / 3 ∧
      a z'.val = min c (b z.val - (2 * ℓ / 3 - a z.val) / 3) ∧
      b z'.val = max c (b z.val - (2 * ℓ / 3 - a z.val) / 3) ∧
      modelSideNegCurvature κ (a z'.val) (b z'.val) (α z'.val) ≤
        modelSideNegCurvature κ (a z.val) (b z.val) (α z.val) ∧
      comparisonAngleNegCurvature κ (a z.val) ((2 * ℓ / 3 - a z.val) / 3) c ≤ α z.val := by
    intro z
    obtain ⟨z', c, hc, hcb, ha, hb, hm, hangle⟩ := hstep z.val z.property
    exact ⟨⟨z', hm.trans_lt z.property⟩, c, hc, hcb, ha, hb, hm, hangle⟩
  choose f c hc hcb ha hb hm hangle using hs
  let u : ℕ → B := fun n => Nat.rec ⟨q, hbad⟩ (fun _ z => f z) n
  have hsucc (n : ℕ) : u (n + 1) = f (u n) := rfl
  have hmono : Antitone (fun n => modelSideNegCurvature κ
      (a (u n).val) (b (u n).val) (α (u n).val)) := by
    apply antitone_nat_of_succ_le
    intro n
    rw [hsucc]
    exact hm (u n)
  have hbound := le_modelSideNegCurvature_of_cradle_recurrence hκ hℓ
    (a := fun n => a (u n).val) (b := fun n => b (u n).val)
    (c := fun n => c (u n)) (α := fun n => α (u n).val)
    (fun n => hwindow (u n).val (u n).property)
    (fun n => ⟨hc (u n), hcb (u n)⟩)
    (fun n => by rw [hsucc]; exact ha (u n))
    (fun n => by rw [hsucc]; exact hb (u n))
    (fun n => hα (u n).val) (fun n => hangle (u n)) hmono (fun n => hD (u n).val)
  exact (not_lt_of_ge (hbound 0)) hbad

end DifferentialGeometry.Geometry.Comparison.Toponogov
end
