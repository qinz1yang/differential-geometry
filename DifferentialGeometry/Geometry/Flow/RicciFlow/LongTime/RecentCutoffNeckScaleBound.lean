module

public import DifferentialGeometry.Analysis.Estimates.ScaleArithmetic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CapBirthBudgetLateThreshold
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LocalSeparation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SeparationRadius

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open scoped NNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

def recentThr {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : Surgery.Topology.CutoffParameters}
    {records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q}
    (hrcs : DifferentialGeometry.RicciFlow.LongTime.RecentCutoffSupply records) (n : ℕ) : ℝ :=
  Classical.choose (hrcs (1 / (2 * ((n : ℝ) + 1))) (by positivity))

theorem j6_of_recent_seq {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : Surgery.Topology.CutoffParameters}
    (records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q)
    (hrcs : DifferentialGeometry.RicciFlow.LongTime.RecentCutoffSupply records)
    (hanti : AntitoneOn q.neckRadius (Ici 0)) (hδq : Tendsto q.delta atTop (𝓝 0))
    (ind : ℕ → ℕ) {T₀ c σ L R Tn Tno : ℕ → ℝ}
    (hTr : ∀ n, recentThr hrcs n ≤ T₀ n)
    (hT₀Λ : ∀ n, lateLambdaThr q hδq ≤ T₀ n) (hseed : ∀ n, T₀ n ≤ Tno n)
    (hc : ∀ n, 0 < c n) (hTno : ∀ n, Tno n = c n * Tn n) (hTno0 : ∀ n, 0 ≤ Tno n)
    (h2c : ∀ n, 2 * c n < Tno n) (hroom : ∀ n, Tn n - 1 ^ 2 / 2 ≤ σ n - L n ^ 2 / R n)
    (hRr : ∀ n : ℕ, (n : ℝ) + 1 ≤ R n) (hRρ' : ∀ n, R n ≤ c n * (q.neckRadius (Tno n) ^ 2)⁻¹)
    {p : ℕ → Surgery.Topology.CutoffParameters}
    (recordsK : ∀ n (i : Fin (F.tower.history (ind n)).eventCount),
      max (T₀ n) (c n * (σ n - L n / R n)) ≤ (F.tower.history (ind n)).time i.succ →
        Surgery.Topology.GeometricCutoffRecord (F.tower.history (ind n)).toHistory i (p n))
    (hsc : ∀ n i hi b, ((recordsK n i hi).static b).neck.scale =
      ((records (ind n) i).static b).neck.scale) :
    ∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * max (((n : ℝ) + 1) / c n)
      (max (((n : ℝ) + 1) / c n) (q.neckRadius (Tno n) ^ 2)⁻¹) ≤
      ((recordsK n i hi).static b).neck.scale := by
  intro n i hi b
  rw [hsc n i hi b, ← max_assoc, max_self]
  have hN : (0 : ℝ) < (n : ℝ) + 1 := Nat.cast_add_one_pos n
  have hR1 : 1 ≤ R n := by
    have := hRr n
    have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hR0 : 0 < R n := lt_of_lt_of_le one_pos hR1
  have hTn : Tn n = Tno n / c n := by
    rw [hTno n]; field_simp [(hc n).ne']
  have hlate : Tno n ≤ 2 * max (T₀ n) (c n * (σ n - L n / R n)) := by
    have := late_of_Ldomain (hc n) hTn (h2c n) hR1 (hroom n)
      (le_max_right (T₀ n) (c n * (σ n - L n / R n)))
    linarith
  have hsel : R n ≤ c n / q.neckRadius (Tno n) ^ 2 := by
    rw [div_eq_mul_inv]; exact hRρ' n
  have hρc : q.neckRadius (Tno n) ^ 2 ≤ c n / ((n : ℝ) + 1) :=
    DifferentialGeometry.Analysis.sq_le_div_of_le_div_of_le (q.neckRadius_pos _ (hTno0 n)) hR0 hN hsel (hRr n)
  set η : ℝ := 1 / (2 * ((n : ℝ) + 1)) with hηdef
  have hηpos : 0 < η := by positivity
  have hηN : 2 * η ^ 2 * ((n : ℝ) + 1) ≤ 1 := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have heq : 2 * η ^ 2 * ((n : ℝ) + 1) = 1 / (2 * ((n : ℝ) + 1)) := by
      rw [hηdef]; field_simp
    rw [heq, div_le_one (by positivity)]
    linarith
  obtain ⟨-, hrec⟩ := Classical.choose_spec (hrcs η (by positivity))
  have hTr' : recentThr hrcs n ≤ Tno n := (hTr n).trans (hseed n)
  have key := retained_boundary_scale_ge_of_recent_window (H := F.tower.history (ind n)) (p := q)
    (T₀ := max (T₀ n) (c n * (σ n - L n / R n))) (σ := Tno n) (N := (n : ℝ) + 1) (c := c n)
    (Tr := recentThr hrcs n) (η := η)
    (fun i' _ => records (ind n) i') hanti (hTno0 n) hN (hc n) hρc hlate hηpos.le hηN hTr'
    (fun i' _ t ht hm h => hrec t ht (ind n) i' hm h)
    (fun i' hi' => lateLambda_of_thr q hδq
      ((hT₀Λ n).trans ((le_max_left _ _).trans hi'))) i hi b
  exact key

end DifferentialGeometry.RicciFlow.LongTime
