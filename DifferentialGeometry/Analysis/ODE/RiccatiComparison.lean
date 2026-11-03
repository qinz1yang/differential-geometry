module

public import DifferentialGeometry.Analysis.ODE.BackwardBarrier

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Analysis.ODE

theorem le_inv_sub_of_derivWithin_le_sq
    {f θ : ℝ → ℝ} {a b M β C : ℝ} (hab : a ≤ b) (hC : 0 < C) (hβ : 0 < β)
    (hβM : β * M < 1) (hcont : ContinuousOn f (Icc a b))
    (hdiff : ∀ t ∈ Ioo a b, DifferentiableAt ℝ f t)
    (hD : ∀ t ∈ Ioo a b, θ t < f t → |derivWithin f (Iic t) t| ≤ C * f t ^ 2)
    (hθ : ∀ t ∈ Ioo a b, θ t ≤ M) (hden : 0 < β - 2 * C * (b - a))
    (hb : f b < β⁻¹) :
    ∀ t ∈ Icc a b, f t ≤ (β - 2 * C * (b - t))⁻¹ := by
  intro t ht
  by_cases htb : t = b
  · rw [htb]
    simpa using hb.le
  have htb' : t < b := lt_of_le_of_ne ht.2 htb
  have hab' : a < b := lt_of_le_of_lt ht.1 htb'
  have hmem : Icc a b ∈ 𝓝[<] b := Icc_mem_nhdsLT hab'
  have hT : Tendsto f (𝓝[<] b) (𝓝 (f b)) :=
    ((hcont b ⟨hab, le_rfl⟩).tendsto).mono_left (nhdsWithin_le_of_mem hmem)
  obtain ⟨b', hb1, hb2⟩ := ((hT.eventually (gt_mem_nhds hb)).and (Ioo_mem_nhdsLT htb')).exists
  have hb'b : b' < b := hb2.2
  have hden' : 0 < β - 2 * C * (0 + (b' - a)) := by
    have : 2 * C * (0 + (b' - a)) ≤ 2 * C * (b - a) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hbar := DifferentialGeometry.RicciFlow.LongTime.backward_barrier
    (f := f) (c := a) (b := b') (M := M) (C := C) (β := β) (σ0 := 0)
    hC hβ hβM le_rfl hden'
    (hcont.mono (Icc_subset_Icc_right hb'b.le))
    (fun s hs => (hdiff s ⟨hs.1, lt_of_le_of_lt hs.2 hb'b⟩).differentiableWithinAt)
    (fun s hs hMs => hD s ⟨hs.1, lt_of_le_of_lt hs.2 hb'b⟩
      (lt_of_le_of_lt (hθ s ⟨hs.1, lt_of_le_of_lt hs.2 hb'b⟩) hMs))
    (by simpa using hb1.le)
  have h1 := hbar t ⟨ht.1, hb2.1.le⟩
  refine h1.trans ?_
  have hdent : 0 < β - 2 * C * (b - t) := by
    have : 2 * C * (b - t) ≤ 2 * C * (b - a) :=
      mul_le_mul_of_nonneg_left (by linarith [ht.1]) (by positivity)
    linarith
  apply inv_anti₀ hdent
  have : 2 * C * (0 + (b' - t)) ≤ 2 * C * (b - t) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

end DifferentialGeometry.Analysis.ODE
