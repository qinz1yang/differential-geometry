module

public import DifferentialGeometry.Analysis.ODE.Gronwall.EnergyHierarchy

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped BigOperators

open DifferentialGeometry.Analysis.ODE

namespace DifferentialGeometry.Analysis.Parabolic

theorem weightedEnergy_hasDerivWithinAt {ι : Type*} (s : Finset ι)
    (w w' : ι → ℝ) (u F : ℝ → ι → ℝ) (lambda : ι → ℝ) {t : ℝ}
    (hu : ∀ j ∈ s, HasDerivWithinAt (fun r => u r j)
      (-(lambda j) * u t j + F t j) (Set.Ici t) t)
    (hw : ∀ j ∈ s, w' j = (1 + lambda j) * w j) :
    HasDerivWithinAt (fun r => ∑ j ∈ s, w j * (u r j) ^ 2)
      (-2 * ∑ j ∈ s, w' j * (u t j) ^ 2 +
        2 * ∑ j ∈ s, w j * (u t j) ^ 2 +
        2 * ∑ j ∈ s, w j * (u t j * F t j)) (Set.Ici t) t := by
  have hterm : ∀ j ∈ s, HasDerivWithinAt (fun r => w j * (u r j) ^ 2)
      (w j * (2 * u t j * (-(lambda j) * u t j + F t j))) (Set.Ici t) t := by
    intro j hj
    have h := (hu j hj).fun_pow 2
    have hm := h.const_mul (w j)
    simpa only [pow_one, Nat.reduceSub, Nat.cast_ofNat, mul_assoc, mul_left_comm, mul_comm] using hm
  have hsum := HasDerivWithinAt.fun_sum (u := s) hterm
  convert hsum using 1
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have h := hw j hj
  rw [h]
  ring_nf

private theorem energyHierarchy_perScale_bound
    {T c : ℝ} {C : ℕ → ℝ} {Mk Mk' : ℕ → ℝ → ℝ} {seed B0 : ℕ → ℝ}
    (hc : 0 < c) (hC : ∀ k, 0 ≤ C k)
    (hMnonneg : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ Mk k t)
    (hcont : ∀ k, ContinuousOn (Mk k) (Set.Icc (0 : ℝ) T))
    (hderiv : ∀ k, ∀ t ∈ Set.Ico (0 : ℝ) T, HasDerivWithinAt (Mk k) (Mk' k t) (Set.Ici t) t)
    (hdiss : ∀ k, ∀ t ∈ Set.Ico (0 : ℝ) T,
      Mk' k t ≤ -c * (Mk (k + 1) t) + C k * (Mk k t) + seed k * Real.sqrt (Mk k t))
    (hinit : ∀ k, Mk k 0 ≤ B0 k) :
    ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) T,
      Mk k t ≤ gronwallBound (B0 k) (C k + 1) ((seed k) ^ 2 / 4) T := by
  intro k
  have hf' : ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ r, Mk' k t < r →
      ∃ᶠ z in 𝓝[>] t, (z - t)⁻¹ * (Mk k z - Mk k t) < r := by
    intro t ht r hr
    have := (hderiv k t ht).liminf_right_slope_le hr
    refine this.mono ?_
    intro z hz
    rwa [slope_def_field, div_eq_inv_mul] at hz
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) T,
      Mk' k t ≤ (C k + 1) * Mk k t + (seed k) ^ 2 / 4 := by
    intro t ht
    have htIcc : t ∈ Set.Icc (0 : ℝ) T := Set.Ico_subset_Icc_self ht
    have hMt : 0 ≤ Mk k t := hMnonneg k t htIcc
    have hMt1 : 0 ≤ Mk (k + 1) t := hMnonneg (k + 1) t htIcc
    have hneg : -c * (Mk (k + 1) t) ≤ 0 := by
      have : 0 ≤ c * (Mk (k + 1) t) := mul_nonneg hc.le hMt1
      linarith
    have hdiss' := hdiss k t ht
    have hyoung : seed k * Real.sqrt (Mk k t) ≤ (seed k) ^ 2 / 4 + Mk k t :=
      mul_sqrt_le_sq_div_four_add (seed k) hMt
    nlinarith [hneg, hdiss', hyoung]
  intro t htIcc
  have hgron := le_gronwallBound_of_liminf_deriv_right_le (a := 0) (b := T)
    (hcont k) hf' (by simpa using hinit k) hbound
  have hKnn : (0 : ℝ) ≤ C k + 1 := by linarith [hC k]
  have hεnn : (0 : ℝ) ≤ (seed k) ^ 2 / 4 := by positivity
  have hB0nn : 0 ≤ B0 k :=
    le_trans (hMnonneg k 0 ⟨le_refl 0, htIcc.1.trans htIcc.2⟩) (hinit k)
  have hmono : gronwallBound (B0 k) (C k + 1) ((seed k) ^ 2 / 4) (t - 0) ≤
      gronwallBound (B0 k) (C k + 1) ((seed k) ^ 2 / 4) T := by
    have hle : (t - 0) ≤ T := by simpa using htIcc.2
    exact gronwallBound_mono (δ := B0 k) (K := C k + 1) (ε := (seed k) ^ 2 / 4)
      hB0nn hεnn hKnn hle
  calc Mk k t ≤ gronwallBound (B0 k) (C k + 1) ((seed k) ^ 2 / 4) (t - 0) := hgron t htIcc
    _ ≤ gronwallBound (B0 k) (C k + 1) ((seed k) ^ 2 / 4) T := hmono


theorem weightedEnergy_deriv_identity {ι : Type*} (s : Finset ι)
    (w w' : ι → ℝ) (u F : ι → ℝ) (lambda : ι → ℝ)
    (hw : ∀ j ∈ s, w' j = (1 + lambda j) * w j) :
    (∑ j ∈ s, w j * (2 * u j * (-(lambda j) * u j + F j))) =
      -2 * ∑ j ∈ s, w' j * (u j) ^ 2 +
        2 * ∑ j ∈ s, w j * (u j) ^ 2 +
        2 * ∑ j ∈ s, w j * (u j * F j) := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have h := hw j hj
  rw [h]
  ring_nf

theorem galerkinEnergy_uniform_bound {ι : Type*}
    {U Fseq : ℕ → ℝ → ι → ℝ} {sseq : ℕ → Finset ι}
    {lambda : ι → ℝ} {w : ι → ℝ → ℝ}
    {T σ0 Cδ : ℝ} {Cmid seed B0 : ℕ → ℝ}
    (_hlambda : ∀ i, 0 ≤ lambda i)
    (hw0 : ∀ i σ, 0 ≤ w i σ)
    (hw : ∀ i σ, w i (σ + 1) = (1 + lambda i) * w i σ)
    (hCδ : Cδ < 2) (hCmid : ∀ k, 0 ≤ Cmid k)
    (hcont : ∀ N, ∀ i ∈ sseq N,
      ContinuousOn (fun t => U N t i) (Set.Icc (0 : ℝ) T))
    (hderiv : ∀ N, ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ i ∈ sseq N,
      HasDerivWithinAt (fun r => U N r i)
        (-(lambda i) * U N t i + Fseq N t i) (Set.Ici t) t)
    (hclosure : ∀ (N : ℕ) (k : ℕ), ∀ t ∈ Set.Ico (0 : ℝ) T,
      2 * ∑ i ∈ sseq N, w i (σ0 + (k : ℝ)) * (U N t i * Fseq N t i) ≤
        Cδ * (∑ i ∈ sseq N, w i (σ0 + (k : ℝ) + 1) * (U N t i) ^ 2) +
          Cmid k * (∑ i ∈ sseq N, w i (σ0 + (k : ℝ)) * (U N t i) ^ 2) +
          seed k * Real.sqrt (∑ i ∈ sseq N, w i (σ0 + (k : ℝ)) * (U N t i) ^ 2))
    (hinit : ∀ (N : ℕ) (k : ℕ),
      ∑ i ∈ sseq N, w i (σ0 + (k : ℝ)) * (U N 0 i) ^ 2 ≤ B0 k) :
    ∀ k : ℕ, ∃ Bound, ∀ N t, t ∈ Set.Icc (0 : ℝ) T →
      ∑ i ∈ sseq N, w i (σ0 + (k : ℝ)) * (U N t i) ^ 2 ≤ Bound := by
  intro k
  refine ⟨gronwallBound (B0 k) ((Cmid k + 2) + 1) ((seed k) ^ 2 / 4) T, ?_⟩
  intro N t ht
  let σk : ℝ := σ0 + (k : ℝ)
  let M : ℕ → ℝ → ℝ := fun n s =>
    ∑ i ∈ sseq N, w i (σk + (n : ℝ)) * (U N s i) ^ 2
  let M' : ℕ → ℝ → ℝ := fun n s =>
    -2 * M (n + 1) s + 2 * M n s +
      2 * ∑ i ∈ sseq N, w i (σk + (n : ℝ)) * (U N s i * Fseq N s i)
  have hcast : ∀ n : ℕ, σ0 + ((k + n : ℕ) : ℝ) = σk + (n : ℝ) := by
    intro n
    dsimp only [σk]
    push_cast
    ring_nf
  have hMnonneg : ∀ n, ∀ s ∈ Set.Icc (0 : ℝ) T, 0 ≤ M n s := by
    intro n s hs
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw0 i _) (sq_nonneg _))
  have hMcont : ∀ n, ContinuousOn (M n) (Set.Icc (0 : ℝ) T) := by
    intro n
    refine continuousOn_finsetSum (sseq N) (fun i hi => ?_)
    exact continuousOn_const.mul ((hcont N i hi).pow 2)
  have hMderiv : ∀ n, ∀ s ∈ Set.Ico (0 : ℝ) T,
      HasDerivWithinAt (M n) (M' n s) (Set.Ici s) s := by
    intro n s hs
    have hw' : ∀ i ∈ sseq N,
        w i (σk + (n : ℝ) + 1) = (1 + lambda i) * w i (σk + (n : ℝ)) := by
      intro i hi
      simpa only [add_assoc] using hw i (σk + (n : ℝ))
    have h := weightedEnergy_hasDerivWithinAt (sseq N)
      (fun i => w i (σk + (n : ℝ))) (fun i => w i (σk + (n : ℝ) + 1))
      (U N) (Fseq N) lambda (fun i hi => hderiv N s hs i hi) hw'
    simpa only [M, M', Nat.cast_add, Nat.cast_one, add_assoc] using h
  have hMdiss : ∀ n, ∀ s ∈ Set.Ico (0 : ℝ) T,
      M' n s ≤ -(2 - Cδ) * (M (n + 1) s) + (Cmid (k + n) + 2) * (M n s) +
        seed (k + n) * Real.sqrt (M n s) := by
    intro n s hs
    have hcl := hclosure N (k + n) s hs
    rw [hcast n] at hcl
    have hcl' : 2 * ∑ i ∈ sseq N, w i (σk + (n : ℝ)) * (U N s i * Fseq N s i) ≤
        Cδ * M (n + 1) s + Cmid (k + n) * M n s + seed (k + n) * Real.sqrt (M n s) := by
      simpa only [M, hcast n, Nat.cast_add, Nat.cast_one, add_assoc] using hcl
    simp only [M', M, M]
    linarith [hcl']
  have hMinit : ∀ n, M n 0 ≤ B0 (k + n) := by
    intro n
    have h := hinit N (k + n)
    rw [hcast n] at h
    simpa only [M] using h
  have hkey := energyHierarchy_perScale_bound (T := T) (c := 2 - Cδ)
    (C := fun n => Cmid (k + n) + 2)
    (Mk := M) (Mk' := M') (seed := fun n => seed (k + n))
    (B0 := fun n => B0 (k + n))
    (by linarith) (fun n => by linarith [hCmid (k + n)])
    hMnonneg hMcont hMderiv hMdiss hMinit 0 t ht
  have hM0 : M 0 t = ∑ i ∈ sseq N, w i (σ0 + (k : ℝ)) * (U N t i) ^ 2 := by
    simp only [M, σk]
    congr 1
    ring_nf
  rw [← hM0]
  simpa using hkey


end DifferentialGeometry.Analysis.Parabolic
