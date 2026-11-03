module

public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.LinearAlgebra.StdBasis

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

theorem continuousWithinAt_prod_of_tendstoUniformlyOn
    {Y Z : Type*} [TopologicalSpace Y] [PseudoMetricSpace Z]
    {F : ℝ → Y → Z} {W : Set Y} {b : ℝ} {y : Y}
    (hF : TendstoUniformlyOn F (F b) (𝓝[<] b) W)
    (hcont : ContinuousWithinAt (F b) W y) :
    ContinuousWithinAt (fun q : ℝ × Y => F q.1 q.2) (Set.Iic b ×ˢ W) (b, y) := by
  rw [ContinuousWithinAt, nhdsWithin_prod_eq, Metric.tendsto_nhds]
  intro ε hε
  have hclose : ∀ᶠ t in 𝓝[<] b, ∀ z ∈ W, dist (F t z) (F b z) < ε / 2 := by
    have h := Metric.tendstoUniformlyOn_iff.mp hF (ε / 2) (half_pos hε)
    exact h.mono fun t ht z hz => by simpa only [dist_comm] using ht z hz
  have hcloseLE : ∀ᶠ t in 𝓝[≤] b, ∀ z ∈ W, dist (F t z) (F b z) < ε / 2 := by
    rw [← Iio_insert, nhdsWithin_insert, eventually_sup, eventually_pure]
    exact ⟨fun z _ => by simpa only [dist_self] using half_pos hε, hclose⟩
  have hsmall : ∀ᶠ z in 𝓝[W] y, dist (F b z) (F b y) < ε / 2 :=
    Metric.tendsto_nhds.mp hcont (ε / 2) (half_pos hε)
  filter_upwards [hcloseLE.prod_mk (hsmall.and self_mem_nhdsWithin)] with q hq
  exact (dist_triangle (F q.1 q.2) (F b q.2) (F b y)).trans_lt
    ((add_lt_add (hq.1 q.2 hq.2.2) hq.2.1).trans_eq (add_halves ε))

end DifferentialGeometry.Analysis

namespace DifferentialGeometry.Analysis

private theorem iteratedDeriv_iteratedDeriv (j l : ℕ) (f : ℝ → ℝ) :
    iteratedDeriv j (iteratedDeriv l f) = iteratedDeriv (j + l) f := by
  calc
    iteratedDeriv j (iteratedDeriv l f) = deriv^[j] (deriv^[l] f) := by
      rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate]
    _ = deriv^[j + l] f := (Function.iterate_add_apply (f := deriv) j l f).symm
    _ = iteratedDeriv (j + l) f := by rw [iteratedDeriv_eq_iterate]

theorem tendstoUniformlyOn_iteratedDeriv_comp
    {ι : Type*} {l : Filter ι} (j m : ℕ)
    (Phi : (Fin m → ℝ) →L[ℝ] ℝ)
    {K J : Set ℝ} {f : ι → ℝ → ℝ → ℝ} {finf : ℝ → ℝ → ℝ}
    (hf : ∀ i, ∀ t ∈ J, ContDiff ℝ ∞ (fun x => f i x t))
    (hfInf : ∀ t ∈ J, ContDiff ℝ ∞ (fun x => finf x t))
    (h : ∀ r : Fin m, Phi (Pi.single r 1) ≠ 0 → TendstoUniformlyOn
      (fun i (q : ℝ × ℝ) => iteratedDeriv (j + r) (fun x => f i x q.2) q.1)
      (fun q : ℝ × ℝ => iteratedDeriv (j + r) (fun x => finf x q.2) q.1)
      l (K ×ˢ J)) :
    TendstoUniformlyOn
      (fun i (q : ℝ × ℝ) =>
        iteratedDeriv j (fun x => Phi (fun r : Fin m => iteratedDeriv r (fun y => f i y q.2) x)) q.1)
      (fun q : ℝ × ℝ =>
        iteratedDeriv j (fun x => Phi (fun r : Fin m => iteratedDeriv r (fun y => finf y q.2) x)) q.1)
      l (K ×ˢ J) := by
  classical
  let c : Fin m → ℝ := fun r => Phi (Pi.single r 1)
  have hPhi_eq : ∀ y : Fin m → ℝ, Phi y = ∑ r : Fin m, y r * c r := by
    intro y
    have hy : y = ∑ r, y r • Pi.single r (1 : ℝ) := by
      simpa using ((Pi.basisFun ℝ (Fin m)).sum_repr y).symm
    calc
      Phi y = Phi (∑ r, y r • Pi.single r (1 : ℝ)) := by rw [← hy]
      _ = ∑ r : Fin m, Phi (y r • Pi.single r (1 : ℝ)) := by rw [map_sum]
      _ = ∑ r : Fin m, y r • Phi (Pi.single r (1 : ℝ)) := by simp only [map_smul]
      _ = ∑ r : Fin m, y r * c r := by simp only [c, smul_eq_mul]
  have hformula (F : ℝ → ℝ → ℝ) (hF : ∀ t ∈ J, ContDiff ℝ ∞ (fun x => F x t))
      (t : ℝ) (ht : t ∈ J) (j : ℕ) (x : ℝ) :
      iteratedDeriv j
          (fun z => Phi (fun r : Fin m => iteratedDeriv r (fun y => F y t) z)) x =
        ∑ r : Fin m, c r * iteratedDeriv (j + r) (fun y => F y t) x := by
    have hcomp : (fun z => Phi (fun r : Fin m => iteratedDeriv r (fun y => F y t) z)) =
        fun z => ∑ r : Fin m, iteratedDeriv r (fun y => F y t) z * c r := by
      funext z
      exact hPhi_eq _
    rw [hcomp]
    have hsum : ∀ r : Fin m, ContDiffAt ℝ j
        (fun z => iteratedDeriv r (fun y => F y t) z * c r) x := by
      intro r
      have hr : ContDiff ℝ ∞ (fun z => iteratedDeriv r (fun y => F y t) z) := by
        simpa only [iteratedDeriv_eq_iterate] using (hF t ht).iterate_deriv r
      exact (hr.contDiffAt.of_le (by exact_mod_cast le_top)).mul contDiffAt_const
    rw [iteratedDeriv_fun_sum (fun r _hr => hsum r)]
    apply Finset.sum_congr rfl
    intro r _hr
    rw [iteratedDeriv_mul_const_field, iteratedDeriv_iteratedDeriv]
    ring
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let C : ℝ := ∑ r : Fin m, |c r| + 1
  have hCpos : 0 < C := by positivity
  let δ : ℝ := ε / (C * ((m : ℝ) + 1))
  have hδpos : 0 < δ := by positivity
  have hcomp : ∀ r : Fin m, ∀ᶠ i in l, ∀ q ∈ K ×ˢ J,
      |c r| * dist (iteratedDeriv (j + r) (fun y => f i y q.2) q.1)
        (iteratedDeriv (j + r) (fun y => finf y q.2) q.1) ≤ |c r| * δ := by
    intro r
    by_cases hc0 : c r = 0
    · exact Eventually.of_forall fun i q hq => by simp [hc0]
    · exact (Metric.tendstoUniformlyOn_iff.mp (h r hc0) δ hδpos).mono
        fun i hi q hq => mul_le_mul_of_nonneg_left
          (le_of_lt (by simpa only [dist_comm] using hi q hq)) (abs_nonneg _)
  filter_upwards [Filter.eventually_all.2 hcomp] with i hi q hq
  have hleft := hformula (f i) (hf i) q.2 hq.2 j q.1
  have hright := hformula finf hfInf q.2 hq.2 j q.1
  rw [hleft, hright, dist_comm, dist_eq_norm]
  have hsub : (∑ r : Fin m, c r * iteratedDeriv (j + r) (fun y => f i y q.2) q.1) -
      (∑ r : Fin m, c r * iteratedDeriv (j + r) (fun y => finf y q.2) q.1) =
      ∑ r : Fin m, c r * (iteratedDeriv (j + r) (fun y => f i y q.2) q.1 -
        iteratedDeriv (j + r) (fun y => finf y q.2) q.1) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r _hr
    ring
  rw [hsub]
  calc
    ‖∑ r : Fin m, c r * (iteratedDeriv (j + r) (fun y => f i y q.2) q.1 -
        iteratedDeriv (j + r) (fun y => finf y q.2) q.1)‖
        ≤ ∑ r : Fin m, ‖c r * (iteratedDeriv (j + r) (fun y => f i y q.2) q.1 -
          iteratedDeriv (j + r) (fun y => finf y q.2) q.1)‖ :=
          norm_sum_le _ _
    _ = ∑ r : Fin m, |c r| * dist (iteratedDeriv (j + r) (fun y => f i y q.2) q.1)
          (iteratedDeriv (j + r) (fun y => finf y q.2) q.1) := by
          apply Finset.sum_congr rfl
          intro r _hr
          rw [norm_mul, Real.norm_eq_abs, dist_eq_norm]
    _ ≤ ∑ r : Fin m, |c r| * δ := by
          apply Finset.sum_le_sum
          intro r _hr
          exact hi r q hq
    _ = (C - 1) * δ := by
          have hCsub : C - 1 = ∑ r : Fin m, |c r| := by simp [C]
          rw [hCsub, Finset.sum_mul]
    _ < C * δ := by nlinarith
    _ = ε / ((m : ℝ) + 1) := by
          dsimp only [δ]
          field_simp [hCpos.ne']
    _ ≤ ε := by
          have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
          exact div_le_self hε.le hm1

end DifferentialGeometry.Analysis
