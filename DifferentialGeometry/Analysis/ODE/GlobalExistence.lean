module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import DifferentialGeometry.Analysis.ODE.Existence.GlobalLipschitzAffine

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology NNReal

namespace DifferentialGeometry.Analysis.ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem exists_hasDerivAt_on_Ioo_of_lipschitz
    {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v) (x : E) {T : ℝ} (hT : 0 < T) :
    ∃ γ : ℝ → E, γ 0 = x ∧ ∀ t ∈ Ioo (-T) T, HasDerivAt γ (v (γ t)) t := by
  have hC : 0 ≤ ‖v 0‖ := norm_nonneg _
  have hbound : ∀ y : E, ‖v y‖ ≤ ‖v 0‖ + (K : ℝ) * ‖y‖ := by
    intro y
    have h := hv.dist_le_mul y 0
    calc
      ‖v y‖ = ‖v y - v 0 + v 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖v y - v 0‖ + ‖v 0‖ := norm_add_le _ _
      _ ≤ (K : ℝ) * ‖y‖ + ‖v 0‖ := by
        gcongr
        simpa [dist_eq_norm] using h
      _ = ‖v 0‖ + (K : ℝ) * ‖y‖ := by ring
  obtain ⟨γf, hγf0, _hγfcont, hγfderiv⟩ :=
    forward_solution_of_lipschitzWith_affine_bound (f := fun _ : ℝ => v) hT
      (K := K) (C := ‖v 0‖) hC (fun _ _ => hv) (fun _ => continuous_const.continuousOn)
      (fun _ _ y => hbound y) x
  have hvneg : LipschitzWith K (fun y : E => -v y) := by
    refine LipschitzWith.of_dist_le_mul (fun a b => ?_)
    have h : dist (-v a) (-v b) = dist (v a) (v b) := by
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : -v a - -v b = -(v a - v b) := by abel
      rw [hsub, norm_neg]
    rw [h]
    exact hv.dist_le_mul a b
  have hboundneg : ∀ y : E, ‖-v y‖ ≤ ‖v 0‖ + (K : ℝ) * ‖y‖ := by
    intro y
    simpa only [norm_neg] using hbound y
  obtain ⟨γb, hγb0, _hγbcont, hγbderiv⟩ :=
    forward_solution_of_lipschitzWith_affine_bound (f := fun _ : ℝ => fun y : E => -v y) hT
      (K := K) (C := ‖v 0‖) hC (fun _ _ => hvneg) (fun _ => continuous_const.continuousOn)
      (fun _ _ y => hboundneg y) x
  let γ : ℝ → E := fun t => if 0 ≤ t then γf t else γb (-t)
  refine ⟨γ, ?_, ?_⟩
  · simp [γ, hγf0]
  · intro t ht
    rcases lt_trichotomy t 0 with htneg | htzero | htpos
    · have hnegpos : 0 < -t := by linarith
      have hmem : -t ∈ Ico (0 : ℝ) T := ⟨le_of_lt hnegpos, by linarith [ht.1]⟩
      have hbase : HasDerivAt γb (-v (γb (-t))) (-t) :=
        (hγbderiv (-t) hmem).hasDerivAt (Ici_mem_nhds hnegpos)
      have hcomp := HasDerivAt.scomp (x := t) hbase (hasDerivAt_neg' t)
      have hfun : γ =ᶠ[𝓝 t] (γb ∘ fun s : ℝ => -s) :=
        Filter.eventuallyEq_of_mem (Iio_mem_nhds htneg) (fun s hs => by
          change (if 0 ≤ s then γf s else γb (-s)) = γb (-s)
          rw [ite_eq_right (not_le.mpr hs)])
      have hval : γ t = (γb ∘ fun s : ℝ => -s) t := by
        change (if 0 ≤ t then γf t else γb (-t)) = γb (-t)
        rw [ite_eq_right (not_le.mpr htneg)]
      have hcomp' : HasDerivAt (γb ∘ fun s : ℝ => -s) (v (γ t)) t := by
        simpa [Function.comp_apply, hval] using hcomp
      exact hcomp'.congr_of_eventuallyEq hfun
    · subst htzero
      have ht0 : (0 : ℝ) ∈ Ico (0 : ℝ) T := ⟨le_rfl, hT⟩
      have hright : HasDerivWithinAt γ (v (γ 0)) (Ici (0 : ℝ)) 0 := by
        have h : HasDerivWithinAt γ (v (γf 0)) (Ici (0 : ℝ)) 0 :=
          (hγfderiv 0 ht0).congr_of_eventuallyEq
            (Filter.eventually_of_mem self_mem_nhdsWithin (fun s hs => by
              dsimp only [γ]
              rw [ite_eq_left (show 0 ≤ s from hs)]))
            (by
              dsimp only [γ]
              rw [ite_eq_left le_rfl])
        simpa [γ, hγf0] using h
      have hleft : HasDerivWithinAt γ (v (γ 0)) (Iic (0 : ℝ)) 0 := by
        have hbase : HasDerivWithinAt γb (-v (γb 0)) (Ici (0 : ℝ)) 0 :=
          hγbderiv 0 ht0
        have hneg : HasDerivWithinAt (fun s : ℝ => -s) (-1) (Iic (0 : ℝ)) 0 :=
          (hasDerivAt_neg' 0).hasDerivWithinAt
        have hcomp := HasDerivWithinAt.scomp_of_eq (x := 0) (y := 0) hbase hneg
          (fun s hs => by simpa using hs) (by norm_num)
        have hfun : γ =ᶠ[𝓝[Iic (0 : ℝ)] 0] (γb ∘ fun s : ℝ => -s) :=
          Filter.eventually_of_mem self_mem_nhdsWithin (fun s hs => by
            by_cases hs0 : s = 0
            · subst hs0
              change (if 0 ≤ (0 : ℝ) then γf 0 else γb (-0)) = γb (-0)
              rw [ite_eq_left le_rfl, hγf0]
              simpa using hγb0.symm
            · have hslt : s < 0 := lt_of_le_of_ne hs hs0
              change (if 0 ≤ s then γf s else γb (-s)) = γb (-s)
              rw [ite_eq_right (not_le.mpr hslt)])
        have hval : γ 0 = (γb ∘ fun s : ℝ => -s) 0 := by
          change (if 0 ≤ (0 : ℝ) then γf 0 else γb (-0)) = γb (-0)
          rw [ite_eq_left le_rfl, hγf0]
          simpa using hγb0.symm
        have hcomp' : HasDerivWithinAt (γb ∘ fun s : ℝ => -s) (v (γ 0)) (Iic (0 : ℝ)) 0 := by
          simpa [Function.comp_apply, hval] using hcomp
        exact hcomp'.congr_of_eventuallyEq hfun hval
      have hderiv : HasDerivAt γ (v (γ 0)) 0 := by
        rw [← hasDerivWithinAt_univ]
        simpa only [Ici_union_Iic] using hright.union hleft
      simpa using hderiv
    · have hmem : t ∈ Ico (0 : ℝ) T := ⟨le_of_lt htpos, ht.2⟩
      have hbase : HasDerivAt γf (v (γf t)) t :=
        (hγfderiv t hmem).hasDerivAt (Ici_mem_nhds htpos)
      have hfun : γ =ᶠ[𝓝 t] γf :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds htpos) (fun s hs => by
          change (if 0 ≤ s then γf s else γb (-s)) = γf s
          rw [ite_eq_left (le_of_lt hs)])
      have hγt : γ t = γf t := hfun.eq_of_nhds
      simpa [hγt] using hbase.congr_of_eventuallyEq hfun

theorem exists_globalIntegralCurve_of_lipschitz
    {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v) (x : E) :
    ∃ γ : ℝ → E, γ 0 = x ∧ ∀ t, HasDerivAt γ (v (γ t)) t := by
  classical
  have hchoice : ∀ n : ℕ, ∃ γ : ℝ → E, γ 0 = x ∧
      ∀ t ∈ Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1),
        HasDerivAt γ (v (γ t)) t := by
    intro n
    exact exists_hasDerivAt_on_Ioo_of_lipschitz hv x (by positivity)
  choose γ hγ0 hγderiv using hchoice
  let N : ℝ → ℕ := fun t => Nat.floor |t|
  let γg : ℝ → E := fun t => γ (N t) t
  refine ⟨γg, ?_, ?_⟩
  · simp [γg, N, hγ0]
  · intro t
    let n : ℕ := N t
    have htn : |t| < (n : ℝ) + 1 := by
      simpa only [n, N] using Nat.lt_floor_add_one |t|
    have htn' : t ∈ Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1) := by
      rw [mem_Ioo]
      exact abs_lt.mp htn
    refine (hγderiv n t htn').congr_of_eventuallyEq ?_
    have hball : Metric.ball t (((n : ℝ) + 1 - |t|) / 2) ∈ 𝓝 t := by
      apply Metric.ball_mem_nhds
      linarith
    filter_upwards [hball] with s hs
    have hsabs : |s| < (n : ℝ) + 1 := by
      have hd : |s - t| < ((n : ℝ) + 1 - |t|) / 2 := by
        simpa [Real.dist_eq] using hs
      have htri : |s| ≤ |t| + |s - t| := by
        calc
          |s| = |t + (s - t)| := by ring_nf
          _ ≤ |t| + |s - t| := abs_add_le _ _
      linarith
    let m : ℕ := N s
    have hsm : |s| < (m : ℝ) + 1 := by
      simpa only [m, N] using Nat.lt_floor_add_one |s|
    let k : ℕ := min m n
    have hk : |s| < (k : ℝ) + 1 := by
      rcases le_total m n with hmn | hnm
      · have hkeq : k = m := min_eq_left hmn
        simpa only [hkeq] using hsm
      · have hkeq : k = n := min_eq_right hnm
        simpa only [hkeq] using hsabs
    have hzero : (0 : ℝ) ∈ Ioo (-((k : ℝ) + 1)) ((k : ℝ) + 1) := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.zero_le k
      rw [mem_Ioo]
      constructor <;> linarith
    have hsIoo : s ∈ Ioo (-((k : ℝ) + 1)) ((k : ℝ) + 1) := by
      rw [mem_Ioo]
      exact (abs_lt.mp hk)
    have hmIoo : ∀ u ∈ Ioo (-((k : ℝ) + 1)) ((k : ℝ) + 1),
        HasDerivAt (γ m) (v (γ m u)) u := by
      intro u hu
      apply hγderiv m u
      rw [mem_Ioo] at hu ⊢
      have hk_le : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast min_le_left m n
      constructor <;> linarith [hu.1, hu.2]
    have hnIoo : ∀ u ∈ Ioo (-((k : ℝ) + 1)) ((k : ℝ) + 1),
        HasDerivAt (γ n) (v (γ n u)) u := by
      intro u hu
      apply hγderiv n u
      rw [mem_Ioo] at hu ⊢
      have hk_le : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast min_le_right m n
      constructor <;> linarith [hu.1, hu.2]
    have heq : EqOn (γ m) (γ n) (Ioo (-((k : ℝ) + 1)) ((k : ℝ) + 1)) :=
      ODE_solution_unique_of_mem_Ioo
        (v := fun _ : ℝ => v) (K := K) (s := fun _ => Set.univ)
        (fun _ _ => hv.lipschitzOnWith) hzero
        (fun u hu => ⟨hmIoo u hu, Set.mem_univ _⟩)
        (fun u hu => ⟨hnIoo u hu, Set.mem_univ _⟩)
        (by simp only [hγ0])
    simpa only [γg, m] using heq hsIoo

end DifferentialGeometry.Analysis.ODE
