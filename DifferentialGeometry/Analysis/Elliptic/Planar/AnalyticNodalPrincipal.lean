module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import DifferentialGeometry.Analysis.Calculus.IteratedDerivative.DirectionalJets
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem contDiffAt_deriv {f : ℝ → ℝ} {m : ℕ} {x : ℝ}
    (hf : ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) f x) :
    ContDiffAt ℝ (m : WithTop ℕ∞) (deriv f) x := by
  have h := hf.fderiv_right (m := m) (by norm_cast)
  have h2 := h.clm_apply (contDiffAt_const (c := (1 : ℝ)))
  exact h2

theorem iteratedDeriv_mul_of_vanishing :
    ∀ (m : ℕ) {f g : ℝ → ℝ}, ContDiffAt ℝ (m : WithTop ℕ∞) f 0 →
      ContDiffAt ℝ (m : WithTop ℕ∞) g 0 → (∀ l < m, iteratedDeriv l g 0 = 0) →
      iteratedDeriv m (fun s => f s * g s) 0 = f 0 * iteratedDeriv m g 0 := by
  intro m
  induction m with
  | zero => intro f g _ _ _; simp
  | succ m ih =>
    intro f g hf hg hz
    have hf1 : ContDiffAt ℝ (1 : WithTop ℕ∞) f 0 := hf.of_le (by norm_cast; omega)
    have hg1 : ContDiffAt ℝ (1 : WithTop ℕ∞) g 0 := hg.of_le (by norm_cast; omega)
    have hev : ∀ᶠ y in nhds (0 : ℝ), ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) f y ∧
        ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) g y :=
      (hf.eventually (by simp)).and (hg.eventually (by simp))
    have hder : deriv (fun s => f s * g s) =ᶠ[nhds 0]
        fun s => deriv f s * g s + f s * deriv g s := by
      filter_upwards [hev] with y hy
      have h1 := (hy.1.differentiableAt (by norm_cast)).hasDerivAt
      have h2 := (hy.2.differentiableAt (by norm_cast)).hasDerivAt
      exact (h1.mul h2).deriv
    rw [iteratedDeriv_succ', hder.iteratedDeriv_eq]
    have hf' := contDiffAt_deriv hf
    have hg' := contDiffAt_deriv hg
    have hfm : ContDiffAt ℝ (m : WithTop ℕ∞) f 0 := hf.of_le (by norm_cast; omega)
    have hgm : ContDiffAt ℝ (m : WithTop ℕ∞) g 0 := hg.of_le (by norm_cast; omega)
    rw [iteratedDeriv_fun_add (hf'.mul hgm) (hfm.mul hg'),
      ih hf' hgm (fun l hl => hz l (by omega)),
      ih hfm hg' (fun l hl => by
        rw [← iteratedDeriv_succ']
        exact hz (l + 1) (by omega)),
      ← iteratedDeriv_succ', hz m (by omega)]
    simp

theorem iteratedFDeriv_fderiv_apply {f : E → F} {x : E} (hf : ContDiffAt ℝ ∞ f x)
    (j : ℕ) (u : E) (m : Fin j → E) :
    iteratedFDeriv ℝ j (fun y => fderiv ℝ f y u) x m =
      iteratedFDeriv ℝ (j + 1) f x (Fin.cons u m) := by
  rw [← fderiv_iter_apply hf j u, iteratedFDeriv_succ_apply_left]
  simp

theorem iteratedFDeriv_fderiv_fderiv_apply {f : E → F} {x : E} (hf : ContDiffAt ℝ ∞ f x)
    (j : ℕ) (ξ η : E) (m : Fin j → E) :
    iteratedFDeriv ℝ j (fun y => fderiv ℝ (fderiv ℝ f) y ξ η) x m =
      iteratedFDeriv ℝ (j + 2) f x (Fin.cons η (Fin.cons ξ m)) := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (by simp)
  have hdd : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ f)) x := hd.fderiv_right (by simp)
  have h1 := iterFDeriv_clm_apply (c := fun y => fderiv ℝ (fderiv ℝ f) y ξ) (x := x)
    (hdd.clm_apply contDiffAt_const) j η m
  rw [h1]
  have h2 := iteratedFDeriv_fderiv_apply hd j ξ m
  rw [h2]
  have h3 := iterFDeriv_clm_apply (c := fderiv ℝ f) (x := x) hd (j + 1) η (Fin.cons ξ m)
  rw [← h3]
  exact iteratedFDeriv_fderiv_apply hf (j + 1) η (Fin.cons ξ m)

theorem analytic_finite_order {w : ℂ → ℝ} {p : ℂ} (hw : AnalyticAt ℝ w p) (hz : w p = 0)
    (hnz : ¬ (w =ᶠ[𝓝 p] 0)) :
    ∃ k : ℕ, 1 ≤ k ∧ (∀ j < k, iteratedFDeriv ℝ j w p = 0) ∧ iteratedFDeriv ℝ k w p ≠ 0 := by
  have hex : ∃ n : ℕ, iteratedFDeriv ℝ n w p ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨pser, r, hr⟩ := hw
    apply hnz
    have hsum : ∀ y ∈ Metric.eball (0 : ℂ) r, w (p + y) = 0 := by
      intro y hy
      have h := hr.hasSum_iteratedFDeriv hy
      have h0 : (fun n : ℕ => ((n.factorial : ℝ))⁻¹ • iteratedFDeriv ℝ n w p fun _ => y) =
          fun _ => 0 := by
        funext n
        simp [hcon n]
      rw [h0] at h
      exact (hasSum_zero.unique h).symm
    have hev : ∀ᶠ y in 𝓝 (0 : ℂ), w (p + y) = 0 := by
      filter_upwards [Metric.isOpen_eball.mem_nhds (Metric.mem_eball_self hr.r_pos)] with y hy
      exact hsum y hy
    have hlim : Filter.Tendsto (fun z : ℂ => z - p) (𝓝 p) (𝓝 0) := by
      have := ((continuous_id.sub (continuous_const : Continuous fun _ : ℂ => p)).tendsto p)
      rw [show (0 : ℂ) = id p - p from by simp]
      exact this
    filter_upwards [hlim.eventually hev] with z hz'
    simpa using hz'
  classical
  refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex⟩
  · by_contra hk
    have h0 : Nat.find hex = 0 := by omega
    apply Nat.find_spec hex
    rw [h0]
    ext m
    simp [hz]
  · intro j hj
    have := Nat.find_min hex hj
    push Not at this
    exact this

theorem multilinear_eq_zero_of_diag_zero {n : ℕ}
    (S : ContinuousMultilinearMap ℝ (fun _ : Fin n => ℂ) ℝ)
    (hS : ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → ℂ), S (v ∘ σ) = S v)
    (h0 : ∀ y : ℂ, S (fun _ => y) = 0) : S = 0 := by
  ext v
  have key := S.iteratedFDeriv_comp_diagonal (0 : ℂ) v
  have hfun : (fun x : ℂ => S (fun _ => x)) = fun _ => 0 := funext h0
  rw [hfun] at key
  have hz : iteratedFDeriv ℝ n (fun _ : ℂ => (0 : ℝ)) 0 v = 0 := by
    simp
  rw [hz] at key
  have hsum : ∑ σ : Equiv.Perm (Fin n), S (fun i => v (σ i)) = (n.factorial : ℝ) * S v := by
    have : ∀ σ : Equiv.Perm (Fin n), S (fun i => v (σ i)) = S v := fun σ => hS σ v
    simp [this, Fintype.card_perm]
  rw [hsum] at key
  have hne : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  simpa [hne] using key.symm

theorem multilinear_update_const {n : ℕ}
    (S : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => ℂ) ℝ)
    (hS : ∀ (σ : Equiv.Perm (Fin (n + 1))) (v : Fin (n + 1) → ℂ), S (v ∘ σ) = S v)
    (a b : ℂ) (i : Fin (n + 1)) :
    S (Function.update (fun _ => a) i b) = S (Fin.cons b (fun _ : Fin n => a)) := by
  have hfun : Function.update (fun _ : Fin (n + 1) => a) i b =
      (Fin.cons b (fun _ : Fin n => a) : Fin (n + 1) → ℂ) ∘ Equiv.swap 0 i := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · by_cases hj0 : j = 0
      · subst hj0
        have hi0 : i ≠ 0 := fun h => hj h.symm
        obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi0
        simp [Function.update_of_ne hj]
      · have hsw : Equiv.swap 0 i j = j := Equiv.swap_apply_of_ne_of_ne hj0 hj
        obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj0
        simp [Function.update_of_ne hj, hsw]
  rw [hfun, hS]

theorem hasDerivAt_diag {n : ℕ}
    (S : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => ℂ) ℝ)
    (hS : ∀ (σ : Equiv.Perm (Fin (n + 1))) (v : Fin (n + 1) → ℂ), S (v ∘ σ) = S v)
    {g : ℝ → ℂ} {g' : ℂ} {t : ℝ} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => S (fun _ => g s))
      (((n : ℝ) + 1) * S (Fin.cons g' (fun _ : Fin n => g t))) t := by
  have hv : HasDerivAt (fun s => (fun _ : Fin (n + 1) => g s)) (fun _ => g') t :=
    hasDerivAt_pi.mpr (fun _ => hg)
  have hS' : HasFDerivAt S (S.linearDeriv (fun _ : Fin (n + 1) => g t))
      (fun _ : Fin (n + 1) => g t) := S.hasFDerivAt _
  have h := hS'.comp_hasDerivAt t hv
  have hval : (S.linearDeriv (fun _ : Fin (n + 1) => g t)) (fun _ => g') =
      ((n : ℝ) + 1) * S (Fin.cons g' (fun _ : Fin n => g t)) := by
    rw [ContinuousMultilinearMap.linearDeriv_apply]
    simp only [multilinear_update_const S hS (g t) g']
    simp
  rw [← hval]
  exact h

theorem update_cons_succ_eq_comp_swap {n : ℕ} (c a b : ℂ) (j : Fin (n + 1)) :
    Function.update (Fin.cons c (fun _ : Fin (n + 1) => a) : Fin (n + 2) → ℂ) j.succ b =
      (Fin.cons c (Fin.cons b (fun _ : Fin n => a)) : Fin (n + 2) → ℂ) ∘
        Equiv.swap 1 j.succ := by
  funext x
  by_cases hx : x = j.succ
  · subst hx
    simp
  · by_cases hx1 : x = 1
    · subst hx1
      have hj : j ≠ 0 := by
        intro h
        apply hx
        rw [h]
        rfl
      obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj
      simp [Function.update_of_ne hx]
    · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hx1 hx, Function.update_of_ne hx]
      induction x using Fin.cases with
      | zero => simp
      | succ y =>
        have hy : y ≠ 0 := by
          intro h
          apply hx1
          rw [h]
          rfl
        obtain ⟨y', rfl⟩ := Fin.exists_succ_eq.mpr hy
        simp

theorem hasDerivAt_diag_cons {n : ℕ}
    (S : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 2) => ℂ) ℝ)
    (hS : ∀ (σ : Equiv.Perm (Fin (n + 2))) (v : Fin (n + 2) → ℂ), S (v ∘ σ) = S v)
    {g G : ℝ → ℂ} {G' : ℂ} {t : ℝ} (hg : HasDerivAt g (G t) t) (hG : HasDerivAt G G' t) :
    HasDerivAt (fun s => S (Fin.cons (G s) (fun _ : Fin (n + 1) => g s)))
      (S (Fin.cons G' (fun _ : Fin (n + 1) => g t)) +
        ((n : ℝ) + 1) * S (Fin.cons (G t) (Fin.cons (G t) (fun _ : Fin n => g t)))) t := by
  have hv : HasDerivAt (fun s => (Fin.cons (G s) (fun _ : Fin (n + 1) => g s) : Fin (n + 2) → ℂ))
      (Fin.cons G' (fun _ : Fin (n + 1) => G t) : Fin (n + 2) → ℂ) t := by
    rw [hasDerivAt_pi]
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hG
    · simpa using hg
  have hS' : HasFDerivAt S (S.linearDeriv (Fin.cons (G t) (fun _ : Fin (n + 1) => g t)))
      (Fin.cons (G t) (fun _ : Fin (n + 1) => g t)) := S.hasFDerivAt _
  have h := hS'.comp_hasDerivAt t hv
  have hval : (S.linearDeriv (Fin.cons (G t) (fun _ : Fin (n + 1) => g t) : Fin (n + 2) → ℂ))
      (Fin.cons G' (fun _ : Fin (n + 1) => G t)) =
      S (Fin.cons G' (fun _ : Fin (n + 1) => g t)) +
        ((n : ℝ) + 1) * S (Fin.cons (G t) (Fin.cons (G t) (fun _ : Fin n => g t))) := by
    rw [ContinuousMultilinearMap.linearDeriv_apply, Fin.sum_univ_succ]
    congr 1
    · simp
    · have hj : ∀ j : Fin (n + 1),
          S (Function.update (Fin.cons (G t) (fun _ : Fin (n + 1) => g t) : Fin (n + 2) → ℂ)
            j.succ ((Fin.cons G' (fun _ : Fin (n + 1) => G t) : Fin (n + 2) → ℂ) j.succ)) =
          S (Fin.cons (G t) (Fin.cons (G t) (fun _ : Fin n => g t))) := by
        intro j
        simp only [Fin.cons_succ]
        rw [update_cons_succ_eq_comp_swap, hS]
      simp only [hj, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
  rw [← hval]
  exact h

def circlePoint (ξ₀ ξ₁ : ℂ) (θ : ℝ) : ℂ := Real.cos θ • ξ₀ + Real.sin θ • ξ₁

def circleVelocity (ξ₀ ξ₁ : ℂ) (θ : ℝ) : ℂ := -Real.sin θ • ξ₀ + Real.cos θ • ξ₁

theorem hasDerivAt_circ (ξ₀ ξ₁ : ℂ) (θ : ℝ) :
    HasDerivAt (circlePoint ξ₀ ξ₁) (circleVelocity ξ₀ ξ₁ θ) θ := by
  have h := ((Real.hasDerivAt_cos θ).smul_const ξ₀).add ((Real.hasDerivAt_sin θ).smul_const ξ₁)
  exact h

theorem hasDerivAt_circVel (ξ₀ ξ₁ : ℂ) (θ : ℝ) :
    HasDerivAt (circleVelocity ξ₀ ξ₁) (-circlePoint ξ₀ ξ₁ θ) θ := by
  have h := (((Real.hasDerivAt_sin θ).neg).smul_const ξ₀).add
    ((Real.hasDerivAt_cos θ).smul_const ξ₁)
  have e : -circlePoint ξ₀ ξ₁ θ = -Real.cos θ • ξ₀ + -Real.sin θ • ξ₁ := by
    simp only [circlePoint, neg_smul]
    abel
  rw [e]
  exact h

theorem trace_rotate {n : ℕ} (S : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 2) => ℂ) ℝ)
    (ξ₀ ξ₁ : ℂ) (r : Fin n → ℂ) (θ : ℝ) :
    S (Fin.cons (circlePoint ξ₀ ξ₁ θ) (Fin.cons (circlePoint ξ₀ ξ₁ θ) r)) +
      S (Fin.cons (circleVelocity ξ₀ ξ₁ θ) (Fin.cons (circleVelocity ξ₀ ξ₁ θ) r)) =
    S (Fin.cons ξ₀ (Fin.cons ξ₀ r)) + S (Fin.cons ξ₁ (Fin.cons ξ₁ r)) := by
  have B1 : ∀ (x y : ℂ) (a b : ℝ) (v : ℂ),
      S (Fin.cons (a • x + b • y) (Fin.cons v r)) =
        a * S (Fin.cons x (Fin.cons v r)) + b * S (Fin.cons y (Fin.cons v r)) := by
    intro x y a b v
    rw [S.cons_add, S.cons_smul, S.cons_smul]
    simp
  have B2 : ∀ (u x y : ℂ) (a b : ℝ),
      S (Fin.cons u (Fin.cons (a • x + b • y) r)) =
        a * S (Fin.cons u (Fin.cons x r)) + b * S (Fin.cons u (Fin.cons y r)) := by
    intro u x y a b
    have e : ∀ v : ℂ, S (Fin.cons u (Fin.cons v r)) = (S.curryLeft u) (Fin.cons v r) :=
      fun v => (ContinuousMultilinearMap.curryLeft_apply _ _ _).symm
    rw [e, e, e, (S.curryLeft u).cons_add, (S.curryLeft u).cons_smul,
      (S.curryLeft u).cons_smul]
    simp
  simp only [circlePoint, circleVelocity, B1, B2]
  have := Real.cos_sq_add_sin_sq θ
  linear_combination (S (Fin.cons ξ₀ (Fin.cons ξ₀ r)) + S (Fin.cons ξ₁ (Fin.cons ξ₁ r))) * this

theorem cons_cons_const {n : ℕ} (g : ℂ) :
    (Fin.cons g (Fin.cons g (fun _ : Fin n => g)) : Fin (n + 2) → ℂ) = fun _ => g := by
  funext i
  induction i using Fin.cases with
  | zero => simp
  | succ j =>
    induction j using Fin.cases with
    | zero => simp
    | succ l => simp

theorem angular_ode {n : ℕ}
    (S : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 2) => ℂ) ℝ)
    (hS : ∀ (σ : Equiv.Perm (Fin (n + 2))) (v : Fin (n + 2) → ℂ), S (v ∘ σ) = S v)
    (ξ₀ ξ₁ : ℂ)
    (hharm : ∀ h : ℂ, S (Fin.cons ξ₀ (Fin.cons ξ₀ (fun _ : Fin n => h))) +
      S (Fin.cons ξ₁ (Fin.cons ξ₁ (fun _ : Fin n => h))) = 0) (θ : ℝ) :
    HasDerivAt (fun s => S (fun _ => circlePoint ξ₀ ξ₁ s))
      (((n : ℝ) + 2) * S (Fin.cons (circleVelocity ξ₀ ξ₁ θ)
        (fun _ : Fin (n + 1) => circlePoint ξ₀ ξ₁ θ))) θ ∧
    HasDerivAt (fun s => ((n : ℝ) + 2) * S (Fin.cons (circleVelocity ξ₀ ξ₁ s)
        (fun _ : Fin (n + 1) => circlePoint ξ₀ ξ₁ s)))
      (-(((n : ℝ) + 2) ^ 2) * S (fun _ => circlePoint ξ₀ ξ₁ θ)) θ := by
  refine ⟨?_, ?_⟩
  · have h := hasDerivAt_diag (n := n + 1) S hS (hasDerivAt_circ ξ₀ ξ₁ θ)
    convert h using 2
    push_cast
    ring
  · have h := (hasDerivAt_diag_cons (n := n) S hS (hasDerivAt_circ ξ₀ ξ₁ θ)
      (hasDerivAt_circVel ξ₀ ξ₁ θ)).const_mul ((n : ℝ) + 2)
    have h1 : S (Fin.cons (-circlePoint ξ₀ ξ₁ θ) (fun _ : Fin (n + 1) => circlePoint ξ₀ ξ₁ θ)) =
        -S (fun _ => circlePoint ξ₀ ξ₁ θ) := by
      have := S.cons_smul (fun _ : Fin (n + 1) => circlePoint ξ₀ ξ₁ θ) (-1 : ℝ) (circlePoint ξ₀ ξ₁ θ)
      rw [neg_one_smul, neg_one_smul] at this
      rw [this]
      have h2 : (Fin.cons (circlePoint ξ₀ ξ₁ θ) (fun _ : Fin (n + 1) => circlePoint ξ₀ ξ₁ θ) :
          Fin (n + 2) → ℂ) = fun _ => circlePoint ξ₀ ξ₁ θ := by
        funext i
        induction i using Fin.cases <;> simp
      rw [h2]
    have h3 := trace_rotate S ξ₀ ξ₁ (fun _ : Fin n => circlePoint ξ₀ ξ₁ θ) θ
    rw [hharm ((circlePoint ξ₀ ξ₁ θ)), cons_cons_const] at h3
    have h4 : S (Fin.cons (circleVelocity ξ₀ ξ₁ θ) (Fin.cons (circleVelocity ξ₀ ξ₁ θ)
        (fun _ : Fin n => circlePoint ξ₀ ξ₁ θ))) = -S (fun _ => circlePoint ξ₀ ξ₁ θ) := by
      linarith
    convert h using 1
    rw [h1, h4]
    ring

theorem hasDerivAt_cos_mul (k θ : ℝ) :
    HasDerivAt (fun x : ℝ => Real.cos (k * x)) (-(Real.sin (k * θ)) * k) θ := by
  have h := ((hasDerivAt_id θ).const_mul k).cos
  simpa using h

theorem hasDerivAt_sin_mul (k θ : ℝ) :
    HasDerivAt (fun x : ℝ => Real.sin (k * x)) (Real.cos (k * θ) * k) θ := by
  have h := ((hasDerivAt_id θ).const_mul k).sin
  simpa using h

theorem ode_solution {k : ℝ} (hk : 0 < k) {φ φ₁ : ℝ → ℝ}
    (h1 : ∀ θ, HasDerivAt φ (φ₁ θ) θ) (h2 : ∀ θ, HasDerivAt φ₁ (-(k ^ 2) * φ θ) θ) (θ : ℝ) :
    φ θ = φ 0 * Real.cos (k * θ) + φ₁ 0 / k * Real.sin (k * θ) := by
  set a : ℝ := φ 0 with ha
  set b : ℝ := φ₁ 0 / k with hb
  have hbk : b * k = φ₁ 0 := by rw [hb]; field_simp
  let E : ℝ → ℝ := fun x => φ x - (a * Real.cos (k * x) + b * Real.sin (k * x))
  let E₁ : ℝ → ℝ := fun x => φ₁ x - (-(a * k) * Real.sin (k * x) + φ₁ 0 * Real.cos (k * x))
  have hE : ∀ x, HasDerivAt E (E₁ x) x := by
    intro x
    have h := (h1 x).sub (((hasDerivAt_cos_mul k x).const_mul a).add
      ((hasDerivAt_sin_mul k x).const_mul b))
    convert h using 1
    simp only [E₁]
    rw [← hbk]
    ring
  have hE₁ : ∀ x, HasDerivAt E₁ (-(k ^ 2) * E x) x := by
    intro x
    have h := (h2 x).sub ((((hasDerivAt_sin_mul k x).const_mul (-(a * k))).add
      ((hasDerivAt_cos_mul k x).const_mul (φ₁ 0))))
    convert h using 1
    simp only [E]
    rw [← hbk]
    ring
  let Q : ℝ → ℝ := fun x => E₁ x ^ 2 + k ^ 2 * E x ^ 2
  have hQ : ∀ x, HasDerivAt Q 0 x := by
    intro x
    have h := ((hE₁ x).pow 2).add (((hE x).pow 2).const_mul (k ^ 2))
    convert h using 1
    simp
    ring
  have hconst : Q θ = Q 0 := is_const_of_deriv_eq_zero (fun x => (hQ x).differentiableAt)
    (fun x => (hQ x).deriv) θ 0
  have hQ0 : Q 0 = 0 := by
    simp only [Q, E, E₁]
    simp [ha]
  have hEθ : E θ = 0 := by
    have h : k ^ 2 * E θ ^ 2 ≤ 0 := by
      have := hconst
      have hsq : 0 ≤ E₁ θ ^ 2 := sq_nonneg _
      rw [hQ0] at this
      simp only [Q] at this
      linarith
    have hk2 : 0 < k ^ 2 := by positivity
    have : E θ ^ 2 ≤ 0 := by nlinarith
    exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm this (sq_nonneg _))
  simp only [E] at hEθ
  linarith

theorem sin_form {a b k : ℝ} (hk : 0 < k) (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ θ₀ A : ℝ, 0 < A ∧ ∀ t : ℝ,
      a * Real.cos (k * (θ₀ + t)) + b * Real.sin (k * (θ₀ + t)) = A * Real.sin (k * t) := by
  let z : ℂ := ⟨b, a⟩
  have hz : z ≠ 0 := by
    intro h
    rcases hab with ha | hb
    · exact ha (by simpa [z] using congrArg Complex.im h)
    · exact hb (by simpa [z] using congrArg Complex.re h)
  refine ⟨-(Complex.arg z) / k, ‖z‖, norm_pos_iff.mpr hz, fun t => ?_⟩
  have hb : b = ‖z‖ * Real.cos (Complex.arg z) := (Complex.norm_mul_cos_arg z).symm
  have ha : a = ‖z‖ * Real.sin (Complex.arg z) := (Complex.norm_mul_sin_arg z).symm
  have hx : k * (-(Complex.arg z) / k + t) = k * t - Complex.arg z := by
    field_simp
    ring
  rw [hx, ha, hb, Real.cos_sub, Real.sin_sub]
  have := Real.sin_sq_add_cos_sq (Complex.arg z)
  linear_combination (‖z‖ * Real.sin (k * t)) * this

theorem principal_jets_harmonic {w : ℂ → ℝ} {p : ℂ} {n : ℕ} (e : Fin 2 → ℂ)
    (hw : ContDiffAt ℝ ∞ w p) {A : Fin 2 → Fin 2 → ℂ → ℝ} {β : Fin 2 → ℂ → ℝ} {c : ℂ → ℝ}
    (hA : ∀ i j, ContDiffAt ℝ ∞ (A i j) p) (hβ : ∀ i, ContDiffAt ℝ ∞ (β i) p)
    (hc : ContDiffAt ℝ ∞ c p)
    (heq : ∀ᶠ y in 𝓝 p, ∑ i, ∑ j, A i j y * iteratedFDeriv ℝ 2 w y ![e i, e j] +
      ∑ i, β i y * fderiv ℝ w y (e i) + c y * w y = 0)
    (hjet : ∀ j < n + 2, iteratedFDeriv ℝ j w p = 0) (h : ℂ) :
    ∑ i, ∑ j, A i j p * iteratedFDeriv ℝ (n + 2) w p
      (Fin.cons (e j) (Fin.cons (e i) (fun _ : Fin n => h))) = 0 := by
  classical
  let L : ℝ → ℂ := fun s => p + s • h
  have hLp : L 0 = p := by simp [L]
  have hLc : ContDiff ℝ ∞ L := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hline : ∀ {F : ℂ → ℝ}, ContDiffAt ℝ ∞ F p → ∀ m : ℕ,
      ContDiffAt ℝ (m : WithTop ℕ∞) (fun s : ℝ => F (L s)) 0 := by
    intro F hF m
    have hF' : ContDiffAt ℝ ∞ F (L 0) := by rw [hLp]; exact hF
    have h1 : ContDiffAt ℝ ∞ (fun s : ℝ => F (L s)) 0 := hF'.comp 0 hLc.contDiffAt
    exact h1.of_le (by exact_mod_cast le_top)
  let ψ : Fin 2 → Fin 2 → ℂ → ℝ := fun i j y => fderiv ℝ (fderiv ℝ w) y (e i) (e j)
  let χ : Fin 2 → ℂ → ℝ := fun i y => fderiv ℝ w y (e i)
  have hwd : ContDiffAt ℝ ∞ (fderiv ℝ w) p := hw.fderiv_right (by simp)
  have hwdd : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ w)) p := hwd.fderiv_right (by simp)
  have hψ : ∀ i j, ContDiffAt ℝ ∞ (ψ i j) p := fun i j =>
    (hwdd.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have hχ : ∀ i, ContDiffAt ℝ ∞ (χ i) p := fun i => hwd.clm_apply contDiffAt_const
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∑ i, ∑ j, A i j (L s) * ψ i j (L s) +
      ∑ i, β i (L s) * χ i (L s) + c (L s) * w (L s) = 0 := by
    have hlim : Filter.Tendsto L (𝓝 0) (𝓝 p) := by
      rw [← hLp]
      exact hLc.continuous.tendsto 0
    filter_upwards [hlim.eventually heq] with s hs
    simpa only [ψ, χ, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] using hs
  have hfun : (fun s : ℝ => ∑ i, ∑ j, A i j (L s) * ψ i j (L s) +
      ∑ i, β i (L s) * χ i (L s) + c (L s) * w (L s)) =ᶠ[𝓝 0] (0 : ℝ → ℝ) := by
    filter_upwards [hev] with s hs
    simpa using hs
  have h0 : iteratedDeriv n (fun s : ℝ => ∑ i, ∑ j, A i j (L s) * ψ i j (L s) +
      ∑ i, β i (L s) * χ i (L s) + c (L s) * w (L s)) 0 = 0 := by
    rw [hfun.iteratedDeriv_eq, iteratedDeriv_const_zero]
  have hjψ : ∀ i j, ∀ l ≤ n, iteratedDeriv l (fun s : ℝ => ψ i j (L s)) 0 =
      iteratedFDeriv ℝ (l + 2) w p (Fin.cons (e j) (Fin.cons (e i) (fun _ : Fin l => h))) := by
    intro i j l _
    rw [iteratedDeriv_line (x := p) (v := h) (hψ i j) l]
    exact iteratedFDeriv_fderiv_fderiv_apply hw l (e i) (e j) (fun _ => h)
  have hjχ : ∀ i, ∀ l ≤ n, iteratedDeriv l (fun s : ℝ => χ i (L s)) 0 =
      iteratedFDeriv ℝ (l + 1) w p (Fin.cons (e i) (fun _ : Fin l => h)) := by
    intro i l _
    rw [iteratedDeriv_line (x := p) (v := h) (hχ i) l]
    exact iteratedFDeriv_fderiv_apply hw l (e i) (fun _ => h)
  have hjw : ∀ l, iteratedDeriv l (fun s : ℝ => w (L s)) 0 =
      iteratedFDeriv ℝ l w p (fun _ => h) := fun l => iteratedDeriv_line (x := p) (v := h) hw l
  have hF₁ : ∀ i j, ContDiffAt ℝ (n : WithTop ℕ∞)
      (fun s : ℝ => A i j (L s) * ψ i j (L s)) 0 := fun i j =>
    (hline (hA i j) n).mul (hline (hψ i j) n)
  have hF₂ : ∀ i, ContDiffAt ℝ (n : WithTop ℕ∞) (fun s : ℝ => β i (L s) * χ i (L s)) 0 :=
    fun i => (hline (hβ i) n).mul (hline (hχ i) n)
  have hF₃ : ContDiffAt ℝ (n : WithTop ℕ∞) (fun s : ℝ => c (L s) * w (L s)) 0 :=
    (hline hc n).mul (hline hw n)
  have hT₁ : ∀ i j, iteratedDeriv n (fun s : ℝ => A i j (L s) * ψ i j (L s)) 0 =
      A i j p * iteratedFDeriv ℝ (n + 2) w p
        (Fin.cons (e j) (Fin.cons (e i) (fun _ : Fin n => h))) := by
    intro i j
    rw [iteratedDeriv_mul_of_vanishing n (hline (hA i j) n) (hline (hψ i j) n), hLp,
      hjψ i j n le_rfl]
    intro l hl
    rw [hjψ i j l hl.le, hjet (l + 2) (by omega)]
    simp
  have hT₂ : ∀ i, iteratedDeriv n (fun s : ℝ => β i (L s) * χ i (L s)) 0 = 0 := by
    intro i
    rw [iteratedDeriv_mul_of_vanishing n (hline (hβ i) n) (hline (hχ i) n), hjχ i n le_rfl,
      hjet (n + 1) (by omega)]
    · simp
    · intro l hl
      rw [hjχ i l hl.le, hjet (l + 1) (by omega)]
      simp
  have hT₃ : iteratedDeriv n (fun s : ℝ => c (L s) * w (L s)) 0 = 0 := by
    rw [iteratedDeriv_mul_of_vanishing n (hline hc n) (hline hw n), hjw n,
      hjet n (by omega)]
    · simp
    · intro l hl
      rw [hjw l, hjet l (by omega)]
      simp
  have hS₁i : ∀ i, ContDiffAt ℝ (n : WithTop ℕ∞)
      (fun s : ℝ => ∑ j, A i j (L s) * ψ i j (L s)) 0 := fun i =>
    ContDiffAt.sum fun j _ => hF₁ i j
  have hS₁ : ContDiffAt ℝ (n : WithTop ℕ∞)
      (fun s : ℝ => ∑ i, ∑ j, A i j (L s) * ψ i j (L s)) 0 :=
    ContDiffAt.sum fun i _ => hS₁i i
  have hS₂ : ContDiffAt ℝ (n : WithTop ℕ∞) (fun s : ℝ => ∑ i, β i (L s) * χ i (L s)) 0 :=
    ContDiffAt.sum fun i _ => hF₂ i
  rw [iteratedDeriv_fun_add (hS₁.add hS₂) hF₃, iteratedDeriv_fun_add hS₁ hS₂,
    iteratedDeriv_fun_sum (fun i _ => hS₁i i), iteratedDeriv_fun_sum (fun i _ => hF₂ i),
    hT₃] at h0
  have hinner : ∀ i, iteratedDeriv n (fun s : ℝ => ∑ j, A i j (L s) * ψ i j (L s)) 0 =
      ∑ j, A i j p * iteratedFDeriv ℝ (n + 2) w p
        (Fin.cons (e j) (Fin.cons (e i) (fun _ : Fin n => h))) := by
    intro i
    rw [iteratedDeriv_fun_sum (fun j _ => hF₁ i j)]
    exact Finset.sum_congr rfl fun j _ => hT₁ i j
  simp only [hinner, hT₂, Finset.sum_const_zero, add_zero] at h0
  exact h0

def complexPlaneBasis : Fin 2 → ℂ := ![1, Complex.I]

theorem T_exp_eq_circ (T : ℂ ≃L[ℝ] ℂ) (θ : ℝ) :
    T (Complex.exp ((θ : ℂ) * Complex.I)) = circlePoint (T 1) (T Complex.I) θ := by
  have h : Complex.exp ((θ : ℂ) * Complex.I) = Real.cos θ • (1 : ℂ) + Real.sin θ • Complex.I := by
    rw [Complex.exp_mul_I]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.real_smul]
  rw [h, map_add, map_smul, map_smul]
  rfl

theorem sin_form_of_ode {k : ℕ} (hk : 1 ≤ k)
    (S : ContinuousMultilinearMap ℝ (fun _ : Fin k => ℂ) ℝ)
    (hS : ∀ (σ : Equiv.Perm (Fin k)) (v : Fin k → ℂ), S (v ∘ σ) = S v) (hS0 : S ≠ 0)
    (T : ℂ ≃L[ℝ] ℂ) (φ₁ : ℝ → ℝ)
    (h1 : ∀ θ : ℝ, HasDerivAt (fun s : ℝ => S (fun _ => T (Complex.exp ((s : ℂ) * Complex.I))))
      (φ₁ θ) θ)
    (h2 : ∀ θ : ℝ, HasDerivAt φ₁ (-((k : ℝ) ^ 2) *
      S (fun _ => T (Complex.exp ((θ : ℂ) * Complex.I)))) θ) :
    ∃ θ₀ A : ℝ, 0 < A ∧ ∀ t : ℝ,
      S (fun _ => T (Complex.exp (((θ₀ + t : ℝ) : ℂ) * Complex.I))) = A * Real.sin (k * t) := by
  set φ : ℝ → ℝ := fun s => S (fun _ => T (Complex.exp ((s : ℂ) * Complex.I))) with hφ
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hsol := ode_solution hkpos h1 h2
  have hnz : φ 0 ≠ 0 ∨ φ₁ 0 / k ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨ha, hb⟩ := hcon
    have hφ0 : ∀ θ, φ θ = 0 := by
      intro θ
      rw [hsol θ, ha, hb]
      simp
    apply hS0
    refine multilinear_eq_zero_of_diag_zero S hS (fun h => ?_)
    set y : ℂ := T.symm h with hy
    have hyexp : (‖y‖ : ℂ) * Complex.exp ((y.arg : ℂ) * Complex.I) = y :=
      Complex.norm_mul_exp_arg_mul_I y
    have hTy : h = ‖y‖ • T (Complex.exp ((y.arg : ℂ) * Complex.I)) := by
      rw [← map_smul, Complex.real_smul, hyexp, hy]
      simp
    rw [hTy]
    have := S.map_smul_univ (fun _ : Fin k => ‖y‖)
      (fun _ : Fin k => T (Complex.exp ((y.arg : ℂ) * Complex.I)))
    rw [this]
    have h0 := hφ0 y.arg
    simp only [hφ] at h0
    rw [h0]
    simp
  obtain ⟨θ₀, A, hA, hform⟩ := sin_form (a := φ 0) (b := φ₁ 0 / k) hkpos hnz
  refine ⟨θ₀, A, hA, fun t => ?_⟩
  have := hsol (θ₀ + t)
  simp only [hφ] at this
  rw [this]
  exact hform t

theorem bil_expand {n : ℕ} (S : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 2) => ℂ) ℝ)
    (r : Fin n → ℂ) (ξ : ℂ) :
    S (Fin.cons ξ (Fin.cons ξ r)) =
      ξ.re * ξ.re * S (Fin.cons 1 (Fin.cons 1 r)) +
      ξ.re * ξ.im * S (Fin.cons 1 (Fin.cons Complex.I r)) +
      ξ.im * ξ.re * S (Fin.cons Complex.I (Fin.cons 1 r)) +
      ξ.im * ξ.im * S (Fin.cons Complex.I (Fin.cons Complex.I r)) := by
  have B1 : ∀ (x y : ℂ) (a b : ℝ) (v : ℂ),
      S (Fin.cons (a • x + b • y) (Fin.cons v r)) =
        a * S (Fin.cons x (Fin.cons v r)) + b * S (Fin.cons y (Fin.cons v r)) := by
    intro x y a b v
    rw [S.cons_add, S.cons_smul, S.cons_smul]
    simp
  have B2 : ∀ (u x y : ℂ) (a b : ℝ),
      S (Fin.cons u (Fin.cons (a • x + b • y) r)) =
        a * S (Fin.cons u (Fin.cons x r)) + b * S (Fin.cons u (Fin.cons y r)) := by
    intro u x y a b
    have e : ∀ v : ℂ, S (Fin.cons u (Fin.cons v r)) = (S.curryLeft u) (Fin.cons v r) :=
      fun v => (ContinuousMultilinearMap.curryLeft_apply _ _ _).symm
    rw [e, e, e, (S.curryLeft u).cons_add, (S.curryLeft u).cons_smul,
      (S.curryLeft u).cons_smul]
    simp
  have hξ : ξ = ξ.re • (1 : ℂ) + ξ.im • Complex.I := by
    apply Complex.ext <;> simp
  have key : ∀ x y : ℝ, S (Fin.cons (x • (1 : ℂ) + y • Complex.I)
      (Fin.cons (x • (1 : ℂ) + y • Complex.I) r)) =
      x * x * S (Fin.cons 1 (Fin.cons 1 r)) + x * y * S (Fin.cons 1 (Fin.cons Complex.I r)) +
      y * x * S (Fin.cons Complex.I (Fin.cons 1 r)) +
      y * y * S (Fin.cons Complex.I (Fin.cons Complex.I r)) := by
    intro x y
    rw [B1, B2, B2]
    ring
  have := key ξ.re ξ.im
  rwa [← hξ] at this

theorem principal_part_harmonic {w : ℂ → ℝ} {p : ℂ} {k : ℕ} (hk : 1 ≤ k)
    (hw : AnalyticAt ℝ w p) {A : Fin 2 → Fin 2 → ℂ → ℝ} {β : Fin 2 → ℂ → ℝ} {c : ℂ → ℝ}
    (hA : ∀ i j, ContDiffAt ℝ ∞ (A i j) p) (hβ : ∀ i, ContDiffAt ℝ ∞ (β i) p)
    (hc : ContDiffAt ℝ ∞ c p)
    (heq : ∀ᶠ y in 𝓝 p, ∑ i, ∑ j, A i j y *
        iteratedFDeriv ℝ 2 w y ![complexPlaneBasis i, complexPlaneBasis j] +
      ∑ i, β i y * fderiv ℝ w y (complexPlaneBasis i) + c y * w y = 0)
    (hjet : ∀ j < k, iteratedFDeriv ℝ j w p = 0) (hjk : iteratedFDeriv ℝ k w p ≠ 0)
    (T : ℂ ≃L[ℝ] ℂ)
    (hT : ∀ i j : Fin 2, ∑ l : Fin 2, ![Complex.re, Complex.im] i (T (complexPlaneBasis l)) *
      ![Complex.re, Complex.im] j (T (complexPlaneBasis l)) = A i j p) :
    ∃ θ₀ A₀ : ℝ, 0 < A₀ ∧ ∀ t : ℝ,
      iteratedFDeriv ℝ k w p (fun _ => T (Complex.exp (((θ₀ + t : ℝ) : ℂ) * Complex.I))) =
        A₀ * Real.sin (k * t) := by
  have hwi : ContDiffAt ℝ ∞ w p := hw.contDiffAt.of_le (by exact_mod_cast le_top)
  have hsym : ∀ (σ : Equiv.Perm (Fin k)) (v : Fin k → ℂ),
      iteratedFDeriv ℝ k w p (v ∘ σ) = iteratedFDeriv ℝ k w p v :=
    fun σ v => hw.contDiffAt.iteratedFDeriv_comp_perm v σ
  rcases k with _ | _ | n
  · omega
  · set S := iteratedFDeriv ℝ 1 w p with hS
    refine sin_form_of_ode (le_refl 1) S hsym hjk T
      (fun θ => S (fun _ => circleVelocity (T 1) (T Complex.I) θ)) (fun θ => ?_) (fun θ => ?_)
    · have h := hasDerivAt_diag (n := 0) S hsym (hasDerivAt_circ (T 1) (T Complex.I) θ)
      simp only [T_exp_eq_circ]
      convert h using 1
      have : (Fin.cons (circleVelocity (T 1) (T Complex.I) θ)
          (fun _ : Fin 0 => circlePoint (T 1) (T Complex.I) θ) : Fin 1 → ℂ) =
          fun _ => circleVelocity (T 1) (T Complex.I) θ := by
        funext i
        simp [Fin.fin_one_eq_zero i]
      rw [this]
      simp
    · have h := hasDerivAt_diag (n := 0) S hsym (hasDerivAt_circVel (T 1) (T Complex.I) θ)
      simp only [T_exp_eq_circ]
      convert h using 1
      have hneg := S.map_smul_univ (fun _ : Fin 1 => (-1 : ℝ))
        (fun _ : Fin 1 => circlePoint (T 1) (T Complex.I) θ)
      simp only [neg_smul, one_smul, Finset.univ_unique, Finset.prod_singleton] at hneg
      have : (Fin.cons (-circlePoint (T 1) (T Complex.I) θ)
          (fun _ : Fin 0 => circleVelocity (T 1) (T Complex.I) θ) : Fin 1 → ℂ) =
          fun _ => -circlePoint (T 1) (T Complex.I) θ := by
        funext i
        simp [Fin.fin_one_eq_zero i]
      rw [this, hneg]
      simp
  · set S := iteratedFDeriv ℝ (n + 2) w p with hS
    have hharm : ∀ h : ℂ, S (Fin.cons (T 1) (Fin.cons (T 1) (fun _ : Fin n => h))) +
        S (Fin.cons (T Complex.I) (Fin.cons (T Complex.I) (fun _ : Fin n => h))) = 0 := by
      intro h
      have hH1 := principal_jets_harmonic (e := complexPlaneBasis) (n := n) hwi hA hβ hc heq
        (fun j hj => hjet j hj) h
      have e0 : complexPlaneBasis 0 = 1 := by simp [complexPlaneBasis]
      have e1 : complexPlaneBasis 1 = Complex.I := by simp [complexPlaneBasis]
      have h00 := hT 0 0
      have h01 := hT 0 1
      have h10 := hT 1 0
      have h11 := hT 1 1
      simp only [Fin.sum_univ_two, e0, e1, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h00 h01 h10 h11
      simp only [Fin.sum_univ_two, e0, e1] at hH1
      rw [← h00, ← h01, ← h10, ← h11] at hH1
      rw [bil_expand S (fun _ : Fin n => h) (T 1),
        bil_expand S (fun _ : Fin n => h) (T Complex.I)]
      linear_combination hH1
    have hd := fun θ => angular_ode S hsym (T 1) (T Complex.I) hharm θ
    refine sin_form_of_ode (by omega) S hsym hjk T
      (fun θ => ((n : ℝ) + 2) * S (Fin.cons (circleVelocity (T 1) (T Complex.I) θ)
        (fun _ : Fin (n + 1) => circlePoint (T 1) (T Complex.I) θ))) (fun θ => ?_) (fun θ => ?_)
    · simpa only [T_exp_eq_circ] using (hd θ).1
    · simp only [T_exp_eq_circ]
      convert (hd θ).2 using 2
      push_cast
      ring

end DifferentialGeometry.Analysis

end
