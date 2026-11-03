module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.MetricSpace.Cauchy

@[expose] public section

noncomputable section

open Filter Topology
open scoped ContDiff

namespace DifferentialGeometry.Analysis.Calculus

theorem exists_smooth_limit_of_uniformCauchy_iteratedFDeriv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : ℕ → E → F)
    (hf : ∀ n, ContDiff ℝ ∞ (f n))
    (h : ∀ j : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
      ∀ n n' : ℕ, N ≤ n → N ≤ n' → ∀ x : E,
        ‖iteratedFDeriv ℝ j (f n) x - iteratedFDeriv ℝ j (f n') x‖ ≤ ε) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧
      ∀ j : ℕ, TendstoUniformly
        (fun n x => iteratedFDeriv ℝ j (f n) x)
        (fun x => iteratedFDeriv ℝ j g x) atTop := by
  classical
  have hcauchy : ∀ (j : ℕ) (x : E),
      CauchySeq (fun n => iteratedFDeriv ℝ j (f n) x) := by
    intro j x
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := h j (ε / 2) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have hm' := hN m n hm hn x
    linarith
  let l : (j : ℕ) → E → (E [×j]→L[ℝ] F) := fun j x =>
    Classical.choose (cauchySeq_tendsto_of_complete (hcauchy j x))
  have hl : ∀ (j : ℕ) (x : E),
      Tendsto (fun n => iteratedFDeriv ℝ j (f n) x) atTop (𝓝 (l j x)) := by
    intro j x
    exact Classical.choose_spec (cauchySeq_tendsto_of_complete (hcauchy j x))
  let g : E → F := fun x => continuousMultilinearCurryFin0 ℝ E F (l 0 x)
  have huc : ∀ j : ℕ,
      UniformCauchySeqOn (fun n => iteratedFDeriv ℝ j (f n)) atTop Set.univ := by
    intro j
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := h j (ε / 2) (by positivity)
    refine ⟨N, fun m hm n hn x hx => ?_⟩
    rw [dist_eq_norm]
    have hm' := hN m n hm hn x
    linarith
  have htu : ∀ j : ℕ,
      TendstoUniformly (fun n x => iteratedFDeriv ℝ j (f n) x) (l j) atTop := by
    intro j
    rw [← tendstoUniformlyOn_univ]
    exact (huc j).tendstoUniformlyOn_of_tendsto
      (fun x hx => hl j x)
  have hderiv : ∀ (j : ℕ) (x : E),
      HasFDerivAt (l j)
        ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F)
          (l (j + 1) x)) x := by
    intro j x
    have htu' : TendstoUniformly
        (fun n y => (continuousMultilinearCurryLeftEquiv ℝ
          (fun _ : Fin (j + 1) => E) F)
            (iteratedFDeriv ℝ (j + 1) (f n) y))
        (fun y => (continuousMultilinearCurryLeftEquiv ℝ
          (fun _ : Fin (j + 1) => E) F) (l (j + 1) y)) atTop := by
      have htu_succ := htu (j + 1)
      rw [Metric.tendstoUniformly_iff] at htu_succ ⊢
      intro ε hε
      filter_upwards [htu_succ ε hε] with n hn y
      have hy := hn y
      rw [dist_eq_norm] at hy ⊢
      calc
        ‖(continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F)
              (l (j + 1) y) -
            (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F)
              (iteratedFDeriv ℝ (j + 1) (f n) y)‖ =
            ‖(continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F)
              (l (j + 1) y - iteratedFDeriv ℝ (j + 1) (f n) y)‖ := by
              rw [← map_sub]
        _ = ‖l (j + 1) y - iteratedFDeriv ℝ (j + 1) (f n) y‖ :=
              (continuousMultilinearCurryLeftEquiv ℝ
                (fun _ : Fin (j + 1) => E) F).norm_map
                (l (j + 1) y - iteratedFDeriv ℝ (j + 1) (f n) y)
        _ < ε := hy
    have hfderiv : ∀ n : ℕ, ∀ y : E,
        HasFDerivAt (iteratedFDeriv ℝ j (f n))
          ((continuousMultilinearCurryLeftEquiv ℝ
            (fun _ : Fin (j + 1) => E) F)
              (iteratedFDeriv ℝ (j + 1) (f n) y)) y := by
      intro n y
      have hdiff : Differentiable ℝ (iteratedFDeriv ℝ j (f n)) :=
        (hf n).differentiable_iteratedFDeriv (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top j))
      simpa only [fderiv_iteratedFDeriv, Function.comp_apply] using
        (hdiff y).hasFDerivAt
    exact hasFDerivAt_of_tendstoUniformly htu' hfderiv
      (fun y => hl j y) x
  have hiter : ∀ (j : ℕ) (x : E), iteratedFDeriv ℝ j g x = l j x := by
    intro j
    induction j with
    | zero =>
        intro x
        rw [iteratedFDeriv_zero_eq_comp]
        change (continuousMultilinearCurryFin0 ℝ E F).symm (g x) = l 0 x
        simp only [g, LinearIsometryEquiv.symm_apply_apply]
    | succ j ih =>
        intro x
        have hfun : iteratedFDeriv ℝ j g = l j := funext ih
        have hd : HasFDerivAt (iteratedFDeriv ℝ j g)
            ((continuousMultilinearCurryLeftEquiv ℝ
              (fun _ : Fin (j + 1) => E) F) (l (j + 1) x)) x := by
          simpa only [hfun] using hderiv j x
        rw [iteratedFDeriv_succ_eq_comp_left]
        change (continuousMultilinearCurryLeftEquiv ℝ
          (fun _ : Fin (j + 1) => E) F).symm
            (fderiv ℝ (iteratedFDeriv ℝ j g) x) = l (j + 1) x
        rw [hd.fderiv]
        exact (continuousMultilinearCurryLeftEquiv ℝ
          (fun _ : Fin (j + 1) => E) F).symm_apply_apply _
  refine ⟨g, ?_, ?_⟩
  · apply contDiff_of_differentiable_iteratedFDeriv
    intro j hj
    have hfun : (iteratedFDeriv ℝ j g) = l j := funext (hiter j)
    rw [hfun]
    exact fun x => (hderiv j x).differentiableAt
  · intro j
    have hfun : (fun x => iteratedFDeriv ℝ j g x) = l j := funext (hiter j)
    simpa only [hfun] using htu j

theorem tsupport_subset_of_tendstoUniformly
    {X : Type*} [TopologicalSpace X] [T2Space X]
    {f : ℕ → X → ℝ} {g : X → ℝ} {K : Set X}
    (hK : IsCompact K) (hsub : ∀ n, tsupport (f n) ⊆ K)
    (hlim : TendstoUniformly f g atTop) :
    tsupport g ⊆ K := by
  refine closure_minimal ?_ hK.isClosed
  intro x hx
  by_contra hxK
  have hzero : ∀ n, f n x = 0 := fun n =>
    image_eq_zero_of_notMem_tsupport (fun hmem => hxK (hsub n hmem))
  have htend : Tendsto (fun n => f n x) atTop (𝓝 (g x)) := hlim.tendsto_at x
  have hg : g x = 0 :=
    tendsto_nhds_unique htend (by simpa only [hzero] using tendsto_const_nhds)
  exact hx hg

theorem hasCompactSupport_of_tendstoUniformly
    {X : Type*} [TopologicalSpace X] [T2Space X]
    {f : ℕ → X → ℝ} {g : X → ℝ} {K : Set X}
    (hK : IsCompact K) (hsub : ∀ n, tsupport (f n) ⊆ K)
    (hlim : TendstoUniformly f g atTop) :
    HasCompactSupport g :=
  HasCompactSupport.of_support_subset_isCompact hK
    ((subset_tsupport g).trans (tsupport_subset_of_tendstoUniformly hK hsub hlim))


end DifferentialGeometry.Analysis.Calculus
