module

public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Order.CompleteLattice.Finset
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import DifferentialGeometry.Analysis.Schauder.Holder.Interpolation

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
end
section UniformLimitsDeriv

noncomputable section

open Set Filter
open scoped Topology NNReal

namespace DifferentialGeometry.Analysis.Calculus

private theorem derivative_uniform_cauchy_on_ball
    {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter ι} {f : ι → E → F} {u : E → F} {C α : ℝ≥0}
    {center : E} {r R : ℝ} (hrR : r < R)
    (hα : 0 < α)
    (hf : ∀ i, ∀ x ∈ Metric.ball center R, DifferentiableAt ℝ (f i) x)
    (hD : ∀ i, HolderOnWith C α (fderiv ℝ (f i)) (Metric.ball center R))
    (hu : TendstoUniformlyOn f u l (Metric.ball center R)) :
    UniformCauchySeqOn (fun i => fderiv ℝ (f i)) l (Metric.ball center r) := by
  intro s hs
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_uniformity_dist.mp hs
  have hlim : Tendsto (fun δ : ℝ => (C + C : ℝ≥0) * δ ^ (α : ℝ))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, id_eq] using tendsto_const_nhds.mul
      ((tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero
        (show 0 < (α : ℝ) from hα))
  have hbuffer : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < R - r :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_lt_const (sub_pos.mpr hrR)
  obtain ⟨δ, hδ, hδsmall, hδbuffer⟩ :=
    (eventually_mem_nhdsWithin.and
      ((hlim.eventually (gt_mem_nhds (half_pos hε))).and hbuffer)).exists
  change 0 < δ at hδ
  have hsmall := (Metric.tendstoUniformlyOn_iff.mp hu) (ε * δ / 16) (by positivity)
  filter_upwards [hsmall.prod_mk hsmall] with p hp
  intro x hx
  apply hεs
  have hsub : ∀ z ∈ Metric.ball center R, ‖(f p.1 - f p.2) z‖ ≤ ε * δ / 8 := by
    intro z hz
    have hh := dist_triangle (f p.1 z) (u z) (f p.2 z)
    have h1 := hp.1 z hz
    have h2 := hp.2 z hz
    rw [dist_comm] at h1
    change ‖f p.1 z - f p.2 z‖ ≤ _
    rw [← dist_eq_norm]
    linarith
  have hhold : HolderOnWith (C + C) α (fderiv ℝ (f p.1 - f p.2))
      (Metric.ball center R) := by
    have hh := DifferentialGeometry.Analysis.Schauder.holderWith_sub (hD p.1).holderWith (hD p.2).holderWith
    intro z hz w hw
    rw [fderiv_sub (hf p.1 z hz) (hf p.2 z hz),
      fderiv_sub (hf p.1 w hw) (hf p.2 w hw)]
    exact hh ⟨z, hz⟩ ⟨w, hw⟩
  have hxR : x ∈ Metric.ball center R :=
    Metric.mem_ball.mpr ((Metric.mem_ball.mp hx).trans hrR)
  have hstep : ∀ v : E, ‖v‖ = 1 → x + δ • v ∈ Metric.ball center R := by
    intro v hv
    rw [Metric.mem_ball]
    calc
      dist (x + δ • v) center ≤ dist (x + δ • v) x + dist x center :=
        dist_triangle _ _ _
      _ = δ + dist x center := by
        congr 1
        rw [dist_eq_norm]
        simp only [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le,
          hv, mul_one]
      _ < δ + r := by linarith [Metric.mem_ball.mp hx]
      _ < R := by linarith
  have hest := DifferentialGeometry.Analysis.Schauder.norm_fderiv_le_at_scale_on
    (M := ⟨ε * δ / 8, by positivity⟩) (convex_ball center R)
    (fun z hz => (hf p.1 z hz).sub (hf p.2 z hz)) hhold hsub hδ hxR hstep
  rw [fderiv_sub (hf p.1 x hxR) (hf p.2 x hxR)] at hest
  rw [dist_eq_norm]
  have heq : 2 * (ε * δ / 8) / δ = ε / 4 := by
    field_simp [hδ.ne']
    ring
  change ‖fderiv ℝ (f p.1) x - fderiv ℝ (f p.2) x‖ ≤
    2 * (ε * δ / 8) / δ + (C + C : ℝ≥0) * δ ^ (α : ℝ) at hest
  rw [heq] at hest
  linarith

private theorem differentiable_and_derivative_convergence_on_ball
    {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {l : Filter ι} [NeBot l] {f : ι → E → F} {u : E → F} {C α : ℝ≥0}
    {center : E} {r R : ℝ} (hrR : r < R)
    (hα : 0 < α)
    (hf : ∀ i, ∀ x ∈ Metric.ball center R, DifferentiableAt ℝ (f i) x)
    (hD : ∀ i, HolderOnWith C α (fderiv ℝ (f i)) (Metric.ball center R))
    (hu : TendstoUniformlyOn f u l (Metric.ball center R)) :
    (∀ x ∈ Metric.ball center r, DifferentiableAt ℝ u x) ∧
      TendstoUniformlyOn (fun i => fderiv ℝ (f i)) (fderiv ℝ u) l
        (Metric.ball center r) := by
  have hc := derivative_uniform_cauchy_on_ball hrR hα hf hD hu
  let q : E → E →L[ℝ] F := fun x => limUnder l (fun i => fderiv ℝ (f i) x)
  have hq (x : E) (hx : x ∈ Metric.ball center r) :
      Tendsto (fun i => fderiv ℝ (f i) x) l (𝓝 (q x)) :=
    (hc.cauchy_map hx).le_nhds_lim
  have hconv := hc.tendstoUniformlyOn_of_tendsto hq
  have hinner : Metric.ball center r ⊆ Metric.ball center R := by
    intro x hx
    exact Metric.mem_ball.mpr ((Metric.mem_ball.mp hx).trans hrR)
  have hactual : ∀ x ∈ Metric.ball center r, HasFDerivAt u (q x) x := by
    intro x hx
    exact hasFDerivAt_of_tendstoUniformlyOn Metric.isOpen_ball hconv
      (fun i y hy => (hf i y (hinner hy)).hasFDerivAt)
      (fun y hy => hu.tendsto_at (hinner hy)) hx
  exact ⟨fun x hx => (hactual x hx).differentiableAt,
    hconv.congr_right (fun x hx => (hactual x hx).fderiv.symm)⟩

theorem differentiableOn_and_tendstoUniformlyOn_fderiv_of_holderOnWith_ball
    {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {l : Filter ι} [NeBot l] {f : ι → E → F} {u : E → F} {C α : ℝ≥0}
    {center : E} {r R : ℝ} (hrR : r < R) (hα : 0 < α)
    (hf : ∀ i, ∀ x ∈ Metric.ball center R, DifferentiableAt ℝ (f i) x)
    (hD : ∀ i, HolderOnWith C α (fderiv ℝ (f i)) (Metric.ball center R))
    (hu : TendstoUniformlyOn f u l (Metric.ball center R)) :
    DifferentiableOn ℝ u (Metric.ball center r) ∧
      TendstoUniformlyOn (fun i => fderiv ℝ (f i)) (fderiv ℝ u) l
        (Metric.ball center r) :=
  ⟨fun x hx => ((differentiable_and_derivative_convergence_on_ball
      hrR hα hf hD hu).1 x hx).differentiableWithinAt,
    (differentiable_and_derivative_convergence_on_ball hrR hα hf hD hu).2⟩

private theorem tendstoUniformlyOn_finset_biUnion
    {ι α β δ : Type*} [UniformSpace β] {F : ι → α → β} {f : α → β} {p : Filter ι}
    {t : Finset δ} {s : δ → Set α}
    (h : ∀ d ∈ t, TendstoUniformlyOn F f p (s d)) :
    TendstoUniformlyOn F f p (⋃ d ∈ t, s d) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using tendstoUniformlyOn_empty (F := F) (f := f) (p := p)
  | insert a t ha ih =>
      have h1 : TendstoUniformlyOn F f p (s a) := h a (Finset.mem_insert_self a t)
      have h2 : TendstoUniformlyOn F f p (⋃ d ∈ t, s d) :=
        ih (fun d hd => h d (Finset.mem_insert_of_mem hd))
      have hunion : TendstoUniformlyOn F f p (s a ∪ ⋃ d ∈ t, s d) := by
        intro u hu
        filter_upwards [h1 u hu, h2 u hu] with n h1n h2n
        intro x hx
        rcases hx with hx | hx
        · exact h1n x hx
        · exact h2n x hx
      rw [Finset.set_biUnion_insert]
      exact hunion

theorem tendstoUniformlyOn_fderiv_of_uniform_holderOnWith
    {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {l : Filter ι} [NeBot l] {U K : Set E} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) {f : ι → E → F} {u : E → F} {C α : ℝ≥0} (hα : 0 < α)
    (hf : ∀ i, ∀ x ∈ U, DifferentiableAt ℝ (f i) x)
    (hD : ∀ i, HolderOnWith C α (fderiv ℝ (f i)) U)
    (hu : TendstoUniformlyOn f u l U) :
    TendstoUniformlyOn (fun i => fderiv ℝ (f i)) (fderiv ℝ u) l K := by
  classical
  have hrad : ∀ x : K, ∃ R : ℝ, 0 < R ∧ Metric.ball (x : E) R ⊆ U := by
    intro x
    obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.mp hU (x : E) (hKU x.2)
    exact ⟨R, hR, hRU⟩
  choose R hRpos hRU using hrad
  have hcover : K ⊆ ⋃ x : K, Metric.ball (x : E) (R x / 2) := by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (half_pos (hRpos ⟨y, hy⟩))⟩
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover
    (fun x : K => Metric.ball (x : E) (R x / 2)) (fun _ => Metric.isOpen_ball) hcover
  have hloc : ∀ x : K, TendstoUniformlyOn (fun i => fderiv ℝ (f i)) (fderiv ℝ u) l
      (Metric.ball (x : E) (R x / 2)) := by
    intro x
    exact (differentiableOn_and_tendstoUniformlyOn_fderiv_of_holderOnWith_ball
      (center := (x : E)) (r := R x / 2) (R := R x)
      (by linarith [hRpos x]) hα
      (fun i y hy => hf i y (hRU x hy))
      (fun i => (hD i).mono (hRU x))
      (hu.mono (hRU x))).2
  exact (tendstoUniformlyOn_finset_biUnion
    (t := T) (s := fun x : K => Metric.ball (x : E) (R x / 2))
    (fun d _ => hloc d)).mono hT

end DifferentialGeometry.Analysis.Calculus

namespace DifferentialGeometry.Analysis

theorem tendstoUniformlyOn_fderiv_of_uniformCauchySeqOn
    {E F J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {l : Filter J} [NeBot l] {U : Set E}
    (hU : IsOpen U) (f : J → E → F) (f₀ : E → F)
    (hf : ∀ i, DifferentiableOn ℝ (f i) U)
    (hc : UniformCauchySeqOn (fun i => fderiv ℝ (f i)) l U)
    (hlim : ∀ x ∈ U, Tendsto (fun i => f i x) l (𝓝 (f₀ x))) :
    TendstoUniformlyOn (fun i => fderiv ℝ (f i)) (fderiv ℝ f₀) l U := by
  let q : E → E →L[ℝ] F := fun x => limUnder l (fun i => fderiv ℝ (f i) x)
  have hq (x : E) (hx : x ∈ U) :
      Tendsto (fun i => fderiv ℝ (f i) x) l (𝓝 (q x)) :=
    (hc.cauchy_map hx).le_nhds_lim
  have hconv := hc.tendstoUniformlyOn_of_tendsto hq
  refine hconv.congr_right fun x hx => ?_
  exact (hasFDerivAt_of_tendstoUniformlyOn hU hconv
    (fun i y hy => ((hf i y hy).differentiableAt (hU.mem_nhds hy)).hasFDerivAt)
    hlim hx).fderiv.symm

section Iterated

open scoped ContDiff

variable {E F J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {l : Filter J} [NeBot l] {U : Set E}

theorem tendstoUniformlyOn_iteratedFDeriv_of_uniformCauchySeqOn
    (hU : IsOpen U) (f : J → E → F) (f₀ : E → F) (N : ℕ)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U)
    (hc : ∀ r ≤ N, UniformCauchySeqOn (fun i => iteratedFDeriv ℝ r (f i)) l U)
    (hlim : ∀ x ∈ U, Tendsto (fun i => f i x) l (𝓝 (f₀ x))) :
    ∀ r ≤ N, TendstoUniformlyOn (fun i => iteratedFDeriv ℝ r (f i))
      (iteratedFDeriv ℝ r f₀) l U := by
  intro r
  induction r with
  | zero =>
      intro hN
      refine (hc 0 hN).tendstoUniformlyOn_of_tendsto fun x hx => ?_
      simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def] using
        ((continuousMultilinearCurryFin0 ℝ E F).symm.continuous.tendsto (f₀ x)).comp
          (hlim x hx)
  | succ r ih =>
      intro hN
      let C := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (r + 1) => E) F
      have hc' : UniformCauchySeqOn
          (fun i => fderiv ℝ (iteratedFDeriv ℝ r (f i))) l U := by
        simpa only [fderiv_iteratedFDeriv] using
          C.isometry.uniformContinuous.comp_uniformCauchySeqOn (hc (r + 1) hN)
      have hd := DifferentialGeometry.Analysis.tendstoUniformlyOn_fderiv_of_uniformCauchySeqOn hU
        (fun i => iteratedFDeriv ℝ r (f i)) (iteratedFDeriv ℝ r f₀)
        (fun i x hx =>
          (((hf i x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv
            (by exact_mod_cast (ENat.natCast_lt_top r))).differentiableWithinAt)
        hc' (fun x hx => (ih (Nat.le_of_succ_le hN)).tendsto_at hx)
      simpa only [iteratedFDeriv_succ_eq_comp_left] using
        C.symm.isometry.uniformContinuous.comp_tendstoUniformlyOn hd

end Iterated

end DifferentialGeometry.Analysis
end
end UniformLimitsDeriv
