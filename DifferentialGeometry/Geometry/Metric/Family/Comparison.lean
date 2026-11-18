module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import DifferentialGeometry.Analysis.ODE.Gronwall.Logarithmic
public import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling
public import DifferentialGeometry.Geometry.Metric.Variation.TimeDerivativeBounds
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Ricci.Basic

@[expose] public section

open Manifold Set
open DifferentialGeometry.Geometry.Curvature
open scoped ContDiff Manifold ENNReal

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem inner_le_exp_mul_inner_of_abs_deriv_le
    (g : ℝ → SmoothRiemannianMetric I M) {a b K s t : ℝ}
    (x : M) (v : TangentSpace I x)
    (hderiv : ∀ r ∈ Icc a b,
      ∃ d : ℝ, HasDerivWithinAt (fun u => (g u).inner x v v) d (Icc a b) r ∧
        |d| ≤ K * (g r).inner x v v)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    (g s).inner x v v ≤ Real.exp (K * |s - t|) * (g t).inner x v v := by
  classical
  by_cases hst : s = t
  · subst s
    simp only [sub_self, abs_zero, mul_zero, Real.exp_zero, one_mul, le_refl]
  rcases eq_or_ne v 0 with rfl | hv
  · simp only [map_zero, mul_zero, le_refl]
  have hpos (r : ℝ) : 0 < (g r).inner x v v := (g r).pos x v hv
  choose d hd hbound using hderiv
  let f' : ℝ → ℝ := fun r => if hr : r ∈ Icc a b then d r hr / (g r).inner x v v else 0
  have hlogderiv (r : ℝ) (hr : r ∈ Icc a b) :
      HasDerivWithinAt (fun u => Real.log ((g u).inner x v v))
        (f' r) (Icc a b) r := by
    simpa only [f', dite_eq_left hr] using (hd r hr).log (hpos r).ne'
  have hlogbound (r : ℝ) (hr : r ∈ Icc a b) : ‖f' r‖ ≤ K := by
    dsimp only [f']
    rw [dite_eq_left hr]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hpos r), div_le_iff₀ (hpos r)]
    exact hbound r hr
  have hlog := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    hlogderiv hlogbound ht hs
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hlog
  have hle : Real.log ((g s).inner x v v) ≤
      K * |s - t| + Real.log ((g t).inner x v v) := by
    linarith [le_abs_self (Real.log ((g s).inner x v v) - Real.log ((g t).inner x v v))]
  calc
    (g s).inner x v v = Real.exp (Real.log ((g s).inner x v v)) :=
      (Real.exp_log (hpos s)).symm
    _ ≤ Real.exp (K * |s - t| + Real.log ((g t).inner x v v)) :=
      Real.exp_le_exp.mpr hle
    _ = Real.exp (K * |s - t|) * (g t).inner x v v := by
      rw [Real.exp_add, Real.exp_log (hpos t)]

theorem riemannianEDistOf_le_exp_mul_of_abs_deriv_le
    (g : ℝ → SmoothRiemannianMetric I M) {a b K s t : ℝ}
    (hderiv : ∀ r ∈ Icc a b, ∀ x : M, ∀ v : TangentSpace I x,
      ∃ d : ℝ, HasDerivWithinAt (fun u => (g u).inner x v v) d (Icc a b) r ∧
        |d| ≤ K * (g r).inner x v v)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (x y : M) :
    riemannianEDistOf (g s) x y ≤
      ENNReal.ofReal (Real.exp ((K / 2) * |s - t|)) * riemannianEDistOf (g t) x y := by
  have h := edistOf_le_of_quad (g t) (g s) (Real.exp_pos (K * |s - t|))
    (fun z v => inner_le_exp_mul_inner_of_abs_deriv_le g z v
      (fun r hr => hderiv r hr z v) hs ht) x y
  rw [← Real.exp_half, show K * |s - t| / 2 = (K / 2) * |s - t| by ring] at h
  exact h

private theorem le_exp_mul_of_hasDerivWithinAt_le
    (f f' : ℝ → ℝ) {a b delta : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ q ∈ Ioo a b, HasDerivWithinAt f (f' q) (Ioo a b) q)
    (hbound : ∀ q ∈ Ioo a b, f' q ≤ 2 * delta * f q) :
    f b ≤ Real.exp (2 * delta * (b - a)) * f a := by
  let F : ℝ → ℝ := fun s => Real.exp (-(2 * delta * (s - a))) * f s
  let F' : ℝ → ℝ := fun s => Real.exp (-(2 * delta * (s - a))) *
    (-(2 * delta) * f s + f' s)
  have hexpcont : ContinuousOn (fun s : ℝ => Real.exp (-(2 * delta * (s - a)))) (Icc a b) := by
    fun_prop
  have hFcont : ContinuousOn F (Icc a b) := by
    dsimp only [F]
    exact hexpcont.mul hcont
  have hFderiv : ∀ s ∈ interior (Icc a b), HasDerivWithinAt F (F' s) (interior (Icc a b)) s := by
    intro s hs
    rw [interior_Icc] at hs
    have hexp : HasDerivAt (fun r : ℝ => Real.exp (-(2 * delta * (r - a))))
        (Real.exp (-(2 * delta * (s - a))) * (-(2 * delta))) s := by
      have h := (((hasDerivAt_id s).sub_const a).const_mul (2 * delta)).neg.exp
      simpa only [id_eq, mul_one, Pi.neg_apply] using h
    have hexp' : HasDerivWithinAt
        (fun r : ℝ => Real.exp (-(2 * delta * (r - a))))
        (Real.exp (-(2 * delta * (s - a))) * (-(2 * delta))) (Ioo a b) s :=
      hexp.hasDerivWithinAt.mono (by intro x _; exact mem_univ x)
    have hprod := hexp'.mul (hderiv s hs)
    have hcoeff :
        (Real.exp (-(2 * delta * (s - a))) * (-(2 * delta))) * f s +
            Real.exp (-(2 * delta * (s - a))) * f' s =
          Real.exp (-(2 * delta * (s - a))) *
            (-(2 * delta) * f s + f' s) := by
      ring
    rw [hcoeff] at hprod
    dsimp only [F, F']
    rw [interior_Icc]
    exact hprod
  have hFnonpos : ∀ s ∈ interior (Icc a b), F' s ≤ 0 := by
    intro s hs
    rw [interior_Icc] at hs
    dsimp only [F']
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    have := hbound s hs
    linarith
  have hanti : AntitoneOn F (Icc a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hFcont hFderiv hFnonpos
  have hb := hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  dsimp only [F] at hb
  simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, one_mul] at hb
  calc
    f b = Real.exp (2 * delta * (b - a)) *
        (Real.exp (-(2 * delta * (b - a))) * f b) := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (2 * delta * (b - a)) * f a :=
      mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le

theorem inner_le_exp_mul_of_ricci_lower_bound
    [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I 1 M]
    (g : ℝ → SmoothRiemannianMetric I M) {a b delta : ℝ}
    (hab : a ≤ b)
    (hpde : ∀ r ∈ Ioo a b, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun u => (g u).inner x v w)
        ((-2 : ℝ) * metricRicciAt (g r) x (vec2 v w)) (Ioo a b) r)
    (hRic : ∀ q ∈ Ioo a b, ∀ x : M, ∀ u : TangentSpace I x,
      -delta * (g q).inner x u u ≤ metricRicciAt (g q) x (vec2 u u))
    (x : M) (u : TangentSpace I x)
    (hcont : ContinuousOn (fun s => (g s).inner x u u) (Icc a b)) :
    (g b).inner x u u ≤ Real.exp (2 * delta * (b - a)) * (g a).inner x u u := by
  refine le_exp_mul_of_hasDerivWithinAt_le (fun s => (g s).inner x u u)
    (fun s => -2 * metricRicciAt (g s) x (vec2 u u)) hab hcont
    (fun q hq => hpde q hq x u u) ?_
  intro q hq
  have hlow := hRic q hq x u
  linarith

section

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]

private theorem metric_deriv_bound
    (g : ℝ → SmoothRiemannianMetric I M) {a b K : ℝ}
    (hpde : ∀ r ∈ Icc a b, ∀ x : M, ∀ v : TangentSpace I x,
      HasDerivWithinAt (fun u => (g u).inner x v v)
        (-2 * ricciTensor (g r) x v v) (Icc a b) r)
    (hric : ∀ r ∈ Icc a b, ∀ x : M, ∀ v : TangentSpace I x,
      |ricciTensor (g r) x v v| ≤ K * (g r).inner x v v) :
    ∀ r ∈ Icc a b, ∀ x : M, ∀ v : TangentSpace I x,
      ∃ d : ℝ, HasDerivWithinAt (fun u => (g u).inner x v v) d (Icc a b) r ∧
        |d| ≤ (2 * K) * (g r).inner x v v := by
  intro r hr x v
  refine ⟨_, hpde r hr x v, ?_⟩
  rw [abs_mul, abs_neg, abs_two]
  calc
    2 * |ricciTensor (g r) x v v| ≤ 2 * (K * (g r).inner x v v) :=
      mul_le_mul_of_nonneg_left (hric r hr x v) (by norm_num)
    _ = (2 * K) * (g r).inner x v v := by ring

private theorem metric_pair_Icc
    (g : ℝ → SmoothRiemannianMetric I M)
    {a b K s t : ℝ}
    (hpde : ∀ r ∈ Icc a b, ∀ x : M,
      ∀ v w : TangentSpace I x,
        HasDerivWithinAt (fun u : ℝ ↦ (g u).inner x v w)
          ((-2 : ℝ) * ricciTensor (I := I) (g r) x v w)
          (Icc a b) r)
    (hric : ∀ r ∈ Icc a b, ∀ x : M,
      ∀ v : TangentSpace I x,
        |ricciTensor (I := I) (g r) x v v| ≤
          K * (g r).inner x v v)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (x : M) (v : TangentSpace I x) :
    Real.exp (-(2 * K * |s - t|)) * (g t).inner x v v ≤
        (g s).inner x v v ∧
      (g s).inner x v v ≤
        Real.exp (2 * K * |s - t|) * (g t).inner x v v := by
  have hd := metric_deriv_bound g (fun r hr x v => hpde r hr x v v) hric
  have hst := inner_le_exp_mul_inner_of_abs_deriv_le g x v (fun r hr => hd r hr x v) hs ht
  have hts := inner_le_exp_mul_inner_of_abs_deriv_le g x v (fun r hr => hd r hr x v) ht hs
  rw [abs_sub_comm t s] at hts
  refine ⟨?_, hst⟩
  calc
    Real.exp (-(2 * K * |s - t|)) * (g t).inner x v v ≤
        Real.exp (-(2 * K * |s - t|)) *
          (Real.exp (2 * K * |s - t|) * (g s).inner x v v) :=
      mul_le_mul_of_nonneg_left hts (Real.exp_pos _).le
    _ = (g s).inner x v v := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

theorem metric_equiv_Icc_of_abs_ricciTensor_le
    (g : ℝ → SmoothRiemannianMetric I M)
    {a b K : ℝ}
    (hpde : ∀ t ∈ Icc a b, ∀ x : M,
      ∀ v w : TangentSpace I x,
        HasDerivWithinAt (fun s : ℝ ↦ (g s).inner x v w)
          ((-2 : ℝ) * ricciTensor (I := I) (g t) x v w)
          (Icc a b) t)
    (hric : ∀ t ∈ Icc a b, ∀ x : M,
      ∀ v : TangentSpace I x,
        |ricciTensor (I := I) (g t) x v v| ≤
          K * (g t).inner x v v) :
    ∀ s ∈ Icc a b, ∀ x : M,
      ∀ v : TangentSpace I x,
        Real.exp (-(2 * K * (s - a))) * (g a).inner x v v ≤
            (g s).inner x v v ∧
          (g s).inner x v v ≤
            Real.exp (2 * K * (s - a)) * (g a).inner x v v := by
  intro s hs x v
  have ha : a ∈ Icc a b := ⟨le_rfl, hs.1.trans hs.2⟩
  simpa only [abs_of_nonneg (sub_nonneg.mpr hs.1)] using
    metric_pair_Icc g hpde hric hs ha x v

theorem riemannianEDistOf_exp_bounds_of_abs_ricciTensor_le
    (g : ℝ → SmoothRiemannianMetric I M) {a b K s t : ℝ}
    (hpde : ∀ r ∈ Icc a b, ∀ x : M, ∀ v : TangentSpace I x,
      HasDerivWithinAt (fun u => (g u).inner x v v)
        (-2 * ricciTensor (g r) x v v) (Icc a b) r)
    (hric : ∀ r ∈ Icc a b, ∀ x : M, ∀ v : TangentSpace I x,
      |ricciTensor (g r) x v v| ≤ K * (g r).inner x v v)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (x y : M) :
    ENNReal.ofReal (Real.exp (-K * |s - t|)) * riemannianEDistOf (g t) x y ≤
        riemannianEDistOf (g s) x y ∧
      riemannianEDistOf (g s) x y ≤
        ENNReal.ofReal (Real.exp (K * |s - t|)) * riemannianEDistOf (g t) x y := by
  have hd := metric_deriv_bound g hpde hric
  have hst := riemannianEDistOf_le_exp_mul_of_abs_deriv_le g hd hs ht x y
  have hts := riemannianEDistOf_le_exp_mul_of_abs_deriv_le g hd ht hs x y
  rw [show 2 * K / 2 = K by ring] at hst hts
  rw [abs_sub_comm t s] at hts
  refine ⟨?_, hst⟩
  calc
    ENNReal.ofReal (Real.exp (-K * |s - t|)) * riemannianEDistOf (g t) x y ≤
        ENNReal.ofReal (Real.exp (-K * |s - t|)) *
          (ENNReal.ofReal (Real.exp (K * |s - t|)) * riemannianEDistOf (g s) x y) :=
      mul_le_mul' le_rfl hts
    _ = riemannianEDistOf (g s) x y := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
        show -K * |s - t| + K * |s - t| = 0 by ring,
        Real.exp_zero, ENNReal.ofReal_one, one_mul]

end

section FamilyComparison

theorem metric_equiv_Icc_on_of_abs_ricciTensor_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    (g : Real → SmoothRiemannianMetric I M) (B : Set M)
    {a b K : Real}
    (hpde : ∀ t ∈ Set.Icc a b, ∀ x : M,
      ∀ v w : TangentSpace I x,
        HasDerivWithinAt (fun s : Real ↦ (g s).inner x v w)
          ((-2 : Real) * ricciTensor (I := I) (g t) x v w)
          (Set.Icc a b) t)
    (hric : ∀ t ∈ Set.Icc a b, ∀ x ∈ B,
      ∀ v : TangentSpace I x,
        |ricciTensor (I := I) (g t) x v v| ≤
          K * (g t).inner x v v) :
    ∀ s ∈ Set.Icc a b, ∀ x ∈ B,
      ∀ v : TangentSpace I x,
        Real.exp (-(2 * K * (s - a))) * (g a).inner x v v ≤
            (g s).inner x v v ∧
          (g s).inner x v v ≤
            Real.exp (2 * K * (s - a)) * (g a).inner x v v := by
  intro s hs x hxB v
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hpos : ∀ t : Real, 0 < (g t).inner x v v :=
    fun t ↦ (g t).pos x v hv
  have hsub : Set.Icc a s ⊆ Set.Icc a b :=
    fun _ ht ↦ ⟨ht.1, ht.2.trans hs.2⟩
  have hderiv : ∀ t ∈ Set.Icc a s,
      HasDerivWithinAt
        (fun r : Real ↦ Real.log ((g r).inner x v v))
        ((-2 : Real) * ricciTensor (I := I) (g t) x v v /
          (g t).inner x v v)
        (Set.Icc a s) t := by
    intro t ht
    exact ((hpde t (hsub ht) x v v).mono hsub).log (hpos t).ne'
  have hbound : ∀ t ∈ Set.Icc a s,
      ‖(-2 : Real) * ricciTensor (I := I) (g t) x v v /
          (g t).inner x v v‖ ≤ 2 * K := by
    intro t ht
    have hden := hpos t
    have hricT := hric t (hsub ht) x hxB v
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden, div_le_iff₀ hden]
    rw [abs_mul]
    norm_num
    nlinarith
  have hmvt := (convex_Icc a s).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (Set.left_mem_Icc.mpr hs.1) (Set.right_mem_Icc.mpr hs.1)
  have hlog :
      |Real.log ((g s).inner x v v) - Real.log ((g a).inner x v v)| ≤
        2 * K * (s - a) := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hs.1)] at hmvt
    exact hmvt
  exact CheegerGromovCompactness.exp_bounds_of_abs_log_sub_le (hpos a) (hpos s) hlog

end FamilyComparison

section FamilyComparisonIco

theorem exists_metric_equiv_Ico_of_ricciTensor_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [BoundarylessManifold I M] [T2Space M]
    (g_fam : ℝ → SmoothRiemannianMetric I M) {α omega : ℝ} (hαω : α < omega)
    {K : ℝ} (hK : 0 ≤ K)
    (hpde : ∀ t ∈ Set.Ico α omega, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun s : ℝ => (g_fam s).inner x v w)
        ((-2 : ℝ) * ricciTensor (I := I) (g_fam t) x v w) (Set.Ici α) t)
    (hric : ∀ t ∈ Set.Ico α omega, ∀ x : M, ∀ v : TangentSpace I x,
      |ricciTensor (I := I) (g_fam t) x v v| ≤ K * (g_fam t).inner x v v) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∃ t₁ ∈ Set.Ico α omega, ∀ s ∈ Set.Ico t₁ omega,
      ∀ x : M, ∀ v : TangentSpace I x,
        Λ⁻¹ * (g_fam α).inner x v v ≤ (g_fam s).inner x v v ∧
          (g_fam s).inner x v v ≤ Λ * (g_fam α).inner x v v := by
  have hexp_arg : 0 ≤ 2 * K * (omega - α) :=
    mul_nonneg (mul_nonneg (by norm_num) hK) (by linarith)
  refine ⟨Real.exp (2 * K * (omega - α)), ?_, α, ⟨le_refl α, hαω⟩, ?_⟩
  · rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr hexp_arg
  intro s hs x v
  rcases eq_or_ne v 0 with rfl | hv
  · have h0α : (g_fam α).inner x (0 : TangentSpace I x) 0 = 0 := by
      rw [((g_fam α).inner x).map_zero, zero_apply]
    have h0s : (g_fam s).inner x (0 : TangentSpace I x) 0 = 0 := by
      rw [((g_fam s).inner x).map_zero, zero_apply]
    rw [h0α, h0s, mul_zero, mul_zero]
    exact ⟨le_refl 0, le_refl 0⟩
  have hpos : ∀ t ∈ Set.Icc α s, 0 < (g_fam t).inner x v v :=
    fun t _ => (g_fam t).pos x v hv
  have hcont : ContinuousOn (fun t : ℝ => (g_fam t).inner x v v) (Set.Icc α s) := by
    intro t ht
    exact ((hpde t ⟨ht.1, lt_of_le_of_lt ht.2 hs.2⟩ x v v).continuousWithinAt).mono
      Set.Icc_subset_Ici_self
  have hderiv : ∀ t ∈ Set.Ioo α s,
      HasDerivAt (fun t : ℝ => (g_fam t).inner x v v)
        ((-2 : ℝ) * ricciTensor (I := I) (g_fam t) x v v) t := by
    intro t ht
    exact (hpde t ⟨ht.1.le, lt_trans ht.2 hs.2⟩ x v v).hasDerivAt
      (Ici_mem_nhds ht.1)
  have hbound : ∀ t ∈ Set.Ioo α s,
      |(-2 : ℝ) * ricciTensor (I := I) (g_fam t) x v v| ≤
        (2 * K) * (g_fam t).inner x v v := by
    intro t ht
    have hric_t := hric t ⟨ht.1.le, lt_trans ht.2 hs.2⟩ x v
    have hfy : 0 < (g_fam t).inner x v v := (g_fam t).pos x v hv
    have habs : |(-2 : ℝ) * ricciTensor (I := I) (g_fam t) x v v|
        = 2 * |ricciTensor (I := I) (g_fam t) x v v| := by rw [abs_mul]; norm_num
    rw [habs]
    nlinarith [hric_t, hfy.le]
  obtain ⟨hlo, hhi⟩ :=
    DifferentialGeometry.Analysis.ODE.exp_neg_mul_le_of_abs_deriv_le_mul
      (u := fun t : ℝ => (g_fam t).inner x v v)
      (u' := fun t : ℝ => (-2 : ℝ) * ricciTensor (I := I) (g_fam t) x v v)
      hs.1 (mul_nonneg (by norm_num) hK) hpos hcont hderiv hbound
      (Set.right_mem_Icc.mpr hs.1)
  have hfα_nn : 0 ≤ (g_fam α).inner x v v := (hpos α (Set.left_mem_Icc.mpr hs.1)).le
  have hle_exp : 2 * K * (s - α) ≤ 2 * K * (omega - α) :=
    mul_le_mul_of_nonneg_left (by linarith [hs.2]) (mul_nonneg (by norm_num) hK)
  refine ⟨?_, ?_⟩
  · rw [← Real.exp_neg]
    exact le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hle_exp)) hfα_nn) hlo
  · exact le_trans hhi (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hle_exp) hfα_nn)

end FamilyComparisonIco

end DifferentialGeometry
