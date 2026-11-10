module

public import DifferentialGeometry.Analysis.Calculus.Extrema
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Defs
public import DifferentialGeometry.Geometry.Operator.Gradient.Regularity
public import DifferentialGeometry.Geometry.Operator.Laplacian.Minimum

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis.Parabolic

noncomputable section

open Bundle Set Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

theorem riccati_expression_strict_neg
    (n s a eps : Real) (hn : 0 < n) (hs : 0 < s) (heps : 0 < eps)
    (hpos : 0 < s * a - n / 2 - eps * s) :
    a - (2 * s / n) * a ^ 2 - eps < 0 := by
  have hsa : n / 2 < s * a := by
    linarith only [hpos, mul_pos heps hs]
  have ha : 0 < a := by
    rcases mul_pos_iff.mp ((div_pos hn zero_lt_two).trans hsa) with h | h
    · exact h.2
    · exact (not_lt_of_ge hs.le h.1).elim
  have hmul : n < 2 * s * a := by
    linarith only [hsa]
  have hfactor : 1 < (2 * s / n) * a := by
    have hdiv : 1 < (2 * s * a) / n :=
      (lt_div_iff₀ hn).mpr (by simpa only [one_mul] using hmul)
    calc
      1 < (2 * s * a) / n := hdiv
      _ = (2 * s / n) * a := by ring
  have hneg : a * (1 - (2 * s / n) * a) < 0 :=
    mul_neg_of_pos_of_neg ha (sub_neg.mpr hfactor)
  calc
    a - (2 * s / n) * a ^ 2 - eps = a * (1 - (2 * s / n) * a) - eps := by ring
    _ < 0 := sub_neg.mpr (hneg.trans heps)

omit [CompleteSpace E] in
theorem le_inv_two_mul_time_of_parabolic_riccati
    [CompactSpace M] [I.Boundaryless] [T2Space M] [NeZero (Module.finrank Real E)]
    {g : SmoothRiemannianMetric I M} {T : Real} (_hT : 0 < T)
    {q f : Real → M → Real}
    (hq_cont : ContinuousOn (fun p : Real × M => p.1 * q p.1 p.2)
      (Icc 0 T ×ˢ univ))
    (hq_space : ∀ t, t ∈ Ioo 0 T → ContMDiff I 𝓘(Real, Real) 2 (q t))
    (hq_time : ∀ t, t ∈ Ioo 0 T → ∀ x, DifferentiableAt Real (fun s => q s x) t)
    (hineq : ∀ t (_ht : t ∈ Ioo 0 T) (x : M),
      deriv (fun s => q s x) t - laplacian (leviCivitaConnection g) g (q t) x ≤
        2 * g.inner x (gradientFun g (f t) x) (gradientFun g (q t) x) -
          (2 / (Module.finrank Real E : Real)) * (q t x) ^ 2) :
    ∀ t, t ∈ Ioo 0 T → ∀ x, q t x ≤
      (Module.finrank Real E : Real) / (2 * t) := by
  classical
  let n : Real := (Module.finrank Real E : Real)
  have hn : 0 < n := by
    dsimp only [n]
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Module.finrank Real E))
  intro t ht x
  by_contra hnot
  have hgt : n / (2 * t) < q t x := lt_of_not_ge hnot
  have htpos : 0 < t := ht.1
  have htt : t < T := ht.2
  let eps : Real := (t * q t x - n / 2) / (2 * t)
  have hnum : 0 < t * q t x - n / 2 := by
    have hden : 0 < 2 * t := by positivity
    have hlt : n < q t x * (2 * t) := (div_lt_iff₀ hden).mp hgt
    have hcomm : q t x * (2 * t) = 2 * t * q t x := by ring
    linarith
  have heps : 0 < eps := by
    dsimp only [eps]
    positivity
  let H : Real → M → Real :=
    fun s y => s * q s y - (n / 2 + eps * s)
  have hHt : 0 < H t x := by
    have hscale : eps * t = (t * q t x - n / 2) / 2 := by
      dsimp only [eps]
      field_simp [ne_of_gt htpos]
    dsimp only [H]
    linarith
  have hHcont : ContinuousOn (fun p : Real × M => H p.1 p.2)
      (Icc 0 t ×ˢ univ) := by
    have hbase : ContinuousOn (fun p : Real × M => p.1 * q p.1 p.2)
        (Icc 0 t ×ˢ univ) :=
      hq_cont.mono (by
        intro p hp
        exact ⟨⟨hp.1.1, hp.1.2.trans htt.le⟩, hp.2⟩)
    have hc : ContinuousOn (fun p : Real × M => n / 2 + eps * p.1)
        (Icc 0 t ×ˢ univ) :=
      continuousOn_const.add (continuousOn_const.mul continuousOn_fst)
    change ContinuousOn (fun p : Real × M =>
      p.1 * q p.1 p.2 - (n / 2 + eps * p.1)) (Icc 0 t ×ˢ univ)
    exact hbase.sub hc
  have hcompact : IsCompact (Icc 0 t ×ˢ (univ : Set M)) :=
    isCompact_Icc.prod isCompact_univ
  have hnonempty : (Icc 0 t ×ˢ (univ : Set M)).Nonempty :=
    ⟨(t, x), ⟨⟨le_of_lt htpos, le_rfl⟩, trivial⟩⟩
  obtain ⟨p, hp, hmax⟩ := hcompact.exists_isMaxOn hnonempty hHcont
  rcases p with ⟨s, y⟩
  have hmax' : ∀ z : Real × M, z ∈ Icc 0 t ×ˢ (univ : Set M) →
      H z.1 z.2 ≤ H s y := hmax
  have hHmaxpos : 0 < H s y :=
    lt_of_lt_of_le hHt (hmax' (t, x) ⟨⟨le_of_lt htpos, le_rfl⟩, trivial⟩)
  have hsnonneg : 0 ≤ s := hp.1.1
  have hst : s ≤ t := hp.1.2
  have hspos : 0 < s := by
    by_contra hsnot
    have hs0 : s = 0 := le_antisymm (le_of_not_gt hsnot) hsnonneg
    have : H s y ≤ 0 := by
      subst s
      dsimp only [H]
      have : 0 ≤ n / 2 := by positivity
      linarith
    linarith
  have hsT : s < T := lt_of_le_of_lt hst htt
  have hreg : s ∈ Ioo 0 T := ⟨hspos, hsT⟩
  have hqs : ContMDiff I 𝓘(Real, Real) 2 (q s) := hq_space s hreg
  have hqmd : ∀ z : M, MDifferentiableAt I 𝓘(Real, Real) (q s) z :=
    fun z => hqs.mdifferentiable (by norm_num) z
  have hqat : ContMDiffAt I 𝓘(Real, Real) 2 (q s) y := hqs.contMDiffAt
  have hqgrad : MDiffAt (T% fun z : M => gradientFun g (q s) z) y := by
    have h := gradientFun_contMDiffAt_one (I := I) g hqat
    exact h.mdifferentiableAt (by norm_num)
  have hHslice : ContMDiff I 𝓘(Real, Real) 2 (H s) := by
    have hmain : ContMDiff I 𝓘(Real, Real) 2 (fun z : M => s * q s z) :=
      contMDiff_const.mul hqs
    have hc : ContMDiff I 𝓘(Real, Real) 2 (fun _ : M => n / 2 + eps * s) :=
      contMDiff_const
    change ContMDiff I 𝓘(Real, Real) 2
      (fun z : M => s * q s z - (n / 2 + eps * s))
    exact hmain.sub hc
  have hHmd : MDifferentiableAt I 𝓘(Real, Real) (H s) y :=
    hHslice.mdifferentiable (by norm_num) y
  have hHnear : ∀ᶠ z in nhds y, MDifferentiableAt I 𝓘(Real, Real) (H s) z :=
    Eventually.of_forall fun z => hHslice.mdifferentiable (by norm_num) z
  have hHat : ContMDiffAt I 𝓘(Real, Real) 2 (H s) y := hHslice.contMDiffAt
  have hHgrad : MDiffAt (T% fun z : M => gradientFun g (H s) z) y := by
    have h := gradientFun_contMDiffAt_one (I := I) g hHat
    exact h.mdifferentiableAt (by norm_num)
  have hspatial : IsLocalMax (H s) y :=
    Eventually.of_forall fun z =>
      hmax' (s, z) ⟨⟨hsnonneg, hst⟩, trivial⟩
  have hgradH : gradientFun g (H s) y = 0 :=
    gradientFun_eq_zero_of_isLocalMax g hspatial hHmd
  have hgradq : gradientFun g (q s) y = 0 := by
    have hHdef : H s = fun z : M => s * q s z - (n / 2 + eps * s) := rfl
    have hsub : gradientFun g (fun z : M => s * q s z - (n / 2 + eps * s)) y =
        gradientFun g (fun z : M => s * q s z) y -
          gradientFun g (fun _ : M => n / 2 + eps * s) y := by
      refine gradientFun_sub (I := I) g ?_ mdifferentiableAt_const
      exact mdifferentiableAt_const.mul (hqmd y)
    have hscaled : gradientFun g (fun z : M => s * q s z) y =
        s • gradientFun g (q s) y := by
      have h := gradientFun_const_smul (I := I) g s (hqmd y)
      change gradientFun g (fun z : M => s * q s z) y =
        s • gradientFun g (q s) y at h
      exact h
    rw [hHdef, hsub, hscaled, gradientFun_const, sub_zero] at hgradH
    exact (smul_eq_zero.mp hgradH).resolve_left (ne_of_gt hspos)
  have hlapH : laplacian (leviCivitaConnection g) g (H s) y =
      s * laplacian (leviCivitaConnection g) g (q s) y := by
    have hHdef : H s = fun z : M => s * q s z - (n / 2 + eps * s) := rfl
    have hsub := laplacian_sub_const (I := I) (leviCivitaConnection g) g
      (f := fun z : M => s * q s z) (n / 2 + eps * s)
      (fun z => mdifferentiableAt_const.mul (hqmd z)) y
    have hsmul := laplacian_const_smul (I := I) (leviCivitaConnection g) g s
      (f := q s) hqmd hqgrad
    change laplacian (leviCivitaConnection g) g (fun z : M => s * q s z) y =
      s * laplacian (leviCivitaConnection g) g (q s) y at hsmul
    rw [hHdef, hsub]
    exact hsmul
  have hmin : IsLocalMin (fun z : M => -H s z) y := hspatial.neg
  have hHnegmd : MDifferentiableAt I 𝓘(Real, Real) (fun z : M => -H s z) y :=
    hHmd.neg
  have hHnegnear : ∀ᶠ z in nhds y,
      MDifferentiableAt I 𝓘(Real, Real) (fun z : M => -H s z) z :=
    Eventually.of_forall fun z => (hHslice.mdifferentiable (by norm_num) z).neg
  have hHneggrad : MDiffAt (T% fun z : M => gradientFun g (fun z : M => -H s z) z) y := by
    have heq : (fun z : M => gradientFun g (fun z : M => -H s z) z) =ᶠ[nhds y]
        (fun z : M => -gradientFun g (H s) z) := by
      filter_upwards [hHnear] with z hz
      exact gradientFun_neg (I := I) g hz
    have htotal : (T% fun z : M => gradientFun g (fun z : M => -H s z) z) =ᶠ[nhds y]
        (T% fun z : M => -gradientFun g (H s) z) := by
      filter_upwards [heq] with z hz
      change TotalSpace.mk' E z (gradientFun g (fun z : M => -H s z) z) =
        TotalSpace.mk' E z (-gradientFun g (H s) z)
      rw [hz]
    exact (mdifferentiableAt_neg_section hHgrad).congr_of_eventuallyEq htotal
  have hlapneg : 0 ≤ laplacian (leviCivitaConnection g) g (fun z : M => -H s z) y :=
    laplacian_nonneg_at_spatial_min_of_metricCompatible (I := I)
      (leviCivitaConnection g) g (leviCivitaConnection_isMetricCompatible g) hmin hHnegmd
      hHnegnear hHneggrad
  have hnegfun : (fun z : M => -H s z) = (-1 : Real) • H s := by
    funext z
    exact (neg_one_smul Real (H s z)).symm
  have hlapneg' : laplacian (leviCivitaConnection g) g (fun z : M => -H s z) y =
      -laplacian (leviCivitaConnection g) g (H s) y := by
    rw [hnegfun]
    have h := laplacian_const_smul (I := I) (leviCivitaConnection g) g (-1)
      (f := H s) (fun z => hHslice.mdifferentiable (by norm_num) z) hHgrad
    simpa only [neg_one_mul] using h
  have hlapHnonpos : laplacian (leviCivitaConnection g) g (H s) y ≤ 0 := by
    rw [hlapneg'] at hlapneg
    linarith
  have hqineq := hineq s hreg y
  have hgradinner : g.inner y (gradientFun g (f s) y) (gradientFun g (q s) y) = 0 := by
    rw [hgradq]
    simp
  have hdq : deriv (fun r : Real => q r y) s -
      laplacian (leviCivitaConnection g) g (q s) y ≤
      -((2 / n) * (q s y) ^ 2) := by
    simpa only [hgradinner, mul_zero, zero_sub] using hqineq
  have hqdiff : DifferentiableAt Real (fun r : Real => q r y) s :=
    hq_time s hreg y
  have hHder : HasDerivAt (fun r : Real => H r y)
      (q s y + s * deriv (fun r : Real => q r y) s - eps) s := by
    have hlin : HasDerivAt (fun r : Real => r * q r y)
        (q s y + s * deriv (fun r : Real => q r y) s) s := by
      have hraw := (hasDerivAt_id s).mul hqdiff.hasDerivAt
      rw [show id * (fun r : Real => q r y) =
        (fun r : Real => r * q r y) by rfl] at hraw
      simpa only [one_mul, id_eq] using hraw
    have hconst : HasDerivAt (fun _ : Real => n / 2) 0 s := hasDerivAt_const s (n / 2)
    have heps' : HasDerivAt (fun r : Real => eps * r) eps s := by
      simpa using (hasDerivAt_id s).const_mul eps
    have hmain : HasDerivAt
        (fun r : Real => r * q r y - (n / 2 + eps * r))
        (q s y + s * deriv (fun r : Real => q r y) s - eps) s := by
      have hraw := (hlin.sub hconst).sub heps'
      have hfun : ((fun r : Real => r * q r y) - (fun _ : Real => n / 2)) -
          (fun r : Real => eps * r) =
          (fun r : Real => r * q r y - (n / 2 + eps * r)) := by
        funext r
        simp only [Pi.sub_apply]
        ring
      rw [hfun] at hraw
      simpa only [sub_zero] using hraw
    change HasDerivAt (fun r : Real => r * q r y - (n / 2 + eps * r))
      (q s y + s * deriv (fun r : Real => q r y) s - eps) s
    exact hmain
  have htimemax : IsMaxOn (fun r : Real => H r y) (Icc 0 s) s := by
    intro r hr
    exact hmax' (r, y) ⟨⟨hr.1, hr.2.trans hst⟩, trivial⟩
  have hHder' : HasDerivAt (fun r : Real => H r y)
      (deriv (fun r : Real => H r y) s) s :=
    hHder.congr_deriv hHder.deriv.symm
  have htime : 0 ≤ deriv (fun r : Real => H r y) s :=
    DifferentialGeometry.Analysis.Calculus.deriv_nonneg_at_right_endpoint_of_isMaxOn_Icc
      hspos htimemax hHder'
  have hnonneg : 0 ≤ deriv (fun r : Real => H r y) s -
      laplacian (leviCivitaConnection g) g (H s) y := by
    linarith
  have hineqH : deriv (fun r : Real => H r y) s -
      laplacian (leviCivitaConnection g) g (H s) y ≤
      q s y - (2 * s / n) * (q s y) ^ 2 - eps := by
    rw [hHder.deriv, hlapH]
    have hmul := mul_le_mul_of_nonneg_left hdq hspos.le
    have hrewrite : s * -((2 / n) * (q s y) ^ 2) =
        -((2 * s / n) * (q s y) ^ 2) := by ring
    rw [hrewrite] at hmul
    linarith only [hmul]
  have hHmaxpos' : 0 < s * q s y - n / 2 - eps * s := by
    dsimp only [H] at hHmaxpos
    linarith
  have hstrict : q s y - (2 * s / n) * (q s y) ^ 2 - eps < 0 :=
    riccati_expression_strict_neg n s (q s y) eps hn hspos heps hHmaxpos'
  exact (lt_irrefl (0 : Real)) (lt_of_le_of_lt (le_trans hnonneg hineqH) hstrict)

end

end DifferentialGeometry.Analysis.Parabolic
