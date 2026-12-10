module

public import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Scalar.Weak
public import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Scalar.Hopf.CompactAnnulus

public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis.Parabolic

noncomputable section

open _root_.Bundle Set Filter
open DifferentialGeometry.Geometry.Operator
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

omit [CompleteSpace E] in
private theorem heat_pot_supersolution_nonneg_on_strict_subinterval
    [I.Boundaryless] [CompactSpace M]
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real)
    {T : Real} (hT : 0 <= T) (V u : Real -> M -> Real)
    (hsol : IsHeatPotSupersolutionOn (TimeInterval.RealTimeInterval.closed 0 T hT) G V u)
    (C : Real)
    (hV : forall t : Real, t ∈ Set.Icc 0 T -> forall x : M, V t x <= C)
    (hinit : forall x : M, 0 <= u 0 x)
    (T' : Real) (hT'lt : T' < T) :
    forall t : Real, t ∈ Set.Icc 0 T' -> forall x : M, 0 <= u t x := by
  let X : Real -> (x : M) -> TangentSpace I x :=
    fun _ x => (0 : TangentSpace I x)
  let J : Real -> M -> Real := fun t x => Real.exp (-C * t) * u t x
  have hu_cont : ContinuousOn (fun p : Real × M => u p.1 p.2)
      (spacetimeSlab (M := M) T') := by
    apply hsol.jointCont.mono
    intro p hp
    exact ⟨⟨hp.1.1, hp.1.2.trans hT'lt.le⟩, hp.2⟩
  have hJ_cont : ContinuousOn (fun p : Real × M => J p.1 p.2)
      (spacetimeSlab (M := M) T') := by
    have hscale : Continuous (fun p : Real × M => Real.exp (-C * p.1)) := by
      exact Real.continuous_exp.comp (continuous_const.mul continuous_fst)
    have h := hscale.continuousOn.mul hu_cont
    change ContinuousOn (fun p : Real × M => Real.exp (-C * p.1) * u p.1 p.2)
      (spacetimeSlab (M := M) T') at h
    exact h
  have hJ0 : forall x : M, 0 <= J 0 x := by
    intro x
    simpa [J] using hinit x
  have hJ_time : forall t : Real, t ∈ Set.Icc 0 T' -> 0 < t ->
      forall x : M,
        DifferentiableWithinAt Real (fun s : Real => J s x) (Set.Icc 0 T') t := by
    intro t ht htpos x
    have htreg : t ∈ (TimeInterval.RealTimeInterval.closed 0 T hT).regular := by
      change t ∈ Set.Ioo 0 T
      exact ⟨htpos, lt_of_le_of_lt ht.2 hT'lt⟩
    have hscale : DifferentiableAt Real (fun s : Real => Real.exp (-C * s)) t := by
      exact ((Real.hasDerivAt_exp (-C * t)).comp t
        ((hasDerivAt_id t).const_mul (-C))).differentiableAt
    exact (hscale.mul (hsol.timeDiff t htreg x)).differentiableWithinAt
  have hJ_mdiff : forall t : Real, t ∈ Set.Icc 0 T' -> 0 < t ->
      forall x : M, MDifferentiableAt I 𝓘(Real, Real) (J t) x := by
    intro t ht _htpos x
    have htcarrier : t ∈ (TimeInterval.RealTimeInterval.closed 0 T hT).carrier := by
      change t ∈ Set.Icc 0 T
      exact ⟨ht.1, ht.2.trans hT'lt.le⟩
    have hJsmooth : ContMDiff I 𝓘(Real, Real) ∞ (J t) := by
      have h : ContMDiff I 𝓘(Real, Real) ∞
          ((fun _ : M => Real.exp (-C * t)) * u t) :=
        contMDiff_const.mul (hsol.sliceSmooth t htcarrier)
      change ContMDiff I 𝓘(Real, Real) ∞
        (fun x : M => Real.exp (-C * t) * u t x) at h
      exact h
    exact hJsmooth.mdifferentiable (by simp) x
  have hJ_grad : forall t : Real, t ∈ Set.Icc 0 T' -> 0 < t ->
      forall x : M, MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (J t) y) x := by
    intro t ht _htpos x
    have htcarrier : t ∈ (TimeInterval.RealTimeInterval.closed 0 T hT).carrier := by
      change t ∈ Set.Icc 0 T
      exact ⟨ht.1, ht.2.trans hT'lt.le⟩
    have hJsmooth : ContMDiff I 𝓘(Real, Real) ∞ (J t) := by
      have h : ContMDiff I 𝓘(Real, Real) ∞
          ((fun _ : M => Real.exp (-C * t)) * u t) :=
        contMDiff_const.mul (hsol.sliceSmooth t htcarrier)
      change ContMDiff I 𝓘(Real, Real) ∞
        (fun x : M => Real.exp (-C * t) * u t x) at h
      exact h
    exact gradientFun_mdiffAt (I := I) (G.metric t) hJsmooth x
  have hnegative : forall t : Real, t ∈ Set.Icc 0 T' -> 0 < t ->
      forall x : M, J t x < 0 ->
        0 <= parabolicOperatorWithDrift (I := I) G T' X J t x := by
    intro t ht htpos x hJneg
    have hT'pos : 0 < T' := lt_of_lt_of_le htpos ht.2
    have huniq : UniqueDiffWithinAt Real (Set.Icc 0 T') t :=
      uniqueDiffOn_Icc hT'pos t ht
    have htreg : t ∈ (TimeInterval.RealTimeInterval.closed 0 T hT).regular := by
      change t ∈ Set.Ioo 0 T
      exact ⟨htpos, lt_of_le_of_lt ht.2 hT'lt⟩
    have htcarrier : t ∈ (TimeInterval.RealTimeInterval.closed 0 T hT).carrier :=
      (TimeInterval.RealTimeInterval.closed 0 T hT).regular_subset htreg
    have husmooth := hsol.sliceSmooth t htcarrier
    have hu_space : forall y : M,
        MDifferentiableAt I 𝓘(Real, Real) (u t) y :=
      fun y => husmooth.mdifferentiable (by simp) y
    have hu_grad : MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (u t) y) x :=
      gradientFun_mdiffAt (I := I) (G.metric t) husmooth x
    have hu_time : DifferentiableWithinAt Real
        (fun s : Real => u s x) (Set.Icc 0 T') t :=
      (hsol.timeDiff t htreg x).differentiableWithinAt
    have hscale : DifferentiableWithinAt Real
        (fun s : Real => Real.exp (-C * s)) (Set.Icc 0 T') t := by
      exact ((Real.hasDerivAt_exp (-C * t)).comp t
        ((hasDerivAt_id t).const_mul (-C))).differentiableAt.differentiableWithinAt
    have hreaction :
        V t x * u t x ≤
          parabolicOperatorWithDrift (I := I) G T' X u t x := by
      have hderiv :
          derivWithin (fun s : Real => u s x) (Set.Icc 0 T') t =
            deriv (fun s : Real => u s x) t :=
        (hsol.timeDiff t htreg x).derivWithin huniq
      rw [parabolicOperatorWithDrift_eq, hderiv]
      rw [show X t = (fun y : M => (0 : TangentSpace I y)) from rfl]
      rw [Family.heatOperatorWithDrift_zero_drift, Family.heatOperator_eq_laplacianAt]
      linarith [hsol.equation_ge t htreg x]
    rw [show J = (fun s y => Real.exp (-C * s) * u s y) from rfl]
    rw [parabolic_exp_rescale_identity (I := I) G T' C X u t huniq
      hu_space x hu_grad hu_time hscale]
    have hu_neg : u t x < 0 :=
      lt_of_mul_lt_mul_left (by simpa [J] using hJneg) (Real.exp_pos (-C * t)).le
    apply mul_nonneg (Real.exp_pos (-C * t)).le
    have hVu : 0 ≤ (V t x - C) * u t x :=
      mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (hV t ⟨ht.1, ht.2.trans hT'lt.le⟩ x)) hu_neg.le
    linarith
  have hJ_nonneg : forall t : Real, t ∈ Set.Icc 0 T' ->
      forall x : M, 0 <= J t x :=
    strict_barrier_nonnegative_of_positive_time (I := I) G T' X J hJ_cont hJ0
      hJ_time hJ_mdiff hJ_grad hnegative
  intro t ht x
  have hprod : 0 <= Real.exp (-C * t) * u t x := by
    simpa only [J] using hJ_nonneg t ht x
  exact (mul_nonneg_iff_of_pos_left (Real.exp_pos (-C * t))).mp hprod

omit [CompleteSpace E] in
theorem heat_pot_supersolution_nonneg
    [I.Boundaryless] [CompactSpace M]
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real)
    {T : Real} (hT : 0 <= T) (V u : Real -> M -> Real)
    (hsol : IsHeatPotSupersolutionOn (TimeInterval.RealTimeInterval.closed 0 T hT) G V u)
    (C : Real)
    (hV : forall t : Real, t ∈ Set.Icc 0 T -> forall x : M, V t x <= C)
    (hinit : forall x : M, 0 <= u 0 x) :
    forall t : Real, t ∈ Set.Icc 0 T -> forall x : M, 0 <= u t x := by
  by_cases hTzero : T = 0
  · intro t ht x
    have htzero : t = 0 := le_antisymm (by simpa [hTzero] using ht.2) ht.1
    simpa [htzero] using hinit x
  have hTpos : 0 < T := lt_of_le_of_ne hT (Ne.symm hTzero)
  have hshort : forall T' : Real, 0 <= T' -> T' < T ->
      forall t : Real, t ∈ Set.Icc 0 T' -> forall x : M, 0 <= u t x := by
    intro T' hT'nonneg hT'lt
    exact heat_pot_supersolution_nonneg_on_strict_subinterval
      (I := I) G hT V u hsol C hV hinit T' hT'lt
  have hIco : forall t : Real, t ∈ Set.Ico 0 T -> forall x : M, 0 <= u t x := by
    intro t ht x
    let T' : Real := (t + T) / 2
    have hT'nonneg : 0 <= T' := by
      dsimp [T']
      linarith [ht.1, hT]
    have hT'lt : T' < T := by
      dsimp [T']
      linarith [ht.2]
    have htT' : t <= T' := by
      dsimp [T']
      linarith [ht.2]
    exact hshort T' hT'nonneg hT'lt t ⟨ht.1, htT'⟩ x
  have hu_cont : ContinuousOn (fun p : Real × M => u p.1 p.2)
      (Set.Icc (0 : Real) T ×ˢ Set.univ) := by
    simpa only [TimeInterval.RealTimeInterval.closed] using hsol.jointCont
  intro t ht x
  rcases eq_or_lt_of_le ht.2 with htT | htT
  · have ht_eq : t = T := htT
    rw [ht_eq]
    have hT_in : (T, x) ∈ Set.Icc (0 : Real) T ×ˢ (Set.univ : Set M) :=
      ⟨right_mem_Icc.mpr hT, Set.mem_univ x⟩
    have h_cont_at := hu_cont (T, x) hT_in
    have h_tend : Filter.Tendsto (fun s : Real => u s x)
        (𝓝[<] T) (𝓝 (u T x)) := by
      have h_pair : Filter.Tendsto (fun s : Real => (s, x))
          (𝓝[<] T) (𝓝 (T, x)) := by
        refine Filter.Tendsto.prodMk_nhds ?_ tendsto_const_nhds
        exact nhdsWithin_le_nhds
      have h_evt : ∀ᶠ s in 𝓝[<] T,
          (s, x) ∈ Set.Icc (0 : Real) T ×ˢ (Set.univ : Set M) := by
        have h0 : Set.Ioi (0 : Real) ∈ 𝓝 T := Ioi_mem_nhds hTpos
        have h0' : Set.Ioi (0 : Real) ∈ 𝓝[<] T := nhdsWithin_le_nhds h0
        filter_upwards [h0', self_mem_nhdsWithin] with s hs hslt
        exact ⟨⟨le_of_lt hs, le_of_lt hslt⟩, Set.mem_univ x⟩
      have h_pair_within : Filter.Tendsto (fun s : Real => (s, x))
          (𝓝[<] T) (𝓝[Set.Icc 0 T ×ˢ Set.univ] (T, x)) := by
        rw [tendsto_nhdsWithin_iff]
        exact ⟨h_pair, h_evt⟩
      exact h_cont_at.tendsto.comp h_pair_within
    have h_tend_neg : Filter.Tendsto (fun s : Real => -u s x)
        (𝓝[<] T) (𝓝 (-u T x)) :=
      (continuous_neg.tendsto (u T x)).comp h_tend
    have h_evt_nonpos : ∀ᶠ s in 𝓝[<] T, -u s x <= 0 := by
      have h0 : Set.Ioi (0 : Real) ∈ 𝓝 T := Ioi_mem_nhds hTpos
      have h0' : Set.Ioi (0 : Real) ∈ 𝓝[<] T := nhdsWithin_le_nhds h0
      filter_upwards [h0', self_mem_nhdsWithin] with s hs hslt
      exact neg_nonpos.mpr (hIco s ⟨le_of_lt hs, hslt⟩ x)
    have h_neBot : (𝓝[<] T).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hTpos⟩
    exact neg_nonpos.mp (le_of_tendsto h_tend_neg h_evt_nonpos)
  · exact hIco t ⟨ht.1, htT⟩ x

omit [CompleteSpace E] in
theorem heat_pot_nonneg
    [I.Boundaryless] [CompactSpace M]
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real)
    {T : Real} (hT : 0 <= T) (V u : Real -> M -> Real)
    (hsol : IsHeatPotOn (TimeInterval.RealTimeInterval.closed 0 T hT) G V u)
    (C : Real)
    (hV : forall t : Real, t ∈ Set.Icc 0 T -> forall x : M, V t x <= C)
    (hinit : forall x : M, 0 <= u 0 x) :
    forall t : Real, t ∈ Set.Icc 0 T -> forall x : M, 0 <= u t x := by
  exact heat_pot_supersolution_nonneg (I := I) G hT V u
    hsol.toSupersolution C hV hinit

omit [CompleteSpace E] in
private theorem heat_pot_exp_rescale_barrier_operator_nonneg
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real)
    {T : Real} (hT : 0 <= T) (V u : Real -> M -> Real)
    (hsol : IsHeatPotOn (TimeInterval.RealTimeInterval.closed 0 T hT) G V u)
    (C c : Real)
    (hV : forall t : Real, t ∈ Set.Icc 0 T -> forall x : M, |V t x| <= C)
    (hu_nonneg : forall t : Real, t ∈ Set.Icc 0 T -> forall x : M, 0 <= u t x)
    (T' : Real) (hT'lt : T' < T) (t : Real) (ht : t ∈ Set.Icc 0 T')
    (htpos : 0 < t) (x : M) :
    0 <= parabolicOperatorWithDrift (I := I) G T'
      (fun _ y => (0 : TangentSpace I y))
      (fun s y => Real.exp (C * s) * u s y - c) t x := by
  let X : Real -> (y : M) -> TangentSpace I y :=
    fun _ y => (0 : TangentSpace I y)
  let z : Real -> M -> Real := fun s y => Real.exp (C * s) * u s y
  let w : Real -> M -> Real := fun s y => z s y - c
  change 0 <= parabolicOperatorWithDrift (I := I) G T' X w t x
  have hT'pos : 0 < T' := lt_of_lt_of_le htpos ht.2
  have huniq : UniqueDiffWithinAt Real (Set.Icc 0 T') t :=
    uniqueDiffOn_Icc hT'pos t ht
  have htreg : t ∈ (TimeInterval.RealTimeInterval.closed 0 T hT).regular := by
    change t ∈ Set.Ioo 0 T
    exact ⟨htpos, lt_of_le_of_lt ht.2 hT'lt⟩
  have htcarrier : t ∈ (TimeInterval.RealTimeInterval.closed 0 T hT).carrier :=
    (TimeInterval.RealTimeInterval.closed 0 T hT).regular_subset htreg
  have husmooth := hsol.sliceSmooth t htcarrier
  have hu_space : forall y : M,
      MDifferentiableAt I 𝓘(Real, Real) (u t) y :=
    fun y => husmooth.mdifferentiable (by simp) y
  have hu_grad : MDiffAt (T% fun y : M =>
      gradientFun (I := I) (G.metric t) (u t) y) x :=
    gradientFun_mdiffAt (I := I) (G.metric t) husmooth x
  have hu_time : DifferentiableWithinAt Real
      (fun s : Real => u s x) (Set.Icc 0 T') t :=
    (hsol.equation t htreg x).differentiableAt.differentiableWithinAt
  have hscale : DifferentiableWithinAt Real
      (fun s : Real => Real.exp (-(-C) * s)) (Set.Icc 0 T') t := by
    exact ((Real.hasDerivAt_exp (-(-C) * t)).comp t
      ((hasDerivAt_id t).const_mul (-(-C)))).differentiableAt.differentiableWithinAt
  have hz_space : forall y : M,
      MDifferentiableAt I 𝓘(Real, Real) (z t) y := by
    intro y
    have hzsmooth : ContMDiff I 𝓘(Real, Real) ∞ (z t) := by
      have h : ContMDiff I 𝓘(Real, Real) ∞
          ((fun _ : M => Real.exp (C * t)) * u t) :=
        contMDiff_const.mul husmooth
      change ContMDiff I 𝓘(Real, Real) ∞
        (fun y : M => Real.exp (C * t) * u t y) at h
      exact h
    exact hzsmooth.mdifferentiable (by simp) y
  have hz_time : DifferentiableWithinAt Real
      (fun s : Real => z s x) (Set.Icc 0 T') t := by
    have hscale' : DifferentiableWithinAt Real
        (fun s : Real => Real.exp (C * s)) (Set.Icc 0 T') t := by
      simpa only [neg_neg] using hscale
    change DifferentiableWithinAt Real
      (fun s : Real => Real.exp (C * s) * u s x) (Set.Icc 0 T') t
    exact hscale'.mul hu_time
  have hsub :
      parabolicOperatorWithDrift (I := I) G T' X w t x =
        parabolicOperatorWithDrift (I := I) G T' X z t x -
          derivWithin (fun _s : Real => c) (Set.Icc 0 T') t := by
    simpa only [w] using
      parabolic_sub_time_curve_identity (I := I) G T' X z
        (fun _s : Real => c) t hz_space x hz_time
        (differentiableWithinAt_const c)
  have hconst :
      derivWithin (fun _s : Real => c) (Set.Icc 0 T') t = 0 :=
    (hasDerivWithinAt_const (x := t) (s := Set.Icc 0 T') (c := c)).derivWithin huniq
  have hreaction :
      parabolicOperatorWithDrift (I := I) G T' X u t x = V t x * u t x := by
    have hderiv :
        derivWithin (fun s : Real => u s x) (Set.Icc 0 T') t =
          Family.laplacianAt (I := I) G t (u t) x + V t x * u t x :=
      (hsol.equation t htreg x).hasDerivWithinAt.derivWithin huniq
    rw [parabolicOperatorWithDrift_eq, hderiv]
    rw [show X t = (fun y : M => (0 : TangentSpace I y)) from rfl]
    rw [Family.heatOperatorWithDrift_zero_drift, Family.heatOperator_eq_laplacianAt]
    ring
  have hz_reaction :
      parabolicOperatorWithDrift (I := I) G T' X z t x =
        Real.exp (C * t) *
          (parabolicOperatorWithDrift (I := I) G T' X u t x + C * u t x) := by
    simpa only [z, neg_neg, neg_mul, sub_neg_eq_add] using
      parabolic_exp_rescale_identity (I := I) G T' (-C) X u t huniq
        hu_space x hu_grad hu_time hscale
  have hlow : 0 <= V t x + C := by
    have := neg_le_of_abs_le
      (hV t ⟨ht.1, ht.2.trans hT'lt.le⟩ x)
    linarith
  have hinside : 0 <= (V t x + C) * u t x :=
    mul_nonneg hlow (hu_nonneg t ⟨ht.1, ht.2.trans hT'lt.le⟩ x)
  rw [hsub, hconst, hz_reaction, hreaction]
  calc
    0 <= Real.exp (C * t) * ((V t x + C) * u t x) :=
      mul_nonneg (Real.exp_pos (C * t)).le hinside
    _ = Real.exp (C * t) * (V t x * u t x + C * u t x) - 0 := by ring

omit [CompleteSpace E] in
private theorem heat_pot_exp_rescale_lower_bound_on_strict_subinterval
    [I.Boundaryless] [CompactSpace M]
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real)
    {T : Real} (hT : 0 <= T) (V u : Real -> M -> Real)
    (hsol : IsHeatPotOn (TimeInterval.RealTimeInterval.closed 0 T hT) G V u)
    (C c : Real)
    (hV : forall t : Real, t ∈ Set.Icc 0 T -> forall x : M, |V t x| <= C)
    (hc_le : forall x : M, c <= u 0 x)
    (hu_nonneg : forall t : Real, t ∈ Set.Icc 0 T -> forall x : M, 0 <= u t x)
    (T' : Real) (hT'lt : T' < T) :
    forall t : Real, t ∈ Set.Icc 0 T' -> forall x : M,
      c <= Real.exp (C * t) * u t x := by
  let X : Real -> (x : M) -> TangentSpace I x :=
    fun _ x => (0 : TangentSpace I x)
  let z : Real -> M -> Real := fun t x => Real.exp (C * t) * u t x
  let w : Real -> M -> Real := fun t x => z t x - c
  have hu_cont : ContinuousOn (fun p : Real × M => u p.1 p.2)
      (spacetimeSlab (M := M) T') := by
    apply hsol.jointCont.mono
    intro p hp
    exact ⟨⟨hp.1.1, hp.1.2.trans hT'lt.le⟩, hp.2⟩
  have hw_cont : ContinuousOn (fun p : Real × M => w p.1 p.2)
      (spacetimeSlab (M := M) T') := by
    have hscale : Continuous (fun p : Real × M => Real.exp (C * p.1)) := by
      exact Real.continuous_exp.comp (continuous_const.mul continuous_fst)
    have h : ContinuousOn
        (((fun p : Real × M => Real.exp (C * p.1)) *
          fun p : Real × M => u p.1 p.2) - fun _ => c)
        (spacetimeSlab (M := M) T') :=
      (hscale.continuousOn.mul hu_cont).sub continuousOn_const
    change ContinuousOn (fun p : Real × M => Real.exp (C * p.1) * u p.1 p.2 - c)
      (spacetimeSlab (M := M) T') at h
    exact h
  have hw0 : forall x : M, 0 <= w 0 x := by
    intro x
    simpa [w, z] using hc_le x
  have hw_time : forall t : Real, t ∈ Set.Icc 0 T' -> 0 < t ->
      forall x : M,
        DifferentiableWithinAt Real (fun s : Real => w s x) (Set.Icc 0 T') t := by
    intro t ht htpos x
    have htreg : t ∈ (TimeInterval.RealTimeInterval.closed 0 T hT).regular := by
      change t ∈ Set.Ioo 0 T
      exact ⟨htpos, lt_of_le_of_lt ht.2 hT'lt⟩
    have hscale : DifferentiableAt Real (fun s : Real => Real.exp (C * s)) t := by
      exact ((Real.hasDerivAt_exp (C * t)).comp t
        ((hasDerivAt_id t).const_mul C)).differentiableAt
    have hdiff : DifferentiableAt Real
        (fun s : Real => Real.exp (C * s) * u s x - c) t :=
      (hscale.mul (hsol.equation t htreg x).differentiableAt).sub_const c
    simpa only [w, z] using hdiff.differentiableWithinAt
  have hw_mdiff : forall t : Real, t ∈ Set.Icc 0 T' -> 0 < t ->
      forall x : M, MDifferentiableAt I 𝓘(Real, Real) (w t) x := by
    intro t ht _htpos x
    have htcarrier : t ∈ (TimeInterval.RealTimeInterval.closed 0 T hT).carrier := by
      change t ∈ Set.Icc 0 T
      exact ⟨ht.1, ht.2.trans hT'lt.le⟩
    have hwsmooth : ContMDiff I 𝓘(Real, Real) ∞ (w t) := by
      have h : ContMDiff I 𝓘(Real, Real) ∞
          (fun x : M => ((fun _ : M => Real.exp (C * t)) * u t) x - c) :=
        (contMDiff_const.mul (hsol.sliceSmooth t htcarrier)).sub_const c
      change ContMDiff I 𝓘(Real, Real) ∞
        (fun x : M => Real.exp (C * t) * u t x - c) at h
      exact h
    exact hwsmooth.mdifferentiable (by simp) x
  have hw_grad : forall t : Real, t ∈ Set.Icc 0 T' -> 0 < t ->
      forall x : M, MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (w t) y) x := by
    intro t ht _htpos x
    have htcarrier : t ∈ (TimeInterval.RealTimeInterval.closed 0 T hT).carrier := by
      change t ∈ Set.Icc 0 T
      exact ⟨ht.1, ht.2.trans hT'lt.le⟩
    have hwsmooth : ContMDiff I 𝓘(Real, Real) ∞ (w t) := by
      have h : ContMDiff I 𝓘(Real, Real) ∞
          (fun x : M => ((fun _ : M => Real.exp (C * t)) * u t) x - c) :=
        (contMDiff_const.mul (hsol.sliceSmooth t htcarrier)).sub_const c
      change ContMDiff I 𝓘(Real, Real) ∞
        (fun x : M => Real.exp (C * t) * u t x - c) at h
      exact h
    exact gradientFun_mdiffAt (I := I) (G.metric t) hwsmooth x
  have hnegative : forall t : Real, t ∈ Set.Icc 0 T' -> 0 < t ->
      forall x : M, w t x < 0 ->
        0 <= parabolicOperatorWithDrift (I := I) G T' X w t x := by
    intro t ht htpos x _hwneg
    simpa only [X, w, z] using
      heat_pot_exp_rescale_barrier_operator_nonneg
        (I := I) G hT V u hsol C c hV hu_nonneg T' hT'lt t ht htpos x
  have hw_nonneg : forall t : Real, t ∈ Set.Icc 0 T' ->
      forall x : M, 0 <= w t x :=
    strict_barrier_nonnegative_of_positive_time (I := I) G T' X w hw_cont hw0
      hw_time hw_mdiff hw_grad hnegative
  intro t ht x
  exact sub_nonneg.mp (by simpa only [w, z] using hw_nonneg t ht x)

omit [CompleteSpace E] in
theorem heat_pot_pos
    [I.Boundaryless] [CompactSpace M]
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real)
    {T : Real} (hT : 0 <= T) (V u : Real -> M -> Real)
    (hsol : IsHeatPotOn (TimeInterval.RealTimeInterval.closed 0 T hT) G V u)
    (C : Real)
    (hV : forall t : Real, t ∈ Set.Icc 0 T -> forall x : M, |V t x| <= C)
    (hinit : forall x : M, 0 < u 0 x) :
    forall t : Real, t ∈ Set.Icc 0 T -> forall x : M, 0 < u t x := by
  classical
  rcases isEmpty_or_nonempty M with hM | hM
  · intro _t _ht x
    exact (hM.false x).elim
  let : Nonempty M := hM
  by_cases hTzero : T = 0
  · intro t ht x
    have htzero : t = 0 := le_antisymm (by simpa [hTzero] using ht.2) ht.1
    simpa [htzero] using hinit x
  have hTpos : 0 < T := lt_of_le_of_ne hT (Ne.symm hTzero)
  have h0carrier :
      0 ∈ (TimeInterval.RealTimeInterval.closed 0 T hT).carrier := by
    change 0 ∈ Set.Icc (0 : Real) T
    exact Set.left_mem_Icc.mpr hT
  have hu0_cont : Continuous (u 0) :=
    (hsol.sliceSmooth 0 h0carrier).continuous
  obtain ⟨x0, _hx0, hx0min⟩ :=
    (isCompact_univ (X := M)).exists_isMinOn
      Set.univ_nonempty hu0_cont.continuousOn
  let c : Real := u 0 x0
  have hcpos : 0 < c := by
    simpa only [c] using hinit x0
  have hc_le (x : M) : c <= u 0 x := by
    exact hx0min (Set.mem_univ x)
  have hVupper : forall t : Real, t ∈ Set.Icc 0 T -> forall x : M, V t x <= C := by
    intro t ht x
    exact (le_abs_self (V t x)).trans (hV t ht x)
  have hu_nonneg : forall t : Real, t ∈ Set.Icc 0 T -> forall x : M, 0 <= u t x :=
    heat_pot_nonneg (I := I) G hT V u hsol C hVupper
      (fun x => (hinit x).le)
  let z : Real -> M -> Real := fun t x => Real.exp (C * t) * u t x
  have hshort : forall T' : Real, 0 <= T' -> T' < T ->
      forall t : Real, t ∈ Set.Icc 0 T' -> forall x : M, c <= z t x := by
    intro T' hT' hT'lt
    simpa only [z] using
      heat_pot_exp_rescale_lower_bound_on_strict_subinterval
        (I := I) G hT V u hsol C c hV hc_le hu_nonneg T' hT'lt
  have hIco : forall t : Real, t ∈ Set.Ico 0 T -> forall x : M, c <= z t x := by
    intro t ht x
    let T' : Real := (t + T) / 2
    have hT'nonneg : 0 <= T' := by
      dsimp [T']
      linarith [ht.1, hT]
    have hT'lt : T' < T := by
      dsimp [T']
      linarith [ht.2]
    have htT' : t <= T' := by
      dsimp [T']
      linarith [ht.2]
    exact hshort T' hT'nonneg hT'lt t ⟨ht.1, htT'⟩ x
  have hpos_of_lower (t : Real) (x : M) (hlower : c <= z t x) : 0 < u t x := by
    have hzpos : 0 < z t x := lt_of_lt_of_le hcpos hlower
    exact (mul_pos_iff_of_pos_left (Real.exp_pos (C * t))).mp (by
      simpa only [z] using hzpos)
  have hz_cont : ContinuousOn (fun p : Real × M => z p.1 p.2)
      (Set.Icc (0 : Real) T ×ˢ Set.univ) := by
    have hscale : Continuous (fun p : Real × M => Real.exp (C * p.1)) := by
      exact Real.continuous_exp.comp (continuous_const.mul continuous_fst)
    have h := hscale.continuousOn.mul hsol.jointCont
    change ContinuousOn (fun p : Real × M => Real.exp (C * p.1) * u p.1 p.2)
      (Set.Icc (0 : Real) T ×ˢ Set.univ) at h
    exact h
  intro t ht x
  rcases eq_or_lt_of_le ht.2 with htT | htT
  · have ht_eq : t = T := htT
    rw [ht_eq]
    have hT_in : (T, x) ∈ Set.Icc (0 : Real) T ×ˢ (Set.univ : Set M) :=
      ⟨Set.right_mem_Icc.mpr hT, Set.mem_univ x⟩
    have h_cont_at := hz_cont (T, x) hT_in
    have h_tend : Filter.Tendsto (fun s : Real => z s x)
        (𝓝[<] T) (𝓝 (z T x)) := by
      have h_pair : Filter.Tendsto (fun s : Real => (s, x))
          (𝓝[<] T) (𝓝 (T, x)) := by
        refine Filter.Tendsto.prodMk_nhds ?_ tendsto_const_nhds
        exact nhdsWithin_le_nhds
      have h_evt : ∀ᶠ s in 𝓝[<] T,
          (s, x) ∈ Set.Icc (0 : Real) T ×ˢ (Set.univ : Set M) := by
        have h0 : Set.Ioi (0 : Real) ∈ 𝓝 T := Ioi_mem_nhds hTpos
        have h0' : Set.Ioi (0 : Real) ∈ 𝓝[<] T := nhdsWithin_le_nhds h0
        filter_upwards [h0', self_mem_nhdsWithin] with s hs hslt
        exact ⟨⟨le_of_lt hs, le_of_lt hslt⟩, Set.mem_univ x⟩
      have h_pair_within : Filter.Tendsto (fun s : Real => (s, x))
          (𝓝[<] T) (𝓝[Set.Icc 0 T ×ˢ Set.univ] (T, x)) := by
        rw [tendsto_nhdsWithin_iff]
        exact ⟨h_pair, h_evt⟩
      exact h_cont_at.tendsto.comp h_pair_within
    have h_tend_neg : Filter.Tendsto (fun s : Real => -z s x)
        (𝓝[<] T) (𝓝 (-z T x)) :=
      (continuous_neg.tendsto (z T x)).comp h_tend
    have h_evt_lower : ∀ᶠ s in 𝓝[<] T, -z s x <= -c := by
      have h0 : Set.Ioi (0 : Real) ∈ 𝓝 T := Ioi_mem_nhds hTpos
      have h0' : Set.Ioi (0 : Real) ∈ 𝓝[<] T := nhdsWithin_le_nhds h0
      filter_upwards [h0', self_mem_nhdsWithin] with s hs hslt
      exact neg_le_neg (hIco s ⟨le_of_lt hs, hslt⟩ x)
    have h_neBot : (𝓝[<] T).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hTpos⟩
    have hlower : c <= z T x := by
      have : -z T x <= -c := le_of_tendsto h_tend_neg h_evt_lower
      linarith
    exact hpos_of_lower T x hlower
  · exact hpos_of_lower t x (hIco t ⟨ht.1, htT⟩ x)

omit [CompleteSpace E] in
theorem heat_nonneg
    [I.Boundaryless] [CompactSpace M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real)
    {T : Real} (hT : 0 ≤ T) (u : Real → M → Real)
    (hsol : IsHeatOn (TimeInterval.RealTimeInterval.closed 0 T hT) G u)
    (hinit : ∀ x : M, 0 ≤ u 0 x) :
    ∀ t : Real, t ∈ Set.Icc 0 T → ∀ x : M, 0 ≤ u t x := by
  exact heat_pot_nonneg (I := I) G hT (fun _ _ => 0) u hsol 0
    (by intro t ht x; rfl) hinit

omit [CompleteSpace E] in
theorem heat_pos
    [I.Boundaryless] [CompactSpace M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real)
    {T : Real} (hT : 0 ≤ T) (u : Real → M → Real)
    (hsol : IsHeatOn (TimeInterval.RealTimeInterval.closed 0 T hT) G u)
    (hinit : ∀ x : M, 0 < u 0 x) :
    ∀ t : Real, t ∈ Set.Icc 0 T → ∀ x : M, 0 < u t x := by
  exact heat_pot_pos (I := I) G hT (fun _ _ => 0) u hsol 0
    (by intro t ht x; simp) hinit

end

end DifferentialGeometry.Analysis.Parabolic

set_option autoImplicit false

namespace DifferentialGeometry.Analysis.Parabolic

noncomputable section

open _root_.Bundle Set
open DifferentialGeometry.Geometry.Boundary
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

omit [CompleteSpace E] in
theorem heat_pot_hopf_boundary_point_on_compact_annulus
    [I.Boundaryless] [T2Space M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real)
    {S : Real} (hS : 0 ≤ S) (V u : Real → M → Real)
    (hsol : IsHeatPotOn (TimeInterval.RealTimeInterval.closed 0 S hS) G V u)
    {tau : Real} (htau : tau ∈ Set.Ioo 0 S)
    (L : Real)
    (rho : M → Real)
    (hrho : ContMDiff I (modelWithCornersSelf Real Real) ∞ rho)
    {r R eta m B kappa alpha : Real}
    (hr : 0 ≤ r) (hrR : r < R) (heta : 0 < eta)
    (hK : IsCompact {x | r ≤ rho x ∧ rho x ≤ R})
    (hkappa : 0 < kappa) (hinit : R ≤ r + kappa * tau ^ 2)
    (halpha : 0 < alpha) (hdom : 2 * kappa * tau + B ≤ alpha * m)
    (hgrad_lower : ∀ t ∈ Set.Icc 0 tau, 0 < t →
      ∀ x ∈ interior {x | r ≤ rho x ∧ rho x ≤ R},
        m ≤ (G.metric t).inner x
          (gradientFun (I := I) (G.metric t) rho x)
          (gradientFun (I := I) (G.metric t) rho x))
    (hheat_upper : ∀ t ∈ Set.Icc 0 tau, 0 < t →
      ∀ x ∈ interior {x | r ≤ rho x ∧ rho x ≤ R},
        Family.heatOperatorWithDrift (I := I) G t
          (fun y => (0 : TangentSpace I y)) rho x ≤ B)
    (hV_lower : ∀ t ∈ Set.Icc 0 tau,
      ∀ x ∈ interior {x | r ≤ rho x ∧ rho x ≤ R}, L ≤ V t x)
    (hu_nonneg : ∀ t ∈ Set.Icc 0 tau,
      ∀ x ∈ {x | r ≤ rho x ∧ rho x ≤ R}, 0 ≤ u t x)
    (hu_inner : ∀ t ∈ Set.Icc 0 tau,
      ∀ x ∈ frontier {x | r ≤ rho x ∧ rho x ≤ R},
        rho x = r → eta ≤ u t x)
    {p : M}
    (hp : p ∈ frontier {x | r ≤ rho x ∧ rho x ≤ R})
    (hp_outer : rho p = R)
    (hgrad_boundary : 0 < (G.metric tau).inner p
      (gradientFun (I := I) (G.metric tau) rho p)
      (gradientFun (I := I) (G.metric tau) rho p))
    (hu_zero : u tau p = 0) :
    (G.metric tau).inner p
      (gradientFun (I := I) (G.metric tau) (u tau) p)
      (levelSetOutwardNormal (I := I) (G.metric tau) rho p) < 0 := by
  let X : Real → (x : M) → TangentSpace I x := fun _ x => 0
  have hu_cont : ContinuousOn (fun q : Real × M => u q.1 q.2)
      (Set.Icc 0 tau ×ˢ {x | r ≤ rho x ∧ rho x ≤ R}) :=
    hsol.jointCont.mono fun q hq =>
      ⟨⟨hq.1.1, hq.1.2.trans htau.2.le⟩, Set.mem_univ q.2⟩
  have hu_time : ∀ t ∈ Set.Icc 0 tau, 0 < t → ∀ x : M,
      DifferentiableWithinAt Real (fun s => u s x) (Set.Icc 0 tau) t := by
    intro t ht htpos x
    have htreg : t ∈ (TimeInterval.RealTimeInterval.closed 0 S hS).regular := by
      change t ∈ Set.Ioo 0 S
      exact ⟨htpos, lt_of_le_of_lt ht.2 htau.2⟩
    exact (hsol.equation t htreg x).differentiableAt.differentiableWithinAt
  have hu_mdiff : ∀ t ∈ Set.Icc 0 tau, 0 < t → ∀ x : M,
      MDifferentiableAt I (modelWithCornersSelf Real Real) (u t) x := by
    intro t ht _htpos x
    have htcarrier : t ∈ (TimeInterval.RealTimeInterval.closed 0 S hS).carrier := by
      change t ∈ Set.Icc 0 S
      exact ⟨ht.1, ht.2.trans htau.2.le⟩
    exact (hsol.sliceSmooth t htcarrier).mdifferentiable (by simp) x
  have hu_grad : ∀ t ∈ Set.Icc 0 tau, 0 < t → ∀ x : M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (u t) y) x := by
    intro t ht _htpos x
    have htcarrier : t ∈ (TimeInterval.RealTimeInterval.closed 0 S hS).carrier := by
      change t ∈ Set.Icc 0 S
      exact ⟨ht.1, ht.2.trans htau.2.le⟩
    exact gradientFun_mdiffAt (I := I) (G.metric t)
      (hsol.sliceSmooth t htcarrier) x
  have hu_super : ∀ t ∈ Set.Icc 0 tau, 0 < t →
      ∀ x ∈ interior {x | r ≤ rho x ∧ rho x ≤ R},
        0 ≤ parabolicOperatorWithDrift (I := I) G tau X u t x - V t x * u t x := by
    intro t ht htpos x _hx
    have htreg : t ∈ (TimeInterval.RealTimeInterval.closed 0 S hS).regular := by
      change t ∈ Set.Ioo 0 S
      exact ⟨htpos, lt_of_le_of_lt ht.2 htau.2⟩
    have huniq : UniqueDiffWithinAt Real (Set.Icc 0 tau) t :=
      (uniqueDiffOn_Icc htau.1).uniqueDiffWithinAt ht
    have hderiv : derivWithin (fun s => u s x) (Set.Icc 0 tau) t =
        Family.laplacianAt (I := I) G t (u t) x + V t x * u t x :=
      (hsol.equation t htreg x).hasDerivWithinAt.derivWithin huniq
    unfold parabolicOperatorWithDrift Family.heatOperatorWithDrift X
    rw [hderiv]
    simp only [Family.driftTerm_zero_drift, add_zero]
    linarith
  exact scalar_hopf_boundary_point_with_potential_on_compact_annulus
    (I := I) G htau.1 X V L rho hrho hr hrR heta hK hkappa hinit
    halpha hdom hgrad_lower (by simpa only [X] using hheat_upper) u
    hu_cont hu_nonneg hu_inner hu_time hu_mdiff hu_grad hu_super hV_lower
    hp hp_outer hgrad_boundary hu_zero

omit [CompleteSpace E] in
theorem heat_hopf_boundary_point_on_compact_annulus
    [I.Boundaryless] [T2Space M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real)
    {S : Real} (hS : 0 ≤ S) (u : Real → M → Real)
    (hsol : IsHeatOn (TimeInterval.RealTimeInterval.closed 0 S hS) G u)
    {tau : Real} (htau : tau ∈ Set.Ioo 0 S)
    (rho : M → Real)
    (hrho : ContMDiff I (modelWithCornersSelf Real Real) ∞ rho)
    {r R eta m B kappa alpha : Real}
    (hr : 0 ≤ r) (hrR : r < R) (heta : 0 < eta)
    (hK : IsCompact {x | r ≤ rho x ∧ rho x ≤ R})
    (hkappa : 0 < kappa) (hinit : R ≤ r + kappa * tau ^ 2)
    (halpha : 0 < alpha) (hdom : 2 * kappa * tau + B ≤ alpha * m)
    (hgrad_lower : ∀ t ∈ Set.Icc 0 tau, 0 < t →
      ∀ x ∈ interior {x | r ≤ rho x ∧ rho x ≤ R},
        m ≤ (G.metric t).inner x
          (gradientFun (I := I) (G.metric t) rho x)
          (gradientFun (I := I) (G.metric t) rho x))
    (hheat_upper : ∀ t ∈ Set.Icc 0 tau, 0 < t →
      ∀ x ∈ interior {x | r ≤ rho x ∧ rho x ≤ R},
        Family.heatOperatorWithDrift (I := I) G t
          (fun y => (0 : TangentSpace I y)) rho x ≤ B)
    (hu_nonneg : ∀ t ∈ Set.Icc 0 tau,
      ∀ x ∈ {x | r ≤ rho x ∧ rho x ≤ R}, 0 ≤ u t x)
    (hu_inner : ∀ t ∈ Set.Icc 0 tau,
      ∀ x ∈ frontier {x | r ≤ rho x ∧ rho x ≤ R},
        rho x = r → eta ≤ u t x)
    {p : M}
    (hp : p ∈ frontier {x | r ≤ rho x ∧ rho x ≤ R})
    (hp_outer : rho p = R)
    (hgrad_boundary : 0 < (G.metric tau).inner p
      (gradientFun (I := I) (G.metric tau) rho p)
      (gradientFun (I := I) (G.metric tau) rho p))
    (hu_zero : u tau p = 0) :
    (G.metric tau).inner p
      (gradientFun (I := I) (G.metric tau) (u tau) p)
      (levelSetOutwardNormal (I := I) (G.metric tau) rho p) < 0 := by
  exact heat_pot_hopf_boundary_point_on_compact_annulus
    (I := I) G hS (fun _ _ => 0) u hsol htau 0 rho hrho hr hrR heta hK
    hkappa hinit halpha hdom hgrad_lower hheat_upper
    (fun _ _ _ _ => le_rfl) hu_nonneg hu_inner hp hp_outer
    hgrad_boundary hu_zero

omit [CompleteSpace E] in
theorem heat_pot_hopf_boundary_point_on_compact_annulus_of_metricFamilySmoothOn
    [I.Boundaryless] [T2Space M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real)
    {S : Real} (hS : 0 ≤ S) (V u : Real → M → Real)
    (hsol : IsHeatPotOn (TimeInterval.RealTimeInterval.closed 0 S hS) G V u)
    {tau : Real} (htau : tau ∈ Set.Ioo 0 S)
    {D : TimeInterval.RealTimeInterval}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D (G.restrict D).metric)
    (hslab : Set.Icc 0 tau ⊆ D.regular)
    (hconn : ∀ t ∈ Set.Icc 0 tau,
      G.connection t = leviCivitaConnection (I := I) (G.metric t))
    (L : Real)
    (rho : M → Real)
    (hrho : ContMDiff I (modelWithCornersSelf Real Real) ∞ rho)
    {r R eta : Real}
    (hr : 0 ≤ r) (hrR : r < R) (heta : 0 < eta)
    (hK : IsCompact {x | r ≤ rho x ∧ rho x ≤ R})
    (hgrad_ne : ∀ t ∈ Set.Icc 0 tau,
      ∀ x ∈ {x | r ≤ rho x ∧ rho x ≤ R},
        gradientFun (I := I) (G.metric t) rho x ≠ 0)
    (hV_lower : ∀ t ∈ Set.Icc 0 tau,
      ∀ x ∈ interior {x | r ≤ rho x ∧ rho x ≤ R}, L ≤ V t x)
    (hu_nonneg : ∀ t ∈ Set.Icc 0 tau,
      ∀ x ∈ {x | r ≤ rho x ∧ rho x ≤ R}, 0 ≤ u t x)
    (hu_inner : ∀ t ∈ Set.Icc 0 tau,
      ∀ x ∈ frontier {x | r ≤ rho x ∧ rho x ≤ R},
        rho x = r → eta ≤ u t x)
    {p : M}
    (hp : p ∈ frontier {x | r ≤ rho x ∧ rho x ≤ R})
    (hp_outer : rho p = R)
    (hu_zero : u tau p = 0) :
    (G.metric tau).inner p
      (gradientFun (I := I) (G.metric tau) (u tau) p)
      (levelSetOutwardNormal (I := I) (G.metric tau) rho p) < 0 := by
  let K : Set M := {x | r ≤ rho x ∧ rho x ≤ R}
  let Q : Set (Real × M) := Set.Icc 0 tau ×ˢ K
  let q : Real × M → Real := fun z =>
    (G.metric z.1).inner z.2
      (gradientFun (I := I) (G.metric z.1) rho z.2)
      (gradientFun (I := I) (G.metric z.1) rho z.2)
  let ell : Real × M → Real := fun z =>
    |Family.laplacianAt (I := I) G z.1 rho z.2|
  have hpK : p ∈ K := by
    have hpcl : p ∈ closure K := frontier_subset_closure hp
    rw [hK.isClosed.closure_eq] at hpcl
    exact hpcl
  have hQne : Q.Nonempty :=
    ⟨(0, p), ⟨⟨le_rfl, htau.1.le⟩, hpK⟩⟩
  have hQcompact : IsCompact Q := isCompact_Icc.prod hK
  have hq_cont : ContinuousOn q Q :=
    (G.gradient_norm_sq_continuousOn hG hslab hrho).mono
      (fun z hz => ⟨hz.1, Set.mem_univ z.2⟩)
  have hell_cont : ContinuousOn ell Q :=
    (G.laplacianAt_continuousOn hG hslab
      (uniqueDiffOn_Icc htau.1) hconn hrho).abs.mono
      (fun z hz => ⟨hz.1, Set.mem_univ z.2⟩)
  obtain ⟨pm, hpm, hpmin⟩ := hQcompact.exists_isMinOn hQne hq_cont
  obtain ⟨pB, _hpB, hpBmax⟩ := hQcompact.exists_isMaxOn hQne hell_cont
  let m : Real := q pm
  let B : Real := ell pB
  have hm : 0 < m := by
    exact (G.metric pm.1).pos pm.2 _
      (hgrad_ne pm.1 hpm.1 pm.2 hpm.2)
  have hB : 0 ≤ B := by
    exact abs_nonneg _
  have hgrad_lower : ∀ t ∈ Set.Icc 0 tau, 0 < t →
      ∀ x ∈ interior K,
        m ≤ (G.metric t).inner x
          (gradientFun (I := I) (G.metric t) rho x)
          (gradientFun (I := I) (G.metric t) rho x) := by
    intro t ht _htpos x hx
    change q pm ≤ q (t, x)
    exact hpmin (show (t, x) ∈ Q from ⟨ht, interior_subset hx⟩)
  have hlap_upper : ∀ t ∈ Set.Icc 0 tau, 0 < t →
      ∀ x ∈ interior K, Family.laplacianAt (I := I) G t rho x ≤ B := by
    intro t ht _htpos x hx
    have habs : ell (t, x) ≤ ell pB :=
      hpBmax (show (t, x) ∈ Q from ⟨ht, interior_subset hx⟩)
    change |Family.laplacianAt (I := I) G t rho x| ≤ B at habs
    exact (le_abs_self _).trans habs
  let kappa : Real := (R - r) / tau ^ 2 + 1
  have htau_sq : 0 < tau ^ 2 := sq_pos_of_pos htau.1
  have hgap : 0 < R - r := sub_pos.mpr hrR
  have hkappa : 0 < kappa := by
    dsimp only [kappa]
    exact lt_of_lt_of_le (div_pos hgap htau_sq)
      (le_add_of_nonneg_right zero_le_one)
  have hinit : R ≤ r + kappa * tau ^ 2 := by
    have hratio : (R - r) / tau ^ 2 < kappa := by
      dsimp only [kappa]
      exact lt_add_one _
    have hmul := (div_lt_iff₀ htau_sq).mp hratio
    linarith
  let alpha : Real := (2 * kappa * tau + B) / m + 1
  have hnum : 0 ≤ 2 * kappa * tau + B := by
    exact add_nonneg
      (mul_nonneg (mul_nonneg (by positivity) hkappa.le) htau.1.le) hB
  have halpha : 0 < alpha := by
    dsimp only [alpha]
    exact lt_of_le_of_lt (div_nonneg hnum hm.le) (lt_add_one _)
  have hdom : 2 * kappa * tau + B ≤ alpha * m := by
    apply le_of_lt ((div_lt_iff₀ hm).mp ?_)
    dsimp only [alpha]
    exact lt_add_one _
  have hheat_upper : ∀ t ∈ Set.Icc 0 tau, 0 < t →
      ∀ x ∈ interior K,
        Family.heatOperatorWithDrift (I := I) G t
          (fun y => (0 : TangentSpace I y)) rho x ≤ B := by
    intro t ht htpos x hx
    simpa only [Family.heatOperatorWithDrift, Family.driftTerm_zero_drift, add_zero] using
      hlap_upper t ht htpos x hx
  have hgrad_boundary : 0 < (G.metric tau).inner p
      (gradientFun (I := I) (G.metric tau) rho p)
      (gradientFun (I := I) (G.metric tau) rho p) := by
    exact (G.metric tau).pos p _
      (hgrad_ne tau ⟨htau.1.le, le_rfl⟩ p hpK)
  exact heat_pot_hopf_boundary_point_on_compact_annulus
    (I := I) G hS V u hsol htau L rho hrho hr hrR heta hK hkappa
      hinit halpha hdom (by simpa only [K] using hgrad_lower)
      (by simpa only [K] using hheat_upper) hV_lower hu_nonneg hu_inner
      hp hp_outer hgrad_boundary hu_zero

omit [CompleteSpace E] in
theorem heat_hopf_boundary_point_on_compact_annulus_of_metricFamilySmoothOn
    [I.Boundaryless] [T2Space M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real)
    {S : Real} (hS : 0 ≤ S) (u : Real → M → Real)
    (hsol : IsHeatOn (TimeInterval.RealTimeInterval.closed 0 S hS) G u)
    {tau : Real} (htau : tau ∈ Set.Ioo 0 S)
    {D : TimeInterval.RealTimeInterval}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D (G.restrict D).metric)
    (hslab : Set.Icc 0 tau ⊆ D.regular)
    (hconn : ∀ t ∈ Set.Icc 0 tau,
      G.connection t = leviCivitaConnection (I := I) (G.metric t))
    (rho : M → Real)
    (hrho : ContMDiff I (modelWithCornersSelf Real Real) ∞ rho)
    {r R eta : Real}
    (hr : 0 ≤ r) (hrR : r < R) (heta : 0 < eta)
    (hK : IsCompact {x | r ≤ rho x ∧ rho x ≤ R})
    (hgrad_ne : ∀ t ∈ Set.Icc 0 tau,
      ∀ x ∈ {x | r ≤ rho x ∧ rho x ≤ R},
        gradientFun (I := I) (G.metric t) rho x ≠ 0)
    (hu_nonneg : ∀ t ∈ Set.Icc 0 tau,
      ∀ x ∈ {x | r ≤ rho x ∧ rho x ≤ R}, 0 ≤ u t x)
    (hu_inner : ∀ t ∈ Set.Icc 0 tau,
      ∀ x ∈ frontier {x | r ≤ rho x ∧ rho x ≤ R},
        rho x = r → eta ≤ u t x)
    {p : M}
    (hp : p ∈ frontier {x | r ≤ rho x ∧ rho x ≤ R})
    (hp_outer : rho p = R)
    (hu_zero : u tau p = 0) :
    (G.metric tau).inner p
      (gradientFun (I := I) (G.metric tau) (u tau) p)
      (levelSetOutwardNormal (I := I) (G.metric tau) rho p) < 0 := by
  exact heat_pot_hopf_boundary_point_on_compact_annulus_of_metricFamilySmoothOn
    (I := I) G hS (fun _ _ => 0) u hsol htau hG hslab hconn 0 rho hrho
      hr hrR heta hK hgrad_ne (fun _ _ _ _ => le_rfl) hu_nonneg hu_inner
      hp hp_outer hu_zero

end

end DifferentialGeometry.Analysis.Parabolic
