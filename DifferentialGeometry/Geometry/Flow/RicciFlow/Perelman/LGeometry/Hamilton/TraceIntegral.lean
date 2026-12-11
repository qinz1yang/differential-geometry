module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.AdaptedField.InnerProduct
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Hamilton.Basic
public import DifferentialGeometry.Analysis.Integration.IntervalIntegral.Truncation

@[expose] public section

set_option autoImplicit false


namespace DifferentialGeometry.RicciFlow.Perelman

section normedSpaceCompatibility

attribute [-instance] InnerProductSpace.toNormedSpace

open _root_.Bundle Set
open scoped _root_.Manifold ContDiff _root_.Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open MeasureTheory
open Filter

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

noncomputable def lKTail
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real)
    (alpha : Real → M) (a b : Real) : Real :=
  2 * ∫ s in a..b, ((s - a) / s) ^ 2 * lHamSq S T alpha s

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
    [I.Boundaryless] [SigmaCompactSpace M] in
theorem lKTail_sq
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real)
    (gamma : Real → M) (a b : Real) (ha : 0 ≤ a) (hab : a ≤ b) :
    lKTail S T (squareReparametrization gamma) a b =
      ∫ rho in a ^ 2..b ^ 2,
        Real.sqrt rho * (Real.sqrt rho - a) ^ 2 *
          lHamilton S T rho (gamma rho) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma rho) := by
  let k : Real → Real := fun rho ↦
    Real.sqrt rho * (Real.sqrt rho - a) ^ 2 *
      lHamilton S T rho (gamma rho) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma rho)
  have hsub :=
    intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (g := k) (f := fun s : Real ↦ s ^ 2)
      (f' := fun s : Real ↦ 2 * s) (a := a) (b := b)
      (continuous_id.pow 2).continuousOn
      (by
        intro s _hs
        simpa using hasDerivAt_pow 2 s)
      (by
        intro s hs
        rw [min_eq_left hab, max_eq_right hab] at hs
        exact mul_nonneg (by norm_num) (ha.trans (le_of_lt hs.1)))
  have hpoint : ∀ s ∈ Set.uIcc a b,
      2 * (((s - a) / s) ^ 2 * lHamSq S T (squareReparametrization gamma) s) =
        (k ∘ fun r : Real ↦ r ^ 2) s * (2 * s) := by
    intro s hs
    have hsI : s ∈ Set.Icc a b := by
      simpa only [Set.uIcc_of_le hab] using hs
    have hsnonneg : 0 ≤ s := ha.trans hsI.1
    by_cases hs0 : s = 0
    · subst s
      have ha0 : a = 0 := le_antisymm hsI.1 ha
      subst a
      simp [lHamSq, k]
    · have hspos : 0 < s := lt_of_le_of_ne hsnonneg (Ne.symm hs0)
      rw [lHamSq_eq S T (squareReparametrization gamma) s
        (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma (s ^ 2))
        (lVelocity_squareReparametrization_of_pos (I := I) gamma s hspos)]
      simp only [k, Function.comp_apply, squareReparametrization, Real.sqrt_sq hspos.le]
      field_simp [hs0]
  rw [lKTail, ← intervalIntegral.integral_const_mul]
  calc
    (∫ s in a..b,
        2 * (((s - a) / s) ^ 2 * lHamSq S T (squareReparametrization gamma) s)) =
        ∫ s in a..b, (k ∘ fun r : Real ↦ r ^ 2) s * (2 * s) := by
      exact intervalIntegral.integral_congr hpoint
    _ = ∫ rho in a ^ 2..b ^ 2, k rho := by
      simpa [k] using hsub

omit [InnerProductSpace Real E] in
omit [NeZero (Module.finrank Real E)] [SigmaCompactSpace M] in
theorem lKTail_tendsto
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T : Real)
    (x : M) (Z : TangentSpace I x) {b : Real}
    (hb : 0 < b) (hbdom : b ∈ lRegularizedDomain S D T x Z) :
    Tendsto
      (fun a ↦ lKTail S T (lRegularizedCurve S D T x Z) a b)
      (𝓝[>] 0)
      (𝓝 (lK S T (lRegularizedCurve S D T x Z) b)) := by
  have hHam : IntervalIntegrable (lHamSq S T (lRegularizedCurve S D T x Z))
      volume 0 b := lRayHam_int S hS T x Z hb hbdom
  have h := DifferentialGeometry.Analysis.Integration.tendsto_intervalIntegral_weighted_truncation
    (H := lHamSq S T (lRegularizedCurve S D T x Z)) hb hHam
  have h2 : Tendsto
      (fun a => 2 * ∫ s in a..b,
        ((s - a) / s) ^ 2 * lHamSq S T (lRegularizedCurve S D T x Z) s)
      (𝓝[>] 0)
      (𝓝 (2 * ∫ s in 0..b, lHamSq S T (lRegularizedCurve S D T x Z) s)) :=
    tendsto_const_nhds.mul h
  simpa only [lKTail, lK] using h2

omit [InnerProductSpace Real E] in
omit [SigmaCompactSpace M] in
private theorem lTraceInt_data
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T : Real)
    (x : M) (Z : TangentSpace I x) {b : Real}
    (hb : 0 < b) (hbdom : b ∈ lRegularizedDomain S D T x Z)
    (P : Fin (Module.finrank Real E) →
      ∀ s, TangentSpace I (lRegularizedCurve S D T x Z s))
    (hP : ∀ i s, s ∈ Set.Icc (0 : Real) b →
      DifferentiableAt Real
        (chartRepAt (I := I) (lRegularizedCurve S D T x Z) (P i) s) s)
    (hDP : ∀ i s, s ∈ Set.Icc (0 : Real) b →
      covDerivAlong (I := I) (S.metric (T - s ^ 2))
          (lRegularizedCurve S D T x Z) (P i) s =
        (-2 * s) • ricciSharp (I := I) (S.metric (T - s ^ 2))
          (lRegularizedCurve S D T x Z s) (P i s))
    (hON : ∀ i j,
      (S.metric (T - b ^ 2)).inner (lRegularizedCurve S D T x Z b)
          (P i b) (P j b) = if i = j then 1 else 0)
    (hIint : ∀ i, IntervalIntegrable
      (fun s : Real ↦ (s / b) ^ 2 *
        lRegularizedIndexIntegrand S T (lRegularizedCurve S D T x Z) (P i) (P i) s)
      MeasureTheory.volume 0 b) :
    IntervalIntegrable
        (fun s ↦ lHamSq S T (lRegularizedCurve S D T x Z) s)
        MeasureTheory.volume 0 b ∧
      ∫ s in (0 : Real)..b,
          ((s / b) ^ 2 * ∑ i : Fin (Module.finrank Real E),
              lRegularizedIndexIntegrand S T (lRegularizedCurve S D T x Z) (P i) (P i) s) -
            (2 * s ^ 2 / b ^ 2) *
              S.scalar (T - s ^ 2) (lRegularizedCurve S D T x Z s) =
        -b * S.scalar (T - b ^ 2) (lRegularizedCurve S D T x Z b) -
          lK S T (lRegularizedCurve S D T x Z) b / (2 * b ^ 2) := by
  classical
  let U : Set Real := lRegularizedDomain S D T x Z
  let alpha : Real → M := lRegularizedCurve S D T x Z
  let R : Real → Real := fun s ↦ S.scalar (T - s ^ 2) (alpha s)
  let F : Real → Real := fun s ↦ s ^ 3 * R s
  let Q : Real → Real := fun s ↦
    s ^ 2 * ∑ i : Fin (Module.finrank Real E),
      lRegularizedIndexIntegrand S T alpha (P i) (P i) s - 2 * s ^ 2 * R s
  have hgeo := lRegularizedCurve_isLRegularizedCurveOn (I := I) S hS T x Z hb hbdom
  have ht : ∀ s ∈ Set.Icc (0 : Real) b, T - s ^ 2 ∈ D.regular := by
    intro s hs
    exact (hgeo.2.2 s (by
      simpa only [Set.uIcc_of_le hb.le] using hs)).1
  have halpha : ∀ s ∈ Set.Icc (0 : Real) b,
      MDifferentiableAt (modelWithCornersSelf Real Real) I alpha s := by
    intro s hs
    exact (hgeo.2.2 s (by
      simpa only [Set.uIcc_of_le hb.le] using hs)).2.1
  have hONs (s : Real) (hs : s ∈ Set.Icc (0 : Real) b)
      (i j : Fin (Module.finrank Real E)) :
      (S.metric (T - s ^ 2)).inner (alpha s) (P i s) (P j s) =
        if i = j then 1 else 0 := by
    rw [metric_inner_eq_of_isLAdapted (I := I) S hS T alpha (P i) (P j) hs.2
      (fun r hr ↦ ht r ⟨le_trans hs.1 hr.1, hr.2⟩)
      (fun r hr ↦ halpha r ⟨le_trans hs.1 hr.1, hr.2⟩)
      (fun r hr ↦ hP i r ⟨le_trans hs.1 hr.1, hr.2⟩)
      (fun r hr ↦ hP j r ⟨le_trans hs.1 hr.1, hr.2⟩)
      (fun r hr ↦ hDP i r ⟨le_trans hs.1 hr.1, hr.2⟩)
      (fun r hr ↦ hDP j r ⟨le_trans hs.1 hr.1, hr.2⟩)]
    simpa only [alpha] using hON i j
  have hUopen : IsOpen U := by
    simpa only [U] using lRegularizedDomain_isOpen S T x Z
  let z : E := Z
  have hpair : ContMDiff (modelWithCornersSelf Real Real)
      ((modelWithCornersSelf Real E).prod
        (modelWithCornersSelf Real Real)) ∞
      (fun s : Real ↦ (z, s)) :=
    contMDiff_const.prodMk contMDiff_id
  have halphaInf : ContMDiffOn (modelWithCornersSelf Real Real) I ∞ alpha U := by
    change ContMDiffOn (modelWithCornersSelf Real Real) I ∞
      ((fun q : E × Real ↦ lRegularizedCurve S D T x q.1 q.2) ∘
        fun s : Real ↦ (z, s)) U
    exact (lRegularizedCurve_smoothOn S hS T x).comp hpair.contMDiffOn
      (fun s (hs : s ∈ U) ↦ by
        change s ∈ lRegularizedDomain S D T x z
        change s ∈ lRegularizedDomain S D T x Z at hs
        exact hs)
  have htime : ContMDiff (modelWithCornersSelf Real Real)
      (modelWithCornersSelf Real Real) ∞
      (fun s : Real ↦ T - s ^ 2) :=
    contMDiff_const.sub (contMDiff_id.pow 2)
  have harg : ContMDiffOn (modelWithCornersSelf Real Real)
      ((modelWithCornersSelf Real Real).prod I) ∞
      (fun s : Real ↦ (T - s ^ 2, alpha s)) U :=
    htime.contMDiffOn.prodMk halphaInf
  have hRmd : ContMDiffOn (modelWithCornersSelf Real Real)
      (modelWithCornersSelf Real Real) ∞ R U := by
    change ContMDiffOn (modelWithCornersSelf Real Real)
      (modelWithCornersSelf Real Real) ∞
      ((fun p : Real × M ↦ S.scalar p.1 p.2) ∘
        fun s : Real ↦ (T - s ^ 2, alpha s)) U
    exact (scalar_joint (I := I) S hS).comp harg
      (fun s (hs : s ∈ U) ↦
        ⟨lRegularizedDomain_regularity S T x Z (by simpa only [U] using hs),
          Set.mem_univ _⟩)
  have hR : ContDiffOn Real ∞ R U :=
    contMDiffOn_iff_contDiffOn.mp hRmd
  have hF : ContDiffOn Real ∞ F U := by
    simpa only [F, id_eq] using (contDiff_id.pow 3).contDiffOn.mul hR
  have hsegU : Set.Icc (0 : Real) b ⊆ U := by
    intro s hs
    simpa only [U] using lRegularizedDomain_segment S T x Z hbdom hs.1 hs.2
  have hRcont : ContinuousOn R (Set.Icc (0 : Real) b) :=
    hR.continuousOn.mono hsegU
  have hFdcont : ContinuousOn (deriv F) (Set.Icc (0 : Real) b) :=
    (hF.continuousOn_deriv_of_isOpen hUopen (by simp)).mono hsegU
  have hFdint : IntervalIntegrable (deriv F) MeasureTheory.volume 0 b :=
    hFdcont.intervalIntegrable_of_Icc hb.le
  have hidxInt : IntervalIntegrable
      (fun s : Real ↦ (s / b) ^ 2 *
        ∑ i : Fin (Module.finrank Real E),
          lRegularizedIndexIntegrand S T alpha (P i) (P i) s)
      MeasureTheory.volume 0 b := by
    have hsum := IntervalIntegrable.sum
      (Finset.univ : Finset (Fin (Module.finrank Real E)))
      (fun i _ ↦ by simpa only [alpha] using hIint i)
    refine hsum.congr ?_
    intro s _hs
    simp only [alpha, Finset.sum_apply, Finset.mul_sum]
  have hRterm : IntervalIntegrable
      (fun s : Real ↦ (2 * s ^ 2 / b ^ 2) * R s)
      MeasureTheory.volume 0 b := by
    have hc : Continuous (fun s : Real ↦ 2 * s ^ 2 / b ^ 2) :=
      (continuous_const.mul (continuous_id.pow 2)).div_const _
    exact (hc.continuousOn.mul hRcont).intervalIntegrable_of_Icc hb.le
  have hscaled : IntervalIntegrable
      (fun s : Real ↦ (s / b) ^ 2 *
          ∑ i : Fin (Module.finrank Real E),
            lRegularizedIndexIntegrand S T alpha (P i) (P i) s -
        (2 * s ^ 2 / b ^ 2) * R s)
      MeasureTheory.volume 0 b := hidxInt.sub hRterm
  have hQint : IntervalIntegrable Q MeasureTheory.volume 0 b := by
    refine (hscaled.const_mul (b ^ 2)).congr ?_
    intro s _hs
    simp only [Q]
    field_simp [hb.ne']
  have htraceDeriv (s : Real) (hs : s ∈ Set.Icc (0 : Real) b) :
      HasDerivAt F (-lHamSq S T alpha s - Q s) s := by
    simpa only [F, Q] using
      lTrace_deriv S hS T alpha P s (ht s hs) (halpha s hs)
        (fun i ↦ hDP i s hs) (hONs s hs)
  have hderivEq : Set.EqOn (deriv F)
      (fun s : Real ↦ -lHamSq S T alpha s - Q s)
      (Set.Icc (0 : Real) b) := by
    intro s hs
    exact (htraceDeriv s hs).deriv
  have hderivInt : IntervalIntegrable
      (fun s : Real ↦ -lHamSq S T alpha s - Q s)
      MeasureTheory.volume 0 b := by
    refine hFdint.congr ?_
    intro s hs
    apply hderivEq
    have hs' : s ∈ Set.Ioc (0 : Real) b := by
      simpa only [Set.uIoc_of_le hb.le] using hs
    exact ⟨hs'.1.le, hs'.2⟩
  have hHamInt : IntervalIntegrable (fun s ↦ lHamSq S T alpha s)
      MeasureTheory.volume 0 b := by
    refine ((hderivInt.add hQint).neg).congr ?_
    intro s _hs
    simp
  have hFTC :
      (∫ s in (0 : Real)..b, -lHamSq S T alpha s - Q s) = F b - F 0 := by
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ htraceDeriv s (by
        simpa only [Set.uIcc_of_le hb.le] using hs)) hderivInt
  have hQeq :
      (∫ s in (0 : Real)..b, Q s) =
        -b ^ 3 * R b - lK S T alpha b / 2 := by
    have hsplit := intervalIntegral.integral_sub
      (f := fun s : Real ↦ -lHamSq S T alpha s) (g := Q)
      hHamInt.neg hQint
    rw [hsplit, intervalIntegral.integral_neg] at hFTC
    simp only [F, R] at hFTC
    rw [lK]
    linarith
  have hscaleEq :
      (∫ s in (0 : Real)..b, Q s) =
        b ^ 2 * ∫ s in (0 : Real)..b,
          ((s / b) ^ 2 *
              ∑ i : Fin (Module.finrank Real E),
                lRegularizedIndexIntegrand S T alpha (P i) (P i) s -
            (2 * s ^ 2 / b ^ 2) * R s) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _hs
    simp only [Q]
    field_simp [hb.ne']
  rw [hQeq] at hscaleEq
  have hfinal :
      (∫ s in (0 : Real)..b,
          ((s / b) ^ 2 *
              ∑ i : Fin (Module.finrank Real E),
                lRegularizedIndexIntegrand S T alpha (P i) (P i) s -
            (2 * s ^ 2 / b ^ 2) * R s)) =
        -b * R b - lK S T alpha b / (2 * b ^ 2) := by
    have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb.ne'
    have hdiv :
        (∫ s in (0 : Real)..b,
            ((s / b) ^ 2 *
                ∑ i : Fin (Module.finrank Real E),
                  lRegularizedIndexIntegrand S T alpha (P i) (P i) s -
              (2 * s ^ 2 / b ^ 2) * R s)) =
          (-b ^ 3 * R b - lK S T alpha b / 2) / b ^ 2 := by
      apply (eq_div_iff hb2).2
      nlinarith [hscaleEq]
    rw [hdiv]
    field_simp [hb.ne']
  exact ⟨by simpa only [alpha] using hHamInt,
    by simpa only [alpha, R] using hfinal⟩

omit [InnerProductSpace Real E] in
omit [SigmaCompactSpace M] in
private theorem lTracePos_data
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T : Real)
    (x : M) (Z : TangentSpace I x) {a b : Real}
    (ha : 0 < a) (hab : a < b) (hbdom : b ∈ lRegularizedDomain S D T x Z)
    (P : Fin (Module.finrank Real E) →
      ∀ s, TangentSpace I (lRegularizedCurve S D T x Z s))
    (hP : ∀ i s, s ∈ Set.Icc a b →
      DifferentiableAt Real
        (chartRepAt (I := I) (lRegularizedCurve S D T x Z) (P i) s) s)
    (hDP : ∀ i s, s ∈ Set.Icc a b →
      covDerivAlong (I := I) (S.metric (T - s ^ 2))
          (lRegularizedCurve S D T x Z) (P i) s =
        (-2 * s) • ricciSharp (I := I) (S.metric (T - s ^ 2))
          (lRegularizedCurve S D T x Z s) (P i s))
    (hON : ∀ i j,
      (S.metric (T - b ^ 2)).inner (lRegularizedCurve S D T x Z b)
          (P i b) (P j b) = if i = j then 1 else 0)
    (hIint : ∀ i, IntervalIntegrable
      (fun s : Real ↦ ((s - a) / (b - a)) ^ 2 *
        lRegularizedIndexIntegrand S T (lRegularizedCurve S D T x Z) (P i) (P i) s)
      MeasureTheory.volume a b) :
    IntervalIntegrable
        (fun s ↦ ((s - a) / s) ^ 2 *
          lHamSq S T (lRegularizedCurve S D T x Z) s)
        MeasureTheory.volume a b ∧
      ∫ s in a..b,
          (((s - a) / (b - a)) ^ 2 *
              ∑ i : Fin (Module.finrank Real E),
                lRegularizedIndexIntegrand S T (lRegularizedCurve S D T x Z) (P i) (P i) s -
            (2 * s * (s - a) / (b - a) ^ 2) *
              S.scalar (T - s ^ 2) (lRegularizedCurve S D T x Z s)) =
        -b * S.scalar (T - b ^ 2) (lRegularizedCurve S D T x Z b) -
          lKTail S T (lRegularizedCurve S D T x Z) a b /
            (2 * (b - a) ^ 2) := by
  classical
  let U : Set Real := lRegularizedDomain S D T x Z
  let alpha : Real → M := lRegularizedCurve S D T x Z
  let R : Real → Real := fun s ↦ S.scalar (T - s ^ 2) (alpha s)
  let F : Real → Real := fun s ↦ s ^ 3 * R s
  let c : Real → Real := fun s ↦ ((s - a) / s) ^ 2
  let G : Real → Real := fun s ↦ s * (s - a) ^ 2 * R s
  let Q : Real → Real := fun s ↦
    s ^ 2 * ∑ i : Fin (Module.finrank Real E),
      lRegularizedIndexIntegrand S T alpha (P i) (P i) s - 2 * s ^ 2 * R s
  let A : Real → Real := fun s ↦
    ((s - a) / (b - a)) ^ 2 *
        ∑ i : Fin (Module.finrank Real E),
          lRegularizedIndexIntegrand S T alpha (P i) (P i) s -
      (2 * s * (s - a) / (b - a) ^ 2) * R s
  let W : Real → Real := fun s ↦ c s * lHamSq S T alpha s
  have hb : 0 < b := lt_trans ha hab
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hab)
  have hgeo := lRegularizedCurve_isLRegularizedCurveOn (I := I) S hS T x Z hb hbdom
  have ht : ∀ s ∈ Set.Icc a b, T - s ^ 2 ∈ D.regular := by
    intro s hs
    exact (hgeo.2.2 s (by
      rw [Set.uIcc_of_le hb.le]
      exact ⟨ha.le.trans hs.1, hs.2⟩)).1
  have halpha : ∀ s ∈ Set.Icc a b,
      MDifferentiableAt (modelWithCornersSelf Real Real) I alpha s := by
    intro s hs
    exact (hgeo.2.2 s (by
      rw [Set.uIcc_of_le hb.le]
      exact ⟨ha.le.trans hs.1, hs.2⟩)).2.1
  have hONs (s : Real) (hs : s ∈ Set.Icc a b)
      (i j : Fin (Module.finrank Real E)) :
      (S.metric (T - s ^ 2)).inner (alpha s) (P i s) (P j s) =
        if i = j then 1 else 0 := by
    rw [metric_inner_eq_of_isLAdapted (I := I) S hS T alpha (P i) (P j) hs.2
      (fun r hr ↦ ht r ⟨le_trans hs.1 hr.1, hr.2⟩)
      (fun r hr ↦ halpha r ⟨le_trans hs.1 hr.1, hr.2⟩)
      (fun r hr ↦ hP i r ⟨le_trans hs.1 hr.1, hr.2⟩)
      (fun r hr ↦ hP j r ⟨le_trans hs.1 hr.1, hr.2⟩)
      (fun r hr ↦ hDP i r ⟨le_trans hs.1 hr.1, hr.2⟩)
      (fun r hr ↦ hDP j r ⟨le_trans hs.1 hr.1, hr.2⟩)]
    simpa only [alpha] using hON i j
  have hUopen : IsOpen U := by
    simpa only [U] using lRegularizedDomain_isOpen S T x Z
  let z : E := Z
  have hpair : ContMDiff (modelWithCornersSelf Real Real)
      ((modelWithCornersSelf Real E).prod
        (modelWithCornersSelf Real Real)) ∞
      (fun s : Real ↦ (z, s)) :=
    contMDiff_const.prodMk contMDiff_id
  have halphaInf : ContMDiffOn (modelWithCornersSelf Real Real) I ∞ alpha U := by
    change ContMDiffOn (modelWithCornersSelf Real Real) I ∞
      ((fun q : E × Real ↦ lRegularizedCurve S D T x q.1 q.2) ∘
        fun s : Real ↦ (z, s)) U
    exact (lRegularizedCurve_smoothOn S hS T x).comp hpair.contMDiffOn
      (fun s (hs : s ∈ U) ↦ by
        change s ∈ lRegularizedDomain S D T x z
        change s ∈ lRegularizedDomain S D T x Z at hs
        exact hs)
  have htime : ContMDiff (modelWithCornersSelf Real Real)
      (modelWithCornersSelf Real Real) ∞
      (fun s : Real ↦ T - s ^ 2) :=
    contMDiff_const.sub (contMDiff_id.pow 2)
  have harg : ContMDiffOn (modelWithCornersSelf Real Real)
      ((modelWithCornersSelf Real Real).prod I) ∞
      (fun s : Real ↦ (T - s ^ 2, alpha s)) U :=
    htime.contMDiffOn.prodMk halphaInf
  have hRmd : ContMDiffOn (modelWithCornersSelf Real Real)
      (modelWithCornersSelf Real Real) ∞ R U := by
    change ContMDiffOn (modelWithCornersSelf Real Real)
      (modelWithCornersSelf Real Real) ∞
      ((fun p : Real × M ↦ S.scalar p.1 p.2) ∘
        fun s : Real ↦ (T - s ^ 2, alpha s)) U
    exact (scalar_joint (I := I) S hS).comp harg
      (fun s (hs : s ∈ U) ↦
        ⟨lRegularizedDomain_regularity S T x Z (by simpa only [U] using hs),
          Set.mem_univ _⟩)
  have hR : ContDiffOn Real ∞ R U :=
    contMDiffOn_iff_contDiffOn.mp hRmd
  have hG : ContDiffOn Real ∞ G U := by
    simpa only [G, id_eq] using
      (contDiff_id.mul ((contDiff_id.sub contDiff_const).pow 2)).contDiffOn.mul hR
  have hsegU : Set.Icc a b ⊆ U := by
    intro s hs
    simpa only [U] using
      lRegularizedDomain_segment S T x Z hbdom (ha.le.trans hs.1) hs.2
  have hRcont : ContinuousOn R (Set.Icc a b) :=
    hR.continuousOn.mono hsegU
  have hGdcont : ContinuousOn (deriv G) (Set.Icc a b) :=
    (hG.continuousOn_deriv_of_isOpen hUopen (by simp)).mono hsegU
  have hGdint : IntervalIntegrable (deriv G) MeasureTheory.volume a b :=
    hGdcont.intervalIntegrable_of_Icc hab.le
  have hidxInt : IntervalIntegrable
      (fun s : Real ↦ ((s - a) / (b - a)) ^ 2 *
        ∑ i : Fin (Module.finrank Real E),
          lRegularizedIndexIntegrand S T alpha (P i) (P i) s)
      MeasureTheory.volume a b := by
    have hsum := IntervalIntegrable.sum
      (Finset.univ : Finset (Fin (Module.finrank Real E)))
      (fun i _ ↦ by simpa only [alpha] using hIint i)
    refine hsum.congr ?_
    intro s _hs
    simp only [alpha, Finset.sum_apply, Finset.mul_sum]
  have hRterm : IntervalIntegrable
      (fun s : Real ↦
        (2 * s * (s - a) / (b - a) ^ 2) * R s)
      MeasureTheory.volume a b := by
    have hc : Continuous
        (fun s : Real ↦ 2 * s * (s - a) / (b - a) ^ 2) :=
      ((continuous_const.mul continuous_id).mul
        (continuous_id.sub continuous_const)).div_const _
    exact (hc.continuousOn.mul hRcont).intervalIntegrable_of_Icc hab.le
  have hAint : IntervalIntegrable A MeasureTheory.volume a b := by
    simpa only [A] using hidxInt.sub hRterm
  have htraceDeriv (s : Real) (hs : s ∈ Set.Icc a b) :
      HasDerivAt G (-W s - (b - a) ^ 2 * A s) s := by
    have hs0 : s ≠ 0 := ne_of_gt (ha.trans_le hs.1)
    have hc0 := ((((hasDerivAt_id s).sub_const a).div
      (hasDerivAt_id s) hs0).pow 2)
    change HasDerivAt c _ s at hc0
    have hc : HasDerivAt c (2 * a * (s - a) / s ^ 3) s := by
      apply hc0.congr_deriv
      simp
      field_simp [hs0]
    have htrace := lTrace_deriv S hS T alpha P s (ht s hs) (halpha s hs)
      (fun i ↦ hDP i s hs) (hONs s hs)
    have hprod := hc.mul htrace
    have hfun : (fun r : Real ↦ c r * F r) = G := by
      funext r
      by_cases hr : r = 0
      · subst r
        simp [c, F, G]
      · dsimp only [c, F, G]
        field_simp [hr]
    change HasDerivAt (fun r : Real ↦ c r * F r) _ s at hprod
    rw [hfun] at hprod
    apply hprod.congr_deriv
    dsimp only [c, F, Q, A, W, R]
    field_simp [hs0, hba]
    ring
  have hderivEq : Set.EqOn (deriv G)
      (fun s : Real ↦ -W s - (b - a) ^ 2 * A s) (Set.Icc a b) := by
    intro s hs
    exact (htraceDeriv s hs).deriv
  have hderivInt : IntervalIntegrable
      (fun s : Real ↦ -W s - (b - a) ^ 2 * A s)
      MeasureTheory.volume a b := by
    refine hGdint.congr ?_
    intro s hs
    apply hderivEq
    have hs' : s ∈ Set.Ioc a b := by
      simpa only [Set.uIoc_of_le hab.le] using hs
    exact ⟨hs'.1.le, hs'.2⟩
  have hWint : IntervalIntegrable W MeasureTheory.volume a b := by
    refine ((hderivInt.add (hAint.const_mul ((b - a) ^ 2))).neg).congr ?_
    intro s _hs
    simp
  have hFTC :
      (∫ s in a..b, -W s - (b - a) ^ 2 * A s) = G b - G a := by
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ htraceDeriv s (by
        simpa only [Set.uIcc_of_le hab.le] using hs)) hderivInt
  have hfund :
      -(∫ s in a..b, W s) -
          (b - a) ^ 2 * ∫ s in a..b, A s =
        b * (b - a) ^ 2 * R b := by
    have hWneg : IntervalIntegrable (fun s ↦ -W s)
        MeasureTheory.volume a b := by
      change IntervalIntegrable (-W) MeasureTheory.volume a b
      exact hWint.neg
    have hAc : IntervalIntegrable (fun s ↦ (b - a) ^ 2 * A s)
        MeasureTheory.volume a b := by
      simpa only using hAint.const_mul ((b - a) ^ 2)
    rw [intervalIntegral.integral_sub hWneg hAc,
      intervalIntegral.integral_neg,
      intervalIntegral.integral_const_mul] at hFTC
    simpa only [G, sub_self, pow_two, mul_zero, zero_mul, sub_zero] using hFTC
  have hfinal :
      (∫ s in a..b, A s) =
        -b * R b - (2 * ∫ s in a..b, W s) /
          (2 * (b - a) ^ 2) := by
    field_simp [hba]
    nlinarith [hfund]
  exact ⟨by simpa only [W, c, alpha] using hWint,
    by simpa only [A, R, W, c, alpha, lKTail] using hfinal⟩

omit [InnerProductSpace Real E] in
omit [SigmaCompactSpace M] in
theorem lHamSq_int
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T : Real)
    (x : M) (Z : TangentSpace I x) {b : Real}
    (hb : 0 < b) (hbdom : b ∈ lRegularizedDomain S D T x Z)
    (P : Fin (Module.finrank Real E) →
      ∀ s, TangentSpace I (lRegularizedCurve S D T x Z s))
    (hP : ∀ i s, s ∈ Set.Icc (0 : Real) b →
      DifferentiableAt Real
        (chartRepAt (I := I) (lRegularizedCurve S D T x Z) (P i) s) s)
    (hDP : ∀ i s, s ∈ Set.Icc (0 : Real) b →
      covDerivAlong (I := I) (S.metric (T - s ^ 2))
          (lRegularizedCurve S D T x Z) (P i) s =
        (-2 * s) • ricciSharp (I := I) (S.metric (T - s ^ 2))
          (lRegularizedCurve S D T x Z s) (P i s))
    (hON : ∀ i j,
      (S.metric (T - b ^ 2)).inner (lRegularizedCurve S D T x Z b)
          (P i b) (P j b) = if i = j then 1 else 0)
    (hIint : ∀ i, IntervalIntegrable
      (fun s : Real ↦ (s / b) ^ 2 *
        lRegularizedIndexIntegrand S T (lRegularizedCurve S D T x Z) (P i) (P i) s)
      MeasureTheory.volume 0 b) :
    IntervalIntegrable
      (fun s ↦ lHamSq S T (lRegularizedCurve S D T x Z) s)
      MeasureTheory.volume 0 b :=
  (lTraceInt_data S hS T x Z hb hbdom P hP hDP hON hIint).1

omit [InnerProductSpace Real E] in
omit [SigmaCompactSpace M] in
theorem lTraceInt_eq
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T : Real)
    (x : M) (Z : TangentSpace I x) {b : Real}
    (hb : 0 < b) (hbdom : b ∈ lRegularizedDomain S D T x Z)
    (P : Fin (Module.finrank Real E) →
      ∀ s, TangentSpace I (lRegularizedCurve S D T x Z s))
    (hP : ∀ i s, s ∈ Set.Icc (0 : Real) b →
      DifferentiableAt Real
        (chartRepAt (I := I) (lRegularizedCurve S D T x Z) (P i) s) s)
    (hDP : ∀ i s, s ∈ Set.Icc (0 : Real) b →
      covDerivAlong (I := I) (S.metric (T - s ^ 2))
          (lRegularizedCurve S D T x Z) (P i) s =
        (-2 * s) • ricciSharp (I := I) (S.metric (T - s ^ 2))
          (lRegularizedCurve S D T x Z s) (P i s))
    (hON : ∀ i j,
      (S.metric (T - b ^ 2)).inner (lRegularizedCurve S D T x Z b)
          (P i b) (P j b) = if i = j then 1 else 0)
    (hIint : ∀ i, IntervalIntegrable
      (fun s : Real ↦ (s / b) ^ 2 *
        lRegularizedIndexIntegrand S T (lRegularizedCurve S D T x Z) (P i) (P i) s)
      MeasureTheory.volume 0 b) :
    ∫ s in (0 : Real)..b,
        ((s / b) ^ 2 * ∑ i : Fin (Module.finrank Real E),
            lRegularizedIndexIntegrand S T (lRegularizedCurve S D T x Z) (P i) (P i) s) -
          (2 * s ^ 2 / b ^ 2) *
            S.scalar (T - s ^ 2) (lRegularizedCurve S D T x Z s) =
      -b * S.scalar (T - b ^ 2) (lRegularizedCurve S D T x Z b) -
        lK S T (lRegularizedCurve S D T x Z) b / (2 * b ^ 2) :=
  (lTraceInt_data S hS T x Z hb hbdom P hP hDP hON hIint).2

omit [InnerProductSpace Real E] in
omit [SigmaCompactSpace M] in
theorem lTraceInt_pos
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T : Real)
    (x : M) (Z : TangentSpace I x) {a b : Real}
    (ha : 0 < a) (hab : a < b) (hbdom : b ∈ lRegularizedDomain S D T x Z)
    (P : Fin (Module.finrank Real E) →
      ∀ s, TangentSpace I (lRegularizedCurve S D T x Z s))
    (hP : ∀ i s, s ∈ Set.Icc a b →
      DifferentiableAt Real
        (chartRepAt (I := I) (lRegularizedCurve S D T x Z) (P i) s) s)
    (hDP : ∀ i s, s ∈ Set.Icc a b →
      covDerivAlong (I := I) (S.metric (T - s ^ 2))
          (lRegularizedCurve S D T x Z) (P i) s =
        (-2 * s) • ricciSharp (I := I) (S.metric (T - s ^ 2))
          (lRegularizedCurve S D T x Z s) (P i s))
    (hON : ∀ i j,
      (S.metric (T - b ^ 2)).inner (lRegularizedCurve S D T x Z b)
          (P i b) (P j b) = if i = j then 1 else 0)
    (hIint : ∀ i, IntervalIntegrable
      (fun s : Real ↦ ((s - a) / (b - a)) ^ 2 *
        lRegularizedIndexIntegrand S T (lRegularizedCurve S D T x Z) (P i) (P i) s)
      MeasureTheory.volume a b) :
    ∫ s in a..b,
        (((s - a) / (b - a)) ^ 2 *
            ∑ i : Fin (Module.finrank Real E),
              lRegularizedIndexIntegrand S T (lRegularizedCurve S D T x Z) (P i) (P i) s -
          (2 * s * (s - a) / (b - a) ^ 2) *
            S.scalar (T - s ^ 2) (lRegularizedCurve S D T x Z s)) =
      -b * S.scalar (T - b ^ 2) (lRegularizedCurve S D T x Z b) -
        lKTail S T (lRegularizedCurve S D T x Z) a b /
          (2 * (b - a) ^ 2) :=
  (lTracePos_data S hS T x Z ha hab hbdom P hP hDP hON hIint).2

end normedSpaceCompatibility

end DifferentialGeometry.RicciFlow.Perelman
