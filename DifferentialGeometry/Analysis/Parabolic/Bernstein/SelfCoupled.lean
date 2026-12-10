module

public import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Scalar.Weak

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology Bundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]
variable [I.Boundaryless]
variable [VectorBundle Real E (TangentSpace I : M → Type _)]

namespace DifferentialGeometry.Analysis.Parabolic

structure ParabolicSelfCoupledLowerSupportAt
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real)
    (T A : Real)
    (Λ : Real → M → Real)
    (χ : Real → M → Real)
    (t : Real) (x : M) where
  phi : Real → M → Real
  eq_at : phi t x = χ t x
  lower_nhds :
    ∀ᶠ q in 𝓝[spacetimeSlab (M := M) T] (t, x),
      0 ≤ phi q.1 q.2 ∧ phi q.1 q.2 ≤ χ q.1 q.2
  time_diff :
    DifferentiableWithinAt Real (fun s => phi s x) (Set.Icc 0 T) t
  space_diff_nhds :
    ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(Real, Real) (phi t) y
  grad_diff :
    MDifferentiableAt I (I.prod 𝓘(Real, E))
      (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (phi t) y) x
  grad_sq_le :
    (G.metric t).inner x
        (gradientFun (I := I) (G.metric t) (phi t) x)
        (gradientFun (I := I) (G.metric t) (phi t) x) ≤
      A * phi t x
  parabolic_le :
    parabolicOperatorWithDrift (I := I) G T
      (fun _ y => (0 : TangentSpace I y)) phi t x ≤ Λ t x

theorem quadratic_le_at_spacetime_max_of_selfCoupled_cutoff
    {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real}
    {T A c C t₀ : Real} {Λ χ F : Real → M → Real} {x₀ : M}
    (low : ParabolicSelfCoupledLowerSupportAt (I := I) G T A Λ χ t₀ x₀)
    (ht₀ : t₀ ∈ Set.Icc 0 T) (ht₀pos : 0 < t₀) (hC : 0 ≤ C)
    (hchi0 : 0 ≤ χ t₀ x₀) (hchi1 : χ t₀ x₀ ≤ 1)
    (hF_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ x : M, 0 ≤ F t x)
    (hF_time : DifferentiableWithinAt Real
      (fun s : Real => F s x₀) (Set.Icc 0 T) t₀)
    (hF_space : ∀ᶠ y in 𝓝 x₀, MDifferentiableAt I 𝓘(Real, Real) (F t₀) y)
    (hF_grad : MDifferentiableAt I (I.prod 𝓘(Real, E)) (T% fun y : M =>
      gradientFun (I := I) (G.metric t₀) (F t₀) y) x₀)
    (hmax : ∀ q : Real × M, q ∈ spacetimeSlab (M := M) T →
      χ q.1 q.2 * F q.1 q.2 ≤ χ t₀ x₀ * F t₀ x₀)
    (hF_evol : parabolicOperatorWithDrift (I := I) G T
        (fun _ y => (0 : TangentSpace I y)) F t₀ x₀ ≤
      -(c / t₀) * F t₀ x₀ ^ 2 + C / t₀) :
    c * (χ t₀ x₀ * F t₀ x₀) ^ 2 ≤
      C + t₀ * (χ t₀ x₀ * F t₀ x₀) * Λ t₀ x₀ +
        2 * A * t₀ * (χ t₀ x₀ * F t₀ x₀) := by
  have hPhi_max : ∀ᶠ q in 𝓝[spacetimeSlab (M := M) T] (t₀, x₀),
      low.phi q.1 q.2 * F q.1 q.2 ≤ low.phi t₀ x₀ * F t₀ x₀ := by
    filter_upwards [low.lower_nhds, self_mem_nhdsWithin] with q hq hqslab
    have h1 : low.phi q.1 q.2 * F q.1 q.2 ≤ χ q.1 q.2 * F q.1 q.2 :=
      mul_le_mul_of_nonneg_right hq.2 (hF_nonneg q.1 hqslab.1 q.2)
    have h2 := hmax q hqslab
    rw [low.eq_at]
    exact h1.trans h2
  have htend_time : Filter.Tendsto (fun s : Real => (s, x₀))
      (𝓝[Set.Icc 0 T] t₀) (𝓝[spacetimeSlab (M := M) T] (t₀, x₀)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hcontmap : Continuous (fun s : Real => (s, x₀)) :=
        continuous_id.prodMk continuous_const
      exact (hcontmap.tendsto t₀).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact ⟨hs, Set.mem_univ x₀⟩
  have htend_space : Filter.Tendsto (fun y : M => (t₀, y))
      (𝓝 x₀) (𝓝[spacetimeSlab (M := M) T] (t₀, x₀)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(continuous_const.prodMk continuous_id).tendsto x₀, ?_⟩
    exact Filter.Eventually.of_forall fun y => ⟨ht₀, Set.mem_univ y⟩
  have htime_max : IsLocalMaxOn (fun s : Real => low.phi s x₀ * F s x₀)
      (Set.Icc 0 T) t₀ := htend_time.eventually hPhi_max
  have hspace_max : IsLocalMax (fun y : M => low.phi t₀ y * F t₀ y) x₀ :=
    htend_space.eventually hPhi_max
  have hphi_sp : ∀ᶠ y in 𝓝 x₀,
      MDifferentiableAt I 𝓘(Real, Real) (low.phi t₀) y := low.space_diff_nhds
  have hprod_sp : ∀ᶠ y in 𝓝 x₀, MDifferentiableAt I 𝓘(Real, Real)
      (fun z : M => low.phi t₀ z * F t₀ z) y := by
    filter_upwards [hphi_sp, hF_space] with y hy hFy
    exact hy.mul hFy
  have hprod_grad : MDifferentiableAt I (I.prod 𝓘(Real, E)) (T% fun z : M =>
      gradientFun (I := I) (G.metric t₀)
        (fun y : M => low.phi t₀ y * F t₀ y) z) x₀ := by
    have heq : (fun z : M => gradientFun (I := I) (G.metric t₀)
          (fun y : M => low.phi t₀ y * F t₀ y) z) =ᶠ[𝓝 x₀]
        (fun z : M => low.phi t₀ z •
            gradientFun (I := I) (G.metric t₀) (F t₀) z +
          F t₀ z • gradientFun (I := I) (G.metric t₀) (low.phi t₀) z) := by
      filter_upwards [hphi_sp, hF_space] with z hz hFz
      exact gradientFun_mul (I := I) (G.metric t₀) hz hFz
    have hsum : MDifferentiableAt I (I.prod 𝓘(Real, E)) (T% fun z : M =>
        low.phi t₀ z • gradientFun (I := I) (G.metric t₀) (F t₀) z +
          F t₀ z • gradientFun (I := I) (G.metric t₀) (low.phi t₀) z) x₀ :=
      mdifferentiableAt_add_section
        (hphi_sp.self_of_nhds.smul_section hF_grad)
        (hF_space.self_of_nhds.smul_section low.grad_diff)
    refine hsum.congr_of_eventuallyEq ?_
    filter_upwards [heq] with z hz
    exact congrArg (fun q =>
      (⟨z, q⟩ : TotalSpace E (TangentSpace I : M → Type _))) hz
  have hlap_nonpos : Family.laplacianAt (I := I) G t₀
      (fun y : M => low.phi t₀ y * F t₀ y) x₀ ≤ 0 :=
    Family.laplacianAt_nonpos_at_spatial_max_of_isInteriorPoint (I := I) G t₀
      hspace_max BoundarylessManifold.isInteriorPoint
      hprod_sp.self_of_nhds hprod_sp hprod_grad
  have hgrad_zero : gradientFun (I := I) (G.metric t₀)
      (fun y : M => low.phi t₀ y * F t₀ y) x₀ = 0 := by
    have hneg : gradientFun (I := I) (G.metric t₀)
        (fun y : M => -(low.phi t₀ y * F t₀ y)) x₀ = 0 :=
      gradientFun_eq_zero_of_isLocalMin (I := I) (G.metric t₀)
        hspace_max.neg hprod_sp.self_of_nhds.neg
    have hrw : gradientFun (I := I) (G.metric t₀)
        (fun y : M => -(low.phi t₀ y * F t₀ y)) x₀ =
        -gradientFun (I := I) (G.metric t₀)
          (fun y : M => low.phi t₀ y * F t₀ y) x₀ :=
      gradientFun_neg (I := I) (G.metric t₀) hprod_sp.self_of_nhds
    rw [hrw] at hneg
    exact neg_eq_zero.mp hneg
  have htime_diff : DifferentiableWithinAt Real
      (fun s : Real => low.phi s x₀ * F s x₀) (Set.Icc 0 T) t₀ :=
    low.time_diff.mul hF_time
  have hderiv_nonneg : 0 ≤ derivWithin
      (fun s : Real => low.phi s x₀ * F s x₀) (Set.Icc 0 T) t₀ :=
    derivWithin_nonneg_at_Icc_max_of_pos htime_max ht₀ ht₀pos
  have hpara_nonneg : 0 ≤ parabolicOperatorWithDrift (I := I) G T
      (fun _ y => (0 : TangentSpace I y))
      (fun s y => low.phi s y * F s y) t₀ x₀ := by
    have hheat : Family.heatOperatorWithDrift (I := I) G t₀
        (fun y : M => (0 : TangentSpace I y))
        (fun y : M => low.phi t₀ y * F t₀ y) x₀ =
          Family.laplacianAt (I := I) G t₀
            (fun y : M => low.phi t₀ y * F t₀ y) x₀ := by
      unfold Family.heatOperatorWithDrift
      rw [Family.driftTerm_zero_drift]
      ring
    rw [parabolicOperatorWithDrift_eq, hheat]
    exact sub_nonneg.mpr (hlap_nonpos.trans hderiv_nonneg)
  have hprod_rule := parabolic_mul_nhds (I := I) (G := G) T
    (fun _ y => (0 : TangentSpace I y)) low.phi F t₀ x₀
    low.time_diff hF_time hphi_sp hF_space low.grad_diff hF_grad
  rw [hprod_rule] at hpara_nonneg
  simp only [Family.gradientAt_eq] at hpara_nonneg
  have hpF : low.phi t₀ x₀ • gradientFun (I := I) (G.metric t₀) (F t₀) x₀ =
      -(F t₀ x₀ • gradientFun (I := I) (G.metric t₀) (low.phi t₀) x₀) := by
    rw [eq_neg_iff_add_eq_zero, ← gradientFun_mul (I := I) (G.metric t₀)
      hphi_sp.self_of_nhds hF_space.self_of_nhds]
    exact hgrad_zero
  have hinner_eq : low.phi t₀ x₀ * (G.metric t₀).inner x₀
        (gradientFun (I := I) (G.metric t₀) (low.phi t₀) x₀)
        (gradientFun (I := I) (G.metric t₀) (F t₀) x₀) =
      -(F t₀ x₀ * (G.metric t₀).inner x₀
        (gradientFun (I := I) (G.metric t₀) (low.phi t₀) x₀)
        (gradientFun (I := I) (G.metric t₀) (low.phi t₀) x₀)) := by
    calc low.phi t₀ x₀ * (G.metric t₀).inner x₀
            (gradientFun (I := I) (G.metric t₀) (low.phi t₀) x₀)
            (gradientFun (I := I) (G.metric t₀) (F t₀) x₀)
        = ((G.metric t₀).inner x₀
            (gradientFun (I := I) (G.metric t₀) (low.phi t₀) x₀))
            (low.phi t₀ x₀ •
              gradientFun (I := I) (G.metric t₀) (F t₀) x₀) := by
          rw [map_smul]
          simp
      _ = ((G.metric t₀).inner x₀
            (gradientFun (I := I) (G.metric t₀) (low.phi t₀) x₀))
            (-(F t₀ x₀ •
              gradientFun (I := I) (G.metric t₀) (low.phi t₀) x₀)) := by
          rw [hpF]
      _ = -(F t₀ x₀ * (G.metric t₀).inner x₀
            (gradientFun (I := I) (G.metric t₀) (low.phi t₀) x₀)
            (gradientFun (I := I) (G.metric t₀) (low.phi t₀) x₀)) := by
          rw [map_neg, map_smul]
          simp
  have hFnn : 0 ≤ F t₀ x₀ := hF_nonneg t₀ ht₀ x₀
  have hz0 : 0 ≤ χ t₀ x₀ * F t₀ x₀ := mul_nonneg hchi0 hFnn
  have hp2 : χ t₀ x₀ ^ 2 ≤ 1 := by nlinarith only [hchi0, hchi1]
  have hphi_eq : low.phi t₀ x₀ = χ t₀ x₀ := low.eq_at
  rw [hphi_eq] at hpara_nonneg hinner_eq
  have hPF' : t₀ * parabolicOperatorWithDrift (I := I) G T
      (fun _ y => (0 : TangentSpace I y)) F t₀ x₀ ≤
        -(c * F t₀ x₀ ^ 2) + C := by
    have h := mul_le_mul_of_nonneg_left hF_evol ht₀pos.le
    have e1 : t₀ * (-(c / t₀) * F t₀ x₀ ^ 2 + C / t₀) =
        -(c * F t₀ x₀ ^ 2) + C := by
      field_simp
    rw [e1] at h
    exact h
  have hmul : 0 ≤ χ t₀ x₀ ^ 2 * parabolicOperatorWithDrift (I := I) G T
        (fun _ y => (0 : TangentSpace I y)) F t₀ x₀ +
      χ t₀ x₀ * F t₀ x₀ * parabolicOperatorWithDrift (I := I) G T
        (fun _ y => (0 : TangentSpace I y)) low.phi t₀ x₀ +
      2 * (F t₀ x₀ * (G.metric t₀).inner x₀
        (gradientFun (I := I) (G.metric t₀) (low.phi t₀) x₀)
        (gradientFun (I := I) (G.metric t₀) (low.phi t₀) x₀)) := by
    nlinarith only [mul_nonneg hchi0 hpara_nonneg, hinner_eq]
  have hgradsq : (G.metric t₀).inner x₀
      (gradientFun (I := I) (G.metric t₀) (low.phi t₀) x₀)
      (gradientFun (I := I) (G.metric t₀) (low.phi t₀) x₀) ≤
        A * χ t₀ x₀ := by
    have h := low.grad_sq_le
    rw [hphi_eq] at h
    exact h
  have t1 : χ t₀ x₀ ^ 2 * (t₀ * parabolicOperatorWithDrift (I := I) G T
        (fun _ y => (0 : TangentSpace I y)) F t₀ x₀) ≤
      χ t₀ x₀ ^ 2 * (-(c * F t₀ x₀ ^ 2) + C) :=
    mul_le_mul_of_nonneg_left hPF' (sq_nonneg _)
  have t2 : (t₀ * (χ t₀ x₀ * F t₀ x₀)) *
        parabolicOperatorWithDrift (I := I) G T
          (fun _ y => (0 : TangentSpace I y)) low.phi t₀ x₀ ≤
      (t₀ * (χ t₀ x₀ * F t₀ x₀)) * Λ t₀ x₀ :=
    mul_le_mul_of_nonneg_left low.parabolic_le (mul_nonneg ht₀pos.le hz0)
  have t3 : (2 * (t₀ * F t₀ x₀)) * (G.metric t₀).inner x₀
        (gradientFun (I := I) (G.metric t₀) (low.phi t₀) x₀)
        (gradientFun (I := I) (G.metric t₀) (low.phi t₀) x₀) ≤
      (2 * (t₀ * F t₀ x₀)) * (A * χ t₀ x₀) :=
    mul_le_mul_of_nonneg_left hgradsq (by positivity)
  have t4 : 0 ≤ t₀ * (χ t₀ x₀ ^ 2 * parabolicOperatorWithDrift (I := I) G T
        (fun _ y => (0 : TangentSpace I y)) F t₀ x₀ +
      χ t₀ x₀ * F t₀ x₀ * parabolicOperatorWithDrift (I := I) G T
        (fun _ y => (0 : TangentSpace I y)) low.phi t₀ x₀ +
      2 * (F t₀ x₀ * (G.metric t₀).inner x₀
        (gradientFun (I := I) (G.metric t₀) (low.phi t₀) x₀)
        (gradientFun (I := I) (G.metric t₀) (low.phi t₀) x₀))) :=
    mul_nonneg ht₀pos.le hmul
  nlinarith only [t1, t2, t3, t4, mul_nonneg hC (sub_nonneg.mpr hp2)]

end DifferentialGeometry.Analysis.Parabolic
