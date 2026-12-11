module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.Evolution
import all DifferentialGeometry.Geometry.Flow.CurveShortening.Evolution
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Topology.Constructions.SumProd
public import DifferentialGeometry.Geometry.Flow.CurveShortening.CalculusGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Connection
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Evolution.Defs
public import DifferentialGeometry.Analysis.Calculus.SqrtBounds
public import DifferentialGeometry.Analysis.ODE.Gronwall.ClosedEdge
public import DifferentialGeometry.Geometry.Metric.CurveVariation.MovingCurve
public import Mathlib.Algebra.Ring.IsFormallyReal

open DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap

public section

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M]

namespace CurveMap

end CurveMap

variable [hBoundary : I.Boundaryless] {D : Analysis.TimeInterval.RealTimeInterval} {a b s u : ℝ}
include hBoundary

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] hBoundary in
private theorem chartRepAtBase_smulFun {β : M} {γ : ℝ → M}
    (a : ℝ → ℝ) (V : ∀ t, TangentSpace I (γ t)) :
    chartRepAtBase (I := I) β γ (fun s => a s • V s) =
      fun s => a s • chartRepAtBase (I := I) β γ V s := by
  funext s
  simp only [chartRepAtBase_apply, map_smul]

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] hBoundary in
private theorem Dt_smulFun_at
    (c : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M) (g : ℝ → SmoothRiemannianMetric I M)
    (J : Set ℝ) (a : ℝ → ℝ → ℝ) (V : c.Field (I := I)) (x t : ℝ)
    (huniq : UniqueDiffWithinAt ℝ J t)
    (ha : DifferentiableWithinAt ℝ (fun r => a x r) J t)
    (hV : DifferentiableWithinAt ℝ
      (chartRepAtBase (I := I) (c.lift x t) (fun r => c.lift x r) (fun r => V x r)) J t) :
    c.Dt g J (fun y r => a y r • V y r) x t =
      derivWithin (fun r => a x r) J t • V x t + a x t • c.Dt g J V x t := by
  set β : M := c.lift x t with hβ
  set γ : ℝ → M := fun r => c.lift x r with hγ
  set rep : ℝ → E := chartRepAtBase (I := I) β γ (fun r => V x r) with hrep
  rw [DifferentialGeometry.Geometry.Flow.CurveShortening.Dt_eq_symmL_chart, DifferentialGeometry.Geometry.Flow.CurveShortening.Dt_eq_symmL_chart]
  have hrepa : chartRepAtBase (I := I) β γ (fun r => a x r • V x r) =
      fun r => a x r • rep r := by
    rw [hγ, hrep]
    exact chartRepAtBase_smulFun (I := I) (fun r => a x r) (fun r => V x r)
  have hVdiff : DifferentiableWithinAt ℝ rep J t := by
    rw [hrep, hβ, hγ]
    exact hV
  rw [hrepa]
  rw [← hrep]
  have hderiv : derivWithin (fun r => a x r • rep r) J t =
      a x t • derivWithin rep J t + derivWithin (fun r => a x r) J t • rep t :=
    (ha.hasDerivWithinAt.smul hVdiff.hasDerivWithinAt).derivWithin huniq
  rw [hderiv]
  rw [DifferentialGeometry.Geometry.Connection.ParallelTransport.contraction_smul_right]
  have hself : (trivializationAt E (TangentSpace I) β).symmL ℝ β (rep t) = V x t := by
    rw [hrep, hβ, hγ]
    exact ParallelTransport.Derivative.symmL_chartRepAt_self (I := I) (fun r => c.lift x r) (fun r => V x r) t
  conv_lhs => rw [map_add, map_add, map_smul, map_smul, map_smul, hself]
  rw [map_add, smul_add]
  module

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] hBoundary in
private theorem normSq_velocity_eq_speed_sq (c : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M)
    (g : ℝ → SmoothRiemannianMetric I M) (x r : ℝ) :
    c.normSq g (c.X) x r = c.speed g x r ^ 2 := by
  rw [DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.speed]
  exact (Real.sq_sqrt
    (DifferentialGeometry.metric_inner_self_nonneg (g r) (c.lift x r) (c.X x r))).symm

theorem _root_.DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.pairingEvolution {D : Analysis.TimeInterval.RealTimeInterval} {a b s u : ℝ}
    (B : RicciBackground (I := I) (M := M) D a b)
    (hsu : s < u) (hwindow : Icc s u ⊆ Icc a b)
    (c : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M) (hc : c.IsSolutionOn B.family.metric (Icc s u)) :
    DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.PairingEvolution (I := I) (D := D) (a := a) (b := b) (s := s) (u := u) B c := by
  intro x t ht
  have hX : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.Field.SmoothOn (I := I) (c.X) (Icc s u) :=
    DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.Field.smoothOn_X c (Icc s u) hc.smooth
  have hmov := hasDerivWithinAt_moving_inner B hsu hwindow c hc.smooth (c.X) (c.X) hX hX x t ht
  have hmov' : HasDerivWithinAt (fun r => c.normSq B.family.metric (c.X) x r)
      (-2 * B.family.ricciAt t (c.lift x t) (vec2 (c.X x t) (c.X x t)) +
        ((B.family.metric t).inner (c.lift x t)
          (c.Dt B.family.metric (Icc s u) (c.X) x t) (c.X x t) +
        (B.family.metric t).inner (c.lift x t) (c.X x t)
          (c.Dt B.family.metric (Icc s u) (c.X) x t)))
      (Icc s u) t := hmov
  have hdtx : c.Dt B.family.metric (Icc s u) (c.X) x t =
      c.Dx B.family.metric (c.curvatureVector B.family.metric) x t := by
    rw [DifferentialGeometry.Geometry.Flow.CurveShortening.pullback_torsion_free B.toSmoothMetricWindow hsu c hc.smooth x t ht]
    simp only [DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.Dx]
    congr 1
    funext y
    exact hc.equation y t ht
  have hspeed : 0 < c.speed B.family.metric x t :=
    c.speed_pos B.family.metric hc.immersed x t ht
  have hXs : c.X x t = c.speed B.family.metric x t • c.unitTangent B.family.metric x t := by
    rw [DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.unitTangent, smul_smul, mul_inv_cancel₀ (ne_of_gt hspeed), one_smul]
  have hDxH : c.Dx B.family.metric (c.curvatureVector B.family.metric) x t =
      c.speed B.family.metric x t •
        c.Ds B.family.metric (c.curvatureVector B.family.metric) x t := by
    rw [DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.Ds, smul_smul, mul_inv_cancel₀ (ne_of_gt hspeed), one_smul]
  have hgeom : (B.family.metric t).inner (c.lift x t)
      (c.Ds B.family.metric (c.curvatureVector B.family.metric) x t)
      (c.unitTangent B.family.metric x t) = -c.curvatureSq B.family.metric x t :=
    (DifferentialGeometry.Geometry.Flow.CurveShortening.tangent_curvature_geometry B.family.metric c (Icc s u) hc.smooth hc.immersed x t ht).2.2
  have hcross : (B.family.metric t).inner (c.lift x t)
      (c.Dx B.family.metric (c.curvatureVector B.family.metric) x t) (c.X x t) =
      -(c.speed B.family.metric x t ^ 2 * c.curvatureSq B.family.metric x t) := by
    rw [hDxH, hXs]
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [hgeom]
    ring
  have hric : B.family.ricciAt t (c.lift x t) (vec2 (c.X x t) (c.X x t)) =
      c.speed B.family.metric x t ^ 2 * c.ricciTangent B.family x t := by
    have hvec : vec2 (c.X x t) (c.X x t) =
        fun i : Fin 2 => c.speed B.family.metric x t •
          vec2 (c.unitTangent B.family.metric x t)
            (c.unitTangent B.family.metric x t) i := by
      funext i
      fin_cases i <;> simp [vec2, hXs]
    rw [hvec, DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.ricciTangent]
    rw [(B.family.ricciAt t (c.lift x t)).map_smul_univ
      (fun _ : Fin 2 => c.speed B.family.metric x t)
      (vec2 (c.unitTangent B.family.metric x t) (c.unitTangent B.family.metric x t))]
    simp only [Fin.prod_univ_two, smul_eq_mul]
    ring
  have hval : -2 * B.family.ricciAt t (c.lift x t) (vec2 (c.X x t) (c.X x t)) +
      ((B.family.metric t).inner (c.lift x t)
          (c.Dx B.family.metric (c.curvatureVector B.family.metric) x t) (c.X x t) +
        (B.family.metric t).inner (c.lift x t) (c.X x t)
          (c.Dx B.family.metric (c.curvatureVector B.family.metric) x t)) =
      -2 * c.normSq B.family.metric (c.X) x t * c.q B.family x t := by
    have hsymm := (B.family.metric t).symm (c.lift x t) (c.X x t)
      (c.Dx B.family.metric (c.curvatureVector B.family.metric) x t)
    rw [hric, hsymm, hcross, normSq_velocity_eq_speed_sq]
    simp only [DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.q, pow_two]
    ring
  rw [hdtx] at hmov'
  rw [hval] at hmov'
  exact hmov'

theorem rfs_csf_speed (B : RicciBackground (I := I) (M := M) D a b)
    (hsu : s < u) (hwindow : Icc s u ⊆ Icc a b)
    (c : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M) (hc : c.IsSolutionOn B.family.metric (Icc s u))
    (x t : ℝ) (ht : t ∈ Icc s u) :
    derivWithin (c.speed B.family.metric x) (Icc s u) t =
      -c.q B.family x t * c.speed B.family.metric x t ∧
    c.Dt B.family.metric (Icc s u) (c.unitTangent B.family.metric) x t =
      c.Ds B.family.metric (c.curvatureVector B.family.metric) x t +
        c.q B.family x t • c.unitTangent B.family.metric x t := by
  have hX : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.Field.SmoothOn (I := I) (c.X) (Icc s u) :=
    DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.Field.smoothOn_X c (Icc s u) hc.smooth
  have hpair : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.PairingEvolution (I := I) (D := D) (a := a) (b := b)
      (s := s) (u := u) B c :=
    DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.pairingEvolution B hsu hwindow c hc
  have huniq : UniqueDiffWithinAt ℝ (Icc s u) t := (uniqueDiffOn_Icc hsu) t ht
  have hvpos : 0 < c.speed B.family.metric x t :=
    c.speed_pos B.family.metric hc.immersed x t ht
  have hvnn : 0 ≤ c.speed B.family.metric x t := hvpos.le
  have hsq : HasDerivWithinAt (fun r => c.speed B.family.metric x r ^ 2)
      (-2 * c.speed B.family.metric x t ^ 2 * c.q B.family x t) (Icc s u) t := by
    convert hpair x t ht using 1
    · funext r
      exact (normSq_velocity_eq_speed_sq c B.family.metric x r).symm
    · rw [normSq_velocity_eq_speed_sq]
  have hspeed : HasDerivWithinAt (c.speed B.family.metric x)
      (-c.q B.family x t * c.speed B.family.metric x t) (Icc s u) t := by
    have h := hsq.sqrt (by positivity)
    convert h using 1
    · funext r
      exact (Real.sqrt_sq (c.speed_nonneg B.family.metric x r)).symm
    · rw [Real.sqrt_sq hvnn]
      field_simp
  constructor
  · exact hspeed.derivWithin huniq
  · have hslice : ContMDiffWithinAt 𝓘(ℝ, ℝ) I.tangent ∞
        (fun r : ℝ => (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (c.lift x r) (c.X x r) : TangentBundle I M)) (Icc s u) t := by
      have h0 : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) I.tangent ∞
          (fun p : ℝ × ℝ => (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
            (c.lift p.1 p.2) (c.X p.1 p.2) : TangentBundle I M))
          (univ ×ˢ Icc s u) (x, t) :=
        hX (x, t) ⟨mem_univ x, ht⟩
      refine h0.comp t ?_ ?_
      · rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
        exact contMDiffWithinAt_const.prodMk contMDiffWithinAt_id
      · intro r hr
        exact ⟨mem_univ x, hr⟩
    have hV : DifferentiableWithinAt ℝ
        (chartRepAtBase (I := I) (c.lift x t) (fun r => c.lift x r) (fun r => c.X x r))
        (Icc s u) t :=
      ParallelTransport.Derivative.chartRepAtBase_differentiableWithinAt (I := I) hslice
    have ha : DifferentiableWithinAt ℝ
        (fun r => (c.speed B.family.metric x r)⁻¹) (Icc s u) t :=
      hspeed.differentiableWithinAt.inv (ne_of_gt hvpos)
    have hleib := Dt_smulFun_at c B.family.metric (Icc s u)
      (fun y r => (c.speed B.family.metric y r)⁻¹) (c.X) x t huniq ha hV
    have hinv : derivWithin (fun r => (c.speed B.family.metric x r)⁻¹) (Icc s u) t =
        c.q B.family x t * (c.speed B.family.metric x t)⁻¹ := by
      have hfun : (fun r => (c.speed B.family.metric x r)⁻¹) =
          (c.speed B.family.metric x)⁻¹ := rfl
      rw [hfun]
      have h := hspeed.inv (ne_of_gt hvpos)
      rw [h.derivWithin huniq]
      field_simp
    have hDTX : c.Dt B.family.metric (Icc s u) (c.X) x t =
        c.Dx B.family.metric (c.velocity (Icc s u)) x t :=
      DifferentialGeometry.Geometry.Flow.CurveShortening.pullback_torsion_free B.toSmoothMetricWindow hsu c hc.smooth x t ht
    have hvel : c.Dx B.family.metric (c.velocity (Icc s u)) x t =
        c.Dx B.family.metric (c.curvatureVector B.family.metric) x t := by
      simp only [DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.Dx]
      congr 1
      funext y
      exact hc.equation y t ht
    have hDs : c.Ds B.family.metric (c.curvatureVector B.family.metric) x t =
        (c.speed B.family.metric x t)⁻¹ •
          c.Dx B.family.metric (c.curvatureVector B.family.metric) x t := rfl
    have hTan : c.unitTangent B.family.metric x t =
        (c.speed B.family.metric x t)⁻¹ • c.X x t := rfl
    have hTanFun : c.unitTangent B.family.metric =
        (fun y r => (c.speed B.family.metric y r)⁻¹ • c.X y r) := rfl
    rw [hTan, hTanFun, hleib, hinv, hDTX, hvel, hDs, smul_smul]
    module

theorem scalar_arclength_commutator (B : RicciBackground (I := I) (M := M) D a b)
    (hsu : s < u) (hwindow : Icc s u ⊆ Icc a b)
    (c : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M) (hc : c.IsSolutionOn B.family.metric (Icc s u))
    (f : ℝ → ℝ → ℝ)
    (hf : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => f p.1 p.2) (univ ×ˢ Icc s u))
    (x t : ℝ) (ht : t ∈ Icc s u) :
    derivWithin (c.ds B.family.metric f x) (Icc s u) t -
      c.ds B.family.metric (fun y r => derivWithin (f y) (Icc s u) r) x t =
    c.q B.family x t * c.ds B.family.metric f x t := by
  have hpair := DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.pairingEvolution B hsu hwindow c hc
  have hsp : ∀ x r, r ∈ Icc s u → HasDerivWithinAt
      (fun τ => DifferentialGeometry.Geometry.Curve.speed (B.family.metric τ)
        (fun y => c.lift y τ) x)
      (-(c.q B.family x r) *
        DifferentialGeometry.Geometry.Curve.speed (B.family.metric r) (fun y => c.lift y r) x)
      (Icc s u) r := by
    intro x r hr
    have hvpos : 0 < c.speed B.family.metric x r :=
      c.speed_pos B.family.metric hc.immersed x r hr
    have hvnn : 0 ≤ c.speed B.family.metric x r := hvpos.le
    have hspeed : HasDerivWithinAt (c.speed B.family.metric x)
        (-c.q B.family x r * c.speed B.family.metric x r) (Icc s u) r := by
      have hsq : HasDerivWithinAt (fun τ => c.speed B.family.metric x τ ^ 2)
          (-2 * c.speed B.family.metric x r ^ 2 * c.q B.family x r) (Icc s u) r := by
        convert hpair x r hr using 1
        · funext τ
          exact (normSq_velocity_eq_speed_sq c B.family.metric x τ).symm
        · rw [normSq_velocity_eq_speed_sq]
      have h := hsq.sqrt (by positivity)
      convert h using 1
      · funext τ
        exact (Real.sqrt_sq (c.speed_nonneg B.family.metric x τ)).symm
      · rw [Real.sqrt_sq hvnn]
        field_simp
    change HasDerivWithinAt (fun τ => c.speed B.family.metric x τ)
      (-(c.q B.family x r) * c.speed B.family.metric x r) (Icc s u) r
    exact hspeed
  have hi' : ∀ x r, r ∈ Icc s u →
      mfderiv 𝓘(ℝ, ℝ) I (fun y => c.lift y r) x (1 : ℝ) ≠ 0 := by
    intro x r hr
    simpa only [DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.X] using hc.immersed x r hr
  have hdsfun : c.ds B.family.metric f x =
      fun r => DifferentialGeometry.Geometry.Curve.ds (B.family.metric r)
        (fun y => c.lift y r) (fun y => f y r) x := by
    funext r
    exact DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.ds_eq_curve B.family.metric c f x r
  have h := DifferentialGeometry.Geometry.Metric.CurveVariation.scalar_arclength_commutator_of_speed
    (c := fun x r => c.lift x r) (g := B.family.metric) hsu hi' hsp hf x t ht
  simpa only [hdsfun, DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.ds_eq_curve] using h

omit [SigmaCompactSpace M] in
theorem _root_.DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.derivWithin_normSq
    (B : RicciBackground (I := I) (M := M) D a b)
    (hsu : s < u) (hwindow : Icc s u ⊆ Icc a b)
    (c : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M) (hc : c.SmoothOn (I := I) (Icc s u))
    (V : c.Field (I := I)) (hV : V.SmoothOn (I := I) (Icc s u))
    (x t : ℝ) (ht : t ∈ Icc s u) :
    derivWithin (c.normSq B.family.metric V x) (Icc s u) t =
      2 * (B.family.metric t).inner (c.lift x t) (c.Dt B.family.metric (Icc s u) V x t) (V x t) -
      2 * B.family.ricciAt t (c.lift x t) (vec2 (V x t) (V x t)) := by
  have hh := moving_inner_derivative B hsu hwindow c hc V V hV hV x t ht
  change derivWithin (c.normSq B.family.metric V x) (Icc s u) t = _ at hh
  rw [(B.family.metric t).symm (c.lift x t) (V x t) (c.Dt B.family.metric (Icc s u) V x t)] at hh
  linarith

omit [SigmaCompactSpace M] in
theorem _root_.DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.derivWithin_curvatureSq (B : RicciBackground (I := I) (M := M) D a b)
    (hsu : s < u) (hwindow : Icc s u ⊆ Icc a b)
    (c : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M) (hc : c.IsSolutionOn B.family.metric (Icc s u))
    (x t : ℝ) (ht : t ∈ Icc s u) :
    derivWithin (fun r => c.curvatureSq B.family.metric x r) (Icc s u) t =
      2 * (B.family.metric t).inner (c.lift x t)
          (c.Dt B.family.metric (Icc s u) (c.curvatureVector B.family.metric) x t)
          (c.curvatureVector B.family.metric x t) -
      2 * B.family.ricciAt t (c.lift x t)
          (vec2 (c.curvatureVector B.family.metric x t)
            (c.curvatureVector B.family.metric x t)) := by
  have hk : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.Field.SmoothOn (I := I) (c.curvatureVector B.family.metric) (Icc s u) :=
    DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.Field.smoothOn_curvatureVector B.family.metric B.smooth
      (fun r hr => B.regular (hwindow hr)) (uniqueDiffOn_Icc hsu) c hc.smooth hc.immersed
  exact c.derivWithin_normSq B hsu hwindow hc.smooth (c.curvatureVector B.family.metric) hk x t ht

omit [SigmaCompactSpace M] in
theorem _root_.DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.normSq_evolution
    (B : RicciBackground (I := I) (M := M) D a b)
    (hsu : s < u) (hwindow : Icc s u ⊆ Icc a b)
    (c : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M) (hc : c.SmoothOn (I := I) (Icc s u)) (hi : c.ImmersedOn (I := I) (Icc s u))
    (V : c.Field (I := I)) (hV : V.SmoothOn (I := I) (Icc s u))
    (x t : ℝ) (ht : t ∈ Icc s u) :
    derivWithin (c.normSq B.family.metric V x) (Icc s u) t -
      c.ds B.family.metric (c.ds B.family.metric (c.normSq B.family.metric V)) x t =
        2 * (B.family.metric t).inner (c.lift x t)
          (c.Dt B.family.metric (Icc s u) V x t - c.Ds B.family.metric (c.Ds B.family.metric V) x t)
          (V x t) - 2 * c.normSq B.family.metric (c.Ds B.family.metric V) x t -
        2 * B.family.ricciAt t (c.lift x t) (vec2 (V x t) (V x t)) := by
  have hD := DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.Field.smoothOn_Ds B.family.metric B.smooth
    (fun r hr => B.regular (hwindow hr)) (uniqueDiffOn_Icc hsu) c hc hi V hV
  have hVs : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun y => (⟨c.lift y t, V y t⟩ : TangentBundle I M)) :=
    fun y => contMDiffWithinAt_univ.mp (DifferentialGeometry.Geometry.Flow.CurveShortening.Field.space_slice_contMDiffWithinAt c _ V hV y t ht)
  have hDs : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun y => (⟨c.lift y t, c.Ds B.family.metric V y t⟩ : TangentBundle I M)) :=
    fun y => contMDiffWithinAt_univ.mp (DifferentialGeometry.Geometry.Flow.CurveShortening.Field.space_slice_contMDiffWithinAt c _ _ hD y t ht)
  rw [c.derivWithin_normSq B hsu hwindow hc V hV x t ht, c.ds_ds_normSq B.family.metric hc V x t ht hVs hDs]
  simp only [map_sub, sub_apply]
  ring

omit [SigmaCompactSpace M] hBoundary in
theorem _root_.DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.ricciTangent_continuousOn
    (B : RicciBackground (I := I) (M := M) D a b)
    (hwindow : Icc s u ⊆ Icc a b)
    (c : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M) (hc : c.IsSolutionOn B.family.metric (Icc s u)) :
    ContinuousOn (fun p : ℝ × ℝ => c.ricciTangent B.family p.1 p.2) (univ ×ˢ Icc s u) := by
  set g := B.family.metric with hg
  have hwu : Icc s u ⊆ D.regular := fun r hr => B.regular (hwindow hr)
  have hu : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.Field.SmoothOn (I := I) (c.unitTangent g) (Icc s u) :=
    DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.Field.smoothOn_unitTangent g B.smooth hwu c hc.smooth hc.immersed
  have hbc : ContinuousOn (fun p : ℝ × ℝ => c.lift p.1 p.2) (univ ×ˢ Icc s u) :=
    (hc.smooth.continuousOn)
  have huc : ContinuousOn (fun p : ℝ × ℝ =>
      (⟨c.lift p.1 p.2, c.unitTangent g p.1 p.2⟩ : TangentBundle I M)) (univ ×ˢ Icc s u) :=
    hu.continuousOn
  have hτ : Continuous (fun q : (univ ×ˢ Icc s u : Set (ℝ × ℝ)) => (q.1 : ℝ × ℝ).2) :=
    continuous_snd.comp continuous_subtype_val
  have hτK : ∀ q : (univ ×ˢ Icc s u : Set (ℝ × ℝ)), (q.1 : ℝ × ℝ).2 ∈ D.carrier :=
    fun q => D.regular_subset (hwu q.2.2)
  have hb : Continuous (fun q : (univ ×ˢ Icc s u : Set (ℝ × ℝ)) => c.lift (q.1 : ℝ × ℝ).1 (q.1 : ℝ × ℝ).2) :=
    hbc.domRestrict
  have hv : ∀ i : Fin 2, Continuous (fun q : (univ ×ˢ Icc s u : Set (ℝ × ℝ)) =>
      (⟨c.lift (q.1 : ℝ × ℝ).1 (q.1 : ℝ × ℝ).2,
        c.unitTangent g (q.1 : ℝ × ℝ).1 (q.1 : ℝ × ℝ).2⟩ : TangentBundle I M)) := by
    intro i
    exact huc.domRestrict
  have hmain := DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.eval_continuous (I := I) (M := M) (s := 2)
    (K := D.carrier) (A := fun t x => B.family.ricci t x) B.equation.ricciCont
    (P := (univ ×ˢ Icc s u : Set (ℝ × ℝ))) hτ hτK hb
    (v := fun i q => c.unitTangent g (q.1 : ℝ × ℝ).1 (q.1 : ℝ × ℝ).2) hv
  rw [continuousOn_iff_continuous_domRestrict]
  refine hmain.congr (fun q => ?_)
  simp only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci_apply, DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.ricciTangent]
  congr 1
  funext i
  fin_cases i <;> simp [vec2, hg]

omit [SigmaCompactSpace M] in
theorem _root_.DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.q_continuousOn
    (B : RicciBackground (I := I) (M := M) D a b)
    (hsu : s < u) (hwindow : Icc s u ⊆ Icc a b)
    (c : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M) (hc : c.IsSolutionOn B.family.metric (Icc s u)) :
    ContinuousOn (fun p : ℝ × ℝ => c.q B.family p.1 p.2) (univ ×ˢ Icc s u) := by
  have hwu : Icc s u ⊆ D.regular := fun r hr => B.regular (hwindow hr)
  have hk : ContinuousOn (fun p : ℝ × ℝ => c.curvatureSq B.family.metric p.1 p.2)
      (univ ×ˢ Icc s u) :=
    (DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.Field.smoothOn_curvatureSq B.family.metric B.smooth hwu
      (uniqueDiffOn_Icc hsu) c hc.smooth hc.immersed).continuousOn
  exact hk.add (DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.ricciTangent_continuousOn (I := I) (M := M) B hwindow c hc)

omit [SigmaCompactSpace M] in
theorem _root_.DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.differentiableAt_q_slice (B : RicciBackground (I := I) (M := M) D a b)
    (c : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M) (hc : c.IsSolutionOn B.family.metric (Icc s u))
    (x t : ℝ) (ht : t ∈ Icc s u) :
    DifferentiableAt ℝ (fun y : ℝ => c.q B.family y t) x := by
  have hk2 : ContDiff ℝ ∞ (fun y : ℝ => c.curvatureSq B.family.metric y t) :=
    c.curvatureSq_contDiff B.family.metric (Icc s u) hc.smooth hc.immersed t ht
  have hu := DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.unitTangent_contMDiff B.family.metric c (Icc s u) hc.smooth hc.immersed t ht
  have hric : ContDiffWithinAt ℝ ∞ (fun y : ℝ => c.ricciTangent B.family y t) univ x :=
    DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.contDiffWithinAt_ricciTangent_slice (B.family.metric t) c (Icc s u) hc.smooth
      (c.unitTangent B.family.metric) (c.unitTangent B.family.metric) x t ht hu hu
  exact ((hk2.contDiffAt.add (contDiffWithinAt_univ.mp hric)).differentiableAt (by norm_num))

theorem _root_.DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.Dt_Ds_commutator
    (B : RicciBackground (I := I) (M := M) D a b)
    (hsu : s < u) (hwindow : Icc s u ⊆ Icc a b)
    (c : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M) (hc : c.IsSolutionOn B.family.metric (Icc s u))
    (V : c.Field (I := I)) (hV : V.SmoothOn (I := I) (Icc s u))
    (x t : ℝ) (ht : t ∈ Icc s u) :
    c.Dt B.family.metric (Icc s u) (c.Ds B.family.metric V) x t =
      c.Ds B.family.metric (c.Dt B.family.metric (Icc s u) V) x t +
      c.q B.family x t • c.Ds B.family.metric V x t +
      (c.speed B.family.metric x t)⁻¹ •
        (DifferentialGeometry.Geometry.Flow.CurveShortening.riemannVector B.family t (c.lift x t) (c.velocity (Icc s u) x t) (c.X x t) (V x t) +
          DifferentialGeometry.Geometry.Flow.CurveShortening.connectionVariation B.family (Icc s u) t (c.lift x t) (c.X x t) (V x t)) := by
  have huniq : UniqueDiffWithinAt ℝ (Icc s u) t := (uniqueDiffOn_Icc hsu) t ht
  have hvpos : 0 < c.speed B.family.metric x t :=
    c.speed_pos B.family.metric hc.immersed x t ht
  have hDxV : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.Field.SmoothOn (I := I) (c.Dx B.family.metric V) (Icc s u) :=
    DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.Field.smoothOn_Dx B.family.metric B.smooth
      (fun r hr => B.regular (hwindow hr)) (uniqueDiffOn_Icc hsu) c hc.smooth V hV
  have hVrep : DifferentiableWithinAt ℝ
      (chartRepAtBase (I := I) (c.lift x t) (fun r : ℝ => c.lift x r)
        (fun r : ℝ => c.Dx B.family.metric V x r)) (Icc s u) t :=
    ParallelTransport.Derivative.chartRepAtBase_differentiableWithinAt (I := I)
      (DifferentialGeometry.Geometry.Flow.CurveShortening.Field.time_slice_contMDiffWithinAt (I := I) c (Icc s u) _ hDxV x t ht)
  have hsp : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => c.speed B.family.metric p.1 p.2)
      (univ ×ˢ Icc s u) :=
    DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.Field.smoothOn_speed B.family.metric B.smooth
      (fun r hr => B.regular (hwindow hr)) c hc.smooth hc.immersed
  have hz : ContDiffWithinAt ℝ ∞ (fun r : ℝ => (x, r)) (Icc s u) t :=
    contDiffWithinAt_const.prodMk contDiffWithinAt_id
  have hslice : ContDiffWithinAt ℝ ∞ (fun r : ℝ => c.speed B.family.metric x r)
      (Icc s u) t :=
    (hsp.contDiffWithinAt ⟨mem_univ x, ht⟩).comp t hz (fun r hr => ⟨mem_univ x, hr⟩)
  have hspeed_diff : DifferentiableWithinAt ℝ (fun r : ℝ => c.speed B.family.metric x r)
      (Icc s u) t := (hslice.differentiableWithinAt (by norm_num))
  have ha : DifferentiableWithinAt ℝ (fun r : ℝ => (c.speed B.family.metric x r)⁻¹)
      (Icc s u) t :=
    hspeed_diff.inv (ne_of_gt hvpos)
  have hleib := Dt_smulFun_at c B.family.metric (Icc s u)
    (fun y r => (c.speed B.family.metric y r)⁻¹) (c.Dx B.family.metric V) x t huniq ha hVrep
  have hdtinv : derivWithin (fun r : ℝ => (c.speed B.family.metric x r)⁻¹)
      (Icc s u) t = c.q B.family x t * (c.speed B.family.metric x t)⁻¹ := by
    have hsd : HasDerivWithinAt (fun r : ℝ => c.speed B.family.metric x r)
        (-c.q B.family x t * c.speed B.family.metric x t) (Icc s u) t := by
      rw [← (rfs_csf_speed B hsu hwindow c hc x t ht).1]
      exact hspeed_diff.hasDerivWithinAt
    have hsd' : HasDerivWithinAt (fun r : ℝ => (c.speed B.family.metric x r)⁻¹)
        (-(-c.q B.family x t * c.speed B.family.metric x t) /
          (c.speed B.family.metric x t) ^ 2) (Icc s u) t :=
      hsd.inv (ne_of_gt hvpos)
    rw [hsd'.derivWithin huniq]
    field_simp
  have hpc := pullback_commutator B hsu hwindow c hc.smooth V hV x t ht
  have hpc' : c.Dt B.family.metric (Icc s u) (c.Dx B.family.metric V) x t =
      c.Dx B.family.metric (c.Dt B.family.metric (Icc s u) V) x t +
      (DifferentialGeometry.Geometry.Flow.CurveShortening.riemannVector B.family t (c.lift x t) (c.velocity (Icc s u) x t) (c.X x t) (V x t) +
        DifferentialGeometry.Geometry.Flow.CurveShortening.connectionVariation B.family (Icc s u) t (c.lift x t) (c.X x t) (V x t)) := by
    rw [sub_eq_iff_eq_add] at hpc
    rw [hpc]
    abel
  have hDsV : c.Ds B.family.metric V =
      (fun y r => (c.speed B.family.metric y r)⁻¹ • c.Dx B.family.metric V y r) := rfl
  rw [hDsV, hleib, hdtinv, hpc']
  have hDxVe : c.Dx B.family.metric V x t =
      c.speed B.family.metric x t • c.Ds B.family.metric V x t := by
    rw [DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.Ds, smul_smul, mul_inv_cancel₀ (ne_of_gt hvpos), one_smul]
  have hDsDt : c.Ds B.family.metric (c.Dt B.family.metric (Icc s u) V) x t =
      (c.speed B.family.metric x t)⁻¹ •
        c.Dx B.family.metric (c.Dt B.family.metric (Icc s u) V) x t := rfl
  rw [hDxVe, hDsDt, smul_add, smul_add, smul_smul]
  dsimp only []
  have hqv : (c.q B.family x t * (c.speed B.family.metric x t)⁻¹) *
      c.speed B.family.metric x t = c.q B.family x t := by
    rw [mul_assoc, inv_mul_cancel₀ (ne_of_gt hvpos), mul_one]
  simp only [DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.Ds]
  rw [hqv]
  module

theorem _root_.DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.Dt_curvatureVector
    (B : RicciBackground (I := I) (M := M) D a b)
    (hsu : s < u) (hwindow : Icc s u ⊆ Icc a b)
    (c : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M) (hc : c.IsSolutionOn B.family.metric (Icc s u))
    (x t : ℝ) (ht : t ∈ Icc s u) :
    c.Dt B.family.metric (Icc s u) (c.curvatureVector B.family.metric) x t =
      c.Ds B.family.metric (c.Ds B.family.metric (c.curvatureVector B.family.metric)) x t +
      c.ds B.family.metric (c.q B.family) x t • c.unitTangent B.family.metric x t +
      (2 * c.q B.family x t) • c.curvatureVector B.family.metric x t +
      DifferentialGeometry.Geometry.Flow.CurveShortening.riemannVector B.family t (c.lift x t) (c.curvatureVector B.family.metric x t)
        (c.unitTangent B.family.metric x t) (c.unitTangent B.family.metric x t) +
      DifferentialGeometry.Geometry.Flow.CurveShortening.connectionVariation B.family (Icc a b) t (c.lift x t)
        (c.unitTangent B.family.metric x t) (c.unitTangent B.family.metric x t) := by
  have hvpos : 0 < c.speed B.family.metric x t := c.speed_pos B.family.metric hc.immersed x t ht
  have hX : c.X x t = c.speed B.family.metric x t • c.unitTangent B.family.metric x t := by
    rw [DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.unitTangent, smul_smul, mul_inv_cancel₀ hvpos.ne', one_smul]
  have hu_sm : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.Field.SmoothOn (I := I) (c.unitTangent B.family.metric) (Icc s u) :=
    DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.Field.smoothOn_unitTangent B.family.metric B.smooth
      (fun r hr => B.regular (hwindow hr)) c hc.smooth hc.immersed
  have hu_slice := DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.unitTangent_contMDiff B.family.metric c (Icc s u) hc.smooth
    hc.immersed t ht
  have hq_diff : DifferentiableAt ℝ (fun y : ℝ => c.q B.family y t) x :=
    DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.differentiableAt_q_slice B c hc x t ht
  have hDsκ_slice := DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.Ds_curvatureVector_slice_contMDiff B.family.metric B.smooth
    (fun r hr => B.regular (hwindow hr)) (uniqueDiffOn_Icc hsu) c hc.smooth hc.immersed t ht
  have hDsκ_rep : DifferentiableAt ℝ (chartRepAt (I := I) (fun y : ℝ => c.lift y t)
      (fun y : ℝ => c.Ds B.family.metric (c.curvatureVector B.family.metric) y t) x) x :=
    ParallelTransport.Derivative.chartRep_diff (I := I) (fun y : ℝ => c.lift y t)
      (fun y : ℝ => c.Ds B.family.metric (c.curvatureVector B.family.metric) y t) hDsκ_slice x
  have hu_rep : DifferentiableAt ℝ (chartRepAt (I := I) (fun y : ℝ => c.lift y t)
      (fun y : ℝ => c.unitTangent B.family.metric y t) x) x :=
    ParallelTransport.Derivative.chartRep_diff (I := I) (fun y : ℝ => c.lift y t)
      (fun y : ℝ => c.unitTangent B.family.metric y t) hu_slice x
  have hqu_rep : DifferentiableAt ℝ (chartRepAt (I := I) (fun y : ℝ => c.lift y t)
      (fun y : ℝ => c.q B.family y t • c.unitTangent B.family.metric y t) x) x := by
    rw [ParallelTransport.Derivative.chartRepAt_smulFun]
    exact hq_diff.smul hu_rep
  have hcomm := DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.Dt_Ds_commutator B hsu hwindow c hc
    (c.unitTangent B.family.metric) hu_sm x t ht
  have hDxDt : c.Dx B.family.metric
      (c.Dt B.family.metric (Icc s u) (c.unitTangent B.family.metric)) x t =
      c.Dx B.family.metric (fun y r =>
        c.Ds B.family.metric (c.curvatureVector B.family.metric) y r +
        c.q B.family y r • c.unitTangent B.family.metric y r) x t := by
    simp only [DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.Dx]
    exact DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.covDerivAlong_congr_curve (I := I) (B.family.metric t) (γ := fun y : ℝ => c.lift y t)
      (γ' := fun y : ℝ => c.lift y t)
      (V := fun y : ℝ => c.Dt B.family.metric (Icc s u) (c.unitTangent B.family.metric) y t)
      (V' := fun y : ℝ => c.Ds B.family.metric (c.curvatureVector B.family.metric) y t +
        c.q B.family y t • c.unitTangent B.family.metric y t)
      Filter.EventuallyEq.rfl (Filter.Eventually.of_forall (fun y =>
        (rfs_csf_speed B hsu hwindow c hc y t ht).2))
  have hDsDt : c.Ds B.family.metric
      (c.Dt B.family.metric (Icc s u) (c.unitTangent B.family.metric)) x t =
      c.Ds B.family.metric (fun y r =>
        c.Ds B.family.metric (c.curvatureVector B.family.metric) y r +
        c.q B.family y r • c.unitTangent B.family.metric y r) x t := by
    exact congrArg (fun v => (c.speed B.family.metric x t)⁻¹ • v) hDxDt
  have hsplit : c.Ds B.family.metric (fun y r =>
        c.Ds B.family.metric (c.curvatureVector B.family.metric) y r +
        c.q B.family y r • c.unitTangent B.family.metric y r) x t =
      c.Ds B.family.metric (c.Ds B.family.metric (c.curvatureVector B.family.metric)) x t +
      c.Ds B.family.metric (fun y r => c.q B.family y r • c.unitTangent B.family.metric y r) x t :=
    DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.Ds_add B.family.metric c (c.Ds B.family.metric (c.curvatureVector B.family.metric))
      (fun y r => c.q B.family y r • c.unitTangent B.family.metric y r) x t hDsκ_rep hqu_rep
  have hleib2 : c.Ds B.family.metric
      (fun y r => c.q B.family y r • c.unitTangent B.family.metric y r) x t =
      (c.ds B.family.metric (fun y r => c.q B.family y r) x t) •
          c.unitTangent B.family.metric x t +
        c.q B.family x t • c.Ds B.family.metric (c.unitTangent B.family.metric) x t :=
    DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.Ds_smulFun B.family.metric c (c.unitTangent B.family.metric)
      (fun y r => c.q B.family y r) x t hq_diff hu_rep
  have hR : DifferentialGeometry.Geometry.Flow.CurveShortening.riemannVector B.family t (c.lift x t) (c.velocity (Icc s u) x t) (c.X x t)
      (c.unitTangent B.family.metric x t) =
      c.speed B.family.metric x t • DifferentialGeometry.Geometry.Flow.CurveShortening.riemannVector B.family t (c.lift x t)
        (c.curvatureVector B.family.metric x t) (c.unitTangent B.family.metric x t)
        (c.unitTangent B.family.metric x t) := by
    rw [hc.equation x t ht, hX, DifferentialGeometry.Geometry.Flow.CurveShortening.riemannVector_eq_riemannOp, DifferentialGeometry.Geometry.Flow.CurveShortening.riemannVector_eq_riemannOp,
      map_smul, smul_apply]
  have hCV : DifferentialGeometry.Geometry.Flow.CurveShortening.connectionVariation B.family (Icc s u) t (c.lift x t) (c.X x t)
      (c.unitTangent B.family.metric x t) =
      c.speed B.family.metric x t • DifferentialGeometry.Geometry.Flow.CurveShortening.connectionVariation B.family (Icc a b) t (c.lift x t)
        (c.unitTangent B.family.metric x t) (c.unitTangent B.family.metric x t) := by
    rw [connectionVariation_congr_set B hsu hwindow t ht, hX,
      (connectionVariation_tensor B t (hwindow ht) (c.lift x t)).2.2]
  refine hcomm.trans ?_
  rw [hDsDt, hsplit, hleib2, hR, hCV, ← smul_add, smul_smul,
    inv_mul_cancel₀ hvpos.ne', one_smul]
  change c.Ds B.family.metric (c.Ds B.family.metric (c.curvatureVector B.family.metric)) x t +
    (c.ds B.family.metric (c.q B.family) x t • c.unitTangent B.family.metric x t +
      c.q B.family x t • c.curvatureVector B.family.metric x t) +
    c.q B.family x t • c.curvatureVector B.family.metric x t + _ = _
  simp only [two_mul, add_smul, add_assoc]

theorem _root_.DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.Dt_curvatureVector_inner
    (B : RicciBackground (I := I) (M := M) D a b)
    (hsu : s < u) (hwindow : Icc s u ⊆ Icc a b)
    (c : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M) (hc : c.IsSolutionOn B.family.metric (Icc s u))
    (x t : ℝ) (ht : t ∈ Icc s u) :
    (B.family.metric t).inner (c.lift x t)
        (c.Dt B.family.metric (Icc s u) (c.curvatureVector B.family.metric) x t)
        (c.curvatureVector B.family.metric x t) =
      (B.family.metric t).inner (c.lift x t)
          (c.Ds B.family.metric (c.Ds B.family.metric (c.curvatureVector B.family.metric)) x t)
          (c.curvatureVector B.family.metric x t) +
        2 * c.curvatureSq B.family.metric x t ^ 2 +
        2 * c.curvatureSq B.family.metric x t * c.ricciTangent B.family x t +
        (B.family.metric t).inner (c.lift x t)
          (DifferentialGeometry.Geometry.Flow.CurveShortening.riemannVector B.family t (c.lift x t) (c.curvatureVector B.family.metric x t)
            (c.unitTangent B.family.metric x t) (c.unitTangent B.family.metric x t))
          (c.curvatureVector B.family.metric x t) -
        2 * DifferentialGeometry.Geometry.Flow.CurveShortening.nablaRicci B.family t (c.lift x t) (c.unitTangent B.family.metric x t)
          (c.unitTangent B.family.metric x t) (c.curvatureVector B.family.metric x t) +
        DifferentialGeometry.Geometry.Flow.CurveShortening.nablaRicci B.family t (c.lift x t) (c.curvatureVector B.family.metric x t)
          (c.unitTangent B.family.metric x t) (c.unitTangent B.family.metric x t) := by
  have hgeom := DifferentialGeometry.Geometry.Flow.CurveShortening.tangent_curvature_geometry B.family.metric c (Icc s u) hc.smooth hc.immersed x t ht
  have horth : (B.family.metric t).inner (c.lift x t) (c.unitTangent B.family.metric x t)
      (c.curvatureVector B.family.metric x t) = 0 := by
    rw [(B.family.metric t).symm]
    exact hgeom.2.1
  have hnorm : (B.family.metric t).inner (c.lift x t) (c.curvatureVector B.family.metric x t)
      (c.curvatureVector B.family.metric x t) = c.curvatureSq B.family.metric x t := rfl
  rw [c.Dt_curvatureVector B hsu hwindow hc x t ht]
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
  rw [horth, hnorm, rfs_csf_connection B t (hwindow ht)]
  dsimp only [DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.q]
  ring

theorem rfs_csf_curvature (B : RicciBackground (I := I) (M := M) D a b)
    (hsu : s < u) (hwindow : Icc s u ⊆ Icc a b)
    (c : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M) (hc : c.IsSolutionOn B.family.metric (Icc s u))
    (x t : ℝ) (ht : t ∈ Icc s u) :
    derivWithin (c.curvatureSq B.family.metric x) (Icc s u) t =
      c.ds B.family.metric (c.ds B.family.metric (c.curvatureSq B.family.metric)) x t -
      2 * c.normSq B.family.metric (c.normalCurvatureDerivative B.family.metric) x t +
      2 * c.curvatureSq B.family.metric x t ^ 2 +
      4 * c.curvatureSq B.family.metric x t * c.ricciTangent B.family x t -
      2 * B.family.ricciAt t (c.lift x t)
        (vec2 (c.curvatureVector B.family.metric x t) (c.curvatureVector B.family.metric x t)) +
      2 * (B.family.metric t).inner (c.lift x t)
        (DifferentialGeometry.Geometry.Flow.CurveShortening.riemannVector B.family t (c.lift x t) (c.curvatureVector B.family.metric x t)
          (c.unitTangent B.family.metric x t) (c.unitTangent B.family.metric x t))
        (c.curvatureVector B.family.metric x t) -
      4 * DifferentialGeometry.Geometry.Flow.CurveShortening.nablaRicci B.family t (c.lift x t) (c.unitTangent B.family.metric x t)
        (c.unitTangent B.family.metric x t) (c.curvatureVector B.family.metric x t) +
      2 * DifferentialGeometry.Geometry.Flow.CurveShortening.nablaRicci B.family t (c.lift x t) (c.curvatureVector B.family.metric x t)
        (c.unitTangent B.family.metric x t) (c.unitTangent B.family.metric x t) := by
  have hcurv := DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.derivWithin_curvatureSq B hsu hwindow c hc x t ht
  have hC := DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.Dt_curvatureVector_inner B hsu hwindow c hc x t ht
  have hB := DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.ds_ds_curvatureSq_sub_normSq_normalCurvatureDerivative
    B.family.metric B.smooth (fun r hr => B.regular (hwindow hr)) (uniqueDiffOn_Icc hsu)
    c hc.smooth hc.immersed x t ht
  rw [hcurv, hB]
  linarith [hC]

omit [SigmaCompactSpace M] hBoundary in
theorem unit_le (B : RicciBackground (I := I) (M := M) D a b)
    (t : ℝ) (ht : t ∈ Icc a b) {p : M} (X T : TangentSpace I p)
    (hTT : (B.family.metric t).inner p T T = 1) :
    (B.family.rm04At t p) (vec4 X T T X) ≤
      B.B₁ * (B.family.metric t).inner p X X := by
  have h1 := abs_apply_le_sqrt_normSq_mul_prod (B.family.metric t) p 4 (B.family.rm04At t p) (vec4 X T T X)
  have hprod : (∏ a : Fin 4, Real.sqrt ((B.family.metric t).inner p ((vec4 X T T X) a)
      ((vec4 X T T X) a))) = (B.family.metric t).inner p X X := by
    rw [Fin.prod_univ_four]
    simp only [vec4, Fin.isValue, ↓reduceIte, one_ne_zero, hTT, Real.sqrt_one, mul_one, Fin.reduceEq]
    exact Real.mul_self_sqrt (DifferentialGeometry.metric_inner_self_nonneg (B.family.metric t) p X)
  rw [hprod] at h1
  have hnorm : Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (B.family.metric t) p 4 (B.family.rm04At t p)) ≤ B.B₁ :=
    Real.sqrt_le_iff.mpr ⟨B.B₁_nonneg, B.riemann_bound t ht p⟩
  exact (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_right hnorm
    (DifferentialGeometry.metric_inner_self_nonneg (B.family.metric t) p X)))

omit [SigmaCompactSpace M] hBoundary in
theorem ricci_unit_le (B : RicciBackground (I := I) (M := M) D a b)
    (t : ℝ) (ht : t ∈ Icc a b) {p : M} (T : TangentSpace I p)
    (hTT : (B.family.metric t).inner p T T = 1) :
    B.family.ricciAt t p (vec2 T T) ≤ B.B₀ := by
  have h1 := abs_apply_le_sqrt_normSq_mul_prod (B.family.metric t) p 2 (B.family.ricciAt t p) (vec2 T T)
  have hprod : (∏ a : Fin 2, Real.sqrt ((B.family.metric t).inner p ((vec2 T T) a)
      ((vec2 T T) a))) = 1 := by
    rw [Fin.prod_univ_two]
    simp [vec2, hTT]
  rw [hprod, mul_one] at h1
  have hnorm : Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (B.family.metric t) p 2 (B.family.ricciAt t p)) ≤ B.B₀ :=
    Real.sqrt_le_iff.mpr ⟨B.B₀_nonneg, B.ricci_bound t ht p⟩
  exact (le_abs_self _).trans (h1.trans hnorm)

omit [SigmaCompactSpace M] hBoundary in
theorem ricci_pair_ge (B : RicciBackground (I := I) (M := M) D a b)
    (t : ℝ) (ht : t ∈ Icc a b) {p : M} (X : TangentSpace I p) :
    -(B.B₀ * (B.family.metric t).inner p X X) ≤ B.family.ricciAt t p (vec2 X X) := by
  have h1 := abs_apply_le_sqrt_normSq_mul_prod (B.family.metric t) p 2 (B.family.ricciAt t p) (vec2 X X)
  have hprod : (∏ a : Fin 2, Real.sqrt ((B.family.metric t).inner p ((vec2 X X) a)
      ((vec2 X X) a))) = (B.family.metric t).inner p X X := by
    rw [Fin.prod_univ_two]
    simp only [vec2, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    exact Real.mul_self_sqrt (DifferentialGeometry.metric_inner_self_nonneg (B.family.metric t) p X)
  rw [hprod] at h1
  have hnorm : Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (B.family.metric t) p 2 (B.family.ricciAt t p)) ≤ B.B₀ :=
    Real.sqrt_le_iff.mpr ⟨B.B₀_nonneg, B.ricci_bound t ht p⟩
  exact (abs_le.mp (h1.trans (mul_le_mul_of_nonneg_right hnorm
    (DifferentialGeometry.metric_inner_self_nonneg (B.family.metric t) p X)))).1

omit [SigmaCompactSpace M] hBoundary in
theorem nablaRicci_unit_le (B : RicciBackground (I := I) (M := M) D a b)
    (t : ℝ) (ht : t ∈ Icc a b) {p : M} (T X : TangentSpace I p)
    (hTT : (B.family.metric t).inner p T T = 1) :
    |DifferentialGeometry.Geometry.Flow.CurveShortening.nablaRicci B.family t p T T X| ≤ B.B₂ * Real.sqrt ((B.family.metric t).inner p X X) := by
  rw [DifferentialGeometry.Geometry.Flow.CurveShortening.nablaRicci_vec3 B.family t p T T X]
  have h1 := abs_apply_le_sqrt_normSq_mul_prod (B.family.metric t) p 3
    (TensorNabla.Iterated.totalNabla0SFun 2 (B.family.connection t) (B.family.ricci t) p) (vec3 T T X)
  have hprod : (∏ a : Fin 3, Real.sqrt
      ((B.family.metric t).inner p ((vec3 T T X) a) ((vec3 T T X) a)))
      = Real.sqrt ((B.family.metric t).inner p X X) := by
    rw [Fin.prod_univ_three]
    simp [vec3, hTT]
  rw [hprod] at h1
  have hnorm : Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (B.family.metric t) p 3
      (TensorNabla.Iterated.totalNabla0SFun 2 (B.family.connection t) (B.family.ricci t) p)) ≤ B.B₂ :=
    Real.sqrt_le_iff.mpr ⟨B.B₂_nonneg, B.nablaRicci_bound t ht p⟩
  exact h1.trans (mul_le_mul_of_nonneg_right hnorm (Real.sqrt_nonneg _))

omit [SigmaCompactSpace M] hBoundary in
theorem nablaRicci_unit_right_le (B : RicciBackground (I := I) (M := M) D a b)
    (t : ℝ) (ht : t ∈ Icc a b) {p : M} (T X : TangentSpace I p)
    (hTT : (B.family.metric t).inner p T T = 1) :
    |DifferentialGeometry.Geometry.Flow.CurveShortening.nablaRicci B.family t p X T T| ≤ B.B₂ * Real.sqrt ((B.family.metric t).inner p X X) := by
  rw [DifferentialGeometry.Geometry.Flow.CurveShortening.nablaRicci_vec3 B.family t p X T T]
  have h1 := abs_apply_le_sqrt_normSq_mul_prod (B.family.metric t) p 3
    (TensorNabla.Iterated.totalNabla0SFun 2 (B.family.connection t) (B.family.ricci t) p) (vec3 X T T)
  have hprod : (∏ a : Fin 3, Real.sqrt
      ((B.family.metric t).inner p ((vec3 X T T) a) ((vec3 X T T) a)))
      = Real.sqrt ((B.family.metric t).inner p X X) := by
    rw [Fin.prod_univ_three]
    simp [vec3, hTT]
  rw [hprod] at h1
  have hnorm : Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (B.family.metric t) p 3
      (TensorNabla.Iterated.totalNabla0SFun 2 (B.family.connection t) (B.family.ricci t) p)) ≤ B.B₂ :=
    Real.sqrt_le_iff.mpr ⟨B.B₂_nonneg, B.nablaRicci_bound t ht p⟩
  exact h1.trans (mul_le_mul_of_nonneg_right hnorm (Real.sqrt_nonneg _))

private theorem q_lower_bound
    (B : RicciBackground (I := I) (M := M) D a b)
    (hwindow : Icc s u ⊆ Icc a b)
    (c : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M) (hc : c.IsSolutionOn B.family.metric (Icc s u))
    (x τ : ℝ) (hτ : τ ∈ Icc s u) :
    -B.B₀ ≤ c.q B.family x τ := by
  have htt : (B.family.metric τ).inner (c.lift x τ) (c.unitTangent B.family.metric x τ)
      (c.unitTangent B.family.metric x τ) = 1 :=
    (DifferentialGeometry.Geometry.Flow.CurveShortening.tangent_curvature_geometry B.family.metric c (Icc s u) hc.smooth hc.immersed x τ hτ).1
  have h1 : -B.B₀ ≤ c.ricciTangent B.family x τ := by
    have h := ricci_pair_ge B τ (hwindow hτ) (c.unitTangent B.family.metric x τ)
    rw [htt, mul_one] at h
    exact h
  have h2 : 0 ≤ c.curvatureSq B.family.metric x τ := by
    rw [← DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.curvature_sq c B.family.metric x τ]
    exact sq_nonneg _
  have hq : c.q B.family x τ =
      c.curvatureSq B.family.metric x τ + c.ricciTangent B.family x τ := rfl
  rw [hq]
  linarith

private theorem q_upper_bound
    (B : RicciBackground (I := I) (M := M) D a b)
    (hwindow : Icc s u ⊆ Icc a b)
    (c : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M) (hc : c.IsSolutionOn B.family.metric (Icc s u))
    (K : ℝ)
    (hcurv : ∀ x t, t ∈ Icc s u → c.curvature B.family.metric x t ≤ K)
    (x τ : ℝ) (hτ : τ ∈ Icc s u) :
    c.q B.family x τ ≤ K ^ 2 + B.B₀ := by
  have htt : (B.family.metric τ).inner (c.lift x τ) (c.unitTangent B.family.metric x τ)
      (c.unitTangent B.family.metric x τ) = 1 :=
    (DifferentialGeometry.Geometry.Flow.CurveShortening.tangent_curvature_geometry B.family.metric c (Icc s u) hc.smooth hc.immersed x τ hτ).1
  have h1 : c.ricciTangent B.family x τ ≤ B.B₀ :=
    ricci_unit_le B τ (hwindow hτ) (c.unitTangent B.family.metric x τ) htt
  have h2 : c.curvatureSq B.family.metric x τ ≤ K ^ 2 := by
    rw [← DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.curvature_sq c B.family.metric x τ]
    exact pow_le_pow_left₀ (c.curvature_nonneg B.family.metric x τ) (hcurv x τ hτ) 2
  have hq : c.q B.family x τ =
      c.curvatureSq B.family.metric x τ + c.ricciTangent B.family x τ := rfl
  rw [hq]
  linarith

omit [SigmaCompactSpace M] hBoundary in
theorem _root_.DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.speedEvolution_of_pairingEvolution
    (B : RicciBackground (I := I) (M := M) D a b)
    (c : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M) (hi : c.ImmersedOn (I := I) (Icc s u))
    (hpair : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.PairingEvolution (I := I) (D := D) (a := a) (b := b) (s := s) (u := u) B c) :
    DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.SpeedEvolution (I := I) (D := D) (a := a) (b := b) (s := s) (u := u) B c := by
  intro x t ht
  have hsq : HasDerivWithinAt (fun r => c.speed B.family.metric x r ^ 2)
      (-2 * c.speed B.family.metric x t ^ 2 * c.q B.family x t) (Icc s u) t := by
    convert hpair x t ht using 1
    · funext r
      exact (normSq_velocity_eq_speed_sq c B.family.metric x r).symm
    · rw [normSq_velocity_eq_speed_sq]
  have h := hsq.sqrt (pow_ne_zero 2 (ne_of_gt (c.speed_pos B.family.metric hi x t ht)))
  convert h using 1
  · funext r
    exact (Real.sqrt_sq (c.speed_nonneg B.family.metric x r)).symm
  · rw [Real.sqrt_sq (c.speed_nonneg B.family.metric x t)]
    field_simp

theorem speed_exponential_bounds (B : RicciBackground (I := I) (M := M) D a b)
    (hsu : s < u) (hwindow : Icc s u ⊆ Icc a b)
    (c : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M) (hc : c.IsSolutionOn B.family.metric (Icc s u))
    (K : ℝ)
    (hcurv : ∀ x t, t ∈ Icc s u → c.curvature B.family.metric x t ≤ K)
    (x t : ℝ) (ht : t ∈ Icc s u) :
    c.speed B.family.metric x s * Real.exp (-(K ^ 2 + B.B₀) * (t - s)) ≤
      c.speed B.family.metric x t ∧
    c.speed B.family.metric x t ≤
      c.speed B.family.metric x s * Real.exp (B.B₀ * (t - s)) := by
  have hsp : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.SpeedEvolution (I := I) (D := D) (a := a) (b := b) (s := s) (u := u) B c :=
    DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.speedEvolution_of_pairingEvolution B c hc.immersed
      (DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.pairingEvolution B hsu hwindow c hc)
  have hsub : Icc s t ⊆ Icc s u := Icc_subset_Icc le_rfl ht.2
  exact DifferentialGeometry.Analysis.ODE.exp_bounds_of_hasDerivWithinAt_neg_mul
    (v := fun τ => c.speed B.family.metric x τ)
    (q := fun τ => c.q B.family x τ)
    (s := s) (u := t) (A := K ^ 2 + B.B₀) (B := B.B₀) ht.1
    (fun τ hτ => c.speed_pos B.family.metric hc.immersed x τ (hsub hτ))
    (fun τ hτ => (hsp x τ (hsub hτ)).mono hsub)
    (fun τ hτ => q_upper_bound B hwindow c hc K hcurv x τ (hsub hτ))
    (fun τ hτ => q_lower_bound B hwindow c hc x τ (hsub hτ))

theorem curvature_evolution_le_of_rfs_csf_curvature
    (B : RicciBackground (I := I) (M := M) D a b)
    (hsu : s < u) (hwindow : Icc s u ⊆ Icc a b)
    (c : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M) (hc : c.IsSolutionOn B.family.metric (Icc s u))
    (x t : ℝ) (ht : t ∈ Icc s u) :
    derivWithin (c.curvatureSq B.family.metric x) (Icc s u) t ≤
      c.ds B.family.metric (c.ds B.family.metric (c.curvatureSq B.family.metric)) x t -
      2 * c.normSq B.family.metric (c.normalCurvatureDerivative B.family.metric) x t +
      2 * c.curvatureSq B.family.metric x t ^ 2 +
      2 * B.C * (c.curvatureSq B.family.metric x t + c.curvature B.family.metric x t) := by
  have hmain := rfs_csf_curvature B hsu hwindow c hc x t ht
  have htt : (B.family.metric t).inner (c.lift x t)
      (c.unitTangent B.family.metric x t) (c.unitTangent B.family.metric x t) = 1 :=
    (DifferentialGeometry.Geometry.Flow.CurveShortening.tangent_curvature_geometry B.family.metric c (Icc s u) hc.smooth hc.immersed x t ht).1
  have hk2 : 0 ≤ c.curvatureSq B.family.metric x t :=
    c.normSq_nonneg B.family.metric (c.curvatureVector B.family.metric) x t
  have hk : 0 ≤ c.curvature B.family.metric x t := c.curvature_nonneg B.family.metric x t
  have hRic1 : c.ricciTangent B.family x t ≤ B.B₀ :=
    ricci_unit_le B t (hwindow ht) (c.unitTangent B.family.metric x t) htt
  have hRic2 : -(B.B₀ * c.curvatureSq B.family.metric x t) ≤
      B.family.ricciAt t (c.lift x t)
        (vec2 (c.curvatureVector B.family.metric x t) (c.curvatureVector B.family.metric x t)) :=
    ricci_pair_ge B t (hwindow ht) (c.curvatureVector B.family.metric x t)
  have hRi : (B.family.metric t).inner (c.lift x t)
      (DifferentialGeometry.Geometry.Flow.CurveShortening.riemannVector B.family t (c.lift x t) (c.curvatureVector B.family.metric x t)
        (c.unitTangent B.family.metric x t) (c.unitTangent B.family.metric x t))
      (c.curvatureVector B.family.metric x t) ≤ B.B₁ * c.curvatureSq B.family.metric x t := by
    rw [DifferentialGeometry.Geometry.Flow.CurveShortening.riemann_pair_eq_rm04 B.family t (c.lift x t) (c.curvatureVector B.family.metric x t)
      (c.unitTangent B.family.metric x t)]
    exact unit_le B t (hwindow ht) (c.curvatureVector B.family.metric x t)
      (c.unitTangent B.family.metric x t) htt
  have hN1 : -(B.B₂ * c.curvature B.family.metric x t) ≤
      DifferentialGeometry.Geometry.Flow.CurveShortening.nablaRicci B.family t (c.lift x t) (c.unitTangent B.family.metric x t)
        (c.unitTangent B.family.metric x t) (c.curvatureVector B.family.metric x t) :=
    (abs_le.mp (nablaRicci_unit_le B t (hwindow ht) (c.unitTangent B.family.metric x t)
      (c.curvatureVector B.family.metric x t) htt)).1
  have hN2 : DifferentialGeometry.Geometry.Flow.CurveShortening.nablaRicci B.family t (c.lift x t) (c.curvatureVector B.family.metric x t)
      (c.unitTangent B.family.metric x t) (c.unitTangent B.family.metric x t) ≤
      B.B₂ * c.curvature B.family.metric x t :=
    (abs_le.mp (nablaRicci_unit_right_le B t (hwindow ht) (c.unitTangent B.family.metric x t)
      (c.curvatureVector B.family.metric x t) htt)).2
  have hb1 : 4 * c.curvatureSq B.family.metric x t * c.ricciTangent B.family x t ≤
      4 * B.B₀ * c.curvatureSq B.family.metric x t := by
    have h := mul_le_mul_of_nonneg_left hRic1 (show (0:ℝ) ≤ 4 * c.curvatureSq B.family.metric x t by positivity)
    linarith [h]
  have hb2 : -(2 * B.family.ricciAt t (c.lift x t)
        (vec2 (c.curvatureVector B.family.metric x t) (c.curvatureVector B.family.metric x t))) ≤
      2 * B.B₀ * c.curvatureSq B.family.metric x t := by
    linarith [hRic2]
  have hb3 : 2 * (B.family.metric t).inner (c.lift x t)
      (DifferentialGeometry.Geometry.Flow.CurveShortening.riemannVector B.family t (c.lift x t) (c.curvatureVector B.family.metric x t)
        (c.unitTangent B.family.metric x t) (c.unitTangent B.family.metric x t))
      (c.curvatureVector B.family.metric x t) ≤ 2 * B.B₁ * c.curvatureSq B.family.metric x t := by
    linarith [hRi]
  have hb4 : -(4 * DifferentialGeometry.Geometry.Flow.CurveShortening.nablaRicci B.family t (c.lift x t) (c.unitTangent B.family.metric x t)
        (c.unitTangent B.family.metric x t) (c.curvatureVector B.family.metric x t)) ≤
      4 * B.B₂ * c.curvature B.family.metric x t := by
    linarith [hN1]
  have hb5 : 2 * DifferentialGeometry.Geometry.Flow.CurveShortening.nablaRicci B.family t (c.lift x t) (c.curvatureVector B.family.metric x t)
      (c.unitTangent B.family.metric x t) (c.unitTangent B.family.metric x t) ≤
      2 * B.B₂ * c.curvature B.family.metric x t := by
    linarith [hN2]
  have hbound : 4 * c.curvatureSq B.family.metric x t * c.ricciTangent B.family x t -
      2 * B.family.ricciAt t (c.lift x t)
        (vec2 (c.curvatureVector B.family.metric x t) (c.curvatureVector B.family.metric x t)) +
      2 * (B.family.metric t).inner (c.lift x t)
        (DifferentialGeometry.Geometry.Flow.CurveShortening.riemannVector B.family t (c.lift x t) (c.curvatureVector B.family.metric x t)
          (c.unitTangent B.family.metric x t) (c.unitTangent B.family.metric x t))
        (c.curvatureVector B.family.metric x t) -
      4 * DifferentialGeometry.Geometry.Flow.CurveShortening.nablaRicci B.family t (c.lift x t) (c.unitTangent B.family.metric x t)
        (c.unitTangent B.family.metric x t) (c.curvatureVector B.family.metric x t) +
      2 * DifferentialGeometry.Geometry.Flow.CurveShortening.nablaRicci B.family t (c.lift x t) (c.curvatureVector B.family.metric x t)
        (c.unitTangent B.family.metric x t) (c.unitTangent B.family.metric x t) ≤
      2 * B.C * (c.curvatureSq B.family.metric x t + c.curvature B.family.metric x t) := by
    rw [RicciBackground.C]
    nlinarith [hb1, hb2, hb3, hb4, hb5, hk2, hk, B.B₀_nonneg, B.B₁_nonneg, B.B₂_nonneg]
  rw [hmain]
  linarith [hbound]

theorem curvature_evolution_le_of_curvatureSq_le
    (B : RicciBackground (I := I) (M := M) D a b)
    (hsu : s < u) (hwindow : Icc s u ⊆ Icc a b)
    (c : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M) (hc : c.IsSolutionOn B.family.metric (Icc s u))
    (x t : ℝ) (ht : t ∈ Icc s u) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hcurv : c.curvatureSq B.family.metric x t ≤ Λ) :
    derivWithin (c.curvatureSq B.family.metric x) (Icc s u) t -
      c.ds B.family.metric (c.ds B.family.metric (c.curvatureSq B.family.metric)) x t ≤
        -2 * c.normSq B.family.metric (c.Ds B.family.metric (c.curvatureVector B.family.metric)) x t +
          (4 + 4 * B.C) * Λ ^ 2 := by
  have hΛnn : 0 ≤ Λ := zero_le_one.trans hΛ
  have hΛsq : Λ ≤ Λ ^ 2 := by nlinarith
  have hC : 0 ≤ B.C := by
    dsimp only [RicciBackground.C]
    linarith [B.B₀_nonneg, B.B₁_nonneg, B.B₂_nonneg]
  have hk0 : 0 ≤ c.curvatureSq B.family.metric x t :=
    c.normSq_nonneg B.family.metric (c.curvatureVector B.family.metric) x t
  have hk : c.curvature B.family.metric x t ≤ Λ :=
    (Real.sqrt_le_left hΛnn).mpr (hcurv.trans hΛsq)
  have hsquare := (sq_le_sq₀ hk0 hΛnn).mpr hcurv
  have hsum : c.curvatureSq B.family.metric x t + c.curvature B.family.metric x t ≤ 2 * Λ ^ 2 := by
    linarith
  have hamb := mul_le_mul_of_nonneg_left hsum (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC)
  have hh := curvature_evolution_le_of_rfs_csf_curvature B hsu hwindow c hc x t ht
  rw [c.normSq_normalCurvatureDerivative B.family.metric (Icc s u) hc.smooth hc.immersed x t ht] at hh
  nlinarith

theorem rfs_csf_regularized_curvature (B : RicciBackground (I := I) (M := M) D a b)
    (hsu : s < u) (hwindow : Icc s u ⊆ Icc a b)
    (c : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M) (hc : c.IsSolutionOn B.family.metric (Icc s u))
    (ε : ℝ) (hε : 0 < ε) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => c.regularizedCurvature B.family.metric ε p.1 p.2)
      (univ ×ˢ Icc s u) ∧
    (∀ x t, t ∈ Icc s u →
      0 ≤ c.regularizedCurvature B.family.metric ε x t - c.curvature B.family.metric x t ∧
      c.regularizedCurvature B.family.metric ε x t - c.curvature B.family.metric x t ≤ ε) ∧
    (∀ x t, t ∈ Icc s u →
      derivWithin (c.regularizedCurvature B.family.metric ε x) (Icc s u) t ≤
        c.ds B.family.metric (c.ds B.family.metric (c.regularizedCurvature B.family.metric ε)) x t +
        c.curvatureSq B.family.metric x t * c.regularizedCurvature B.family.metric ε x t +
        B.C * (c.regularizedCurvature B.family.metric ε x t + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · have hcs := DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.Field.smoothOn_curvatureSq B.family.metric B.smooth
      (fun r hr => B.regular (hwindow hr)) (uniqueDiffOn_Icc hsu) c hc.smooth hc.immersed
    have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ =>
        c.curvatureSq B.family.metric p.1 p.2 + ε ^ 2) (univ ×ˢ Icc s u) :=
      hcs.add contDiffOn_const
    refine h1.sqrt ?_
    intro p hp
    exact ne_of_gt (by
      have h0 : 0 ≤ c.curvatureSq B.family.metric p.1 p.2 :=
        c.normSq_nonneg B.family.metric (c.curvatureVector B.family.metric) p.1 p.2
      have h2 : 0 < ε ^ 2 := sq_pos_of_pos hε
      linarith)
  · intro x t ht
    exact c.regularizedCurvature_error B.family.metric ε hε.le x t
  · intro x t ht
    have hdiff : DifferentiableWithinAt ℝ (fun r : ℝ => c.curvatureSq B.family.metric x r)
        (Icc s u) t := by
      have hcs := DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.Field.smoothOn_curvatureSq B.family.metric B.smooth
        (fun r hr => B.regular (hwindow hr)) (uniqueDiffOn_Icc hsu) c hc.smooth hc.immersed
      have hz : ContDiffWithinAt ℝ ∞ (fun r : ℝ => (x, r)) (Icc s u) t :=
        contDiffWithinAt_const.prodMk contDiffWithinAt_id
      exact ((hcs.contDiffWithinAt ⟨mem_univ x, ht⟩).comp t hz
        (fun r hr => ⟨mem_univ x, hr⟩)).differentiableWithinAt (by norm_num)
    have hCnn : 0 ≤ B.C := by
      rw [RicciBackground.C]
      linarith [B.B₀_nonneg, B.B₁_nonneg, B.B₂_nonneg]
    exact DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.derivWithin_curvatureSq_le_regularized B.family.metric c s u hsu hc.smooth
      hc.immersed ε B.C hε hCnn x t ht hdiff.hasDerivWithinAt
      (curvature_evolution_le_of_rfs_csf_curvature B hsu hwindow c hc x t ht)

theorem weighted_regularized_curvature_density_evolution_le
    (B : RicciBackground (I := I) (M := M) D a b)
    (hsu : s < u) (hwindow : Icc s u ⊆ Icc a b)
    (c : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M) (hc : c.IsSolutionOn B.family.metric (Icc s u))
    (ε : ℝ) (hε : 0 < ε) (x t : ℝ) (ht : t ∈ Icc s u)
    {φ : ℝ → ℝ} {φt : ℝ} (hφ : HasDerivWithinAt φ φt (Icc s u) t) (hφn : 0 ≤ φ t) :
    derivWithin (fun τ => φ τ * c.regularizedCurvature B.family.metric ε x τ *
        c.speed B.family.metric x τ) (Icc s u) t ≤
      φt * c.regularizedCurvature B.family.metric ε x t * c.speed B.family.metric x t +
      φ t * c.ds B.family.metric (c.ds B.family.metric
        (c.regularizedCurvature B.family.metric ε)) x t * c.speed B.family.metric x t +
      (B.C + B.B₀) * φ t * c.regularizedCurvature B.family.metric ε x t *
        c.speed B.family.metric x t + B.C * φ t * c.speed B.family.metric x t := by
  have hreg := rfs_csf_regularized_curvature B hsu hwindow c hc ε hε
  have hRt : HasDerivWithinAt (fun τ => c.regularizedCurvature B.family.metric ε x τ)
      (derivWithin (fun τ => c.regularizedCurvature B.family.metric ε x τ) (Icc s u) t)
      (Icc s u) t := by
    have harg : ContDiffWithinAt ℝ ∞ (fun τ : ℝ => (x, τ)) (Icc s u) t :=
      contDiffWithinAt_const.prodMk contDiffWithinAt_id
    exact ((hreg.1.contDiffWithinAt ⟨mem_univ x, ht⟩).comp t harg
      (fun τ hτ => ⟨mem_univ x, hτ⟩)).differentiableWithinAt (by norm_num) |>.hasDerivWithinAt
  have hvt := DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.speedEvolution_of_pairingEvolution B c hc.immersed
    (DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.pairingEvolution B hsu hwindow c hc) x t ht
  have hd := ((hφ.mul hRt).mul hvt).derivWithin ((uniqueDiffOn_Icc hsu) t ht)
  change derivWithin (fun τ => φ τ * c.regularizedCurvature B.family.metric ε x τ *
    c.speed B.family.metric x τ) (Icc s u) t = _ at hd
  rw [hd]
  have hunit := (DifferentialGeometry.Geometry.Flow.CurveShortening.tangent_curvature_geometry B.family.metric c (Icc s u)
    hc.smooth hc.immersed x t ht).1
  have hric := ricci_pair_ge B t (hwindow ht) (c.unitTangent B.family.metric x t)
  rw [hunit, mul_one] at hric
  have hric' : -B.B₀ ≤ c.ricciTangent B.family x t := by
    simpa only [DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.ricciTangent] using hric
  have hRnn : 0 ≤ c.regularizedCurvature B.family.metric ε x t :=
    (c.curvature_nonneg B.family.metric x t).trans (sub_nonneg.mp (hreg.2.1 x t ht).1)
  have hvn := c.speed_nonneg B.family.metric x t
  have hevol := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hreg.2.2 x t ht) hφn) hvn
  have hricbound := mul_le_mul_of_nonneg_left hric'
    (mul_nonneg (mul_nonneg hφn hRnn) hvn)
  dsimp only [DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.q, Pi.mul_apply]
  nlinarith only [hevol, hricbound]

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening
