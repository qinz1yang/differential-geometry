module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import DifferentialGeometry.Geometry.Comparison.Variation.Field.ChartConstruction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Variation.First
public import Mathlib.Geometry.Manifold.Sheaf.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

section normedSpaceCompatibility

attribute [-instance] InnerProductSpace.toNormedSpace

open _root_.Bundle
open scoped _root_.Manifold ContDiff _root_.Topology

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Comparison.Variation.Coordinates

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

def HasLEquationAt
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real) (gamma : Real → M)
    (tau : Real) : Prop :=
  MDifferentiableAt 𝓘(Real, Real) I gamma tau ∧
    DifferentiableAt Real
      (chartRepAt (I := I) gamma
        (fun s : Real => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma s) tau) tau ∧
    ∀ Y : TangentSpace I (gamma tau), lEulerPair S T gamma tau Y = 0

def IsLGeodesic
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) (T : Real) (gamma : Real → M)
    (s : Set Real) : Prop :=
  (∀ tau ∈ s, 0 < tau ∧ T - tau ∈ D.regular) ∧
    ∀ tau ∈ s, HasLEquationAt S T gamma tau

def IsLCritical
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real) (gamma : Real → M)
    (a b : Real) : Prop :=
  ContMDiff 𝓘(Real, Real) I (8 : Nat) gamma ∧
    ∀ f : Real → Real → M,
      IsSmoothVariation (I := I) f →
      f 0 = gamma →
      (∀ u, f u a = gamma a) →
      (∀ u, f u b = gamma b) →
      HasDerivAt
        (fun u : Real => lLength S T (fun tau : Real => f u tau) a b)
        0 0


omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [SigmaCompactSpace M] in
private theorem isLCritical_of_isLGeodesic
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)} {T : Real} {gamma : Real → M} {a b : Real}
    (hgamma : ContMDiff 𝓘(Real, Real) I (8 : Nat) gamma)
    (hS : IsSolutionOn (I := I) S D)
    (ha : 0 < a) (hab : a < b)
    (hreg : ∀ tau ∈ Set.Icc a b, T - tau ∈ D.regular)
    (hgeo : IsLGeodesic S D T gamma (Set.Ioo a b)) :
    IsLCritical S T gamma a b := by
  refine ⟨hgamma, ?_⟩
  intro f hf hcentral hfixa hfixb
  have hgeo0 : IsLGeodesic S D T (f 0) (Set.Ioo a b) := by
    rw [hcentral]
    exact hgeo
  have hpos : 0 < min a b := lt_min ha (ha.trans hab)
  have ht : ∀ tau ∈ Set.uIcc a b, T - tau ∈ D.regular := by
    intro tau htau
    exact hreg tau (by simpa only [Set.uIcc_of_le hab.le] using htau)
  have hres : (∫ tau in a..b,
      (-2 * Real.sqrt tau) *
        lEulerPair S T (f 0) tau
          (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun u : Real => f u tau) 0)) = 0 := by
    rw [intervalIntegral.integral_congr_Ioo_of_le hab.le (fun tau htau => by
      rw [(hgeo0.2 tau htau).2.2 (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun u : Real => f u tau) 0)])]
    simp
  have hYa : DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun u : Real => f u a) 0 = 0 := by
    have hconst : (fun u : Real => f u a) = fun _ : Real => gamma a := by
      funext u
      exact hfixa u
    rw [hconst]
    simp only [DifferentialGeometry.Geometry.Metric.Defs.lVelocity, mfderiv_const]
    rfl
  have hYb : DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun u : Real => f u b) 0 = 0 := by
    have hconst : (fun u : Real => f u b) = fun _ : Real => gamma b := by
      funext u
      exact hfixb u
    rw [hconst]
    simp only [DifferentialGeometry.Geometry.Metric.Defs.lVelocity, mfderiv_const]
    rfl
  apply (lLength_euler S hS T f hf a b hpos ht).congr_deriv
  rw [hres, hYa, hYb]
  simp

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [SigmaCompactSpace M] in
private theorem isLGeodesic_of_isLCritical
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)}
    {T : Real} {gamma : Real → M} {a b : Real}
    (hcrit : IsLCritical S T gamma a b)
    (hS : IsSolutionOn (I := I) S D)
    (ha : 0 < a) (hab : a < b)
    (ht : ∀ tau ∈ Set.Icc a b, T - tau ∈ D.regular) :
    IsLGeodesic S D T gamma (Set.Ioo a b) := by
  rcases hcrit with ⟨hgamma, hstationary⟩
  have hpos : 0 < min a b := by
    rw [min_eq_left hab.le]
    exact ha
  have htU : ∀ tau ∈ Set.uIcc a b, T - tau ∈ D.regular := by
    simpa only [Set.uIcc_of_le hab.le] using ht
  have hIooU : Set.Ioo a b ⊆ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab.le]
    exact Set.Ioo_subset_Icc_self
  have hfconst : IsSmoothVariation (I := I) (fun _ : Real => gamma) := by
    change ContMDiff
      (𝓘(Real, Real).prod 𝓘(Real, Real)) I (8 : Nat)
      (fun p : Real × Real => gamma p.2)
    exact hgamma.comp contMDiff_snd
  refine ⟨?_, ?_⟩
  · intro tau htau
    exact ⟨ha.trans htau.1, ht tau (Set.Ioo_subset_Icc_self htau)⟩
  · intro tau0 htau0
    have hmd : MDifferentiableAt 𝓘(Real, Real) I gamma tau0 :=
      hgamma.contMDiffAt.mdifferentiableAt (by norm_num)
    have hvel : DifferentiableAt Real
        (chartRepAt (I := I) gamma
          (fun r : Real => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma r) tau0) tau0 := by
      simpa only [DifferentialGeometry.Geometry.Metric.Defs.lVelocity] using
        DifferentialGeometry.Geometry.Comparison.Variation.FirstVariation.velocityField_chartRep_differentiableAt
          (I := I) (fun _ : Real => gamma) hfconst tau0
    refine ⟨hmd, hvel, ?_⟩
    intro Y
    let c : M := gamma tau0
    let e := trivializationAt E (TangentSpace I) c
    let w : E := e.continuousLinearMapAt Real c Y
    have hw : e.symmL Real c w = Y := by
      simpa only [w] using
        e.symmL_continuousLinearMapAt (R := Real)
          (FiberBundle.mem_baseSet_trivializationAt' c) Y
    let U : Set Real := gamma ⁻¹' (chartAt H c).source
    have hUopen : IsOpen U :=
      (chartAt H c).open_source.preimage hgamma.continuous
    have htauU : tau0 ∈ U := by
      change gamma tau0 ∈ (chartAt H c).source
      simpa only [c] using (mem_chart_source H (gamma tau0))
    obtain ⟨beta, hbetasub, hbetac, hbetasm, _hbetarange, hbetaone⟩ :=
      exists_contDiff_tsupport_subset
        (E := Real) (n := (⊤ : ℕ∞)) (x := tau0)
        (hUopen.mem_nhds htauU)
    let V0 : Real → E := fun tau => beta tau • w
    have hV0sm : ContDiff Real (8 : Nat) V0 := by
      change ContDiff Real (8 : Nat) (beta • fun _ : Real => w)
      exact (hbetasm.of_le
        (WithTop.coe_le_coe.mpr (le_top : (8 : ℕ∞) ≤ ⊤))).smul
          contDiff_const
    have hV0c : HasCompactSupport V0 := by
      change HasCompactSupport (beta • fun _ : Real => w)
      exact hbetac.smul_right
    have hV0src : ∀ tau ∈ tsupport V0,
        gamma tau ∈ (chartAt H c).source := by
      intro tau htau
      have htau' : tau ∈ tsupport beta :=
        (tsupport_smul_subset_left beta (fun _ : Real => w)) htau
      exact hbetasub htau'
    obtain ⟨f0, hf0, hf0central, hf0velocity, _hf0fix⟩ :=
      DifferentialGeometry.Geometry.Comparison.Variation.Field.exists_chartVar (I := I) c gamma V0 hgamma hV0sm hV0c hV0src
    have hcenter0 : f0 0 = gamma := funext hf0central
    let F : Real → Real := fun tau =>
      (-2 * Real.sqrt tau) *
        lEulerPair S T gamma tau
          (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun u : Real => f0 u tau) 0)
    have hFcont : ContinuousOn F (Set.Ioo a b) := by
      have hraw :=
        (lEuler_contOn S hS T f0 hf0 a b hpos htU).mono hIooU
      rw [hcenter0] at hraw
      simpa only [F] using hraw
    have hFloc : MeasureTheory.LocallyIntegrableOn F (Set.Ioo a b)
        (MeasureTheory.volume : MeasureTheory.Measure Real) :=
      hFcont.locallyIntegrableOn measurableSet_Ioo
    have htest : ∀ g : Real → Real,
        ContDiff Real ∞ g → HasCompactSupport g →
        tsupport g ⊆ Set.Ioo a b →
        (∫ tau, g tau • F tau ∂MeasureTheory.volume) = 0 := by
      intro g hg hgc hgsub
      let Vg : Real → E := fun tau => g tau • V0 tau
      have hVgsm : ContDiff Real (8 : Nat) Vg := by
        change ContDiff Real (8 : Nat) (g • V0)
        exact (hg.of_le
          (WithTop.coe_le_coe.mpr (le_top : (8 : ℕ∞) ≤ ⊤))).smul
            hV0sm
      have hVgc : HasCompactSupport Vg := by
        change HasCompactSupport (g • V0)
        exact hV0c.smul_left
      have hVgsrc : ∀ tau ∈ tsupport Vg,
          gamma tau ∈ (chartAt H c).source := by
        intro tau htau
        exact hV0src tau ((tsupport_smul_subset_right g V0) htau)
      obtain ⟨fg, hfg, hfgcentral, hfgvel, hfgfix⟩ :=
        DifferentialGeometry.Geometry.Comparison.Variation.Field.exists_chartVar (I := I) c gamma Vg hgamma hVgsm hVgc hVgsrc
      have hcenterg : fg 0 = gamma := funext hfgcentral
      have hfield : ∀ tau,
          DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun u : Real => fg u tau) 0 =
            g tau • DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun u : Real => f0 u tau) 0 := by
        intro tau
        change ((mfderiv 𝓘(Real, Real) I
            (fun u : Real => fg u tau) 0 (1 : Real)) : E) =
          g tau • ((mfderiv 𝓘(Real, Real) I
            (fun u : Real => f0 u tau) 0 (1 : Real)) : E)
        rw [hfgvel tau, hf0velocity tau]
        simp only [Vg, ContinuousLinearMap.map_smul]
        rfl
      have hga : g a = 0 :=
        image_eq_zero_of_notMem_tsupport (fun ha_mem =>
          (lt_irrefl a) (hgsub ha_mem).1)
      have hgb : g b = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hb_mem =>
          (lt_irrefl b) (hgsub hb_mem).2)
      have hfixa : ∀ u, fg u a = gamma a := by
        intro u
        apply hfgfix u a
        simp only [Vg, hga, zero_smul]
      have hfixb : ∀ u, fg u b = gamma b := by
        intro u
        apply hfgfix u b
        simp only [Vg, hgb, zero_smul]
      have hstat := hstationary fg hfg hcenterg hfixa hfixb
      have hYa : DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun u : Real => fg u a) 0 = 0 := by
        have hconst : (fun u : Real => fg u a) = fun _ : Real => gamma a := by
          funext u
          exact hfixa u
        rw [hconst]
        simp only [DifferentialGeometry.Geometry.Metric.Defs.lVelocity, mfderiv_const]
        rfl
      have hYb : DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun u : Real => fg u b) 0 = 0 := by
        have hconst : (fun u : Real => fg u b) = fun _ : Real => gamma b := by
          funext u
          exact hfixb u
        rw [hconst]
        simp only [DifferentialGeometry.Geometry.Metric.Defs.lVelocity, mfderiv_const]
        rfl
      have hvalue :=
        (lLength_euler S hS T fg hfg a b hpos htU).unique hstat
      have hint : (∫ tau in a..b,
          (-2 * Real.sqrt tau) *
            lEulerPair S T (fg 0) tau
              (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun u : Real => fg u tau) 0)) = 0 := by
        rw [hYa, hYb] at hvalue
        simpa using hvalue
      have hpoint : ∀ tau,
          (-2 * Real.sqrt tau) *
              lEulerPair S T (fg 0) tau
                (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun u : Real => fg u tau) 0) =
            g tau * F tau := by
        intro tau
        rw [hcenterg, hfield tau]
        have hlin := lEulerPair_smul (I := I) S T gamma tau (g tau)
          (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun u : Real => f0 u tau) 0 :
            TangentSpace I (gamma tau))
        calc
          (-2 * Real.sqrt tau) *
                lEulerPair S T gamma tau
                  (g tau • DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I)
                    (fun u : Real => f0 u tau) 0) =
              (-2 * Real.sqrt tau) *
                (g tau * lEulerPair S T gamma tau
                  (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun u : Real => f0 u tau) 0)) :=
            congrArg (fun z : Real => (-2 * Real.sqrt tau) * z) hlin
          _ = g tau * F tau := by
            simp only [F]
            ring
      have hinterval : (∫ tau in a..b, g tau * F tau) = 0 := by
        calc
          (∫ tau in a..b, g tau * F tau) =
              ∫ tau in a..b,
                (-2 * Real.sqrt tau) *
                  lEulerPair S T (fg 0) tau
                    (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun u : Real => fg u tau) 0) := by
            apply intervalIntegral.integral_congr
            intro tau _
            exact (hpoint tau).symm
          _ = 0 := hint
      have hsupp : Function.support (fun tau : Real => g tau * F tau) ⊆
          Set.Ioc a b := by
        intro tau htau
        exact Set.Ioo_subset_Ioc_self
          (hgsub (subset_tsupport g (left_ne_zero_of_mul htau)))
      have hwhole : (∫ tau, g tau * F tau ∂MeasureTheory.volume) = 0 := by
        rw [← intervalIntegral.integral_eq_integral_of_support_subset
          (μ := MeasureTheory.volume) hsupp]
        exact hinterval
      simpa only [smul_eq_mul] using hwhole
    have hae : ∀ᵐ tau ∂(MeasureTheory.volume : MeasureTheory.Measure Real),
        tau ∈ Set.Ioo a b → F tau = 0 :=
      isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (f := F) (μ := (MeasureTheory.volume : MeasureTheory.Measure Real))
        hFloc htest
    have hzero : Set.EqOn F (fun _ : Real => 0) (Set.Ioo a b) :=
      MeasureTheory.Measure.eqOn_open_of_ae_eq
        (μ := (MeasureTheory.volume : MeasureTheory.Measure Real))
        ((MeasureTheory.ae_restrict_iff' measurableSet_Ioo).mpr hae)
        isOpen_Ioo hFcont continuousOn_const
    have hfield0 :
        DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun u : Real => f0 u tau0) 0 = Y := by
      rw [hf0central tau0]
      simpa only [DifferentialGeometry.Geometry.Metric.Defs.lVelocity, hf0velocity, V0, hbetaone, one_smul, e, c] using hw
    have hFzero : F tau0 = 0 := hzero htau0
    have hpairzero :
        (-2 * Real.sqrt tau0) * lEulerPair S T gamma tau0 Y = 0 := by
      simpa only [F, hfield0] using hFzero
    have hfactor : -2 * Real.sqrt tau0 ≠ 0 :=
      mul_ne_zero (by norm_num)
        (Real.sqrt_ne_zero'.2 (ha.trans htau0.1))
    exact (mul_eq_zero.mp hpairzero).resolve_left hfactor


omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [SigmaCompactSpace M] in
theorem firstVariation_zero_of_isLGeodesic
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (T : Real) (f : Real → Real → M) (hf : IsSmoothVariation (I := I) f)
    (a b : Real)
    (hgeo : IsLGeodesic S D T (f 0) (Set.uIcc a b))
    (hYa : DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun u : Real => f u a) 0 = 0)
    (hYb : DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun u : Real => f u b) 0 = 0) :
    HasDerivAt
      (fun u : Real => lLength S T (fun tau : Real => f u tau) a b)
      0 0 := by
  have hpos : 0 < min a b :=
    lt_min (hgeo.1 a (by simp)).1 (hgeo.1 b (by simp)).1
  have ht : ∀ tau ∈ Set.uIcc a b, T - tau ∈ D.regular :=
    fun tau htau => (hgeo.1 tau htau).2
  have hres : (∫ tau in a..b,
      (-2 * Real.sqrt tau) *
        lEulerPair S T (f 0) tau
          (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun u : Real => f u tau) 0)) = 0 := by
    rw [intervalIntegral.integral_congr (fun tau htau => by
      rw [(hgeo.2 tau htau).2.2 (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun u : Real => f u tau) 0)])]
    simp
  apply (lLength_euler S hS T f hf a b hpos ht).congr_deriv
  rw [hres, hYa, hYb]
  simp

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [SigmaCompactSpace M] in
theorem isLCritical_of_isLGeodesic_uIcc
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)}
    {T : Real} {gamma : Real → M} {a b : Real}
    (hgeo : IsLGeodesic S D T gamma (Set.uIcc a b))
    (hS : IsSolutionOn (I := I) S D)
    (hgamma : ContMDiff 𝓘(Real, Real) I (8 : Nat) gamma) :
    IsLCritical S T gamma a b := by
  refine ⟨hgamma, ?_⟩
  intro f hf hcentral hfixa hfixb
  have hgeo' : IsLGeodesic S D T (f 0) (Set.uIcc a b) := by
    rw [hcentral]
    exact hgeo
  have hYa : DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun u : Real => f u a) 0 = 0 := by
    have hconst : (fun u : Real => f u a) = fun _ : Real => gamma a := by
      funext u
      exact hfixa u
    rw [hconst]
    simp only [DifferentialGeometry.Geometry.Metric.Defs.lVelocity, mfderiv_const]
    rfl
  have hYb : DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun u : Real => f u b) 0 = 0 := by
    have hconst : (fun u : Real => f u b) = fun _ : Real => gamma b := by
      funext u
      exact hfixb u
    rw [hconst]
    simp only [DifferentialGeometry.Geometry.Metric.Defs.lVelocity, mfderiv_const]
    rfl
  exact firstVariation_zero_of_isLGeodesic S hS T f hf a b hgeo' hYa hYb

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [SigmaCompactSpace M] in
theorem isLCritical_iff_isLGeodesic
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)} {T : Real} {gamma : Real → M} {a b : Real}
    (hgamma : ContMDiff 𝓘(Real, Real) I (8 : Nat) gamma)
    (hS : IsSolutionOn (I := I) S D)
    (ha : 0 < a) (hab : a < b)
    (hreg : ∀ tau ∈ Set.Icc a b, T - tau ∈ D.regular) :
    IsLCritical S T gamma a b ↔ IsLGeodesic S D T gamma (Set.Ioo a b) := by
  constructor
  · intro hcrit
    exact isLGeodesic_of_isLCritical hcrit hS ha hab hreg
  · intro hgeo
    exact isLCritical_of_isLGeodesic hgamma hS ha hab hreg hgeo

end normedSpaceCompatibility

end DifferentialGeometry.RicciFlow.Perelman
