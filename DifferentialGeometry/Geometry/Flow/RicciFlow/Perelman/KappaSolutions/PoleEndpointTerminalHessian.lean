module

public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.SpecificLimits.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineCoefficientConvergence
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.ChartHessianBounds
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Curvature.DifferentiatedBasisIdentityOffCenter
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientHamiltonJacobiEquality
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointReducedLengthEquicontinuity
public import DifferentialGeometry.Geometry.Metric.ChartLipschitz.Joint
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointGradientResidual
public import DifferentialGeometry.Topology.Manifold.ProductDifferentiability
import all Mathlib.Algebra.Algebra.Rat
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Rat
import all Mathlib.Algebra.Notation.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Star
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Algebra.Ring.Rat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Data.Nat.Basic
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.GroupTheory.GroupAction.Ring
import all Mathlib.Order.Filter.AtTopBot.Basic
import all Mathlib.Order.Filter.Prod
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.Instances.Rat
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.NhdsWithin
import all Mathlib.Topology.UniformSpace.Pi

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

section Bilinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

open scoped BigOperators

private theorem bilinear_basis_reconstruction_eval
    {ι : Type*} [Fintype ι] (B : Module.Basis ι ℝ E)
    (M : ι → ι → ℝ) (i j : ι) :
    (∑ p : ι,
      (B.coord p).toContinuousLinearMap.smulRight
        (∑ q : ι, M p q • (B.coord q).toContinuousLinearMap))
      (B i) (B j) = M i j := by
  classical
  simp [sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    Module.Basis.coord_apply, B.repr_self, Finsupp.single_apply,
    mul_ite]

private theorem bilinear_basis_reconstruction
    {ι : Type*} [Fintype ι] (B : Module.Basis ι ℝ E)
    (L : E →L[ℝ] E →L[ℝ] ℝ) :
    L = ∑ i : ι,
      (B.coord i).toContinuousLinearMap.smulRight
        (∑ j : ι, L (B i) (B j) • (B.coord j).toContinuousLinearMap) := by
  apply ContinuousLinearMap.coe_injective
  apply B.ext
  intro i
  apply ContinuousLinearMap.coe_injective
  apply B.ext
  intro j
  exact (bilinear_basis_reconstruction_eval B
    (fun p q => L (B p) (B q)) i j).symm

end Bilinear

open _root_.Bundle Filter _root_.Manifold Set
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Compactness.Foundations.PointedFlowSeq.{u, uE, uH} (I := I)}
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {subseq : ℕ → ℕ}

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

local notation "θ" => (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 1))

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.poleEndpoint_chart_hessian_of_gradient_convergence
    (Phi : Compactness.Foundations.PointedCGHMaps X P subseq) {R : SmoothRiemannianMetric I P.M}
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi} (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (hcarrier : X.D.carrier = Iic 0) (hregular : Iio 0 ⊆ X.D.regular)
    (ell : P.M × ℝ → ℝ)
    (hsmooth : ∀ n : ℕ, ContMDiff I 𝓘(ℝ) ∞ (fun x => ell (x, θ n)))
    (hsol : ∀ n : ℕ, gradientRicciSoliton (co.gInf (1 - θ n))
      (⟨fun x => ell (x, θ n), hsmooth n⟩ : C^∞⟮I, P.M; ℝ⟯) (1 / θ n))
    (α : P.M) {K W : Set E} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt I α).target) (hW : IsOpen W) (hWK : W ⊆ K)
    (hgradient : TendstoUniformlyOn
      (fun n => fderiv ℝ (fun y : E => ell ((extChartAt I α).symm y, θ n)))
      (fderiv ℝ (fun y : E => ell ((extChartAt I α).symm y, 1))) atTop W) :
    ∀ y ∈ W,
      DifferentiableAt ℝ (fderiv ℝ (fun z : E => ell ((extChartAt I α).symm z, 1))) y ∧
      ∀ i j : Fin (Module.finrank ℝ E),
        fderiv ℝ (fderiv ℝ (fun z : E => ell ((extChartAt I α).symm z, 1))) y
          (chartModelBasis E i) (chartModelBasis E j) =
        (1 / 2 : ℝ) * DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (co.gInf 0) α i j y -
          chartRicciTensor (co.gInf 0) α i j y +
          ∑ k : Fin (Module.finrank ℝ E), ChartBridge.Christoffel.chartChristoffel (co.gInf 0) α i j k y *
            fderiv ℝ (fun z : E => ell ((extChartAt I α).symm z, 1)) y
              (chartModelBasis E k) := by
  classical
  let _ : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
  let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let B := chartModelBasis E
  let β : Fin (Module.finrank ℝ E) → E →L[ℝ] ℝ :=
    fun i => (B.coord i).toContinuousLinearMap
  let fn : ℕ → E → ℝ := fun n y => ell ((extChartAt I α).symm y, θ n)
  let f₁ : E → ℝ := fun y => ell ((extChartAt I α).symm y, 1)
  let Vn := fun n y (ijk : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ×
      Fin (Module.finrank ℝ E)) =>
    (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (co.gInf (1 - θ n)) α ijk.1 ijk.2.1 y,
      chartRicciTensor (co.gInf (1 - θ n)) α ijk.1 ijk.2.1 y,
      ChartBridge.Christoffel.chartChristoffel (co.gInf (1 - θ n)) α ijk.1 ijk.2.1 ijk.2.2 y)
  let V₀ := fun y (ijk : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ×
      Fin (Module.finrank ℝ E)) =>
    (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (co.gInf 0) α ijk.1 ijk.2.1 y,
      chartRicciTensor (co.gInf 0) α ijk.1 ijk.2.1 y,
      ChartBridge.Christoffel.chartChristoffel (co.gInf 0) α ijk.1 ijk.2.1 ijk.2.2 y)
  let Qn := fun n z i j => (1 / θ n / 2) * (Vn n z (i, j, 0)).1 -
    (Vn n z (i, j, 0)).2.1 + ∑ k, (Vn n z (i, j, k)).2.2 *
      fderiv ℝ (fn n) z (B k)
  let Q₀ := fun z i j => (1 / 2 : ℝ) * (V₀ z (i, j, 0)).1 -
    (V₀ z (i, j, 0)).2.1 + ∑ k, (V₀ z (i, j, k)).2.2 * fderiv ℝ f₁ z (B k)
  let Dn := fun n z => ∑ i, (β i).smulRight (∑ j, Qn n z i j • β j)
  let D₀ := fun z => ∑ i, (β i).smulRight (∑ j, Q₀ z i j • β j)
  have hθpos (n : ℕ) : 1 < θ n := by
    change 1 < 1 + 1 / ((n : ℝ) + 1)
    have h : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hθband (n : ℕ) : 1 - θ n ∈ Icc (-1 : ℝ) 0 := by
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hdiv : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr hn
    constructor
    · change -1 ≤ 1 - (1 + 1 / ((n : ℝ) + 1))
      linarith
    · exact (sub_neg.mpr (hθpos n)).le
  have hθlim : Tendsto θ atTop (𝓝 (1 : ℝ)) := by
    simpa only [add_zero] using tendsto_const_nhds.add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have htime : Tendsto (fun n => 1 - θ n) atTop (𝓝 (0 : ℝ)) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hθlim
  have hVconv : TendstoUniformlyOn Vn V₀ atTop W :=
    (co.tendstoUniformlyOn_chart_coefficients_at_zero (htgt := htgt) Phi hcarrier hregular α hK hKt
      (by norm_num : (-1 : ℝ) < 0) (fun n => 1 - θ n) hθband htime).mono hWK
  have hfn (n : ℕ) (z : E) (hz : z ∈ W) : ContDiffAt ℝ ∞ (fn n) z :=
    (scalarOnE_contDiffOn (I := I) α (hsmooth n)).contDiffAt
      ((isOpen_extChartAt_target (I := I) α).mem_nhds (hKt (hWK hz)))
  have hDcont : ContinuousOn (fderiv ℝ f₁) W := by
    apply hgradient.continuousOn
    exact (Eventually.of_forall fun n z hz =>
      ((hfn n z hz).fderiv_right (m := 1) (by decide)).continuousAt.continuousWithinAt).frequently
  have hVcont : ContinuousOn V₀ W := by
    as_aux_lemma =>
      apply continuousOn_pi.mpr
      intro ijk
      have hsubset : W ⊆ interior (extChartAt I α).target := by
        rw [(isOpen_extChartAt_target (I := I) α).interior_eq]
        exact hWK.trans hKt
      exact ((DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_contDiffOn (co.gInf 0) α ijk.1 ijk.2.1).continuousOn.mono
        (hWK.trans hKt)).prodMk
        (((chartRicciTensor_contDiffOn_interior (co.gInf 0) α ijk.1 ijk.2.1).continuousOn.mono
          hsubset).prodMk
          ((chartChristoffel_contDiffOn_interior (co.gInf 0) α
            ijk.1 ijk.2.1 ijk.2.2).continuousOn.mono
            hsubset))
  have hD2eq (n : ℕ) (z : E) (hz : z ∈ W) :
      fderiv ℝ (fderiv ℝ (fn n)) z = Dn n z := by
    as_aux_lemma =>
      have hzt : z ∈ (extChartAt I α).target := hKt (hWK hz)
      let x := (extChartAt I α).symm z
      have hx : x ∈ (chartAt H α).source := by
        simpa only [extChartAt_source] using (extChartAt I α).map_target hzt
      have hxy : extChartAt I α x = z := (extChartAt I α).right_inv hzt
      have hgood : x ∈ chartLeviCivitaGoodSet (I := I) α := by
        rw [chartLeviCivitaGoodSet_eq_extChartAt_source]
        exact (extChartAt I α).map_target hzt
      have hcomponent (i j : Fin (Module.finrank ℝ E)) :
          fderiv ℝ (fderiv ℝ (fn n)) z (B i) (B j) = Qn n z i j := by
        let ev : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (B j)
        have hfd : DifferentiableAt ℝ (fderiv ℝ (fn n)) z :=
          ((hfn n z hz).fderiv_right (m := 1) (by decide)).differentiableAt_one
        have heval : chartIteratedPartialDeriv (I := I) α (fun x => ell (x, θ n)) i j z =
            fderiv ℝ (fderiv ℝ (fn n)) z (B i) (B j) := by
          change fderiv ℝ (ev ∘ fderiv ℝ (fn n)) z (B i) = _
          rw [fderiv_comp z ev.differentiableAt hfd, ev.fderiv]
          rfl
        have hh := gradientRicciSoliton_chartIteratedPartialDeriv (hsol n) α hx i j
        rw [hxy, ricciTensor_chartBasisVec_alpha_eq (co.gInf (1 - θ n)) α i j hgood,
          hxy] at hh
        rw [← heval]
        exact hh
      calc
        fderiv ℝ (fderiv ℝ (fn n)) z = ∑ i, (β i).smulRight (∑ j,
            fderiv ℝ (fderiv ℝ (fn n)) z (B i) (B j) • β j) :=
          bilinear_basis_reconstruction B (fderiv ℝ (fderiv ℝ (fn n)) z)
        _ = Dn n z := by
          simp only [Dn, hcomponent]
  intro y hy
  have hDprod : Tendsto (fun ny : ℕ × E => fderiv ℝ (fn ny.1) ny.2)
      (atTop ×ˢ 𝓝 y) (𝓝 (fderiv ℝ f₁ y)) := by
    have hbase : Tendsto (fun ny : ℕ × E => fderiv ℝ f₁ ny.2)
        (atTop ×ˢ 𝓝[W] y) (𝓝 (fderiv ℝ f₁ y)) :=
      (hDcont y hy).tendsto.comp tendsto_snd
    simpa only [hW.nhdsWithin_eq hy] using hbase.congr_uniformity
      (tendstoLocallyUniformlyOn_iff_forall_tendsto.mp
        hgradient.tendstoLocallyUniformlyOn y hy)
  have hVprod : Tendsto (fun ny : ℕ × E => Vn ny.1 ny.2)
      (atTop ×ˢ 𝓝 y) (𝓝 (V₀ y)) := by
    as_aux_lemma =>
      have hbase : Tendsto (fun ny : ℕ × E => V₀ ny.2)
          (atTop ×ˢ 𝓝[W] y) (𝓝 (V₀ y)) :=
        (hVcont y hy).tendsto.comp tendsto_snd
      simpa only [hW.nhdsWithin_eq hy] using hbase.congr_uniformity
        (tendstoLocallyUniformlyOn_iff_forall_tendsto.mp
          hVconv.tendstoLocallyUniformlyOn y hy)
  have hσ : Tendsto (fun n => 1 / θ n / 2) atTop (𝓝 (1 / 2 : ℝ)) := by
    simpa only [Pi.div_apply, div_one] using
      ((tendsto_const_nhds (x := (1 : ℝ))).div hθlim (by norm_num : (1 : ℝ) ≠ 0)).div_const 2
  have hQ (i j : Fin (Module.finrank ℝ E)) :
      Tendsto (fun ny : ℕ × E => Qn ny.1 ny.2 i j)
        (atTop ×ˢ 𝓝 y) (𝓝 (Q₀ y i j)) := by
    exact (((hσ.comp tendsto_fst).mul ((continuous_fst.tendsto (V₀ y (i, j, 0))).comp
      (tendsto_pi_nhds.mp hVprod (i, j, 0)))).sub
      (((continuous_fst.comp continuous_snd).tendsto (V₀ y (i, j, 0))).comp
      (tendsto_pi_nhds.mp hVprod (i, j, 0)))).add
      (tendsto_finsetSum Finset.univ fun k _ =>
        ((continuous_snd.comp continuous_snd).tendsto (V₀ y (i, j, k)) |>.comp
          (tendsto_pi_nhds.mp hVprod (i, j, k))).mul
          (((ContinuousLinearMap.apply ℝ ℝ (B k)).continuous.tendsto
            (fderiv ℝ f₁ y)).comp hDprod))
  have hDnprod : Tendsto (fun ny : ℕ × E => Dn ny.1 ny.2)
      (atTop ×ˢ 𝓝 y) (𝓝 (D₀ y)) := by
    apply tendsto_finsetSum Finset.univ
    intro i _
    exact ((ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ) (β i)).continuous.tendsto
      (∑ j, Q₀ y i j • β j)).comp
      (tendsto_finsetSum Finset.univ fun j _ => (hQ i j).smul tendsto_const_nhds)
  have hactual : Tendsto
      (fun ny : ℕ × E => fderiv ℝ (fderiv ℝ (fn ny.1)) ny.2)
      (atTop ×ˢ 𝓝 y) (𝓝 (D₀ y)) := by
    as_aux_lemma =>
      apply hDnprod.congr'
      filter_upwards [tendsto_snd.eventually (hW.mem_nhds hy)] with ny hny
      exact (hD2eq ny.1 ny.2 hny).symm
  have hlimit : HasFDerivAt (fderiv ℝ f₁) (D₀ y) y := by
    as_aux_lemma =>
      apply hasFDerivAt_of_tendstoUniformlyOnFilter
        (f := fun n => fderiv ℝ (fn n))
        (f' := fun n z => fderiv ℝ (fderiv ℝ (fn n)) z)
        (g := fderiv ℝ f₁) (g' := fun _ => D₀ y)
        (tendsto_prod_filter_iff.mp hactual)
      · filter_upwards [tendsto_snd.eventually (hW.mem_nhds hy)] with ny hny
        exact (((hfn ny.1 ny.2 hny).fderiv_right (m := 1)
          (by decide)).differentiableAt_one).hasFDerivAt
      · exact eventually_of_mem (hW.mem_nhds hy) fun z hz => hgradient.tendsto_at hz
  refine ⟨hlimit.differentiableAt, ?_⟩
  intro i j
  rw [hlimit.fderiv]
  exact bilinear_basis_reconstruction_eval B (Q₀ y) i j

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions
noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter _root_.Manifold MeasureTheory Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

attribute [local instance] Compactness.Foundations.PointedFlowData.topology Compactness.Foundations.PointedFlowData.charted Compactness.Foundations.PointedFlowData.smooth
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : T2Space F.M := F.t2

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

local instance instMeasurableSpacePoleEndpointHamiltonJacobiAE : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

namespace HalfLineMetricConvergenceData

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.ae_eventually_poleEndpoint_redLength_hamilton_jacobi_eq_chart
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) (R : SmoothRiemannianMetric I P.M)
    (hR : RiemannianMetricComplete R)
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi} (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {J : Set P.M} (hJ : IsCompact J) {A a c : ℝ} (ha : 1 ≤ a)
    (hbase : ∀ᶠ k in atTop, redLength ((U).term (phi (co.φ k))).S 0 p
      (q (phi (co.φ k))) 1 ≤ A)
    (x : P.M) {W : Set E} (hW : IsOpen W) (hWt : W ⊆ (extChartAt I x).target)
    (hWJ : MapsTo (extChartAt I x).symm W J) :
    ∀ᵐ z ∂(DifferentialGeometry.Analysis.Integration.Measure.Chart.modelHaar (E := E)).prod volume,
      z ∈ W ×ˢ Ioo a c → ∀ᶠ k in atTop,
        let i := phi (co.φ k)
        let y := Phi.map (co.φ k) ((extChartAt I x).symm z.1)
        let g := ((U).term i).S.metric (-z.2)
        let ell := fun v : E × ℝ => redLength ((U).term i).S 0 p
          (Phi.map (co.φ k) ((extChartAt I x).symm v.1)) v.2
        let grad := gradientFun g (fun w => redLength ((U).term i).S 0 p w z.2) y
        fderiv ℝ ell z (0, 1) + (1 / 2 : ℝ) * g.inner y grad grad -
          (1 / 2 : ℝ) * ((U).term i).S.scalar (-z.2) y + ell z / (2 * z.2) = 0 := by
  have hae := Compactness.Fields.Open.HalfLineMetricConvergenceData.ae_eventually_differentiableAt_poleEndpoint_redLength_chart (htgt := htgt)
    F hcar hreg b hbmem tau q hsigma Phi R hR co kappa hancient p hJ (c := c) ha hbase
    x hW hWt hWJ
  obtain ⟨N, hN⟩ := Phi.source_subset hJ
  have hsource : ∀ᶠ k in atTop, J ⊆ Phi.source (co.φ k) :=
    (co.strictMono.tendsto_atTop.eventually (eventually_ge_atTop N)).mono
      fun k hk => hN (co.φ k) hk
  filter_upwards [hae] with z hz
  intro hzw
  filter_upwards [hz hzw, hsource] with k hk hksource
  let i := phi (co.φ k)
  let y := Phi.map (co.φ k) ((extChartAt I x).symm z.1)
  let ell := fun v : E × ℝ => redLength ((U).term i).S 0 p
    (Phi.map (co.φ k) ((extChartAt I x).symm v.1)) v.2
  have hcoord : DifferentiableAt ℝ ell z := hk
  have hpull : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ)
      (fun v : ℝ × P.M => redLength ((U).term i).S 0 p
        (Phi.map (co.φ k) v.2) v.1) (z.2, (extChartAt I x).symm z.1) :=
    DifferentialGeometry.Topology.Manifold.mdifferentiableAt_prod_of_differentiableAt_chart
      (fun v : ℝ × P.M => redLength ((U).term i).S 0 p (Phi.map (co.φ k) v.2) v.1)
      x (hWt hzw.1) z.2 hcoord
  have hlocal := (Phi.partialDiffeomorph (co.φ k)).isLocalDiffeomorphAt I I ∞
    (hksource (hWJ hzw.1))
  have hdiff : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ)
      (fun v : ℝ × F.M => redLength ((U).term i).S 0 p v.2 v.1) (z.2, y) :=
    hlocal.mdifferentiableAt_prodMap_of_comp (by simp) z.2 hpull
  have hpos : 0 < z.2 := (zero_lt_one.trans_le ha).trans hzw.2.1
  have hHJ := ancient_redLength_hamilton_jacobi_eq_of_mdifferentiableAt
    ((U).term i) (hancient i) hpos p y hdiff
  have htime : deriv (fun s => redLength ((U).term i).S 0 p y s) z.2 =
      fderiv ℝ ell z (0, 1) := by
    exact (hcoord.hasFDerivAt.comp_hasDerivAt z.2
      ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))).deriv
  rw [htime] at hHJ
  exact hHJ

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions
