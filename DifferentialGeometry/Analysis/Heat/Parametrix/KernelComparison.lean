module

public import DifferentialGeometry.Analysis.Heat.Kernel.Representation
public import DifferentialGeometry.Analysis.Heat.Parametrix.Approximation
public import DifferentialGeometry.Analysis.Calculus.ExponentialAsymptotics
public import DifferentialGeometry.Analysis.Heat.Parametrix.Cutoff
public import DifferentialGeometry.Geometry.Exponential.BranchEnergyBounds
public import DifferentialGeometry.Geometry.Operator.CutoffSupport
public import DifferentialGeometry.Analysis.Integration.Measure.UniformPairing
import all DifferentialGeometry.Analysis.Heat.Parametrix.Cutoff
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.NhdsWithin
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff Topology BigOperators

namespace DifferentialGeometry.Analysis.Heat.Parametrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private theorem exists_pos_le_branchEnergy_on_laplacian_gradient_support
    {g : SmoothRiemannianMetric I M} {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g} {p : M}
    (B : DifferentialGeometry.Geometry.Exponential.Inverse.Branch.ExponentialInverseBranch g hEnorm p) {χ : M → ℝ} (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ B.dom) {a : ℝ} (hp : χ =ᶠ[nhds p] fun _ => a) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ tsupport χ ∧ p ∉ K ∧
      ∃ c : ℝ, 0 < c ∧ (∀ q ∈ K, c ≤ DifferentialGeometry.Geometry.Exponential.Inverse.branchEnergy g B q) ∧
        ∀ q ∉ K, DifferentialGeometry.Geometry.Operator.laplacian (DifferentialGeometry.Geometry.Connection.leviCivitaConnection g) g χ q = 0 ∧
          DifferentialGeometry.Geometry.Operator.gradientFun g χ q = 0 := by
  obtain ⟨K, hK, hKs, hpK, hv⟩ :=
    DifferentialGeometry.Geometry.Operator.exists_isCompact_laplacian_gradient_support_of_eventuallyEq_const
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection g) g hc hp
  obtain ⟨c, hc, hb⟩ := DifferentialGeometry.Geometry.Exponential.exists_pos_le_branchEnergy_of_isCompact B hK (hKs.trans hs) hpK
  exact ⟨K, hK, hKs, hpK, c, hc, hb, hv⟩

end DifferentialGeometry.Analysis.Heat.Parametrix

namespace DifferentialGeometry.Analysis.Heat.Parametrix

open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent (IsMetricNorm)
open DifferentialGeometry.Geometry.Exponential.GaussLemma (expMapC2Radius)
open DifferentialGeometry.Geometry.Exponential.Inverse DifferentialGeometry.Geometry.Comparison.NormalCoordinates
open Geometry.Connection Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [PseudoEMetricSpace M]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private theorem continuousOn_inner_gradient
    (g : SmoothRiemannianMetric I M) {u v : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U)
    (hv : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ v U) :
    ContinuousOn (fun q => g.inner q (gradientFun g u q) (gradientFun g v q)) U := by
  intro q hq
  have hgu := gradientFun_contMDiffAt g ((hu q hq).contMDiffAt (hU.mem_nhds hq))
  have hgv := gradientFun_contMDiffAt g ((hv q hq).contMDiffAt (hU.mem_nhds hq))
  have happ : ContMDiffAt I (I.prod (modelWithCornersSelf ℝ ℝ)) ∞
      (fun z : M => (⟨z, g.inner z (gradientFun g u z) (gradientFun g v z)⟩ :
        TotalSpace ℝ (Bundle.Trivial M ℝ))) q :=
    ContMDiffAt.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (F₃ := ℝ)
      (b := id) g.contMDiff.contMDiffAt hgu hgv
  rw [Bundle.contMDiffAt_totalSpace_iff] at happ
  exact happ.2.continuousAt.continuousWithinAt

private theorem exists_cutoffHeatParametrix_coefficient_bound
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : Branch.ExponentialInverseBranch g hEnorm p) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    {K : Set M} (hK : IsCompact K)
    (hKU : K ⊆ B.dom ∩ ((normalChartAt g p).source ∩
      (normalChartAt g p) ⁻¹' Metric.ball (0 : E) (expMapC2Radius g p))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K,
      |χ q| ≤ C ∧ |heatParametrixCoefficient g p 0 q| ≤ C ∧
      |heatParametrixCoefficient g p 1 q| ≤ C ∧
      |laplacian (leviCivitaConnection g) g (heatParametrixCoefficient g p 1) q| ≤ C ∧
      |laplacian (leviCivitaConnection g) g χ q| ≤ C ∧
      |g.inner q (gradientFun g χ q) (gradientFun g (branchEnergy g B) q)| ≤ C ∧
      |g.inner q (gradientFun g χ q) (gradientFun g (heatParametrixCoefficient g p 0) q)| ≤ C ∧
      |g.inner q (gradientFun g χ q) (gradientFun g (heatParametrixCoefficient g p 1) q)| ≤ C := by
  let U := (normalChartAt g p).source ∩
    (normalChartAt g p) ⁻¹' Metric.ball (0 : E) (expMapC2Radius g p)
  have hU : IsOpen U := ((normalChartAt g p).contMDiffOn_toFun).continuousOn.isOpen_inter_preimage
    (normalChartAt g p).open_source Metric.isOpen_ball
  have hKU' : K ⊆ U := fun _ hq => (hKU hq).2
  have hKB : K ⊆ B.dom := fun _ hq => (hKU hq).1
  let a₀ := heatParametrixCoefficient g p 0
  let a₁ := heatParametrixCoefficient g p 1
  let l₁ := laplacian (leviCivitaConnection g) g a₁
  let lχ := laplacian (leviCivitaConnection g) g χ
  let d := fun q => g.inner q (gradientFun g χ q) (gradientFun g (branchEnergy g B) q)
  let b₀ := fun q => g.inner q (gradientFun g χ q) (gradientFun g a₀ q)
  let b₁ := fun q => g.inner q (gradientFun g χ q) (gradientFun g a₁ q)
  have hχc : ContinuousOn χ K := hχ.continuous.continuousOn
  have ha₀ : ContinuousOn a₀ K := (contMDiffOn_heatParametrixCoefficient g p 0).continuousOn.mono hKU'
  have ha₁ : ContinuousOn a₁ K := (contMDiffOn_heatParametrixCoefficient g p 1).continuousOn.mono hKU'
  have hl₁ : ContinuousOn l₁ K := (contMDiffOn_laplacian_leviCivita g hU
    (contMDiffOn_heatParametrixCoefficient g p 1)).continuousOn.mono hKU'
  have hlχ : ContinuousOn lχ K := (contMDiff_laplacian_leviCivita g hχ).continuous.continuousOn
  have hd : ContinuousOn d K := (continuousOn_inner_gradient g B.hom.open_target
    hχ.contMDiffOn (DifferentialGeometry.Geometry.Comparison.Volume.contMDiffOn_branchEnergy B)).mono hKB
  have hb₀ : ContinuousOn b₀ K := (continuousOn_inner_gradient g hU
    hχ.contMDiffOn (contMDiffOn_heatParametrixCoefficient g p 0)).mono hKU'
  have hb₁ : ContinuousOn b₁ K := (continuousOn_inner_gradient g hU
    hχ.contMDiffOn (contMDiffOn_heatParametrixCoefficient g p 1)).mono hKU'
  let F := fun q => |χ q| + |a₀ q| + |a₁ q| + |l₁ q| + |lχ q| + |d q| + |b₀ q| + |b₁ q|
  have hF : ContinuousOn F K :=
    ((((((hχc.abs.add ha₀.abs).add ha₁.abs).add hl₁.abs).add hlχ.abs).add hd.abs).add hb₀.abs).add hb₁.abs
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro q hq
  have hCF : |F q| ≤ C := by simpa only [Real.norm_eq_abs] using hC q hq
  have hb : F q ≤ max C 0 := (le_abs_self (F q)).trans
    (hCF.trans (le_max_left C 0))
  change |χ q| ≤ _ ∧ |a₀ q| ≤ _ ∧ |a₁ q| ≤ _ ∧ |l₁ q| ≤ _ ∧ |lχ q| ≤ _ ∧
    |d q| ≤ _ ∧ |b₀ q| ≤ _ ∧ |b₁ q| ≤ _
  dsimp only [F] at hb
  have h0 := abs_nonneg (χ q)
  have h1 := abs_nonneg (a₀ q)
  have h2 := abs_nonneg (a₁ q)
  have h3 := abs_nonneg (l₁ q)
  have h4 := abs_nonneg (lχ q)
  have h5 := abs_nonneg (d q)
  have h6 := abs_nonneg (b₀ q)
  have h7 := abs_nonneg (b₁ q)
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith⟩

end DifferentialGeometry.Analysis.Heat.Parametrix

namespace DifferentialGeometry.Analysis.Heat.Parametrix

open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent (IsMetricNorm)
open DifferentialGeometry.Geometry.Exponential.GaussLemma (expMapC2Radius)
open DifferentialGeometry.Geometry.Exponential.Inverse DifferentialGeometry.Geometry.Comparison.NormalCoordinates
open Geometry.Connection Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

theorem inner_gradient_heatParametrix_one
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : Branch.ExponentialInverseBranch g hEnorm p) {q : M}
    (hq : q ∈ B.dom ∩ ((normalChartAt g p).source ∩
      (normalChartAt g p) ⁻¹' Metric.ball (0 : E) (expMapC2Radius g p)))
    (X : TangentSpace I q) (t : ℝ) :
    g.inner q X (gradientFun g (heatParametrix g B 1 t) q) =
      (4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-branchEnergy g B q / (2 * t)) *
        (g.inner q X (gradientFun g (heatParametrixCoefficient g p 0) q) +
          t * g.inner q X (gradientFun g (heatParametrixCoefficient g p 1) q) -
          (heatParametrixCoefficient g p 0 q + t * heatParametrixCoefficient g p 1 q) /
            (2 * t) * g.inner q X (gradientFun g (branchEnergy g B) q)) := by
  let a₀ := heatParametrixCoefficient g p 0
  let a₁ := heatParametrixCoefficient g p 1
  let e := branchEnergy g B
  let c := (4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  let β := -(2 * t)⁻¹
  have hU : IsOpen ((normalChartAt g p).source ∩
      (normalChartAt g p) ⁻¹' Metric.ball (0 : E) (expMapC2Radius g p)) :=
    ((normalChartAt g p).contMDiffOn_toFun).continuousOn.isOpen_inter_preimage
      (normalChartAt g p).open_source Metric.isOpen_ball
  have ha₀ : MDifferentiableAt I 𝓘(ℝ, ℝ) a₀ q :=
    ((contMDiffOn_heatParametrixCoefficient g p 0 q hq.2).contMDiffAt
      (hU.mem_nhds hq.2)).mdifferentiableAt (by simp)
  have ha₁ : MDifferentiableAt I 𝓘(ℝ, ℝ) a₁ q :=
    ((contMDiffOn_heatParametrixCoefficient g p 1 q hq.2).contMDiffAt
      (hU.mem_nhds hq.2)).mdifferentiableAt (by simp)
  have he : MDifferentiableAt I 𝓘(ℝ, ℝ) e q :=
    ((DifferentialGeometry.Geometry.Comparison.Volume.contMDiffOn_branchEnergy B q hq.1).contMDiffAt
      (B.hom.open_target.mem_nhds hq.1)).mdifferentiableAt (by simp)
  have hb : MDifferentiableAt I 𝓘(ℝ, ℝ) (β • e) q := he.const_smul β
  have hexp : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => Real.exp ((β • e) y)) q :=
    Real.differentiable_exp.differentiableAt.mdifferentiableAt.comp q hb
  have hsum : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => a₀ y + t * a₁ y) q :=
    ha₀.add (ha₁.const_smul t)
  have hP : heatParametrix g B 1 t = c •
      (fun y => Real.exp ((β • e) y) * (a₀ y + t * a₁ y)) := by
    funext y
    simp only [heatParametrix, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      pow_zero, pow_one, one_mul, Pi.smul_apply, smul_eq_mul]
    dsimp only [c, β, e, a₀, a₁]
    rw [show -(2 * t)⁻¹ * branchEnergy g B y = -branchEnergy g B y / (2 * t) by ring]
    ring
  have hprod : MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun y => Real.exp ((β • e) y) * (a₀ y + t * a₁ y)) q := hexp.mul hsum
  have hcgrad := gradientFun_const_smul g c hprod
  have hmulgrad := gradientFun_mul g hexp hsum
  rw [hP, hcgrad, hmulgrad]
  have htfun : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => t * a₁ y) q := ha₁.const_smul t
  have hsumgrad := gradientFun_add g ha₀ htfun
  have htg : gradientFun g (fun y => t * a₁ y) q = t • gradientFun g a₁ q :=
    gradientFun_const_smul g t ha₁
  have heg := gradientFun_comp g Real.differentiable_exp.differentiableAt hb
  have hbg := gradientFun_const_smul g β he
  rw [hsumgrad, htg, heg, hbg]
  simp only [Real.deriv_exp, Pi.smul_apply, smul_eq_mul, map_smul, map_add]
  dsimp only [c, β, e, a₀, a₁]
  rw [show -(2 * t)⁻¹ * branchEnergy g B q = -branchEnergy g B q / (2 * t) by ring]
  ring

theorem exists_cutoffHeatParametrix_residual_bound_of_finrank_eq_two
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (hn : Module.finrank ℝ E = 2)
    (B : Branch.ExponentialInverseBranch g hEnorm p) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ) (hcχ : HasCompactSupport χ)
    (hs : tsupport χ ⊆ B.dom ∩ ((normalChartAt g p).source ∩
      (normalChartAt g p) ⁻¹' Metric.ball (0 : E) (expMapC2Radius g p)))
    {a : ℝ} (hp : χ =ᶠ[nhds p] fun _ => a) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc 0 T, ∀ q : M,
      |cutoffHeatParametrixResidual g B χ 1 t q| ≤ C := by
  obtain ⟨A, hA, hcoeff⟩ := exists_cutoffHeatParametrix_coefficient_bound B hχ hcχ hs
  obtain ⟨K, _, hKs, _, c, hc, hKenergy, hKvanish⟩ :=
    exists_pos_le_branchEnergy_on_laplacian_gradient_support B hcχ (fun q hq => (hs hq).1) hp
  obtain ⟨Ccomm, hCcomm, hcomm⟩ := Real.exists_gaussian_cutoff_commutator_bound
    (Module.finrank ℝ E) T A hc hA
  let Cmain : ℝ := A * A / (4 * Real.pi)
  have hCmain : 0 ≤ Cmain := by dsimp only [Cmain]; positivity
  refine ⟨Cmain + Ccomm, add_nonneg hCmain hCcomm, ?_⟩
  intro t ht q
  have htpos : 0 < t := ht.1
  by_cases hqS : q ∈ tsupport χ
  · have hqU := hs hqS
    obtain ⟨hχA, ha₀A, ha₁A, hl₁A, hlχA, hdA, hb₀A, hb₁A⟩ := hcoeff q hqS
    have henergy : 0 ≤ branchEnergy g B q := by
      change 0 ≤ (1 / 2 : ℝ) * g.inner p
        ((tangentSpaceModelContinuousLinearEquiv (I := I) p).symm (B.inv q))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) p).symm (B.inv q))
      apply mul_nonneg (by norm_num)
      by_cases hv : (tangentSpaceModelContinuousLinearEquiv (I := I) p).symm (B.inv q) = 0
      · simp only [hv, map_zero]; exact le_rfl
      · exact (g.pos p _ hv).le
    have hexp : Real.exp (-branchEnergy g B q / (2 * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr henergy)
        (by positivity))
    have hbase : 0 ≤ (4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) :=
      Real.rpow_nonneg (by positivity) _
    have hpref : (4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) * t =
        1 / (4 * Real.pi) := by
      rw [hn]
      norm_num only [Nat.cast_ofNat, show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
      field_simp
    have hterm : |χ q * (4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-branchEnergy g B q / (2 * t)) * t *
        laplacian (leviCivitaConnection g) g (heatParametrixCoefficient g p 1) q| ≤ Cmain := by
      simp only [abs_mul, abs_of_nonneg hbase, Real.abs_exp, abs_of_pos htpos]
      calc
        _ ≤ A * (4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) * 1 * t * A := by
          gcongr
        _ = A * A * ((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) * t) := by ring
        _ = Cmain := by rw [hpref]; dsimp only [Cmain]; ring
    have hcommbound : |heatParametrix g B 1 t q * laplacian (leviCivitaConnection g) g χ q +
        2 * g.inner q (gradientFun g χ q)
          (gradientFun g (heatParametrix g B 1 t) q)| ≤ Ccomm := by
      by_cases hqK : q ∈ K
      · rw [inner_gradient_heatParametrix_one B hqU (gradientFun g χ q) t]
        have hscalar := hcomm t ht (branchEnergy g B q)
          (heatParametrixCoefficient g p 0 q) (heatParametrixCoefficient g p 1 q)
          (g.inner q (gradientFun g χ q) (gradientFun g (heatParametrixCoefficient g p 0) q))
          (g.inner q (gradientFun g χ q) (gradientFun g (heatParametrixCoefficient g p 1) q))
          (g.inner q (gradientFun g χ q) (gradientFun g (branchEnergy g B) q))
          (laplacian (leviCivitaConnection g) g χ q)
          (hKenergy q hqK) ha₀A ha₁A hb₀A hb₁A hdA hlχA
        simpa only [heatParametrix, Finset.sum_range_succ, Finset.sum_range_zero,
          zero_add, pow_zero, pow_one, one_mul] using hscalar
      · obtain ⟨hlzero, hgradzero⟩ := hKvanish q hqK
        simpa only [hlzero, hgradzero, map_zero, zero_apply,
          mul_zero, add_zero, abs_zero] using hCcomm
    have htri := abs_sub
      (-(χ q * (4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-branchEnergy g B q / (2 * t)) * t *
        laplacian (leviCivitaConnection g) g (heatParametrixCoefficient g p 1) q))
      (heatParametrix g B 1 t q * laplacian (leviCivitaConnection g) g χ q +
        2 * g.inner q (gradientFun g χ q)
          (gradientFun g (heatParametrix g B 1 t) q))
    simp only [abs_neg] at htri
    have heq : cutoffHeatParametrixResidual g B χ 1 t q =
      -(χ q * (4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-branchEnergy g B q / (2 * t)) * t *
        laplacian (leviCivitaConnection g) g (heatParametrixCoefficient g p 1) q) -
      (heatParametrix g B 1 t q * laplacian (leviCivitaConnection g) g χ q +
        2 * g.inner q (gradientFun g χ q)
          (gradientFun g (heatParametrix g B 1 t) q)) := by
      dsimp only [cutoffHeatParametrixResidual]; rw [pow_one]; ring
    rw [heq]
    exact htri.trans (add_le_add hterm hcommbound)
  · have hχzero : χ q = 0 := image_eq_zero_of_notMem_tsupport hqS
    obtain ⟨hlzero, hgradzero⟩ := hKvanish q (fun hq => hqS (hKs hq))
    simpa only [cutoffHeatParametrixResidual, hχzero, hlzero, hgradzero,
      map_zero, zero_apply, neg_zero, zero_mul, mul_zero, sub_zero, abs_zero]
      using add_nonneg hCmain hCcomm

theorem cutoffHeatParametrixResidual_at_center_finrank_eq_two
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (hn : Module.finrank ℝ E = 2)
    (B : Branch.ExponentialInverseBranch g hEnorm p) (hB0 : (0 : E) ∈ B.hom.source)
    {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    (hχ0 : χ =ᶠ[nhds p] fun _ => 1)
    {t : ℝ} (ht : 0 < t) :
    cutoffHeatParametrixResidual g B χ 1 t p =
      -(1 / (4 * Real.pi)) *
        laplacian (leviCivitaConnection g) g (heatParametrixCoefficient g p 1) p := by
  have hχp : χ p = 1 := hχ0.eq_of_nhds
  have hgrad : gradientFun g χ p = 0 := by
    apply gradientFun_eq_zero_of_mfderiv_eq_zero
    rw [hχ0.mfderiv_eq]
    rw [hχp, mfderiv_const (E := E) (I := I) (M := M) (I' := 𝓘(ℝ, ℝ))
      (M' := ℝ) (c := (1 : ℝ)) (x := p)]
    rfl
  have hlap : laplacian (leviCivitaConnection g) g χ p = 0 := by
    calc
      _ = laplacian (leviCivitaConnection g) g (fun _ : M => (1 : ℝ)) p :=
        laplacian_congr_of_eventuallyEq (leviCivitaConnection g) g hχ.contMDiffAt
          contMDiffAt_const hχ0
      _ = 0 := laplacian_const (leviCivitaConnection g) g 1 p
  have henergy : branchEnergy g B p = 0 := branchEnergy_center B hB0
  have hpi : (4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) * t =
      1 / (4 * Real.pi) := by
    rw [hn]
    norm_num only [Nat.cast_ofNat, show -(2 : ℝ) / 2 = -1 by norm_num,
      Real.rpow_neg_one]
    field_simp
  dsimp only [cutoffHeatParametrixResidual]
  simp only [hχp, henergy, neg_zero, zero_div, Real.exp_zero, pow_one,
    hgrad, hlap, map_zero, zero_apply, mul_zero, sub_zero]
  calc
    _ = -((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) * t) *
        laplacian (leviCivitaConnection g) g (heatParametrixCoefficient g p 1) p := by ring
    _ = _ := by rw [hpi]

theorem cutoffHeatParametrixResidual_at_center_eq_of_zero_mem
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (hn : Module.finrank ℝ E = 2)
    (B₁ B₂ : Branch.ExponentialInverseBranch g hEnorm p)
    (hB₁ : (0 : E) ∈ B₁.hom.source) (hB₂ : (0 : E) ∈ B₂.hom.source)
    {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    (hχ0 : χ =ᶠ[nhds p] fun _ => 1)
    {t : ℝ} (ht : 0 < t) :
    cutoffHeatParametrixResidual g B₁ χ 1 t p =
      cutoffHeatParametrixResidual g B₂ χ 1 t p := by
  rw [cutoffHeatParametrixResidual_at_center_finrank_eq_two hn B₁ hB₁ hχ hχ0 ht,
    cutoffHeatParametrixResidual_at_center_finrank_eq_two hn B₂ hB₂ hχ hχ0 ht]

private theorem cutoffHeatParametrixResidual_eq_zero_of_notMem_tsupport
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : Branch.ExponentialInverseBranch g hEnorm p) {χ : M → ℝ} {q : M} (hq : q ∉ tsupport χ)
    (N : ℕ) (t : ℝ) : cutoffHeatParametrixResidual g B χ N t q = 0 := by
  have he : χ =ᶠ[nhds q] 0 := notMem_tsupport_iff_eventuallyEq.mp hq
  have hc : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ χ q := contMDiffAt_const.congr_of_eventuallyEq he
  have hgrad : gradientFun g χ q = 0 := by
    apply gradientFun_eq_zero_of_mfderiv_eq_zero
    rw [he.mfderiv_eq]
    have hz : mfderiv I 𝓘(ℝ, ℝ) (fun _ : M => (0 : ℝ)) q = 0 :=
      mfderiv_const (E := E) (I := I) (M := M) (I' := 𝓘(ℝ, ℝ))
        (M' := ℝ) (c := (0 : ℝ)) (x := q)
    rw [show (0 : M → ℝ) = (fun _ : M => (0 : ℝ)) by rfl, hz]
    rfl
  have hl : laplacian (leviCivitaConnection g) g χ q = 0 := by
    calc
      _ = laplacian (leviCivitaConnection g) g (fun _ : M => (0 : ℝ)) q :=
        laplacian_congr_of_eventuallyEq (leviCivitaConnection g) g hc contMDiffAt_const he
      _ = 0 := laplacian_const (leviCivitaConnection g) g 0 q
  simp only [cutoffHeatParametrixResidual, show χ q = 0 from he.eq_of_nhds,
    hl, hgrad, neg_zero, zero_mul, mul_zero, sub_zero, map_zero, zero_apply]

theorem continuousOn_cutoffHeatParametrixResidual_one
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : Branch.ExponentialInverseBranch g hEnorm p) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    (hs : tsupport χ ⊆ B.dom ∩ ((normalChartAt g p).source ∩
      (normalChartAt g p) ⁻¹' Metric.ball (0 : E) (expMapC2Radius g p))) :
    ContinuousOn (fun z : ℝ × M => cutoffHeatParametrixResidual g B χ 1 z.1 z.2)
      (Ioi 0 ×ˢ univ) := by
  let V := (normalChartAt g p).source ∩
    (normalChartAt g p) ⁻¹' Metric.ball (0 : E) (expMapC2Radius g p)
  let U := B.dom ∩ V
  have hV : IsOpen V := ((normalChartAt g p).contMDiffOn_toFun).continuousOn.isOpen_inter_preimage
    (normalChartAt g p).open_source Metric.isOpen_ball
  have hU : IsOpen U := B.hom.open_target.inter hV
  intro z hz
  apply ContinuousAt.continuousWithinAt
  by_cases hzs : z.2 ∈ tsupport χ
  · have hzU : z.2 ∈ U := hs hzs
    let a₀ := heatParametrixCoefficient g p 0
    let a₁ := heatParametrixCoefficient g p 1
    let l₁ := laplacian (leviCivitaConnection g) g a₁
    let lχ := laplacian (leviCivitaConnection g) g χ
    let e := branchEnergy g B
    let d := fun q => g.inner q (gradientFun g χ q) (gradientFun g e q)
    let b₀ := fun q => g.inner q (gradientFun g χ q) (gradientFun g a₀ q)
    let b₁ := fun q => g.inner q (gradientFun g χ q) (gradientFun g a₁ q)
    have ha₀ : ContinuousAt a₀ z.2 := (contMDiffOn_heatParametrixCoefficient g p 0).continuousOn.continuousAt
      (hV.mem_nhds hzU.2)
    have ha₁ : ContinuousAt a₁ z.2 := (contMDiffOn_heatParametrixCoefficient g p 1).continuousOn.continuousAt
      (hV.mem_nhds hzU.2)
    have hl₁ : ContinuousAt l₁ z.2 := (contMDiffOn_laplacian_leviCivita g hV
      (contMDiffOn_heatParametrixCoefficient g p 1)).continuousOn.continuousAt (hV.mem_nhds hzU.2)
    have hlχ : ContinuousAt lχ z.2 := (contMDiff_laplacian_leviCivita g hχ).continuous.continuousAt
    have he : ContinuousAt e z.2 := (DifferentialGeometry.Geometry.Comparison.Volume.contMDiffOn_branchEnergy B).continuousOn.continuousAt
      (B.hom.open_target.mem_nhds hzU.1)
    have hd : ContinuousAt d z.2 := (continuousOn_inner_gradient g B.hom.open_target
      hχ.contMDiffOn (DifferentialGeometry.Geometry.Comparison.Volume.contMDiffOn_branchEnergy B)).continuousAt (B.hom.open_target.mem_nhds hzU.1)
    have hb₀ : ContinuousAt b₀ z.2 := (continuousOn_inner_gradient g hV
      hχ.contMDiffOn (contMDiffOn_heatParametrixCoefficient g p 0)).continuousAt (hV.mem_nhds hzU.2)
    have hb₁ : ContinuousAt b₁ z.2 := (continuousOn_inner_gradient g hV
      hχ.contMDiffOn (contMDiffOn_heatParametrixCoefficient g p 1)).continuousAt (hV.mem_nhds hzU.2)
    let G := fun w : ℝ × M => (4 * Real.pi * w.1) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      Real.exp (-e w.2 / (2 * w.1))
    have hG : ContinuousAt G z := by
      have hbase : ContinuousAt (fun w : ℝ × M =>
          (4 * Real.pi * w.1) ^ (-(Module.finrank ℝ E : ℝ) / 2)) z :=
        (continuousAt_const.mul continuousAt_fst).rpow_const (Or.inl (by
          change 4 * Real.pi * z.1 ≠ 0
          exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (ne_of_gt hz.1)))
      exact hbase.mul (Real.continuous_exp.continuousAt.comp
        ((he.comp continuousAt_snd).neg.div (continuousAt_const.mul continuousAt_fst) (by
          change 2 * z.1 ≠ 0
          exact mul_ne_zero (by norm_num) (ne_of_gt hz.1))))
    let F := fun w : ℝ × M => -χ w.2 * G w * w.1 * l₁ w.2 -
      G w * (a₀ w.2 + w.1 * a₁ w.2) * lχ w.2 -
      2 * (G w * (b₀ w.2 + w.1 * b₁ w.2 -
        (a₀ w.2 + w.1 * a₁ w.2) / (2 * w.1) * d w.2))
    have hsum : ContinuousAt (fun w : ℝ × M => a₀ w.2 + w.1 * a₁ w.2) z :=
      (ha₀.comp continuousAt_snd).add (continuousAt_fst.mul (ha₁.comp continuousAt_snd))
    have hF : ContinuousAt F z :=
      (((hχ.continuous.continuousAt.comp continuousAt_snd).neg.mul hG).mul continuousAt_fst).mul
        (hl₁.comp continuousAt_snd) |>.sub ((hG.mul hsum).mul (hlχ.comp continuousAt_snd)) |>.sub
          (continuousAt_const.mul (hG.mul (((hb₀.comp continuousAt_snd).add
            (continuousAt_fst.mul (hb₁.comp continuousAt_snd))).sub
              ((hsum.div (continuousAt_const.mul continuousAt_fst) (by
                change 2 * z.1 ≠ 0
                exact mul_ne_zero (by norm_num) (ne_of_gt hz.1))).mul (hd.comp continuousAt_snd)))))
    apply hF.congr_of_eventuallyEq
    filter_upwards [continuousAt_snd.preimage_mem_nhds (hU.mem_nhds hzU)] with w hw
    dsimp only [F, cutoffHeatParametrixResidual]
    rw [inner_gradient_heatParametrix_one B hw (gradientFun g χ w.2) w.1]
    simp only [heatParametrix, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, pow_zero, pow_one, one_mul]
    dsimp only [G, a₀, a₁, l₁, lχ, e, d, b₀, b₁]
    ring
  · have he : (fun w : ℝ × M => cutoffHeatParametrixResidual g B χ 1 w.1 w.2) =ᶠ[nhds z]
        (fun _ => 0) := by
      filter_upwards [continuousAt_snd.preimage_mem_nhds
        ((isClosed_tsupport χ).isOpen_compl.mem_nhds hzs)] with w hw
      exact cutoffHeatParametrixResidual_eq_zero_of_notMem_tsupport B hw 1 w.1
    exact continuousAt_const.congr_of_eventuallyEq he

end DifferentialGeometry.Analysis.Heat.Parametrix

end

end

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Heat.Parametrix

open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent (IsMetricNorm)
open DifferentialGeometry.Geometry.Exponential.GaussLemma (expMapC2Radius)
open DifferentialGeometry.Geometry.Exponential.Inverse DifferentialGeometry.Geometry.Comparison.NormalCoordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [CompactSpace M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem integrable_cutoffHeatParametrix
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : Branch.ExponentialInverseBranch g hEnorm p) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    (hs : tsupport χ ⊆ B.dom ∩ ((normalChartAt g p).source ∩
      (normalChartAt g p) ⁻¹' Metric.ball (0 : E) (expMapC2Radius g p)))
    (N : ℕ) (s : ℝ) :
    Integrable (cutoffHeatParametrix g B χ N s)
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
  apply DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure
    g _ (hasCompactSupport_cutoffHeatParametrix B (HasCompactSupport.of_compactSpace χ) N s)
  exact (contMDiff_cutoffHeatParametrix B hχ hs N s).continuous

private theorem integrable_cutoffHeatParametrix_mul_heatKernel
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : Branch.ExponentialInverseBranch g hEnorm p) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    (hs : tsupport χ ⊆ B.dom ∩ ((normalChartAt g p).source ∩
      (normalChartAt g p) ⁻¹' Metric.ball (0 : E) (expMapC2Radius g p)))
    (N : ℕ) (s : ℝ) {r : ℝ} (hr : 0 < r) (x : M) :
    Integrable (fun y => cutoffHeatParametrix g B χ N s y * Heat.Kernel.heatKernel g r x y)
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
  apply DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure
    g _ ((hasCompactSupport_cutoffHeatParametrix B (HasCompactSupport.of_compactSpace χ) N s).mul_right)
  exact (contMDiff_cutoffHeatParametrix B hχ hs N s).continuous.mul
    ((Heat.Kernel.continuousOn_heatKernel g).comp_continuous
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      (fun _ => ⟨hr, mem_univ _⟩))

theorem tendsto_integral_heatKernel_mul_cutoffHeatParametrix
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : Branch.ExponentialInverseBranch g hEnorm p) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    (hs : tsupport χ ⊆ B.dom ∩ ((normalChartAt g p).source ∩
      (normalChartAt g p) ⁻¹' Metric.ball (0 : E) (expMapC2Radius g p)))
    (hχ0 : χ p = 1)
    (hsmall : ∀ q ∈ tsupport χ, ‖B.inv q‖ < expMapC2Radius g p)
    (N : ℕ) {t : ℝ} (ht : 0 < t) (x : M) :
    Tendsto (fun s : ℝ => ∫ y, Heat.Kernel.heatKernel g (t - s) x y *
      cutoffHeatParametrix g B χ N s y
      ∂riemannianVolumeMeasure (I := I) (M := M) g)
      (𝓝[>] 0) (𝓝 (Heat.Kernel.heatKernel g t x p)) := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let K : ℝ → M → ℝ := fun s y => cutoffHeatParametrix g B χ N s y
  let f : ℝ → M → ℝ := fun s y => Heat.Kernel.heatKernel g (t - s) x y
  let f₀ : M → ℝ := Heat.Kernel.heatKernel g t x
  have hK : ∀ᶠ s in 𝓝[>] (0 : ℝ), Integrable (K s) μ :=
    Filter.Eventually.of_forall (fun s => integrable_cutoffHeatParametrix B hχ hs N s)
  have hχs : tsupport χ ⊆ B.dom := fun q hq => (hs hq).1
  have hspos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < t - s := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with s hst
    exact sub_pos.mpr hst
  have hif : ∀ᶠ s in 𝓝[>] (0 : ℝ), Integrable (fun y => K s y * f s y) μ := by
    filter_upwards [hspos] with s hsp
    exact integrable_cutoffHeatParametrix_mul_heatKernel B hχ hs N s hsp x
  have hi₀ : ∀ᶠ s in 𝓝[>] (0 : ℝ), Integrable (fun y => K s y * f₀ y) μ := by
    filter_upwards with s
    apply DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure
      g _ ((hasCompactSupport_cutoffHeatParametrix B (HasCompactSupport.of_compactSpace χ) N s).mul_right)
    exact (contMDiff_cutoffHeatParametrix B hχ hs N s).continuous.mul
      ((Heat.Kernel.continuousOn_heatKernel g).comp_continuous
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))
        (fun _ => ⟨ht, mem_univ _⟩))
  have hbound : ∀ᶠ s in 𝓝[>] (0 : ℝ), (∫ y, ‖K s y‖ ∂μ) ≤ 2 := by
    simpa only [K, μ] using
      (eventually_integral_norm_cutoffHeatParametrix_le_two B N χ hχ.continuous
        (HasCompactSupport.of_compactSpace χ) hχ0 hχs hsmall)
  have hf : TendstoUniformly f f₀ (𝓝[>] (0 : ℝ)) :=
    Heat.Kernel.tendstoUniformly_heatKernel_sub g ht x
  have hlim : Tendsto (fun s => ∫ y, K s y * f₀ y ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 (Heat.Kernel.heatKernel g t x p)) := by
    simpa only [K, f₀, μ, mul_comm] using
      (tendsto_integral_cutoffHeatParametrix_mul B N χ (Heat.Kernel.heatKernel g t x)
        hχ.continuous (HasCompactSupport.of_compactSpace χ) hχ0 hχs hsmall
        (by exact ((Heat.Kernel.continuousOn_heatKernel g).comp_continuous
          (continuous_const.prodMk (continuous_const.prodMk continuous_id))
          (fun _ => ⟨ht, mem_univ _⟩))))
  have hmain := MeasureTheory.tendsto_integral_mul_of_tendstoUniformly_of_integral_norm_bounded
    hK hif hi₀ hbound hf hlim
  simpa only [f, K, μ, mul_comm] using hmain


private theorem cutoffHeatParametrix_sub_heatKernel_bound
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : Branch.ExponentialInverseBranch g hEnorm p) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    (hs : tsupport χ ⊆ B.dom ∩ ((normalChartAt g p).source ∩
      (normalChartAt g p) ⁻¹' Metric.ball (0 : E) (expMapC2Radius g p)))
    (hsmall : ∀ q ∈ tsupport χ, ‖B.inv q‖ < expMapC2Radius g p)
    {t C : ℝ} (ht : 0 < t) (x : M)
    (hbound : ∀ s ∈ Ioc 0 t, ∀ y, |cutoffHeatParametrixResidual g B χ 1 s y| ≤ C)
    (hinit : Tendsto (fun s => ∫ y, Heat.Kernel.heatKernel g (t - s) x y *
      cutoffHeatParametrix g B χ 1 s y ∂riemannianVolumeMeasure (I := I) (M := M) g)
      (𝓝[>] 0) (𝓝 (Heat.Kernel.heatKernel g t x p))) :
    |cutoffHeatParametrix g B χ 1 t x - Heat.Kernel.heatKernel g t x p| ≤ t * C := by
  have hcont := continuousOn_cutoffHeatParametrixResidual_one B hχ hs
  let D : TimeInterval.RealTimeInterval := TimeInterval.RealTimeInterval.openInterval 0 (t + 1) t ⟨ht, by linarith⟩
  have hD : D.carrier ⊆ Ioi 0 := fun _ hs => hs.1
  have hu := cutoffHeatParametrix_isHeatForcedOnStationary B hχ hs hsmall 1 D hD
  have hint : IntervalIntegrable (fun s => ∫ y, Heat.Kernel.heatKernel g (t - s) x y *
      cutoffHeatParametrixResidual g B χ 1 s y ∂riemannianVolumeMeasure (I := I) (M := M) g)
      volume 0 t := by
    apply Heat.Kernel.intervalIntegrable_integral_heatKernel_mul_of_bounded
      (F := cutoffHeatParametrixResidual g B χ 1) g ht.le x
      (hcont.mono (fun z hz => ⟨hz.1.1, hz.2⟩))
    · intro s hs y
      simpa only [Real.norm_eq_abs] using hbound s ⟨hs.1, hs.2.le⟩ y
  have hreg : Ioo 0 t ⊆ D.regular := fun _ hs => ⟨hs.1, by linarith [hs.2]⟩
  have htD : t ∈ D.carrier := ⟨ht, by linarith⟩
  have hf : ∀ s ∈ Ioo 0 t, ∀ᵐ y ∂riemannianVolumeMeasure (I := I) (M := M) g,
      ‖cutoffHeatParametrixResidual g B χ 1 s y‖ ≤ C := by
    intro s hs
    exact ae_of_all _ fun y => by simpa only [Real.norm_eq_abs] using hbound s ⟨hs.1, hs.2.le⟩ y
  have h := Heat.Kernel.norm_sub_heatKernel_le_of_initial_pairing_tendsto g hu ht hreg htD x p hint hf
    (by simpa only [sub_zero] using hinit)
  simpa only [sub_zero, Real.norm_eq_abs] using h

theorem exists_cutoffHeatParametrix_sub_heatKernel_bound_of_finrank_eq_two
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (hn : Module.finrank ℝ E = 2) (B : Branch.ExponentialInverseBranch g hEnorm p) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    (hs : tsupport χ ⊆ B.dom ∩ ((normalChartAt g p).source ∩
      (normalChartAt g p) ⁻¹' Metric.ball (0 : E) (expMapC2Radius g p)))
    (hp : χ =ᶠ[nhds p] 1)
    (hsmall : ∀ q ∈ tsupport χ, ‖B.inv q‖ < expMapC2Radius g p)
    (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc 0 T, ∀ x : M,
      |cutoffHeatParametrix g B χ 1 t x - Heat.Kernel.heatKernel g t x p| ≤ t * C := by
  obtain ⟨C, hC, hbound⟩ := exists_cutoffHeatParametrix_residual_bound_of_finrank_eq_two
    hn B hχ (HasCompactSupport.of_compactSpace χ) hs hp T
  refine ⟨C, hC, ?_⟩
  intro t ht x
  apply cutoffHeatParametrix_sub_heatKernel_bound B hχ hs hsmall ht.1 x
  · intro s hs y
    exact hbound s ⟨hs.1, hs.2.trans ht.2⟩ y
  · exact tendsto_integral_heatKernel_mul_cutoffHeatParametrix B hχ hs
      hp.eq_of_nhds hsmall 1 ht.1 x

end DifferentialGeometry.Analysis.Heat.Parametrix
