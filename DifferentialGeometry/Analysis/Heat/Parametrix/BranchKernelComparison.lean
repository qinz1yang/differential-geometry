module

public import DifferentialGeometry.Analysis.Calculus.ExponentialAsymptotics
public import DifferentialGeometry.Analysis.Heat.Kernel.Representation
public import DifferentialGeometry.Analysis.Heat.Parametrix.BranchApproximation
public import DifferentialGeometry.Analysis.Heat.Parametrix.BranchCutoff
public import DifferentialGeometry.Analysis.Heat.Parametrix.ParameterCoefficientBounds
public import DifferentialGeometry.Analysis.Integration.Measure.UniformPairing
public import DifferentialGeometry.Analysis.Parabolic.ScalarHeat.TimeDependent
public import DifferentialGeometry.Geometry.Exponential.BranchCutoff
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Order.Group
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.Compactness.Paracompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.NhdsWithin
import all Mathlib.Topology.Order.OrderClosed
import all Mathlib.Topology.Separation.CompletelyRegular
import all Mathlib.Topology.Separation.Regular
import all Mathlib.Topology.VectorBundle.Constructions

@[expose] public section

section BranchEvolution

noncomputable section

open Bundle Set
open scoped Manifold ContDiff Topology BigOperators

namespace DifferentialGeometry.Geometry.Exponential.Inverse.Branch.ExponentialInverseBranch

open DifferentialGeometry.Analysis.Heat.Kernel
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Parametric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

theorem contMDiffOn_heatParametrix_joint
    {g : SmoothRiemannianMetric I M} {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) {U : Set E}
    (hU : IsOpen U) (hstar : StarConvex ℝ 0 U) (hsub : U ⊆ B.hom.source) (N : ℕ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => B.heatParametrix N z.1 z.2)
      (Ioi 0 ×ˢ (B.dom ∩ B.inv ⁻¹' U)) := by
  intro z hz
  have hV : IsOpen (B.dom ∩ B.inv ⁻¹' U) :=
    B.inv_contMDiffOn.continuousOn.isOpen_inter_preimage B.hom.open_target hU
  have he := (Comparison.Volume.contMDiffOn_branchEnergy B).contMDiffAt (B.hom.open_target.mem_nhds hz.2.1)
  have ha (k : ℕ) := (B.contMDiffOn_heatParametrixCoefficientInCoordinates hU hstar hsub k).contMDiffAt
    (hV.mem_nhds hz.2)
  have harg : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun w : ℝ × M => 4 * Real.pi * w.1) z := contMDiffAt_const.mul contMDiffAt_fst
  have hbase : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun w : ℝ × M => (4 * Real.pi * w.1) ^ (-(Module.finrank ℝ E : ℝ) / 2)) z := by
    have hn : 4 * Real.pi * z.1 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hz.1.ne'
    exact (Real.contDiffAt_rpow_const_of_ne (n := ∞)
      (p := -(Module.finrank ℝ E : ℝ) / 2) hn).contMDiffAt.comp z harg
  have hden : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun w : ℝ × M => 2 * w.1) z := contMDiffAt_const.mul contMDiffAt_fst
  have hneg : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun w : ℝ × M => -branchEnergy g B w.2) z := (he.comp z contMDiffAt_snd).neg
  have hfrac := hneg.div₀ hden (mul_ne_zero (by norm_num) hz.1.ne')
  have hexp := Real.contDiff_exp.contMDiff.contMDiffAt.comp z hfrac
  apply ContMDiffAt.contMDiffWithinAt
  exact (hbase.mul hexp).mul (ContMDiffAt.sum fun k _ =>
    (contMDiffAt_fst.pow k).mul ((ha k).comp z contMDiffAt_snd))

theorem contMDiffOn_cutoffHeatParametrix_joint
    {g : SmoothRiemannianMetric I M} {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    (hs : ∀ q ∈ tsupport χ, ∃ U : Set E, IsOpen U ∧ StarConvex ℝ 0 U ∧
      U ⊆ B.hom.source ∧ q ∈ B.dom ∩ B.inv ⁻¹' U) (N : ℕ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => B.cutoffHeatParametrix χ N z.1 z.2) (Ioi 0 ×ˢ univ) := by
  intro z hz
  apply ContMDiffAt.contMDiffWithinAt
  by_cases hq : z.2 ∈ tsupport χ
  · obtain ⟨U, hU, hstar, hsub, hqU⟩ := hs z.2 hq
    have hV : IsOpen (B.dom ∩ B.inv ⁻¹' U) :=
      B.inv_contMDiffOn.continuousOn.isOpen_inter_preimage B.hom.open_target hU
    exact (hχ.contMDiffAt.comp z contMDiffAt_snd).mul
      ((B.contMDiffOn_heatParametrix_joint hU hstar hsub N).contMDiffAt
        ((isOpen_Ioi.prod hV).mem_nhds ⟨hz.1, hqU⟩))
  · have he : χ =ᶠ[nhds z.2] 0 := notMem_tsupport_iff_eventuallyEq.mp hq
    have hz0 : (fun w : ℝ × M => B.cutoffHeatParametrix χ N w.1 w.2) =ᶠ[nhds z]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [he.comp_tendsto continuousAt_snd] with w hw
      change χ w.2 * B.heatParametrix N w.1 w.2 = 0
      rw [show χ w.2 = 0 from hw, zero_mul]
    exact contMDiffAt_const.congr_of_eventuallyEq hz0

theorem cutoffHeatParametrix_isHeatForcedOnStationary
    {g : SmoothRiemannianMetric I M} {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    (hs : ∀ q ∈ tsupport χ, ∃ U : Set E, IsOpen U ∧ StarConvex ℝ 0 U ∧
      U ⊆ B.hom.source ∧ q ∈ B.dom ∩ B.inv ⁻¹' U)
    (N : ℕ) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) (hD : D.carrier ⊆ Ioi 0) :
    DifferentialGeometry.Analysis.Parabolic.IsHeatForcedOnStationary D g
      (B.cutoffHeatParametrixResidual χ N) (B.cutoffHeatParametrix χ N) where
  jointSmooth := (B.contMDiffOn_cutoffHeatParametrix_joint hχ hs N).mono
    (_root_.Set.prod_mono (D.regular_subset.trans hD) Subset.rfl)
  jointCont := (B.contMDiffOn_cutoffHeatParametrix_joint hχ hs N).continuousOn.mono
    (_root_.Set.prod_mono hD Subset.rfl)
  sliceSmooth t _ := B.contMDiff_cutoffHeatParametrix hχ hs N t
  equation t ht q := by
    have htpos := hD (D.regular_subset ht)
    have hd := (B.hasDerivAt_heatParametrix N q htpos).const_mul (χ q)
    have hder : HasDerivAt (fun s => B.cutoffHeatParametrix χ N s q)
        (deriv (fun s => B.cutoffHeatParametrix χ N s q) t) t :=
      hd.differentiableAt.hasDerivAt
    apply hder.congr_deriv
    have hres := B.cutoffHeatParametrix_residual (hχ.of_le ENat.LEInfty.out) hs N htpos q
    exact sub_eq_iff_eq_add'.mp hres

theorem contMDiffOn_cutoffHeatParametrixResidual_joint
    {g : SmoothRiemannianMetric I M} {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    (hs : ∀ q ∈ tsupport χ, ∃ U : Set E, IsOpen U ∧ StarConvex ℝ 0 U ∧
      U ⊆ B.hom.source ∧ q ∈ B.dom ∩ B.inv ⁻¹' U) (N : ℕ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => B.cutoffHeatParametrixResidual χ N z.1 z.2) (Ioi 0 ×ˢ univ) := by
  have h := B.contMDiffOn_cutoffHeatParametrix_joint hχ hs N
  have hD : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set M)) := isOpen_Ioi.prod isOpen_univ
  have ht : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => deriv (fun t => B.cutoffHeatParametrix χ N t z.2) z.1)
      (Ioi 0 ×ˢ univ) := by
    intro z hz
    exact (DifferentialGeometry.timeDeriv_smoothAt (h.contMDiffAt (hD.mem_nhds hz))
      (show ∞ + 1 ≤ (∞ : WithTop ℕ∞) by simp)).contMDiffWithinAt
  have hl := contMDiffOn_laplacian_leviCivita_prod_of_isOpen
    (IP := 𝓘(ℝ, ℝ)) (f := B.cutoffHeatParametrix χ N) g hD h
  apply (ht.sub hl).congr
  intro z hz
  exact (B.cutoffHeatParametrix_residual (hχ.of_le ENat.LEInfty.out) hs N hz.1 z.2).symm

end DifferentialGeometry.Geometry.Exponential.Inverse.Branch.ExponentialInverseBranch
end

end BranchEvolution

section BranchResidualBound

noncomputable section

open Bundle Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Exponential.DiagonalExponential.DiagonalInverseBranch

open DifferentialGeometry.Analysis.Integration.Measure.Parametric
open DifferentialGeometry.Analysis.Heat.Kernel
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection

private theorem gaussian_power_le {d e t : ℝ} (he : 0 ≤ e) (ht : 0 < t) (N : ℕ) :
    (4 * Real.pi * t) ^ (-d / 2) * Real.exp (-e / (2 * t)) * t ^ N ≤
      (4 * Real.pi) ^ (-d / 2) * t ^ ((N : ℝ) - d / 2) := by
  have hbase : 0 ≤ (4 * Real.pi * t) ^ (-d / 2) := Real.rpow_nonneg (by positivity) _
  have hexp : Real.exp (-e / (2 * t)) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he) (by positivity))
  calc
    _ ≤ (4 * Real.pi * t) ^ (-d / 2) * 1 * t ^ N := by gcongr
    _ = _ := by
      rw [mul_one, Real.mul_rpow (by positivity) ht.le, mul_assoc,
        ← Real.rpow_natCast t N, ← Real.rpow_add ht]
      congr 2
      ring

private theorem abs_sum_pow_mul_le {T A t : ℝ} (ht : t ∈ Ioc 0 T) (hA : 0 ≤ A)
    (N : ℕ) (a : ℕ → ℝ) (ha : ∀ k ∈ Finset.range (N + 1), |a k| ≤ A) :
    |∑ k ∈ Finset.range (N + 1), t ^ k * a k| ≤
      A * (1 + ∑ k ∈ Finset.range (N + 1), |T| ^ k) := by
  have htT : |t| ≤ |T| := by rw [abs_of_pos ht.1]; exact ht.2.trans (le_abs_self T)
  calc
    _ ≤ ∑ k ∈ Finset.range (N + 1), |t ^ k * a k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (N + 1), |T| ^ k * A := by
      apply Finset.sum_le_sum
      intro k hk
      rw [abs_mul, abs_pow]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg t) htT k) (ha k hk)
        (abs_nonneg _) (pow_nonneg (abs_nonneg T) k)
    _ = A * ∑ k ∈ Finset.range (N + 1), |T| ^ k := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ _ := by nlinarith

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

private theorem exists_cutoffHeatParametrixResidual_le_rpow_of_bounds
    {g : SmoothRiemannianMetric I M} {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g} {c : M}
    (B : DiagonalInverseBranch g hEnorm c) {P K : Set M} {χ : M → ℝ} (N : ℕ) (T A : ℝ)
    (hA : 0 ≤ A)
    (hsource : ∀ p ∈ P, ∀ q ∈ tsupport χ, ∃ S : Set E, IsOpen S ∧ StarConvex ℝ 0 S ∧
      S ⊆ (B.fixed p).hom.source ∧ q ∈ (B.fixed p).dom ∩ (B.fixed p).inv ⁻¹' S)
    (hχ : ∀ q ∈ tsupport χ, |χ q| ≤ A)
    (hlχ : ∀ q ∈ tsupport χ, |laplacian (leviCivitaConnection g) g χ q| ≤ A)
    (hcoeff : ∀ k ∈ Finset.range (N + 1), ∀ p ∈ P, ∀ q ∈ tsupport χ,
      |Analysis.Heat.Parametrix.heatParametrixCoefficientInCoordinates g (B.fixed p).hom (B.fixed p).inv
        (fun v => paramDensity g (B.fixed p).hom v / paramDensity g (B.fixed p).hom 0) k q| ≤ A ∧
      |laplacian (leviCivitaConnection g) g
        (Analysis.Heat.Parametrix.heatParametrixCoefficientInCoordinates g (B.fixed p).hom (B.fixed p).inv
          (fun v => paramDensity g (B.fixed p).hom v / paramDensity g (B.fixed p).hom 0) k) q| ≤ A ∧
      |g.inner q (gradientFun g χ q)
        (gradientFun g (Analysis.Heat.Parametrix.heatParametrixCoefficientInCoordinates g (B.fixed p).hom (B.fixed p).inv
          (fun v => paramDensity g (B.fixed p).hom v / paramDensity g (B.fixed p).hom 0) k) q)| ≤ A ∧
      |g.inner q (gradientFun g χ q) (gradientFun g (Inverse.branchEnergy g (B.fixed p)) q)| ≤ A)
    {b : ℝ} (hb : 0 < b) (hgap : ∀ p ∈ P, ∀ q ∈ K, b ≤ Inverse.branchEnergy g (B.fixed p) q)
    (hvanish : ∀ q ∉ K, laplacian (leviCivitaConnection g) g χ q = 0 ∧ gradientFun g χ q = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ P, ∀ t ∈ Ioc 0 T, ∀ q : M,
      |(B.fixed p).cutoffHeatParametrixResidual χ N t q| ≤
        C * t ^ ((N : ℝ) - (Module.finrank ℝ E : ℝ) / 2) := by
  let d : ℝ := Module.finrank ℝ E
  let r : ℝ := (N : ℝ) - d / 2
  let A' := A * (1 + ∑ k ∈ Finset.range (N + 1), |T| ^ k)
  have hAA' : A ≤ A' := by
    have hsum : 0 ≤ ∑ k ∈ Finset.range (N + 1), |T| ^ k :=
      Finset.sum_nonneg (fun k _ => pow_nonneg (abs_nonneg T) k)
    dsimp only [A']
    nlinarith
  obtain ⟨Ccomm, hCcomm, hcomm⟩ := Real.exists_gaussian_commutator_le_rpow d r T A' hb (hA.trans hAA')
  let Cmain := A * (4 * Real.pi) ^ (-d / 2) * A
  have hpref : 0 ≤ (4 * Real.pi) ^ (-d / 2) := Real.rpow_nonneg (by positivity) _
  have hCmain : 0 ≤ Cmain := mul_nonneg (mul_nonneg hA hpref) hA
  refine ⟨Cmain + Ccomm, add_nonneg hCmain hCcomm, ?_⟩
  intro p hp t ht q
  have htr : 0 ≤ t ^ r := Real.rpow_nonneg ht.1.le r
  by_cases hq : q ∈ tsupport χ
  · let a := Analysis.Heat.Parametrix.heatParametrixCoefficientInCoordinates g (B.fixed p).hom (B.fixed p).inv
      (fun v => paramDensity g (B.fixed p).hom v / paramDensity g (B.fixed p).hom 0)
    let G := (4 * Real.pi * t) ^ (-d / 2) * Real.exp (-Inverse.branchEnergy g (B.fixed p) q / (2 * t))
    have hG : 0 ≤ G := mul_nonneg
      (Real.rpow_nonneg (mul_nonneg (by positivity) ht.1.le) _) (Real.exp_pos _).le
    have hN : N ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_self N)
    have hbound := hcoeff N hN p hp q hq
    have he : 0 ≤ Inverse.branchEnergy g (B.fixed p) q := by
      change 0 ≤ (1 / 2 : ℝ) * g.inner p
        ((tangentSpaceModelContinuousLinearEquiv (I := I) p).symm ((B.fixed p).inv q))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) p).symm ((B.fixed p).inv q))
      apply mul_nonneg (by norm_num)
      by_cases hv : (tangentSpaceModelContinuousLinearEquiv (I := I) p).symm ((B.fixed p).inv q) = 0
      · simp only [hv, map_zero]; exact le_rfl
      · exact (g.pos p _ hv).le
    have hmain : |χ q * G * t ^ N * laplacian (leviCivitaConnection g) g (a N) q| ≤ Cmain * t ^ r := by
      simp only [abs_mul, abs_of_nonneg hG, abs_pow, abs_of_pos ht.1]
      calc
        _ = |χ q| * (G * t ^ N) * |laplacian (leviCivitaConnection g) g (a N) q| := by ring
        _ ≤ A * ((4 * Real.pi) ^ (-d / 2) * t ^ r) * A := by
          apply mul_le_mul _ hbound.2.1 (abs_nonneg _) (by positivity)
          exact mul_le_mul (hχ q hq) (gaussian_power_le (d := d) he ht.1 N)
            (mul_nonneg hG (pow_nonneg ht.1.le N)) hA
        _ = Cmain * t ^ r := by dsimp only [Cmain]; ring
    have hcommbound : |(B.fixed p).heatParametrix N t q * laplacian (leviCivitaConnection g) g χ q +
        2 * g.inner q (gradientFun g χ q) (gradientFun g ((B.fixed p).heatParametrix N t) q)| ≤
        Ccomm * t ^ r := by
      by_cases hqK : q ∈ K
      · obtain ⟨S, hS, hstar, hsub, hqS⟩ := hsource p hp q hq
        rw [(B.fixed p).inner_gradient_heatParametrix hS hstar hsub hqS (gradientFun g χ q) N t]
        have ha : |∑ k ∈ Finset.range (N + 1), t ^ k * a k q| ≤ A' :=
          abs_sum_pow_mul_le ht hA N (fun k => a k q) (fun k hk => (hcoeff k hk p hp q hq).1)
        have hg : |∑ k ∈ Finset.range (N + 1), t ^ k *
            g.inner q (gradientFun g χ q) (gradientFun g (a k) q)| ≤ A' :=
          abs_sum_pow_mul_le ht hA N _ (fun k hk => (hcoeff k hk p hp q hq).2.2.1)
        exact hcomm t ht (Inverse.branchEnergy g (B.fixed p) q)
          (∑ k ∈ Finset.range (N + 1), t ^ k * a k q)
          (∑ k ∈ Finset.range (N + 1), t ^ k *
            g.inner q (gradientFun g χ q) (gradientFun g (a k) q))
          (g.inner q (gradientFun g χ q) (gradientFun g (Inverse.branchEnergy g (B.fixed p)) q))
          (laplacian (leviCivitaConnection g) g χ q) (hgap p hp q hqK) ha hg
          (hbound.2.2.2.trans hAA') ((hlχ q hq).trans hAA')
      · obtain ⟨hl, hg⟩ := hvanish q hqK
        simpa only [hl, hg, map_zero, zero_apply, mul_zero, add_zero, abs_zero] using
          mul_nonneg hCcomm htr
    have heq : (B.fixed p).cutoffHeatParametrixResidual χ N t q =
        -(χ q * G * t ^ N * laplacian (leviCivitaConnection g) g (a N) q) -
        ((B.fixed p).heatParametrix N t q * laplacian (leviCivitaConnection g) g χ q +
          2 * g.inner q (gradientFun g χ q) (gradientFun g ((B.fixed p).heatParametrix N t) q)) := by
      dsimp only [Inverse.Branch.ExponentialInverseBranch.cutoffHeatParametrixResidual, G, d, a]
      ring
    rw [heq]
    calc
      _ ≤ |χ q * G * t ^ N * laplacian (leviCivitaConnection g) g (a N) q| +
          |(B.fixed p).heatParametrix N t q * laplacian (leviCivitaConnection g) g χ q +
            2 * g.inner q (gradientFun g χ q) (gradientFun g ((B.fixed p).heatParametrix N t) q)| := by
        simpa only [abs_neg] using abs_sub
          (-(χ q * G * t ^ N * laplacian (leviCivitaConnection g) g (a N) q)) _
      _ ≤ Cmain * t ^ r + Ccomm * t ^ r := add_le_add hmain hcommbound
      _ = _ := by ring
  · rw [(B.fixed p).cutoffHeatParametrixResidual_eq_zero_of_notMem_tsupport hq N t, abs_zero]
    exact mul_nonneg (add_nonneg hCmain hCcomm) htr

theorem exists_cutoffHeatParametrix_residual_le_rpow
    {g : SmoothRiemannianMetric I M} {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g} {c : M}
    (B : DiagonalInverseBranch g hEnorm c) (N : ℕ) (T : ℝ) :
    ∃ U : Set M, IsOpen U ∧ c ∈ U ∧ IsCompact (closure U) ∧
      (∀ p ∈ closure U, (0 : E) ∈ (B.fixed p).hom.source) ∧
      ∃ χ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ χ ∧ HasCompactSupport χ ∧
        (∀ p ∈ closure U, χ =ᶠ[nhds p] 1) ∧ range χ ⊆ Icc 0 1 ∧
        (∀ p ∈ closure U, ∀ q ∈ tsupport χ, ∃ S : Set E, IsOpen S ∧ StarConvex ℝ 0 S ∧
          S ⊆ (B.fixed p).hom.source ∧ q ∈ (B.fixed p).dom ∩ (B.fixed p).inv ⁻¹' S) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ closure U, ∀ t ∈ Ioc 0 T, ∀ q : M,
          |deriv (fun s => (B.fixed p).cutoffHeatParametrix χ N s q) t -
            laplacian (leviCivitaConnection g) g ((B.fixed p).cutoffHeatParametrix χ N t) q| ≤
              C * t ^ ((N : ℝ) - (Module.finrank ℝ E : ℝ) / 2) := by
  obtain ⟨V, hV, hcV, _, hb⟩ := B.exists_heatParametrixCoefficientInCoordinates_fixed_compact_bound
  obtain ⟨W, hW, hcW, _, hs⟩ := B.exists_starConvex_fixed_source_domain
  obtain ⟨U, hU, hcU, hUc, hzero, χ, hχ, hcχ, hχone, hsupport, hχrange,
      b, hbpos, K, _, _, hgap, hvanish⟩ :=
    B.exists_cutoff_uniform_energy_gap (leviCivitaConnection g) (hV.inter hW) ⟨hcV, hcW⟩
  have hsource : ∀ p ∈ closure U, ∀ q ∈ tsupport χ, ∃ S : Set E, IsOpen S ∧ StarConvex ℝ 0 S ∧
      S ⊆ (B.fixed p).hom.source ∧ q ∈ (B.fixed p).dom ∩ (B.fixed p).inv ⁻¹' S := by
    intro p hp q hq
    obtain ⟨S, hS, hstar, hsub, hinv⟩ := hs (p, q) (hsupport ⟨hp, hq⟩).2.2
    exact ⟨S, hS, hstar, hsub, (hsupport ⟨hp, hq⟩).1, hinv⟩
  have hbounds (k : ℕ) := hb χ hχ k (closure U ×ˢ tsupport χ) (hUc.prod hcχ)
    (fun z hz => (hsupport hz).2.1)
  choose C hC hbound using hbounds
  obtain ⟨D, hD⟩ := hcχ.exists_bound_of_continuousOn
    (contMDiff_laplacian_leviCivita g hχ).continuous.continuousOn
  let A := max 1 (max D (∑ k ∈ Finset.range (N + 1), C k))
  have hA : 0 ≤ A := zero_le_one.trans (le_max_left _ _)
  have hCA (k : ℕ) (hk : k ∈ Finset.range (N + 1)) : C k ≤ A :=
    (Finset.single_le_sum (fun j _ => hC j) hk).trans
      ((le_max_right D _).trans (le_max_right 1 _))
  have hχA : ∀ q ∈ tsupport χ, |χ q| ≤ A := by
    intro q _
    have hq := hχrange (mem_range_self q)
    have hqabs : |χ q| ≤ 1 := by simpa only [abs_of_nonneg hq.1] using hq.2
    exact hqabs.trans (le_max_left _ _)
  have hlχA : ∀ q ∈ tsupport χ, |laplacian (leviCivitaConnection g) g χ q| ≤ A := by
    intro q hq
    exact (show |laplacian (leviCivitaConnection g) g χ q| ≤ D from
      (by simpa only [Real.norm_eq_abs] using hD q hq)).trans
        ((le_max_left D _).trans (le_max_right 1 _))
  have hcoeff : ∀ k ∈ Finset.range (N + 1), ∀ p ∈ closure U, ∀ q ∈ tsupport χ,
      |Analysis.Heat.Parametrix.heatParametrixCoefficientInCoordinates g (B.fixed p).hom (B.fixed p).inv
        (fun v => paramDensity g (B.fixed p).hom v / paramDensity g (B.fixed p).hom 0) k q| ≤ A ∧
      |laplacian (leviCivitaConnection g) g
        (Analysis.Heat.Parametrix.heatParametrixCoefficientInCoordinates g (B.fixed p).hom (B.fixed p).inv
          (fun v => paramDensity g (B.fixed p).hom v / paramDensity g (B.fixed p).hom 0) k) q| ≤ A ∧
      |g.inner q (gradientFun g χ q)
        (gradientFun g (Analysis.Heat.Parametrix.heatParametrixCoefficientInCoordinates g (B.fixed p).hom (B.fixed p).inv
          (fun v => paramDensity g (B.fixed p).hom v / paramDensity g (B.fixed p).hom 0) k) q)| ≤ A ∧
      |g.inner q (gradientFun g χ q) (gradientFun g (Inverse.branchEnergy g (B.fixed p)) q)| ≤ A := by
    intro k hk p hp q hq
    obtain ⟨ha, hl, hg, he⟩ := hbound k (p, q) ⟨hp, hq⟩
    exact ⟨ha.trans (hCA k hk), hl.trans (hCA k hk), hg.trans (hCA k hk), he.trans (hCA k hk)⟩
  obtain ⟨Cres, hCres, hres⟩ := exists_cutoffHeatParametrixResidual_le_rpow_of_bounds B N T A hA
    hsource hχA hlχA hcoeff hbpos hgap hvanish
  refine ⟨U, hU, hcU, hUc, hzero, χ, hχ, hcχ, hχone, hχrange, hsource, Cres, hCres, ?_⟩
  intro p hp t ht q
  rw [(B.fixed p).cutoffHeatParametrix_residual (hχ.of_le ENat.LEInfty.out) (hsource p hp) N ht.1 q]
  exact hres p hp t ht q

theorem exists_cutoffHeatParametrix_residual_le_mul_of_finrank_eq_two
    {g : SmoothRiemannianMetric I M} {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g} {c : M}
    (B : DiagonalInverseBranch g hEnorm c) (hn : Module.finrank ℝ E = 2) (T : ℝ) :
    ∃ U : Set M, IsOpen U ∧ c ∈ U ∧ IsCompact (closure U) ∧
      (∀ p ∈ closure U, (0 : E) ∈ (B.fixed p).hom.source) ∧
      ∃ χ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ χ ∧ HasCompactSupport χ ∧
        (∀ p ∈ closure U, χ =ᶠ[nhds p] 1) ∧ range χ ⊆ Icc 0 1 ∧
        (∀ p ∈ closure U, ∀ q ∈ tsupport χ, ∃ S : Set E, IsOpen S ∧ StarConvex ℝ 0 S ∧
          S ⊆ (B.fixed p).hom.source ∧ q ∈ (B.fixed p).dom ∩ (B.fixed p).inv ⁻¹' S) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ closure U, ∀ t ∈ Ioc 0 T, ∀ q : M,
          |deriv (fun s => (B.fixed p).cutoffHeatParametrix χ 2 s q) t -
            laplacian (leviCivitaConnection g) g ((B.fixed p).cutoffHeatParametrix χ 2 t) q| ≤
              C * t := by
  have h := B.exists_cutoffHeatParametrix_residual_le_rpow 2 T
  simpa only [hn, Nat.cast_ofNat, show (2 : ℝ) - 2 / 2 = 1 by norm_num, Real.rpow_one] using h

end DifferentialGeometry.Geometry.Exponential.DiagonalExponential.DiagonalInverseBranch
end

end BranchResidualBound

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open DifferentialGeometry.Analysis.Integration.Measure.Parametric
open scoped Manifold Topology ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Exponential.Inverse.Branch.ExponentialInverseBranch
open DifferentialGeometry.Analysis.Heat.Kernel
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [CompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem tendsto_integral_heatKernel_mul_cutoffHeatParametrix
    {g : SmoothRiemannianMetric I M} {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    (hs : ∀ q ∈ tsupport χ, ∃ U : Set E, IsOpen U ∧ StarConvex ℝ 0 U ∧
      U ⊆ B.hom.source ∧ q ∈ B.dom ∩ B.inv ⁻¹' U)
    (hχp : χ p = 1) (N : ℕ) {t : ℝ} (ht : 0 < t) (x : M) :
    Tendsto (fun s : ℝ => ∫ y, heatKernel g (t - s) x y *
      B.cutoffHeatParametrix χ N s y ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g)
      (𝓝[>] 0) (𝓝 (heatKernel g t x p)) := by
  let μ := Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g
  let K : ℝ → M → ℝ := B.cutoffHeatParametrix χ N
  let f : ℝ → M → ℝ := fun s y => heatKernel g (t - s) x y
  let f₀ : M → ℝ := heatKernel g t x
  have hKs (s : ℝ) : Continuous (K s) := (B.contMDiff_cutoffHeatParametrix hχ hs N s).continuous
  have hcK (s : ℝ) : HasCompactSupport (K s) :=
    B.hasCompactSupport_cutoffHeatParametrix (HasCompactSupport.of_compactSpace χ) N s
  have hif (s : ℝ) {r : ℝ} (hr : 0 < r) : Integrable (fun y => K s y * heatKernel g r x y) μ := by
    apply DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure
      g _ ((hcK s).mul_right)
    exact (hKs s).mul ((continuousOn_heatKernel g).comp_continuous
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)) (fun _ => ⟨hr, mem_univ _⟩))
  have hK : ∀ᶠ s in 𝓝[>] (0 : ℝ), Integrable (K s) μ :=
    Filter.Eventually.of_forall (fun s =>
      DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure
        g (hKs s) (hcK s))
  have hifs : ∀ᶠ s in 𝓝[>] (0 : ℝ), Integrable (fun y => K s y * f s y) μ := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with s hst
    exact hif s (sub_pos.mpr hst)
  have hi₀ : ∀ᶠ s in 𝓝[>] (0 : ℝ), Integrable (fun y => K s y * f₀ y) μ :=
    Filter.Eventually.of_forall (fun s => hif s ht)
  have hbound : ∀ᶠ s in 𝓝[>] (0 : ℝ), (∫ y, ‖K s y‖ ∂μ) ≤ 3 :=
    B.eventually_integral_norm_cutoffHeatParametrix_le_three N χ hχ.continuous
      (HasCompactSupport.of_compactSpace χ) hχp hs
  have hf : TendstoUniformly f f₀ (𝓝[>] (0 : ℝ)) := tendstoUniformly_heatKernel_sub g ht x
  have hlim : Tendsto (fun s => ∫ y, K s y * f₀ y ∂μ)
      (𝓝[>] 0) (𝓝 (heatKernel g t x p)) :=
    B.tendsto_integral_cutoffHeatParametrix_mul N χ (heatKernel g t x) hχ.continuous
      (HasCompactSupport.of_compactSpace χ) hχp hs
      ((continuousOn_heatKernel g).comp_continuous
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)) (fun _ => ⟨ht, mem_univ _⟩))
  have hmain := MeasureTheory.tendsto_integral_mul_of_tendstoUniformly_of_integral_norm_bounded
    hK hifs hi₀ hbound hf hlim
  simpa only [f, K, μ, mul_comm] using hmain

omit [T2Space (TangentBundle I M)] in
private theorem cutoffHeatParametrix_sub_heatKernel_le_of_initial_pairing
    {g : SmoothRiemannianMetric I M} {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    (hs : ∀ q ∈ tsupport χ, ∃ U : Set E, IsOpen U ∧ StarConvex ℝ 0 U ∧
      U ⊆ B.hom.source ∧ q ∈ B.dom ∩ B.inv ⁻¹' U)
    (N : ℕ) {t C : ℝ} (ht : 0 < t) (x : M)
    (hbound : ∀ s ∈ Ioc 0 t, ∀ y, |B.cutoffHeatParametrixResidual χ N s y| ≤ C)
    (hinit : Tendsto (fun s => ∫ y, heatKernel g (t - s) x y *
      B.cutoffHeatParametrix χ N s y ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g)
      (𝓝[>] 0) (𝓝 (heatKernel g t x p))) :
    |B.cutoffHeatParametrix χ N t x - heatKernel g t x p| ≤ t * C := by
  have hcont := (B.contMDiffOn_cutoffHeatParametrixResidual_joint hχ hs N).continuousOn
  let D : Analysis.TimeInterval.RealTimeInterval := Analysis.TimeInterval.RealTimeInterval.openInterval 0 (t + 1) t ⟨ht, by linarith⟩
  have hD : D.carrier ⊆ Ioi 0 := fun _ hs => hs.1
  have hu := B.cutoffHeatParametrix_isHeatForcedOnStationary hχ hs N D hD
  have hint : IntervalIntegrable (fun s => ∫ y, heatKernel g (t - s) x y *
      B.cutoffHeatParametrixResidual χ N s y ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g)
      volume 0 t := by
    apply intervalIntegrable_integral_heatKernel_mul_of_bounded
      (F := B.cutoffHeatParametrixResidual χ N) (C := C) g ht.le x
      (hcont.mono (fun z hz => ⟨hz.1.1, hz.2⟩))
    intro s hs y
    simpa only [Real.norm_eq_abs] using hbound s ⟨hs.1, hs.2.le⟩ y
  have hreg : Ioo 0 t ⊆ D.regular := fun _ hs => ⟨hs.1, by linarith [hs.2]⟩
  have htD : t ∈ D.carrier := ⟨ht, by linarith⟩
  have hf : ∀ s ∈ Ioo 0 t, ∀ᵐ y ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g,
      ‖B.cutoffHeatParametrixResidual χ N s y‖ ≤ C := by
    intro s hs
    exact ae_of_all _ fun y => by simpa only [Real.norm_eq_abs] using hbound s ⟨hs.1, hs.2.le⟩ y
  have h := norm_sub_heatKernel_le_of_initial_pairing_tendsto g hu ht hreg htD x p hint hf
    (by simpa only [sub_zero] using hinit)
  simpa only [sub_zero, Real.norm_eq_abs] using h

private theorem cutoffHeatParametrix_two_centre
    {g : SmoothRiemannianMetric I M} {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) (h0 : (0 : E) ∈ B.hom.source)
    (hn : Module.finrank ℝ E = 2) {χ : M → ℝ} (hχ : χ p = 1) {t : ℝ} (ht : 0 < t) :
    B.cutoffHeatParametrix χ 2 t p =
      1 / (4 * Real.pi * t) + metricScalarAt g p / (24 * Real.pi) +
        t / (4 * Real.pi) * Analysis.Heat.Parametrix.heatParametrixCoefficientInCoordinates g B.hom B.inv
          (fun v => paramDensity g B.hom v / paramDensity g B.hom 0) 2 p := by
  have ha₀ := (B.heatParametrixCoefficientInCoordinates_eventuallyEq h0 0).eq_of_nhds
  have ha₁ := (B.heatParametrixCoefficientInCoordinates_eventuallyEq h0 1).eq_of_nhds
  rw [Analysis.Heat.Parametrix.heatParametrixCoefficient_zero_centre] at ha₀
  rw [Analysis.Heat.Parametrix.heatParametrixCoefficient_one_centre] at ha₁
  simp only [cutoffHeatParametrix, heatParametrix, hχ, branchEnergy_center B h0,
    neg_zero, zero_div, Real.exp_zero, mul_one, one_mul, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, pow_zero, pow_one, ha₀, ha₁, hn]
  norm_num only [Nat.cast_ofNat, show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
  have ht0 := ht.ne'
  field_simp
  ring

theorem cutoffHeatParametrix_sub_heatKernel_le_of_residual_bound
    {g : SmoothRiemannianMetric I M} {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    (hs : ∀ q ∈ tsupport χ, ∃ U : Set E, IsOpen U ∧ StarConvex ℝ 0 U ∧
      U ⊆ B.hom.source ∧ q ∈ B.dom ∩ B.inv ⁻¹' U)
    (hχp : χ p = 1) (N : ℕ) {t C : ℝ} (ht : 0 < t) (x : M)
    (hbound : ∀ s ∈ Ioc 0 t, ∀ y, |B.cutoffHeatParametrixResidual χ N s y| ≤ C) :
    |B.cutoffHeatParametrix χ N t x - heatKernel g t x p| ≤ t * C := by
  exact cutoffHeatParametrix_sub_heatKernel_le_of_initial_pairing B hχ hs N ht x hbound
    (B.tendsto_integral_heatKernel_mul_cutoffHeatParametrix hχ hs hχp N ht x)

end DifferentialGeometry.Geometry.Exponential.Inverse.Branch.ExponentialInverseBranch

namespace DifferentialGeometry.Analysis.Heat.Parametrix
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.DiagonalExponential
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature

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

private theorem exists_heatKernel_diagonal_sub_leading_local_bound_of_isMetricNorm
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (hn : Module.finrank ℝ E = 2) (T : ℝ) (c : M) :
    ∃ U : Set M, IsOpen U ∧ c ∈ U ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Ioc 0 T, ∀ p ∈ U,
        |Heat.Kernel.heatKernel g t p p - 1 / (4 * Real.pi * t) -
          metricScalarAt g p / (24 * Real.pi)| ≤ t * C := by
  let B := standardDiagonalInverseBranch g hEnorm c
  obtain ⟨U, hU, hcU, _, hzero, χ, hχ, _, hχone, _, hsource, C, hC, hres⟩ :=
    B.exists_cutoffHeatParametrix_residual_le_mul_of_finrank_eq_two hn T
  obtain ⟨V, hV, hcV, _, hVreg⟩ :=
    B.exists_contMDiffOn_heatParametrixCoefficientInCoordinates_fixed_prod
  let a : M → ℝ := fun p => heatParametrixCoefficientInCoordinates g
    (B.fixed p).hom (B.fixed p).inv
    (fun v => paramDensity g (B.fixed p).hom v / paramDensity g (B.fixed p).hom 0) 2 p
  have ha : ContinuousAt a c :=
    ((hVreg 2).continuousOn.continuousAt (hV.mem_nhds hcV)).comp
      (f := fun p : M => (p, p)) (continuousAt_id.prodMk continuousAt_id)
  have hb : ∀ᶠ p in 𝓝 c, |a p| < |a c| + 1 :=
    ha.abs (Iio_mem_nhds (by linarith : |a c| < |a c| + 1))
  obtain ⟨W, hWsub, hW, hcW⟩ := mem_nhds_iff.mp hb
  let A := |a c| + 1
  refine ⟨U ∩ W, hU.inter hW, ⟨hcU, hcW⟩, C * |T| + A / (4 * Real.pi),
    add_nonneg (mul_nonneg hC (abs_nonneg T)) (by dsimp [A]; positivity), ?_⟩
  intro t ht p hp
  have hpU : p ∈ closure U := subset_closure hp.1
  have hχp : χ p = 1 := (hχone p hpU).eq_of_nhds
  have herr := (B.fixed p).cutoffHeatParametrix_sub_heatKernel_le_of_residual_bound
    hχ (hsource p hpU) hχp 2 ht.1 p (C := C * |T|) (by
      intro s hs y
      rw [← (B.fixed p).cutoffHeatParametrix_residual
        (hχ.of_le ENat.LEInfty.out) (hsource p hpU) 2 hs.1 y]
      exact (hres p hpU s ⟨hs.1, hs.2.trans ht.2⟩ y).trans
        (mul_le_mul_of_nonneg_left ((hs.2.trans ht.2).trans (le_abs_self T)) hC))
  have hcentre := (B.fixed p).cutoffHeatParametrix_two_centre (hzero p hpU) hn hχp ht.1
  have haBound : |a p| ≤ A := (hWsub hp.2).le
  have htail : |t / (4 * Real.pi) * a p| ≤ t * (A / (4 * Real.pi)) := by
    rw [abs_mul, abs_of_nonneg (div_nonneg ht.1.le (by positivity) : 0 ≤ t / (4 * Real.pi))]
    calc
      t / (4 * Real.pi) * |a p| ≤ t / (4 * Real.pi) * A :=
        mul_le_mul_of_nonneg_left haBound (div_nonneg ht.1.le (by positivity))
      _ = t * (A / (4 * Real.pi)) := by ring
  calc
    |Heat.Kernel.heatKernel g t p p - 1 / (4 * Real.pi * t) - metricScalarAt g p / (24 * Real.pi)| =
        |(Heat.Kernel.heatKernel g t p p - (B.fixed p).cutoffHeatParametrix χ 2 t p) +
          t / (4 * Real.pi) * a p| := by rw [hcentre]; congr 1; dsimp [a]; ring
    _ ≤ |Heat.Kernel.heatKernel g t p p - (B.fixed p).cutoffHeatParametrix χ 2 t p| +
        |t / (4 * Real.pi) * a p| := abs_add_le _ _
    _ ≤ t * (C * |T|) + t * (A / (4 * Real.pi)) :=
      add_le_add (by rwa [abs_sub_comm]) htail
    _ = t * (C * |T| + A / (4 * Real.pi)) := by ring

end DifferentialGeometry.Analysis.Heat.Parametrix

namespace DifferentialGeometry.Analysis.Heat.Parametrix

open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

theorem exists_heatKernel_diagonal_sub_leading_local_bound
    (g : SmoothRiemannianMetric I M) (hn : Module.finrank ℝ E = 2) (T : ℝ) (c : M) :
    ∃ U : Set M, IsOpen U ∧ c ∈ U ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Ioc 0 T, ∀ p ∈ U,
        |Heat.Kernel.heatKernel g t p p - 1 / (4 * Real.pi * t) -
          Geometry.Curvature.metricScalarAt g p / (24 * Real.pi)| ≤ t * C := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
  let : CompleteSpace M := inferInstance
  have hEnorm : IsMetricNorm g := isMetricNorm_of_riemannianBundle g
  exact exists_heatKernel_diagonal_sub_leading_local_bound_of_isMetricNorm g hEnorm hn T c

end DifferentialGeometry.Analysis.Heat.Parametrix
