module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

section RegularityBody

set_option autoImplicit false
noncomputable section

namespace ContinuousLinearMap

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private def operatorTraceCLM : (E →L[ℝ] E) →L[ℝ] ℝ :=
  ((LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap

private theorem operatorTraceCLM_apply (A : E →L[ℝ] E) :
    operatorTraceCLM A = LinearMap.trace ℝ E A.toLinearMap := rfl

theorem continuousWithinAt_rankOneKernelProjection
    {T : Type*} [TopologicalSpace T] {J : Set T} {b : T}
    {A : T → (E →L[ℝ] E)} (hA : ContinuousWithinAt A J b)
    (hτ : LinearMap.trace ℝ E (A b).toLinearMap ≠ 0) :
    ContinuousWithinAt (fun t => ContinuousLinearMap.id ℝ E -
      (LinearMap.trace ℝ E (A t).toLinearMap)⁻¹ • A t) J b := by
  have htrace : ContinuousWithinAt
      (fun t => LinearMap.trace ℝ E (A t).toLinearMap) J b :=
    operatorTraceCLM.continuous.continuousAt.comp_continuousWithinAt hA
  exact continuousWithinAt_const.sub ((htrace.inv₀ hτ).smul hA)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem fderiv_rankOneKernelProjection_apply
    {A : F → (E →L[ℝ] E)} {x : F} (hA : DifferentiableAt ℝ A x)
    (hτ : LinearMap.trace ℝ E (A x).toLinearMap ≠ 0) (v : F) :
    fderiv ℝ (fun y => ContinuousLinearMap.id ℝ E -
        (LinearMap.trace ℝ E (A y).toLinearMap)⁻¹ • A y) x v =
      -(LinearMap.trace ℝ E (A x).toLinearMap)⁻¹ • fderiv ℝ A x v +
        (((LinearMap.trace ℝ E (A x).toLinearMap) ^ 2)⁻¹ *
          LinearMap.trace ℝ E (fderiv ℝ A x v).toLinearMap) • A x := by
  have htrace := (operatorTraceCLM (E := E)).hasFDerivAt.comp x hA.hasFDerivAt
  have hinv := (hasFDerivAt_inv hτ).comp x htrace
  have hfull := (hinv.smul hA.hasFDerivAt).const_sub (ContinuousLinearMap.id ℝ E)
  simp only [Function.comp_def, operatorTraceCLM_apply] at hfull
  simp only [Pi.smul_apply'] at hfull
  rw [hfull.fderiv]
  simp only [_root_.neg_apply, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    operatorTraceCLM_apply, smul_eq_mul]
  module

theorem continuousWithinAt_fderiv_rankOneKernelProjection
    [FiniteDimensional ℝ F]
    {T : Type*} [TopologicalSpace T] {J : Set T} {b : T} (hb : b ∈ J)
    {A : T → F → (E →L[ℝ] E)} {x : F}
    (hspace : ∀ t ∈ J, DifferentiableAt ℝ (A t) x)
    (hvalue : ContinuousWithinAt (fun t => A t x) J b)
    (hjet : ContinuousWithinAt (fun t => fderiv ℝ (A t) x) J b)
    (hτ : LinearMap.trace ℝ E (A b x).toLinearMap ≠ 0) :
    ContinuousWithinAt (fun t => fderiv ℝ (fun y => ContinuousLinearMap.id ℝ E -
      (LinearMap.trace ℝ E (A t y).toLinearMap)⁻¹ • A t y) x) J b := by
  have htrace : ContinuousWithinAt
      (fun t => LinearMap.trace ℝ E (A t x).toLinearMap) J b :=
    operatorTraceCLM.continuous.continuousAt.comp_continuousWithinAt hvalue
  have hne := htrace.eventually (eventually_ne_nhds hτ)
  apply continuousWithinAt_clm_apply.mpr
  intro v
  have hjetv := hjet.clm_apply
    (continuousWithinAt_const : ContinuousWithinAt (fun _ : T => v) J b)
  have htracedJet : ContinuousWithinAt
      (fun t => LinearMap.trace ℝ E (fderiv ℝ (A t) x v).toLinearMap) J b :=
    operatorTraceCLM.continuous.continuousAt.comp_continuousWithinAt hjetv
  have hc := ((htrace.inv₀ hτ).neg.smul hjetv).add
    ((((htrace.pow 2).inv₀ (pow_ne_zero 2 hτ)).mul htracedJet).smul hvalue)
  have heq : (fun t => fderiv ℝ (fun y => ContinuousLinearMap.id ℝ E -
        (LinearMap.trace ℝ E (A t y).toLinearMap)⁻¹ • A t y) x v) =ᶠ[𝓝[J] b]
      (fun t => -(LinearMap.trace ℝ E (A t x).toLinearMap)⁻¹ • fderiv ℝ (A t) x v +
        (((LinearMap.trace ℝ E (A t x).toLinearMap) ^ 2)⁻¹ *
          LinearMap.trace ℝ E (fderiv ℝ (A t) x v).toLinearMap) • A t x) := by
    filter_upwards [hne, self_mem_nhdsWithin] with t ht htJ
    exact fderiv_rankOneKernelProjection_apply (hspace t htJ) ht v
  change Tendsto _ (𝓝[J] b) (𝓝 _)
  dsimp only
  rw [fderiv_rankOneKernelProjection_apply (hspace b hb) hτ v]
  exact hc.congr' heq.symm

end ContinuousLinearMap
end
end RegularityBody


set_option autoImplicit false
noncomputable section

namespace LinearMap

open scoped RealInnerProductSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

theorem comp_self_eq_trace_smul_of_rank_one (A : V →ₗ[ℝ] V)
    (hr : Module.finrank ℝ (LinearMap.range A) = 1) :
    A.comp A = LinearMap.trace ℝ V A • A := by
  let R := LinearMap.range A
  let B : R →ₗ[ℝ] R := A.rangeRestrict.comp R.subtype
  obtain ⟨c, hc, _⟩ := B.existsUnique_eq_smul_id_of_finrank_eq_one hr
  have htrace : LinearMap.trace ℝ V A = c := by
    have hcyclic := LinearMap.trace_comp_comm' A.rangeRestrict R.subtype
    have hfactor : R.subtype.comp A.rangeRestrict = A := rfl
    rw [hfactor] at hcyclic
    change LinearMap.trace ℝ V A = LinearMap.trace ℝ R B at hcyclic
    rw [hcyclic, hc, _root_.map_smul, LinearMap.trace_id, hr, Nat.cast_one, smul_eq_mul, mul_one]
  rw [htrace]
  ext v
  have hv := congrArg (fun F : R →ₗ[ℝ] R => (F (A.rangeRestrict v) : V)) hc
  exact hv

def rankOneKernelProjection (A : V →ₗ[ℝ] V) : V →ₗ[ℝ] V :=
  LinearMap.id - (LinearMap.trace ℝ V A)⁻¹ • A

private theorem projection_mem_ker (A : V →ₗ[ℝ] V)
    (hr : Module.finrank ℝ (LinearMap.range A) = 1)
    (hτ : LinearMap.trace ℝ V A ≠ 0) (v : V) :
    rankOneKernelProjection A v ∈ LinearMap.ker A := by
  have hsq := congrArg (fun F : V →ₗ[ℝ] V => F v)
    (comp_self_eq_trace_smul_of_rank_one A hr)
  change A (A v) = LinearMap.trace ℝ V A • A v at hsq
  change A (v - (LinearMap.trace ℝ V A)⁻¹ • A v) = 0
  rw [_root_.map_sub, _root_.map_smul, hsq, smul_smul, inv_mul_cancel₀ hτ, one_smul, sub_self]

omit [FiniteDimensional ℝ V] in
private theorem projection_eq_self (A : V →ₗ[ℝ] V) {v : V}
    (hv : v ∈ LinearMap.ker A) : rankOneKernelProjection A v = v := by
  change v - (LinearMap.trace ℝ V A)⁻¹ • A v = v
  rw [LinearMap.mem_ker.mp hv, smul_zero, sub_zero]

theorem rankOneKernelProjection_idempotent_range (A : V →ₗ[ℝ] V)
    (hr : Module.finrank ℝ (LinearMap.range A) = 1)
    (hτ : LinearMap.trace ℝ V A ≠ 0) :
    (rankOneKernelProjection A).comp (rankOneKernelProjection A) =
        rankOneKernelProjection A ∧
      LinearMap.range (rankOneKernelProjection A) = LinearMap.ker A := by
  constructor
  · ext v
    exact projection_eq_self A (projection_mem_ker A hr hτ v)
  · apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      exact projection_mem_ker A hr hτ v
    · intro v hv
      exact ⟨v, projection_eq_self A hv⟩

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem trace_ne_zero_of_symmetric_rank_one (A : E →ₗ[ℝ] E)
    (hA : A.IsSymmetric) (hr : Module.finrank ℝ (LinearMap.range A) = 1) :
    LinearMap.trace ℝ E A ≠ 0 := by
  intro hτ
  have hsq : A.comp A = 0 := by
    rw [comp_self_eq_trace_smul_of_rank_one A hr, hτ, zero_smul]
  have hzero : A = 0 := by
    ext v
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [hA v (A v)]
    have hv := congrArg (fun F : E →ₗ[ℝ] E => F v) hsq
    change A (A v) = 0 at hv
    rw [hv, inner_zero_right]
  subst A
  have hbottom : LinearMap.range (0 : E →ₗ[ℝ] E) = ⊥ := LinearMap.range_zero
  rw [hbottom, finrank_bot] at hr
  exact Nat.zero_ne_one hr

theorem rankOneKernelProjection_eq_starProjection (A : E →ₗ[ℝ] E)
    (hA : A.IsSymmetric) (hr : Module.finrank ℝ (LinearMap.range A) = 1) :
    rankOneKernelProjection A = (LinearMap.ker A).starProjection.toLinearMap := by
  ext v
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (projection_mem_ker A hr (trace_ne_zero_of_symmetric_rank_one A hA hr) v)
  intro w hw
  change ⟪v - (v - (LinearMap.trace ℝ E A)⁻¹ • A v), w⟫ = 0
  rw [sub_sub_cancel, real_inner_smul_left, hA v w, LinearMap.mem_ker.mp hw,
    inner_zero_right, mul_zero]

end InnerProduct
end LinearMap
