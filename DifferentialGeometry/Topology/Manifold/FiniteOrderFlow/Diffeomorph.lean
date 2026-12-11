module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.FiniteOrder.CompactSupportFlow

open DifferentialGeometry.Analysis.ODE

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.Manifold.FiniteOrderFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [BoundarylessManifold I M]
  [IsManifold I ∞ M]

def finiteOrderFlowDiffeomorph {r : ℕ} (hr : 1 ≤ r) (V : ℝ → (x : M) → TangentSpace I x)
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent r
      (fun q : ℝ × M => (⟨q.2, V q.1 q.2⟩ : TangentBundle I M)))
    {K : Set M} (hK : IsCompact K) (hsupp : ∀ t x, x ∉ K → V t x = 0) (s t : ℝ) :
    M ≃ₘ^r⟮I, I⟯ M where
  toFun := finiteOrderFlow V s t
  invFun := finiteOrderFlow V t s
  left_inv x := by
    have hW := (contMDiff_autonomizedFlowVF_section V hV).of_le
      (show (1 : WithTop ℕ∞) ≤ r by exact_mod_cast hr)
    rw [finiteOrderFlow_trans V hW hK hsupp, finiteOrderFlow_self V hW hK hsupp]
  right_inv x := by
    have hW := (contMDiff_autonomizedFlowVF_section V hV).of_le
      (show (1 : WithTop ℕ∞) ≤ r by exact_mod_cast hr)
    rw [finiteOrderFlow_trans V hW hK hsupp, finiteOrderFlow_self V hW hK hsupp]
  contMDiff_toFun :=
    (contMDiff_finiteOrderFlow (n := r) (by exact_mod_cast hr) V hV hK hsupp).comp
      ((contMDiff_const (c := ((s, t) : ℝ × ℝ))).prodMk contMDiff_id)
  contMDiff_invFun :=
    (contMDiff_finiteOrderFlow (n := r) (by exact_mod_cast hr) V hV hK hsupp).comp
      ((contMDiff_const (c := ((t, s) : ℝ × ℝ))).prodMk contMDiff_id)

section API

variable {r : ℕ} (hr : 1 ≤ r) (V : ℝ → (x : M) → TangentSpace I x)
  (hV : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent r
    (fun q : ℝ × M => (⟨q.2, V q.1 q.2⟩ : TangentBundle I M)))
  {K : Set M} (hK : IsCompact K) (hsupp : ∀ t x, x ∉ K → V t x = 0)

@[simp] theorem finiteOrderFlowDiffeomorph_apply (s t : ℝ) (x : M) :
    finiteOrderFlowDiffeomorph hr V hV hK hsupp s t x = finiteOrderFlow V s t x :=
  rfl

@[simp] theorem finiteOrderFlowDiffeomorph_symm (s t : ℝ) :
    (finiteOrderFlowDiffeomorph hr V hV hK hsupp s t).symm =
      finiteOrderFlowDiffeomorph hr V hV hK hsupp t s :=
  rfl

@[simp] theorem finiteOrderFlowDiffeomorph_self (s : ℝ) :
    finiteOrderFlowDiffeomorph hr V hV hK hsupp s s = Diffeomorph.refl I M r := by
  have hW := (contMDiff_autonomizedFlowVF_section V hV).of_le
    (show (1 : WithTop ℕ∞) ≤ r by exact_mod_cast hr)
  ext x
  exact finiteOrderFlow_self V hW hK hsupp s x

theorem finiteOrderFlowDiffeomorph_trans (s t u : ℝ) :
    (finiteOrderFlowDiffeomorph hr V hV hK hsupp s t).trans
        (finiteOrderFlowDiffeomorph hr V hV hK hsupp t u) =
      finiteOrderFlowDiffeomorph hr V hV hK hsupp s u := by
  have hW := (contMDiff_autonomizedFlowVF_section V hV).of_le
    (show (1 : WithTop ℕ∞) ≤ r by exact_mod_cast hr)
  ext x
  exact finiteOrderFlow_trans V hW hK hsupp s t u x

theorem finiteOrderFlowDiffeomorph_eq_self_of_not_mem (s t : ℝ) {x : M} (hx : x ∉ K) :
    finiteOrderFlowDiffeomorph hr V hV hK hsupp s t x = x := by
  have hW := (contMDiff_autonomizedFlowVF_section V hV).of_le
    (show (1 : WithTop ℕ∞) ≤ r by exact_mod_cast hr)
  exact finiteOrderFlow_eq_self_of_forall_eq_zero V hW (fun t => hsupp t x hx) s t

theorem contMDiff_finiteOrderFlowDiffeomorph :
    ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I) I r
      (fun q : (ℝ × ℝ) × M => finiteOrderFlowDiffeomorph hr V hV hK hsupp q.1.1 q.1.2 q.2) :=
  contMDiff_finiteOrderFlow (n := r) (by exact_mod_cast hr) V hV hK hsupp

end API

theorem exists_compactSupport_diffeomorph_flow_Ck {r : ℕ} (hr : 1 ≤ r)
    (V : ℝ → (x : M) → TangentSpace I x)
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent r
      (fun q : ℝ × M => (⟨q.2, V q.1 q.2⟩ : TangentBundle I M)))
    {K : Set M} (hK : IsCompact K) (hsupp : ∀ t x, x ∉ K → V t x = 0) :
    ∃ Φ : ℝ → ℝ → M ≃ₘ^r⟮I, I⟯ M,
      ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I) I r
        (fun q : (ℝ × ℝ) × M => Φ q.1.1 q.1.2 q.2) ∧
      (∀ s, Φ s s = Diffeomorph.refl I M r) ∧
      (∀ s t, (Φ s t).symm = Φ t s) ∧
      (∀ s t u, (Φ s t).trans (Φ t u) = Φ s u) ∧
      (∀ s t x, HasMFDerivAt 𝓘(ℝ, ℝ) I (Φ s · x) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (V t (Φ s t x)))) ∧
      ∀ s t x, x ∉ K → Φ s t x = x := by
  have hW := (contMDiff_autonomizedFlowVF_section V hV).of_le
    (show (1 : WithTop ℕ∞) ≤ r by exact_mod_cast hr)
  exact ⟨finiteOrderFlowDiffeomorph hr V hV hK hsupp,
    contMDiff_finiteOrderFlowDiffeomorph hr V hV hK hsupp,
    finiteOrderFlowDiffeomorph_self hr V hV hK hsupp,
    finiteOrderFlowDiffeomorph_symm hr V hV hK hsupp,
    finiteOrderFlowDiffeomorph_trans hr V hV hK hsupp,
    fun s t x => hasMFDerivAt_finiteOrderFlow V hW hK hsupp s t x,
    fun s t _ hx => finiteOrderFlowDiffeomorph_eq_self_of_not_mem hr V hV hK hsupp s t hx⟩

end DifferentialGeometry.Topology.Manifold.FiniteOrderFlow
