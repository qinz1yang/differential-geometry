module

public import DifferentialGeometry.Topology.Manifold.FiniteOrderFlow.SublevelInvariance
public import DifferentialGeometry.Topology.Manifold.FiniteOrderFlow.TimeLift

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Topology.Manifold.FiniteOrderFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]

def finiteOrderFlowDiffeomorphENat {n : ℕ∞} (hn : 1 ≤ n) (V : ℝ → (x : M) → TangentSpace I x)
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent n
      (fun q : ℝ × M => (⟨q.2, V q.1 q.2⟩ : TangentBundle I M)))
    {K : Set M} (hK : IsCompact K) (hsupp : ∀ t x, x ∉ K → V t x = 0) (s t : ℝ) :
    M ≃ₘ^n⟮I, I⟯ M where
  toFun := Analysis.ODE.finiteOrderFlow V s t
  invFun := Analysis.ODE.finiteOrderFlow V t s
  left_inv x := by
    have hW := (Analysis.ODE.contMDiff_autonomizedFlowVF_section V hV).of_le
      (show (1 : WithTop ℕ∞) ≤ n by exact_mod_cast hn)
    rw [Analysis.ODE.finiteOrderFlow_trans V hW hK hsupp, Analysis.ODE.finiteOrderFlow_self V hW hK hsupp]
  right_inv x := by
    have hW := (Analysis.ODE.contMDiff_autonomizedFlowVF_section V hV).of_le
      (show (1 : WithTop ℕ∞) ≤ n by exact_mod_cast hn)
    rw [Analysis.ODE.finiteOrderFlow_trans V hW hK hsupp, Analysis.ODE.finiteOrderFlow_self V hW hK hsupp]
  contMDiff_toFun :=
    (Analysis.ODE.contMDiff_finiteOrderFlow hn V hV hK hsupp).comp
      ((contMDiff_const (c := ((s, t) : ℝ × ℝ))).prodMk contMDiff_id)
  contMDiff_invFun :=
    (Analysis.ODE.contMDiff_finiteOrderFlow hn V hV hK hsupp).comp
      ((contMDiff_const (c := ((t, s) : ℝ × ℝ))).prodMk contMDiff_id)

section API

variable {n : ℕ∞} (hn : 1 ≤ n) (V : ℝ → (x : M) → TangentSpace I x)
  (hV : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent n
    (fun q : ℝ × M => (⟨q.2, V q.1 q.2⟩ : TangentBundle I M)))
  {K : Set M} (hK : IsCompact K) (hsupp : ∀ t x, x ∉ K → V t x = 0)

@[simp] theorem finiteOrderFlowDiffeomorphENat_apply (s t : ℝ) (x : M) :
    finiteOrderFlowDiffeomorphENat hn V hV hK hsupp s t x = Analysis.ODE.finiteOrderFlow V s t x :=
  rfl

theorem finiteOrderFlowDiffeomorphENat_self (s : ℝ) :
    finiteOrderFlowDiffeomorphENat hn V hV hK hsupp s s = Diffeomorph.refl I M n := by
  have hW := (Analysis.ODE.contMDiff_autonomizedFlowVF_section V hV).of_le
    (show (1 : WithTop ℕ∞) ≤ n by exact_mod_cast hn)
  ext x
  exact Analysis.ODE.finiteOrderFlow_self V hW hK hsupp s x

theorem finiteOrderFlowDiffeomorphENat_eq_self_of_not_mem (s t : ℝ) {x : M} (hx : x ∉ K) :
    finiteOrderFlowDiffeomorphENat hn V hV hK hsupp s t x = x := by
  have hW := (Analysis.ODE.contMDiff_autonomizedFlowVF_section V hV).of_le
    (show (1 : WithTop ℕ∞) ≤ n by exact_mod_cast hn)
  exact Analysis.ODE.finiteOrderFlow_eq_self_of_forall_eq_zero V hW (fun t => hsupp t x hx) s t

theorem contMDiff_finiteOrderFlowDiffeomorphENat :
    ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I) I n
      (fun q : (ℝ × ℝ) × M => finiteOrderFlowDiffeomorphENat hn V hV hK hsupp q.1.1 q.1.2 q.2) :=
  Analysis.ODE.contMDiff_finiteOrderFlow hn V hV hK hsupp

end API

variable [SigmaCompactSpace M]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

theorem exists_isotopy_regularSublevel_ENat {n : ℕ∞} (hn : 1 ≤ n) {m : WithTop ℕ∞}
    (hmn : (n : WithTop ℕ∞) + 1 ≤ m)
    {Ψ : ℝ × M → G} (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, G) m Ψ)
    {B : ℝ × M → ℝ} (hB : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) m B)
    (htrans : ∀ q : ℝ × M, Ψ q = 0 → 0 ≤ B q →
      Surjective (mfderiv I 𝓘(ℝ, G) (fun y => Ψ (q.1, y)) q.2))
    (htransb : ∀ q : ℝ × M, Ψ q = 0 → B q = 0 →
      Surjective (mfderiv I 𝓘(ℝ, G × ℝ) (fun y => (Ψ (q.1, y), B (q.1, y))) q.2))
    {S : Set M} (hS : IsCompact S) (hWS : ∀ q : ℝ × M, Ψ q = 0 → 0 ≤ B q → q.2 ∈ S)
    {N : Set M} (hN : IsOpen N) (hSN : S ⊆ N) :
    ∃ (K : Set M) (Φ : ℝ → ℝ → M ≃ₘ^n⟮I, I⟯ M),
      IsCompact K ∧ K ⊆ N ∧
      ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I) I n
        (fun q : (ℝ × ℝ) × M => Φ q.1.1 q.1.2 q.2) ∧
      (∀ s, Φ s s = Diffeomorph.refl I M n) ∧
      (∀ s t x, x ∉ K → Φ s t x = x) ∧
      (∀ s t, Φ s t '' {x | Ψ (s, x) = 0 ∧ 0 ≤ B (s, x)} = {x | Ψ (t, x) = 0 ∧ 0 ≤ B (t, x)}) ∧
      ∀ s t, Φ s t '' {x | Ψ (s, x) = 0 ∧ B (s, x) = 0} = {x | Ψ (t, x) = 0 ∧ B (t, x) = 0} := by
  have hm0 : m ≠ 0 := by
    intro h
    rw [h] at hmn
    exact absurd hmn (by simp)
  obtain ⟨V, K, O, O', hV, hK, hKN, hsupp, hO, hWO, hO', hbO', hΨt, hBt⟩ :=
    exists_timeLift_field_Cn hmn hΨ hB htrans htransb hS hWS hN hSN
  have hn' : (1 : WithTop ℕ∞) ≤ n := by exact_mod_cast hn
  have himg := image_finiteOrderFlow_sublevel hn' V hV hK hsupp hΨ.continuous hB.continuous hO hO'
    hWO hbO' (fun q _ => hΨ.mdifferentiable hm0 q) (fun q _ => hB.mdifferentiable hm0 q) hΨt hBt
  exact ⟨K, finiteOrderFlowDiffeomorphENat hn V hV hK hsupp, hK, hKN,
    contMDiff_finiteOrderFlowDiffeomorphENat hn V hV hK hsupp,
    finiteOrderFlowDiffeomorphENat_self hn V hV hK hsupp,
    fun s t _ hx => finiteOrderFlowDiffeomorphENat_eq_self_of_not_mem hn V hV hK hsupp s t hx,
    fun s t => (himg s t).1, fun s t => (himg s t).2⟩

theorem exists_isotopy_regularSublevel_Cn {r : ℕ} (hr : 1 ≤ r)
    {Ψ : ℝ × M → G} (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, G) (r + 1) Ψ)
    {B : ℝ × M → ℝ} (hB : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (r + 1) B)
    (htrans : ∀ q : ℝ × M, Ψ q = 0 → 0 ≤ B q →
      Surjective (mfderiv I 𝓘(ℝ, G) (fun y => Ψ (q.1, y)) q.2))
    (htransb : ∀ q : ℝ × M, Ψ q = 0 → B q = 0 →
      Surjective (mfderiv I 𝓘(ℝ, G × ℝ) (fun y => (Ψ (q.1, y), B (q.1, y))) q.2))
    {S : Set M} (hS : IsCompact S) (hWS : ∀ q : ℝ × M, Ψ q = 0 → 0 ≤ B q → q.2 ∈ S)
    {N : Set M} (hN : IsOpen N) (hSN : S ⊆ N) :
    ∃ (K : Set M) (Φ : ℝ → ℝ → M ≃ₘ^r⟮I, I⟯ M),
      IsCompact K ∧ K ⊆ N ∧
      ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I) I r
        (fun q : (ℝ × ℝ) × M => Φ q.1.1 q.1.2 q.2) ∧
      (∀ s, Φ s s = Diffeomorph.refl I M r) ∧
      (∀ s t x, x ∉ K → Φ s t x = x) ∧
      (∀ s t, Φ s t '' {x | Ψ (s, x) = 0 ∧ 0 ≤ B (s, x)} = {x | Ψ (t, x) = 0 ∧ 0 ≤ B (t, x)}) ∧
      ∀ s t, Φ s t '' {x | Ψ (s, x) = 0 ∧ B (s, x) = 0} = {x | Ψ (t, x) = 0 ∧ B (t, x) = 0} :=
  exists_isotopy_regularSublevel_ENat (n := (r : ℕ∞)) (by exact_mod_cast hr) le_rfl hΨ hB
    htrans htransb hS hWS hN hSN

theorem exists_isotopy_regularSublevel_smooth
    {Ψ : ℝ × M → G} (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, G) ∞ Ψ)
    {B : ℝ × M → ℝ} (hB : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ B)
    (htrans : ∀ q : ℝ × M, Ψ q = 0 → 0 ≤ B q →
      Surjective (mfderiv I 𝓘(ℝ, G) (fun y => Ψ (q.1, y)) q.2))
    (htransb : ∀ q : ℝ × M, Ψ q = 0 → B q = 0 →
      Surjective (mfderiv I 𝓘(ℝ, G × ℝ) (fun y => (Ψ (q.1, y), B (q.1, y))) q.2))
    {S : Set M} (hS : IsCompact S) (hWS : ∀ q : ℝ × M, Ψ q = 0 → 0 ≤ B q → q.2 ∈ S)
    {N : Set M} (hN : IsOpen N) (hSN : S ⊆ N) :
    ∃ (K : Set M) (Φ : ℝ → ℝ → M ≃ₘ^∞⟮I, I⟯ M),
      IsCompact K ∧ K ⊆ N ∧
      ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I) I ∞
        (fun q : (ℝ × ℝ) × M => Φ q.1.1 q.1.2 q.2) ∧
      (∀ s, Φ s s = Diffeomorph.refl I M ∞) ∧
      (∀ s t x, x ∉ K → Φ s t x = x) ∧
      (∀ s t, Φ s t '' {x | Ψ (s, x) = 0 ∧ 0 ≤ B (s, x)} = {x | Ψ (t, x) = 0 ∧ 0 ≤ B (t, x)}) ∧
      ∀ s t, Φ s t '' {x | Ψ (s, x) = 0 ∧ B (s, x) = 0} = {x | Ψ (t, x) = 0 ∧ B (t, x) = 0} :=
  exists_isotopy_regularSublevel_ENat (n := ⊤) le_top (by simp) hΨ hB htrans htransb hS hWS hN
    hSN

end DifferentialGeometry.Topology.Manifold.FiniteOrderFlow
