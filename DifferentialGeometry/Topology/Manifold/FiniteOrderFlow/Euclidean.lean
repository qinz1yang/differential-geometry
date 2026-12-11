module

public import DifferentialGeometry.Topology.Manifold.FiniteOrderFlow.FibreTransport

public section

set_option autoImplicit false

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.Manifold.FiniteOrderFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contMDiff_timeDependentField_of_contDiff {n : WithTop ℕ∞} {V : ℝ → E → E}
    (hV : ContDiff ℝ n (fun q : ℝ × E => V q.1 q.2)) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E).tangent n
      (fun q : ℝ × E => (⟨q.2, V q.1 q.2⟩ : TangentBundle 𝓘(ℝ, E) E)) := by
  have hV' : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) n (fun q : ℝ × E => V q.1 q.2) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hV.contMDiff
  intro q₀
  apply Bundle.contMDiffAt_totalSpace_iff.2
  refine ⟨contMDiff_snd.contMDiffAt, ?_⟩
  convert! (hV' q₀) with q
  simp

section Bindings

variable [FiniteDimensional ℝ E]

theorem exists_compactSupport_flow_Ck_euclidean {r : ℕ} (hr : 1 ≤ r) {V : ℝ → E → E}
    (hV : ContDiff ℝ r (fun q : ℝ × E => V q.1 q.2)) {K : Set E} (hK : IsCompact K)
    (hsupp : ∀ t x, x ∉ K → V t x = 0) :
    ∃ Φ : ℝ → ℝ → E → E,
      ContDiff ℝ r (fun q : (ℝ × ℝ) × E => Φ q.1.1 q.1.2 q.2) ∧
      (∀ s x, Φ s s x = x) ∧
      (∀ s t u x, Φ t u (Φ s t x) = Φ s u x) ∧
      (∀ s t x, HasDerivAt (Φ s · x) (V t (Φ s t x)) t) ∧
      ∀ s t x, x ∉ K → Φ s t x = x := by
  obtain ⟨Φ, hΦ, hself, htrans, hderiv, hid, -⟩ :=
    Analysis.ODE.exists_compactSupport_flow_Ck (I := 𝓘(ℝ, E)) hr V
      (contMDiff_timeDependentField_of_contDiff hV) hK hsupp
  have hΦcd : ContDiff ℝ r (fun q : (ℝ × ℝ) × E => Φ q.1.1 q.1.2 q.2) := by
    have hid' : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × E) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, E)) r
        (fun q : (ℝ × ℝ) × E => ((q.1.1, q.1.2), q.2)) :=
      ((contDiff_fst.fst.contMDiff).prodMk (contDiff_fst.snd.contMDiff)).prodMk
        contDiff_snd.contMDiff
    exact (hΦ.comp hid').contDiff
  exact ⟨Φ, hΦcd, hself, htrans,
    fun s t x => hasDerivAt_iff_hasFDerivAt.2 (hderiv s t x).hasFDerivAt, hid⟩

theorem exists_compactSupport_isotopy_fibre_Ck_euclidean {r : ℕ} (hr : 1 ≤ r)
    {V : ℝ → E → E} (hV : ContDiff ℝ r (fun q : ℝ × E => V q.1 q.2)) {K : Set E}
    (hK : IsCompact K) (hsupp : ∀ t x, x ∉ K → V t x = 0)
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {F : ℝ × E → F'} (hFc : Continuous F) {X : Set F'} {O : Set (ℝ × E)} (hO : IsOpen O)
    (hXO : F ⁻¹' X ⊆ O) (hF : ∀ p ∈ O, DifferentiableAt ℝ F p)
    (htransport : ∀ p ∈ O, fderiv ℝ F p ((1 : ℝ), V p.1 p.2) = 0) :
    ∃ Φ : ℝ → ℝ → E ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E,
      ContDiff ℝ r (fun q : (ℝ × ℝ) × E => Φ q.1.1 q.1.2 q.2) ∧
      (∀ s, Φ s s = Diffeomorph.refl 𝓘(ℝ, E) E r) ∧
      (∀ s t x, x ∉ K → Φ s t x = x) ∧
      (∀ s t x, F (s, x) ∈ X → F (t, Φ s t x) = F (s, x)) ∧
      ∀ s t, Φ s t '' {x | F (s, x) ∈ X} = {x | F (t, x) ∈ X} := by
  have hFm : ∀ p ∈ O, MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F') F p := by
    intro p hp
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (hF p hp).mdifferentiableAt
  have hmf : ∀ p : ℝ × E, mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F') F p = fderiv ℝ F p := by
    intro p
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact mfderiv_eq_fderiv
  obtain ⟨Φ, hΦ, hself, hid, hval, himage⟩ :=
    exists_compactSupport_isotopy_fibre_Ck (I := 𝓘(ℝ, E)) hr V
      (contMDiff_timeDependentField_of_contDiff hV) hK hsupp hFc hO hXO hFm
      (fun p hp => by rw [hmf p]; exact htransport p hp)
  have hΦcd : ContDiff ℝ r (fun q : (ℝ × ℝ) × E => Φ q.1.1 q.1.2 q.2) := by
    have hid' : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × E) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, E)) r
        (fun q : (ℝ × ℝ) × E => ((q.1.1, q.1.2), q.2)) :=
      ((contDiff_fst.fst.contMDiff).prodMk (contDiff_fst.snd.contMDiff)).prodMk
        contDiff_snd.contMDiff
    exact (hΦ.comp hid').contDiff
  exact ⟨Φ, hΦcd, hself, hid, hval, himage⟩

end Bindings

end DifferentialGeometry.Topology.Manifold.FiniteOrderFlow
