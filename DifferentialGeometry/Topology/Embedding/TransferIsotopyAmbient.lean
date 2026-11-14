module

public import DifferentialGeometry.Topology.Manifold.FamilyIsotopyMain

@[expose] public section

open DifferentialGeometry.RicciFlow.LongTime

set_option autoImplicit false
open scoped Manifold ContDiff Topology
open Set Function
noncomputable section
namespace DifferentialGeometry.RicciFlow.LongTime


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

theorem transfer_ambient_isotopy
    {F : ℝ × M → M} {J : Set ℝ} {U : Set M} (hJ : IsOpen J) (hU : IsOpen U)
    {K : Set M} (hK : IsCompact K) (hKU : K ⊆ U) {a b : ℝ} (hab : a ≤ b)
    (hJab : Icc a b ⊆ J) (h0 : 0 ∈ Icc a b)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ F (J ×ˢ U))
    (himm : ∀ t ∈ J, ∀ x ∈ U, Function.Injective (mfderiv I I (fun y => F (t, y)) x))
    (hinj : ∀ t ∈ J, InjOn (fun y => F (t, y)) K)
    (hstart : ∀ x ∈ K, F (0, x) = x) :
    ∃ (Ψ : ℝ → ℝ → M → M) (C : Set M), IsCompact C ∧
      ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I) I ∞
        (fun q : (ℝ × ℝ) × M => Ψ q.1.1 q.1.2 q.2) ∧
      (∀ s y, Ψ s s y = y) ∧ (∀ s t u y, Ψ t u (Ψ s t y) = Ψ s u y) ∧
      (∀ s t y, y ∉ C → Ψ s t y = y) ∧
      (∀ t ∈ Icc a b, ∀ x ∈ K, Ψ 0 t x = F (t, x)) := by
  obtain ⟨Ψ, C, hC, hsm, hself, hcoc, hsupp, hF'⟩ :=
    DifferentialGeometry.Topology.Manifold.Isotopy.exists_ambient_isotopy_of_smooth_family
      (I := I) hJ hU hK hKU hab hJab hF himm hinj
  refine ⟨Ψ, C, hC, hsm, hself, hcoc, hsupp, fun t ht x hx => ?_⟩
  have := hF' 0 h0 t ht x hx
  rwa [hstart x hx] at this

def transferDiffeo (Ψ : ℝ → ℝ → M → M)
    (hsm : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I) I ∞
      (fun q : (ℝ × ℝ) × M => Ψ q.1.1 q.1.2 q.2))
    (hself : ∀ s y, Ψ s s y = y) (hcoc : ∀ s t u y, Ψ t u (Ψ s t y) = Ψ s u y) (s t : ℝ) :
    Diffeomorph I I M M ∞ where
  toEquiv :=
    { toFun := Ψ s t, invFun := Ψ t s
      left_inv := fun y => by rw [hcoc, hself]
      right_inv := fun y => by rw [hcoc, hself] }
  contMDiff_toFun := by
    have : ContMDiff I ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I) ∞ (fun y : M => ((s, t), y)) :=
      contMDiff_const.prodMk contMDiff_id
    exact hsm.comp this
  contMDiff_invFun := by
    have : ContMDiff I ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I) ∞ (fun y : M => ((t, s), y)) :=
      contMDiff_const.prodMk contMDiff_id
    exact hsm.comp this

end DifferentialGeometry.RicciFlow.LongTime
