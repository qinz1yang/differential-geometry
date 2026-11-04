module

public import DifferentialGeometry.Topology.Manifold.AddCircle.PiQuotient
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open
public import DifferentialGeometry.Topology.Quotient.LatticeCoordinates

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

private theorem addCircle_coe_eq_coe_iff {a b : ℝ} :
    (a : AddCircle (1 : ℝ)) = (b : AddCircle (1 : ℝ)) ↔ ∃ m : ℤ, b - a = (m : ℝ) := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨m, hm⟩
    rw [zsmul_eq_mul, mul_one] at hm
    exact ⟨m, by linarith⟩
  · rintro ⟨m, hm⟩
    exact ⟨m, by rw [zsmul_eq_mul, mul_one]; linarith⟩

theorem exists_diffeomorph_finAddCircle_of_lattice_cover
    {E M H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {n : ℕ} (b : Module.Basis (Fin n) ℝ E)
    {c : E → M} (hc : IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ c) (hsurj : Surjective c)
    (hfib : ∀ y z, c y = c z ↔ z - y ∈ Submodule.span ℤ (Set.range b)) (q : E) :
    ∃ Φ : (Fin n → AddCircle (1 : ℝ)) ≃ₘ⟮ModelWithCorners.pi (fun _ : Fin n => 𝓘(ℝ, ℝ)), I⟯ M,
      ∀ s : Fin n → ℝ, Φ (fun i => (s i : AddCircle (1 : ℝ))) = c (q + ∑ i, s i • b i) := by
  let L : (Fin n → ℝ) ≃L[ℝ] E := b.equivFun.symm.toContinuousLinearEquiv
  have hL_apply : ∀ u : Fin n → ℝ, L u = ∑ i, u i • b i := by
    intro u
    change b.equivFun.symm u = ∑ i, u i • b i
    exact b.equivFun_symm_apply u
  let Ld : (Fin n → ℝ) ≃ₘ⟮𝓘(ℝ, Fin n → ℝ), 𝓘(ℝ, E)⟯ E :=
    { toEquiv := L.toLinearEquiv.toEquiv
      contMDiff_toFun := by
        change ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, E) ∞ fun u => L u
        exact L.contDiff.contMDiff
      contMDiff_invFun := by
        change ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℝ) ∞ fun z => L.symm z
        exact L.symm.contDiff.contMDiff }
  let T : E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E :=
    { toEquiv := Equiv.addLeft q
      contMDiff_toFun := by
        change ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ fun z : E => q + z
        exact (contDiff_const.add contDiff_id).contMDiff
      contMDiff_invFun := by
        change ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ fun z : E => -q + z
        exact (contDiff_const.add contDiff_id).contMDiff }
  have hTL : IsLocalDiffeomorph 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, E) ∞ (fun u => q + Ld u) :=
    DifferentialGeometry.isLocalDiffeomorph_comp (k := ∞) T.isLocalDiffeomorph
      Ld.isLocalDiffeomorph
  have hq' : IsLocalDiffeomorph 𝓘(ℝ, Fin n → ℝ) I ∞ (fun u => c (q + Ld u)) :=
    DifferentialGeometry.isLocalDiffeomorph_comp (k := ∞) hc hTL
  have hq'surj : Surjective (fun u => c (q + Ld u)) := by
    intro x
    obtain ⟨y, hy⟩ := hsurj x
    refine ⟨Ld.symm (y - q), ?_⟩
    change c (q + Ld (Ld.symm (y - q))) = x
    rw [Diffeomorph.apply_symm_apply]
    have hqy : q + (y - q) = y := by abel
    rw [hqy, hy]
  have hL_repr : ∀ (u : Fin n → ℝ) (i : Fin n), b.repr (L u) i = u i := by
    intro u i
    have h := congrFun (Module.Basis.repr_sum_self b u) i
    simpa [hL_apply u] using h
  have hfib' : ∀ s t : Fin n → ℝ,
      c (q + Ld s) = c (q + Ld t) ↔ ∀ i, ∃ z : ℤ, s i - t i = (z : ℝ) := by
    intro s t
    rw [hfib (q + Ld s) (q + Ld t)]
    have hsub : (q + Ld t) - (q + Ld s) = L t - L s := by abel
    rw [hsub, Module.Basis.sub_mem_span_int_iff_coe_repr_eq b (L t) (L s), funext_iff]
    apply forall_congr'
    intro i
    rw [hL_repr t i, hL_repr s i]
    exact addCircle_coe_eq_coe_iff
  obtain ⟨D, hD, -⟩ := AddCircle.exists_pi_diffeomorph_of_integer_fibers
    (ι := Fin n) (E := E) (H := H) (J := I) (S := M)
    (fun s => c (q + Ld s)) hq' hq'surj hfib'
  refine ⟨D, fun s => ?_⟩
  rw [hD s]
  change c (q + L s) = c (q + ∑ i, s i • b i)
  rw [hL_apply s]

end DifferentialGeometry.Topology.Manifold
