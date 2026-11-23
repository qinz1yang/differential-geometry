module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import DifferentialGeometry.Analysis.LinearAlgebra.Rank
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

set_option autoImplicit false

noncomputable section

open Function

namespace DifferentialGeometry.Analysis

theorem pp_comparison_lower {V H : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (L : Submodule ℝ H)
    [L.HasOrthogonalProjection] (D0 B : V →ₗ[ℝ] H) (Q : H →L[ℝ] H) {a b c d Ξ : ℝ} (w : V)
    (ha : a ≤ ‖L.starProjection (D0 w)‖) (hb : ‖D0 w - L.starProjection (D0 w)‖ ≤ b)
    (hc : ‖L.starProjection (D0 w)‖ ≤ c) (hd : ‖B w - D0 w‖ ≤ d)
    (hQ : ‖Q - L.starProjection‖ ≤ Ξ) (hΞ : 0 ≤ Ξ) :
    a - d - Ξ * (c + b + d) ≤ ‖Q (B w)‖ := by
  set p := L.starProjection (D0 w) with hp
  have hBw : ‖B w‖ ≤ c + b + d := by
    have h1 : ‖B w‖ ≤ ‖D0 w‖ + ‖B w - D0 w‖ := by
      have := norm_add_le (D0 w) (B w - D0 w)
      rwa [add_sub_cancel] at this
    have h2 : ‖D0 w‖ ≤ ‖p‖ + ‖D0 w - p‖ := by
      have := norm_add_le p (D0 w - p)
      rwa [add_sub_cancel] at this
    linarith
  have hQB : ‖(Q - L.starProjection) (B w)‖ ≤ Ξ * (c + b + d) :=
    ((Q - L.starProjection).le_of_opNorm_le hQ (B w)).trans
      (mul_le_mul_of_nonneg_left hBw hΞ)
  have hπ : ‖L.starProjection (B w - D0 w)‖ ≤ d :=
    (L.norm_starProjection_apply_le _).trans hd
  have hsplit : p = Q (B w) - L.starProjection (B w - D0 w) - (Q - L.starProjection) (B w) := by
    rw [hp, map_sub, sub_apply]
    abel
  have hs1 := norm_sub_le (Q (B w) - L.starProjection (B w - D0 w)) ((Q - L.starProjection) (B w))
  have hs2 := norm_sub_le (Q (B w)) (L.starProjection (B w - D0 w))
  rw [← hsplit] at hs1
  linarith

theorem rank_ge_of_pp_comparison {V H : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (L : Submodule ℝ H) (Bf : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (N : V → ℝ) (hNpos : ∀ v, v ≠ 0 → 0 < N v) (D0 B : V →ₗ[ℝ] H) (Q : H →L[ℝ] H)
    {e δ Ξ Cu : ℝ}
    (hsurj : Surjective fun v => L.orthogonalProjectionOnto (D0 v))
    (hnormal : ∀ v, ‖D0 v - (L.orthogonalProjectionOnto (D0 v) : H)‖ ≤ e * N v)
    (hlow : ∀ v, (∀ k, L.orthogonalProjectionOnto (D0 k) = 0 → Bf v k = 0) →
      1 / 2 * N v ≤ ‖L.orthogonalProjectionOnto (D0 v)‖)
    (hup : ∀ v, ‖L.orthogonalProjectionOnto (D0 v)‖ ≤ Cu * N v)
    (hB : ∀ v, ‖B v - D0 v‖ ≤ δ * N v) (hQ : ‖Q - L.starProjection‖ ≤ Ξ)
    (hΞ : 0 ≤ Ξ) (hsmall : δ + Ξ * (Cu + e + δ) < 1 / 2) :
    Module.finrank ℝ L ≤ Module.finrank ℝ (LinearMap.range ((Q : H →ₗ[ℝ] H) ∘ₗ B)) := by
  set P : V →ₗ[ℝ] L := (L.orthogonalProjectionOnto : H →ₗ[ℝ] L) ∘ₗ D0 with hPdef
  have hPapp : ∀ v, P v = L.orthogonalProjectionOnto (D0 v) := fun v => rfl
  let Φ : V →ₗ[ℝ] Module.Dual ℝ (LinearMap.ker P) :=
    { toFun := fun v => (Bf v).domRestrict (LinearMap.ker P)
      map_add' := fun v w => by ext k; simp
      map_smul' := fun c v => by ext k; simp }
  set W : Submodule ℝ V := LinearMap.ker Φ with hW
  have hWmem : ∀ v ∈ W, ∀ k, L.orthogonalProjectionOnto (D0 k) = 0 → Bf v k = 0 := by
    intro v hv k hk
    have h := LinearMap.congr_fun (LinearMap.mem_ker.mp hv) ⟨k, hk⟩
    simpa [Φ] using h
  set m : ℝ := 1 / 2 - (δ + Ξ * (Cu + e + δ)) with hm
  have hm0 : 0 < m := by rw [hm]; linarith
  have hest : ∀ w ∈ W, m * N w ≤ ‖Q (B w)‖ := by
    intro w hw
    have hl : 1 / 2 * N w ≤ ‖L.starProjection (D0 w)‖ := hlow w (hWmem w hw)
    have hn : ‖D0 w - L.starProjection (D0 w)‖ ≤ e * N w := hnormal w
    have hu : ‖L.starProjection (D0 w)‖ ≤ Cu * N w := hup w
    have h := pp_comparison_lower L D0 B Q w hl hn hu (hB w) hQ hΞ
    have hexp : 1 / 2 * N w - δ * N w - Ξ * (Cu * N w + e * N w + δ * N w) = m * N w := by
      rw [hm]; ring
    linarith
  have hinj : Injective (((Q : H →ₗ[ℝ] H) ∘ₗ B).domRestrict W) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hv0 : Q (B (v : V)) = 0 := hv
    by_contra hne
    have hne' : (v : V) ≠ 0 := fun h => hne (Subtype.ext h)
    have h1 := hest v v.2
    rw [hv0, norm_zero] at h1
    have h2 := mul_pos hm0 (hNpos v hne')
    linarith
  have h1 := Φ.finrank_range_add_finrank_ker
  have h2 := P.finrank_range_add_finrank_ker
  have h3 : Module.finrank ℝ (LinearMap.range Φ) ≤ Module.finrank ℝ (LinearMap.ker P) :=
    (Submodule.finrank_le _).trans (Subspace.dual_finrank_eq).le
  have hrange : LinearMap.range P = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have h4 : Module.finrank ℝ (LinearMap.range P) = Module.finrank ℝ L := by
    rw [hrange, finrank_top]
  have hWdim : Module.finrank ℝ L ≤ Module.finrank ℝ W := by
    change Module.finrank ℝ L ≤ Module.finrank ℝ (LinearMap.ker Φ)
    omega
  calc Module.finrank ℝ L ≤ Module.finrank ℝ W := hWdim
    _ = Module.finrank ℝ (LinearMap.range (((Q : H →ₗ[ℝ] H) ∘ₗ B).domRestrict W)) :=
      (LinearMap.finrank_range_of_inj hinj).symm
    _ ≤ Module.finrank ℝ (LinearMap.range ((Q : H →ₗ[ℝ] H) ∘ₗ B)) :=
      Submodule.finrank_mono (LinearMap.range_domRestrict_le_range _ _)

theorem ne_zero_of_unit_pp_comparison {V H : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (L : Submodule ℝ H) (D0 B : V →ₗ[ℝ] H) (Q : H →L[ℝ] H) {e δ Ξ Cu : ℝ} (w₀ : V)
    (hw₀ : 1 / 2 ≤ ‖L.starProjection (D0 w₀)‖) (hnormal : ‖D0 w₀ - L.starProjection (D0 w₀)‖ < e)
    (hup : ‖L.starProjection (D0 w₀)‖ ≤ Cu) (hB : ‖B w₀ - D0 w₀‖ ≤ δ)
    (hQ : ‖Q - L.starProjection‖ ≤ Ξ) (hΞ : 0 ≤ Ξ) (hsmall : δ + Ξ * (Cu + e + δ) < 1 / 2) :
    Q (B w₀) ≠ 0 := by
  intro h0
  have h := pp_comparison_lower L D0 B Q w₀ hw₀ hnormal.le hup hB hQ hΞ
  rw [h0, norm_zero] at h
  linarith

theorem surjective_comp_of_rank_comparison {V H E : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℝ H) (Bf : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (N : V → ℝ) (hNpos : ∀ v, v ≠ 0 → 0 < N v)
    (D0 B : V →ₗ[ℝ] H) (Q : H →L[ℝ] H) {e δ Ξ Cu : ℝ}
    (hsurj : Surjective fun v => L.orthogonalProjectionOnto (D0 v))
    (hnormal : ∀ v, ‖D0 v - (L.orthogonalProjectionOnto (D0 v) : H)‖ ≤ e * N v)
    (hlow : ∀ v, (∀ k, L.orthogonalProjectionOnto (D0 k) = 0 → Bf v k = 0) →
      1 / 2 * N v ≤ ‖L.orthogonalProjectionOnto (D0 v)‖)
    (hup : ∀ v, ‖L.orthogonalProjectionOnto (D0 v)‖ ≤ Cu * N v)
    (hB : ∀ v, ‖B v - D0 v‖ ≤ δ * N v) (hQ : ‖Q - L.starProjection‖ ≤ Ξ)
    (hΞ : 0 ≤ Ξ) (hsmall : δ + Ξ * (Cu + e + δ) < 1 / 2)
    (Tm : Submodule ℝ H) (hQT : LinearMap.range (Q : H →ₗ[ℝ] H) ≤ Tm)
    (hTdim : Module.finrank ℝ Tm = Module.finrank ℝ L)
    (hLdim : Module.finrank ℝ L = Module.finrank ℝ E) (κ : H →L[ℝ] E) {m a : ℝ}
    (hcof : ∀ w ∈ Tm, m * ‖w‖ ≤ a * ‖κ w‖) (hm : 0 < m) :
    Surjective fun v => κ (Q (B v)) := by
  have hrank := rank_ge_of_pp_comparison L Bf N hNpos D0 B Q hsurj hnormal hlow hup hB hQ hΞ
    hsmall
  have hinj : Set.InjOn (κ : H →ₗ[ℝ] E) Tm := by
    intro w₁ h₁ w₂ h₂ h12
    have hw : w₁ - w₂ ∈ Tm := Tm.sub_mem h₁ h₂
    have h0 : κ (w₁ - w₂) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact h12
    have h := hcof _ hw
    rw [h0, norm_zero, mul_zero] at h
    have hn : ‖w₁ - w₂‖ = 0 := le_antisymm
      (le_of_not_gt fun hn => (mul_pos hm hn).not_ge h) (norm_nonneg _)
    rw [norm_eq_zero, sub_eq_zero] at hn
    exact hn
  have hs := DifferentialGeometry.Analysis.surjective_of_rank_le B (Q : H →ₗ[ℝ] H) Tm hQT
    (κ : H →ₗ[ℝ] E) hinj (hTdim.trans hLdim) (hLdim ▸ hrank)
  exact hs

theorem finrank_le_range_of_pp_comparison_euclid :
    2 ≤ Module.finrank ℝ (LinearMap.range
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) :
          EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∘ₗ
        LinearMap.id)) := by
  set L : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ⊤
  have hπ : ∀ v : EuclideanSpace ℝ (Fin 2), (L.orthogonalProjectionOnto v : _) = v := fun v =>
    by rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_top]; rfl
  have hL : Module.finrank ℝ L = 2 := by
    rw [finrank_top, finrank_euclideanSpace_fin]
  have h := rank_ge_of_pp_comparison (V := EuclideanSpace ℝ (Fin 2)) L 0 (fun v => ‖v‖)
    (fun v hv => norm_pos_iff.mpr hv) LinearMap.id LinearMap.id
    (ContinuousLinearMap.id ℝ _) (e := 0) (δ := 0) (Ξ := 0) (Cu := 1)
    (fun y => ⟨y, Subtype.ext (hπ y)⟩)
    (fun v => by simp [hπ]) (fun v _ => by
      change 1 / 2 * ‖v‖ ≤ ‖(L.orthogonalProjectionOnto v : EuclideanSpace ℝ (Fin 2))‖
      rw [hπ]; linarith [norm_nonneg v])
    (fun v => by
      change ‖(L.orthogonalProjectionOnto v : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 * ‖v‖
      rw [hπ, one_mul])
    (fun v => by simp) (by rw [Submodule.starProjection_top, sub_self, norm_zero])
    le_rfl (by norm_num)
  rwa [hL] at h

theorem ne_zero_of_unit_pp_comparison_real :
    (ContinuousLinearMap.id ℝ ℝ) ((LinearMap.id : ℝ →ₗ[ℝ] ℝ) 1) ≠ 0 := by
  set L : Submodule ℝ ℝ := ⊤
  have hπ : ∀ v : ℝ, L.starProjection v = v := fun v => by
    rw [Submodule.starProjection_top]; rfl
  exact ne_zero_of_unit_pp_comparison L LinearMap.id LinearMap.id
    (ContinuousLinearMap.id ℝ ℝ) (e := 1) (δ := 0) (Ξ := 0) (Cu := 1) 1
    (by rw [LinearMap.id_apply, hπ]; norm_num) (by rw [LinearMap.id_apply, hπ]; norm_num)
    (by rw [LinearMap.id_apply, hπ]; norm_num) (by simp)
    (by rw [Submodule.starProjection_top, sub_self, norm_zero]) le_rfl (by norm_num)

end DifferentialGeometry.Analysis
