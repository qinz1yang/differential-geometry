/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.AffinePushforward
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.Deformation
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.IntervalProduct
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.MassCompactness
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.ProductHomotopy
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.WeakLimitPositiveDensity
public import DifferentialGeometry.Analysis.GeometricMeasure.Integrality.IntegerDensity
public import DifferentialGeometry.Geometry.TensorField.Alternating.Composition

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal _root_.Topology

local notation "Eucl " n:max => EuclideanSpace ℝ (Fin n)

namespace DifferentialGeometry.Analysis.GeometricMeasure.Currents

theorem CurrentOn.apply_eq_zero_of_disjoint_support :
    ∀ (P n : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (T : CurrentOn U n) (ω : TestFormOn U n),
      Disjoint (tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n)) T.support → T ω = 0 := by
  intro P n U T ω hdisj
  have hunion : ∀ W₁ W₂ : Set (EuclideanSpace ℝ (Fin P)), IsOpen W₁ → IsOpen W₂ →
      T.VanishesOn W₁ → T.VanishesOn W₂ → T.VanishesOn (W₁ ∪ W₂) := by
    intro W₁ W₂ hW₁ hW₂ h₁ h₂ ψ hψ
    obtain ⟨ψ', ⟨N₀, hN₀, hC₀, h0⟩, ⟨N₁, hN₁, hC₁, h1⟩, hsub, -⟩ := testForm_smooth_cutoff P n U ψ
      (tsupport (ψ : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) \ W₁)
      (tsupport (ψ : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) \ W₂)
      ((isClosed_tsupport _).sdiff hW₁) ((isClosed_tsupport _).sdiff hW₂)
      (Set.disjoint_left.2 fun x hx₁ hx₂ => (hψ hx₁.1).elim hx₁.2 hx₂.2)
    have hψ'W₁ : tsupport (ψ' : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) ⊆ W₁ := by
      intro x hx
      by_contra hxW
      have hs₀ : Function.support (ψ' : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) ⊆ N₀ᶜ :=
        fun y hy hyN => hy (h0 y hyN)
      have hxN : x ∉ N₀ := closure_minimal hs₀ hN₀.isClosed_compl hx
      exact hxN (hC₀ ⟨hsub hx, hxW⟩)
    have hdiff : tsupport ((ψ - ψ' : TestFormOn U n) : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) ⊆ W₂ := by
      intro x hx
      by_contra hxW
      have hxψ : x ∈ tsupport (ψ : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) := by
        have := tsupport_sub (ψ : EuclideanForm (EuclideanSpace ℝ (Fin P)) n)
          (ψ' : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) hx
        exact this.elim id fun h => hsub h
      have hs₁ : Function.support ((ψ - ψ' : TestFormOn U n) : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) ⊆ N₁ᶜ :=
        fun y hy hyN => hy (by rw [Submodule.coe_sub, Pi.sub_apply, h1 y hyN, sub_self])
      have hxN : x ∉ N₁ := closure_minimal hs₁ hN₁.isClosed_compl hx
      exact hxN (hC₁ ⟨hxψ, hxW⟩)
    have hz₁ : T ψ' = 0 := h₁ ψ' hψ'W₁
    have hz₂ : T (ψ - ψ') = 0 := h₂ (ψ - ψ') hdiff
    change T.toAlgebraicCurrent ψ = 0
    have hsub' : T.toAlgebraicCurrent (ψ - ψ') = T.toAlgebraicCurrent ψ - T.toAlgebraicCurrent ψ' :=
      map_sub T.toAlgebraicCurrent ψ ψ'
    have hz₁' : T.toAlgebraicCurrent ψ' = 0 := hz₁
    have hz₂' : T.toAlgebraicCurrent (ψ - ψ') = 0 := hz₂
    linarith
  have hKc : IsCompact (tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n)) := ω.property.1.2
  have hKU : tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) ⊆ U := ω.property.2
  have hcover : tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) ⊆
      ⋃ W ∈ {W : Set (EuclideanSpace ℝ (Fin P)) | IsCompactlyContainedOpen W U ∧ T.VanishesOn W}, W := by
    intro x hx
    have hxZ : x ∈ T.zeroRegion := by
      by_contra h
      exact Set.disjoint_left.1 hdisj hx ⟨hKU hx, h⟩
    obtain ⟨W, hW, hxW⟩ := Set.mem_sUnion.1 hxZ
    exact Set.mem_iUnion₂.2 ⟨W, hW, hxW⟩
  obtain ⟨F, hFsub, hFfin, hFcov⟩ := hKc.elim_finite_subcover_image (fun W hW => hW.1.1) hcover
  have hvan : ∀ G : Finset (Set (EuclideanSpace ℝ (Fin P))), (↑G : Set (Set (EuclideanSpace ℝ (Fin P)))) ⊆ F →
      IsOpen (⋃ W ∈ G, W) ∧ T.VanishesOn (⋃ W ∈ G, W) := by
    intro G
    induction G using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨by simp, fun ψ hψ => ?_⟩
      have hψ0 : ψ = 0 := by
        apply Subtype.ext
        funext x
        simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Set.subset_empty_iff,
          tsupport_eq_empty_iff] at hψ
        exact congrFun hψ x
      rw [hψ0, map_zero]
    | insert W G hWG ih =>
      intro hsub
      obtain ⟨ih₁, ih₂⟩ := ih ((Finset.coe_subset.2 (Finset.subset_insert _ _)).trans hsub)
      have hW := hFsub (hsub (Finset.mem_coe.2 (Finset.mem_insert_self W G)))
      rw [Finset.set_biUnion_insert]
      exact ⟨hW.1.1.union ih₁, hunion _ _ hW.1.1 ih₁ hW.2 ih₂⟩
  have hfs : (⋃ W ∈ hFfin.toFinset, W) = ⋃ W ∈ F, W := by
    ext x
    simp
  exact (hvan hFfin.toFinset (by simp)).2 ω (hfs ▸ hFcov)

end DifferentialGeometry.Analysis.GeometricMeasure.Currents

namespace DifferentialGeometry.Analysis.GeometricMeasure.Integrality

open DifferentialGeometry.Analysis.GeometricMeasure.Currents
open CurrentOn
open DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable

private theorem slice_testForm :
    ∀ (P m : ℕ) (η : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (P + 1)))) (m + 1)),
      ∃ φ : ℝ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) m,
        Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin P) => (φ p.1 : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) p.2) ∧
        ∀ (s : ℝ) (x : EuclideanSpace ℝ (Fin P)) (v : Fin m → EuclideanSpace ℝ (Fin P)),
          (φ s : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) x v =
            (η : EuclideanForm (EuclideanSpace ℝ (Fin (P + 1))) (m + 1))
              ((EuclideanSpace.equiv (Fin (P + 1)) ℝ).symm
                (Fin.cons s (EuclideanSpace.equiv (Fin P) ℝ x)))
              (Fin.cons (EuclideanSpace.single 0 1) fun i =>
                (EuclideanSpace.equiv (Fin (P + 1)) ℝ).symm
                  (Fin.cons 0 (EuclideanSpace.equiv (Fin P) ℝ (v i)))) := by
  intro P m η
  obtain ⟨ι, hι⟩ : ∃ ι : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin (P + 1)), ∀ w : EuclideanSpace ℝ (Fin P),
      ι w = (EuclideanSpace.equiv (Fin (P + 1)) ℝ).symm
        (Fin.cons 0 (EuclideanSpace.equiv (Fin P) ℝ w)) := by
    let ιₗ : EuclideanSpace ℝ (Fin P) →ₗ[ℝ] EuclideanSpace ℝ (Fin (P + 1)) :=
      { toFun := fun w => (EuclideanSpace.equiv (Fin (P + 1)) ℝ).symm
          (Fin.cons 0 (EuclideanSpace.equiv (Fin P) ℝ w))
        map_add' := fun a b => by
          ext i
          refine Fin.cases ?_ (fun j => ?_) i <;> simp
        map_smul' := fun c a => by
          ext i
          refine Fin.cases ?_ (fun j => ?_) i <;> simp }
    exact ⟨LinearMap.toContinuousLinearMap ιₗ, fun w => rfl⟩
  have hΦ : ∀ (s : ℝ) (x : EuclideanSpace ℝ (Fin P)),
      (EuclideanSpace.equiv (Fin (P + 1)) ℝ).symm (Fin.cons s (EuclideanSpace.equiv (Fin P) ℝ x))
        = s • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (P + 1))) + ι x := by
    intro s x
    rw [hι]
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp [Fin.succ_ne_zero]
  have hnorm : ∀ (s : ℝ) (x : EuclideanSpace ℝ (Fin P)),
      ‖x‖ ≤ ‖s • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (P + 1))) + ι x‖ := by
    intro s x
    rw [← hΦ, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_succ]
    apply Real.sqrt_le_sqrt
    simp only [PiLp.continuousLinearEquiv_symm_apply, PiLp.toLp_apply, Fin.cons_zero,
      Fin.cons_succ, PiLp.continuousLinearEquiv_apply]
    exact le_add_of_nonneg_left (sq_nonneg _)
  set e₀ : EuclideanSpace ℝ (Fin (P + 1)) := EuclideanSpace.single 0 1
  let L₀ : Covector (EuclideanSpace ℝ (Fin (P + 1))) (m + 1) →L[ℝ] Covector (EuclideanSpace ℝ (Fin (P + 1))) m :=
    (ContinuousLinearMap.apply ℝ (Covector (EuclideanSpace ℝ (Fin (P + 1))) m) e₀).comp
      (ContinuousAlternatingMap.curryLeftLI :
        Covector (EuclideanSpace ℝ (Fin (P + 1))) (m + 1) →ₗᵢ[ℝ] _).toContinuousLinearMap
  have hL₀ : ∀ (α : Covector (EuclideanSpace ℝ (Fin (P + 1))) (m + 1))
      (w : Fin m → EuclideanSpace ℝ (Fin (P + 1))), L₀ α w = α (Fin.cons e₀ w) := fun α w => rfl
  have hηs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (η : EuclideanForm (EuclideanSpace ℝ (Fin (P + 1))) (m + 1)) :=
    η.2.1.1
  let ω₀ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (P + 1)))) m :=
    ⟨fun y => L₀ ((η : EuclideanForm (EuclideanSpace ℝ (Fin (P + 1))) (m + 1)) y),
      ⟨L₀.contDiff.comp hηs, η.2.1.2.comp_left (map_zero L₀)⟩, subset_univ _⟩
  have hproper : ∀ s : ℝ, IsProperMap (fun x : EuclideanSpace ℝ (Fin P) => s • e₀ + ι x) := by
    intro s
    have hc : Continuous fun x : EuclideanSpace ℝ (Fin P) => s • e₀ + ι x :=
      continuous_const.add ι.continuous
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨hc, fun K hK => ?_⟩
    obtain ⟨ρ, hρ⟩ := hK.isBounded.subset_closedBall 0
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin P)) ρ).of_isClosed_subset
      (hK.isClosed.preimage hc) ?_
    intro x hx
    have hx' := hρ hx
    rw [mem_closedBall, dist_zero_right] at hx' ⊢
    exact (hnorm s x).trans hx'
  refine ⟨fun s => affinePullbackTestOn ι (s • e₀) (hproper s) univ m ω₀, ?_, ?_⟩
  · change Continuous fun p : ℝ × EuclideanSpace ℝ (Fin P) =>
      ContinuousAlternatingMap.compContinuousLinearMapCLM ι
        (L₀ ((η : EuclideanForm (EuclideanSpace ℝ (Fin (P + 1))) (m + 1)) (p.1 • e₀ + ι p.2)))
    exact (ContinuousAlternatingMap.compContinuousLinearMapCLM ι).continuous.comp
      (L₀.continuous.comp (hηs.continuous.comp
        ((continuous_fst.smul continuous_const).add (ι.continuous.comp continuous_snd))))
  · intro s x v
    change ((L₀ ((η : EuclideanForm (EuclideanSpace ℝ (Fin (P + 1))) (m + 1)) (s • e₀ + ι x))).compContinuousLinearMap
      ι) v = _
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, hL₀, hΦ s x]
    simp only [Function.comp_def, hι]

theorem abs_covector_apply_le : ∀ (P n : ℕ) (α : Covector (Eucl P) n) (τ : Fin n → Eucl P), (∀ j, ‖τ j‖ ≤ 1) → |α τ| ≤ (P : ℝ) ^ n * euclideanCovectorNorm α := by
  intro P n α τ hτ
  classical
  have hcoef : ∀ f : Fin n → Fin P,
      |α (fun j => EuclideanSpace.basisFun (Fin P) ℝ (f j))| ≤ euclideanCovectorNorm α := by
    intro f
    by_cases hf : Function.Injective f
    · set σ := Tuple.sort f
      have hmono : StrictMono (f ∘ σ) :=
        (Tuple.monotone_sort f).strictMono_of_injective (hf.comp σ.injective)
      have hperm : α (fun j => EuclideanSpace.basisFun (Fin P) ℝ ((f ∘ σ) j)) =
          Equiv.Perm.sign σ • α (fun j => EuclideanSpace.basisFun (Fin P) ℝ (f j)) :=
        α.toAlternatingMap.map_perm (fun j => EuclideanSpace.basisFun (Fin P) ℝ (f j)) σ
      have habs : |α (fun j => EuclideanSpace.basisFun (Fin P) ℝ (f j))| =
          |α (fun j => EuclideanSpace.basisFun (Fin P) ℝ ((f ∘ σ) j))| := by
        rw [hperm]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [habs]
      unfold euclideanCovectorNorm
      apply Real.abs_le_sqrt
      have := Finset.single_le_sum (f := fun I : Fin n → Fin P =>
          if StrictMono I then (α (fun i => EuclideanSpace.basisFun (Fin P) ℝ (I i))) ^ 2 else 0)
        (fun I _ => by split_ifs <;> positivity) (Finset.mem_univ (f ∘ σ))
      simpa only [hmono, ite_true] using this
    · have hv : ¬Function.Injective fun j => EuclideanSpace.basisFun (Fin P) ℝ (f j) :=
        fun hv => hf (Function.Injective.of_comp (f := EuclideanSpace.basisFun (Fin P) ℝ) hv)
      rw [α.map_eq_zero_of_not_injective _ hv, abs_zero]
      exact euclideanCovectorNorm_nonneg α
  have hexp : α τ = ∑ f : Fin n → Fin P,
      (∏ j, τ j (f j)) * α (fun j => EuclideanSpace.basisFun (Fin P) ℝ (f j)) := by
    have h1 : α τ = α (fun j => ∑ a, τ j a • EuclideanSpace.basisFun (Fin P) ℝ a) := by
      congr 1
      funext j
      simpa only [EuclideanSpace.basisFun_repr] using
        ((EuclideanSpace.basisFun (Fin P) ℝ).sum_repr (τ j)).symm
    rw [h1, α.map_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [α.map_smul_univ, smul_eq_mul]
  have hprod : ∀ f : Fin n → Fin P, |∏ j, τ j (f j)| ≤ 1 := by
    intro f
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun j _ => abs_nonneg _) fun j _ =>
      (show |τ j (f j)| ≤ ‖τ j‖ by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (τ j) (f j)).trans (hτ j)
  calc |α τ| = |∑ f : Fin n → Fin P,
        (∏ j, τ j (f j)) * α (fun j => EuclideanSpace.basisFun (Fin P) ℝ (f j))| := by
          rw [hexp]
    _ ≤ ∑ f : Fin n → Fin P,
        |(∏ j, τ j (f j)) * α (fun j => EuclideanSpace.basisFun (Fin P) ℝ (f j))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin n → Fin P, euclideanCovectorNorm α := by
        refine Finset.sum_le_sum fun f _ => ?_
        rw [abs_mul]
        calc |∏ j, τ j (f j)| * |α (fun j => EuclideanSpace.basisFun (Fin P) ℝ (f j))|
            ≤ 1 * euclideanCovectorNorm α :=
              mul_le_mul (hprod f) (hcoef f) (abs_nonneg _) zero_le_one
          _ = euclideanCovectorNorm α := one_mul _
    _ = (P : ℝ) ^ n * euclideanCovectorNorm α := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]

private theorem cutoff_converges_zero :
    ∀ (P k : ℕ) (U : Set (Eucl P)) (ζ : Eucl P → ℝ) (ψs : ℕ → EuclideanForm (Eucl P) k)
      (φs : ℕ → TestFormOn U k), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ U → (∀ l, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ψs l)) →
      (∀ l x, (φs l : EuclideanForm (Eucl P) k) x = ζ x • ψs l x) →
      (∀ (j : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ l in atTop, ∀ x ∈ tsupport ζ,
        ‖iteratedFDeriv ℝ j (ψs l) x‖ ≤ ε) →
      TestFormOnConverges φs 0 := by
  intro P k U ζ ψs φs hζ hζc hζU hψ hφ hsmall
  have key : ∀ (j : ℕ) (F₁ F₂ G : Type) [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
      [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup G] [NormedSpace ℝ G]
      (B : F₁ →L[ℝ] F₂ →L[ℝ] G) (f : Eucl P → F₁) (g : ℕ → Eucl P → F₂),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → (∀ l, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g l)) →
      (∀ i, ∃ C, ∀ x ∈ tsupport ζ, ‖iteratedFDeriv ℝ i f x‖ ≤ C) →
      (∀ (i : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ l in atTop, ∀ x ∈ tsupport ζ,
        ‖iteratedFDeriv ℝ i (g l) x‖ ≤ ε) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ l in atTop, ∀ x ∈ tsupport ζ,
        ‖iteratedFDeriv ℝ j (fun y => B (f y) (g l y)) x‖ ≤ ε := by
    intro j
    induction j with
    | zero =>
      intro F₁ F₂ G _ _ _ _ _ _ B f g _ _ hfb hgs ε hε
      obtain ⟨C, hC⟩ := hfb 0
      have hA : 0 < ‖B‖ * |C| + 1 := by positivity
      filter_upwards [hgs 0 (ε / (‖B‖ * |C| + 1)) (div_pos hε hA)] with l hl x hx
      have h1 := hC x hx
      have h2 := hl x hx
      rw [norm_iteratedFDeriv_zero] at h1 h2 ⊢
      calc ‖B (f x) (g l x)‖ ≤ ‖B‖ * ‖f x‖ * ‖g l x‖ := B.le_opNorm₂ _ _
        _ ≤ (‖B‖ * |C| + 1) * (ε / (‖B‖ * |C| + 1)) := by
          apply mul_le_mul _ h2 (norm_nonneg _) hA.le
          nlinarith [norm_nonneg B, h1.trans (le_abs_self C), norm_nonneg (f x)]
        _ = ε := by field_simp
    | succ j ih =>
      intro F₁ F₂ G _ _ _ _ _ _ B f g hf hg hfb hgs ε hε
      have hf' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ f) := hf.fderiv_right le_rfl
      have hg' : ∀ l, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ (g l)) :=
        fun l => (hg l).fderiv_right le_rfl
      have hD : ∀ l, fderiv ℝ (fun y => B (f y) (g l y)) =
          fun y => B.precompR (Eucl P) (f y) (fderiv ℝ (g l) y) +
            B.precompL (Eucl P) (fderiv ℝ f y) (g l y) := fun l => funext fun y =>
        B.fderiv_of_bilinear (hf.differentiable (by simp)).differentiableAt
          ((hg l).differentiable (by simp)).differentiableAt
      have h1 := ih F₁ (Eucl P →L[ℝ] F₂) (Eucl P →L[ℝ] G) (B.precompR (Eucl P)) f
        (fun l => fderiv ℝ (g l)) hf hg' hfb
        (fun i ε hε => by
          filter_upwards [hgs (i + 1) ε hε] with l hl x hx
          rw [norm_iteratedFDeriv_fderiv]
          exact hl x hx) (ε / 2) (half_pos hε)
      have h2 := ih (Eucl P →L[ℝ] F₁) F₂ (Eucl P →L[ℝ] G) (B.precompL (Eucl P)) (fderiv ℝ f) g
        hf' hg (fun i => by
          obtain ⟨C, hC⟩ := hfb (i + 1)
          exact ⟨C, fun x hx => by rw [norm_iteratedFDeriv_fderiv]; exact hC x hx⟩)
        hgs (ε / 2) (half_pos hε)
      filter_upwards [h1, h2] with l hl1 hl2 x hx
      have hc1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun y => B.precompR (Eucl P) (f y) (fderiv ℝ (g l) y)) :=
        (B.precompR (Eucl P)).isBoundedBilinearMap.contDiff.comp (hf.prodMk (hg' l))
      have hc2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun y => B.precompL (Eucl P) (fderiv ℝ f y) (g l y)) :=
        (B.precompL (Eucl P)).isBoundedBilinearMap.contDiff.comp (hf'.prodMk (hg l))
      rw [← norm_iteratedFDeriv_fderiv, hD l,
        fun_iteratedFDeriv_add_apply (hc1.contDiffAt.of_le (mod_cast le_top))
          (hc2.contDiffAt.of_le (mod_cast le_top))]
      calc _ ≤ _ := norm_add_le _ _
        _ ≤ ε / 2 + ε / 2 := add_le_add (hl1 x hx) (hl2 x hx)
        _ = ε := add_halves ε
  have hζb : ∀ i, ∃ C, ∀ x ∈ tsupport ζ, ‖iteratedFDeriv ℝ i ζ x‖ ≤ C := fun i => by
    obtain ⟨C, hC⟩ :=
      (hζ.continuous_iteratedFDeriv (mod_cast le_top)).bounded_above_of_compact_support
        (hζc.iteratedFDeriv i)
    exact ⟨C, fun x _ => hC x⟩
  have hfun : ∀ l, (φs l : EuclideanForm (Eucl P) k) =
      fun y => ContinuousLinearMap.lsmul ℝ ℝ (ζ y) (ψs l y) := fun l => funext fun y => by
    simp only [hφ l y, ContinuousLinearMap.lsmul_apply]
  refine ⟨tsupport ζ, hζc.isCompact, hζU, fun l => ?_, ?_, fun j => ?_⟩
  · rw [funext (hφ l)]
    exact tsupport_smul_subset_left _ _
  · simp
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [key j ℝ (Covector (Eucl P) k) (Covector (Eucl P) k)
      (ContinuousLinearMap.lsmul ℝ ℝ) ζ ψs hζ hψ hζb hsmall (ε / 2) (half_pos hε)] with l hl x hx
    rw [hfun l]
    simp only [Submodule.coe_zero, iteratedFDeriv_zero, Pi.zero_apply, dist_zero_left]
    exact (hl x hx).trans_lt (half_lt_self hε)

private theorem cutoff_radial_operator : ∀ (P m : ℕ) (r : ℝ), (∀ ω : EuclideanForm (Eucl P) (m + 1), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ω → ∃ ψ : EuclideanForm (Eucl P) m, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧ (∀ (x : Eucl P) (v : Fin m → Eucl P), ψ x v = ∫ t in (0 : ℝ)..1, t ^ m * ω (t • x) (Fin.cons x v)) ∧ ∀ (j : ℕ) (R D : ℝ), 0 ≤ D → (∀ i ≤ j, ∀ y ∈ closedBall (0 : Eucl P) R, ‖iteratedFDeriv ℝ i ω y‖ ≤ D) → ∀ x ∈ closedBall (0 : Eucl P) R, ‖iteratedFDeriv ℝ j ψ x‖ ≤ (R + j) * D) → ∃ Φ : TestFormOn (univ : Set (Eucl P)) (m + 1) →ₗ[ℝ] TestFormOn (univ : Set (Eucl P)) m, (∀ ωs : ℕ → TestFormOn (univ : Set (Eucl P)) (m + 1), TestFormOnConverges ωs 0 → TestFormOnConverges (fun l => Φ (ωs l)) 0) ∧ ∀ (ω : TestFormOn (univ : Set (Eucl P)) (m + 1)) (x : Eucl P), x ∈ ball (0 : Eucl P) r → ∀ v : Fin m → Eucl P, (Φ ω : EuclideanForm (Eucl P) m) x v = ∫ t in (0 : ℝ)..1, t ^ m * (ω : EuclideanForm (Eucl P) (m + 1)) (t • x) (Fin.cons x v) := by
  intro P m r H
  have hsmooth : ∀ ω : TestFormOn (univ : Set (Eucl P)) (m + 1),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ω : EuclideanForm (Eucl P) (m + 1)) :=
    fun ω => ω.2.1.1
  choose ψ hψsmooth hψformula hψbound using
    fun ω : TestFormOn (univ : Set (Eucl P)) (m + 1) => H ω (hsmooth ω)
  have hint : ∀ (ω : TestFormOn (univ : Set (Eucl P)) (m + 1)) (x : Eucl P)
      (w : Fin (m + 1) → Eucl P), IntervalIntegrable
        (fun t : ℝ => t ^ m * (ω : EuclideanForm (Eucl P) (m + 1)) (t • x) w) volume 0 1 := by
    intro ω x w
    apply Continuous.intervalIntegrable
    exact (continuous_pow m).mul ((continuous_eval_const w).comp
      ((hsmooth ω).continuous.comp (continuous_id.smul continuous_const)))
  have hadd : ∀ ω ω' : TestFormOn (univ : Set (Eucl P)) (m + 1), ψ (ω + ω') = ψ ω + ψ ω' := by
    intro ω ω'
    funext x
    ext v
    rw [Pi.add_apply, ContinuousAlternatingMap.add_apply, hψformula, hψformula, hψformula,
      ← intervalIntegral.integral_add (hint ω x _) (hint ω' x _)]
    congr 1
    funext t
    simp only [Submodule.coe_add, Pi.add_apply, ContinuousAlternatingMap.add_apply, mul_add]
  have hsmul : ∀ (c : ℝ) (ω : TestFormOn (univ : Set (Eucl P)) (m + 1)),
      ψ (c • ω) = c • ψ ω := by
    intro c ω
    funext x
    ext v
    rw [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, hψformula, hψformula, smul_eq_mul,
      ← intervalIntegral.integral_const_mul]
    congr 1
    funext t
    simp only [SetLike.val_smul, Pi.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    ring
  set r₀ := max r 0
  have hr₀ : 0 ≤ r₀ := le_max_right r 0
  let ζ : ContDiffBump (0 : Eucl P) := ⟨r₀ + 1, r₀ + 2, by linarith, by linarith⟩
  have hζsmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ζ : Eucl P → ℝ) := ζ.contDiff
  have hζcpt : HasCompactSupport (ζ : Eucl P → ℝ) := ζ.hasCompactSupport
  have hmem : ∀ ω : TestFormOn (univ : Set (Eucl P)) (m + 1),
      (fun x => ζ x • ψ ω x) ∈ TestFormOn (univ : Set (Eucl P)) m := fun ω =>
    ⟨⟨hζsmooth.smul (hψsmooth ω), hζcpt.smul_right⟩, subset_univ _⟩
  let Φ : TestFormOn (univ : Set (Eucl P)) (m + 1) →ₗ[ℝ] TestFormOn (univ : Set (Eucl P)) m :=
    { toFun := fun ω => ⟨fun x => ζ x • ψ ω x, hmem ω⟩
      map_add' := by
        intro ω ω'
        apply Subtype.ext
        funext x
        simp only [hadd, Pi.add_apply, smul_add, AddMemClass.mk_add_mk]
      map_smul' := by
        intro c ω
        apply Subtype.ext
        funext x
        simp only [hsmul, Pi.smul_apply, smul_comm (ζ x) c, RingHom.id_apply,
          SetLike.mk_smul_mk] }
  refine ⟨Φ, ?_, ?_⟩
  · intro ωs hωs
    refine cutoff_converges_zero P m univ ζ (fun l => ψ (ωs l))
      (fun l => Φ (ωs l)) hζsmooth hζcpt (subset_univ _) (fun l => hψsmooth _) (fun l x => rfl) ?_
    intro j ε hε
    obtain ⟨K, -, -, hsupp, -, hconv⟩ := hωs
    have hpos : 0 < r₀ + 2 + j := by positivity
    set D := ε / (r₀ + 2 + j) with hDdef
    have hD : 0 < D := div_pos hε hpos
    have hsmall : ∀ᶠ l in atTop, ∀ i ∈ Finset.range (j + 1), ∀ y,
        ‖iteratedFDeriv ℝ i (ωs l : EuclideanForm (Eucl P) (m + 1)) y‖ ≤ D := by
      rw [Filter.eventually_all_finset]
      intro i _
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hconv i) D hD] with l hl y
      by_cases hy : y ∈ K
      · have h1 := hl y hy
        simp only [ZeroMemClass.coe_zero, iteratedFDeriv_zero, Pi.zero_apply,
          dist_zero_left] at h1
        exact h1.le
      · have h0 : iteratedFDeriv ℝ i (ωs l : EuclideanForm (Eucl P) (m + 1)) y = 0 :=
          image_eq_zero_of_notMem_tsupport fun h =>
            hy (hsupp l (tsupport_iteratedFDeriv_subset i h))
        rw [h0, norm_zero]
        exact hD.le
    filter_upwards [hsmall] with l hl x hx
    rw [ζ.tsupport_eq] at hx
    calc ‖iteratedFDeriv ℝ j (ψ (ωs l)) x‖ ≤ (r₀ + 2 + j) * D :=
          hψbound (ωs l) j (r₀ + 2) D hD.le
            (fun i hi y _ => hl i (Finset.mem_range.2 (Nat.lt_succ_of_le hi)) y) x hx
      _ = ε := by rw [hDdef]; exact mul_div_cancel₀ ε hpos.ne'
  · intro ω x hx v
    have hx' : x ∈ closedBall (0 : Eucl P) ζ.rIn := by
      rw [mem_closedBall, dist_zero_right]
      rw [mem_ball, dist_zero_right] at hx
      change ‖x‖ ≤ r₀ + 1
      have : r ≤ r₀ := le_max_left r 0
      linarith
    change (ζ x • ψ ω x) v = _
    rw [ζ.one_of_mem_closedBall hx', one_smul, hψformula]

private theorem radial_coeff_bound : ∀ (P m : ℕ) (ω : EuclideanForm (Eucl P) (m + 1)) (x : Eucl P) (β : Covector (Eucl P) m), (∀ y, euclideanCovectorNorm (ω y) ≤ 1) → (∀ v : Fin m → Eucl P, β v = ∫ t in (0 : ℝ)..1, t ^ m * ω (t • x) (Fin.cons x v)) → euclideanCovectorNorm β ≤ (P : ℝ) ^ (2 * m + 1) * ‖x‖ := by
  intro P m ω x β hω hβ
  classical
  set K : ℝ := (P : ℝ) ^ (m + 1) * ‖x‖ with hK
  have hK0 : 0 ≤ K := mul_nonneg (pow_nonneg (Nat.cast_nonneg P) _) (norm_nonneg x)
  have hcoef : ∀ (α : Covector (Eucl P) (m + 1)) (u : Fin m → Eucl P), (∀ i, ‖u i‖ ≤ 1) →
      |α (Fin.cons x u)| ≤ K * euclideanCovectorNorm α := by
    intro α u hu
    by_cases hx : x = 0
    · have h0 : α (Fin.cons x u) = 0 := α.map_coord_zero 0 (by simp [hx])
      rw [h0, abs_zero]
      exact mul_nonneg hK0 (euclideanCovectorNorm_nonneg α)
    · have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
      set τ : Fin (m + 1) → Eucl P := Fin.cons (‖x‖⁻¹ • x) u
      have hτ : ∀ j, ‖τ j‖ ≤ 1 := by
        intro j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp [τ, norm_smul, inv_mul_cancel₀ hx0.ne']
        · simpa [τ] using hu i
      have hxu : (Fin.cons x u : Fin (m + 1) → Eucl P) = Function.update τ 0 (‖x‖ • τ 0) := by
        funext j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp [τ, smul_smul, mul_inv_cancel₀ hx0.ne']
        · simp [τ]
      rw [hxu, α.map_update_smul, Function.update_eq_self, smul_eq_mul, abs_mul,
        abs_of_pos hx0]
      calc ‖x‖ * |α τ| ≤ ‖x‖ * ((P : ℝ) ^ (m + 1) * euclideanCovectorNorm α) :=
            mul_le_mul_of_nonneg_left
              (abs_covector_apply_le P (m + 1) α τ hτ) hx0.le
        _ = K * euclideanCovectorNorm α := by rw [hK]; ring
  have hcoord : ∀ I : Fin m → Fin P,
      |β (fun i => EuclideanSpace.basisFun (Fin P) ℝ (I i))| ≤ K := by
    intro I
    have he : ∀ i, ‖EuclideanSpace.basisFun (Fin P) ℝ (I i)‖ ≤ 1 := fun i =>
      ((EuclideanSpace.basisFun (Fin P) ℝ).orthonormal.1 (I i)).le
    have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
        ‖t ^ m * ω (t • x) (Fin.cons x fun i => EuclideanSpace.basisFun (Fin P) ℝ (I i))‖ ≤ K := by
      intro t ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      have htm : 0 ≤ t ^ m := pow_nonneg ht.1.le m
      have htm1 : t ^ m ≤ 1 := pow_le_one₀ ht.1.le ht.2
      have hval := (hcoef (ω (t • x)) _ he).trans
        (mul_le_of_le_one_right hK0 (hω (t • x)))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg htm]
      exact (mul_le_of_le_one_left (abs_nonneg _) htm1).trans hval
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at h
    rw [hβ]
    exact h
  unfold euclideanCovectorNorm
  refine (Real.sqrt_le_sqrt (y := ((P : ℝ) ^ m * K) ^ 2) ?_).trans_eq ?_
  · calc _ ≤ ∑ _ : Fin m → Fin P, K ^ 2 := by
          refine Finset.sum_le_sum fun I _ => ?_
          split_ifs
          · simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hcoord I) 2
          · positivity
      _ = (P : ℝ) ^ m * K ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
      _ ≤ ((P : ℝ) ^ m) ^ 2 * K ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg K)
          exact_mod_cast Nat.le_self_pow two_ne_zero (P ^ m)
      _ = ((P : ℝ) ^ m * K) ^ 2 := (mul_pow _ _ 2).symm
  · rw [Real.sqrt_sq (mul_nonneg (pow_nonneg (Nat.cast_nonneg P) m) hK0), hK]
    ring

private theorem cutoff_radial_form : ∀ (P m : ℕ) (ω : EuclideanForm (Eucl P) (m + 1)) (ψ₀ : EuclideanForm (Eucl P) m) (r s : ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ₀ → (∀ (x : Eucl P) (v : Fin m → Eucl P), ψ₀ x v = ∫ t in (0 : ℝ)..1, t ^ m * ω (t • x) (Fin.cons x v)) → 0 < r → r < s → ∃ ψ : TestFormOn (univ : Set (Eucl P)) m, (∀ x ∈ ball (0 : Eucl P) r, ∀ v : Fin m → Eucl P, (ψ : EuclideanForm (Eucl P) m) x v = ∫ t in (0 : ℝ)..1, t ^ m * ω (t • x) (Fin.cons x v)) ∧ ((∀ y, euclideanCovectorNorm (ω y) ≤ 1) → ∀ x, euclideanCovectorNorm ((ψ : EuclideanForm (Eucl P) m) x) ≤ (P : ℝ) ^ (2 * m + 1) * s) := by
  intro P m ω ψ₀ r s hψ₀ hrad hr hrs
  obtain ⟨ζ, hζr, hζs⟩ : ∃ ζ : ContDiffBump (0 : Eucl P), ζ.rIn = r ∧ ζ.rOut = s :=
    ⟨⟨r, s, hr, hrs⟩, rfl, rfl⟩
  have hmem : (ζ : Eucl P → ℝ) • ψ₀ ∈ testFormOnSubmodule (univ : Set (Eucl P)) m :=
    ⟨⟨ζ.contDiff.smul hψ₀, ζ.hasCompactSupport.smul_right⟩, subset_univ _⟩
  refine ⟨⟨(ζ : Eucl P → ℝ) • ψ₀, hmem⟩, fun x hx v => ?_, fun hω x => ?_⟩
  · have hζx : ζ x = 1 := ζ.one_of_mem_closedBall (by rw [hζr]; exact ball_subset_closedBall hx)
    change ((ζ : Eucl P → ℝ) • ψ₀) x v = _
    rw [Pi.smul_apply', ContinuousAlternatingMap.smul_apply, hζx, one_smul, hrad]
  · have hsmul : ∀ (a : ℝ) (α : Covector (Eucl P) m),
        euclideanCovectorNorm (a • α) = |a| * euclideanCovectorNorm α := by
      intro a α
      unfold euclideanCovectorNorm
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg a), Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun I _ => ?_
      split_ifs
      · rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_pow]
      · rw [mul_zero]
    change euclideanCovectorNorm (((ζ : Eucl P → ℝ) • ψ₀) x) ≤ _
    rw [Pi.smul_apply', hsmul, abs_of_nonneg ζ.nonneg]
    have hc : 0 ≤ (P : ℝ) ^ (2 * m + 1) := pow_nonneg (Nat.cast_nonneg P) _
    by_cases hxs : ‖x‖ < s
    · have hψ₀x : euclideanCovectorNorm (ψ₀ x) ≤ (P : ℝ) ^ (2 * m + 1) * ‖x‖ :=
        radial_coeff_bound P m ω x (ψ₀ x) hω (hrad x)
      calc ζ x * euclideanCovectorNorm (ψ₀ x) ≤ 1 * ((P : ℝ) ^ (2 * m + 1) * ‖x‖) :=
            mul_le_mul ζ.le_one hψ₀x (euclideanCovectorNorm_nonneg _) zero_le_one
        _ ≤ (P : ℝ) ^ (2 * m + 1) * s := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_left hxs.le hc
    · have hζx : ζ x = 0 := by
        rw [← Function.notMem_support, ζ.support_eq, hζs, mem_ball_zero_iff]
        exact hxs
      rw [hζx, zero_mul]
      exact mul_nonneg hc (hr.trans hrs).le

private theorem cone_support : ∀ (P m : ℕ) (R : ℝ) (X : CurrentOn (univ : Set (Eucl P)) m) (C : CurrentOn (univ : Set (Eucl P)) (m + 1)), X.support ⊆ closedBall 0 R → (∀ (ω : TestFormOn (univ : Set (Eucl P)) (m + 1)) (ψ : TestFormOn (univ : Set (Eucl P)) m), (∃ N : Set (Eucl P), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N, ∀ v : Fin m → Eucl P, (ψ : EuclideanForm (Eucl P) m) x v = ∫ t in (0 : ℝ)..1, t ^ m * (ω : EuclideanForm (Eucl P) (m + 1)) (t • x) (Fin.cons x v)) → C ω = X ψ) → C.support ⊆ closedBall 0 R := by
  intro P m R X C hX hcone p hp
  by_contra hpR
  rw [mem_closedBall_zero_iff, not_le] at hpR
  set r := (‖p‖ - R) / 2 with hr_def
  have hr : 0 < r := by rw [hr_def]; linarith
  have hvan : C.VanishesOn (ball p r) := by
    intro ω hω
    have hC := hcone ω 0
      ⟨ball 0 (R + r), isOpen_ball, hX.trans (closedBall_subset_ball (by linarith)), ?_⟩
    · rw [hC, map_zero]
    intro x hx v
    have hx' : ‖x‖ < R + r := mem_ball_zero_iff.mp hx
    have hzero : EqOn (fun t : ℝ =>
        t ^ m * (ω : EuclideanForm (Eucl P) (m + 1)) (t • x) (Fin.cons x v))
        (fun _ => 0) (uIcc 0 1) := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have htx : t • x ∉ tsupport (ω : EuclideanForm (Eucl P) (m + 1)) := by
        intro hmem
        have h1 : dist (t • x) p < r := hω hmem
        rw [dist_eq_norm] at h1
        have h2 : ‖t • x‖ ≤ ‖x‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
          exact mul_le_of_le_one_left (norm_nonneg _) ht.2
        have h3 : ‖p‖ ≤ ‖t • x‖ + ‖t • x - p‖ := by
          have h4 := norm_le_insert' p (t • x)
          rwa [norm_sub_rev] at h4
        linarith
      simp only [image_eq_zero_of_notMem_tsupport htx, ContinuousAlternatingMap.coe_zero,
        Pi.zero_apply, mul_zero]
    simp only [Submodule.coe_zero, Pi.zero_apply, ContinuousAlternatingMap.coe_zero]
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
  exact hp.2 ⟨ball p r, ⟨⟨isOpen_ball, by rw [closure_ball p hr.ne']; exact isCompact_closedBall p r,
    subset_univ _⟩, hvan⟩, mem_ball_self hr⟩

private theorem mass_le_of_forms :
    ∀ (P n k : ℕ) (X : CurrentOn (univ : Set (Eucl P)) n)
      (C : CurrentOn (univ : Set (Eucl P)) k) (c R : ℝ), 0 ≤ c → 0 ≤ R → X.mass < ∞ →
      (∀ ω ∈ massAdmissibleOn (univ : Set (Eucl P)) k univ, ∀ δ : ℝ, 0 < δ →
        ∃ ψ : TestFormOn (univ : Set (Eucl P)) n, C ω = X ψ ∧
          ∀ x, euclideanCovectorNorm ((ψ : EuclideanForm (Eucl P) n) x) ≤ c * (R + δ)) →
      C.mass ≤ ENNReal.ofReal (c * R) * X.mass := by
  intro P n k X C c R hc hR hX hforms
  set B := X.mass.toReal
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  have hXB : X.mass = ENNReal.ofReal B := (ENNReal.ofReal_toReal hX.ne).symm
  have key : ∀ ω ∈ massAdmissibleOn (univ : Set (Eucl P)) k univ, C ω ≤ c * R * B := by
    intro ω hω
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    have hBc : 0 ≤ B * c := mul_nonneg hB hc
    have hBc1 : 0 < B * c + 1 := by linarith
    have hδ : 0 < ε / (B * c + 1) := div_pos hε hBc1
    obtain ⟨ψ, hCψ, hψ⟩ := hforms ω hω (ε / (B * c + 1)) hδ
    have habs := Currents.abs_apply_le_of_massOn_le P n univ univ X ψ B
      (c * (R + ε / (B * c + 1))) hB hXB.le (subset_univ _) hψ
    have hBcδ : B * c * (ε / (B * c + 1)) < ε := by
      have e : B * c * (ε / (B * c + 1)) + ε / (B * c + 1) = ε := by field_simp
      linarith
    calc C ω = X ψ := hCψ
      _ ≤ |X ψ| := le_abs_self _
      _ ≤ B * (c * (R + ε / (B * c + 1))) := habs
      _ = c * R * B + B * c * (ε / (B * c + 1)) := by ring
      _ < c * R * B + ε := by linarith
  refine sSup_le ?_
  rintro r ⟨ω, hω, rfl⟩
  calc ENNReal.ofReal (C ω) ≤ ENNReal.ofReal (c * R * B) :=
        ENNReal.ofReal_le_ofReal (key ω hω)
    _ = ENNReal.ofReal (c * R) * ENNReal.ofReal B := ENNReal.ofReal_mul (mul_nonneg hc hR)
    _ = ENNReal.ofReal (c * R) * X.mass := by rw [hXB]

private theorem intervalIntegral_contDiff :
    ∀ (P : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (G : ℝ × Eucl P → V) (a b : ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : Eucl P => ∫ t in a..b, G (t, x)) ∧ (∀ j : ℕ, Continuous (fun p : ℝ × Eucl P => iteratedFDeriv ℝ j (fun z : Eucl P => G (p.1, z)) p.2)) ∧ ∀ (j : ℕ) (x : Eucl P), iteratedFDeriv ℝ j (fun y : Eucl P => ∫ t in a..b, G (t, y)) x = ∫ t in a..b, iteratedFDeriv ℝ j (fun z : Eucl P => G (t, z)) x := by
  intro P V _ _ _ G a b hG
  have hderiv : ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] (H : ℝ × Eucl P → W),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H → ∀ (t : ℝ) (x : Eucl P),
      HasFDerivAt (fun z : Eucl P => H (t, z))
        ((fderiv ℝ H (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ (Eucl P))) x := by
    intro W _ _ H hH t x
    exact (hH.differentiable (by simp) (t, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
  have hstep : ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      (H : ℝ × Eucl P → W), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H → ∀ x₀ : Eucl P,
      HasFDerivAt (fun x : Eucl P => ∫ t in a..b, H (t, x))
        (∫ t in a..b, (fderiv ℝ H (t, x₀)).comp (ContinuousLinearMap.inr ℝ ℝ (Eucl P))) x₀ := by
    intro W _ _ _ H hH x₀
    have hHc : Continuous H := hH.continuous
    have hH'c : Continuous fun p : ℝ × Eucl P =>
        (fderiv ℝ H p).comp (ContinuousLinearMap.inr ℝ ℝ (Eucl P)) :=
      (hH.continuous_fderiv (by simp)).clm_comp continuous_const
    obtain ⟨K, hK⟩ := (isCompact_uIcc.prod (isCompact_closedBall x₀ 1)).exists_bound_of_continuousOn
      hH'c.continuousOn
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le'' (μ := volume)
      (F := fun x t => H (t, x))
      (F' := fun x t => (fderiv ℝ H (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ (Eucl P)))
      (bound := fun _ => K) (ball_mem_nhds x₀ one_pos)
      (Eventually.of_forall fun x =>
        (hHc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      ((hHc.comp (continuous_id.prodMk continuous_const)).intervalIntegrable a b)
      ((hH'c.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_uIoc fun t ht x hx =>
        hK (t, x) ⟨uIoc_subset_uIcc ht, ball_subset_closedBall hx⟩)
      intervalIntegrable_const
      (Eventually.of_forall fun t x _ => hderiv W H hH t x)
  have claim : ∀ j : ℕ, ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      (H : ℝ × Eucl P → W), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H →
      ContDiff ℝ j (fun x : Eucl P => ∫ t in a..b, H (t, x)) ∧
      Continuous (fun p : ℝ × Eucl P => iteratedFDeriv ℝ j (fun z : Eucl P => H (p.1, z)) p.2) ∧
      ∀ x : Eucl P, iteratedFDeriv ℝ j (fun y : Eucl P => ∫ t in a..b, H (t, y)) x =
        ∫ t in a..b, iteratedFDeriv ℝ j (fun z : Eucl P => H (t, z)) x := by
    intro j
    induction j with
    | zero =>
      intro W _ _ _ H hH
      have hHc : Continuous H := hH.continuous
      refine ⟨?_, ?_, ?_⟩
      · rw [Nat.cast_zero, contDiff_zero]
        exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun x t => H (t, x)) (hHc.comp continuous_swap) a b
      · simp only [iteratedFDeriv_zero_eq_comp, Function.comp_def]
        exact (continuousMultilinearCurryFin0 ℝ (Eucl P) W).symm.continuous.comp hHc
      · intro x
        simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
        exact (LinearIsometry.intervalIntegral_comp_comm
          (continuousMultilinearCurryFin0 ℝ (Eucl P) W).symm.toLinearIsometry
          (fun t => H (t, x))).symm
    | succ j ih =>
      intro W _ _ _ H hH
      set H' : ℝ × Eucl P → (Eucl P →L[ℝ] W) :=
        fun p => (fderiv ℝ H p).comp (ContinuousLinearMap.inr ℝ ℝ (Eucl P)) with hH'
      have hH'smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H' :=
        (hH.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_comp contDiff_const
      obtain ⟨ih1, ih2, ih3⟩ := ih (Eucl P →L[ℝ] W) H' hH'smooth
      have hg : fderiv ℝ (fun x : Eucl P => ∫ t in a..b, H (t, x)) =
          fun x => ∫ t in a..b, H' (t, x) := by
        funext x
        exact (hstep W H hH x).fderiv
      have hgd : Differentiable ℝ (fun x : Eucl P => ∫ t in a..b, H (t, x)) :=
        fun x => (hstep W H hH x).differentiableAt
      have hpart : ∀ t : ℝ, fderiv ℝ (fun z : Eucl P => H (t, z)) = fun z => H' (t, z) :=
        fun t => funext fun z => (hderiv W H hH t z).fderiv
      refine ⟨?_, ?_, ?_⟩
      · rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
        refine ⟨hgd, fun h => absurd h (by simp), ?_⟩
        rw [hg]
        exact ih1
      · have : (fun p : ℝ × Eucl P => iteratedFDeriv ℝ (j + 1) (fun z : Eucl P => H (p.1, z)) p.2) =
            fun p => (continuousMultilinearCurryRightEquiv' ℝ j (Eucl P) W).symm
              (iteratedFDeriv ℝ j (fun z : Eucl P => H' (p.1, z)) p.2) := by
          funext p
          rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
          congr 2
          exact hpart p.1
        rw [this]
        exact (continuousMultilinearCurryRightEquiv' ℝ j (Eucl P) W).symm.continuous.comp ih2
      · intro x
        rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
        have : (fun y => fderiv ℝ (fun x : Eucl P => ∫ t in a..b, H (t, x)) y) =
            fun x => ∫ t in a..b, H' (t, x) := hg
        rw [this, ih3 x]
        have hint : IntervalIntegrable
            (fun t : ℝ => iteratedFDeriv ℝ j (fun z : Eucl P => H' (t, z)) x) volume a b :=
          (ih2.comp (continuous_id.prodMk continuous_const)).intervalIntegrable a b
        have e := ContinuousLinearMap.intervalIntegral_comp_comm
          ((continuousMultilinearCurryRightEquiv' ℝ j (Eucl P) W).symm :
            (Eucl P [×j]→L[ℝ] (Eucl P →L[ℝ] W)) →L[ℝ] (Eucl P [×(j + 1)]→L[ℝ] W)) hint
        simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv,
          ContinuousLinearEquiv.coe_coe] at e
        rw [← e]
        refine intervalIntegral.integral_congr (fun t _ => ?_)
        rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
        congr 2
        exact (hpart t).symm
  exact ⟨contDiff_infty.2 fun n => (claim n V G hG).1,
    fun j => (claim j V G hG).2.1,
    fun j x => (claim j V G hG).2.2 x⟩

private theorem integrand_contDiff_fderiv :
    ∀ (P k a : ℕ) (ω : EuclideanForm (Eucl P) (k + 1)),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ω →
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
            (fun p : ℝ × Eucl P => p.1 ^ a • (ω (p.1 • p.2)).curryLeft p.2) ∧
          ∀ (t : ℝ) (x w : Eucl P) (v : Fin k → Eucl P),
            fderiv ℝ (fun z : Eucl P => t ^ a • (ω (t • z)).curryLeft z) x w v =
              t ^ a * (t * fderiv ℝ ω (t • x) w (Fin.cons x v) + ω (t • x) (Fin.cons w v)) := by
  intro P k a ω hω
  obtain ⟨B, hB⟩ : ∃ B : Covector (Eucl P) (k + 1) →L[ℝ] (Eucl P →L[ℝ] Covector (Eucl P) k),
      ∀ α, B α = α.curryLeft :=
    ⟨(ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := Eucl P) (F := ℝ)
        (n := k)).toContinuousLinearMap, fun α => rfl⟩
  refine ⟨?_, ?_⟩
  · have hfun : (fun p : ℝ × Eucl P => p.1 ^ a • (ω (p.1 • p.2)).curryLeft p.2) =
        fun p => p.1 ^ a • B (ω (p.1 • p.2)) p.2 := by
      funext p; rw [hB]
    rw [hfun]
    have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × Eucl P => p.1 • p.2) :=
      contDiff_fst.smul contDiff_snd
    have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × Eucl P => B (ω (p.1 • p.2))) := by
      exact (ContinuousLinearMap.contDiff (F := Eucl P →L[ℝ] Covector (Eucl P) k) B).comp
        (hω.comp hs)
    have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun p : ℝ × Eucl P => B (ω (p.1 • p.2)) p.2) :=
      h1.clm_apply contDiff_snd
    exact (contDiff_fst.pow a).smul h2
  · intro t x w v
    have hfun : (fun z : Eucl P => t ^ a • (ω (t • z)).curryLeft z) =
        fun z => t ^ a • B (ω (t • z)) z := by
      funext z; rw [hB]
    rw [hfun]
    have hω' : HasFDerivAt ω (fderiv ℝ ω (t • x)) (t • x) :=
      (hω.differentiable (by simp) (t • x)).hasFDerivAt
    have hs : HasFDerivAt (fun z : Eucl P => t • z) (t • ContinuousLinearMap.id ℝ (Eucl P)) x :=
      (hasFDerivAt_id x).const_smul t
    have hc : HasFDerivAt (fun z : Eucl P => B (ω (t • z)))
        (B.comp ((fderiv ℝ ω (t • x)).comp (t • ContinuousLinearMap.id ℝ (Eucl P)))) x := by
      exact HasFDerivAt.comp (F := Covector (Eucl P) (k + 1))
        (G := Eucl P →L[ℝ] Covector (Eucl P) k) x
        (ContinuousLinearMap.hasFDerivAt (F := Eucl P →L[ℝ] Covector (Eucl P) k) B)
        (hω'.comp x hs)
    have happ := hc.clm_apply (hasFDerivAt_id x)
    have hf : HasFDerivAt (fun z : Eucl P => t ^ a • B (ω (t • z)) z)
        (t ^ a • ((B (ω (t • x))).comp (ContinuousLinearMap.id ℝ (Eucl P)) +
          (B.comp ((fderiv ℝ ω (t • x)).comp (t • ContinuousLinearMap.id ℝ (Eucl P)))).flip x)) x :=
      happ.const_smul (t ^ a)
    rw [hf.fderiv]
    simp only [_root_.smul_apply, _root_.add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply, hB,
      ContinuousAlternatingMap.curryLeft_apply_apply, map_smul, smul_eq_mul,
      ContinuousAlternatingMap.curryLeft_smul]
    rw [add_comm]
    rfl

private theorem integrand_iteratedFDeriv_le :
    ∀ (P k a : ℕ) (ω : EuclideanForm (Eucl P) (k + 1)), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ω →
      ∀ (j : ℕ) (R D : ℝ), 0 ≤ D →
        (∀ i ≤ j, ∀ y ∈ closedBall (0 : Eucl P) R, ‖iteratedFDeriv ℝ i ω y‖ ≤ D) →
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ closedBall (0 : Eucl P) R,
          ‖iteratedFDeriv ℝ j (fun z : Eucl P => t ^ a • (ω (t • z)).curryLeft z) x‖ ≤
            (R + j) * D := by
  intro P k a ω hω j R D hD hbound t ht x hx
  have leibniz : ∀ (n : ℕ) (F G : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
      [NormedAddCommGroup G] [NormedSpace ℝ G] (B : F →L[ℝ] Eucl P →L[ℝ] G),
      (∀ u v, ‖B u v‖ ≤ ‖u‖ * ‖v‖) →
      ∀ g : Eucl P → F, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g → ∀ y : Eucl P,
        ‖iteratedFDeriv ℝ n (fun z => B (g z) z) y‖ ≤
          ‖y‖ * ‖iteratedFDeriv ℝ n g y‖ + n * ‖iteratedFDeriv ℝ (n - 1) g y‖ := by
    intro n
    induction n with
    | zero =>
      intro F G _ _ _ _ B hB g hg y
      rw [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_zero, Nat.cast_zero, zero_mul, add_zero,
        mul_comm]
      exact hB (g y) y
    | succ n ih =>
      intro F G _ _ _ _ B hB g hg y
      obtain ⟨B', hB'apply, hB'bound⟩ :
          ∃ B' : (Eucl P →L[ℝ] F) →L[ℝ] Eucl P →L[ℝ] Eucl P →L[ℝ] G,
            (∀ A z h, B' A z h = B (A h) z) ∧ ∀ A z, ‖B' A z‖ ≤ ‖A‖ * ‖z‖ := by
        refine ⟨((ContinuousLinearMap.compL ℝ (Eucl P) F G).comp B.flip).flip,
          fun A z h => rfl, fun A z => ?_⟩
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
        change ‖B (A h) z‖ ≤ ‖A‖ * ‖z‖ * ‖h‖
        calc ‖B (A h) z‖ ≤ ‖A h‖ * ‖z‖ := hB (A h) z
          _ ≤ ‖A‖ * ‖h‖ * ‖z‖ := by gcongr; exact A.le_opNorm h
          _ = ‖A‖ * ‖z‖ * ‖h‖ := by ring
      have hBnorm : ‖B‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
        rw [one_mul]
        exact hB u v
      have hgd : Differentiable ℝ g := (contDiff_infty_iff_fderiv.1 hg).1
      have hdg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ g) :=
        (contDiff_infty_iff_fderiv.1 hg).2
      have hderiv : fderiv ℝ (fun z => B (g z) z) = fun z => B (g z) + B' (fderiv ℝ g z) z := by
        funext z
        have h1 : HasFDerivAt (fun z => B (g z)) (B.comp (fderiv ℝ g z)) z :=
          B.hasFDerivAt.comp z (hgd z).hasFDerivAt
        have h2 : HasFDerivAt (fun z => B (g z) z)
            ((B (g z)).comp (ContinuousLinearMap.id ℝ (Eucl P)) +
              (B.comp (fderiv ℝ g z)).flip z) z :=
          h1.clm_apply (hasFDerivAt_id z)
        rw [h2.fderiv]
        ext h
        simp [hB'apply]
      have hc1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => B (g z)) := B.contDiff.comp hg
      have hc2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => B' (fderiv ℝ g z) z) :=
        B'.isBoundedBilinearMap.contDiff.comp (hdg.prodMk contDiff_id)
      have hle : ((n : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
      have hadd : iteratedFDeriv ℝ n (fun z => B (g z) + B' (fderiv ℝ g z) z) y =
          iteratedFDeriv ℝ n (fun z => B (g z)) y +
            iteratedFDeriv ℝ n (fun z => B' (fderiv ℝ g z) z) y :=
        iteratedFDeriv_add_apply (hc1.contDiffAt.of_le hle) (hc2.contDiffAt.of_le hle)
      have hcomp : iteratedFDeriv ℝ n (fun z => B (g z)) y =
          B.compContinuousMultilinearMap (iteratedFDeriv ℝ n g y) :=
        B.iteratedFDeriv_comp_left hg.contDiffAt hle
      have e1 : ‖iteratedFDeriv ℝ n (fun z => B (g z)) y‖ ≤ ‖iteratedFDeriv ℝ n g y‖ := by
        rw [hcomp]
        calc ‖B.compContinuousMultilinearMap (iteratedFDeriv ℝ n g y)‖
            ≤ ‖B‖ * ‖iteratedFDeriv ℝ n g y‖ := B.norm_compContinuousMultilinearMap_le _
          _ ≤ 1 * ‖iteratedFDeriv ℝ n g y‖ := by gcongr
          _ = ‖iteratedFDeriv ℝ n g y‖ := one_mul _
      have e2 := ih (Eucl P →L[ℝ] F) (Eucl P →L[ℝ] G) B' hB'bound (fderiv ℝ g) hdg y
      rw [norm_iteratedFDeriv_fderiv] at e2
      have e3 : (n : ℝ) * ‖iteratedFDeriv ℝ (n - 1) (fderiv ℝ g) y‖ =
          n * ‖iteratedFDeriv ℝ n g y‖ := by
        rcases n with _ | m
        · simp
        · rw [norm_iteratedFDeriv_fderiv, Nat.add_sub_cancel]
      rw [e3] at e2
      rw [← norm_iteratedFDeriv_fderiv, hderiv, hadd, Nat.add_sub_cancel]
      calc ‖iteratedFDeriv ℝ n (fun z => B (g z)) y +
            iteratedFDeriv ℝ n (fun z => B' (fderiv ℝ g z) z) y‖
          ≤ ‖iteratedFDeriv ℝ n (fun z => B (g z)) y‖ +
            ‖iteratedFDeriv ℝ n (fun z => B' (fderiv ℝ g z) z) y‖ := norm_add_le _ _
        _ ≤ ‖iteratedFDeriv ℝ n g y‖ +
            (‖y‖ * ‖iteratedFDeriv ℝ (n + 1) g y‖ + n * ‖iteratedFDeriv ℝ n g y‖) :=
              add_le_add e1 e2
        _ = ‖y‖ * ‖iteratedFDeriv ℝ (n + 1) g y‖ +
            ((n + 1 : ℕ) : ℝ) * ‖iteratedFDeriv ℝ n g y‖ := by push_cast; ring
  obtain ⟨B, hB, hBbound⟩ :
      ∃ B : Covector (Eucl P) (k + 1) →L[ℝ] Eucl P →L[ℝ] Covector (Eucl P) k,
        (∀ α, B α = α.curryLeft) ∧ ∀ u v, ‖B u v‖ ≤ ‖u‖ * ‖v‖ := by
    refine ⟨(ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := Eucl P) (F := ℝ)
      (n := k)).toContinuousLinearMap, fun α => rfl, fun u v => ?_⟩
    calc ‖(ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := Eucl P) (F := ℝ)
          (n := k)).toContinuousLinearMap u v‖
        ≤ ‖(ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := Eucl P) (F := ℝ)
          (n := k)).toContinuousLinearMap u‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖u‖ * ‖v‖ := by
          rw [LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.norm_map]
  have hx' : ‖x‖ ≤ R := by simpa using hx
  have hR : 0 ≤ R := (norm_nonneg x).trans hx'
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  have hfun : (fun z : Eucl P => t ^ a • (ω (t • z)).curryLeft z) =
      fun z => t ^ a • B (ω (t • z)) z := by
    funext z; rw [hB]
  rw [hfun]
  set L : Eucl P →L[ℝ] Eucl P := t • ContinuousLinearMap.id ℝ (Eucl P) with hL
  have hLnorm : ‖L‖ ≤ 1 := by
    rw [hL, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
    calc t * ‖ContinuousLinearMap.id ℝ (Eucl P)‖ ≤ 1 * 1 :=
          mul_le_mul ht1 ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hgfun : (fun z : Eucl P => ω (t • z)) = ω ∘ L := by
    funext z; simp [hL]
  have hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : Eucl P => ω (t • z)) := by
    rw [hgfun]; exact hω.comp L.contDiff
  have hgnorm : ∀ i ≤ j, ‖iteratedFDeriv ℝ i (fun z : Eucl P => ω (t • z)) x‖ ≤ D := by
    intro i hi
    rw [hgfun, L.iteratedFDeriv_comp_right hω x (by exact_mod_cast le_top)]
    have hLx : L x ∈ closedBall (0 : Eucl P) R := by
      rw [mem_closedBall, dist_zero_right]
      calc ‖L x‖ ≤ ‖L‖ * ‖x‖ := L.le_opNorm x
        _ ≤ 1 * R := mul_le_mul hLnorm hx' (norm_nonneg x) zero_le_one
        _ = R := one_mul R
    calc ‖(iteratedFDeriv ℝ i ω (L x)).compContinuousLinearMap fun _ => L‖
        ≤ ‖iteratedFDeriv ℝ i ω (L x)‖ * ∏ _ : Fin i, ‖L‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ D * 1 := by
          apply mul_le_mul (hbound i hi _ hLx) _ (Finset.prod_nonneg fun _ _ => norm_nonneg _) hD
          exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hLnorm)
      _ = D := mul_one D
  have hH : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : Eucl P => B (ω (t • z)) z) :=
    B.isBoundedBilinearMap.contDiff.comp (hg.prodMk contDiff_id)
  have hsmul : iteratedFDeriv ℝ j (fun z : Eucl P => t ^ a • B (ω (t • z)) z) x =
      t ^ a • iteratedFDeriv ℝ j (fun z : Eucl P => B (ω (t • z)) z) x :=
    iteratedFDeriv_const_smul_apply' (hH.contDiffAt.of_le (by exact_mod_cast le_top))
  rw [hsmul, norm_smul]
  have hta : ‖t ^ a‖ ≤ 1 := by
    rw [norm_pow, Real.norm_eq_abs, abs_of_nonneg ht0]
    exact pow_le_one₀ ht0 ht1
  have key := leibniz j _ _ B hBbound (fun z => ω (t • z)) hg x
  have hsum : ‖x‖ * ‖iteratedFDeriv ℝ j (fun z => ω (t • z)) x‖ +
      j * ‖iteratedFDeriv ℝ (j - 1) (fun z => ω (t • z)) x‖ ≤ (R + j) * D := by
    have e1 : ‖x‖ * ‖iteratedFDeriv ℝ j (fun z => ω (t • z)) x‖ ≤ R * D :=
      mul_le_mul hx' (hgnorm j le_rfl) (norm_nonneg _) hR
    have e2 : (j : ℝ) * ‖iteratedFDeriv ℝ (j - 1) (fun z => ω (t • z)) x‖ ≤ j * D :=
      mul_le_mul_of_nonneg_left (hgnorm (j - 1) (Nat.sub_le j 1)) (Nat.cast_nonneg j)
    linarith
  calc ‖t ^ a‖ * ‖iteratedFDeriv ℝ j (fun z : Eucl P => B (ω (t • z)) z) x‖
      ≤ 1 * ((R + j) * D) := mul_le_mul hta (key.trans hsum) (norm_nonneg _) zero_le_one
    _ = (R + j) * D := one_mul _

private theorem radial_operator :
    ∀ (P k a : ℕ) (ω : EuclideanForm (Eucl P) (k + 1)),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ω →
      ∃ ψ : EuclideanForm (Eucl P) k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧
        (∀ (x : Eucl P) (v : Fin k → Eucl P),
          ψ x v = ∫ t in (0 : ℝ)..1, t ^ a * ω (t • x) (Fin.cons x v)) ∧
        (∀ (x w : Eucl P) (v : Fin k → Eucl P),
          fderiv ℝ ψ x w v = ∫ t in (0 : ℝ)..1,
            t ^ a * (t * fderiv ℝ ω (t • x) w (Fin.cons x v) + ω (t • x) (Fin.cons w v))) ∧
        ∀ (j : ℕ) (R D : ℝ), 0 ≤ D →
          (∀ i ≤ j, ∀ y ∈ closedBall (0 : Eucl P) R, ‖iteratedFDeriv ℝ i ω y‖ ≤ D) →
          ∀ x ∈ closedBall (0 : Eucl P) R, ‖iteratedFDeriv ℝ j ψ x‖ ≤ (R + j) * D := by
  intro P k a ω hω
  obtain ⟨hGsmooth, hGderiv⟩ := integrand_contDiff_fderiv P k a ω hω
  obtain ⟨hψsmooth, hGcont, hψiter⟩ :=
    intervalIntegral_contDiff P (Covector (Eucl P) k) _ 0 1 hGsmooth
  dsimp only at hψsmooth hGcont hψiter
  refine ⟨fun x => ∫ t in (0 : ℝ)..1, t ^ a • (ω (t • x)).curryLeft x, hψsmooth, ?_, ?_, ?_⟩
  · intro x v
    have hc : Continuous fun t : ℝ => t ^ a • (ω (t • x)).curryLeft x :=
      hGsmooth.continuous.comp (continuous_id.prodMk continuous_const)
    have e := (ContinuousAlternatingMap.apply ℝ (Eucl P) ℝ v).intervalIntegral_comp_comm
      (hc.intervalIntegrable (μ := volume) 0 1)
    simp only [ContinuousAlternatingMap.apply_apply] at e
    beta_reduce
    rw [← e]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.curryLeft_apply_apply,
      smul_eq_mul]
    rfl
  · intro x w v
    have hc₁ : Continuous fun t : ℝ =>
        iteratedFDeriv ℝ 1 (fun z => t ^ a • (ω (t • z)).curryLeft z) x :=
      (hGcont 1).comp (continuous_id.prodMk continuous_const)
    have hc₂ : Continuous fun t : ℝ =>
        iteratedFDeriv ℝ 1 (fun z => t ^ a • (ω (t • z)).curryLeft z) x (fun _ => w) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Eucl P) (Covector (Eucl P) k)
        (fun _ => w)).continuous.comp hc₁
    have e₁ := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Eucl P) (Covector (Eucl P) k)
      (fun _ => w)).intervalIntegral_comp_comm (hc₁.intervalIntegrable (μ := volume) 0 1)
    have e₂ := (ContinuousAlternatingMap.apply ℝ (Eucl P) ℝ v).intervalIntegral_comp_comm
      (hc₂.intervalIntegrable (μ := volume) 0 1)
    simp only [ContinuousMultilinearMap.apply_apply, ContinuousAlternatingMap.apply_apply] at e₁ e₂
    have e₀ : ∀ f : Eucl P → Covector (Eucl P) k,
        fderiv ℝ f x w = iteratedFDeriv ℝ 1 f x (fun _ => w) :=
      fun f => (iteratedFDeriv_one_apply (fun _ : Fin 1 => w)).symm
    rw [e₀, hψiter 1 x, ← e₁, ← e₂]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [iteratedFDeriv_one_apply]
    exact hGderiv t x w v
  · intro j R D hD hω_le x hx
    rw [hψiter j x]
    have hle : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
        ‖iteratedFDeriv ℝ j (fun z => t ^ a • (ω (t • z)).curryLeft z) x‖ ≤ (R + j) * D := by
      intro t ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      exact integrand_iteratedFDeriv_le P k a ω hω j R D hD hω_le t
        ⟨ht.1.le, ht.2⟩ x hx
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hle
    rwa [sub_zero, abs_one, mul_one] at h

private theorem radial_integrand_identity :
    ∀ (P k : ℕ) (L : Eucl P →L[ℝ] Covector (Eucl P) (k + 1)) (α : Covector (Eucl P) (k + 1))
      (x : Eucl P) (u : Fin (k + 1) → Eucl P) (t : ℝ),
      t ^ (k + 1) * ContinuousAlternatingMap.alternatizeUncurryFin L (Fin.cons x u) +
          ∑ j : Fin (k + 1), (-1 : ℝ) ^ (j : ℕ) *
            (t ^ k * (t * L (u j) (Fin.cons x (Fin.removeNth j u)) +
              α (Fin.cons (u j) (Fin.removeNth j u)))) =
        t ^ (k + 1) * L x u + ((k : ℝ) + 1) * t ^ k * α u := by
  intro P k L α x u t
  have hrem : ∀ j : Fin (k + 1),
      Fin.removeNth j.succ (Fin.cons x u : Fin (k + 2) → Eucl P) =
        Fin.cons x (Fin.removeNth j u) :=
    fun j => Fin.cons_comp_succ_succAbove x u j
  have hA : ContinuousAlternatingMap.alternatizeUncurryFin L (Fin.cons x u) =
      L x u - ∑ j : Fin (k + 1), (-1 : ℝ) ^ (j : ℕ) *
        L (u j) (Fin.cons x (Fin.removeNth j u)) := by
    rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.cons_zero, Fin.removeNth_zero, Fin.tail_cons,
      Fin.val_succ, Fin.cons_succ, hrem, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      pow_succ, mul_neg, mul_one, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
  have hB : ∑ j : Fin (k + 1), (-1 : ℝ) ^ (j : ℕ) * α (Fin.cons (u j) (Fin.removeNth j u)) =
      ((k : ℝ) + 1) * α u := by
    have h := congrArg (fun f => f u) (ContinuousAlternatingMap.alternatizeUncurryFin_curryLeft α)
    simp only [ContinuousAlternatingMap.alternatizeUncurryFin_apply,
      ContinuousAlternatingMap.curryLeft_apply_apply, ContinuousAlternatingMap.smul_apply,
      zsmul_eq_mul, nsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Nat.cast_add,
      Nat.cast_one] at h
    exact h
  have hsum : ∑ j : Fin (k + 1), (-1 : ℝ) ^ (j : ℕ) *
        (t ^ k * (t * L (u j) (Fin.cons x (Fin.removeNth j u)) +
          α (Fin.cons (u j) (Fin.removeNth j u)))) =
      t ^ (k + 1) * ∑ j : Fin (k + 1), (-1 : ℝ) ^ (j : ℕ) *
          L (u j) (Fin.cons x (Fin.removeNth j u)) +
        t ^ k * ∑ j : Fin (k + 1), (-1 : ℝ) ^ (j : ℕ) *
          α (Fin.cons (u j) (Fin.removeNth j u)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hA, hsum, hB]
  ring

private theorem radial_ftc :
    ∀ (P n m : ℕ) (φ : EuclideanForm (Eucl P) n), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ →
      ∀ (x : Eucl P) (u : Fin n → Eucl P),
        ∫ t in (0 : ℝ)..1, (t ^ (m + 1) * fderiv ℝ φ (t • x) x u +
          ((m : ℝ) + 1) * t ^ m * φ (t • x) u) = φ x u := by
  intro P n m φ hφ x u
  have hdiff : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hcont : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => s ^ (m + 1) * φ (s • x) u)
        (t ^ (m + 1) * fderiv ℝ φ (t • x) x u + ((m : ℝ) + 1) * t ^ m * φ (t • x) u) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => s • x) x t := by
      simpa using (hasDerivAt_id t).smul_const x
    have h2 : HasDerivAt (fun s : ℝ => φ (s • x)) (fderiv ℝ φ (t • x) x) t :=
      (hdiff (t • x)).hasFDerivAt.comp_hasDerivAt t h1
    have h3 : HasDerivAt (fun s : ℝ => φ (s • x) u) (fderiv ℝ φ (t • x) x u) t :=
      (ContinuousAlternatingMap.apply ℝ (Eucl P) ℝ u).hasFDerivAt.comp_hasDerivAt t h2
    refine ((hasDerivAt_pow (m + 1) t).fun_mul h3).congr_deriv ?_
    rw [Nat.add_sub_cancel]
    push_cast
    ring
  have hint : IntervalIntegrable (fun t : ℝ => t ^ (m + 1) * fderiv ℝ φ (t • x) x u +
      ((m : ℝ) + 1) * t ^ m * φ (t • x) u) volume 0 1 := by
    apply Continuous.intervalIntegrable
    have hc1 : Continuous fun t : ℝ => fderiv ℝ φ (t • x) x u := by
      have : Continuous fun t : ℝ => fderiv ℝ φ (t • x) x :=
        (hcont.comp (continuous_id.smul continuous_const)).clm_apply continuous_const
      exact (ContinuousAlternatingMap.apply ℝ (Eucl P) ℝ u).continuous.comp this
    have hc2 : Continuous fun t : ℝ => φ (t • x) u :=
      (ContinuousAlternatingMap.apply ℝ (Eucl P) ℝ u).continuous.comp
        (hφ.continuous.comp (continuous_id.smul continuous_const))
    exact ((continuous_pow (m + 1)).mul hc1).add
      ((continuous_const.mul (continuous_pow m)).mul hc2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

private theorem radial_degree_zero :
    ∀ (P : ℕ) (φ χ : EuclideanForm (Eucl P) 0), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ →
      (∀ (x : Eucl P) (v : Fin 0 → Eucl P),
        χ x v = ∫ t in (0 : ℝ)..1, t ^ 0 * extDeriv φ (t • x) (Fin.cons x v)) →
      ∀ x, χ x = φ x - φ 0 := by
  intro P φ χ hφ hχ x
  ext v
  have hd : ∀ t : ℝ, extDeriv φ (t • x) (Fin.cons x v) = fderiv ℝ φ (t • x) x v := by
    intro t
    rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.cons_zero]
    exact congrArg _ (Subsingleton.elim _ _)
  rw [hχ x v, ContinuousAlternatingMap.sub_apply]
  simp only [pow_zero, one_mul, hd]
  have hdiff : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hcont : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => φ (s • x) v) (fderiv ℝ φ (t • x) x v) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => s • x) x t := by
      simpa using (hasDerivAt_id t).smul_const x
    have h2 : HasDerivAt (fun s : ℝ => φ (s • x)) (fderiv ℝ φ (t • x) x) t :=
      (hdiff (t • x)).hasFDerivAt.comp_hasDerivAt t h1
    exact (ContinuousAlternatingMap.apply ℝ (Eucl P) ℝ v).hasFDerivAt.comp_hasDerivAt t h2
  have hint : IntervalIntegrable (fun t : ℝ => fderiv ℝ φ (t • x) x v) volume 0 1 := by
    apply Continuous.intervalIntegrable
    have : Continuous fun t : ℝ => fderiv ℝ φ (t • x) x :=
      (hcont.comp (continuous_id.smul continuous_const)).clm_apply continuous_const
    exact (ContinuousAlternatingMap.apply ℝ (Eucl P) ℝ v).continuous.comp this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

private theorem radial_homotopy : (∀ (P k : ℕ) (φ : EuclideanForm (Eucl P) (k + 1)) (ψ : EuclideanForm (Eucl P) k) (χ : EuclideanForm (Eucl P) (k + 1)), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → (∀ (x w : Eucl P) (v : Fin k → Eucl P), fderiv ℝ ψ x w v = ∫ t in (0 : ℝ)..1, t ^ k * (t * fderiv ℝ φ (t • x) w (Fin.cons x v) + φ (t • x) (Fin.cons w v))) → (∀ (x : Eucl P) (v : Fin (k + 1) → Eucl P), χ x v = ∫ t in (0 : ℝ)..1, t ^ (k + 1) * extDeriv φ (t • x) (Fin.cons x v)) → ∀ x, χ x + extDeriv ψ x = φ x) ∧ (∀ (P : ℕ) (φ χ : EuclideanForm (Eucl P) 0), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → (∀ (x : Eucl P) (v : Fin 0 → Eucl P), χ x v = ∫ t in (0 : ℝ)..1, t ^ 0 * extDeriv φ (t • x) (Fin.cons x v)) → ∀ x, χ x = φ x - φ 0) := by
  refine ⟨fun P k φ ψ χ hφ hψ hχ x => ?_, radial_degree_zero⟩
  have hφc : Continuous φ := hφ.continuous
  have hDφ : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  have hdφ : Continuous (extDeriv φ) :=
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Eucl P) ℝ).continuous.comp hDφ
  have hsx : Continuous fun t : ℝ => t • x := continuous_id.smul continuous_const
  ext u
  have hg : ∀ j : Fin (k + 1), Continuous fun t : ℝ => t ^ k * (t * fderiv ℝ φ (t • x) (u j)
      (Fin.cons x (Fin.removeNth j u)) + φ (t • x) (Fin.cons (u j) (Fin.removeNth j u))) := by
    intro j
    have h1 : Continuous fun t : ℝ => fderiv ℝ φ (t • x) (u j) (Fin.cons x (Fin.removeNth j u)) :=
      ((hDφ.comp hsx).clm_apply continuous_const).eval_const _
    have h2 : Continuous fun t : ℝ => φ (t • x) (Fin.cons (u j) (Fin.removeNth j u)) :=
      (hφc.comp hsx).eval_const _
    exact (continuous_pow k).mul ((continuous_id.mul h1).add h2)
  have hf : Continuous fun t : ℝ => t ^ (k + 1) * extDeriv φ (t • x) (Fin.cons x u) :=
    (continuous_pow (k + 1)).mul ((hdφ.comp hsx).eval_const _)
  have hdψ : extDeriv ψ x u = ∑ j : Fin (k + 1), (-1 : ℝ) ^ (j : ℕ) *
      ∫ t in (0 : ℝ)..1, t ^ k * (t * fderiv ℝ φ (t • x) (u j) (Fin.cons x (Fin.removeNth j u)) +
        φ (t • x) (Fin.cons (u j) (Fin.removeNth j u))) := by
    rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hψ x (u j) (Fin.removeNth j u), zsmul_eq_mul]
    push_cast
    rfl
  rw [ContinuousAlternatingMap.add_apply, hχ x u, hdψ]
  simp_rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum fun j _ => ((hg j).const_mul _).intervalIntegrable 0 1,
    ← intervalIntegral.integral_add (hf.intervalIntegrable 0 1)
      ((continuous_finsetSum _ fun j _ => (hg j).const_mul _).intervalIntegrable 0 1)]
  rw [← radial_ftc P (k + 1) k φ hφ x u]
  refine intervalIntegral.integral_congr fun t _ => ?_
  exact radial_integrand_identity P k (fderiv ℝ φ (t • x)) (φ (t • x)) x u t

private theorem exists_cone : ∀ (P m : ℕ) (R : ℝ) (X : CurrentOn (univ : Set (Eucl P)) m), X.support ⊆ closedBall 0 R → ∃ C : CurrentOn (univ : Set (Eucl P)) (m + 1), (∀ (ω : TestFormOn (univ : Set (Eucl P)) (m + 1)) (ψ : TestFormOn (univ : Set (Eucl P)) m), (∃ N : Set (Eucl P), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N, ∀ v : Fin m → Eucl P, (ψ : EuclideanForm (Eucl P) m) x v = ∫ t in (0 : ℝ)..1, t ^ m * (ω : EuclideanForm (Eucl P) (m + 1)) (t • x) (Fin.cons x v)) → C ω = X ψ) := by
  intro P m R X hX
  obtain ⟨Φ, hΦ, hΦH⟩ := cutoff_radial_operator P m (max R 0 + 1)
    fun ω hω => by
      obtain ⟨ψ, hψ, hψH, -, hψD⟩ := radial_operator P m m ω hω
      exact ⟨ψ, hψ, hψH, hψD⟩
  refine ⟨⟨X.toAlgebraicCurrent ∘ₗ Φ, fun ωs hωs => X.continuous' (fun l => Φ (ωs l)) (hΦ ωs hωs)⟩, ?_⟩
  rintro ω ψ ⟨N, hN, hXN, hψN⟩
  have hXr : X.support ⊆ ball 0 (max R 0 + 1) :=
    hX.trans (closedBall_subset_ball ((le_max_left R 0).trans_lt (lt_add_one _)))
  have hN' : IsOpen (N ∩ ball 0 (max R 0 + 1)) := hN.inter isOpen_ball
  have hsupp : tsupport ((Φ ω - ψ : TestFormOn (univ : Set (Eucl P)) m) : EuclideanForm (Eucl P) m) ⊆
      (N ∩ ball 0 (max R 0 + 1))ᶜ := by
    refine closure_minimal ?_ hN'.isClosed_compl
    intro x hx hxN
    apply hx
    rw [Submodule.coe_sub, Pi.sub_apply, sub_eq_zero]
    exact ContinuousAlternatingMap.ext fun v => (hΦH ω x hxN.2 v).trans (hψN x hxN.1 v).symm
  have hzero : X (Φ ω - ψ) = 0 :=
    CurrentOn.apply_eq_zero_of_disjoint_support P m univ X (Φ ω - ψ)
      (Set.disjoint_of_subset_left hsupp
        (Set.disjoint_compl_left_iff_subset.2 (subset_inter hXN hXr)))
  have hsub : X.toAlgebraicCurrent (Φ ω - ψ) =
      X.toAlgebraicCurrent (Φ ω) - X.toAlgebraicCurrent ψ := map_sub X.toAlgebraicCurrent (Φ ω) ψ
  change X.toAlgebraicCurrent (Φ ω) = X.toAlgebraicCurrent ψ
  rw [← sub_eq_zero, ← hsub]
  exact hzero

private theorem cone_estimates : ∀ (P m : ℕ), ∃ c : ℝ, 0 ≤ c ∧ ∀ R : ℝ, 0 ≤ R → (∀ (X : CurrentOn (univ : Set (Eucl P)) m) (C : CurrentOn (univ : Set (Eucl P)) (m + 1)), X.support ⊆ closedBall 0 R → (∀ (ω : TestFormOn (univ : Set (Eucl P)) (m + 1)) (ψ : TestFormOn (univ : Set (Eucl P)) m), (∃ N : Set (Eucl P), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N, ∀ v : Fin m → Eucl P, (ψ : EuclideanForm (Eucl P) m) x v = ∫ t in (0 : ℝ)..1, t ^ m * (ω : EuclideanForm (Eucl P) (m + 1)) (t • x) (Fin.cons x v)) → C ω = X ψ) → C.support ⊆ closedBall 0 R ∧ (X.mass < ∞ → C.mass ≤ ENNReal.ofReal (c * R) * X.mass)) ∧ (∀ (Xj : ℕ → CurrentOn (univ : Set (Eucl P)) m) (X : CurrentOn (univ : Set (Eucl P)) m) (Cj : ℕ → CurrentOn (univ : Set (Eucl P)) (m + 1)) (C : CurrentOn (univ : Set (Eucl P)) (m + 1)), (∀ j, (Xj j).support ⊆ closedBall 0 R) → X.support ⊆ closedBall 0 R → (∀ j, (∀ (ω : TestFormOn (univ : Set (Eucl P)) (m + 1)) (ψ : TestFormOn (univ : Set (Eucl P)) m), (∃ N : Set (Eucl P), IsOpen N ∧ (Xj j).support ⊆ N ∧ ∀ x ∈ N, ∀ v : Fin m → Eucl P, (ψ : EuclideanForm (Eucl P) m) x v = ∫ t in (0 : ℝ)..1, t ^ m * (ω : EuclideanForm (Eucl P) (m + 1)) (t • x) (Fin.cons x v)) → (Cj j) ω = (Xj j) ψ)) → (∀ (ω : TestFormOn (univ : Set (Eucl P)) (m + 1)) (ψ : TestFormOn (univ : Set (Eucl P)) m), (∃ N : Set (Eucl P), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N, ∀ v : Fin m → Eucl P, (ψ : EuclideanForm (Eucl P) m) x v = ∫ t in (0 : ℝ)..1, t ^ m * (ω : EuclideanForm (Eucl P) (m + 1)) (t • x) (Fin.cons x v)) → C ω = X ψ) → WeaklyConvergesOn Xj X → WeaklyConvergesOn Cj C) := by
  intro P m
  have hcut : ∀ (ω : TestFormOn (univ : Set (Eucl P)) (m + 1)) (r s : ℝ), 0 < r → r < s →
      ∃ ψ : TestFormOn (univ : Set (Eucl P)) m,
        (∀ x ∈ ball (0 : Eucl P) r, ∀ v : Fin m → Eucl P,
          (ψ : EuclideanForm (Eucl P) m) x v = ∫ t in (0 : ℝ)..1,
            t ^ m * (ω : EuclideanForm (Eucl P) (m + 1)) (t • x) (Fin.cons x v)) ∧
        ((∀ y, euclideanCovectorNorm ((ω : EuclideanForm (Eucl P) (m + 1)) y) ≤ 1) →
          ∀ x, euclideanCovectorNorm ((ψ : EuclideanForm (Eucl P) m) x) ≤
            (P : ℝ) ^ (2 * m + 1) * s) := by
    intro ω r s hr hrs
    obtain ⟨ψ₀, hψ₀, hψ₀eq, -⟩ :=
      radial_operator P m m (ω : EuclideanForm (Eucl P) (m + 1))
        ω.property.1.1
    exact cutoff_radial_form P m ω ψ₀ r s hψ₀ hψ₀eq hr hrs
  refine ⟨(P : ℝ) ^ (2 * m + 1), by positivity, fun R hR => ⟨?_, ?_⟩⟩
  · intro X C hX hcone
    refine ⟨cone_support P m R X C hX hcone, fun hXm => ?_⟩
    refine mass_le_of_forms P m (m + 1) X C ((P : ℝ) ^ (2 * m + 1)) R
      (by positivity) hR hXm fun ω hω δ hδ => ?_
    obtain ⟨ψ, hψeq, hψle⟩ := hcut ω (R + δ / 2) (R + δ) (by linarith) (by linarith)
    exact ⟨ψ, hcone ω ψ ⟨ball 0 (R + δ / 2), isOpen_ball,
      hX.trans (closedBall_subset_ball (by linarith)), hψeq⟩, hψle hω.2⟩
  · intro Xj X Cj C hXj hX hconej hcone hconv ω
    obtain ⟨ψ, hψeq, -⟩ := hcut ω (R + 1) (R + 2) (by linarith) (by linarith)
    have hj : ∀ j, Cj j ω = Xj j ψ := fun j => hconej j ω ψ ⟨ball 0 (R + 1), isOpen_ball,
      (hXj j).trans (closedBall_subset_ball (by linarith)), hψeq⟩
    rw [hcone ω ψ ⟨ball 0 (R + 1), isOpen_ball,
      hX.trans (closedBall_subset_ball (by linarith)), hψeq⟩]
    exact (hconv ψ).congr fun j => (hj j).symm

private theorem cone_boundary :
    ∀ (P m : ℕ) (R : ℝ) (Y C : CurrentOn (univ : Set (Eucl P)) (m + 1)),
      Y.support ⊆ closedBall 0 R →
      (∀ (ω : TestFormOn (univ : Set (Eucl P)) (m + 1)) (ψ : TestFormOn (univ : Set (Eucl P)) m),
        (∃ N : Set (Eucl P), IsOpen N ∧ Y.boundary.support ⊆ N ∧ ∀ x ∈ N, ∀ v : Fin m → Eucl P,
          (ψ : EuclideanForm (Eucl P) m) x v = ∫ t in (0 : ℝ)..1,
            t ^ m * (ω : EuclideanForm (Eucl P) (m + 1)) (t • x) (Fin.cons x v)) →
        C ω = Y.boundary ψ) →
      C.boundary = Y.boundary := by
  intro P m R Y C hY hcone
  have hd : ∀ (k : ℕ) (φ χ : EuclideanForm (Eucl P) k),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ →
      (∀ (x : Eucl P) (v : Fin k → Eucl P),
        χ x v = ∫ t in (0 : ℝ)..1, t ^ k * extDeriv φ (t • x) (Fin.cons x v)) →
      extDeriv χ = extDeriv φ := by
    intro k
    cases k with
    | zero =>
      intro φ χ hφ _ hχ
      have hχφ : χ = fun x => φ x - φ 0 :=
        funext (radial_homotopy.2 P φ χ hφ hχ)
      subst hχφ
      funext x
      rw [extDeriv, extDeriv, fderiv_sub_const]
    | succ k =>
      intro φ χ hφ hχs hχ
      obtain ⟨ψ, hψ, -, hψd, -⟩ := radial_operator P k k φ hφ
      have hφχ : φ = χ + extDeriv ψ := funext fun x =>
        (radial_homotopy.1 P k φ ψ χ hφ hψd hχ x).symm
      have hdψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (extDeriv ψ) := by
        change ContDiff ℝ _ (fun x => ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ ψ x))
        simpa only [← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, Function.comp_def]
          using (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Eucl P) ℝ).contDiff.comp
            (hψ.fderiv_right (by simp))
      funext x
      rw [hφχ, extDeriv_add (hχs.differentiable (by simp)).differentiableAt
        (hdψ.differentiable (by simp)).differentiableAt, extDeriv_extDeriv hψ (by simp),
        Pi.zero_apply, add_zero]
  have hR₀ : 0 ≤ max R 0 := le_max_right R 0
  let ζ : ContDiffBump (0 : Eucl P) := ⟨max R 0 + 1, max R 0 + 2, by linarith, by linarith⟩
  have hζ : ∀ x ∈ ball (0 : Eucl P) (max R 0 + 1), ζ x = 1 := fun x hx =>
    ζ.one_of_mem_closedBall (ball_subset_closedBall hx)
  have hYB : Y.support ⊆ ball (0 : Eucl P) (max R 0 + 1) :=
    hY.trans (closedBall_subset_ball (by linarith [le_max_left R 0]))
  refine CurrentOn.ext fun φ => ?_
  rw [CurrentOn.boundary_apply, CurrentOn.boundary_apply]
  have hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ : EuclideanForm (Eucl P) m) := φ.property.1.1
  have hdφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (extDeriv (φ : EuclideanForm (Eucl P) m)) :=
    (extDerivTestOn univ m φ).property.1.1
  obtain ⟨χ, hχs, hχ, -, -⟩ := radial_operator P m m _ hdφ
  let ζχ : TestFormOn (univ : Set (Eucl P)) m :=
    ⟨fun x => ζ x • χ x, ⟨⟨ζ.contDiff.smul hχs, ζ.hasCompactSupport.smul_right⟩, subset_univ _⟩⟩
  have hC : C (extDerivTestOn univ m φ) = Y.boundary ζχ := by
    refine hcone _ _ ⟨ball 0 (max R 0 + 1), isOpen_ball,
      (Currents.support_boundary_subset P m univ Y).trans hYB, ?_⟩
    intro x hx v
    change (ζ x • χ x) v = _
    rw [ContinuousAlternatingMap.smul_apply, hζ x hx, one_smul, hχ x v]
    rfl
  rw [hC, CurrentOn.boundary_apply]
  have hdχ := hd m _ χ hφ hχs hχ
  have hloc : ∀ x ∈ ball (0 : Eucl P) (max R 0 + 1),
      extDeriv (ζχ : EuclideanForm (Eucl P) m) x =
        extDeriv (φ : EuclideanForm (Eucl P) m) x := by
    intro x hx
    rw [← hdχ]
    apply Filter.EventuallyEq.extDeriv_eq
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    change ζ y • χ y = χ y
    rw [hζ y hy, one_smul]
  have hsupp : tsupport ((extDerivTestOn univ m ζχ - extDerivTestOn univ m φ :
      TestFormOn (univ : Set (Eucl P)) (m + 1)) : EuclideanForm (Eucl P) (m + 1)) ⊆
      (ball (0 : Eucl P) (max R 0 + 1))ᶜ := by
    refine closure_minimal ?_ isOpen_ball.isClosed_compl
    intro x hx hxB
    apply hx
    change extDeriv (ζχ : EuclideanForm (Eucl P) m) x -
      extDeriv (φ : EuclideanForm (Eucl P) m) x = 0
    rw [hloc x hxB, sub_self]
  have h0 := apply_eq_zero_of_disjoint_support P (m + 1) univ Y _
    (Set.disjoint_of_subset_left hsupp hYB.disjoint_compl_left)
  rw [map_sub Y.toAlgebraicCurrent] at h0
  exact sub_eq_zero.1 h0

private theorem slice_integral_eq_zero :
    ∀ (P m : ℕ) (R : ℝ) (X : CurrentOn (univ : Set (Eucl P)) m)
      (η : TestFormOn (univ : Set (Eucl (P + 1))) (m + 1))
      (φ : ℝ → TestFormOn (univ : Set (Eucl P)) m),
      X.support ⊆ closedBall 0 R →
      Disjoint (tsupport (η : EuclideanForm (Eucl (P + 1)) (m + 1)))
        ((fun p : ℝ × Eucl P => (EuclideanSpace.equiv (Fin (P + 1)) ℝ).symm
          (Fin.cons p.1 (EuclideanSpace.equiv (Fin P) ℝ p.2))) ''
          (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : Eucl P) R)) →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : Eucl P) (v : Fin m → Eucl P),
        (φ s : EuclideanForm (Eucl P) m) x v =
          (η : EuclideanForm (Eucl (P + 1)) (m + 1))
            ((EuclideanSpace.equiv (Fin (P + 1)) ℝ).symm
              (Fin.cons s (EuclideanSpace.equiv (Fin P) ℝ x)))
            (Fin.cons (EuclideanSpace.single 0 1) fun i =>
              (EuclideanSpace.equiv (Fin (P + 1)) ℝ).symm
                (Fin.cons 0 (EuclideanSpace.equiv (Fin P) ℝ (v i))))) →
      ∫ s in (0 : ℝ)..1, X (φ s) = 0 := by
  intro P m R X η φ hX hdisj hφ
  have hzero : ∀ s ∈ Icc (0 : ℝ) 1, X (φ s) = 0 := by
    intro s hs
    have hΦ : Continuous fun x : Eucl P => (EuclideanSpace.equiv (Fin (P + 1)) ℝ).symm
        (Fin.cons s (EuclideanSpace.equiv (Fin P) ℝ x)) :=
      (EuclideanSpace.equiv (Fin (P + 1)) ℝ).symm.continuous.comp
        (continuous_const.finCons (EuclideanSpace.equiv (Fin P) ℝ).continuous)
    have hC := (isClosed_tsupport (η : EuclideanForm (Eucl (P + 1)) (m + 1))).preimage hΦ
    have hsupp : tsupport (φ s : EuclideanForm (Eucl P) m) ⊆
        (fun x : Eucl P => (EuclideanSpace.equiv (Fin (P + 1)) ℝ).symm
          (Fin.cons s (EuclideanSpace.equiv (Fin P) ℝ x))) ⁻¹'
          tsupport (η : EuclideanForm (Eucl (P + 1)) (m + 1)) := by
      refine closure_minimal ?_ hC
      intro x hx
      by_contra hxC
      have hxC' : (EuclideanSpace.equiv (Fin (P + 1)) ℝ).symm
          (Fin.cons s (EuclideanSpace.equiv (Fin P) ℝ x)) ∉
          tsupport (η : EuclideanForm (Eucl (P + 1)) (m + 1)) := hxC
      refine Function.mem_support.1 hx ?_
      ext v
      rw [hφ s hs x v, image_eq_zero_of_notMem_tsupport hxC']
      rfl
    refine apply_eq_zero_of_disjoint_support P m univ X (φ s) ?_
    rw [Set.disjoint_left]
    intro x hx hxX
    exact Set.disjoint_left.1 hdisj (Set.mem_preimage.1 (hsupp hx))
      ⟨(s, x), Set.mk_mem_prod hs (hX hxX), rfl⟩
  have hcongr : EqOn (fun s => X (φ s)) (fun _ => (0 : ℝ)) (uIcc 0 1) := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    exact hzero s hs
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]

private theorem product_support : ∀ (P m : ℕ) (R : ℝ) (X : CurrentOn (univ : Set (Eucl P)) m) (Z : CurrentOn (univ : Set (Eucl (P + 1))) (m + 1)), X.support ⊆ closedBall 0 R → (∀ (η : TestFormOn (univ : Set (Eucl (P + 1))) (m + 1)) (φ : ℝ → TestFormOn (univ : Set (Eucl P)) m), (∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : Eucl P) (v : Fin m → Eucl P), (φ s : EuclideanForm (Eucl P) m) x v = (η : EuclideanForm (Eucl (P + 1)) (m + 1)) ((EuclideanSpace.equiv (Fin (P + 1)) ℝ).symm (Fin.cons s (EuclideanSpace.equiv (Fin P) ℝ x))) (Fin.cons (EuclideanSpace.single 0 1) fun i => (EuclideanSpace.equiv (Fin (P + 1)) ℝ).symm (Fin.cons 0 (EuclideanSpace.equiv (Fin P) ℝ (v i))))) → Z η = ∫ s in (0 : ℝ)..1, X (φ s)) → IsCompact ((fun p : ℝ × Eucl P => (EuclideanSpace.equiv (Fin (P + 1)) ℝ).symm (Fin.cons p.1 (EuclideanSpace.equiv (Fin P) ℝ p.2))) '' (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : Eucl P) R)) ∧ Z.support ⊆ ((fun p : ℝ × Eucl P => (EuclideanSpace.equiv (Fin (P + 1)) ℝ).symm (Fin.cons p.1 (EuclideanSpace.equiv (Fin P) ℝ p.2))) '' (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : Eucl P) R)) := by
  intro P m R X Z hX hProd
  have hΦ : Continuous fun p : ℝ × Eucl P => (EuclideanSpace.equiv (Fin (P + 1)) ℝ).symm
      (Fin.cons p.1 (EuclideanSpace.equiv (Fin P) ℝ p.2)) := by
    fun_prop
  have hL := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_closedBall (0 : Eucl P) R)).image hΦ
  refine ⟨hL, support_subset_of_eq_zero (P + 1) (m + 1) univ _ Z isOpen_univ
    hL.isClosed fun η hη => ?_⟩
  obtain ⟨φ, -, hφ⟩ := slice_testForm P m η
  exact (hProd η φ fun s _ x v => hφ s x v).trans
    (slice_integral_eq_zero P m R X η φ hX hη fun s _ x v => hφ s x v)

private theorem cutoff_pullback_testForm :
    ∀ (P Q k : ℕ) (f : Eucl P → Eucl Q) (χ : Eucl P → ℝ) (ω : EuclideanForm (Eucl Q) k),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ →
      HasCompactSupport χ → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ω →
      ∃ η : TestFormOn (univ : Set (Eucl P)) k, ∀ y, (η : EuclideanForm (Eucl P) k) y =
        χ y • (ω (f y)).compContinuousLinearMap (fderiv ℝ f y) := by
  intro P Q k f χ ω hf hχ hχc hω
  have hDf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ f) := hf.fderiv_right le_rfl
  have hpull : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (ContinuousAlternatingMap.compContinuousLinearMapCLM :
        (Eucl P →L[ℝ] Eucl Q) → Covector (Eucl Q) k →L[ℝ] Covector (Eucl P) k) :=
    (ContinuousAlternatingMap.compContinuousLinearMapCLM_contDiff_of_space_real
        (F₁ := Eucl P) (F₁' := Eucl Q) (F₂ := ℝ) (ι := Fin k)).of_le (by simp)
  have hp : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun y => (ω (f y)).compContinuousLinearMap (fderiv ℝ f y)) :=
    (hpull.comp hDf).clm_apply (hω.comp hf)
  exact ⟨⟨fun y => χ y • (ω (f y)).compContinuousLinearMap (fderiv ℝ f y),
    ⟨hχ.smul hp, hχc.smul_right⟩, subset_univ _⟩, fun y => rfl⟩

private theorem cone_map :
    ∀ (P m : ℕ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : Eucl (P + 1) =>
      y 0 • (EuclideanSpace.equiv (Fin P) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (P + 1)) ℝ y))) ∧
    ∀ (s : ℝ) (x : Eucl P), (fun y : Eucl (P + 1) =>
      y 0 • (EuclideanSpace.equiv (Fin P) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (P + 1)) ℝ y)))
      ((EuclideanSpace.equiv (Fin (P + 1)) ℝ).symm (Fin.cons s (EuclideanSpace.equiv (Fin P) ℝ x))) =
      s • x ∧
    ∀ (α : Covector (Eucl P) (m + 1)) (v : Fin m → Eucl P),
      (α.compContinuousLinearMap (fderiv ℝ (fun y : Eucl (P + 1) =>
        y 0 • (EuclideanSpace.equiv (Fin P) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (P + 1)) ℝ y)))
        ((EuclideanSpace.equiv (Fin (P + 1)) ℝ).symm (Fin.cons s (EuclideanSpace.equiv (Fin P) ℝ x)))))
        (Fin.cons (EuclideanSpace.single 0 1) fun i =>
          (EuclideanSpace.equiv (Fin (P + 1)) ℝ).symm (Fin.cons 0 (EuclideanSpace.equiv (Fin P) ℝ (v i)))) =
      s ^ m * α (Fin.cons x v) := by
  intro P m
  let p₀ : Eucl (P + 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let π : Eucl (P + 1) →L[ℝ] Eucl P :=
    (EuclideanSpace.equiv (Fin P) ℝ).symm.toContinuousLinearMap ∘L
      (ContinuousLinearMap.pi fun j : Fin P => ContinuousLinearMap.proj j.succ) ∘L
      (EuclideanSpace.equiv (Fin (P + 1)) ℝ).toContinuousLinearMap
  have hh : (fun y : Eucl (P + 1) => y 0 • (EuclideanSpace.equiv (Fin P) ℝ).symm
      (Fin.tail (EuclideanSpace.equiv (Fin (P + 1)) ℝ y))) = fun y => p₀ y • π y := rfl
  have hp₀Φ : ∀ (t : ℝ) (z : Eucl P), p₀ ((EuclideanSpace.equiv (Fin (P + 1)) ℝ).symm
      (Fin.cons t (EuclideanSpace.equiv (Fin P) ℝ z))) = t := fun t z => rfl
  have hπΦ : ∀ (t : ℝ) (z : Eucl P), π ((EuclideanSpace.equiv (Fin (P + 1)) ℝ).symm
      (Fin.cons t (EuclideanSpace.equiv (Fin P) ℝ z))) = z := fun t z => rfl
  refine ⟨?_, fun s x => ⟨?_, fun α v => ?_⟩⟩
  · rw [hh]
    exact p₀.contDiff.smul π.contDiff
  · rw [hh]
    change p₀ _ • π _ = s • x
    rw [hp₀Φ, hπΦ]
  · have hD : fderiv ℝ (fun y : Eucl (P + 1) => y 0 • (EuclideanSpace.equiv (Fin P) ℝ).symm
        (Fin.tail (EuclideanSpace.equiv (Fin (P + 1)) ℝ y)))
        ((EuclideanSpace.equiv (Fin (P + 1)) ℝ).symm
          (Fin.cons s (EuclideanSpace.equiv (Fin P) ℝ x))) = s • π + p₀.smulRight x := by
      have hd := (p₀.hasFDerivAt (x := (EuclideanSpace.equiv (Fin (P + 1)) ℝ).symm
        (Fin.cons s (EuclideanSpace.equiv (Fin P) ℝ x)))).smul π.hasFDerivAt
      rw [hp₀Φ, hπΦ] at hd
      rw [hh]
      exact hd.fderiv
    have he₀ : (s • π + p₀.smulRight x) (EuclideanSpace.single 0 1) = x := by
      have h1 : p₀ (EuclideanSpace.single 0 1) = 1 := by simp [p₀]
      have h2 : π (EuclideanSpace.single 0 1) = 0 := by
        ext j
        simp [π, Fin.succ_ne_zero]
      rw [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, h1, h2, smul_zero,
        one_smul, zero_add]
    have hι : ∀ w : Eucl P, (s • π + p₀.smulRight x) ((EuclideanSpace.equiv (Fin (P + 1)) ℝ).symm
        (Fin.cons 0 (EuclideanSpace.equiv (Fin P) ℝ w))) = s • w := by
      intro w
      rw [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hp₀Φ, hπΦ, zero_smul,
        add_zero]
    rw [hD, ContinuousAlternatingMap.compContinuousLinearMap_apply, Fin.comp_cons, he₀]
    have hcomp : (⇑(s • π + p₀.smulRight x) ∘ fun i => (EuclideanSpace.equiv (Fin (P + 1)) ℝ).symm
        (Fin.cons 0 (EuclideanSpace.equiv (Fin P) ℝ (v i)))) = fun i => s • v i :=
      funext fun i => hι (v i)
    rw [hcomp]
    have key : (Fin.cons x (fun i => s • v i) : Fin (m + 1) → Eucl P) =
        fun j => (Fin.cons (1 : ℝ) (fun _ : Fin m => s) : Fin (m + 1) → ℝ) j •
          (Fin.cons x v : Fin (m + 1) → Eucl P) j := by
      funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp only [Fin.cons_zero, one_smul]
      · simp only [Fin.cons_succ]
    rw [key, ContinuousAlternatingMap.map_smul_univ, Fin.prod_univ_succ, smul_eq_mul]
    simp only [Fin.cons_zero, Fin.cons_succ, one_mul, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]

private theorem product_cutoff :
    ∀ (P : ℕ) (ϑ : ℝ → ℝ) (ζ : Eucl P → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ϑ →
      HasCompactSupport ϑ → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ζ → HasCompactSupport ζ →
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : Eucl (P + 1) => ϑ (y 0) *
        ζ ((EuclideanSpace.equiv (Fin P) ℝ).symm
          (Fin.tail (EuclideanSpace.equiv (Fin (P + 1)) ℝ y)))) ∧
      HasCompactSupport (fun y : Eucl (P + 1) => ϑ (y 0) *
        ζ ((EuclideanSpace.equiv (Fin P) ℝ).symm
          (Fin.tail (EuclideanSpace.equiv (Fin (P + 1)) ℝ y)))) := by
  intro P ϑ ζ hϑ hϑc hζ hζc
  let π : Eucl (P + 1) → Eucl P := fun y =>
    (EuclideanSpace.equiv (Fin P) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (P + 1)) ℝ y))
  have hπ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) π :=
    (EuclideanSpace.equiv (Fin P) ℝ).symm.contDiff.comp
      ((contDiff_pi.2 fun j : Fin P => contDiff_apply ℝ ℝ j.succ).comp
        (EuclideanSpace.equiv (Fin (P + 1)) ℝ).contDiff)
  refine ⟨(hϑ.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (P + 1))).contDiff).mul
    (hζ.comp hπ), ?_⟩
  have hnorm : ∀ y : Eucl (P + 1), ‖y‖ ≤ |y 0| + ‖π y‖ := by
    intro y
    have h1 : ‖y‖ ^ 2 = y 0 ^ 2 + ‖π y‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
      rfl
    have h2 : ‖y‖ ^ 2 ≤ (|y 0| + ‖π y‖) ^ 2 := by
      rw [h1, add_sq, sq_abs]
      nlinarith [abs_nonneg (y 0), norm_nonneg (π y)]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2
  obtain ⟨a, ha⟩ := hϑc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨b, hb⟩ := hζc.isCompact.isBounded.subset_closedBall 0
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Eucl (P + 1)) (a + b)) ?_
  intro y hy
  by_contra hne
  have h0 : y 0 ∈ closedBall (0 : ℝ) a := ha (subset_tsupport _ (left_ne_zero_of_mul hne))
  have hπy : π y ∈ closedBall (0 : Eucl P) b := hb (subset_tsupport _ (right_ne_zero_of_mul hne))
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at h0
  rw [mem_closedBall_zero_iff] at hπy
  exact hy (mem_closedBall_zero_iff.2 ((hnorm y).trans (add_le_add h0 hπy)))

private theorem measure_inter_compact_lt_top : ∀ (P n : ℕ) (U M : Set (Eucl P)) (θ : Eucl P → ℝ) (ξ : Eucl P → NVector (Eucl P) n) (K : Set (Eucl P)), IsRectifiableTriple U n M θ ξ → (∀ x ∈ M, ∃ k : ℕ, θ x = k) → IsCompact K → K ⊆ U → (μHE[n] : Measure (Eucl P)) (M ∩ K) < ∞ := by
  intro P n U M θ ξ K hT hint hK hKU
  have h1 : ∀ x ∈ M, 1 ≤ θ x := by
    intro x hx
    obtain ⟨k, hk⟩ := hint x hx
    have hpos := hT.pos x hx
    rw [hk] at hpos ⊢
    have hk0 : k ≠ 0 := by rintro rfl; simp at hpos
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
  have hθ : IntegrableOn θ (M ∩ K) (μHE[n] : Measure (Eucl P)) := hT.integrableOn K hK hKU
  have hnm : NullMeasurableSet (M ∩ K) (μHE[n] : Measure (Eucl P)) :=
    hT.nullMeasurableSet.inter hK.isClosed.measurableSet.nullMeasurableSet
  have hae : ∀ᵐ x ∂((μHE[n] : Measure (Eucl P)).restrict (M ∩ K)), (1 : ℝ≥0∞) ≤ ‖θ x‖ₑ := by
    filter_upwards [ae_restrict_mem₀ hnm] with x hx
    have h := h1 x hx.1
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (by linarith)]
    exact ENNReal.one_le_ofReal.mpr h
  calc (μHE[n] : Measure (Eucl P)) (M ∩ K)
        = ∫⁻ _ in M ∩ K, (1 : ℝ≥0∞) ∂(μHE[n] : Measure (Eucl P)) := (setLIntegral_one _).symm
    _ ≤ ∫⁻ x in M ∩ K, ‖θ x‖ₑ ∂(μHE[n] : Measure (Eucl P)) := lintegral_mono_ae hae
    _ < ∞ := hθ.hasFiniteIntegral

private theorem param_fubini : ∀ (P m : ℕ) (μ : Measure (Eucl P)) (θ : Eucl P → ℝ) (ξ : Eucl P → NVector (Eucl P) m) (Φ : ℝ → Eucl P → Covector (Eucl P) m) (Ψ : Eucl P → Covector (Eucl P) m) (B : ℝ), SFinite μ → Integrable θ μ → AEStronglyMeasurable ξ μ → (∀ᵐ x ∂μ, ∀ α : Covector (Eucl P) m, |ξ x α| ≤ ‖α‖) → Continuous (fun p : ℝ × Eucl P => Φ p.1 p.2) → (∀ s ∈ Icc (0 : ℝ) 1, ∀ x, ‖Φ s x‖ ≤ B) → (∀ (x : Eucl P) (v : Fin m → Eucl P), Ψ x v = ∫ s in (0 : ℝ)..1, Φ s x v) → ∫ s in (0 : ℝ)..1, ∫ x, θ x * ξ x (Φ s x) ∂μ = ∫ x, θ x * ξ x (Ψ x) ∂μ := by
  intro P m μ θ ξ Φ Ψ B hμ hθ hξ hbd hΦ hB hΨ
  set ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1) with hν
  have : IsFiniteMeasure ν := ⟨by simp [hν]⟩
  set F : ℝ → Eucl P → ℝ := fun s x => θ x * ξ x (Φ s x) with hF
  have hmeas : AEStronglyMeasurable (Function.uncurry F) (ν.prod μ) := by
    have h1 : AEStronglyMeasurable (fun p : ℝ × Eucl P => θ p.2) (ν.prod μ) :=
      hθ.aestronglyMeasurable.comp_snd
    have h2 : AEStronglyMeasurable (fun p : ℝ × Eucl P => ξ p.2) (ν.prod μ) := hξ.comp_snd
    have h3 : AEStronglyMeasurable (fun p : ℝ × Eucl P => Φ p.1 p.2) (ν.prod μ) :=
      hΦ.aestronglyMeasurable
    exact h1.mul ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable₂ h2 h3)
  have hbound : ∀ᵐ p ∂(ν.prod μ), ‖Function.uncurry F p‖ ≤ B * ‖θ p.2‖ := by
    have hs : ∀ᵐ p ∂(ν.prod μ), p.1 ∈ Ioc (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    have hx : ∀ᵐ p ∂(ν.prod μ), ∀ α : Covector (Eucl P) m, |ξ p.2 α| ≤ ‖α‖ :=
      Measure.quasiMeasurePreserving_snd.ae hbd
    filter_upwards [hs, hx] with p hp1 hp2
    simp only [Function.uncurry, hF, norm_mul, Real.norm_eq_abs]
    calc |θ p.2| * |ξ p.2 (Φ p.1 p.2)| ≤ |θ p.2| * B := by
          gcongr
          exact (hp2 _).trans (hB p.1 (Ioc_subset_Icc_self hp1) p.2)
      _ = B * |θ p.2| := mul_comm _ _
  have hG : Integrable (fun p : ℝ × Eucl P => B * ‖θ p.2‖) (ν.prod μ) :=
    (integrable_const B).mul_prod hθ.norm
  have hint : Integrable (Function.uncurry F) (ν.prod μ) := hG.mono' hmeas hbound
  rw [intervalIntegral.integral_of_le zero_le_one]
  change ∫ s, ∫ x, F s x ∂μ ∂ν = _
  rw [integral_integral_swap hint]
  congr 1
  funext x
  change ∫ s in Ioc (0 : ℝ) 1, θ x * ξ x (Φ s x) = _
  rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul]
  congr 1
  have hfi : IntervalIntegrable (fun s : ℝ => Φ s x) volume 0 1 :=
    (hΦ.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 1
  have hI : ∫ s in (0 : ℝ)..1, Φ s x = Ψ x := by
    ext v
    rw [hΨ x v]
    exact ((ContinuousAlternatingMap.apply ℝ (Eucl P) ℝ v).intervalIntegral_comp_comm hfi).symm
  rw [(ξ x).intervalIntegral_comp_comm hfi, hI]

private theorem integral_exchange : ∀ (P m : ℕ) (X : CurrentOn (univ : Set (Eucl P)) m) (K : Set (Eucl P)) (φ : ℝ → TestFormOn (univ : Set (Eucl P)) m) (ψ : TestFormOn (univ : Set (Eucl P)) m), IsIntegerMultiplicity X → IsCompact K → Continuous (fun p : ℝ × Eucl P => (φ p.1 : EuclideanForm (Eucl P) m) p.2) → (∀ s ∈ Icc (0 : ℝ) 1, tsupport (φ s : EuclideanForm (Eucl P) m) ⊆ K) → (∀ (x : Eucl P) (v : Fin m → Eucl P), (ψ : EuclideanForm (Eucl P) m) x v = ∫ s in (0 : ℝ)..1, (φ s : EuclideanForm (Eucl P) m) x v) → ∫ s in (0 : ℝ)..1, X (φ s) = X ψ := by
  intro P m X K φ ψ hX hK hφc hsupp hψ
  obtain ⟨M, θ, ξ, hT, hint, hXτ⟩ := hX
  have hfin : (μHE[m] : Measure (Eucl P)) (M ∩ K) < ∞ :=
    measure_inter_compact_lt_top P m univ M θ ξ K hT hint hK
      (subset_univ K)
  have : IsFiniteMeasure ((μHE[m] : Measure (Eucl P)).restrict (M ∩ K)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have hθ : Integrable θ ((μHE[m] : Measure (Eucl P)).restrict (M ∩ K)) :=
    hT.integrableOn K hK (subset_univ K)
  have hξ : AEStronglyMeasurable ξ ((μHE[m] : Measure (Eucl P)).restrict (M ∩ K)) :=
    hT.aestronglyMeasurable.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  have hbd : ∀ᵐ x ∂((μHE[m] : Measure (Eucl P)).restrict (M ∩ K)),
      ∀ α : Covector (Eucl P) m, |ξ x α| ≤ ‖α‖ := by
    have h : ∀ᵐ x ∂((μHE[m] : Measure (Eucl P)).restrict M),
        ∀ α : Covector (Eucl P) m, |ξ x α| ≤ ‖α‖ :=
      hT.orients.mono fun x ⟨τ, hτ, _, hξx⟩ => abs_apply_le_norm P m τ (ξ x) hτ hξx
    exact ae_restrict_of_ae_restrict_of_subset inter_subset_left h
  have hφ0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∉ K, (φ s : EuclideanForm (Eucl P) m) x = 0 :=
    fun s hs x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hsupp s hs h)
  have hψ0 : ∀ x ∉ K, (ψ : EuclideanForm (Eucl P) m) x = 0 := by
    intro x hx
    ext v
    rw [hψ x v]
    have h : ∫ s in (0 : ℝ)..1, (φ s : EuclideanForm (Eucl P) m) x v
        = ∫ s in (0 : ℝ)..1, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le zero_le_one] at hs
      simp [hφ0 s hs x hx]
    rw [h]
    simp
  obtain ⟨B, hBd⟩ : ∃ B : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x,
      ‖(φ s : EuclideanForm (Eucl P) m) x‖ ≤ B := by
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hφc.continuousOn
    refine ⟨max C 0, fun s hs x => ?_⟩
    by_cases hx : x ∈ K
    · exact (hC (s, x) ⟨hs, hx⟩).trans (le_max_left _ _)
    · rw [hφ0 s hs x hx, norm_zero]
      exact le_max_right _ _
  have hXK : ∀ ω : TestFormOn (univ : Set (Eucl P)) m,
      (∀ x ∉ K, (ω : EuclideanForm (Eucl P) m) x = 0) →
      X ω = ∫ x, θ x * ξ x ((ω : EuclideanForm (Eucl P) m) x)
        ∂((μHE[m] : Measure (Eucl P)).restrict (M ∩ K)) := by
    intro ω hω
    rw [hXτ ω, rectifiableCurrentIntegral, ← setIntegral_indicator hK.isClosed.measurableSet]
    congr 1
    funext x
    by_cases hx : x ∈ K
    · simp [hx]
    · simp [hx, hω x hx]
  have hmain := param_fubini P m
    ((μHE[m] : Measure (Eucl P)).restrict (M ∩ K)) θ ξ
    (fun s => (φ s : EuclideanForm (Eucl P) m)) ψ B inferInstance hθ hξ hbd hφc hBd hψ
  rw [hXK ψ hψ0, ← hmain]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le zero_le_one] at hs
  exact hXK (φ s) (hφ0 s hs)

private theorem cone_isIntegerMultiplicity :
    ∀ (P m : ℕ),
      (∀ (Z : CurrentOn (univ : Set (Eucl (P + 1))) (m + 1)) (f : Eucl (P + 1) → Eucl P),
        IsIntegerMultiplicity Z → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f →
        (∀ K : Set (Eucl P), IsCompact K → IsCompact (f ⁻¹' K ∩ Z.support)) →
        ∃ S : CurrentOn (univ : Set (Eucl P)) (m + 1), IsIntegerMultiplicity S ∧
          ∀ (ω : TestFormOn (univ : Set (Eucl P)) (m + 1))
            (η : TestFormOn (univ : Set (Eucl (P + 1))) (m + 1)),
            (∃ N : Set (Eucl (P + 1)), IsOpen N ∧ Z.support ⊆ N ∧ ∀ y ∈ N,
              (η : EuclideanForm (Eucl (P + 1)) (m + 1)) y =
                ((ω : EuclideanForm (Eucl P) (m + 1)) (f y)).compContinuousLinearMap
                  (fderiv ℝ f y)) →
            S ω = Z η) →
      ∀ (R : ℝ) (X : CurrentOn (univ : Set (Eucl P)) m)
        (C : CurrentOn (univ : Set (Eucl P)) (m + 1)),
        IsIntegerMultiplicity X → X.support ⊆ closedBall 0 R →
        (∀ (ω : TestFormOn (univ : Set (Eucl P)) (m + 1)) (ψ : TestFormOn (univ : Set (Eucl P)) m),
          (∃ N : Set (Eucl P), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N, ∀ v : Fin m → Eucl P,
            (ψ : EuclideanForm (Eucl P) m) x v =
              ∫ t in (0 : ℝ)..1,
                t ^ m * (ω : EuclideanForm (Eucl P) (m + 1)) (t • x) (Fin.cons x v)) →
          C ω = X ψ) →
        IsIntegerMultiplicity C := by
  intro P m hpush R X C hX hXR hcone
  obtain ⟨Z, hZ, hZη⟩ := Currents.interval_product_integer_multiplicity P m X hX
  obtain ⟨hLc, hZL⟩ := product_support P m R X Z hXR hZη
  obtain ⟨hh, hhΦ⟩ := cone_map P m
  have hZc : IsClosed Z.support := isClosed_univ.sdiff Z.isOpen_zeroRegion
  obtain ⟨S, ⟨M, θ, ξ, hMθξ, hθ, hSτ⟩, hSZ⟩ := hpush Z _ hZ hh fun K hK =>
    hLc.of_isClosed_subset ((hK.isClosed.preimage hh.continuous).inter hZc)
      (inter_subset_right.trans hZL)
  refine ⟨M, θ, ξ, hMθξ, hθ, fun ω => ?_⟩
  rw [← hSτ ω]
  obtain ⟨r, hr0, hRr⟩ : ∃ r : ℝ, 0 < r ∧ R < r :=
    ⟨max R 0 + 1, by linarith [le_max_right R 0], by linarith [le_max_left R 0]⟩
  obtain ⟨ϑ, hϑs, hϑc, hϑ1⟩ : ∃ ϑ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ϑ ∧
      HasCompactSupport ϑ ∧ ∀ s ∈ Icc (-1 : ℝ) 2, ϑ s = 1 := by
    let b : ContDiffBump (1 / 2 : ℝ) := ⟨3 / 2, 2, by norm_num, by norm_num⟩
    refine ⟨b, b.contDiff, b.hasCompactSupport, fun s hs => b.one_of_mem_closedBall ?_⟩
    change dist s (1 / 2) ≤ 3 / 2
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hs.1, hs.2]
  obtain ⟨ζ, hζs, hζc, hζ1⟩ : ∃ ζ : Eucl P → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ζ ∧
      HasCompactSupport ζ ∧ ∀ x ∈ closedBall (0 : Eucl P) r, ζ x = 1 := by
    let b : ContDiffBump (0 : Eucl P) := ⟨r, r + 1, hr0, by linarith⟩
    exact ⟨b, b.contDiff, b.hasCompactSupport, fun x hx => b.one_of_mem_closedBall hx⟩
  have hωs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ω : EuclideanForm (Eucl P) (m + 1)) :=
    ω.property.1.1
  obtain ⟨hχs, hχc⟩ := product_cutoff P ϑ ζ hϑs hϑc hζs hζc
  obtain ⟨η, hη⟩ :=
    cutoff_pullback_testForm (P + 1) P (m + 1) _ _ _ hh hχs hχc hωs
  have hSη : S ω = Z η := by
    refine hSZ ω η ⟨(fun y : Eucl (P + 1) => y 0) ⁻¹' Ioo (-1) 2 ∩
      (fun y : Eucl (P + 1) => (EuclideanSpace.equiv (Fin P) ℝ).symm
        (Fin.tail (EuclideanSpace.equiv (Fin (P + 1)) ℝ y))) ⁻¹' ball 0 r,
      (isOpen_Ioo.preimage (by fun_prop)).inter (isOpen_ball.preimage (by fun_prop)), ?_, ?_⟩
    · intro _ hy
      obtain ⟨⟨s, x⟩, ⟨hs, hx⟩, rfl⟩ := hZL hy
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · change -1 < s
        linarith [hs.1]
      · change s < 2
        linarith [hs.2]
      · change x ∈ ball (0 : Eucl P) r
        exact mem_ball.2 ((mem_closedBall.1 hx).trans_lt hRr)
    · intro y hy
      have hy0 : y 0 ∈ Icc (-1 : ℝ) 2 := ⟨hy.1.1.le, hy.1.2.le⟩
      have hyπ : (EuclideanSpace.equiv (Fin P) ℝ).symm
          (Fin.tail (EuclideanSpace.equiv (Fin (P + 1)) ℝ y)) ∈ closedBall (0 : Eucl P) r :=
        ball_subset_closedBall hy.2
      rw [hη y, hϑ1 _ hy0, hζ1 _ hyπ, one_mul, one_smul]
  obtain ⟨φ, hφc, hφ⟩ := slice_testForm P m η
  have hZφ : Z η = ∫ s in (0 : ℝ)..1, X (φ s) := hZη η φ fun s _ x v => hφ s x v
  have hφv : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : Eucl P) (v : Fin m → Eucl P),
      (φ s : EuclideanForm (Eucl P) m) x v =
        ζ x * (s ^ m * (ω : EuclideanForm (Eucl P) (m + 1)) (s • x) (Fin.cons x v)) := by
    intro s hs x v
    have hΦ0 : ((EuclideanSpace.equiv (Fin (P + 1)) ℝ).symm
        (Fin.cons s (EuclideanSpace.equiv (Fin P) ℝ x)) : Eucl (P + 1)) 0 = s := rfl
    have hπΦ : (EuclideanSpace.equiv (Fin P) ℝ).symm
        (Fin.tail (EuclideanSpace.equiv (Fin (P + 1)) ℝ ((EuclideanSpace.equiv (Fin (P + 1)) ℝ).symm
          (Fin.cons s (EuclideanSpace.equiv (Fin P) ℝ x))))) = x := rfl
    rw [hφ, hη, ContinuousAlternatingMap.smul_apply, smul_eq_mul, (hhΦ s x).2, hΦ0, hπΦ,
      hϑ1 s ⟨by linarith [hs.1], by linarith [hs.2]⟩, one_mul]
  obtain ⟨ψω, hψωs, hψω, -⟩ :=
    radial_operator P m m (ω : EuclideanForm (Eucl P) (m + 1)) hωs
  obtain ⟨ψ, hψ⟩ : ∃ ψ : TestFormOn (univ : Set (Eucl P)) m,
      ∀ x, (ψ : EuclideanForm (Eucl P) m) x = ζ x • ψω x :=
    ⟨⟨fun x => ζ x • ψω x, ⟨⟨hζs.smul hψωs, hζc.smul_right⟩, subset_univ _⟩⟩, fun _ => rfl⟩
  have hCψ : C ω = X ψ := by
    refine hcone ω ψ ⟨ball 0 r, isOpen_ball,
      fun x hx => mem_ball.2 ((mem_closedBall.1 (hXR hx)).trans_lt hRr), fun x hx v => ?_⟩
    rw [hψ, ContinuousAlternatingMap.smul_apply, smul_eq_mul, hζ1 x (ball_subset_closedBall hx),
      one_mul, hψω]
  have hXψ : ∫ s in (0 : ℝ)..1, X (φ s) = X ψ := by
    refine integral_exchange P m X (tsupport ζ) φ ψ hX hζc hφc
      (fun s hs => closure_mono fun x hx => ?_) fun x v => ?_
    · rw [Function.mem_support] at hx ⊢
      contrapose! hx
      ext v
      rw [hφv s hs x v, hx, zero_mul, ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
    · rw [hψ, ContinuousAlternatingMap.smul_apply, smul_eq_mul, hψω,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hs
      exact (hφv s hs x v).symm
  rw [hSη, hZφ, hXψ, hCψ]

theorem cycle_reduction : ∀ (P m : ℕ), (∀ (Yj : ℕ → CurrentOn (univ : Set (Eucl P)) (m + 1)) (Y : CurrentOn (univ : Set (Eucl P)) (m + 1)), (∀ j, IsIntegerMultiplicity (Yj j).boundary) → (⨆ j, (Yj j).boundary.mass) < ∞ → WeaklyConvergesOn (fun j => (Yj j).boundary) Y.boundary → IsIntegerMultiplicity Y.boundary) → (∀ (K : Set (Eucl P)), IsCompact K → ∀ (Tj : ℕ → CurrentOn (univ : Set (Eucl P)) (m + 1)) (T : CurrentOn (univ : Set (Eucl P)) (m + 1)), (∀ j, IsIntegerMultiplicity (Tj j)) → (∀ j, (Tj j).boundary = 0) → (∀ j, (Tj j).support ⊆ K) → (⨆ j, (Tj j).mass) < ∞ → WeaklyConvergesOn Tj T → IsIntegerMultiplicity T) → (∀ (K : Set (Eucl P)), IsCompact K → ∀ (Tj : ℕ → CurrentOn (univ : Set (Eucl P)) (m + 1)) (T : CurrentOn (univ : Set (Eucl P)) (m + 1)), (∀ j, IsIntegral (Tj j)) → (∀ j, (Tj j).support ⊆ K) → (⨆ j, ((Tj j).mass + (Tj j).boundary.mass)) < ∞ → WeaklyConvergesOn Tj T → IsIntegerMultiplicity T) := by
  have hcone_ex := exists_cone
  have hcone_est := cone_estimates
  have hcone_bd := cone_boundary
  have hcone_im := cone_isIntegerMultiplicity
  intro P m hBLI hCyc K hK Tj T hInt hsupp hmass hconv
  set Λ := ⨆ j, ((Tj j).mass + (Tj j).boundary.mass)
  have hTjΛ : ∀ j, (Tj j).mass ≤ Λ := fun j =>
    le_self_add.trans (le_iSup (fun j => (Tj j).mass + (Tj j).boundary.mass) j)
  have hTjbΛ : ∀ j, (Tj j).boundary.mass ≤ Λ := fun j =>
    le_add_self.trans (le_iSup (fun j => (Tj j).mass + (Tj j).boundary.mass) j)
  have hbconv : WeaklyConvergesOn (fun j => (Tj j).boundary) T.boundary := hconv.boundary
  have hTb : IsIntegerMultiplicity T.boundary :=
    hBLI Tj T (fun j => (hInt j).2) ((iSup_le hTjbΛ).trans_lt hmass) hbconv
  obtain ⟨r, hr⟩ := (isBounded_iff_subset_closedBall (0 : Eucl P)).1 hK.isBounded
  obtain ⟨R, hR0, hKR⟩ : ∃ R : ℝ, 0 ≤ R ∧ K ⊆ closedBall (0 : Eucl P) R :=
    ⟨max r 0, le_max_right r 0, hr.trans (closedBall_subset_closedBall (le_max_left r 0))⟩
  have hTjR : ∀ j, (Tj j).support ⊆ closedBall (0 : Eucl P) R := fun j => (hsupp j).trans hKR
  have hTjbR : ∀ j, (Tj j).boundary.support ⊆ closedBall (0 : Eucl P) R := fun j =>
    (Currents.support_boundary_subset P m univ (Tj j)).trans (hTjR j)
  have hTR : T.support ⊆ closedBall (0 : Eucl P) R :=
    Currents.support_weak_limit_subset P (m + 1) univ isOpen_univ (closedBall 0 R) Tj T isClosed_closedBall hTjR hconv
  have hTbR : T.boundary.support ⊆ closedBall (0 : Eucl P) R :=
    (Currents.support_boundary_subset P m univ T).trans hTR
  choose Cj hCj using fun j => hcone_ex P m R (Tj j).boundary (hTjbR j)
  obtain ⟨C, hC⟩ := hcone_ex P m R T.boundary hTbR
  have hconeIM := hcone_im P m fun Z f hZ hf hprop => by
    obtain ⟨S, hS, hSZ, -⟩ := Currents.smooth_pushforward (P + 1) P m univ univ isOpen_univ isOpen_univ Z f hZ hf
      (mapsTo_univ f univ) fun K' hK' _ => hprop K' hK'
    exact ⟨S, hS, hSZ⟩
  have hCjIM : ∀ j, IsIntegerMultiplicity (Cj j) := fun j =>
    hconeIM R (Tj j).boundary (Cj j) (hInt j).2 (hTjbR j) (hCj j)
  have hCIM : IsIntegerMultiplicity C := hconeIM R T.boundary C hTb hTbR hC
  have hCjbd : ∀ j, (Cj j).boundary = (Tj j).boundary := fun j =>
    hcone_bd P m R (Tj j) (Cj j) (hTjR j) (hCj j)
  obtain ⟨c, -, hcR⟩ := hcone_est P m
  obtain ⟨hcone1, hconeseq⟩ := hcR R hR0
  have hCjR : ∀ j, (Cj j).support ⊆ closedBall (0 : Eucl P) R := fun j =>
    (hcone1 _ _ (hTjbR j) (hCj j)).1
  have hCjmass : ∀ j, (Cj j).mass ≤ ENNReal.ofReal (c * R) * (Tj j).boundary.mass := fun j =>
    (hcone1 _ _ (hTjbR j) (hCj j)).2 ((hTjbΛ j).trans_lt hmass)
  have hCconv : WeaklyConvergesOn Cj C :=
    hconeseq (fun j => (Tj j).boundary) T.boundary Cj C hTjbR hTbR hCj hC hbconv
  have hsub : ∀ A B : CurrentOn (univ : Set (Eucl P)) (m + 1),
      ∃ D : CurrentOn (univ : Set (Eucl P)) (m + 1),
        ∀ ω : TestFormOn (univ : Set (Eucl P)) (m + 1), D ω = A ω - B ω := fun A B =>
    ⟨⟨A.toAlgebraicCurrent - B.toAlgebraicCurrent, fun ωs hωs => by
      simpa only [LinearMap.sub_apply, sub_zero] using
        (A.continuous' ωs hωs).sub (B.continuous' ωs hωs)⟩, fun ω => rfl⟩
  have hmass_sub : ∀ A B D : CurrentOn (univ : Set (Eucl P)) (m + 1),
      (∀ ω : TestFormOn (univ : Set (Eucl P)) (m + 1), D ω = A ω - B ω) →
        D.mass ≤ A.mass + B.mass := by
    intro A B D hD
    refine sSup_le ?_
    rintro _ ⟨ω, hω, rfl⟩
    have hneg : -ω ∈ massAdmissibleOn (univ : Set (Eucl P)) (m + 1) univ :=
      ⟨subset_univ _, fun x => by simpa using hω.2 x⟩
    have hBneg : B (-ω) = -B ω := B.toAlgebraicCurrent.map_neg ω
    calc ENNReal.ofReal (D ω) = ENNReal.ofReal (A ω + B (-ω)) := by
          rw [hD, hBneg, sub_eq_add_neg]
      _ ≤ ENNReal.ofReal (A ω) + ENNReal.ofReal (B (-ω)) := ENNReal.ofReal_add_le
      _ ≤ A.mass + B.mass := add_le_add (A.le_massOn hω) (B.le_massOn hneg)
  choose Tj' hTj' using fun j => hsub (Tj j) (Cj j)
  obtain ⟨T', hT'⟩ := hsub T C
  have hTj'IM : ∀ j, IsIntegerMultiplicity (Tj' j) := fun j =>
    IsIntegerMultiplicity.int_linear_comb P (m + 1) (Tj j) (Cj j) (Tj' j) 1 (-1) (hInt j).1 (hCjIM j)
      fun ω => by rw [hTj' j ω]; push_cast; ring
  have hTj'bd : ∀ j, (Tj' j).boundary = 0 := by
    intro j
    ext ω
    have h : (Cj j).boundary ω = (Tj j).boundary ω := by rw [hCjbd j]
    rw [CurrentOn.boundary_apply, CurrentOn.boundary_apply] at h
    rw [CurrentOn.boundary_apply, CurrentOn.zero_apply, hTj' j, h, sub_self]
  have hTj'R : ∀ j, (Tj' j).support ⊆ closedBall (0 : Eucl P) R := fun j =>
    (Currents.support_add_subset P (m + 1) univ isOpen_univ (Tj j) (Cj j) (Tj' j) 1 (-1)
      fun ω => by rw [hTj' j ω]; ring).trans (union_subset (hTjR j) (hCjR j))
  have hTj'mass : (⨆ j, (Tj' j).mass) < ∞ := by
    have hbound : ∀ j, (Tj' j).mass ≤ Λ + ENNReal.ofReal (c * R) * Λ := fun j =>
      (hmass_sub _ _ _ (hTj' j)).trans
        (add_le_add (hTjΛ j) ((hCjmass j).trans (mul_le_mul_right (hTjbΛ j) _)))
    exact (iSup_le hbound).trans_lt
      (ENNReal.add_lt_top.2 ⟨hmass, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmass⟩)
  have hTj'conv : WeaklyConvergesOn Tj' T' := fun ω => by
    have h := (hconv ω).sub (hCconv ω)
    rw [← hT' ω] at h
    exact h.congr fun j => (hTj' j ω).symm
  have hT'IM : IsIntegerMultiplicity T' :=
    hCyc (closedBall 0 R) (isCompact_closedBall 0 R) Tj' T' hTj'IM hTj'bd hTj'R hTj'mass hTj'conv
  exact IsIntegerMultiplicity.int_linear_comb P (m + 1) T' C T 1 1 hT'IM hCIM fun ω => by
    rw [hT' ω]; push_cast; ring

end DifferentialGeometry.Analysis.GeometricMeasure.Integrality
