module

public import DifferentialGeometry.Analysis.Parabolic.Dirichlet.WeakDensityGradientEquation
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Basic
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakPartialTree.SmoothFiniteSource
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakPartialUniqueness
public import DifferentialGeometry.External.DeGiorgi.SobolevSpace.WeakDerivatives

@[expose] public section

section Extension

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet.WeakDensity

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem exists_lp_weak_partial_tree_succ_of_weak_partials
    {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    {p : ℝ≥0∞} {Ω : Set E} (K : ℕ)
    (f : Lp ℝ p (μ.prod (volume.restrict Ω)))
    (g : Fin d → Lp ℝ p (μ.prod (volume.restrict Ω)))
    (V : Fin d → ∀ m : ℕ, (Fin m → Fin d) → Lp ℝ p (μ.prod (volume.restrict Ω)))
    (hroot : ∀ i, V i 0 (fun j : Fin 0 => Fin.elim0 j) = g i)
    (hfirst : ∀ i, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => g i (t, x)) (fun x => f (t, x)) Ω)
    (hweak : ∀ i m, m < K → ∀ α j, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv j
      (fun x => V i (m + 1) (Fin.cons j α) (t, x)) (fun x => V i m α (t, x)) Ω) :
    ∃ W : ∀ m : ℕ, (Fin m → Fin d) → Lp ℝ p (μ.prod (volume.restrict Ω)),
      W 0 (fun j : Fin 0 => Fin.elim0 j) = f ∧
      (∀ i, W 1 (Fin.cons i (fun j : Fin 0 => Fin.elim0 j)) = g i) ∧
      ∀ m, m < K + 1 → ∀ α j, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv j
        (fun x => W (m + 1) (Fin.cons j α) (t, x)) (fun x => W m α (t, x)) Ω := by
  let W : ∀ m : ℕ, (Fin m → Fin d) → Lp ℝ p (μ.prod (volume.restrict Ω))
    | 0, _ => f
    | m + 1, α => V (α (Fin.last m)) m (Fin.init α)
  have hrootV (i : Fin d) (α : Fin 0 → Fin d) : V i 0 α = g i := by
    have he : α = (fun j : Fin 0 => Fin.elim0 j) := Subsingleton.elim _ _
    rw [he]
    exact hroot i
  have hWone (i : Fin d) (α : Fin 0 → Fin d) : W 1 (Fin.cons i α) = g i := by
    change V i 0 (Fin.init (Fin.cons i α : Fin 1 → Fin d)) = g i
    exact hrootV i _
  have hinit (m : ℕ) (j : Fin d) (α : Fin (m + 1) → Fin d) :
      Fin.init (Fin.cons j α : Fin (m + 2) → Fin d) =
        (Fin.cons j (Fin.init α) : Fin (m + 1) → Fin d) := by
    funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · rfl
    · rfl
  refine ⟨W, rfl, (fun i => hWone i _), ?_⟩
  intro m hm α j
  cases m with
  | zero =>
      change ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv j
        (fun x => W 1 (Fin.cons j α) (t, x)) (fun x => f (t, x)) Ω
      rw [hWone]
      exact hfirst j
  | succ m =>
      have hmK : m < K := Nat.lt_of_succ_lt_succ hm
      simpa only [W, Fin.cons_last, hinit] using hweak (α (Fin.last m)) m hmK (Fin.init α) j

end DifferentialGeometry.Analysis.Parabolic.Dirichlet.WeakDensity

end

end Extension

section Restriction

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet.WeakDensity

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem exists_lp_weak_partial_tree_restrict
    {Z : Type*} [MeasurableSpace Z] {μ μ' : Measure Z} (hμ : μ' ≤ μ)
    {p : ℝ≥0∞} {Ω Ω' : Set E} (hΩ' : IsOpen Ω') (hsub : Ω' ⊆ Ω) (K : ℕ)
    (V : ∀ n : ℕ, (Fin n → Fin d) → Lp ℝ p (μ.prod (volume.restrict Ω)))
    (hV : ∀ n, n < K → ∀ α i, ∀ᵐ t ∂μ,
      DeGiorgi.HasWeakPartialDeriv i
        (fun x => V (n + 1) (Fin.cons i α) (t, x)) (fun x => V n α (t, x)) Ω) :
    ∃ W : ∀ n : ℕ, (Fin n → Fin d) → Lp ℝ p (μ'.prod (volume.restrict Ω')),
      (∀ n α, W n α =ᵐ[μ'.prod (volume.restrict Ω')] V n α) ∧
        ∀ n, n < K → ∀ α i, ∀ᵐ t ∂μ',
          DeGiorgi.HasWeakPartialDeriv i
            (fun x => W (n + 1) (Fin.cons i α) (t, x)) (fun x => W n α (t, x)) Ω' := by
  have hν : μ'.prod (volume.restrict Ω') ≤ μ.prod (volume.restrict Ω) :=
    Measure.prod_mono hμ (Measure.restrict_mono hsub le_rfl)
  have hmem (n : ℕ) (α : Fin n → Fin d) :
      MemLp (V n α) p (μ'.prod (volume.restrict Ω')) := (Lp.memLp (V n α)).mono_measure hν
  let W := fun n α => (hmem n α).toLp (V n α)
  have hW (n : ℕ) (α : Fin n → Fin d) :
      W n α =ᵐ[μ'.prod (volume.restrict Ω')] V n α := (hmem n α).coeFn_toLp
  refine ⟨W, hW, ?_⟩
  intro n hn α i
  filter_upwards [(hV n hn α i).filter_mono (ae_mono hμ),
    Measure.ae_ae_of_ae_prod (hW n α),
    Measure.ae_ae_of_ae_prod (hW (n + 1) (Fin.cons i α))] with t ht hroot hchild
  exact (DeGiorgi.HasWeakPartialDeriv.restrict hΩ' hsub ht).congr_ae
    (Filter.EventuallyEq.symm hroot) (Filter.EventuallyEq.symm hchild)

end DifferentialGeometry.Analysis.Parabolic.Dirichlet.WeakDensity

end

end Restriction

section WeightedDivergenceSource

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet.WeakDensity

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem exists_lp_weak_partial_tree_of_weighted_divergence_source
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    {I T : Set ℝ} (hI : IsOpen I) (hT : IsCompact T) (hTI : T ⊆ I)
    {O Ω : Set E} (hO : IsOpen O) (hΩ : IsOpen Ω)
    (hΩc : IsCompact (closure Ω)) (hΩO : closure Ω ⊆ O) (m : ℕ)
    (ρ : ℝ × E → ℝ) (A : Fin d → Fin d → ℝ × E → ℝ)
    (hρ : ContDiffOn ℝ (⊤ : ℕ∞) ρ (I ×ˢ O))
    (hρne : ∀ q ∈ I ×ˢ O, ρ q ≠ 0)
    (hA : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (A i j) (I ×ˢ O))
    (V F : ∀ n : ℕ, (Fin n → Fin d) →
      Lp ℝ p ((volume.restrict T).prod (volume.restrict Ω)))
    (R : Lp ℝ p ((volume.restrict T).prod (volume.restrict Ω)))
    (hV : ∀ n, n < m + 2 → ∀ α i, ∀ᵐ t ∂volume.restrict T,
      DeGiorgi.HasWeakPartialDeriv i
        (fun x => V (n + 1) (Fin.cons i α) (t, x))
        (fun x => V n α (t, x)) Ω)
    (hF : ∀ n, n < m → ∀ α i, ∀ᵐ t ∂volume.restrict T,
      DeGiorgi.HasWeakPartialDeriv i
        (fun x => F (n + 1) (Fin.cons i α) (t, x))
        (fun x => F n α (t, x)) Ω)
    (hR :
      let e : Fin 0 → Fin d := fun i => Fin.elim0 i
      R =ᵐ[(volume.restrict T).prod (volume.restrict Ω)] fun q => (ρ q)⁻¹ *
        ((∑ i, ∑ j, (A i j q * V 2 (Fin.cons j (Fin.cons i e)) q +
          fderiv ℝ (fun x => A i j (q.1, x)) q.2 (EuclideanSpace.single j 1) *
            V 1 (Fin.cons i e) q)) +
          F 0 e q - fderiv ℝ ρ q (1, 0) * V 0 e q)) :
    ∃ W : ∀ n : ℕ, (Fin n → Fin d) →
        Lp ℝ p ((volume.restrict T).prod (volume.restrict Ω)),
      W 0 (fun i => Fin.elim0 i) = R ∧
        ∀ n, n < m → ∀ α i, ∀ᵐ t ∂volume.restrict T,
          DeGiorgi.HasWeakPartialDeriv i
            (fun x => W (n + 1) (Fin.cons i α) (t, x))
            (fun x => W n α (t, x)) Ω := by
  classical
  let ν := (volume.restrict T).prod (volume.restrict Ω)
  let e : Fin 0 → Fin d := fun i => Fin.elim0 i
  let DA := fun i j (q : ℝ × E) =>
    fderiv ℝ (fun x => A i j (q.1, x)) q.2 (EuclideanSpace.single j 1)
  have hρinv : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => (ρ q)⁻¹) (I ×ˢ O) := hρ.inv hρne
  have hDA (i j) : ContDiffOn ℝ (⊤ : ℕ∞) (DA i j) (I ×ˢ O) :=
    (DifferentialGeometry.Analysis.spatialFDeriv_contDiffOn
      (G := fun t x => A i j (t, x)) hI.uniqueDiffOn hO (hA i j)).clm_apply
      contDiffOn_const
  have hρt : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => fderiv ℝ ρ q (1, 0)) (I ×ˢ O) :=
    (hρ.fderiv_of_isOpen (hI.prod hO) (by simp)).clm_apply contDiffOn_const
  let ι := (Fin d × Fin d) ⊕ ((Fin d × Fin d) ⊕ Bool)
  let Y : ι → ∀ n : ℕ, (Fin n → Fin d) → Lp ℝ p ν :=
    Sum.elim (fun ij n α => V (n + 2) (Fin.snoc (Fin.snoc α ij.2) ij.1))
      (Sum.elim (fun ij n α => V (n + 1) (Fin.snoc α ij.1))
        (fun z => if z then F else V))
  let B : ι → ℝ × E → ℝ :=
    Sum.elim (fun ij q => (ρ q)⁻¹ * A ij.1 ij.2 q)
      (Sum.elim (fun ij q => (ρ q)⁻¹ * DA ij.1 ij.2 q)
        (fun z q => if z then (ρ q)⁻¹ else -((ρ q)⁻¹ * fderiv ℝ ρ q (1, 0))))
  have hB (j : ι) : ContDiffOn ℝ (⊤ : ℕ∞) (B j) (I ×ˢ O) := by
    rcases j with ⟨i, j⟩ | (⟨i, j⟩ | z)
    · exact hρinv.mul (hA i j)
    · exact hρinv.mul (hDA i j)
    · cases z
      · exact (hρinv.mul hρt).neg
      · exact hρinv
  have hY (j : ι) (n : ℕ) (hn : n < m) (α : Fin n → Fin d) (k : Fin d) :
      ∀ᵐ t ∂volume.restrict T, DeGiorgi.HasWeakPartialDeriv k
        (fun x => Y j (n + 1) (Fin.cons k α) (t, x))
        (fun x => Y j n α (t, x)) Ω := by
    rcases j with ⟨i, j⟩ | (⟨i, j⟩ | z)
    · simpa only [Y, Sum.elim_inl, Fin.cons_snoc_eq_snoc_cons] using
        hV (n + 2) (by omega) (Fin.snoc (Fin.snoc α j) i) k
    · simpa only [Y, Sum.elim_inr, Sum.elim_inl, Fin.cons_snoc_eq_snoc_cons] using
        hV (n + 1) (by omega) (Fin.snoc α i) k
    · cases z
      · exact hV n (by omega) α k
      · exact hF n hn α k
  have hsingle (i : Fin d) : Fin.snoc e i = (Fin.cons i e : Fin 1 → Fin d) := by
    funext j
    refine Fin.cases ?_ (fun k => Fin.elim0 k) j
    rfl
  have hdouble (i j : Fin d) :
      Fin.snoc (Fin.cons j e) i = (Fin.cons j (Fin.cons i e) : Fin 2 → Fin d) := by
    rw [← Fin.cons_snoc_eq_snoc_cons, hsingle]
  have hRsum : R =ᵐ[ν] fun q => ∑ j, B j q * Y j 0 e q := by
    filter_upwards [hR] with q hq
    change R q = (ρ q)⁻¹ *
      ((∑ i, ∑ j, (A i j q * V 2 (Fin.cons j (Fin.cons i e)) q +
        DA i j q * V 1 (Fin.cons i e) q)) +
          F 0 e q - fderiv ℝ ρ q (1, 0) * V 0 e q) at hq
    rw [hq]
    change _ = ∑ j : (Fin d × Fin d) ⊕ ((Fin d × Fin d) ⊕ Bool), B j q * Y j 0 e q
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [B, Y, Fintype.sum_prod_type, Fintype.sum_bool, Sum.elim_inl, Sum.elim_inr,
      Bool.false_eq_true, ↓reduceIte, hsingle, hdouble]
    simp only [mul_sub, mul_add, Finset.mul_sum, Finset.sum_add_distrib, mul_assoc]
    ring
  exact Sobolev.Euclidean.exists_lp_weak_partial_tree_of_smooth_finite_sum hp hI.uniqueDiffOn hT hTI
    hO hΩ hΩc hΩO m R B Y hB hY hRsum

end DifferentialGeometry.Analysis.Parabolic.Dirichlet.WeakDensity

end

end WeightedDivergenceSource

section WeightedGradientSource

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet.WeakDensity

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem exists_lp_weak_partial_tree_of_weighted_gradient_source
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    {I T : Set ℝ} (hI : IsOpen I) (hT : IsCompact T) (hTI : T ⊆ I)
    {O Ω : Set E} (hO : IsOpen O) (hΩ : IsOpen Ω)
    (hΩc : IsCompact (closure Ω)) (hΩO : closure Ω ⊆ O) (m : ℕ)
    (ρ : ℝ × E → ℝ) (A : Fin d → Fin d → ℝ × E → ℝ)
    (hρ : ContDiffOn ℝ (⊤ : ℕ∞) ρ (I ×ˢ O))
    (hA : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (A i j) (I ×ˢ O))
    (V F R : ∀ n : ℕ, (Fin n → Fin d) →
      Lp ℝ p ((volume.restrict T).prod (volume.restrict Ω)))
    (S : Fin d → Lp ℝ p ((volume.restrict T).prod (volume.restrict Ω)))
    (hV : ∀ n, n < m + 2 → ∀ α i, ∀ᵐ t ∂volume.restrict T,
      DeGiorgi.HasWeakPartialDeriv i
        (fun x => V (n + 1) (Fin.cons i α) (t, x))
        (fun x => V n α (t, x)) Ω)
    (hF : ∀ n, n < m + 1 → ∀ α i, ∀ᵐ t ∂volume.restrict T,
      DeGiorgi.HasWeakPartialDeriv i
        (fun x => F (n + 1) (Fin.cons i α) (t, x))
        (fun x => F n α (t, x)) Ω)
    (hR : ∀ n, n < m → ∀ α i, ∀ᵐ t ∂volume.restrict T,
      DeGiorgi.HasWeakPartialDeriv i
        (fun x => R (n + 1) (Fin.cons i α) (t, x))
        (fun x => R n α (t, x)) Ω)
    (hS :
      let e : Fin 0 → Fin d := fun i => Fin.elim0 i
      ∀ k, S k =ᵐ[(volume.restrict T).prod (volume.restrict Ω)] fun q =>
        F 1 (Fin.cons k e) q +
          (∑ i, ∑ j, (fderiv ℝ (A i j) q (0, EuclideanSpace.single k 1) *
            V 2 (Fin.cons j (Fin.cons i e)) q +
            fderiv ℝ (fun w => fderiv ℝ (A i j) w (0, EuclideanSpace.single k 1)) q
              (0, EuclideanSpace.single j 1) * V 1 (Fin.cons i e) q)) -
          (fderiv ℝ ρ q (0, EuclideanSpace.single k 1) * R 0 e q +
            fderiv ℝ (fun w => fderiv ℝ ρ w (0, EuclideanSpace.single k 1)) q (1, 0) *
              V 0 e q)) :
    ∃ W : Fin d → ∀ n : ℕ, (Fin n → Fin d) →
        Lp ℝ p ((volume.restrict T).prod (volume.restrict Ω)),
      (∀ k, W k 0 (fun i => Fin.elim0 i) = S k) ∧
        ∀ k n, n < m → ∀ α i, ∀ᵐ t ∂volume.restrict T,
          DeGiorgi.HasWeakPartialDeriv i
            (fun x => W k (n + 1) (Fin.cons i α) (t, x))
            (fun x => W k n α (t, x)) Ω := by
  classical
  let ν := (volume.restrict T).prod (volume.restrict Ω)
  let e : Fin 0 → Fin d := fun i => Fin.elim0 i
  let B := fun k i j (q : ℝ × E) => fderiv ℝ (A i j) q (0, EuclideanSpace.single k 1)
  let C := fun k i j (q : ℝ × E) => fderiv ℝ (B k i j) q (0, EuclideanSpace.single j 1)
  let r := fun k (q : ℝ × E) => fderiv ℝ ρ q (0, EuclideanSpace.single k 1)
  let s := fun k (q : ℝ × E) => fderiv ℝ (r k) q (1, 0)
  have hd (f : ℝ × E → ℝ) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (I ×ˢ O)) (v : ℝ × E) :
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q => fderiv ℝ f q v) (I ×ˢ O) :=
    (hf.fderiv_of_isOpen (hI.prod hO) (by simp)).clm_apply contDiffOn_const
  have hB (k i j) : ContDiffOn ℝ (⊤ : ℕ∞) (B k i j) (I ×ˢ O) := hd _ (hA i j) _
  have hC (k i j) : ContDiffOn ℝ (⊤ : ℕ∞) (C k i j) (I ×ˢ O) := hd _ (hB k i j) _
  have hr (k) : ContDiffOn ℝ (⊤ : ℕ∞) (r k) (I ×ˢ O) := hd _ hρ _
  have hs (k) : ContDiffOn ℝ (⊤ : ℕ∞) (s k) (I ×ˢ O) := hd _ (hr k) _
  let ι := ((Fin d × Fin d) ⊕ (Fin d × Fin d)) ⊕ (Unit ⊕ Bool)
  let Y : Fin d → ι → ∀ n : ℕ, (Fin n → Fin d) → Lp ℝ p ν := fun k =>
    Sum.elim
      (Sum.elim (fun ij n α => V (n + 2) (Fin.snoc (Fin.snoc α ij.2) ij.1))
        (fun ij n α => V (n + 1) (Fin.snoc α ij.1)))
      (Sum.elim (fun _ n α => F (n + 1) (Fin.snoc α k))
        (fun z => if z then R else V))
  let D : Fin d → ι → ℝ × E → ℝ := fun k =>
    Sum.elim (Sum.elim (fun ij => B k ij.1 ij.2) (fun ij => C k ij.1 ij.2))
      (Sum.elim (fun _ _ => 1) (fun z q => if z then -r k q else -s k q))
  have hD (k) (j : ι) : ContDiffOn ℝ (⊤ : ℕ∞) (D k j) (I ×ˢ O) := by
    rcases j with (⟨i, j⟩ | ⟨i, j⟩) | (_ | z)
    · exact hB k i j
    · exact hC k i j
    · exact contDiffOn_const
    · cases z
      · exact (hs k).neg
      · exact (hr k).neg
  have hY (k) (j : ι) (n : ℕ) (hn : n < m) (α : Fin n → Fin d) (l : Fin d) :
      ∀ᵐ t ∂volume.restrict T, DeGiorgi.HasWeakPartialDeriv l
        (fun x => Y k j (n + 1) (Fin.cons l α) (t, x))
        (fun x => Y k j n α (t, x)) Ω := by
    rcases j with (⟨i, j⟩ | ⟨i, j⟩) | (_ | z)
    · simpa only [Y, Sum.elim_inl, Fin.cons_snoc_eq_snoc_cons] using
        hV (n + 2) (by omega) (Fin.snoc (Fin.snoc α j) i) l
    · simpa only [Y, Sum.elim_inl, Sum.elim_inr, Fin.cons_snoc_eq_snoc_cons] using
        hV (n + 1) (by omega) (Fin.snoc α i) l
    · simpa only [Y, Sum.elim_inl, Sum.elim_inr, Fin.cons_snoc_eq_snoc_cons] using
        hF (n + 1) (by omega) (Fin.snoc α k) l
    · cases z
      · exact hV n (by omega) α l
      · exact hR n hn α l
  have hsingle (i : Fin d) : Fin.snoc e i = (Fin.cons i e : Fin 1 → Fin d) := by
    funext j
    refine Fin.cases ?_ (fun k => Fin.elim0 k) j
    rfl
  have hdouble (i j : Fin d) :
      Fin.snoc (Fin.cons j e) i = (Fin.cons j (Fin.cons i e) : Fin 2 → Fin d) := by
    rw [← Fin.cons_snoc_eq_snoc_cons, hsingle]
  have hSsum (k) : S k =ᵐ[ν] fun q => ∑ j, D k j q * Y k j 0 e q := by
    filter_upwards [hS k] with q hq
    change S k q = F 1 (Fin.cons k e) q +
      (∑ i, ∑ j, (B k i j q * V 2 (Fin.cons j (Fin.cons i e)) q +
        C k i j q * V 1 (Fin.cons i e) q)) -
      (r k q * R 0 e q + s k q * V 0 e q) at hq
    rw [hq]
    change _ = ∑ j : ((Fin d × Fin d) ⊕ (Fin d × Fin d)) ⊕ (Unit ⊕ Bool),
      D k j q * Y k j 0 e q
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [D, Y, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_unique,
      Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, ↓reduceIte, hsingle, hdouble,
      one_mul, neg_mul, Finset.sum_add_distrib]
    ring
  choose W hroot hweak using fun k =>
    Sobolev.Euclidean.exists_lp_weak_partial_tree_of_smooth_finite_sum hp hI.uniqueDiffOn hT hTI
      hO hΩ hΩc hΩO m (S k) (D k) (Y k) (hD k) (hY k) (hSsum k)
  exact ⟨W, hroot, hweak⟩

end DifferentialGeometry.Analysis.Parabolic.Dirichlet.WeakDensity

end

end WeightedGradientSource

section SpatialDerivatives

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet


variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))

private local instance : MeasurableSpace EuStd :=
  WithLp.measurableSpace 2 ((i : Fin (Module.finrank ℝ EuN)) → ℝ)

private theorem exists_local_lp_second_partial_tree
    {D : TimeInterval.RealTimeInterval} {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I_hs) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I_hs) (M := M) D G.metric)
    {a b : ℝ} (hab : a < b) (hreg : Icc a b ⊆ D.regular)
    (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (U F : Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
    (K : Fin (Module.finrank ℝ EuN) →
      Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
    (hspatial : ∀ k, ∀ᵐ t ∂volume.restrict (Icc a b), DeGiorgi.HasWeakPartialDeriv k
      (fun x => K k (t, x)) (fun x => U (t, x)) Ω)
    (hweak : ∀ φ : ℝ × EuStd → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b ×ˢ Ω →
      (∫ p, Elliptic.densityOnEuclid (G.metric p.1) α p.2 * U p *
        fderiv ℝ φ p (1, 0) ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) =
        (∑ j, ∫ p, (∑ i, Elliptic.weightedInvGramOnEuclid
            (G.metric p.1) α i j p.2 * K i p) *
          fderiv ℝ φ p (0, EuclideanSpace.single j 1)
            ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) -
        ∫ p, F p * φ p ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω))
    {c d : ℝ} (hac : a < c) (hdb : d < b)
    {Ω₀ : Set EuStd} (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω) :
    let ν := (volume.restrict (Icc c d)).prod (volume.restrict Ω₀)
    ∃ V : ∀ j : ℕ, (Fin j → Fin (Module.finrank ℝ EuN)) → Lp ℝ 2 ν,
      (V 0 (fun i => Fin.elim0 i) =ᵐ[ν] U) ∧
      (∀ k, V 1 (Fin.cons k (fun i => Fin.elim0 i)) =ᵐ[ν] K k) ∧
      ∀ j, j < 2 → ∀ β i, ∀ᵐ t ∂volume.restrict (Icc c d),
        DeGiorgi.HasWeakPartialDeriv i
          (fun x => V (j + 1) (Fin.cons i β) (t, x)) (fun x => V j β (t, x)) Ω₀ := by
  intro ν
  classical
  let μ := volume.restrict (Icc c d)
  have hI : Icc c d ⊆ Icc a b := Icc_subset_Icc hac.le hdb.le
  have hsub : Ω₀ ⊆ Ω := subset_closure.trans hΩ₀Ω
  have hμ : μ ≤ volume.restrict (Icc a b) := Measure.restrict_mono hI le_rfl
  have hν : ν ≤ (volume.restrict (Icc a b)).prod (volume.restrict Ω) :=
    Measure.prod_mono hμ (Measure.restrict_mono hsub le_rfl)
  obtain ⟨H, _, hH, _, _, _⟩ :=
    exists_local_lp_time_weak_derivative_of_weighted_weak_equation
      hG hab hreg α hΩ hΩc hΩs U F K hspatial hweak hac hdb hΩ₀ hΩ₀Ω
  have hUmem : MemLp U 2 ν := (Lp.memLp U).mono_measure hν
  have hKmem (i) : MemLp (K i) 2 ν := (Lp.memLp (K i)).mono_measure hν
  let U₀ := hUmem.toLp U
  let K₀ := fun i => (hKmem i).toLp (K i)
  have hU₀ : U₀ =ᵐ[ν] U := hUmem.coeFn_toLp
  have hK₀ (i) : K₀ i =ᵐ[ν] K i := (hKmem i).coeFn_toLp
  have hfirst (i) : ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => K₀ i (t, x)) (fun x => U₀ (t, x)) Ω₀ := by
    filter_upwards [(hspatial i).filter_mono (ae_mono hμ),
      Measure.ae_ae_of_ae_prod hU₀, Measure.ae_ae_of_ae_prod (hK₀ i)] with t ht hu hk
    exact (DeGiorgi.HasWeakPartialDeriv.restrict hΩ₀ hsub ht).congr_ae
      (Filter.EventuallyEq.symm hu) (Filter.EventuallyEq.symm hk)
  have hsecond (i j) : ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv j
      (fun x => H i j (t, x)) (fun x => K₀ i (t, x)) Ω₀ := by
    filter_upwards [hH i j, Measure.ae_ae_of_ae_prod (hK₀ i)] with t ht hk
    exact ht.congr_ae (Filter.EventuallyEq.symm hk) Filter.EventuallyEq.rfl
  choose W hroot _ hW using fun i =>
    Dirichlet.WeakDensity.exists_lp_weak_partial_tree_succ_of_weak_partials
      0 (K₀ i) (H i) (fun j _ _ => H i j) (fun _ => rfl) (hsecond i)
      (fun _ j hj => (Nat.not_lt_zero j hj).elim)
  obtain ⟨V, hVroot, hVone, hVweak⟩ :=
    Dirichlet.WeakDensity.exists_lp_weak_partial_tree_succ_of_weak_partials
      1 U₀ K₀ W hroot hfirst hW
  refine ⟨V, ?_, ?_, hVweak⟩
  · simpa only [hVroot] using hU₀
  · intro i
    simpa only [hVone] using hK₀ i

private theorem integral_mul_mul_congr_ae
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u v : X → ℝ} (huv : u =ᵐ[μ] v) (f g : X → ℝ) :
    (∫ x, f x * u x * g x ∂μ) = ∫ x, f x * v x * g x ∂μ :=
  integral_congr_ae (huv.mono fun x hx =>
    congrArg (fun z : ℝ => f x * z * g x) hx)

omit [NeZero n] in
private theorem ae_weak_partial_congr_of_ae_prod_eq
    {μ : Measure ℝ} {Ω : Set EuStd}
    {u v f g : ℝ × EuStd → ℝ} {i : Fin (Module.finrank ℝ EuN)}
    (h : ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => f (t, x)) (fun x => u (t, x)) Ω)
    (hu : u =ᵐ[μ.prod (volume.restrict Ω)] v)
    (hf : f =ᵐ[μ.prod (volume.restrict Ω)] g) :
    ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => g (t, x)) (fun x => v (t, x)) Ω := by
  filter_upwards [h, Measure.ae_ae_of_ae_prod hu, Measure.ae_ae_of_ae_prod hf] with t ht hut hft
  exact ht.congr_ae hut hft

theorem exists_local_lp_spatial_weak_partial_tree_of_weighted_weak_equation
    (m : ℕ)
    {D : TimeInterval.RealTimeInterval} {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I_hs) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I_hs) (M := M) D G.metric)
    {a b : ℝ} (hab : a < b) (hreg : Icc a b ⊆ D.regular)
    (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (U F : Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
    (K : Fin (Module.finrank ℝ EuN) →
      Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
    (hspatial : ∀ k, ∀ᵐ t ∂volume.restrict (Icc a b), DeGiorgi.HasWeakPartialDeriv k
      (fun x => K k (t, x)) (fun x => U (t, x)) Ω)
    (hweak : ∀ φ : ℝ × EuStd → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b ×ˢ Ω →
      (∫ p, Elliptic.densityOnEuclid (G.metric p.1) α p.2 * U p *
        fderiv ℝ φ p (1, 0) ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) =
        (∑ j, ∫ p, (∑ i, Elliptic.weightedInvGramOnEuclid
            (G.metric p.1) α i j p.2 * K i p) *
          fderiv ℝ φ p (0, EuclideanSpace.single j 1)
            ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) -
        ∫ p, F p * φ p ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω))
    (FTree : ∀ j : ℕ, (Fin j → Fin (Module.finrank ℝ EuN)) →
      Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
    (hFroot : FTree 0 (fun i => Fin.elim0 i) = F)
    (hFweak : ∀ j, j < m → ∀ β i, ∀ᵐ t ∂volume.restrict (Icc a b),
      DeGiorgi.HasWeakPartialDeriv i
        (fun x => FTree (j + 1) (Fin.cons i β) (t, x))
        (fun x => FTree j β (t, x)) Ω)
    {c d : ℝ} (hac : a < c) (hdb : d < b)
    {Ω₀ : Set EuStd} (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω) :
    let ν := (volume.restrict (Icc c d)).prod (volume.restrict Ω₀)
    ∃ V : ∀ j : ℕ, (Fin j → Fin (Module.finrank ℝ EuN)) → Lp ℝ 2 ν,
      (V 0 (fun i => Fin.elim0 i) =ᵐ[ν] U) ∧
      (∀ k, V 1 (Fin.cons k (fun i => Fin.elim0 i)) =ᵐ[ν] K k) ∧
      ∀ j, j < m + 2 → ∀ β i, ∀ᵐ t ∂volume.restrict (Icc c d),
        DeGiorgi.HasWeakPartialDeriv i
          (fun x => V (j + 1) (Fin.cons i β) (t, x)) (fun x => V j β (t, x)) Ω₀ := by
  dsimp only
  classical
  induction m generalizing a b Ω U F K c d Ω₀ with
  | zero =>
      exact exists_local_lp_second_partial_tree hG hab hreg α hΩ hΩc hΩs
        U F K hspatial hweak hac hdb hΩ₀ hΩ₀Ω
  | succ m ih =>
      as_aux_lemma =>
        by_cases hcd : c ≤ d
        swap
        · have hμzero : volume.restrict (Icc c d) = 0 := by
            rw [Icc_eq_empty_of_lt (lt_of_not_ge hcd), Measure.restrict_empty]
          refine ⟨fun _ _ => 0, ?_, ?_, ?_⟩
          · simp only [Filter.EventuallyEq, hμzero, Measure.zero_prod, ae_zero,
              Filter.eventually_bot]
          · intro k
            simp only [Filter.EventuallyEq, hμzero, Measure.zero_prod, ae_zero,
              Filter.eventually_bot]
          · intro j hj β i
            simp only [hμzero, ae_zero, Filter.eventually_bot]
        let e : Fin 0 → Fin (Module.finrank ℝ EuN) := fun i => Fin.elim0 i
        let ρ := fun q : ℝ × EuStd => Elliptic.densityOnEuclid (G.metric q.1) α q.2
        let A := fun i j (q : ℝ × EuStd) =>
          Elliptic.weightedInvGramOnEuclid (G.metric q.1) α i j q.2
        have hΩ₀c : IsCompact (closure Ω₀) :=
          hΩc.of_isClosed_subset isClosed_closure (hΩ₀Ω.trans subset_closure)
        obtain ⟨Ω₁, hΩ₁, hΩ₀₁, hΩ₁Ω⟩ :=
          hΩ₀c.exists_isOpen_closure_subset (hΩ.mem_nhdsSet.mpr hΩ₀Ω)
        have hΩ₁c : IsCompact (closure Ω₁) :=
          hΩc.of_isClosed_subset isClosed_closure (hΩ₁Ω.trans subset_closure)
        have hΩ₁s := hΩ₁Ω.trans (subset_closure.trans hΩs)
        let c₁ := (a + c) / 2
        let d₁ := (d + b) / 2
        have hac₁ : a < c₁ := by dsimp only [c₁]; linarith only [hac]
        have hc₁c : c₁ < c := by dsimp only [c₁]; linarith only [hac]
        have hdd₁ : d < d₁ := by dsimp only [d₁]; linarith only [hdb]
        have hd₁b : d₁ < b := by dsimp only [d₁]; linarith only [hdb]
        have hc₁d₁ : c₁ < d₁ := hc₁c.trans_le (hcd.trans hdd₁.le)
        have hI₁ : Icc c₁ d₁ ⊆ Icc a b := Icc_subset_Icc hac₁.le hd₁b.le
        have hI₀ : Icc c d ⊆ Icc c₁ d₁ := Icc_subset_Icc hc₁c.le hdd₁.le
        have hsub₁ : Ω₁ ⊆ Ω := subset_closure.trans hΩ₁Ω
        have hsub₀ : Ω₀ ⊆ Ω₁ := subset_closure.trans hΩ₀₁
        let μ₁ := volume.restrict (Icc c₁ d₁)
        let ν₁ := μ₁.prod (volume.restrict Ω₁)
        let ν₀ := (volume.restrict (Icc c d)).prod (volume.restrict Ω₀)
        have hμ₁ : μ₁ ≤ volume.restrict (Icc a b) := Measure.restrict_mono hI₁ le_rfl
        have hμ₀ : volume.restrict (Icc c d) ≤ μ₁ := Measure.restrict_mono hI₀ le_rfl
        have hν₀ : ν₀ ≤ ν₁ :=
          Measure.prod_mono hμ₀ (Measure.restrict_mono hsub₀ le_rfl)
        have hν₁ : ν₁ ≤ (volume.restrict (Icc a b)).prod (volume.restrict Ω) :=
          Measure.prod_mono hμ₁ (Measure.restrict_mono hsub₁ le_rfl)
        obtain ⟨V, hVzero, hVone, hVweak⟩ :=
          ih hab hreg hΩ hΩc hΩs U F K hspatial hweak FTree hFroot
            (fun j hj => hFweak j (Nat.lt_succ_of_lt hj)) hac₁ hd₁b hΩ₁ hΩ₁Ω
        have hFroot' : FTree 0 e = F := hFroot
        let DF := fun k => FTree 1 (Fin.cons k e)
        have hDF (k) : ∀ᵐ t ∂volume.restrict (Icc a b), DeGiorgi.HasWeakPartialDeriv k
            (fun x => DF k (t, x)) (fun x => F (t, x)) Ω := by
          as_aux_lemma =>
            simpa only [DF, hFroot'] using hFweak 0 (Nat.zero_lt_succ m) e k
        obtain ⟨H, R, S, hH, hHcomm, _, hRformula, hSformula, hSeq⟩ :=
          exists_local_lp_weak_gradient_equation_of_weighted_weak_equation
            hG hab hreg α hΩ hΩc hΩs U F K hspatial hweak DF hDF
            hac₁ hd₁b hΩ₁ hΩ₁Ω
        have hHmatch (i j) : H i j = V 2 (Fin.cons j (Fin.cons i e)) := by
          as_aux_lemma =>
            apply Sobolev.Euclidean.lp_eq_of_ae_hasWeakPartialDeriv hΩ₁ (by norm_num) j
              (fun t x => K i (t, x)) (H i j) (V 2 (Fin.cons j (Fin.cons i e))) (hH i j)
            exact ae_weak_partial_congr_of_ae_prod_eq
              (u := V 1 (Fin.cons i e)) (v := K i)
              (f := V 2 (Fin.cons j (Fin.cons i e)))
              (g := V 2 (Fin.cons j (Fin.cons i e)))
              (hVweak 1 (Nat.succ_lt_succ (Nat.zero_lt_succ m)) (Fin.cons i e) j)
              (hVone i) Filter.EventuallyEq.rfl
        obtain ⟨F₁, hF₁eq, hF₁weak⟩ :=
          Dirichlet.WeakDensity.exists_lp_weak_partial_tree_restrict
            hμ₁ hΩ₁ hsub₁ (m + 1) FTree hFweak
        have hF₁root : F₁ 0 e =ᵐ[ν₁] F := by
          simpa only [hFroot'] using hF₁eq 0 e
        let O := toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target
        have hO : IsOpen O := (toEuclidean (E := EuN)).toHomeomorph.isOpenMap _ isOpen_interior
        have hOt : O ⊆ Elliptic.chartTargetEuclid (I := I_hs) α :=
          image_mono interior_subset
        have hAsmooth (i j) : ContDiffOn ℝ (⊤ : ℕ∞) (A i j) (D.regular ×ˢ O) :=
          Dirichlet.weightedInvGramOnEuclid_family_contDiffOn hG Subset.rfl α
            Subset.rfl i j
        have hρsmooth : ContDiffOn ℝ (⊤ : ℕ∞) ρ (D.regular ×ˢ O) :=
          (Dirichlet.densityOnEuclid_family_contDiffOn hG Subset.rfl α).mono
            (prod_mono Subset.rfl hOt)
        have hρne (q : ℝ × EuStd) (hq : q ∈ D.regular ×ˢ O) : ρ q ≠ 0 :=
          (Elliptic.densityOnEuclid_pos (G.metric q.1) α (hOt hq.2)).ne'
        have hRformulaV : R =ᵐ[ν₁] fun q => (ρ q)⁻¹ *
            ((∑ i, ∑ j, (A i j q * V 2 (Fin.cons j (Fin.cons i e)) q +
              fderiv ℝ (fun x => A i j (q.1, x)) q.2 (EuclideanSpace.single j 1) *
                V 1 (Fin.cons i e) q)) +
                  F₁ 0 e q - fderiv ℝ ρ q (1, 0) * V 0 e q) := by
          as_aux_lemma =>
            exact hRformula.trans (by
              filter_upwards [hVzero, ae_all_iff.mpr hVone, hF₁root] with q hu hk hf
              simp only [hHmatch, ← hu, ← hk, ← hf]; rfl)
        obtain ⟨RTree, hRroot, hRweak⟩ :=
          Dirichlet.WeakDensity.exists_lp_weak_partial_tree_of_weighted_divergence_source
            (by norm_num) D.regular_isOpen isCompact_Icc (hI₁.trans hreg) hO hΩ₁ hΩ₁c hΩ₁s m
            ρ A hρsmooth hρne hAsmooth V F₁ R hVweak
            (fun j hj => hF₁weak j (Nat.lt_succ_of_lt hj)) hRformulaV
        have hRroot' : RTree 0 e = R := hRroot
        have hSformulaV (k) : S k =ᵐ[ν₁] fun q => F₁ 1 (Fin.cons k e) q +
            (∑ i, ∑ j, (fderiv ℝ (A i j) q (0, EuclideanSpace.single k 1) *
              V 2 (Fin.cons j (Fin.cons i e)) q +
              fderiv ℝ (fun w => fderiv ℝ (A i j) w (0, EuclideanSpace.single k 1)) q
                (0, EuclideanSpace.single j 1) * V 1 (Fin.cons i e) q)) -
            (fderiv ℝ ρ q (0, EuclideanSpace.single k 1) * RTree 0 e q +
              fderiv ℝ (fun w => fderiv ℝ ρ w (0, EuclideanSpace.single k 1)) q (1, 0) *
                V 0 e q) := by
          dsimp only [ν₁, μ₁]
          as_aux_lemma =>
            exact (hSformula k).trans (by
              filter_upwards [hVzero, ae_all_iff.mpr hVone, hF₁eq 1 (Fin.cons k e)]
                with q hu hk hf
              simp only [hHmatch, ← hu, ← hk, hRroot', DF, ← hf]; rfl)
        obtain ⟨STree, hSroot, hSweak⟩ :=
          Dirichlet.WeakDensity.exists_lp_weak_partial_tree_of_weighted_gradient_source
            (by norm_num) D.regular_isOpen isCompact_Icc (hI₁.trans hreg) hO hΩ₁ hΩ₁c hΩ₁s m
            ρ A hρsmooth hAsmooth V F₁ RTree S hVweak hF₁weak hRweak hSformulaV
        have hKspatial (k i) : ∀ᵐ t ∂μ₁, DeGiorgi.HasWeakPartialDeriv i
            (fun x => H i k (t, x)) (fun x => V 1 (Fin.cons k e) (t, x)) Ω₁ := by
          exact ae_weak_partial_congr_of_ae_prod_eq
            (u := K k) (v := V 1 (Fin.cons k e)) (f := H i k) (g := H i k)
            (hHcomm i k) (hVone k).symm Filter.EventuallyEq.rfl
        have hKweak (k) (φ : ℝ × EuStd → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
            (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioo c₁ d₁ ×ˢ Ω₁) :
            (∫ q, ρ q * V 1 (Fin.cons k e) q * fderiv ℝ φ q (1, 0) ∂ν₁) =
              (∑ j, ∫ q, (∑ i, A i j q * H i k q) *
                fderiv ℝ φ q (0, EuclideanSpace.single j 1) ∂ν₁) -
                ∫ q, S k q * φ q ∂ν₁ := by
          exact (integral_mul_mul_congr_ae (hVone k) ρ
            (fun q => fderiv ℝ φ q (1, 0))).trans (hSeq k φ hφ hφc hφs)
        have hKregular (k) :=
          ih hc₁d₁ (hI₁.trans hreg) hΩ₁ hΩ₁c hΩ₁s
            (V 1 (Fin.cons k e)) (S k) (fun i => H i k) (hKspatial k) (hKweak k)
            (STree k) (hSroot k) (hSweak k) hc₁c hdd₁ hΩ₀ hΩ₀₁
        choose W hWzero _ hWweak using hKregular
        have hUmem : MemLp U 2 ν₀ := (Lp.memLp U).mono_measure (hν₀.trans hν₁)
        let U₀ := hUmem.toLp U
        have hU₀ : U₀ =ᵐ[ν₀] U := hUmem.coeFn_toLp
        have hK₀ (k) : W k 0 e =ᵐ[ν₀] K k :=
          (hWzero k).trans ((hVone k).filter_mono (ae_mono hν₀))
        have hfirst (k) : ∀ᵐ t ∂volume.restrict (Icc c d), DeGiorgi.HasWeakPartialDeriv k
            (fun x => W k 0 e (t, x)) (fun x => U₀ (t, x)) Ω₀ := by
          exact ae_weak_partial_congr_of_ae_prod_eq
            (u := U) (v := U₀) (f := K k) (g := W k 0 e)
            (((hspatial k).filter_mono (ae_mono (hμ₀.trans hμ₁))).mono fun _ ht =>
              DeGiorgi.HasWeakPartialDeriv.restrict hΩ₀ (hsub₀.trans hsub₁) ht)
            hU₀.symm (hK₀ k).symm
        obtain ⟨Y, hYroot, hYone, hYweak⟩ :=
          Dirichlet.WeakDensity.exists_lp_weak_partial_tree_succ_of_weak_partials
            (m + 2) U₀ (fun k => W k 0 e) W (fun _ => rfl) hfirst hWweak
        refine ⟨Y, ?_, ?_, ?_⟩
        · simpa only [hYroot] using hU₀
        · intro k
          simpa only [hYone] using hK₀ k
        · simpa only [Nat.add_assoc, Nat.add_comm 1 2] using hYweak
end DifferentialGeometry.Analysis.Parabolic.Dirichlet

end

end SpatialDerivatives

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet


variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))

private local instance : MeasurableSpace EuStd :=
  WithLp.measurableSpace 2 ((i : Fin (Module.finrank ℝ EuN)) → ℝ)

theorem exists_local_lp_spatial_time_weak_partial_trees_of_weighted_weak_equation
    (m : ℕ)
    {D : TimeInterval.RealTimeInterval} {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I_hs) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I_hs) (M := M) D G.metric)
    {a b : ℝ} (hab : a < b) (hreg : Icc a b ⊆ D.regular)
    (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (U F : Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
    (K : Fin (Module.finrank ℝ EuN) →
      Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
    (hspatial : ∀ k, ∀ᵐ t ∂volume.restrict (Icc a b), DeGiorgi.HasWeakPartialDeriv k
      (fun x => K k (t, x)) (fun x => U (t, x)) Ω)
    (hweak : ∀ φ : ℝ × EuStd → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b ×ˢ Ω →
      (∫ p, Elliptic.densityOnEuclid (G.metric p.1) α p.2 * U p *
        fderiv ℝ φ p (1, 0) ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) =
        (∑ j, ∫ p, (∑ i, Elliptic.weightedInvGramOnEuclid
            (G.metric p.1) α i j p.2 * K i p) *
          fderiv ℝ φ p (0, EuclideanSpace.single j 1)
            ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) -
        ∫ p, F p * φ p ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω))
    (FTree : ∀ j : ℕ, (Fin j → Fin (Module.finrank ℝ EuN)) →
      Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
    (hFroot : FTree 0 (fun i => Fin.elim0 i) = F)
    (hFweak : ∀ j, j < m → ∀ β i, ∀ᵐ t ∂volume.restrict (Icc a b),
      DeGiorgi.HasWeakPartialDeriv i
        (fun x => FTree (j + 1) (Fin.cons i β) (t, x))
        (fun x => FTree j β (t, x)) Ω)
    {c d : ℝ} (hac : a < c) (hdb : d < b)
    {Ω₀ : Set EuStd} (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω) :
    let ν := (volume.restrict (Icc c d)).prod (volume.restrict Ω₀)
    let ρ := fun q : ℝ × EuStd => Elliptic.densityOnEuclid (G.metric q.1) α q.2
    let A := fun i j (q : ℝ × EuStd) =>
      Elliptic.weightedInvGramOnEuclid (G.metric q.1) α i j q.2
    ∃ V RTree : ∀ j : ℕ, (Fin j → Fin (Module.finrank ℝ EuN)) → Lp ℝ 2 ν,
      (V 0 (fun i => Fin.elim0 i) =ᵐ[ν] U) ∧
      (∀ k, V 1 (Fin.cons k (fun i => Fin.elim0 i)) =ᵐ[ν] K k) ∧
      (∀ j, j < m + 2 → ∀ β i, ∀ᵐ t ∂volume.restrict (Icc c d),
        DeGiorgi.HasWeakPartialDeriv i
          (fun x => V (j + 1) (Fin.cons i β) (t, x)) (fun x => V j β (t, x)) Ω₀) ∧
      (∀ j, j < m → ∀ β i, ∀ᵐ t ∂volume.restrict (Icc c d),
        DeGiorgi.HasWeakPartialDeriv i
          (fun x => RTree (j + 1) (Fin.cons i β) (t, x)) (fun x => RTree j β (t, x)) Ω₀) ∧
      (RTree 0 (fun i => Fin.elim0 i) =ᵐ[ν] fun q => (ρ q)⁻¹ *
        ((∑ i, ∑ j, (A i j q * V 2 (Fin.cons j (Fin.cons i (fun k => Fin.elim0 k))) q +
          fderiv ℝ (fun x => A i j (q.1, x)) q.2 (EuclideanSpace.single j 1) * K i q)) +
            F q - fderiv ℝ ρ q (1, 0) * U q)) ∧
      ∀ j, j ≤ m → ∀ β (φ : ℝ × EuStd → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
        HasCompactSupport φ → tsupport φ ⊆ Ioo c d ×ˢ Ω₀ →
        (∫ q, V j β q * fderiv ℝ φ q (1, 0) ∂ν) = -∫ q, RTree j β q * φ q ∂ν := by
  intro ν ρ A
  classical
  have hTwo : (1 : ℝ≥0∞) ≤ 2 := one_le_two
  let e : Fin 0 → Fin (Module.finrank ℝ EuN) := fun i => Fin.elim0 i
  let μ : Measure ℝ := volume.restrict (Icc c d)
  have hI : Icc c d ⊆ Icc a b := Icc_subset_Icc hac.le hdb.le
  have hsub : Ω₀ ⊆ Ω := subset_closure.trans hΩ₀Ω
  have hμ : μ ≤ volume.restrict (Icc a b) := Measure.restrict_mono hI le_rfl
  have hΩ₀c : IsCompact (closure Ω₀) :=
    hΩc.of_isClosed_subset isClosed_closure (hΩ₀Ω.trans subset_closure)
  have hΩ₀s := hΩ₀Ω.trans (subset_closure.trans hΩs)
  obtain ⟨V, hVzero, hVone, hVweak⟩ :=
    exists_local_lp_spatial_weak_partial_tree_of_weighted_weak_equation
      m hG hab hreg α hΩ hΩc hΩs U F K hspatial hweak FTree hFroot hFweak
      hac hdb hΩ₀ hΩ₀Ω
  obtain ⟨H, R, hH, _, hRformula, htime⟩ :=
    exists_local_lp_time_weak_derivative_of_weighted_weak_equation
      hG hab hreg α hΩ hΩc hΩs U F K hspatial hweak hac hdb hΩ₀ hΩ₀Ω
  have hHmatch (i j : Fin (Module.finrank ℝ EuN)) : H i j = V 2 (Fin.cons j (Fin.cons i e)) := by
    apply Sobolev.Euclidean.lp_eq_of_ae_hasWeakPartialDeriv hΩ₀ hTwo j
      (fun t x => K i (t, x)) (H i j) (V 2 (Fin.cons j (Fin.cons i e))) (hH i j)
    filter_upwards [hVweak 1 (Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_add_left 2 m))
        (Fin.cons i e) j,
      Measure.ae_ae_of_ae_prod (hVone i)] with t ht he
    exact ht.congr_ae he Filter.EventuallyEq.rfl
  obtain ⟨F₀, hF₀eq, hF₀weak⟩ :=
    Dirichlet.WeakDensity.exists_lp_weak_partial_tree_restrict hμ hΩ₀ hsub m FTree hFweak
  have hFroot' : FTree 0 e = F := hFroot
  have hF₀root : F₀ 0 e =ᵐ[ν] F := by
    simpa only [hFroot'] using hF₀eq 0 e
  let O : Set EuStd := toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target
  have hO : IsOpen O := (toEuclidean (E := EuN)).toHomeomorph.isOpenMap _ isOpen_interior
  have hOt : O ⊆ Elliptic.chartTargetEuclid (I := I_hs) α := image_mono interior_subset
  have hAsmooth (i j : Fin (Module.finrank ℝ EuN)) : ContDiffOn ℝ (⊤ : ℕ∞) (A i j) (D.regular ×ˢ O) :=
    Dirichlet.weightedInvGramOnEuclid_family_contDiffOn hG Subset.rfl α Subset.rfl i j
  have hρsmooth : ContDiffOn ℝ (⊤ : ℕ∞) ρ (D.regular ×ˢ O) :=
    (Dirichlet.densityOnEuclid_family_contDiffOn hG Subset.rfl α).mono
      (prod_mono Subset.rfl hOt)
  have hρne (q : ℝ × EuStd) (hq : q ∈ D.regular ×ˢ O) : ρ q ≠ 0 :=
    (Elliptic.densityOnEuclid_pos (G.metric q.1) α (hOt hq.2)).ne'
  have hRformulaV : R =ᵐ[ν] fun q => (ρ q)⁻¹ *
      ((∑ i, ∑ j, (A i j q * V 2 (Fin.cons j (Fin.cons i e)) q +
        fderiv ℝ (fun x => A i j (q.1, x)) q.2 (EuclideanSpace.single j 1) *
          V 1 (Fin.cons i e) q)) + F₀ 0 e q - fderiv ℝ ρ q (1, 0) * V 0 e q) := by
    filter_upwards [hRformula, hVzero, ae_all_iff.mpr hVone, hF₀root] with q hq hu hk hf
    simpa only [hHmatch, ← hu, ← hk, ← hf] using hq
  obtain ⟨RTree, hRroot, hRweak⟩ :=
    Dirichlet.WeakDensity.exists_lp_weak_partial_tree_of_weighted_divergence_source
      hTwo D.regular_isOpen isCompact_Icc (hI.trans hreg) hO hΩ₀ hΩ₀c hΩ₀s m
      ρ A hρsmooth hρne hAsmooth V F₀ R hVweak hF₀weak hRformulaV
  have htimeRoot (φ : ℝ × EuStd → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioo c d ×ˢ Ω₀) :
      (∫ q, V 0 (fun i => Fin.elim0 i) q * fderiv ℝ φ q (1, 0) ∂ν) =
        -∫ q, RTree 0 (fun i => Fin.elim0 i) q * φ q ∂ν := by
    rw [hRroot]
    calc
      _ = ∫ q, U q * fderiv ℝ φ q (1, 0) ∂ν := by
        apply integral_congr_ae
        filter_upwards [hVzero] with q hq
        rw [hq]
      _ = _ := htime φ hφ hφc hφs
  refine ⟨V, RTree, hVzero, hVone, hVweak, hRweak, ?_, ?_⟩
  · simpa only [hRroot, hHmatch] using hRformula
  · exact Sobolev.Euclidean.integral_fderiv_prod_left_eq_neg_of_finite_weak_partial_trees
      (Z := ℝ) (μ := μ) (W := Ioo c d) m (1 : ℝ)
      (fun j β q => V j β q) (fun j β q => RTree j β q)
      (fun j _ β => (Lp.memLp (V j β)).locallyIntegrable hTwo)
      (fun j _ β => (Lp.memLp (RTree j β)).locallyIntegrable hTwo)
      (fun j hj => hVweak j (hj.trans_le (Nat.le_add_right m 2))) hRweak htimeRoot

end DifferentialGeometry.Analysis.Parabolic.Dirichlet
