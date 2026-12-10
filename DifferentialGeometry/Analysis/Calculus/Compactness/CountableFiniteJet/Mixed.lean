module

public import DifferentialGeometry.Analysis.Calculus.Compactness.FiniteJet
public import DifferentialGeometry.Topology.Sequences.DiagonalSubsequence
public import Mathlib.Basic.Countable.Defs
public import DifferentialGeometry.Analysis.Calculus.MapConvergence.Derivative

public section
section

set_option autoImplicit false
noncomputable section
open Filter Topology

namespace DifferentialGeometry.Analysis.Calculus.Compactness.CountableFiniteJet

universe u v

theorem exists_countable_family_finite_order_subsequence
    (E : ℕ → Type u) (F : ℕ → Type v)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (E i)] [∀ i, FiniteDimensional ℝ (F i)]
    (U : ∀ i, Set (E i)) (hU : ∀ i, IsOpen (U i)) (p : ℕ → ℕ)
    (f : ∀ i, ℕ → E i → F i)
    (hf : ∀ i k, ContDiffOn ℝ ((p i + 1 : ℕ) : WithTop ℕ∞) (f i k) (U i))
    (hjets : ∀ i q, q ≤ p i + 1 → ∀ S : Set (E i), IsCompact S → S ⊆ U i →
      ∃ C : ℝ, ∀ᶠ k in atTop, ∀ x ∈ S, ‖iteratedFDeriv ℝ q (f i k) x‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (fLimit : ∀ i, E i → F i), StrictMono φ ∧ ∀ i,
      ContDiffOn ℝ (p i : WithTop ℕ∞) (fLimit i) (U i) ∧
      ∀ S : Set (E i), IsCompact S → S ⊆ U i →
        MapConvergence.MapCPConvergenceOn S (p i) (fun k => f i (φ k)) (fLimit i) := by
  classical
  have hextract (i : ℕ) (σ : {σ : ℕ → ℕ // StrictMono σ}) :
      ∃ (ρ : ℕ → ℕ) (L : E i → F i), StrictMono ρ ∧
        ContDiffOn ℝ (p i : WithTop ℕ∞) L (U i) ∧
        ∀ S : Set (E i), IsCompact S → S ⊆ U i →
          MapConvergence.MapCPConvergenceOn S (p i) (fun k => f i (σ.1 (ρ k))) L := by
    apply exists_finite_order_subseq_on_of_eventually_bounded (hU i) (p i)
      (fun k => f i (σ.1 k)) (fun k => hf i (σ.1 k))
    intro r hr S hS hSU
    obtain ⟨C, hC⟩ := hjets i r hr S hS hSU
    exact ⟨C, hC.filter_mono σ.2.tendsto_atTop⟩
  choose ρ L hρ hL hconv using hextract
  let q : ℕ → {σ : ℕ → ℕ // StrictMono σ} :=
    fun n => Nat.rec ⟨id, strictMono_id⟩
      (fun i σ => ⟨σ.1 ∘ ρ i σ, σ.2.comp (hρ i σ)⟩) n
  have hnest (i : ℕ) : Set.range (q (i + 1)).1 ⊆ Set.range (q i).1 := by
    rintro _ ⟨k, rfl⟩
    exact ⟨ρ i (q i) k, rfl⟩
  obtain ⟨φ, hφ, htail⟩ :=
    Topology.Sequences.exists_strictMono_diagonal_of_nested_ranges
      (fun i => (q i).1) (fun i => (q i).2) hnest
  refine ⟨φ, fun i => L i (q i), hφ, fun i => ⟨hL i (q i), ?_⟩⟩
  intro S hS hSU
  have hc := hconv i (q i) S hS hSU
  change MapConvergence.MapCPConvergenceOn S (p i) (fun k => f i ((q (i + 1)).1 k)) _ at hc
  obtain ⟨r, hr, heq⟩ := htail (i + 1)
  have hc' := hc.comp_subseq hr
  intro ε hε
  obtain ⟨N, hN⟩ := hc' ε hε
  refine ⟨i + 1 + N, fun k hk j hj x hx => ?_⟩
  have hk' : N ≤ k - (i + 1) := by omega
  have hb := hN (k - (i + 1)) hk' j hj x hx
  have hi : i + 1 ≤ k := by omega
  have heq' : φ k = (q (i + 1)).1 (r (k - (i + 1))) := by
    simpa only [Nat.add_sub_of_le hi] using heq (k - (i + 1))
  change MapConvergence.mapDerivNorm j (f i (φ k)) (L i (q i)) x ≤ ε
  rw [heq']
  exact hb

theorem exists_countable_family_finite_order_bilinear_limits
    (E : ℕ → Type u)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    (U : ∀ i, Set (E i)) (hU : ∀ i, IsOpen (U i)) (p : ℕ → ℕ)
    (g : ∀ i, ℕ → E i → E i →L[ℝ] E i →L[ℝ] ℝ)
    (hg : ∀ i k, ContDiffOn ℝ ((p i + 1 : ℕ) : WithTop ℕ∞) (g i k) (U i))
    (hjets : ∀ i q, q ≤ p i + 1 → ∀ S : Set (E i), IsCompact S → S ⊆ U i →
      ∃ C : ℝ, ∀ᶠ k in atTop, ∀ x ∈ S, ‖iteratedFDeriv ℝ q (g i k) x‖ ≤ C)
    (lower upper : ℕ → ℝ)
    (hsymm : ∀ i, ∀ᶠ k in atTop, ∀ x ∈ U i, ∀ v w,
      g i k x v w = g i k x w v)
    (helliptic : ∀ i, ∀ᶠ k in atTop, ∀ x ∈ U i, ∀ v,
      lower i * ‖v‖ ^ 2 ≤ g i k x v v ∧ g i k x v v ≤ upper i * ‖v‖ ^ 2) :
    ∃ (φ : ℕ → ℕ) (gLimit : ∀ i, E i → E i →L[ℝ] E i →L[ℝ] ℝ),
      StrictMono φ ∧ ∀ i,
      ContDiffOn ℝ (p i : WithTop ℕ∞) (gLimit i) (U i) ∧
      (∀ S : Set (E i), IsCompact S → S ⊆ U i →
        MapConvergence.MapCPConvergenceOn S (p i) (fun k => g i (φ k)) (gLimit i)) ∧
      (∀ x ∈ U i, ∀ v w, gLimit i x v w = gLimit i x w v) ∧
      (∀ x ∈ U i, ∀ v,
        lower i * ‖v‖ ^ 2 ≤ gLimit i x v v ∧ gLimit i x v v ≤ upper i * ‖v‖ ^ 2) := by
  obtain ⟨φ, gLimit, hφ, hlimit⟩ :=
    exists_countable_family_finite_order_subsequence E (fun i => E i →L[ℝ] E i →L[ℝ] ℝ)
      U hU p g hg hjets
  refine ⟨φ, gLimit, hφ, fun i => ⟨(hlimit i).1, (hlimit i).2, ?_, ?_⟩⟩
  · intro x hx v w
    have htend := (MapConvergence.tendstoUniformlyOn_of_cPConvergence
      (((hlimit i).2 {x} isCompact_singleton (Set.singleton_subset_iff.mpr hx)).mono_order
        (Nat.zero_le (p i)))).tendsto_at rfl
    have hcont : ∀ a b : E i, Continuous (fun c : E i →L[ℝ] E i →L[ℝ] ℝ => c a b) := by
      intro a b; fun_prop
    have he := (hsymm i).filter_mono hφ.tendsto_atTop
    exact tendsto_nhds_unique (((hcont v w).tendsto _).comp htend)
      ((((hcont w v).tendsto _).comp htend).congr'
        (he.mono fun _ hk => (hk x hx v w).symm))
  · intro x hx v
    have htend := (MapConvergence.tendstoUniformlyOn_of_cPConvergence
      (((hlimit i).2 {x} isCompact_singleton (Set.singleton_subset_iff.mpr hx)).mono_order
        (Nat.zero_le (p i)))).tendsto_at rfl
    have hcont : Continuous (fun c : E i →L[ℝ] E i →L[ℝ] ℝ => c v v) := by fun_prop
    have heval := (hcont.tendsto _).comp htend
    have he := (helliptic i).filter_mono hφ.tendsto_atTop
    exact ⟨ge_of_tendsto heval (he.mono fun _ hk => (hk x hx v).1),
      le_of_tendsto heval (he.mono fun _ hk => (hk x hx v).2)⟩

end DifferentialGeometry.Analysis.Calculus.Compactness.CountableFiniteJet
end
end

section

set_option autoImplicit false

noncomputable section
open Filter Topology
open scoped ContDiff

namespace DifferentialGeometry.Analysis.Calculus.Compactness.CountableFiniteJet

universe u v

theorem exists_countable_family_finite_order_subsequence_of_eventual_regularity
    (E : ℕ → Type u) (F : ℕ → Type v)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (E i)] [∀ i, FiniteDimensional ℝ (F i)]
    (U : ∀ i, Set (E i)) (hU : ∀ i, IsOpen (U i)) (p : ℕ → ℕ)
    (f : ∀ i, ℕ → E i → F i)
    (hf : ∀ i, ∀ᶠ k in atTop,
      ContDiffOn ℝ ((p i + 1 : ℕ) : ℕ∞ω) (f i k) (U i))
    (hjets : ∀ i q, q ≤ p i + 1 → ∀ S : Set (E i), IsCompact S → S ⊆ U i →
      ∃ C : ℝ, ∀ᶠ k in atTop, ∀ x ∈ S, ‖iteratedFDeriv ℝ q (f i k) x‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (fLimit : ∀ i, E i → F i), StrictMono φ ∧ ∀ i,
      ContDiffOn ℝ (p i : ℕ∞ω) (fLimit i) (U i) ∧
      ∀ S : Set (E i), IsCompact S → S ⊆ U i →
        MapConvergence.MapCPConvergenceOn S (p i) (fun k => f i (φ k)) (fLimit i) := by
  classical
  let f' (i k : ℕ) : E i → F i :=
    if ContDiffOn ℝ ((p i + 1 : ℕ) : ℕ∞ω) (f i k) (U i) then f i k else 0
  have hf' (i k : ℕ) : ContDiffOn ℝ ((p i + 1 : ℕ) : ℕ∞ω) (f' i k) (U i) := by
    dsimp only [f']
    split_ifs with h
    · exact h
    · exact contDiffOn_const
  have hjets' : ∀ i q, q ≤ p i + 1 → ∀ S : Set (E i), IsCompact S → S ⊆ U i →
      ∃ C : ℝ, ∀ᶠ k in atTop, ∀ x ∈ S, ‖iteratedFDeriv ℝ q (f' i k) x‖ ≤ C := by
    intro i q hq S hS hSU
    obtain ⟨C, hC⟩ := hjets i q hq S hS hSU
    refine ⟨C, ?_⟩
    filter_upwards [hf i, hC] with k hk hc
    simpa only [f', ite_eq_left hk] using hc
  obtain ⟨φ, fLimit, hφ, hlimit⟩ :=
    exists_countable_family_finite_order_subsequence E F U hU p f' hf' hjets'
  refine ⟨φ, fLimit, hφ, fun i => ⟨(hlimit i).1, ?_⟩⟩
  intro S hS hSU ε hε
  obtain ⟨N, hN⟩ := (hlimit i).2 S hS hSU ε hε
  obtain ⟨Nreg, hNreg⟩ := eventually_atTop.mp (hφ.tendsto_atTop (hf i))
  refine ⟨max N Nreg, fun k hk q hq x hx => ?_⟩
  have hb := hN k ((le_max_left _ _).trans hk) q hq x hx
  have hreg : ContDiffOn ℝ ((p i + 1 : ℕ) : ℕ∞ω) (f i (φ k)) (U i) :=
    hNreg k ((le_max_right _ _).trans hk)
  have heq : f' i (φ k) = f i (φ k) := by
    dsimp only [f']
    exact ite_eq_left hreg
  change MapConvergence.mapDerivNorm q (f' i (φ k)) (fLimit i) x ≤ ε at hb
  rwa [heq] at hb

end DifferentialGeometry.Analysis.Calculus.Compactness.CountableFiniteJet
end
end

section

set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped ContDiff
namespace DifferentialGeometry.Analysis.Calculus.Compactness.CountableFiniteJet
universe u v w

theorem exists_countable_indexed_finite_order_subsequence_of_eventual_regularity
    {ι : Type w} [Countable ι]
    (E : ι → Type u) (F : ι → Type v)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (E i)] [∀ i, FiniteDimensional ℝ (F i)]
    (U : ∀ i, Set (E i)) (hU : ∀ i, IsOpen (U i)) (p : ι → ℕ)
    (f : ∀ i, ℕ → E i → F i)
    (hf : ∀ i, ∀ᶠ k in atTop,
      ContDiffOn ℝ ((p i + 1 : ℕ) : ℕ∞ω) (f i k) (U i))
    (hjets : ∀ i q, q ≤ p i + 1 → ∀ S : Set (E i), IsCompact S → S ⊆ U i →
      ∃ C : ℝ, ∀ᶠ k in atTop, ∀ x ∈ S, ‖iteratedFDeriv ℝ q (f i k) x‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (fLimit : ∀ i, E i → F i), StrictMono φ ∧ ∀ i,
      ContDiffOn ℝ (p i : ℕ∞ω) (fLimit i) (U i) ∧
      ∀ S : Set (E i), IsCompact S → S ⊆ U i →
        MapConvergence.MapCPConvergenceOn S (p i) (fun k => f i (φ k)) (fLimit i) := by
  classical
  rcases isEmpty_or_nonempty ι with hempty | hnonempty
  · let : IsEmpty ι := hempty
    exact ⟨id, (fun _ _ => 0), strictMono_id, fun i => isEmptyElim i⟩
  · let : Nonempty ι := hnonempty
    obtain ⟨enumerate, henum⟩ := exists_surjective_nat ι
    obtain ⟨φ, g, hφ, hg⟩ :=
      exists_countable_family_finite_order_subsequence_of_eventual_regularity
        (fun j => E (enumerate j)) (fun j => F (enumerate j))
        (fun j => U (enumerate j)) (fun j => hU (enumerate j))
        (fun j => p (enumerate j)) (fun j => f (enumerate j))
        (fun j => hf (enumerate j)) (fun j => hjets (enumerate j))
    have hex (i : ι) : ∃ gᵢ : E i → F i,
        ContDiffOn ℝ (p i : ℕ∞ω) gᵢ (U i) ∧
        ∀ S : Set (E i), IsCompact S → S ⊆ U i →
          MapConvergence.MapCPConvergenceOn S (p i) (fun k => f i (φ k)) gᵢ := by
      obtain ⟨j, rfl⟩ := henum i
      exact ⟨g j, hg j⟩
    choose fLimit hlimit using hex
    exact ⟨φ, fLimit, hφ, hlimit⟩

end DifferentialGeometry.Analysis.Calculus.Compactness.CountableFiniteJet
end
end


set_option autoImplicit false
noncomputable section
open Filter Topology Set
namespace DifferentialGeometry.Analysis.Calculus.Compactness.CountableFiniteJet
universe u

theorem exists_mixed_finite_order_subsequence_with_prescribed_limits
    {ι κ : Type*} {E F : Type u} [Countable ι] [Countable κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (m n : ℕ) {U : ι → Set E} {V : κ → Set E}
    (hU : ∀ i, IsOpen (U i)) (hV : ∀ j, IsOpen (V j))
    (B : ι → ℕ → E → F) (Φ : κ → ℕ → E → E) (T : κ → E → E)
    (hB : ∀ i, ∀ᶠ k in atTop, ContDiffOn ℝ (m + 1 : ℕ) (B i k) (U i))
    (hΦ : ∀ j, ∀ᶠ k in atTop, ContDiffOn ℝ (n + 1 : ℕ) (Φ j k) (V j))
    (hbB : ∀ i (D : Set E), IsCompact D → D ⊆ U i → ∀ r : ℕ, r ≤ m + 1 →
      ∃ M : ℝ, ∀ᶠ k in atTop, ∀ x ∈ D, ‖iteratedFDeriv ℝ r (B i k) x‖ ≤ M)
    (hbΦ : ∀ j (D : Set E), IsCompact D → D ⊆ V j → ∀ r : ℕ, r ≤ n + 1 →
      ∃ M : ℝ, ∀ᶠ k in atTop, ∀ x ∈ D, ‖iteratedFDeriv ℝ r (Φ j k) x‖ ≤ M)
    (hT : ∀ j x, x ∈ V j → Tendsto (fun k => Φ j k x) atTop (𝓝 (T j x))) :
    ∃ (σ : ℕ → ℕ) (b : ι → E → F), StrictMono σ ∧
      (∀ i, ContDiffOn ℝ m (b i) (U i) ∧
        ∀ D : Set E, IsCompact D → D ⊆ U i →
          MapConvergence.MapCPConvergenceOn D m (fun k => B i (σ k)) (b i)) ∧
      (∀ j, ContDiffOn ℝ n (T j) (V j) ∧
        ∀ D : Set E, IsCompact D → D ⊆ V j →
          MapConvergence.MapCPConvergenceOn D n (fun k => Φ j (σ k)) (T j)) := by
  let G : ι ⊕ κ → Type u := Sum.elim (fun _ => F) (fun _ => E)
  let : ∀ i, NormedAddCommGroup (G i) := fun i => match i with
    | .inl _ => (inferInstance : NormedAddCommGroup F)
    | .inr _ => (inferInstance : NormedAddCommGroup E)
  let : ∀ i, NormedSpace ℝ (G i) := fun i => match i with
    | .inl _ => (inferInstance : NormedSpace ℝ F)
    | .inr _ => (inferInstance : NormedSpace ℝ E)
  let : ∀ i, FiniteDimensional ℝ (G i) := fun i => match i with
    | .inl _ => (inferInstance : FiniteDimensional ℝ F)
    | .inr _ => (inferInstance : FiniteDimensional ℝ E)
  let W : ι ⊕ κ → Set E := Sum.elim U V
  let r : ι ⊕ κ → ℕ := Sum.elim (fun _ => m) (fun _ => n)
  let Ψ : ∀ i : ι ⊕ κ, ℕ → E → G i := fun i => match i with
    | .inl j => B j
    | .inr j => Φ j
  have hW : ∀ i, IsOpen (W i) := by intro i; cases i with
    | inl i => exact hU i
    | inr j => exact hV j
  have hΨ : ∀ i, ∀ᶠ k in atTop, ContDiffOn ℝ (r i + 1 : ℕ) (Ψ i k) (W i) := by
    intro i; cases i with
    | inl i => exact hB i
    | inr j => exact hΦ j
  have hbΨ : ∀ i (D : Set E), IsCompact D → D ⊆ W i → ∀ l : ℕ, l ≤ r i + 1 →
      ∃ M : ℝ, ∀ᶠ k in atTop, ∀ x ∈ D, ‖iteratedFDeriv ℝ l (Ψ i k) x‖ ≤ M := by
    intro i; cases i with
    | inl i => exact hbB i
    | inr j => exact hbΦ j
  obtain ⟨σ, g, hσ, hg⟩ :=
    exists_countable_indexed_finite_order_subsequence_of_eventual_regularity
      (fun _ : ι ⊕ κ => E) G W hW r Ψ hΨ
      (fun i q hq D hD hDW => hbΨ i D hD hDW q hq)
  refine ⟨σ, fun i => g (.inl i), hσ, fun i => hg (.inl i), fun j => ?_⟩
  have heq : Set.EqOn (T j) (g (.inr j)) (V j) := by
    intro x hx
    have hlimit := (MapConvergence.tendstoUniformlyOn_of_cPConvergence
      (((hg (.inr j)).2 {x} isCompact_singleton (Set.singleton_subset_iff.mpr hx)).mono_order
        (Nat.zero_le n))).tendsto_at (Set.mem_singleton x)
    exact tendsto_nhds_unique ((hT j x hx).comp hσ.tendsto_atTop) hlimit
  refine ⟨(hg (.inr j)).1.congr (fun x hx => heq hx), ?_⟩
  intro D hD hDV
  exact ((hg (.inr j)).2 D hD hDV).congr (hV j) hDV
    (fun _ _ _ => rfl) heq

end DifferentialGeometry.Analysis.Calculus.Compactness.CountableFiniteJet
