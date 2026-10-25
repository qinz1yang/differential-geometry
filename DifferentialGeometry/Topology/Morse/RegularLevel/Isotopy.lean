import DifferentialGeometry.Topology.Morse.RegularLevel.Sublevel
import DifferentialGeometry.Topology.Morse.RegularLevel.VectorField
import DifferentialGeometry.Topology.Morse.RegularLevel.SublevelIsotopy

namespace DifferentialGeometry.Topology.Morse

open _root_.Manifold Set Filter DifferentialGeometry.Analysis.ODE
open scoped _root_.Manifold ContDiff _root_.Topology Filter

noncomputable section

variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]

theorem exists_relDiffeomorph_sublevel_of_regularFamily
    (I : ModelWithCorners ℝ (MorseModel (m + 1)) H) [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M] [SigmaCompactSpace M]
    [CompleteSpace (MorseModel (m + 1))]
    (F : M → ℝ → ℝ)
    (hF : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun q : M × ℝ => F q.1 q.2))
    (ε₀ : ℝ) (hε₀ : 0 < ε₀)
    (hstrip : IsCompact {q : M × ℝ | |F q.1 q.2| ≤ 2 * ε₀ ∧ q.2 ∈ Set.Icc 0 1})
    (hreg : ∀ q : M × ℝ, |F q.1 q.2| ≤ 2 * ε₀ → q.2 ∈ Set.Icc 0 1 →
      ¬ IsCriticalPointAt I (fun x : M => F x q.2) q.1)
    (D : Set M) (hDcl : IsClosed D)
    (hDsep : ∀ x : M, x ∈ D → ∀ s : ℝ, s ∈ Set.Icc 0 1 → 2 * ε₀ < |F x s|)
    (hDsign : ∀ x : M, x ∈ D → (F x 0 ≤ 0 ↔ F x 1 ≤ 0)) :
    ∃ (Φ Ψ : M → M),
      ContMDiff I I (↑(⊤ : ℕ∞) : WithTop ℕ∞) Φ ∧
      ContMDiff I I (↑(⊤ : ℕ∞) : WithTop ℕ∞) Ψ ∧
      (∀ x : M, x ∈ D → Φ x = x ∧ Ψ x = x) ∧
      (∀ x : M, F x 0 ≤ 0 → F (Φ x) 1 ≤ 0) ∧
      (∀ y : M, F y 1 ≤ 0 → F (Ψ y) 0 ≤ 0) ∧
      (∀ x : M, F x 0 = 0 → F (Φ x) 1 = 0) ∧
      (∀ y : M, F y 1 = 0 → F (Ψ y) 0 = 0) ∧
      (∀ x : M, F x 0 < 0 → F (Φ x) 1 < 0) ∧
      (∀ y : M, F y 1 < 0 → F (Ψ y) 0 < 0) ∧
      (∀ x : M, F x 0 ≤ 0 → Ψ (Φ x) = x) ∧
      (∀ y : M, F y 1 ≤ 0 → Φ (Ψ y) = y) := by
  exact exists_relative_sublevel_isotopy_of_regular_homotopy (I := I) F hF ε₀ hε₀ hstrip hreg
    D hDcl hDsep hDsign

theorem regularFamilySliceSmooth
    (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
    (F : M → ℝ → ℝ)
    (hF : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun q : M × ℝ => F q.1 q.2)) (s : ℝ) :
    ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => F x s) := by
  exact hF.comp (contMDiff_id.prodMk contMDiff_const)

theorem regularFamilySliceRegular
    (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
    (F : M → ℝ → ℝ) (ε₀ : ℝ) (hε₀ : 0 < ε₀)
    (hreg : ∀ q : M × ℝ, |F q.1 q.2| ≤ 2 * ε₀ → q.2 ∈ Set.Icc 0 1 →
      ¬ IsCriticalPointAt I (fun x : M => F x q.2) q.1)
    (s : ℝ) (hs : s = 0 ∨ s = 1) :
    ∀ x : M, F x s = 0 → ¬ IsCriticalPointAt I (fun x : M => F x s) x := by
  intro x hx
  exact hreg (x, s) (by
    simpa [hx] using (mul_nonneg (by norm_num) (le_of_lt hε₀) : (0 : ℝ) ≤ 2 * ε₀)) (by
      rcases hs with rfl | rfl <;> norm_num)

theorem exists_diffeomorph_sublevel_of_regularFamily
    (I : ModelWithCorners ℝ (MorseModel (m + 1)) H) [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M] [SigmaCompactSpace M]
    [CompleteSpace (MorseModel (m + 1))]
    (F : M → ℝ → ℝ)
    (hF : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun q : M × ℝ => F q.1 q.2))
    (ε₀ : ℝ) (hε₀ : 0 < ε₀)
    (hstrip : IsCompact {q : M × ℝ | |F q.1 q.2| ≤ 2 * ε₀ ∧ q.2 ∈ Set.Icc 0 1})
    (hreg : ∀ q : M × ℝ, |F q.1 q.2| ≤ 2 * ε₀ → q.2 ∈ Set.Icc 0 1 →
      ¬ IsCriticalPointAt I (fun x : M => F x q.2) q.1)
    (D : Set M) (hDcl : IsClosed D)
    (hDsep : ∀ x : M, x ∈ D → ∀ s : ℝ, s ∈ Set.Icc 0 1 → 2 * ε₀ < |F x s|)
    (hDsign : ∀ x : M, x ∈ D → (F x 0 ≤ 0 ↔ F x 1 ≤ 0))
    (hf₀ : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => F x 0) :=
      regularFamilySliceSmooth I F hF 0)
    (hreg₀ : ∀ x : M, F x 0 = 0 → ¬ IsCriticalPointAt I (fun x : M => F x 0) x :=
      regularFamilySliceRegular I F ε₀ hε₀ hreg 0 (Or.inl rfl))
    (hf₁ : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => F x 1) :=
      regularFamilySliceSmooth I F hF 1)
    (hreg₁ : ∀ x : M, F x 1 = 0 → ¬ IsCriticalPointAt I (fun x : M => F x 1) x :=
      regularFamilySliceRegular I F ε₀ hε₀ hreg 1 (Or.inr rfl))
    (hcs₁ : ChartedSpace (MorseHalfSpace m) (SublevelSpace (fun x : M => F x 0) 0) :=
      manifoldSublevelChartedSpace I (fun x : M => F x 0) 0 hf₀ hreg₀)
    (hcs₂ : ChartedSpace (MorseHalfSpace m) (SublevelSpace (fun x : M => F x 1) 0) :=
      manifoldSublevelChartedSpace I (fun x : M => F x 1) 0 hf₁ hreg₁)
    (hchart₁ : ∀ y : SublevelSpace (fun x : M => F x 0) 0, hcs₁.chartAt y =
      (if h : (fun x : M => F x 0) y.1 = 0 then manifoldSublevelBoundaryChart I
          (fun x : M => F x 0) 0 y h hf₀ hreg₀
        else manifoldSublevelInteriorChart I (fun x : M => F x 0) 0 y
          (lt_of_le_of_ne (show (fun x : M => F x 0) y.1 ≤ 0 from y.2) h) hf₀) := by
      intro y
      rfl)
    (hchart₂ : ∀ y : SublevelSpace (fun x : M => F x 1) 0, hcs₂.chartAt y =
      (if h : (fun x : M => F x 1) y.1 = 0 then manifoldSublevelBoundaryChart I
          (fun x : M => F x 1) 0 y h hf₁ hreg₁
        else manifoldSublevelInteriorChart I (fun x : M => F x 1) 0 y
          (lt_of_le_of_ne (show (fun x : M => F x 1) y.1 ≤ 0 from y.2) h) hf₁) := by
      intro y
      rfl) :
    Nonempty (@Diffeomorph ℝ _ (MorseModel (m + 1)) _ _ (MorseModel (m + 1)) _ _
      (MorseHalfSpace m) _ (MorseHalfSpace m) _ (morseModelWithCornersHalfSpace m)
      (morseModelWithCornersHalfSpace m)
      (SublevelSpace (fun x : M => F x 0) 0) _ hcs₁
      (SublevelSpace (fun x : M => F x 1) 0) _ hcs₂ (⊤ : ℕ∞)) := by
  classical
  let _ := hcs₁
  let _ := hcs₂
  rcases exists_relDiffeomorph_sublevel_of_regularFamily (I := I) F hF ε₀ hε₀ hstrip hreg D hDcl
    hDsep hDsign with
    ⟨Φ, Ψ, hΦsm, hΨsm, hDfix, hsub_fwd, hsub_back, hbnd_fwd, hbnd_back,
      hstrict_fwd, hstrict_back, hinv_fwd, hinv_back⟩
  let toFun : SublevelSpace (fun x : M => F x 0) 0 → SublevelSpace (fun x : M => F x 1) 0 :=
    fun x => ⟨Φ x.1, hsub_fwd x.1 x.2⟩
  let invFun : SublevelSpace (fun x : M => F x 1) 0 → SublevelSpace (fun x : M => F x 0) 0 :=
    fun y => ⟨Ψ y.1, hsub_back y.1 y.2⟩
  let e : SublevelSpace (fun x : M => F x 0) 0 ≃ SublevelSpace (fun x : M => F x 1) 0 := by
    refine { toFun := toFun, invFun := invFun, left_inv := ?_, right_inv := ?_ }
    · intro x
      apply Subtype.ext
      exact hinv_fwd x.1 x.2
    · intro y
      apply Subtype.ext
      exact hinv_back y.1 y.2
  let d : @Diffeomorph ℝ _ (MorseModel (m + 1)) _ _ (MorseModel (m + 1)) _ _
      (MorseHalfSpace m) _ (MorseHalfSpace m) _ (morseModelWithCornersHalfSpace m)
      (morseModelWithCornersHalfSpace m)
      (SublevelSpace (fun x : M => F x 0) 0) _ hcs₁
      (SublevelSpace (fun x : M => F x 1) 0) _ hcs₂ (⊤ : ℕ∞) := by
    refine { toEquiv := e, contMDiff_toFun := ?_, contMDiff_invFun := ?_ }
    · change ContMDiff _ _ _ toFun
      exact contMDiff_manifoldSublevelMap (I := I)
        (fun x : M => F x 0) (fun x : M => F x 1) 0 0 hf₀ hf₁ hreg₀ hreg₁
        Φ hΦsm hsub_fwd hbnd_fwd hstrict_fwd
        (hcs₁ := hcs₁) (hcs₂ := hcs₂) (hchart₁ := hchart₁) (hchart₂ := hchart₂)
    · change ContMDiff _ _ _ invFun
      exact contMDiff_manifoldSublevelMap (I := I)
        (fun x : M => F x 1) (fun x : M => F x 0) 0 0 hf₁ hf₀ hreg₁ hreg₀
        Ψ hΨsm hsub_back hbnd_back hstrict_back
        (hcs₁ := hcs₂) (hcs₂ := hcs₁) (hchart₁ := hchart₂) (hchart₂ := hchart₁)
  exact ⟨d⟩
end
end DifferentialGeometry.Topology.Morse
