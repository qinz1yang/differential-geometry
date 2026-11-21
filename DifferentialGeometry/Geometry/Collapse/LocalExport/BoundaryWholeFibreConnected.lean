module

public import DifferentialGeometry.Geometry.Fibration.CircleSlimLocalTriviality

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Topology Manifold
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

section Connected

variable {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [LocallyCompactSpace M] [SecondCountableTopology M]

theorem connected_adjusted_level_of_isotopy
    (hdim : Module.finrank ℝ F < Module.finrank ℝ E)
    {U : Set M} (hU : IsOpen U) {η g : M → F}
    (hη : ContMDiffOn I 𝓘(ℝ, F) ∞ η U) (hg : ContMDiffOn I 𝓘(ℝ, F) ∞ g U) {a : F} {ℓ : ℝ}
    (hℓ : 1 ≤ ℓ) (ha : ‖a‖ < 4 * ℓ) (hgη : ∀ y ∈ U, ‖g y - η y‖ < 1 / 800) (ν : M → E → ℝ)
    {c K : ℝ} (hc : 0 ≤ c) (hcK : c * K < 1)
    (hright : ∀ y ∈ U, ∃ R : F →L[ℝ] E,
      (show E →L[ℝ] F from mfderiv I 𝓘(ℝ, F) η y).comp R = ContinuousLinearMap.id ℝ F ∧
        ∀ w, ν y (R w) ≤ K * ‖w‖)
    (hDg : ∀ y ∈ U, ∀ v : E, ‖(show E →L[ℝ] F from mfderiv I 𝓘(ℝ, F) g y) v -
      (show E →L[ℝ] F from mfderiv I 𝓘(ℝ, F) η y) v‖ ≤ c * ν y v)
    (hQ : IsCompact {y | y ∈ U ∧ ‖η y‖ ≤ 401 / 100 * ℓ})
    (hconn : IsConnected {y | y ∈ U ∧ η y = a}) :
    IsConnected {y | y ∈ U ∧ g y = a} := by
  obtain ⟨S, _, _, _, ι₀, ι₁, h₀, h₁, r₀, r₁⟩ :=
    exists_embedding_pair_level_on_open hdim hU hη hg hℓ ha hgη ν hc hcK hright hDg hQ
  have h0pre : IsPreconnected (range ι₀) := by rw [r₀]; exact hconn.isPreconnected
  have hS : IsPreconnected (univ : Set S) := by
    rw [← image_univ] at h0pre
    exact h₀.isEmbedding.toIsInducing.isPreconnected_image.mp h0pre
  have h1pre : IsPreconnected (range ι₁) := by
    rw [← image_univ]
    exact hS.image ι₁ h₁.contMDiff.continuous.continuousOn
  obtain ⟨p, hp⟩ := hconn.nonempty
  have hSne : Nonempty S := by
    have : p ∈ range ι₀ := by rw [r₀]; exact hp
    obtain ⟨s, -⟩ := this
    exact ⟨s⟩
  rw [← r₁]
  exact ⟨range_nonempty ι₁, h1pre⟩

theorem exists_embedding_adjusted_level
    (hdim : Module.finrank ℝ F < Module.finrank ℝ E)
    {U : Set M} (hU : IsOpen U) {η g : M → F}
    (hη : ContMDiffOn I 𝓘(ℝ, F) ∞ η U) (hg : ContMDiffOn I 𝓘(ℝ, F) ∞ g U) {a : F} {ℓ : ℝ}
    (hℓ : 1 ≤ ℓ) (ha : ‖a‖ < 4 * ℓ) (hgη : ∀ y ∈ U, ‖g y - η y‖ < 1 / 800) (ν : M → E → ℝ)
    {c K : ℝ} (hc : 0 ≤ c) (hcK : c * K < 1)
    (hright : ∀ y ∈ U, ∃ R : F →L[ℝ] E,
      (show E →L[ℝ] F from mfderiv I 𝓘(ℝ, F) η y).comp R = ContinuousLinearMap.id ℝ F ∧
        ∀ w, ν y (R w) ≤ K * ‖w‖)
    (hDg : ∀ y ∈ U, ∀ v : E, ‖(show E →L[ℝ] F from mfderiv I 𝓘(ℝ, F) g y) v -
      (show E →L[ℝ] F from mfderiv I 𝓘(ℝ, F) η y) v‖ ≤ c * ν y v)
    (hQ : IsCompact {y | y ∈ U ∧ ‖η y‖ ≤ 401 / 100 * ℓ})
    {EF HF : Type} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
    [TopologicalSpace HF] (IF : ModelWithCorners ℝ EF HF) [IF.Boundaryless]
    {P : Type} [TopologicalSpace P] [ChartedSpace HF P] [IsManifold IF ∞ P]
    (e₀ : P → M) (he₀ : IsSmoothEmbedding IF I ∞ e₀)
    (he₀r : range e₀ = {y | y ∈ U ∧ η y = a}) :
    ∃ ψ : P → M, IsSmoothEmbedding IF I ∞ ψ ∧ range ψ = {y | y ∈ U ∧ g y = a} := by
  obtain ⟨S, _, _, hSm, ι₀, ι₁, h₀, h₁, r₀, r₁⟩ :=
    exists_embedding_pair_level_on_open hdim hU hη hg hℓ ha hgη ν hc hcK hright hDg hQ
  have hsub : range e₀ ⊆ range ι₀ := by rw [he₀r, ← r₀]
  have hlift : IsSmoothEmbedding IF
      𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ) ∞ (h₀.lift e₀ hsub) :=
    h₀.isSmoothEmbedding_lift he₀ (by simp) hsub
  have hsurj : ∀ s : S, ∃ z, h₀.lift e₀ hsub z = s := by
    intro s
    have : ι₀ s ∈ range e₀ := by rw [he₀r, ← r₀]; exact mem_range_self s
    obtain ⟨z, hz⟩ := this
    exact ⟨z, h₀.isEmbedding.injective ((h₀.comp_lift hsub z).trans hz)⟩
  refine ⟨ι₁ ∘ h₀.lift e₀ hsub, h₁.comp hlift (by simp), ?_⟩
  rw [range_comp, ← r₁]
  have : range (h₀.lift e₀ hsub) = univ := eq_univ_of_forall fun s => hsurj s
  rw [this, image_univ]

end Connected

theorem modelCircleBundle_adjusted_level :
    IsConnected {y : ℝ² × Circle | y ∈ (univ : Set (ℝ² × Circle)) ∧
      (Prod.fst : ℝ² × Circle → ℝ²) y = 0} ∧
    (∀ e₀ : Circle → ℝ² × Circle, IsSmoothEmbedding (𝓡 1) ((𝓡 2).prod (𝓡 1)) ∞ e₀ →
      range e₀ = {y | y ∈ (univ : Set (ℝ² × Circle)) ∧ (Prod.fst : ℝ² × Circle → ℝ²) y = 0} →
      ∃ ψ : Circle → ℝ² × Circle, IsSmoothEmbedding (𝓡 1) ((𝓡 2).prod (𝓡 1)) ∞ ψ ∧
        range ψ = {y | y ∈ (univ : Set (ℝ² × Circle)) ∧
          (Prod.fst : ℝ² × Circle → ℝ²) y = 0}) := by
  have hdim : Module.finrank ℝ ℝ² < Module.finrank ℝ (ℝ² × EuclideanSpace ℝ (Fin 1)) := by
    simp [Module.finrank_prod]
  have hsm : ContMDiffOn ((𝓡 2).prod (𝓡 1)) 𝓘(ℝ, ℝ²) ∞
      (Prod.fst : ℝ² × Circle → ℝ²) univ := contMDiff_fst.contMDiffOn
  have hQ : IsCompact {y : ℝ² × Circle | y ∈ (univ : Set (ℝ² × Circle)) ∧
      ‖(Prod.fst : ℝ² × Circle → ℝ²) y‖ ≤ 401 / 100 * 1} := by
    have : {y : ℝ² × Circle | y ∈ (univ : Set (ℝ² × Circle)) ∧
        ‖(Prod.fst : ℝ² × Circle → ℝ²) y‖ ≤ 401 / 100 * 1} =
        closedBall (0 : ℝ²) (401 / 100 * 1) ×ˢ (univ : Set Circle) := by
      ext p
      simp
    rw [this]
    exact (isCompact_closedBall _ _).prod isCompact_univ
  have hright : ∀ y ∈ (univ : Set (ℝ² × Circle)), ∃ R : ℝ² →L[ℝ] (ℝ² × EuclideanSpace ℝ (Fin 1)),
      (show (ℝ² × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ² from
        mfderiv ((𝓡 2).prod (𝓡 1)) 𝓘(ℝ, ℝ²) (Prod.fst : ℝ² × Circle → ℝ²) y).comp R =
          ContinuousLinearMap.id ℝ ℝ² ∧
      ∀ w, ‖R w‖ ≤ 1 * ‖w‖ := by
    intro y _
    refine ⟨ContinuousLinearMap.inl ℝ ℝ² (EuclideanSpace ℝ (Fin 1)), ?_, fun w => ?_⟩
    · have h : mfderiv ((𝓡 2).prod (𝓡 1)) 𝓘(ℝ, ℝ²) (Prod.fst : ℝ² × Circle → ℝ²) y =
          ContinuousLinearMap.fst ℝ ℝ² (EuclideanSpace ℝ (Fin 1)) := mfderiv_fst
      ext w
      simp [h]
    · simp
  have hconn : IsConnected {y : ℝ² × Circle | y ∈ (univ : Set (ℝ² × Circle)) ∧
      (Prod.fst : ℝ² × Circle → ℝ²) y = 0} := by
    have : {y : ℝ² × Circle | y ∈ (univ : Set (ℝ² × Circle)) ∧
        (Prod.fst : ℝ² × Circle → ℝ²) y = 0} = ({0} : Set ℝ²) ×ˢ (univ : Set Circle) := by
      ext p
      simp
    rw [this]
    exact isConnected_singleton.prod isConnected_univ
  refine ⟨connected_adjusted_level_of_isotopy (I := (𝓡 2).prod (𝓡 1)) hdim isOpen_univ hsm
    hsm (a := (0 : ℝ²)) (ℓ := 1) le_rfl (by simp) (fun y _ => by simp) (fun _ v => ‖v‖)
    (le_refl 0) (by simp) (fun y hy => hright y hy) (fun y _ v => by simp) hQ hconn,
    fun e₀ he₀ he₀r => ?_⟩
  exact exists_embedding_adjusted_level (I := (𝓡 2).prod (𝓡 1)) hdim isOpen_univ hsm hsm
    (a := (0 : ℝ²)) (ℓ := 1) le_rfl (by simp) (fun y _ => by simp) (fun _ v => ‖v‖)
    (le_refl 0) (by simp) (fun y hy => hright y hy) (fun y _ v => by simp) hQ (𝓡 1) e₀ he₀ he₀r

end DifferentialGeometry.Geometry.Collapse
