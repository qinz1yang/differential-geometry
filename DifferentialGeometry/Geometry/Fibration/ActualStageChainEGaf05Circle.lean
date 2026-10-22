import DifferentialGeometry.Geometry.Fibration.ActualStageChainChartCircle
import DifferentialGeometry.Geometry.Fibration.ActualStageChainE
import DifferentialGeometry.Geometry.Fibration.ActualStageChainGaf05
import DifferentialGeometry.Geometry.Fibration.ActualStageChainLater

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] LocalChartPackets.instMetricN LocalChartPackets.instChartedN
  LocalChartPackets.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {P : LocalChartPacketsC14 X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
    V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

namespace Gaf02ChainE

theorem stageMap_zero_eq_GAFC (C : Gaf02ChainE P Kj Ξ Γ S eg c cw) (p : X) :
    C.toChain.stageMap_BAS 0 p = C.toChain.g₁ p := by
  change (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.g₁ p) = _
  exact gafStageQ_zero_starProjection_BAS P.toLocalChartPackets _

theorem gaf05_circlePatch_marker_GAFC (C : Gaf02ChainE P Kj Ξ Γ S eg c cw)
    (i : P.toLocalChartFamily.circle.finite_centres.toFinset) :
    ∀ w ∈ C.toChain.circlePatch_BAS i, gafCircleMarker P.toLocalChartPackets i w = ρ i.1 := by
  intro w hw
  obtain ⟨p, ⟨hp, hη⟩, hpw⟩ := (C.toChain.cgp07_circle_BAS C.rough i).2.1 w hw
  rw [← hpw, C.stageMap_zero_eq_GAFC]
  exact (C.toChain.gaf05_first_plateau_G47 C.planes₀ C.x₀ C.sel_eq.1 C.plane_eq.1
    (C.rough.sigma_le 0).le i hp hη).2.2.1

theorem gaf05_circlePatch_chart_GAFC (C : Gaf02ChainE P Kj Ξ Γ S eg c cw)
    (i : P.toLocalChartFamily.circle.finite_centres.toFinset) :
    (∀ w ∈ C.toChain.circlePatch_BAS i,
      (gafCircleMarker P.toLocalChartPackets i w)⁻¹ • gafCircleVector P.toLocalChartPackets i w =
        ((ρ i.1)⁻¹ • gafCircleVector P.toLocalChartPackets i) w) ∧
    BijOn ((ρ i.1)⁻¹ • gafCircleVector P.toLocalChartPackets i) (C.toChain.circlePatch_BAS i)
      (ball 0 (11 / 2 * 1)) ∧
    ∃ φ : ℝ² → BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²),
      ContDiffOn ℝ ∞ φ (ball 0 (11 / 2 * 1)) ∧
      InvOn φ ((ρ i.1)⁻¹ • gafCircleVector P.toLocalChartPackets i) (C.toChain.circlePatch_BAS i)
        (ball 0 (11 / 2 * 1)) ∧
      MapsTo φ (ball 0 (11 / 2 * 1)) (C.toChain.circlePatch_BAS i) := by
  obtain ⟨hbij, -, φ, hφ, hinv, hmaps, -⟩ := C.toChain.cgp07_circle_BAS C.rough i
  refine ⟨fun w hw => ?_, hbij, φ, hφ, hinv, hmaps⟩
  rw [C.gaf05_circlePatch_marker_GAFC i w hw, smul_apply]

theorem gaf05_circleBase_marker_GAFC (C : Gaf02ChainE P Kj Ξ Γ S eg c cw)
    (i : P.toLocalChartFamily.circle.finite_centres.toFinset) :
    ∀ w ∈ C.toChain.finalBase_BAS 0 ∩ markedCondition_BPRE (gafCircleVector P.toLocalChartPackets i)
        (gafCircleMarker P.toLocalChartPackets i) (ρ i.1) 1,
      gafCircleMarker P.toLocalChartPackets i w = ρ i.1 := by
  intro w hw
  rw [C.toChain.finalBase_inter_circle_BAS i] at hw
  obtain ⟨w₀, hw₀, rfl⟩ := hw
  rw [(C.toChain.theta_retains_circle_BAS i w₀).2]
  exact C.gaf05_circlePatch_marker_GAFC i w₀ hw₀

private theorem circle_image_chart {A B : Type} (f : A → B) (t : A → A)
    (s : Set A) (v : Set B) (φ : B → A) (hbij : BijOn f s v)
    (hinv : InvOn φ f s v) (hmaps : MapsTo φ v s)
    (hret : ∀ w, f (t w) = f w) :
    BijOn f (t '' s) v ∧ InvOn (t ∘ φ) f (t '' s) v ∧ MapsTo (t ∘ φ) v (t '' s) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    rw [hret]
    exact hbij.mapsTo hw
  · rintro _ ⟨w₀, hw₀, rfl⟩ _ ⟨w₁, hw₁, rfl⟩ h
    rw [hret, hret] at h
    exact congrArg t (hbij.injOn hw₀ hw₁ h)
  · intro a ha
    obtain ⟨w, hw, hwa⟩ := hbij.surjOn ha
    exact ⟨t w, ⟨w, hw, rfl⟩, (hret w).trans hwa⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact congrArg t ((congrArg φ (hret w)).trans (hinv.1 hw))
  · intro a ha
    exact (hret (φ a)).trans (hinv.2 ha)
  · intro a ha
    exact ⟨φ a, hmaps ha, rfl⟩

private theorem circle_image_chart_contDiff {A B : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (t : A → A) (φ : B → A) (s : Set A) (v : Set B)
    (hφ : ContDiffOn ℝ ∞ φ v) (hmaps : MapsTo φ v s)
    (ht : ∀ w ∈ s, ContDiffAt ℝ ∞ t w) :
    ContDiffOn ℝ ∞ (t ∘ φ) v :=
  fun a ha => (ht (φ a) (hmaps ha)).comp_contDiffWithinAt a (hφ a ha)

theorem gaf05_circleBase_chart_GAFC (C : Gaf02ChainE P Kj Ξ Γ S eg c cw)
    (i : P.toLocalChartFamily.circle.finite_centres.toFinset) :
    (∀ w ∈ C.toChain.finalBase_BAS 0 ∩ markedCondition_BPRE
        (gafCircleVector P.toLocalChartPackets i) (gafCircleMarker P.toLocalChartPackets i)
          (ρ i.1) 1,
      (gafCircleMarker P.toLocalChartPackets i w)⁻¹ • gafCircleVector P.toLocalChartPackets i w =
        ((ρ i.1)⁻¹ • gafCircleVector P.toLocalChartPackets i) w) ∧
    BijOn ((ρ i.1)⁻¹ • gafCircleVector P.toLocalChartPackets i)
      (C.toChain.finalBase_BAS 0 ∩ markedCondition_BPRE (gafCircleVector P.toLocalChartPackets i)
        (gafCircleMarker P.toLocalChartPackets i) (ρ i.1) 1) (ball 0 (11 / 2 * 1)) ∧
    ∃ ψ : ℝ² → BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²),
      ContDiffOn ℝ ∞ ψ (ball 0 (11 / 2 * 1)) ∧
      InvOn ψ ((ρ i.1)⁻¹ • gafCircleVector P.toLocalChartPackets i)
        (C.toChain.finalBase_BAS 0 ∩ markedCondition_BPRE (gafCircleVector P.toLocalChartPackets i)
          (gafCircleMarker P.toLocalChartPackets i) (ρ i.1) 1) (ball 0 (11 / 2 * 1)) ∧
      MapsTo ψ (ball 0 (11 / 2 * 1)) (C.toChain.finalBase_BAS 0 ∩ markedCondition_BPRE
        (gafCircleVector P.toLocalChartPackets i) (gafCircleMarker P.toLocalChartPackets i)
          (ρ i.1) 1) := by
  obtain ⟨hbij, hwit, φ, hφ, hinv, hmaps, -⟩ := C.toChain.cgp07_circle_BAS C.rough i
  refine ⟨fun w hw => ?_, ?_⟩
  · rw [C.gaf05_circleBase_marker_GAFC i w hw, smul_apply]
  · rw [C.toChain.finalBase_inter_circle_BAS i]
    have hret : ∀ w, ((ρ i.1)⁻¹ • gafCircleVector P.toLocalChartPackets i)
        (C.toChain.Θ_BAS 0 w) = ((ρ i.1)⁻¹ • gafCircleVector P.toLocalChartPackets i) w :=
      fun w => congrArg (fun u : ℝ² => (ρ i.1)⁻¹ • u)
        (C.toChain.theta_retains_circle_BAS i w).1
    obtain ⟨hbij', hinv', hmaps'⟩ := circle_image_chart
      ((ρ i.1)⁻¹ • gafCircleVector P.toLocalChartPackets i) (C.toChain.Θ_BAS 0)
      (C.toChain.circlePatch_BAS i) (ball 0 (11 / 2 * 1)) φ hbij hinv hmaps hret
    refine ⟨hbij', C.toChain.Θ_BAS 0 ∘ φ, ?_, hinv', hmaps'⟩
    exact circle_image_chart_contDiff (C.toChain.Θ_BAS 0) φ
      (C.toChain.circlePatch_BAS i) (ball 0 (11 / 2 * 1)) hφ hmaps
      (fun w hw => Exists.elim (hwit w hw) fun p hp =>
        hp.2 ▸ C.toChain.contDiffAt_theta_BAS 0 p)

theorem gaf05_circle_GAFC (C : Gaf02ChainE P Kj Ξ Γ S eg c cw)
    (i : P.toLocalChartFamily.circle.finite_centres.toFinset) :
    (∀ w ∈ C.toChain.circlePatch_BAS i, gafCircleMarker P.toLocalChartPackets i w = ρ i.1) ∧
    (∀ w ∈ C.toChain.finalBase_BAS 0 ∩ markedCondition_BPRE
        (gafCircleVector P.toLocalChartPackets i) (gafCircleMarker P.toLocalChartPackets i)
          (ρ i.1) 1,
      gafCircleMarker P.toLocalChartPackets i w = ρ i.1) ∧
    BijOn ((ρ i.1)⁻¹ • gafCircleVector P.toLocalChartPackets i)
      (C.toChain.finalBase_BAS 0 ∩ markedCondition_BPRE (gafCircleVector P.toLocalChartPackets i)
        (gafCircleMarker P.toLocalChartPackets i) (ρ i.1) 1) (ball 0 (11 / 2 * 1)) ∧
    ∀ p, p ∈ ball i.1 (200 * ρ i.1) → ‖cgpCoord P.toLocalChartFamily P.zero (.inl i) p‖ < 6 →
      gafCircleMarker P.toLocalChartPackets i (C.toChain.g₁ p) = ρ i.1 ∧
        gafCircleMarker P.toLocalChartPackets i (C.toChain.E p) = ρ i.1 := by
  refine ⟨C.gaf05_circlePatch_marker_GAFC i, C.gaf05_circleBase_marker_GAFC i,
    (C.gaf05_circleBase_chart_GAFC i).2.1, fun p hp hη => ?_⟩
  obtain ⟨-, -, h1, h2⟩ := C.toChain.gaf05_first_plateau_G47 C.planes₀ C.x₀ C.sel_eq.1
    C.plane_eq.1 (C.rough.sigma_le 0).le i hp hη
  exact ⟨h1, h2⟩

end Gaf02ChainE

end DifferentialGeometry.Geometry.Collapse
