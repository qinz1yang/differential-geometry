module

public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyZeroSublevelFace
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainZeroBlock
public import DifferentialGeometry.Geometry.Collapse.Fibration.ZeroDomainEstimates

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

theorem zero_base_function_smooth {κ : Type} [Fintype κ] (t : κ)
    (w : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : κ => ℝ²)) (hw : (w t).snd ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : κ => ℝ²) => ((z t).fst : ℝ²) 0 / (z t).snd - 2 / 5)
      w := by
  have hu : ContDiffAt ℝ ∞ (fun z : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : κ => ℝ²) => ((z t).fst : ℝ²) 0) w :=
    (((EuclideanSpace.proj (0 : Fin 2)).comp
      (blockVectorCLM (V := fun _ : κ => ℝ²) t)).contDiff).contDiffAt
  have hv : ContDiffAt ℝ ∞ (fun z : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : κ => ℝ²) => (z t).snd) w :=
    ((blockMarkerCLM (V := fun _ : κ => ℝ²) t).contDiff).contDiffAt
  exact (hu.div hv hw).sub contDiffAt_const

section C14

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

theorem zero_block_band
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (k : P.zero.finite_centres.toFinset) {p : X}
    (hp : (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p ∈
      Icc (3 / 10 : ℝ) (4 / 5)) :
    ((cgpGlobalMap P.toLocalChartFamily P.zero p (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 =
        (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius *
          (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p ∧
      (cgpGlobalMap P.toLocalChartFamily P.zero p (.inr (.inr (.inr (.inl k))))).snd =
        (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius ∧
      ((cgpGlobalMap P.toLocalChartFamily P.zero p (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
          (cgpGlobalMap P.toLocalChartFamily P.zero p (.inr (.inr (.inr (.inl k))))).snd - 2 / 5 =
        (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p - 2 / 5 := by
  have hR := (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hone, -⟩ :=
    (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial_spec
  obtain ⟨h1, h2⟩ := cgpGlobalMap_zeroBlock P.toLocalChartFamily P.zero k p
  rw [hone p hp, mul_one] at h1 h2
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2, mul_div_cancel_left₀ _ hR.ne']

theorem zero_face_original
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} {k : P.zero.finite_centres.toFinset} {p : X} :
    (9 / 10 * (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius ≤
        (cgpGlobalMap P.toLocalChartFamily P.zero p (.inr (.inr (.inr (.inl k))))).snd ∧
      ((cgpGlobalMap P.toLocalChartFamily P.zero p (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 =
        2 / 5 * (cgpGlobalMap P.toLocalChartFamily P.zero p (.inr (.inr (.inr (.inl k))))).snd) ↔
    (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p = 2 / 5 := by
  have hR := (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos
  obtain ⟨h1, h2⟩ := cgpGlobalMap_zeroBlock P.toLocalChartFamily P.zero k p
  rw [h1, h2]
  constructor
  · rintro ⟨hv, hu⟩
    have hζ : 0 < Calculus.annularCutoff Calculus.cutoffProfile
        ((P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p) := by
      by_contra hneg
      push Not at hneg
      nlinarith
    have hRζ : 0 < (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius *
        Calculus.annularCutoff Calculus.cutoffProfile
          ((P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p) := mul_pos hR hζ
    have := mul_left_cancel₀ hRζ.ne' (hu.trans (mul_comm _ _))
    exact this
  · intro hη
    obtain ⟨h1', h2', -⟩ := zero_block_band P k (p := p) (by rw [hη]; norm_num)
    rw [h1] at h1'
    rw [h2] at h2'
    rw [h1', h2', hη]
    exact ⟨by nlinarith, by ring⟩

variable {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem StageChain.zero_face_saturated
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw) (st : Fin 3)
    (k : P.zero.finite_centres.toFinset) {p q : X}
    (hpq : (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E p) =
      (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E q)) :
    C.E p (.inr (.inr (.inr (.inl k)))) = C.E q (.inr (.inr (.inr (.inl k)))) ∧
    ((9 / 10 * (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius ≤
          (C.E p (.inr (.inr (.inr (.inl k))))).snd ∧
        ((C.E p (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 =
          2 / 5 * (C.E p (.inr (.inr (.inr (.inl k))))).snd) ↔
      (9 / 10 * (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius ≤
          (C.E q (.inr (.inr (.inr (.inl k))))).snd ∧
        ((C.E q (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 =
          2 / 5 * (C.E q (.inr (.inr (.inr (.inl k))))).snd)) ∧
    ((9 / 10 * (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius ≤
          (C.E p (.inr (.inr (.inr (.inl k))))).snd ∧
        ((C.E p (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 ≤
          2 / 5 * (C.E p (.inr (.inr (.inr (.inl k))))).snd) ↔
      (9 / 10 * (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius ≤
          (C.E q (.inr (.inr (.inr (.inl k))))).snd ∧
        ((C.E q (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 ≤
          2 / 5 * (C.E q (.inr (.inr (.inr (.inl k))))).snd)) := by
  have hk : C.E p (.inr (.inr (.inr (.inl k)))) = C.E q (.inr (.inr (.inr (.inl k)))) := by
    have := congrArg (fun z : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) =>
      z (.inr (.inr (.inr (.inl k))))) hpq
    simp only [gafStageQ_starProjection_zeroTag P st k] at this
    exact this
  rw [hk]
  exact ⟨rfl, Iff.rfl, Iff.rfl⟩

theorem StageChain.zero_base_function
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw) (st : Fin 3)
    (k : P.zero.finite_centres.toFinset) :
    (∀ p, (((gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E p)
          (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
        ((gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E p)
          (.inr (.inr (.inr (.inl k))))).snd - 2 / 5 =
      ((C.E p (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
        (C.E p (.inr (.inr (.inr (.inl k))))).snd - 2 / 5) ∧
    ∀ p, (C.E p (.inr (.inr (.inr (.inl k))))).snd ≠ 0 →
      ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (fun q => ((C.E q (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
        (C.E q (.inr (.inr (.inr (.inl k))))).snd - 2 / 5) p := by
  refine ⟨fun p => by rw [gafStageQ_starProjection_zeroTag P st k], fun p hp => ?_⟩
  have hE := C.stage_smooth.2.2
  have hu : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞
      (fun q => ((C.E q (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0) p :=
    (((EuclideanSpace.proj (0 : Fin 2)).comp (blockVectorCLM
      (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (.inr (.inr (.inr (.inl k)))))).contDiff.comp_contMDiff hE).contMDiffAt
  have hv : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞
      (fun q => (C.E q (.inr (.inr (.inr (.inl k))))).snd) p :=
    ((blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (.inr (.inr (.inr (.inl k))))).contDiff.comp_contMDiff hE).contMDiffAt
  exact (hu.div₀ hv hp).sub contMDiffAt_const

end C14

section Final

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem zero_face_inactive
    {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM} (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (h0 : P.circle.centres = ∅) (h1 : P.edge.centres = ∅) (h2 : P.slim.centres = ∅)
    (k : P.zero.finite_centres.toFinset) :
    {p | 9 / 10 * (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius ≤
        (C.E p (.inr (.inr (.inr (.inl k))))).snd ∧
      ((C.E p (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 =
        2 / 5 * (C.E p (.inr (.inr (.inr (.inl k))))).snd} =
      {p | (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p = 2 / 5} ∧
    (({x | (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x ≤ 2 / 5} = univ ∧
        {x | (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x = 2 / 5} = ∅) ∨
      Nonempty ({x | (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x = 2 / 5} ≃ₜ
        Metric.sphere (0 : E3) 1) ∨
      Nonempty ({x | (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x = 2 / 5} ≃ₜ
        (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))) ∧
    ({x | (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x = 2 / 5}.Nonempty →
      IsCompact {x | (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x = 2 / 5} ∧
      IsConnected {x | (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x = 2 / 5}) ∧
    ∀ st : Fin 3, ∀ p q : X,
      (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E p) =
        (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E q) →
      ((9 / 10 * (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius ≤
            (C.E p (.inr (.inr (.inr (.inl k))))).snd ∧
          ((C.E p (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 =
            2 / 5 * (C.E p (.inr (.inr (.inr (.inl k))))).snd) ↔
        (9 / 10 * (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius ≤
            (C.E q (.inr (.inr (.inr (.inl k))))).snd ∧
          ((C.E q (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 =
            2 / 5 * (C.E q (.inr (.inr (.inr (.inl k))))).snd)) := by
  obtain ⟨k0, k1, k2⟩ := C.empty_family_stage_id
  have hE : C.E = cgpGlobalMap P.toLocalChartFamily P.zero := by
    funext p
    simp only [StageChain.E, StageChain.g₂, StageChain.g₁, Function.comp_apply, k0 h0, k1 h1,
      k2 h2, id]
  have ha : (2 / 5 : ℝ) ∈ Icc (1 / 5 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hc := (Set.Finite.mem_toFinset _).mp k.2
  refine ⟨?_, P.zero_face_type hc ha, fun hne => ?_, fun st p q hpq =>
    (C.zero_face_saturated st k hpq).2.1⟩
  · ext p
    rw [hE]
    exact zero_face_original (P := P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections) (k := k)
      (p := p)
  · obtain ⟨h1', h2', -⟩ := P.zero_face_connected hc ha hne
    exact ⟨h1', h2'⟩

end Final

end DifferentialGeometry.Geometry.Collapse
