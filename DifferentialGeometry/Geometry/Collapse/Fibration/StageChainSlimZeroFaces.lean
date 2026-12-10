module

public import DifferentialGeometry.Analysis.Calculus.Derivative.IsolatedZero
public import DifferentialGeometry.Analysis.Calculus.Derivative.Comp
public import DifferentialGeometry.Analysis.Calculus.Derivative.Sign
public import DifferentialGeometry.Analysis.Calculus.FDeriv.Comp
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyCurvatureEdgeSections
public import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartFamilyEdge
public import DifferentialGeometry.Geometry.Collapse.LocalExport.ZeroModelBall
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyCircleCore
public import DifferentialGeometry.Geometry.Collapse.Fibration.BaseImages
public import DifferentialGeometry.Geometry.Collapse.Fibration.CircleSlimRatioSets
public import DifferentialGeometry.Geometry.Collapse.Fibration.GlobalBlockMap
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChain
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainCircleFibration
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainConnectedFibres
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainE
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainEZeroDomains
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainLater
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainSlimFibres
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainSlimImage
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainZeroFaces
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageTargets
public import DifferentialGeometry.Geometry.Collapse.Fibration.ZeroDomainIsotopy
public import DifferentialGeometry.Geometry.Metric.BlockMap
public import DifferentialGeometry.Topology.Separation.ClosedUnion
public import DifferentialGeometry.Topology.Manifold.OneManifold.GraphAtlas
public import DifferentialGeometry.Topology.Maps.SaturatedImage
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

section StageChainEZeroSaturation
set_option autoImplicit false

noncomputable section

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem StageChainWithPlanes.face_saturated
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} {Ĉ : StageChainWithPlanes P Kj Ξ Γ S eg c cw} (hεr : εr < 1 / 2) (st : Fin 3)
    {k : P.zero.finite_centres.toFinset} {p q : X}
    (hpq : (gafStageQ P.toLocalChartFamily P.zero st).starProjection (Ĉ.E p) =
      (gafStageQ P.toLocalChartFamily P.zero st).starProjection (Ĉ.E q)) :
    p ∈ frontier (zspDomain P.toLocalChartFamily P.zero k Ĉ.E) ↔
      q ∈ frontier (zspDomain P.toLocalChartFamily P.zero k Ĉ.E) := by
  rw [(Ĉ.zeroDomain_isCompact_and_defined hεr k).2.2.1]
  exact (Ĉ.toChain.zero_face_saturated st k hpq).2.1

theorem StageChainWithPlanes.whole_fibre
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} (Ĉ : StageChainWithPlanes P Kj Ξ Γ S eg c cw) (hεr : εr < 1 / 2) (st : Fin 3)
    (k : P.zero.finite_centres.toFinset) {p : X}
    (hp : p ∈ frontier (zspDomain P.toLocalChartFamily P.zero k Ĉ.E)) :
    (fun q => (gafStageQ P.toLocalChartFamily P.zero st).starProjection (Ĉ.E q)) ⁻¹'
        {(gafStageQ P.toLocalChartFamily P.zero st).starProjection (Ĉ.E p)} ⊆
      frontier (zspDomain P.toLocalChartFamily P.zero k Ĉ.E) := fun _ hq =>
  (Collapse.StageChainWithPlanes.face_saturated (Ĉ := Ĉ) (k := k) hεr st
    (show _ = _ from hq.symm)).mp hp

theorem StageChainWithAdjustmentBound.circle_fibre {cadj : ℝ}
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj) (hβ : β 2 ≤ 1 / 10000000)
    (hd : γ + β 2 < 1 / 10) (hεr : εr < 1 / 2)
    {w : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hw : w ∈ C.toChain.finalBase 0 ∩ circleRatio P.toLocalChartAtlas) :
    ((fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E p)) ⁻¹' {w} ⊆
        interior (⋃ k : P.zero.finite_centres.toFinset,
          zspDomain P.toLocalChartFamily P.zero k C.E) ∨
      (fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E p)) ⁻¹' {w} ⊆
        (interior (⋃ k : P.zero.finite_centres.toFinset,
          zspDomain P.toLocalChartFamily P.zero k C.E))ᶜ) ∧
    ∀ k : P.zero.finite_centres.toFinset,
      ((fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E p)) ⁻¹' {w} ∩
          frontier (zspDomain P.toLocalChartFamily P.zero k C.E)).Nonempty →
        (fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E p)) ⁻¹' {w} ⊆
          frontier (zspDomain P.toLocalChartFamily P.zero k C.E) := by
  have hclk : ∀ k : P.zero.finite_centres.toFinset,
      IsClosed (zspDomain P.toLocalChartFamily P.zero k C.E) := fun k =>
    (C.toStageChainWithPlanes.zeroDomain_isCompact_and_defined hεr k).1.isClosed
  obtain ⟨hfrk, hfrU⟩ := DifferentialGeometry.Topology.frontier_iUnion_of_finite_disjoint_isClosed
    (fun k : P.zero.finite_centres.toFinset => zspDomain P.toLocalChartFamily P.zero k C.E)
    hclk (fun k k' hkk => C.toStageChainWithPlanes.disjoint hεr hkk)
  obtain ⟨i, hi⟩ := mem_iUnion.mp hw.2
  have hcon : IsConnected
      ((fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E p)) ⁻¹' {w}) :=
    (StageChainWithPlanes.circle_whole_fibre C.toStageChainWithPlanes C.c_two_lt hβ hd w hw.1 i hi.1
        hi.2).2.2.2
  have hsat : ∀ k : P.zero.finite_centres.toFinset,
      ((fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E p)) ⁻¹' {w} ∩
          frontier (zspDomain P.toLocalChartFamily P.zero k C.E)).Nonempty →
        (fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E p)) ⁻¹' {w} ⊆
          frontier (zspDomain P.toLocalChartFamily P.zero k C.E) := by
    rintro k ⟨p, hpF, hp⟩ q hq
    have hpq : (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E p) =
        (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E q) :=
      (show _ = w from hpF).trans (show _ = w from hq).symm
    exact (StageChainWithPlanes.face_saturated (Ĉ := C.toStageChainWithPlanes) (k := k) hεr 0
      hpq).mp hp
  refine ⟨?_, hsat⟩
  by_cases hmeet : ∃ k : P.zero.finite_centres.toFinset,
      ((fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E p)) ⁻¹' {w} ∩
        frontier (zspDomain P.toLocalChartFamily P.zero k C.E)).Nonempty
  · obtain ⟨k, hk⟩ := hmeet
    exact Or.inr ((hsat k hk).trans (hfrk k))
  · push Not at hmeet
    have hF : (fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E p)) ⁻¹' {w} ⊆
        interior (⋃ k : P.zero.finite_centres.toFinset,
          zspDomain P.toLocalChartFamily P.zero k C.E) ∪
        (closure (⋃ k : P.zero.finite_centres.toFinset,
          zspDomain P.toLocalChartFamily P.zero k C.E))ᶜ := by
      intro x hx
      by_cases hxi : x ∈ interior (⋃ k : P.zero.finite_centres.toFinset,
          zspDomain P.toLocalChartFamily P.zero k C.E)
      · exact Or.inl hxi
      · refine Or.inr fun hxc => ?_
        have hxf : x ∈ frontier (⋃ k : P.zero.finite_centres.toFinset,
            zspDomain P.toLocalChartFamily P.zero k C.E) := ⟨hxc, hxi⟩
        rw [hfrU] at hxf
        obtain ⟨k, hk⟩ := mem_iUnion.mp hxf
        have hne := hmeet k
        rw [Set.eq_empty_iff_forall_notMem] at hne
        exact hne x ⟨hx, hk⟩
    rcases IsPreconnected.subset_or_subset isOpen_interior isClosed_closure.isOpen_compl
        (disjoint_compl_right_iff_subset.mpr interior_subset_closure) hF hcon.isPreconnected with
      h | h
    · exact Or.inl h
    · exact Or.inr (h.trans (compl_subset_compl.mpr interior_subset_closure))

theorem StageChainWithAdjustmentBound.circle_saturated {cadj : ℝ}
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj) (hβ : β 2 ≤ 1 / 10000000)
    (hd : γ + β 2 < 1 / 10) (hεr : εr < 1 / 2) :
    (∀ p q : X, (fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E p)) p ∈
        (C.toChain.finalBase 0 ∩ circleRatio P.toLocalChartAtlas) → (fun p =>
            (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E p)) p = (fun p =>
                (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E p)) q →
      (p ∈ (interior (⋃ k : P.zero.finite_centres.toFinset,
          zspDomain P.toLocalChartFamily P.zero k C.E))ᶜ ↔ q ∈ (interior (⋃ k :
              P.zero.finite_centres.toFinset,
                  zspDomain P.toLocalChartFamily P.zero k C.E))ᶜ)) ∧
    (interior (⋃ k : P.zero.finite_centres.toFinset,
        zspDomain P.toLocalChartFamily P.zero k C.E))ᶜ ∩ (fun p => (gafStageQ
            P.toLocalChartFamily P.zero 0).starProjection (C.E p)) ⁻¹' (C.toChain.finalBase 0
                ∩ circleRatio P.toLocalChartAtlas) =
      (fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E p)) ⁻¹'
          (C.toChain.finalBase 0 ∩ circleRatio P.toLocalChartAtlas) ∩ (fun p =>
              (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E p)) ⁻¹' ((fun p =>
                  (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E p)) '' ((interior
                      (⋃ k : P.zero.finite_centres.toFinset,
                          zspDomain P.toLocalChartFamily P.zero k C.E))ᶜ ∩ (fun p =>
                              (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E p))
                                  ⁻¹' (C.toChain.finalBase 0 ∩ circleRatio
                                      P.toLocalChartAtlas))) ∧
    IsClosed ((↑) ⁻¹' ((fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E p))
        '' ((interior (⋃ k : P.zero.finite_centres.toFinset,
            zspDomain P.toLocalChartFamily P.zero k C.E))ᶜ ∩ (fun p => (gafStageQ
                P.toLocalChartFamily P.zero 0).starProjection (C.E p)) ⁻¹'
                    (C.toChain.finalBase 0 ∩ circleRatio P.toLocalChartAtlas))) :
                        Set ↥(C.toChain.finalBase 0 ∩ circleRatio
                            P.toLocalChartAtlas)) := by
  have hsat : ∀ p q : X,
      (fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E p)) p ∈
          (C.toChain.finalBase 0 ∩ circleRatio P.toLocalChartAtlas) → (fun p =>
              (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E p)) p = (fun p =>
                  (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E p)) q →
      (p ∈ (interior (⋃ k : P.zero.finite_centres.toFinset,
          zspDomain P.toLocalChartFamily P.zero k C.E))ᶜ ↔ q ∈ (interior (⋃ k :
              P.zero.finite_centres.toFinset,
                  zspDomain P.toLocalChartFamily P.zero k C.E))ᶜ) := by
    intro p q hp hpq
    have hpF : p ∈ (fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E p)) ⁻¹'
        {(fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E p)) p} := rfl
    have hqF : q ∈ (fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E p)) ⁻¹'
        {(fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E p)) p} := hpq.symm
    rcases (C.circle_fibre hβ hd hεr hp).1 with h | h
    · exact ⟨fun h' => absurd (h hpF) h', fun h' => absurd (h hqF) h'⟩
    · exact ⟨fun _ => h hqF, fun _ => h hpF⟩
  refine ⟨hsat, ?_, ?_⟩
  · ext p
    constructor
    · rintro ⟨hp, hpX⟩
      exact ⟨hpX, p, ⟨hp, hpX⟩, rfl⟩
    · rintro ⟨hpX, q, ⟨hq, hqX⟩, hqp⟩
      exact ⟨(hsat q p hqX hqp).mp hq, hpX⟩
  · have hprop := (C.toChain.proper 0 (C.toChain.finalBase 0 ∩ circleRatio
      P.toLocalChartAtlas)).1
    have hcl : IsClosed {x : (fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection
        (C.E p)) ⁻¹' (C.toChain.finalBase 0 ∩ circleRatio P.toLocalChartAtlas) | (x
            : X) ∈ (interior (⋃ k : P.zero.finite_centres.toFinset,
                zspDomain P.toLocalChartFamily P.zero k C.E))ᶜ} :=
      isOpen_interior.isClosed_compl.preimage continuous_subtype_val
    convert hprop.isClosedMap _ hcl using 1
    ext ⟨w, hw⟩
    constructor
    · rintro ⟨p, ⟨hp, hpX⟩, hpw⟩
      exact ⟨⟨p, hpX⟩, hp, Subtype.ext hpw⟩
    · rintro ⟨⟨p, hpX⟩, hp, hpw⟩
      exact ⟨p, ⟨hp, hpX⟩, congrArg Subtype.val hpw⟩

theorem StageChainWithPlanes.closed_zero_component {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}
    {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM}
    {Ĉ : StageChainWithPlanes P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw}
    (hεr : εr < 1 / 2) {k : P.zero.finite_centres.toFinset} :
    frontier (zspDomain P.toLocalChartFamily P.zero k Ĉ.E) = ∅ ↔
      zspDomain P.toLocalChartFamily P.zero k Ĉ.E = univ := by
  constructor
  · intro h0
    rw [(Ĉ.zeroDomain_isCompact_and_defined hεr k).2.2.1] at h0
    rcases (Ĉ.zeroDomain_types hεr k).2.2.1 with ⟨-, hu⟩ | ⟨⟨e1⟩⟩ | ⟨⟨e1⟩⟩
    · exact hu
    · obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : E3)) (r := 1)).mpr zero_le_one
      exact (Set.eq_empty_iff_forall_notMem.mp h0 _ (e1.symm ⟨x, hx⟩).2).elim
    · exact (Set.eq_empty_iff_forall_notMem.mp h0 _ (e1.symm (0, 0)).2).elim
  · intro hu
    rw [hu, frontier_univ]

end

end StageChainEZeroSaturation

section StageChainSlimAtlasDefs
set_option autoImplicit false

noncomputable section

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

namespace StageChainWithPlanes

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

def slimBs (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) :
    Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :=
  C.toChain.finalBase 2 ∩ slimRatio P.toLocalChartAtlas

def slimParam (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) (j : P.slim.finite_centres.toFinset) :
    ℝ → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) :=
  Classical.choose (C.toChain.finalBase_slim_chart C.rough j)

end StageChainWithPlanes

end

end StageChainSlimAtlasDefs

section StageChainSlimAtlas
set_option autoImplicit false

noncomputable section

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

namespace StageChainWithPlanes

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem slimParam_spec (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (j : P.slim.finite_centres.toFinset) :
    ContDiffOn ℝ ∞ (C.slimParam j) (ball 0 (11 / 2 * (10 ^ 5 * Δ))) ∧
      (∀ b ∈ ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ)),
        C.slimParam j b ∈ C.toChain.finalBase 2 ∩ markedCondition
          (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
          (gafSlimMarker P.toLocalChartFamily P.zero j) (ρ j.1) (10 ^ 5 * Δ) ∧
        ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
          (C.slimParam j b) = b) ∧
      ∀ y ∈ C.toChain.finalBase 2 ∩ markedCondition
          (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
          (gafSlimMarker P.toLocalChartFamily P.zero j) (ρ j.1) (10 ^ 5 * Δ),
        ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j)) y ∈
            ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ)) ∧
          C.slimParam j
            (((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j)) y) =
            y :=
  Classical.choose_spec (C.toChain.finalBase_slim_chart C.rough j)

def slimAtlas (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) :
    DifferentialGeometry.Topology.GraphAtlas1 (P.slim.finite_centres.toFinset)
      C.slimBs where
  coord j := (ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j)
  param j := C.slimParam j
  dom j := ball 0 (11 / 2 * (10 ^ 5 * Δ)) ∩
    C.slimParam j ⁻¹' slimRatio P.toLocalChartAtlas
  isOpen_dom j := (C.slimParam_spec j).1.continuousOn.isOpen_inter_preimage isOpen_ball
    (isOpen_slimRatio P.toLocalChartAtlas)
  param_smooth j := (C.slimParam_spec j).1.mono inter_subset_left
  coord_param j b hb := ((C.slimParam_spec j).2.1 b hb.1).2
  piece_relOpen j := by
    obtain ⟨hψ, hin, hout⟩ := C.slimParam_spec j
    obtain ⟨-, h2⟩ := open_piece_of_chart _ _ (ρ j.1) (10 ^ 5 * Δ) (C.slimParam j)
      (C.toChain.finalBase 2) _ (isOpen_slimRatio P.toLocalChartAtlas)
      hψ.continuousOn (fun b hb => (hin b hb).1) hout
    refine ⟨markedCondition
        (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
        (gafSlimMarker P.toLocalChartFamily P.zero j) (ρ j.1) (10 ^ 5 * Δ) ∩
        slimRatio P.toLocalChartAtlas,
      (isOpen_markedCondition _ _ _ _).inter
        (isOpen_slimRatio P.toLocalChartAtlas), ?_⟩
    rw [← h2, slimBs]
    ext y
    simp only [mem_inter_iff]
    tauto
  cover := by
    ext y
    constructor
    · rintro ⟨hyW, hyR⟩
      obtain ⟨j, hj⟩ := mem_iUnion.mp (C.toChain.finalBase_slim_cover hyW)
      obtain ⟨hb, hψy⟩ := (C.slimParam_spec j).2.2 y ⟨hyW, hj⟩
      exact mem_iUnion.mpr ⟨j, _, ⟨hb, by rw [mem_preimage, hψy]; exact hyR⟩, hψy⟩
    · intro hy
      obtain ⟨j, b, hb, rfl⟩ := mem_iUnion.mp hy
      exact ⟨((C.slimParam_spec j).2.1 b hb.1).1.1, hb.2⟩

theorem mem_finalBase_of_slimPatch (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (j : P.slim.finite_centres.toFinset)
    {w : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hw : w ∈ C.toChain.slimPatch j) : w ∈ C.toChain.finalBase 2 :=
  ⟨w, mem_iUnion.mpr ⟨j, hw⟩, rfl⟩

theorem slim_param_coord (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (j : P.slim.finite_centres.toFinset) {q : X}
    (hq : q ∈ slimChartDomain P.toLocalChartAtlas j) :
    (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E q) ∈
        C.toChain.finalBase 2 ∩ markedCondition
          (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
          (gafSlimMarker P.toLocalChartFamily P.zero j) (ρ j.1) (10 ^ 5 * Δ) ∧
      C.toChain.slimChartCoord j q ∈ ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ)) ∧
      C.slimParam j (C.toChain.slimChartCoord j q) =
        (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E q) := by
  have hV := C.toChain.slim_mem_patch_of_domain5 j hq.1 hq.2
  rw [C.stageMap_two_eq] at hV
  have hWm : (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E q) ∈
      C.toChain.finalBase 2 ∩ markedCondition
        (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
        (gafSlimMarker P.toLocalChartFamily P.zero j) (ρ j.1) (10 ^ 5 * Δ) :=
    ⟨C.mem_finalBase_of_slimPatch j hV, hV.2.1, hV.2.2⟩
  obtain ⟨hb, hψ⟩ := (C.slimParam_spec j).2.2 _ hWm
  have hco : ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
      ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E q)) =
      C.toChain.slimChartCoord j q :=
    slim_retained_coord_eq (P := P) j _
  rw [hco] at hb hψ
  exact ⟨hWm, hb, hψ⟩

theorem slimSlabImage_subset_slimBs (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) :
    C.toChain.slimSlabImage ⊆ C.slimBs := by
  obtain ⟨-, -, hR, -⟩ := C.toChain.slab_image
  intro w hw
  refine ⟨?_, hR hw⟩
  obtain ⟨p, hp, rfl⟩ := hw
  obtain ⟨i, hi⟩ := mem_iUnion.mp hp
  have hY : p ∈ slimChartDomain P.toLocalChartAtlas i := by
    have hΔ : 0 < Δ := by
      have hr : 0 < 10 ^ 6 * Δ * ρ i.1 :=
        lt_of_le_of_lt dist_nonneg (mem_ball.mp hi.1)
      have hmul : 0 < 10 ^ 6 * Δ :=
        (mul_pos_iff_of_pos_right (hρ i.1)).mp hr
      nlinarith only [hmul]
    refine ⟨?_, by linarith [hi.2]⟩
    have hb : ball i.1 (1000000 * Δ * ρ i.1) = ball i.1 (10 ^ 6 * Δ * ρ i.1) := by norm_num
    rw [hb]
    exact hi.1
  exact (C.slim_param_coord i hY).1.1

theorem exists_compact_base_cover (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    {F : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))} (hF : F.Finite) :
    ∃ (n : ℕ) (c' : Fin n → P.slim.finite_centres.toFinset) (a b' : Fin n → ℝ),
      (∀ r, a r < b' r ∧ Icc (a r) (b' r) ⊆ C.slimAtlas.dom (c' r) ∧
        C.slimParam (c' r) (a r) ∉ F ∧ C.slimParam (c' r) (b' r) ∉ F) ∧
      IsCompact (⋃ r, C.slimParam (c' r) '' Icc (a r) (b' r)) ∧
      (⋃ r, C.slimParam (c' r) '' Icc (a r) (b' r)) ⊆ C.slimBs ∧
      C.toChain.slimSlabImage ⊆ Subtype.val '' interior
        (Subtype.val ⁻¹' (⋃ r, C.slimParam (c' r) '' Icc (a r) (b' r)) :
          Set C.slimBs) := by
  obtain ⟨-, hI, -⟩ := C.toChain.slab_image
  obtain ⟨n, c', a, b', hab, hK, hKB, hKi, -⟩ :=
    C.slimAtlas.exists_cover_union hI C.slimSlabImage_subset_slimBs hF
      (Dset := ∅) (by simp) (by simp)
  exact ⟨n, c', a, b', hab, hK, hKB, hKi⟩

end StageChainWithPlanes

namespace StageChainWithAdjustmentBound

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} {cadj : ℝ}

theorem contMDiff_slimCoord (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj)
    (j : P.slim.finite_centres.toFinset) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (C.toChain.slimChartCoord j) :=
  (((EuclideanSpace.proj (0 : Fin 2)).comp ((ρ j.1)⁻¹ •
    (blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inl j))))).comp (gafStageQ P.toLocalChartFamily P.zero 2).starProjection).contDiff
    |>.comp_contMDiff C.toChain.stage_smooth.2.2

theorem slim_chart_local (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj) {p : X}
    (hp : (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E p) ∈
      C.slimBs) :
    ∃ i : P.slim.finite_centres.toFinset, p ∈ slimChartDomain P.toLocalChartAtlas i ∧
      Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (C.toChain.slimChartCoord i) p) ∧
      ∀ q ∈ slimChartDomain P.toLocalChartAtlas i,
        C.toChain.slimChartCoord i q ∈ ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ)) ∧
        C.slimParam i (C.toChain.slimChartCoord i q) =
          (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E q) := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp hp.2
  obtain ⟨hY, hsurj⟩ := C.toChain.slim_submersion C.c_two_lt i p hi.1 hi.2
  exact ⟨i, hY, hsurj, fun q hq => (C.slim_param_coord i hq).2⟩

theorem isOpen_slimSource (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj) :
    IsOpen ((fun p => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection
      (C.toChain.E p)) ⁻¹' C.slimBs) := by
  have hcont : Continuous
      (fun p => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E p)) :=
    (gafStageQ P.toLocalChartFamily P.zero 2).starProjection.continuous.comp
      C.toChain.stage_smooth.2.2.continuous
  refine isOpen_iff_forall_mem_open.mpr fun p hp => ?_
  obtain ⟨i, hY, -, -⟩ := C.slim_chart_local hp
  refine ⟨slimChartDomain P.toLocalChartAtlas i ∩
      (fun p => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E p)) ⁻¹'
        slimRatio P.toLocalChartAtlas, fun q hq => ⟨?_, hq.2⟩,
    (isOpen_slimChartDomain P.toLocalChartAtlas i).inter
      ((isOpen_slimRatio P.toLocalChartAtlas).preimage hcont), hY, hp.2⟩
  exact (C.slim_param_coord i hq.1).1.1

theorem slim_relOpen (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj) {W : Set X}
    (hWU : W ⊆ (fun p => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection
      (C.toChain.E p)) ⁻¹' C.slimBs) (hW : IsOpen W) :
    ∃ O : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)), IsOpen O ∧
      O ∩ C.slimBs =
        (fun p => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E p)) ''
          W := by
  have hloc : ∀ p ∈ W, ∃ O : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
      IsOpen O ∧ (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E p) ∈ O ∧
      O ∩ C.slimBs ⊆
        (fun p => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E p)) ''
          W := by
    intro p hpW
    obtain ⟨i, hY, hsurj, hloc⟩ := C.slim_chart_local (hWU hpW)
    have hmap := DifferentialGeometry.Topology.map_nhds_eq_of_mfderiv_surjective_at
      (((C.contMDiff_slimCoord i) p).of_le (by simp)) hsurj
    have hN : W ∩ slimChartDomain P.toLocalChartAtlas i ∈ 𝓝 p :=
      (hW.inter (isOpen_slimChartDomain P.toLocalChartAtlas i)).mem_nhds ⟨hpW, hY⟩
    have himg : C.toChain.slimChartCoord i '' (W ∩ slimChartDomain P.toLocalChartAtlas i) ∈
        𝓝 (C.toChain.slimChartCoord i p) := by
      rw [← hmap]
      exact image_mem_map hN
    obtain ⟨O', hO'sub, hO', hpO'⟩ := _root_.mem_nhds_iff.mp himg
    have hO'dom : O' ⊆ C.slimAtlas.dom i := by
      intro t ht
      obtain ⟨q, ⟨hqW, hqY⟩, rfl⟩ := hO'sub ht
      obtain ⟨hb, hψ⟩ := hloc q hqY
      refine ⟨hb, ?_⟩
      change C.slimParam i (C.toChain.slimChartCoord i q) ∈
        slimRatio P.toLocalChartAtlas
      rw [hψ]
      exact (hWU hqW).2
    obtain ⟨O, hO, hOB⟩ := C.slimAtlas.image_relOpen hO' hO'dom
    refine ⟨O, hO, ?_, ?_⟩
    · have hmem : (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E p) ∈
          O ∩ C.slimBs := by
        rw [hOB]
        exact ⟨_, hpO', (hloc p hY).2⟩
      exact hmem.1
    · rw [hOB]
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨q, ⟨hqW, hqY⟩, rfl⟩ := hO'sub ht
      exact ⟨q, hqW, ((hloc q hqY).2).symm⟩
  choose! O hO hpO hOsub using hloc
  refine ⟨⋃ p ∈ W, O p, isOpen_biUnion fun p hp => hO p hp, ?_⟩
  ext w
  constructor
  · rintro ⟨hw, hwB⟩
    obtain ⟨p, hp, hwp⟩ := mem_iUnion₂.mp hw
    exact hOsub p hp ⟨hwp, hwB⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨mem_iUnion₂.mpr ⟨p, hp, hpO p hp⟩, hWU hp⟩

end StageChainWithAdjustmentBound

section Final

variable {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} {cadj : ℝ}

theorem exists_compact_base_cover_and_open_map
    {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM}
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    {F : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))} (hF : F.Finite) :
    IsOpen ((fun p => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection
      (C.toChain.E p)) ⁻¹' C.slimBs) ∧
    (∀ W : Set X, W ⊆ (fun p => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection
        (C.toChain.E p)) ⁻¹' C.slimBs → IsOpen W →
      ∃ O : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)), IsOpen O ∧
        O ∩ C.slimBs =
          (fun p => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E p)) ''
            W) ∧
    ∃ K' : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
      IsCompact K' ∧ K' ⊆ C.slimBs ∧
      C.toChain.slimSlabImage ⊆
        Subtype.val '' interior (Subtype.val ⁻¹' K' : Set C.slimBs) := by
  obtain ⟨n, c', a, b', -, hK, hKB, hKi⟩ := C.toStageChainWithPlanes.exists_compact_base_cover hF
  exact ⟨C.isOpen_slimSource, fun W hWU hW => C.slim_relOpen hWU hW, _, hK, hKB, hKi⟩

end Final

end

end StageChainSlimAtlas

section StageChainSlimZeroFacesDefs
set_option autoImplicit false

noncomputable section

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

def zspBaseFun
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (k : P.zero.finite_centres.toFinset) :
    DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → ℝ :=
  fun y => ((y (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 / (y (.inr (.inr (.inr (.inl k))))).snd -
    2 / 5

namespace StageChainWithPlanes

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz}

def slimMap (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) :
    X → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) :=
  fun p => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E p)

def zeroUnion (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) : Set X :=
  ⋃ k : P.zero.finite_centres.toFinset, zspDomain P.toLocalChartFamily P.zero k C.E

def slimFacePoints (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) :
    Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :=
  ⋃ k : P.zero.finite_centres.toFinset, C.slimMap ''
    (frontier (zspDomain P.toLocalChartFamily P.zero k C.E) ∩
      C.slimMap ⁻¹' C.slimBs)

def slimC3 (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) :
    Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :=
  C.slimMap '' ((interior C.zeroUnion)ᶜ ∩ C.slimMap ⁻¹' C.slimBs)

end StageChainWithPlanes

end

end StageChainSlimZeroFacesDefs

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

namespace StageChainWithPlanes

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz}

theorem continuous_slimMap (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) :
    Continuous C.slimMap :=
  (gafStageQ P.toLocalChartFamily P.zero 2).starProjection.continuous.comp
    C.toChain.stage_smooth.2.2.continuous

theorem baseFun_slimMap (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (k : P.zero.finite_centres.toFinset) (y : X) :
    zspBaseFun P k (C.slimMap y) =
      ((C.E y (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
        (C.E y (.inr (.inr (.inr (.inl k))))).snd - 2 / 5 :=
  (C.toChain.zero_base_function 2 k).1 y

theorem isCompact_zeroUnion (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) (hεr : εr < 1 / 2) :
    IsCompact C.zeroUnion :=
  isCompact_iUnion fun k => (C.zeroDomain_isCompact_and_defined hεr k).1

end StageChainWithPlanes

namespace StageChainWithAdjustmentBound

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {cadj : ℝ}

theorem slim_face_chart (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj) (hεr : εr < 1 / 2)
    (k : P.zero.finite_centres.toFinset) {q : X}
    (hqF : q ∈ zspFace P.toLocalChartFamily P.zero k C.E)
    (hqU : C.slimMap q ∈ C.slimBs) :
    ∃ i : P.slim.finite_centres.toFinset, q ∈ slimChartDomain P.toLocalChartAtlas i ∧
      (∀ y ∈ slimChartDomain P.toLocalChartAtlas i,
        C.toChain.slimChartCoord i y ∈ ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ)) ∧
        C.slimParam i (C.toChain.slimChartCoord i y) = C.slimMap y) ∧
      DifferentiableAt ℝ (fun t => zspBaseFun P k (C.slimParam i t))
        (C.toChain.slimChartCoord i q) ∧
      deriv (fun t => zspBaseFun P k (C.slimParam i t))
        (C.toChain.slimChartCoord i q) ≠ 0 ∧
      zspBaseFun P k (C.slimParam i (C.toChain.slimChartCoord i q)) = 0 := by
  obtain ⟨i, hY, -, hloc⟩ := C.slim_chart_local hqU
  obtain ⟨O, -, hFO, hOprop, hdne⟩ :=
    (C.toStageChainWithPlanes.zeroDomain_isCompact_and_defined hεr k).2.2.2.2.2.2
  have hR : (0 : ℝ) < (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius :=
    (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos
  have h1 : 99 / 100 * (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius <
      (C.E q (.inr (.inr (.inr (.inl k))))).snd := (hOprop q (hFO hqF)).1
  have hvq : 0 < (C.E q (.inr (.inr (.inr (.inl k))))).snd := by
    linarith only [hR, h1]
  have hfq : C.slimParam i (C.toChain.slimChartCoord i q) = C.slimMap q :=
    (hloc q hY).2
  have hzero : zspBaseFun P k (C.slimMap q) = 0 := by
    rw [C.baseFun_slimMap k q, hqF.2, mul_div_assoc, div_self hvq.ne', mul_one, sub_self]
  have hbk : ContDiffAt ℝ ∞ (zspBaseFun P k) (C.slimMap q) :=
    zero_base_function_smooth (κ := GlobalBlockIndex P.toLocalChartFamily P.zero)
      (.inr (.inr (.inr (.inl k)))) (C.slimMap q) (by
        simp only [StageChainWithPlanes.slimMap, gafStageQ_starProjection_zeroTag P 2 k]
        exact hvq.ne')
  have hψ : DifferentiableAt ℝ (C.slimParam i) (C.toChain.slimChartCoord i q) :=
    ((C.slimParam_spec i).1.contDiffAt (isOpen_ball.mem_nhds (hloc q hY).1)).differentiableAt
      (by simp)
  have hh : DifferentiableAt ℝ (fun t => zspBaseFun P k (C.slimParam i t))
      (C.toChain.slimChartCoord i q) := by
    have hb' : DifferentiableAt ℝ (zspBaseFun P k)
        (C.slimParam i (C.toChain.slimChartCoord i q)) := by
      rw [hfq]
      exact hbk.differentiableAt (by simp)
    exact hb'.comp _ hψ
  have heq : (fun y => ((C.E y (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
      (C.E y (.inr (.inr (.inr (.inl k))))).snd - 2 / 5) =ᶠ[𝓝 q]
      (fun t => zspBaseFun P k (C.slimParam i t)) ∘
        C.toChain.slimChartCoord i := by
    filter_upwards [(isOpen_slimChartDomain P.toLocalChartAtlas i).mem_nhds hY] with y hy
    exact ((congrArg (zspBaseFun P k) (hloc y hy).2).trans
      (C.baseFun_slimMap k y)).symm
  have hg : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (C.toChain.slimChartCoord i) q :=
    ((C.contMDiff_slimCoord i) q).mdifferentiableAt (by simp)
  refine ⟨i, hY, hloc, hh, ?_, ?_⟩
  · exact deriv_ne_zero_of_eventuallyEq_comp heq hg hh (hdne q hqF)
  · rw [hfq]
    exact hzero

theorem slim_fibre (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj) (hεr : εr < 1 / 2)
    {w : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hw : w ∈ C.slimBs) :
    C.slimMap ⁻¹' {w} ⊆ interior C.zeroUnion ∨
      C.slimMap ⁻¹' {w} ⊆ (interior C.zeroUnion)ᶜ := by
  let F : Set X := C.slimMap ⁻¹' {w}
  let Z : P.zero.finite_centres.toFinset → Set X :=
    fun k => zspDomain P.toLocalChartFamily P.zero k C.E
  have hclk : ∀ k, IsClosed (Z k) := fun k =>
    (C.toStageChainWithPlanes.zeroDomain_isCompact_and_defined hεr k).1.isClosed
  obtain ⟨hfrk, hfrU⟩ := DifferentialGeometry.Topology.frontier_iUnion_of_finite_disjoint_isClosed Z hclk
    (fun k k' hkk => C.toStageChainWithPlanes.disjoint hεr hkk)
  obtain ⟨i, hi⟩ := mem_iUnion.mp hw.2
  have hcon : IsConnected F :=
    (C.toStageChainWithPlanes.slim_whole_fibre C.c_two_lt w hw.1 i hi.1 hi.2).2.2.2
  by_cases hmeet : ∃ k : P.zero.finite_centres.toFinset, (F ∩ frontier (Z k)).Nonempty
  · obtain ⟨k, p, hpF, hp⟩ := hmeet
    refine Or.inr fun q hq => hfrk k ?_
    have hpq := (show _ = w from hpF).trans (show _ = w from hq).symm
    exact (StageChainWithPlanes.face_saturated (Ĉ := C.toStageChainWithPlanes) (k := k) hεr 2
      hpq).mp hp
  · have hF : F ⊆ interior (⋃ k : P.zero.finite_centres.toFinset, Z k) ∪
        (closure (⋃ k : P.zero.finite_centres.toFinset, Z k))ᶜ := by
      intro x hx
      by_cases hxi : x ∈ interior (⋃ k : P.zero.finite_centres.toFinset, Z k)
      · exact Or.inl hxi
      · refine Or.inr fun hxc => ?_
        have hxf : x ∈ frontier (⋃ k : P.zero.finite_centres.toFinset, Z k) := ⟨hxc, hxi⟩
        rw [hfrU] at hxf
        obtain ⟨k, hk⟩ := mem_iUnion.mp hxf
        exact hmeet ⟨k, ⟨x, hx, hk⟩⟩
    rcases IsPreconnected.subset_or_subset isOpen_interior isClosed_closure.isOpen_compl
        (disjoint_compl_right_iff_subset.mpr interior_subset_closure) hF hcon.isPreconnected with
      h | h
    · exact Or.inl h
    · exact Or.inr (h.trans (compl_subset_compl.mpr interior_subset_closure))

theorem slim_saturated (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) :
    (interior C.zeroUnion)ᶜ ∩ C.slimMap ⁻¹' C.slimBs =
        C.slimMap ⁻¹' C.slimBs ∩ C.slimMap ⁻¹' C.slimC3 ∧
      C.slimC3 ⊆ C.slimBs ∧
      IsClosed (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs) ∧
      C.slimBs \ C.slimMap '' C.zeroUnion ⊆
        Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs) ∧
      C.slimC3 \
          Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs) ⊆
        C.slimFacePoints := by
  have honto : ∀ w ∈ C.slimBs, ∃ p, C.slimMap p = w := by
    have honto' := fun (w : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
        (hw : w ∈ C.slimBs) => C.toStageChainWithPlanes.slim_onto w hw.1
    intro w hw
    simpa only [StageChainWithPlanes.slimMap] using honto' w hw
  have h := DifferentialGeometry.Topology.relative_frontier_image_of_saturated_closed_union
    C.slimMap C.slimBs
    (fun k : P.zero.finite_centres.toFinset =>
      zspDomain P.toLocalChartFamily P.zero k C.E)
    (fun _ hw => C.slim_fibre hεr hw)
    ((C.isCompact_zeroUnion hεr).image C.continuous_slimMap).isClosed
    honto
    (IsClosedMap.restrictPreimage (Continuous.isClosedMap C.continuous_slimMap)
      C.slimBs)
    (fun k => (C.toStageChainWithPlanes.zeroDomain_isCompact_and_defined hεr k).1.isClosed)
  simpa only [StageChainWithPlanes.slimC3, StageChainWithPlanes.zeroUnion,
    StageChainWithPlanes.slimFacePoints] using h

end StageChainWithAdjustmentBound

section Final

variable {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}

namespace StageChainWithAdjustmentBound

variable {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz oM}

theorem slim_face_fibre
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) (k : P.zero.finite_centres.toFinset) {p : X}
    (hpF : p ∈ frontier (zspDomain P.toLocalChartFamily P.zero k C.E))
    (hpU : C.slimMap p ∈ C.slimBs) :
    C.slimMap ⁻¹' {C.slimMap p} =
      frontier (zspDomain P.toLocalChartFamily P.zero k C.E) := by
  have hfr := (C.toStageChainWithPlanes.zeroDomain_isCompact_and_defined hεr k).2.2.1
  have hsub : C.slimMap ⁻¹' {C.slimMap p} ⊆
      frontier (zspDomain P.toLocalChartFamily P.zero k C.E) :=
    C.toStageChainWithPlanes.whole_fibre hεr 2 k hpF
  refine Subset.antisymm hsub ?_
  rw [hfr] at hpF ⊢
  have hcon : IsConnected (zspFace P.toLocalChartFamily P.zero k C.E) :=
    ((C.toStageChainWithPlanes.zeroDomain_types hεr k).2.2.2 ⟨p, hpF⟩).2
  have : ConnectedSpace (zspFace P.toLocalChartFamily P.zero k C.E) :=
    isConnected_iff_connectedSpace.mp hcon
  set A : Set (zspFace P.toLocalChartFamily P.zero k C.E) :=
    Subtype.val ⁻¹' (C.slimMap ⁻¹' {C.slimMap p}) with hA
  have hAcl : IsClosed A :=
    (isClosed_singleton.preimage C.continuous_slimMap).preimage continuous_subtype_val
  have hAop : IsOpen A := by
    have hzero : ∀ {z : X}, z ∈ zspFace P.toLocalChartFamily P.zero k C.E →
        zspBaseFun P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections k
          (C.slimMap z) = 0 := by
      intro z hz
      have hv : 0 < (C.E z (.inr (.inr (.inr (.inl k))))).snd := by
        have hR := (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos
        linarith [hz.1, hR]
      rw [C.baseFun_slimMap k z, hz.2, mul_div_assoc, div_self hv.ne', mul_one, sub_self]
    refine isOpen_iff_forall_mem_open.mpr fun x hx => ?_
    have hxw : C.slimMap x.1 = C.slimMap p := hx
    have hxU : C.slimMap x.1 ∈ C.slimBs := by
      rw [hxw]
      exact hpU
    obtain ⟨i, hY, hloc, hh, hne, -⟩ := C.slim_face_chart hεr k x.2 hxU
    obtain ⟨O, hO, htO, hiso⟩ := exists_isolated_zero hh hne
    have hgc : Continuous (C.toChain.slimChartCoord i) :=
      (C.contMDiff_slimCoord i).continuous
    refine ⟨Subtype.val ⁻¹' (slimChartDomain P.toLocalChartAtlas i ∩
      C.toChain.slimChartCoord i ⁻¹' O), fun y hy => ?_,
      ((isOpen_slimChartDomain P.toLocalChartAtlas i).inter (hO.preimage hgc)).preimage
        continuous_subtype_val, ⟨hY, htO⟩⟩
    have hy0 : zspBaseFun P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections k
        (C.slimParam i (C.toChain.slimChartCoord i y.1)) =
        zspBaseFun P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections k
          (C.slimParam i (C.toChain.slimChartCoord i x.1)) := by
      rw [(hloc y.1 hy.1).2, (hloc x.1 hY).2]
      exact (hzero y.2).trans (hzero x.2).symm
    have ht := hiso _ hy.2 hy0
    change C.slimMap y.1 = C.slimMap p
    calc C.slimMap y.1
        = C.slimParam i (C.toChain.slimChartCoord i y.1) :=
          ((hloc y.1 hy.1).2).symm
      _ = C.slimParam i (C.toChain.slimChartCoord i x.1) := by rw [ht]
      _ = C.slimMap x.1 := (hloc x.1 hY).2
      _ = C.slimMap p := hxw
  have hpA : (⟨p, hpF⟩ : zspFace P.toLocalChartFamily P.zero k C.E) ∈ A := rfl
  rcases isClopen_iff.mp ⟨hAcl, hAop⟩ with h | h
  · rw [h] at hpA
    exact absurd hpA (notMem_empty _)
  · intro y hy
    have : (⟨y, hy⟩ : zspFace P.toLocalChartFamily P.zero k C.E) ∈ A := by
      rw [h]
      exact mem_univ _
    exact this

theorem slim_face_points
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) :
    (∀ k : P.zero.finite_centres.toFinset, (C.slimMap ''
      (frontier (zspDomain P.toLocalChartFamily P.zero k C.E) ∩
        C.slimMap ⁻¹' C.slimBs)).Subsingleton) ∧
      C.slimFacePoints.Finite := by
  have hsub : ∀ k : P.zero.finite_centres.toFinset, (C.slimMap ''
      (frontier (zspDomain P.toLocalChartFamily P.zero k C.E) ∩
        C.slimMap ⁻¹' C.slimBs)).Subsingleton := by
    rintro k _ ⟨p, ⟨hpF, hpU⟩, rfl⟩ _ ⟨q, ⟨hqF, -⟩, rfl⟩
    have h := C.slim_face_fibre hεr k hpF hpU
    have hq : q ∈ C.slimMap ⁻¹' {C.slimMap p} := by
      rw [h]
      exact hqF
    exact hq.symm
  exact ⟨hsub, finite_iUnion fun k => (hsub k).finite⟩

theorem slim_regular
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) :
    C.slimC3 ⊆ closure
      (Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs)) := by
  obtain ⟨-, -, -, hrel, hfront⟩ := C.slim_saturated hεr
  intro w hw
  by_cases hwi : w ∈ Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs)
  · exact subset_closure hwi
  obtain ⟨k, q, ⟨hqF, hqU⟩, rfl⟩ := mem_iUnion.mp (hfront ⟨hw, hwi⟩)
  have hfr := (C.toStageChainWithPlanes.zeroDomain_isCompact_and_defined hεr k).2.2.1
  have hqF' : q ∈ zspFace P.toLocalChartFamily P.zero k C.E := hfr ▸ hqF
  obtain ⟨i, hY, hloc, hh, hne, h0⟩ := C.slim_face_chart hεr k hqF' hqU
  obtain ⟨-, -, -, -, -, -, O, hO, hFO, hOprop, -⟩ := C.toStageChainWithPlanes.zeroDomain_isCompact_and_defined hεr k
  set Vn : Set X := O ∩ ⋂ l ∈ ({k}ᶜ : Set P.zero.finite_centres.toFinset),
    (zspDomain P.toLocalChartFamily P.zero l C.E)ᶜ with hVn
  have hVo : IsOpen Vn := hO.inter ((toFinite _).isOpen_biInter fun l _ =>
    (C.toStageChainWithPlanes.zeroDomain_isCompact_and_defined hεr l).1.isClosed.isOpen_compl)
  have hfib : C.slimMap ⁻¹' {C.slimMap q} ⊆ Vn := by
    rw [C.slim_face_fibre hεr k hqF hqU, hfr]
    intro y hy
    refine ⟨hFO hy, mem_iInter₂.mpr fun l hl => ?_⟩
    have hyk : y ∈ zspDomain P.toLocalChartFamily P.zero k C.E :=
      (C.toStageChainWithPlanes.zeroDomain_isCompact_and_defined hεr k).1.isClosed.frontier_subset (hfr ▸ hy)
    exact Set.disjoint_left.mp (C.toStageChainWithPlanes.disjoint hεr
      (Ne.symm (show l ≠ k from hl))) hyk
  have hGc : IsClosed (C.slimMap '' Vnᶜ) :=
    (hVo.isClosed_compl.isCompact.image C.continuous_slimMap).isClosed
  have hqG : C.slimMap q ∉ C.slimMap '' Vnᶜ := by
    rintro ⟨y, hy, hyq⟩
    exact hy (hfib hyq)
  have hdom : C.toChain.slimChartCoord i q ∈ C.slimAtlas.dom i := by
    refine ⟨(hloc q hY).1, ?_⟩
    change C.slimParam i (C.toChain.slimChartCoord i q) ∈
      slimRatio P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas
    rw [(hloc q hY).2]
    exact hqU.2
  have hψc : ContinuousAt (C.slimParam i) (C.toChain.slimChartCoord i q) :=
    (C.slimAtlas.continuousOn_param i).continuousAt
      ((C.slimAtlas.isOpen_dom i).mem_nhds hdom)
  rw [_root_.mem_closure_iff]
  intro N hN hqN
  have hT : C.slimAtlas.dom i ∩ C.slimParam i ⁻¹' (N ∩ (C.slimMap '' Vnᶜ)ᶜ) ∈
      𝓝 (C.toChain.slimChartCoord i q) := by
    refine Filter.inter_mem ((C.slimAtlas.isOpen_dom i).mem_nhds hdom)
      (hψc.preimage_mem_nhds ?_)
    rw [(hloc q hY).2]
    exact (hN.inter hGc.isOpen_compl).mem_nhds ⟨hqN, hqG⟩
  obtain ⟨t, ⟨htd, htN, htG⟩, hpos⟩ :=
    DifferentialGeometry.Analysis.exists_pos_near_of_simple_zero hh hne h0 hT
  have htB : C.slimParam i t ∈ C.slimBs := C.slimAtlas.param_mem htd
  refine ⟨C.slimParam i t, htN, hrel ⟨htB, ?_⟩⟩
  rintro ⟨y, hyZ, hyt⟩
  have hyV : y ∈ Vn := by
    by_contra hyV
    exact htG ⟨y, hyV, hyt⟩
  obtain ⟨l, hl⟩ := mem_iUnion.mp hyZ
  have hlk : l = k := by
    by_contra hlk
    exact (mem_iInter₂.mp hyV.2 l hlk) hl
  subst hlk
  have hneg := ((hOprop y hyV.1).2.2).mp hl
  rw [← C.baseFun_slimMap l y] at hneg
  have hyt' : C.slimMap y = C.slimParam i t := hyt
  rw [hyt'] at hneg
  linarith

end StageChainWithAdjustmentBound

theorem slim_zero_face_structure
    {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM}
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) :
    (∀ (k : P.zero.finite_centres.toFinset) (p : X),
      p ∈ frontier (zspDomain P.toLocalChartFamily P.zero k C.E) →
      C.slimMap p ∈ C.slimBs →
      C.slimMap ⁻¹' {C.slimMap p} =
        frontier (zspDomain P.toLocalChartFamily P.zero k C.E)) ∧
    C.slimFacePoints.Finite ∧
    (interior C.zeroUnion)ᶜ ∩ C.slimMap ⁻¹' C.slimBs =
      C.slimMap ⁻¹' C.slimBs ∩ C.slimMap ⁻¹' C.slimC3 ∧
    C.slimC3 ⊆ C.slimBs ∧
    IsClosed (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs) ∧
    C.slimC3 ⊆
      closure (Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs)) ∧
    C.slimC3 \
        Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs) ⊆
      C.slimFacePoints := by
  obtain ⟨h1, h2, h3, -, h5⟩ := C.slim_saturated hεr
  exact ⟨fun k p hp hpU => C.slim_face_fibre hεr k hp hpU,
    (C.slim_face_points hεr).2, h1, h2, h3, C.slim_regular hεr, h5⟩

end Final

end DifferentialGeometry.Geometry.Collapse
