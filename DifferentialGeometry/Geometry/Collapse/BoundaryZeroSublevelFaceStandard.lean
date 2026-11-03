module

public import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.Injectivity
public import DifferentialGeometry.Geometry.Collapse.BoundaryZeroSublevelChartFamily

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.MetricGeometry DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] LocalChartFamilyWithZeroModelsOn.instMetricN LocalChartFamilyWithZeroModelsOn.instChartedN
  LocalChartFamilyWithZeroModelsOn.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}

theorem BoundaryLocalChartFamilyWithZeroSublevelTypes.frontier_zero_sublevel
    (P : BoundaryLocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz U₁ U₂ Ue₁ Ue₂ oM) {c : X} (hc : c ∈ P.zero.centres) {a : ℝ}
    (ha : a ∈ Icc (1 / 5 : ℝ) 2) :
    frontier {x | (P.zero.zero c hc).radial x ≤ a} = {x | (P.zero.zero c hc).radial x = a} := by
  have hR := (P.zero.zero c hc).radius_pos
  obtain ⟨hlip, -, -, -, -, -, -, -, -, -, ⟨O', hO'o, hO'sub, hO'sm, hne⟩, -⟩ :=
    (P.zero.zero c hc).radial_spec
  have hηc : Continuous (P.zero.zero c hc).radial :=
    @LipschitzWith.continuous X ℝ (mX.rescale ((P.zero.zero c hc).radius)⁻¹
      (inv_pos.mpr hR)).toPseudoEMetricSpace _ _ _ hlip
  have hlevel : ∀ q, (P.zero.zero c hc).radial q = a → q ∈ O' := fun q hq =>
    hO'sub (show (P.zero.zero c hc).radial q ∈ Icc (1 / 5 : ℝ) 2 by rw [hq]; exact ha)
  exact frontier_sublevel_eq_level_of_regular (I := 𝓘(ℝ, E3)) hηc fun q hq =>
    ⟨((hO'sm.contMDiffAt (hO'o.mem_nhds (hlevel q hq))).of_le (by norm_num)),
      mfderiv_ne_zero_of_gradFun_ne_zero _ (hne q (hlevel q hq))⟩

theorem BoundaryLocalChartFamilyWithZeroSublevelTypes.zero_face_standard_param
    (P : BoundaryLocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz U₁ U₂ Ue₁ Ue₂ oM) {c : X} (hc : c ∈ P.zero.centres) {a : ℝ}
    (ha : a ∈ Icc (1 / 5 : ℝ) 2) :
    CompactSpace X ∨
    (∃ e : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.ClosureSphere.{0} → X, IsSmoothEmbedding (𝓡 2) I3 ∞ e ∧
      range e = {x | (P.zero.zero c hc).radial x = a}) ∨
    (∃ e : Topology.Torus → X, IsSmoothEmbedding torusModel I3 ∞ e ∧
      range e = {x | (P.zero.zero c hc).radial x = a}) := by
  have hfr := P.frontier_zero_sublevel hc ha
  have hA := P.isClosed_zero_sublevel hc a
  rcases zero_sublevel_frontier_standard_param (oM := oM) hA
      (P.zero_sublevel_types c hc a ha) with ⟨-, hf⟩ | ⟨e, he, hr⟩ | ⟨e, he, hr⟩
  · rcases P.zero_sublevel_types c hc a ha with h | h | h | h | h
    · obtain ⟨-, hN, ⟨D⟩, -⟩ := h
      refine Or.inl ⟨?_⟩
      have h1 : IsCompact (range D.symm) := by
        simpa only [Set.image_univ] using
          hN.isCompact_univ.image D.symm.continuous
      have h2 : range D.symm = univ := D.symm.toEquiv.surjective.range_eq
      rw [h2] at h1
      exact h1
    · obtain ⟨e, -, hr⟩ := h.frontier_standard_param hA
      have hne : (Metric.sphere (0 : E3) 1).Nonempty :=
        NormedSpace.sphere_nonempty.mpr zero_le_one
      let z : Metric.sphere (0 : E3) 1 := ⟨hne.choose, hne.choose_spec⟩
      have hz : e z ∈ range e := ⟨z, rfl⟩
      rw [hr, hf] at hz
      exact hz.elim
    · obtain ⟨e, -, hr⟩ := h.frontier_standard_param hA
      let z : Topology.Torus := (1, 1)
      have hz : e z ∈ range e := ⟨z, rfl⟩
      rw [hr, hf] at hz
      exact hz.elim
    · obtain ⟨e, -, hr⟩ := h.frontier_standard_param hA
      have hne : (Metric.sphere (0 : E3) 1).Nonempty :=
        NormedSpace.sphere_nonempty.mpr zero_le_one
      let z : Metric.sphere (0 : E3) 1 := ⟨hne.choose, hne.choose_spec⟩
      have hz : e z ∈ range e := ⟨z, rfl⟩
      rw [hr, hf] at hz
      exact hz.elim
    · obtain ⟨e, -, hr⟩ := h.frontier_standard_param hA
      let z : Topology.Torus := (1, 1)
      have hz : e z ∈ range e := ⟨z, rfl⟩
      rw [hr, hf] at hz
      exact hz.elim
  · exact Or.inr (Or.inl ⟨e, he, hr.trans hfr⟩)
  · exact Or.inr (Or.inr ⟨e, he, hr.trans hfr⟩)

end DifferentialGeometry.Geometry.Collapse
