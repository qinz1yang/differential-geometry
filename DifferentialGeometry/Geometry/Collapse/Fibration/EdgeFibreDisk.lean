module

public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainEdgeSlimCharts
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainEdgeInterior
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainEdgeMarkerConvention
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainSubmersion
public import DifferentialGeometry.Analysis.LinearAlgebra.Conorm
public import DifferentialGeometry.Geometry.Comparison.Toponogov.SmoothRankTwoReference
public import DifferentialGeometry.Geometry.Collapse.Fibration.EdgeLevelDisk
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainEdpHeightApplications
public import DifferentialGeometry.Topology.Manifold.MFDeriv.Affine
public import DifferentialGeometry.Topology.Manifold.MFDeriv.Surjectivity

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

section EdgeWholeDisk

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem StageChain.whole_disk
    {L : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz}
    (C : StageChain L.toLocalChartAtlas Kj Ξ Γ S eg c cw) (hcw : 0 ≤ cw 0)
    (hSΞ : S 0 ≤ Ξ 0 / 10000) (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hσc : σc ≤ 1 / 1000) (hb : b * (1000 * Δ) ≤ 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
    (hβc1 : βc ≤ 1 / 100000) {j : X} (hj : j ∈ L.edge.centres) {a : ℝ} (ha : |a| < 4 * Δ) :
    let jF : L.edge.finite_centres.toFinset := ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩
    let t : X → ℝ := fun z => L.edge.smoothing z / ρ z
    let A : X → ℝ := fun z => EuclideanSpace.proj (0 : Fin 2)
      (gafHeightVector L.toLocalChartFamily L.zero (C.E z))
    let Tq : X → ℝ := fun z => A z / C.scale z
    let gq : X → ℝ := fun z => EuclideanSpace.proj (0 : Fin 2)
      (gafEdgeVector L.toLocalChartFamily L.zero jF (C.E z)) / ρ j
    let Y : Set X := {p | p ∈ ball j (100 * Δ * ρ j) ∧ |L.edge.coord j p| < 5 * Δ ∧ t p < 5 * Δ}
    ∃ φ : ClosedCell 2 → X, IsSmoothEmbedding (𝓡∂ 2) 𝓘(ℝ, E3) ∞ φ ∧
      range φ = {p | p ∈ Y ∧ gq p = a ∧ Tq p ≤ 4 * Δ} ∧
      range (φ ∘ cellBoundaryInclusion 2) = {p | p ∈ Y ∧ gq p = a ∧ Tq p = 4 * Δ} := by
  intro jF t A Tq gq Y
  have hstd : 0 ≤ Λ ∧ 1 ≤ Δ ∧ μ ≤ 1 / 100 ∧ τ ≤ 1 / 100 ∧ 1000000 * Δ * Λ < 1 / 100000 ∧
    4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax ∧ e < 1 / 40 ∧ 1600 * (1000000 * Δ) ≤ T ∧
    0 ≤ σs ∧ σs ≤ 1 / 100 ∧ σc ∈ Icc (0 : ℝ) 1 ∧ γc ∈ Icc (0 : ℝ) 1 ∧ εr ∈ Icc (0 : ℝ) 1 := C.conditions.std
  obtain ⟨hΛ, hΔ, -, -, hLΛ, -⟩ := hstd
  have hΔ0 : 0 < Δ := lt_of_lt_of_le zero_lt_one hΔ
  have hlam : 100 * Δ * Λ ≤ 1 / 10 ^ 8 := by
    nlinarith only [hLΛ]
  have hYo : IsOpen Y := isOpen_edgeSource L hj
  obtain ⟨-, hηs, hHs, hdη, -⟩ := edge_buffer L.toLocalChartFamilyE hΔ hμ hτ hlam hσc hb hj
  obtain ⟨Q, hQc, hQY, hQa⟩ := trace_compact C hcw hSΞ hc hϑ hε0 hε hμ hτ hσc hb hj
  obtain ⟨hint, -⟩ := hQa a ha
  obtain ⟨φ₀, hφ₀, hφ₀r, hφ₀b⟩ := L.edge_levelDisk hΔ hμ hτ hlam hσc hb hγc hγc1 hβc1 hj ha
  obtain ⟨-, -, hT, hg⟩ := (C.contMDiff_height_scale_and_normalized_coordinates).2
  obtain ⟨Hd, hHd, -, -, -, hedge⟩ := C.derivative
  have htr := C.edge_trace hcw hSΞ hc hϑ hε0 hε hj
  obtain ⟨hcn, hco⟩ := C.edge_homotopy_conorm hcw hSΞ hc hϑ hε0 hε hγc hγc1 hβc1 hj
  let O : TopologicalSpace.Opens X := ⟨Y, hYo⟩
  have hfst : ContMDiff (𝓘(ℝ, E3).prod 𝓘(ℝ)) 𝓘(ℝ, E3) ∞ (Prod.fst : X × ℝ → X) :=
    contMDiff_fst
  have hsnd : ContMDiff (𝓘(ℝ, E3).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (Prod.snd : X × ℝ → ℝ) := contMDiff_snd
  have hgq : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ) ∞ gq := hg jF
  have hTq : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ) ∞ Tq := hT
  have hh : ContMDiffOn (𝓘(ℝ, E3).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun q : X × ℝ => (1 - q.2) * L.edge.coord j q.1 + q.2 * gq q.1) ((O : Set X) ×ˢ univ) :=
    ((contMDiff_const.sub hsnd).contMDiffOn.mul
      (hηs.comp hfst.contMDiffOn Set.mapsTo_fst_prod)).add
      (hsnd.contMDiffOn.mul (hgq.comp hfst).contMDiffOn)
  have hT' : ContMDiffOn (𝓘(ℝ, E3).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun q : X × ℝ => (1 - q.2) * edgeRowHeight Δ L.edge.smoothing ρ q.1 + q.2 * Tq q.1)
      ((O : Set X) ×ˢ univ) :=
    ((contMDiff_const.sub hsnd).contMDiffOn.mul
      (hHs.comp hfst.contMDiffOn Set.mapsTo_fst_prod)).add
      (hsnd.contMDiffOn.mul (hTq.comp hfst).contMDiffOn)
  have hηY : ∀ y ∈ Y, ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ) ∞ (L.edge.coord j) y := fun y hy =>
    hηs.contMDiffAt (hYo.mem_nhds hy)
  have hHY : ∀ y ∈ Y, ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ) ∞ (edgeRowHeight Δ L.edge.smoothing ρ) y :=
    fun y hy => hHs.contMDiffAt (hYo.mem_nhds hy)
  have hreg : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ y ∈ (O : Set X),
      (1 - θ) * L.edge.coord j y + θ * gq y = a →
      (1 - θ) * edgeRowHeight Δ L.edge.smoothing ρ y + θ * Tq y ≤ 4 * Δ →
      Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ) (fun z => (1 - θ) * L.edge.coord j z + θ * gq z) y) := by
    intro θ hθ y hy _ _
    obtain ⟨w, hwg, hw⟩ := hdη y hy
    have hrj := hρ j
    have h0 := hedge jF y hy.1 (lt_trans hy.2.1 (by linarith only [hΔ0]))
      (lt_trans hy.2.2 (by linarith only [hΔ0])) w
    rw [hwg, ← mul_pow, inv_mul_cancel₀ (ne_of_gt hrj), one_pow, Real.sqrt_one, mul_one] at h0
    refine DifferentialGeometry.Topology.Manifold.MFDeriv.surjective_mfderiv_of_mvfderiv_ne_zero (I := 𝓘(ℝ, E3))
      (f := fun z => (1 - θ) * L.edge.coord j z + θ * gq z) (x := y) w ?_
    rw [DifferentialGeometry.Manifold.mvfderiv_convex_comb θ (hηY y hy) hgq.contMDiffAt w]
    change |mvfderiv 𝓘(ℝ, E3) gq y w - mvfderiv 𝓘(ℝ, E3) (L.edge.coord j) y w| ≤ Hd at h0
    have h1 := abs_le.mp h0
    have hηpos : 0 < mvfderiv 𝓘(ℝ, E3) (L.edge.coord j) y w :=
      lt_trans (by norm_num : (0 : ℝ) < 99 / 100) hw
    have hgpos : 0 < mvfderiv 𝓘(ℝ, E3) gq y w := by
      linarith only [h1.1, hHd, hc, hw]
    by_cases hθ1 : θ = 1
    · simpa only [hθ1, sub_self, zero_mul, one_mul, zero_add] using ne_of_gt hgpos
    · exact ne_of_gt (add_pos_of_pos_of_nonneg
        (mul_pos (sub_pos.mpr (lt_of_le_of_ne hθ.2 hθ1)) hηpos)
        (mul_nonneg hθ.1 hgpos.le))
  have hface : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ y ∈ (O : Set X),
      (1 - θ) * L.edge.coord j y + θ * gq y = a →
      (1 - θ) * edgeRowHeight Δ L.edge.smoothing ρ y + θ * Tq y = 4 * Δ →
      Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ × ℝ) (fun z =>
        ((1 - θ) * L.edge.coord j z + θ * gq z,
          (1 - θ) * edgeRowHeight Δ L.edge.smoothing ρ z + θ * Tq z)) y) := by
    intro θ hθ y hy hfib hH
    obtain ⟨-, -, hrim⟩ := htr θ hθ y hy.1 hy.2.1 hy.2.2 a ha hfib hH.le
    obtain ⟨-, ht1, ht2⟩ := hrim hH
    have hf' : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ) ∞
        (fun z => (1 - θ) * L.edge.coord j z + θ * gq z) y :=
      (contMDiffAt_const.mul (hηY y hy)).add (contMDiffAt_const.mul hgq.contMDiffAt)
    have hh' : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ) ∞
        (fun z => (1 - θ) * edgeRowHeight Δ L.edge.smoothing ρ z + θ * Tq z) y :=
      (contMDiffAt_const.mul (hHY y hy)).add (contMDiffAt_const.mul hTq.contMDiffAt)
    have hsurj : Surjective (mvfderiv (I := 𝓘(ℝ, E3)) (Comparison.Toponogov.edgeReferenceCoordinates
        ![fun z => (1 - θ) * L.edge.coord j z + θ * gq z,
          fun z => (1 - θ) * edgeRowHeight Δ L.edge.smoothing ρ z + θ * Tq z]) y) := by
      refine surjective_of_conorm_pos (mvfderiv (I := 𝓘(ℝ, E3)) (Comparison.Toponogov.edgeReferenceCoordinates
        ![fun z => (1 - θ) * L.edge.coord j z + θ * gq z,
          fun z => (1 - θ) * edgeRowHeight Δ L.edge.smoothing ρ z + θ * Tq z]) y).toLinearMap
        (fun ξ hξ => ?_)
      have hcoW := hco y hy.1 hy.2.1 ht1 ht2 θ hθ ξ hξ
      obtain ⟨W, -, hW⟩ := hcoW
      exact ⟨W, by
        change 0 < inner ℝ (mvfderiv 𝓘(ℝ, E3) (Comparison.Toponogov.edgeReferenceCoordinates
          ![fun z => (1 - θ) * L.edge.coord j z + θ * gq z,
            fun z => (1 - θ) * edgeRowHeight Δ L.edge.smoothing ρ z + θ * Tq z]) y W) ξ
        exact lt_trans (sub_pos.mpr (lt_trans hcn (by norm_num))) hW⟩
    exact DifferentialGeometry.Topology.Manifold.MFDeriv.surjective_mfderiv_prodMk_of_mvfderiv
      hf' hh'
      (Comparison.Toponogov.pair_form_of_surjective_edgeReferenceCoordinates hf' hh' hsurj)
  have hloc : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ y ∈ (O : Set X),
      (1 - θ) * L.edge.coord j y + θ * gq y = a →
      (1 - θ) * edgeRowHeight Δ L.edge.smoothing ρ y + θ * Tq y ≤ 4 * Δ → y ∈ Q :=
    fun θ hθ y hy hfib hH => interior_subset (hint θ hθ y hy hfib hH)
  have hmemY : ∀ p, p ∈ ball j (100 * Δ * ρ j) → |L.edge.coord j p| < 5 * Δ →
      edgeRowHeight Δ L.edge.smoothing ρ p ≤ 4 * Δ → p ∈ Y := fun p hp hη hH =>
    ⟨hp, hη, lt_of_le_of_lt ((edgeRowHeight_le_iff hΔ0).mp hH) (by linarith only [hΔ0])⟩
  have hφ₀r' : range φ₀ = {y | y ∈ (O : Set X) ∧ (1 - 0) * L.edge.coord j y + 0 * gq y = a ∧
      (1 - 0) * edgeRowHeight Δ L.edge.smoothing ρ y + 0 * Tq y ≤ 4 * Δ} := by
    rw [hφ₀r]
    ext p
    simp only [mem_ofPred_eq, sub_zero, one_mul, zero_mul, add_zero]
    constructor
    · rintro ⟨hp, hη, hH⟩
      exact ⟨hmemY p hp (by rw [hη]; linarith only [ha, hΔ0]) hH, hη, hH⟩
    · rintro ⟨hp, hη, hH⟩
      exact ⟨hp.1, hη, hH⟩
  have hφ₀b' : range (φ₀ ∘ cellBoundaryInclusion 2) =
      {y | y ∈ (O : Set X) ∧ (1 - 0) * L.edge.coord j y + 0 * gq y = a ∧
        (1 - 0) * edgeRowHeight Δ L.edge.smoothing ρ y + 0 * Tq y = 4 * Δ} := by
    rw [hφ₀b]
    ext p
    simp only [mem_ofPred_eq, sub_zero, one_mul, zero_mul, add_zero]
    constructor
    · rintro ⟨hp, hη, hH⟩
      exact ⟨hmemY p hp (by rw [hη]; linarith only [ha, hΔ0]) hH.le, hη, hH⟩
    · rintro ⟨hp, hη, hH⟩
      exact ⟨hp.1, hη, hH⟩
  obtain ⟨φ, hφ, hr, hb', -⟩ :=
    DifferentialGeometry.Topology.Ehresmann.wholeDisk_of_compact_transverse_trace_opens
      (I := 𝓘(ℝ, E3)) O
      (fun q : X × ℝ => (1 - q.2) * L.edge.coord j q.1 + q.2 * gq q.1)
      (fun q : X × ℝ => (1 - q.2) * edgeRowHeight Δ L.edge.smoothing ρ q.1 + q.2 * Tq q.1)
      hh hT' a (4 * Δ) hreg hface hQc hQY hloc hφ₀ hφ₀r' hφ₀b'
  refine ⟨φ, hφ, ?_, ?_⟩
  · rw [hr]
    ext p
    simp only [mem_ofPred_eq, sub_self, zero_mul, one_mul, zero_add]
    rfl
  · rw [hb']
    ext p
    simp only [mem_ofPred_eq, sub_self, zero_mul, one_mul, zero_add]
    rfl
end EdgeWholeDisk

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}

namespace StageChainWithPlanes

theorem edgeFibre_disk
    {L : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz} (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw) (hΔ2 : 2 ≤ Δ)
    (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hσc : σc ≤ 1 / 1000) (hb : b * (1000 * Δ) ≤ 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
    (hβc1 : βc ≤ 1 / 100000) (k : L.edge.finite_centres.toFinset)
    {w : BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)}
    (hw : w ∈ Ĉ.toChain.finalBase 1 ∩ markedCondition
      (axisCoordCLM.comp (gafEdgeVector L.toLocalChartFamily L.zero k))
      (gafEdgeMarker L.toLocalChartFamily L.zero k) (ρ k.1) Δ)
    (hu : ‖blockVectorCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
      (.inr (.inr (.inl k))) w‖ < 4 * Δ * ρ k.1) :
    ∃ φ : ClosedCell 2 → X, IsSmoothEmbedding (𝓡∂ 2) 𝓘(ℝ, E3) ∞ φ ∧
      range φ = {x | (gafStageQ L.toLocalChartFamily L.zero 1).starProjection
          (Ĉ.toChain.E x) = w ∧ EuclideanSpace.proj (0 : Fin 2) (gafHeightVector
            L.toLocalChartFamily L.zero (Ĉ.toChain.E x)) / Ĉ.toChain.scale x ≤ 4 * Δ} ∧
      range (φ ∘ cellBoundaryInclusion 2) = {x |
        (gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x) = w ∧
          EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily L.zero
            (Ĉ.toChain.E x)) / Ĉ.toChain.scale x = 4 * Δ} := by
  have hΔ0 : 0 < Δ := by linarith only [hΔ2]
  have hk : k.1 ∈ L.edge.centres := (Set.Finite.mem_toFinset _).mp k.2
  have hrk := hρ k.1
  have hmark : gafEdgeMarker L.toLocalChartFamily L.zero k w = ρ k.1 :=
    Ĉ.edgeBase_marker k w hw
  set a : ℝ := ((ρ k.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector L.toLocalChartFamily
    L.zero k)) w with ha_def
  have ha_eq : a = (ρ k.1)⁻¹ * EuclideanSpace.proj (0 : Fin 2)
      (blockVectorCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
        (.inr (.inr (.inl k))) w) := rfl
  have ha : |a| < 4 * Δ := by
    rw [ha_eq, abs_mul, abs_inv, abs_of_pos hrk, inv_mul_lt_iff₀ hrk]
    exact (EuclideanSpace.abs_proj_zero_le_norm _).trans_lt (by linarith only [hu])
  obtain ⟨φ, hφ, hr, hb'⟩ := Ĉ.toChain.whole_disk (Ĉ.rough.cw_nonneg 0)
    (Ĉ.rough.sigma_le 0).le hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1 hβc1 hk ha
  have hiff : ∀ x : X, EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily
      L.zero (Ĉ.toChain.E x)) / Ĉ.toChain.scale x ≤ 4 * Δ →
      ((x ∈ ball k.1 (100 * Δ * ρ k.1) ∧ |L.edge.coord k.1 x| < 5 * Δ ∧
        L.edge.smoothing x / ρ x < 5 * Δ ∧
        EuclideanSpace.proj (0 : Fin 2) (gafEdgeVector L.toLocalChartFamily L.zero k
          (Ĉ.toChain.E x)) / ρ k.1 = a) ↔
        (gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x) = w) := by
    intro x hTx
    constructor
    · rintro ⟨hp, hη, ht, hga⟩
      have hmem := Ĉ.toChain.submersion_edge Ĉ.rough k hp hη ht
      refine ((Ĉ.edgeBase_chart k).2.1).injOn hmem.1 hw ?_
      have hvec : blockVectorCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
          (.inr (.inr (.inl k))) ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection
            (Ĉ.toChain.E x)) = blockVectorCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero
              => ℝ²) (.inr (.inr (.inl k))) (Ĉ.toChain.E x) :=
        gafStageQ_edgeVector L.toLocalChartAtlas k (Ĉ.toChain.E x)
      change (ρ k.1)⁻¹ * EuclideanSpace.proj (0 : Fin 2) (blockVectorCLM (V := fun _ :
        GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²) (.inr (.inr (.inl k)))
          ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x))) = a
      rw [hvec, ← hga, div_eq_inv_mul]
      rfl
    · intro hxw
      have hv : 9 / 10 * ρ k.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily
          L.zero => ℝ²) (.inr (.inr (.inl k))) ((gafStageQ L.toLocalChartFamily L.zero 1
          ).starProjection
            (Ĉ.toChain.E x)) := by
        rw [hxw]
        exact hw.2.1
      have hu' : ‖blockVectorCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
          (.inr (.inr (.inl k))) ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection
            (Ĉ.toChain.E x))‖ < 4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily
              L.zero => ℝ²) (.inr (.inr (.inl k))) ((gafStageQ L.toLocalChartFamily L.zero 1
          ).starProjection
                (Ĉ.toChain.E x)) := by
        rw [hxw]
        change ‖blockVectorCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
          (.inr (.inr (.inl k))) w‖ < 4 * Δ * gafEdgeMarker L.toLocalChartFamily L.zero k w
        rw [hmark]
        exact hu
      obtain ⟨hball, hη, ht, -⟩ := Ĉ.toChain.stageTwo_ratio_localization hΔ2 k hv hu'
        (Or.inr ⟨(Ĉ.toChain.scale_pos x).2, hTx⟩)
      refine ⟨hball, by linarith only [hη, hΔ2], by linarith only [ht, hΔ2], ?_⟩
      have hvec : blockVectorCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
          (.inr (.inr (.inl k))) ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection
            (Ĉ.toChain.E x)) = blockVectorCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero
              => ℝ²) (.inr (.inr (.inl k))) (Ĉ.toChain.E x) :=
        gafStageQ_edgeVector L.toLocalChartAtlas k (Ĉ.toChain.E x)
      rw [hxw] at hvec
      change EuclideanSpace.proj (0 : Fin 2) (blockVectorCLM (V := fun _ :
        GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²) (.inr (.inr (.inl k))) (Ĉ.toChain.E x)) /
          ρ k.1 = a
      rw [← hvec, ha_eq, div_eq_inv_mul]
  refine ⟨φ, hφ, ?_, ?_⟩
  · rw [hr]
    ext x
    constructor
    · rintro ⟨⟨hp, hη, ht⟩, hga, hT⟩
      exact ⟨(hiff x hT).mp ⟨hp, hη, ht, hga⟩, hT⟩
    · rintro ⟨hxw, hT⟩
      obtain ⟨hp, hη, ht, hga⟩ := (hiff x hT).mpr hxw
      exact ⟨⟨hp, hη, ht⟩, hga, hT⟩
  · rw [hb']
    ext x
    constructor
    · rintro ⟨⟨hp, hη, ht⟩, hga, hT⟩
      exact ⟨(hiff x hT.le).mp ⟨hp, hη, ht, hga⟩, hT⟩
    · rintro ⟨hxw, hT⟩
      obtain ⟨hp, hη, ht, hga⟩ := (hiff x hT.le).mpr hxw
      exact ⟨⟨hp, hη, ht⟩, hga, hT⟩

theorem fibre_disk_of_mem
    {L : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz} (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw) (hΔ2 : 2 ≤ Δ)
    (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hσc : σc ≤ 1 / 1000) (hb : b * (1000 * Δ) ≤ 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
    (hβc1 : βc ≤ 1 / 100000) {q₀ : X}
    (hwit : ∃ k : L.edge.finite_centres.toFinset,
      9 / 10 * ρ k.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
        (.inr (.inr (.inl k))) ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection
          (Ĉ.toChain.E q₀)) ∧
      ‖blockVectorCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
        (.inr (.inr (.inl k))) ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection
          (Ĉ.toChain.E q₀))‖ <
        4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
          (.inr (.inr (.inl k))) ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection
            (Ĉ.toChain.E q₀)))
    (hT : EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily L.zero
      (Ĉ.toChain.E q₀)) / Ĉ.toChain.scale q₀ ≤ 4 * Δ) :
    ∃ φ : ClosedCell 2 → X, IsSmoothEmbedding (𝓡∂ 2) 𝓘(ℝ, E3) ∞ φ ∧
      range φ = {x | (gafStageQ L.toLocalChartFamily L.zero 1).starProjection
          (Ĉ.toChain.E x) = (gafStageQ L.toLocalChartFamily L.zero 1).starProjection
            (Ĉ.toChain.E q₀) ∧ EuclideanSpace.proj (0 : Fin 2) (gafHeightVector
              L.toLocalChartFamily L.zero (Ĉ.toChain.E x)) / Ĉ.toChain.scale x ≤ 4 * Δ} ∧
      range (φ ∘ cellBoundaryInclusion 2) = {x |
        (gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x) =
          (gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E q₀) ∧
          EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily L.zero
            (Ĉ.toChain.E x)) / Ĉ.toChain.scale x = 4 * Δ} := by
  obtain ⟨k, hv, hu⟩ := hwit
  have hV : q₀ ∈ {p | L.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < Ĉ.toChain.scale p ∧
      EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily L.zero
        (Ĉ.toChain.E p)) / Ĉ.toChain.scale p ≤ 4 * Δ} :=
    Or.inr ⟨(Ĉ.toChain.scale_pos q₀).2, hT⟩
  obtain ⟨hball, hη, ht, -⟩ := Ĉ.toChain.stageTwo_ratio_localization hΔ2 k hv hu hV
  have hv' := hv
  have hu' := hu
  rw [gafStageQ_edgeMarker] at hv'
  rw [gafStageQ_edgeVector, gafStageQ_edgeMarker] at hu'
  have hmk : blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
      (.inr (.inr (.inl k))) (Ĉ.toChain.E q₀) = ρ k.1 :=
    Ĉ.marker_eq_of_ratio_ge hΔ2 k hv'.le hu' hV
  have hmem := Ĉ.toChain.submersion_edge Ĉ.rough k hball
    (by linarith only [hη, hΔ2])
    (by change L.edge.smoothing q₀ / ρ q₀ < 5 * Δ; linarith only [ht, hΔ2])
  refine Ĉ.edgeFibre_disk hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1 hβc1 k hmem.1 ?_
  rw [gafStageQ_edgeVector]
  rw [hmk] at hu'
  exact hu'

end StageChainWithPlanes

namespace StageChain

theorem edgeSublevel_preimage_isCompact
    {L : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz} (C : StageChain L.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    {K' : Set (BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²))}
    (hK : IsCompact K') :
    IsCompact ({x | (gafStageQ L.toLocalChartFamily L.zero 1).starProjection (C.E x) ∈ K'} ∩
      {x | EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily L.zero
        (C.E x)) / C.scale x ≤ 4 * Δ}) := by
  have hE := C.stage_smooth.2.2
  have hπ : Continuous (fun x => (gafStageQ L.toLocalChartFamily L.zero 1).starProjection
      (C.E x)) := (gafStageQ L.toLocalChartFamily L.zero 1).starProjection.continuous.comp
    hE.continuous
  have hT : Continuous (fun x => EuclideanSpace.proj (0 : Fin 2) (gafHeightVector
      L.toLocalChartFamily L.zero (C.E x)) / C.scale x) := (C.contMDiff_height_scale_and_normalized_coordinates).2.2.2.1.continuous
  exact ((hK.isClosed.preimage hπ).inter (isClosed_le hT continuous_const)).isCompact

end StageChain

theorem StageChainWithPlanes.fibre_disk
    {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM}
    (Ĉ : StageChainWithPlanes P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw)
    (hΔ2 : 2 ≤ Δ) (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hσc : σc ≤ 1 / 1000) (hb : b * (1000 * Δ) ≤ 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
    (hβc1 : βc ≤ 1 / 100000) {q₀ : X}
    (hwit : ∃ k : P.edge.finite_centres.toFinset,
      9 / 10 * ρ k.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (.inr (.inr (.inl k))) ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection
          (Ĉ.toChain.E q₀)) ∧
      ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (.inr (.inr (.inl k))) ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection
          (Ĉ.toChain.E q₀))‖ <
        4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (.inr (.inr (.inl k))) ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection
            (Ĉ.toChain.E q₀)))
    (hT : EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero
      (Ĉ.toChain.E q₀)) / Ĉ.toChain.scale q₀ ≤ 4 * Δ) :
    ∃ φ : ClosedCell 2 → X, IsSmoothEmbedding (𝓡∂ 2) 𝓘(ℝ, E3) ∞ φ ∧
      range φ = {x | (gafStageQ P.toLocalChartFamily P.zero 1).starProjection
          (Ĉ.toChain.E x) = (gafStageQ P.toLocalChartFamily P.zero 1).starProjection
            (Ĉ.toChain.E q₀) ∧ EuclideanSpace.proj (0 : Fin 2) (gafHeightVector
              P.toLocalChartFamily P.zero (Ĉ.toChain.E x)) / Ĉ.toChain.scale x ≤ 4 * Δ} ∧
      range (φ ∘ cellBoundaryInclusion 2) = {x |
        (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (Ĉ.toChain.E x) =
          (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (Ĉ.toChain.E q₀) ∧
          EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero
            (Ĉ.toChain.E x)) / Ĉ.toChain.scale x = 4 * Δ} :=
  Ĉ.fibre_disk_of_mem hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1 hβc1 hwit hT

end DifferentialGeometry.Geometry.Collapse
