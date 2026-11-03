module

public import DifferentialGeometry.Geometry.Fibration.StageChainSlimFibres
public import DifferentialGeometry.Geometry.Fibration.SlimEdgeAxisMarkerBounds
public import DifferentialGeometry.Geometry.Collapse.LocalExport.SlimFibreStandardType
public import DifferentialGeometry.Geometry.Fibration.CircleFibreType
import all DifferentialGeometry.Geometry.Fibration.BaseImages
import all DifferentialGeometry.Geometry.Fibration.CircleSlimRatioSets
import all DifferentialGeometry.Geometry.Fibration.StageChain

@[expose] public section

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

theorem norm_axisCoord_le (v : ℝ²) : ‖axisCoordCLM v‖ ≤ ‖v‖ :=
  (axisCoordCLM.le_opNorm v).trans
    (by nlinarith [norm_axisCoordCLM_le, norm_nonneg v, norm_nonneg axisCoordCLM])

theorem exists_circle_embedding_level {E F M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] {U : Set M} (hU : IsOpen U) {f : M → F}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f) {a : F}
    (hreg : ∀ x ∈ U, f x = a → Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x))
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F + 1)
    (hcpt : IsCompact {x | x ∈ U ∧ f x = a}) (hconn : IsConnected {x | x ∈ U ∧ f x = a}) :
    ∃ γ : Circle → M, IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ γ ∧ range γ = {x | x ∈ U ∧ f x = a} := by
  let W : TopologicalSpace.Opens M := ⟨U, hU⟩
  let G : W → F := fun y => f y.1
  have hG : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ G := hf.comp (contMDiff_subtype_val (I := 𝓘(ℝ, E)))
  have hregG : ∀ y : W, G y = a → Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) G y) := by
    intro y hy
    rw [show G = fun z : W => f z from rfl, DifferentialGeometry.mfderiv_restrict_open f W y]
    exact hreg y.1 y.2 hy
  have himg : (Subtype.val : W → M) '' {y | G y = a} = {x | x ∈ U ∧ f x = a} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
    · rintro ⟨hx, hxa⟩
      exact ⟨⟨x, hx⟩, hxa, rfl⟩
  have hcptG : IsCompact {y : W | G y = a} := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, himg]
    exact hcpt
  have hconnG : IsConnected {y : W | G y = a} := by
    have h2 : IsConnected ((Subtype.val : W → M) '' {y | G y = a}) := by
      rw [himg]
      exact hconn
    refine ⟨?_, ?_⟩
    · obtain ⟨x, hx⟩ := h2.nonempty
      obtain ⟨y, hy, -⟩ := hx
      exact ⟨y, hy⟩
    · exact Topology.IsInducing.subtypeVal.isPreconnected_image.mp h2.isPreconnected
  obtain ⟨d⟩ := OneManifold.nonempty_circle_diffeomorph_regularFiber G a hG hregG hdim hcptG
    hconnG
  let _ := regularFiberChartedSpace G a hG hregG
  have hinc := contMDiff_regularFiberInclusion G a hG hregG
  let ι := (Subtype.val : W → M) ∘ (Subtype.val : {y // G y = a} → W)
  have hι : ContMDiff 𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ) 𝓘(ℝ, E) ∞ ι :=
    (contMDiff_subtype_val (I := 𝓘(ℝ, E))).comp hinc
  have hemb : Topology.IsEmbedding ι :=
    Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
  have hinj : ∀ y : {y // G y = a}, Injective (mfderiv
      𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ) 𝓘(ℝ, E) ι y) := by
    intro y
    have hFd := (hinc y).mdifferentiableAt (by simp)
    have h2 := (DifferentialGeometry.hasMFDerivAt_subtype_val (I := 𝓘(ℝ, E)) _ y.1).comp y
      hFd.hasMFDerivAt
    rw [h2.mfderiv]
    have hi := mfderiv_regularFiberInclusion_injective G a hG hregG y
    intro u v huv
    exact hi huv
  have hrange : range ι = {x | x ∈ U ∧ f x = a} := by
    rw [← himg]
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.1, y.2, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
  obtain ⟨h1, h2⟩ := isSmoothEmbedding_comp_diffeomorph_symm _ hι hemb hinj d.symm
  exact ⟨_, h1, h2.trans hrange⟩

namespace StageChain

variable {P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem slim_submersion_of_mem (C : StageChain P Kj Ξ Γ S eg c cw) (hc : c 2 < 1 / 1000)
    (i : P.toLocalChartFamily.slim.finite_centres.toFinset) {p : X}
    (hp : p ∈ slimChartDomain P i) :
    Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (C.slimChartCoord i) p) := by
  obtain ⟨H, hH0, hH, hgauge⟩ := C.slim_gauge hc
  obtain ⟨⟨R, hR, hRn⟩, hD⟩ := hgauge i p hp
  exact surjective_of_right_inverse_perturbation_nu _ _ R hR
    (fun v => Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner p v v)) hRn hD hH0 (by linarith)

end StageChain

namespace StageChainWithPlanes

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem slim_stageQ (i : P.toLocalChartFamily.slim.finite_centres.toFinset)
    (y : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :
    gafSlimMarker P.toLocalChartFamily P.zero i
        ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection y) =
      gafSlimMarker P.toLocalChartFamily P.zero i y ∧
    (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero i))
        ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection y) =
      (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero i)) y := by
  have ht := slim_marker_mem_cgpSlimProjectionTags P.toLocalChartFamily P.zero i
  refine ⟨marker_stageQ P.toLocalChartFamily P.zero (st := 2) (t := .inr (.inl i)) ht y, ?_⟩
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  exact congrArg axisCoordCLM
    (vector_stageQ P.toLocalChartFamily P.zero (st := 2) (t := .inr (.inl i)) ht y)

theorem circleBase_relOpen (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) :
    C.toChain.circleBase = C.toChain.finalBase 0 ∩
        circleRatio P.toLocalChartAtlas ∧
      IsOpen (circleRatio P.toLocalChartAtlas) := by
  refine ⟨?_, isOpen_circleRatio _⟩
  rw [StageChain.circleBase, circleRatio]
  simp only [mul_one]
  rfl

theorem slimBase_relOpen (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) :
    ∃ O : Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)), IsOpen O ∧
      C.toChain.slimBase = C.toChain.finalBase 2 ∩ O := by
  refine ⟨⋃ k : P.toLocalChartFamily.slim.finite_centres.toFinset,
    {w | 9 / 10 * ρ k.1 < gafSlimMarker P.toLocalChartFamily P.zero k w ∧
      ‖(axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero k)) w‖ <
        4 * (10 ^ 5 * Δ) * gafSlimMarker P.toLocalChartFamily P.zero k w}, ?_, ?_⟩
  · exact isOpen_iUnion fun k => (isOpen_lt continuous_const
      (gafSlimMarker P.toLocalChartFamily P.zero k).continuous).inter
        (isOpen_lt
          (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero k)).continuous.norm
          (continuous_const.mul (gafSlimMarker P.toLocalChartFamily P.zero k).continuous))
  · rfl

theorem circle_first_inclusion_base (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (hc : c 2 < 1 / 1000) (i : P.toLocalChartFamily.circle.finite_centres.toFinset) {p : X}
    (hpi : p ∈ ball i.1 (200 * ρ i.1))
    (hη : ‖cgpCoord P.toLocalChartFamily P.zero (.inl i) p‖ ≤ 7 / 2) :
    (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p) ∈
      C.toChain.circleBase := by
  rw [C.circleBase_relOpen.1]
  exact ⟨(C.mem_circleBase i ⟨hpi, by linarith⟩).1,
    C.toChain.circle_first_inclusion hc i hpi hη⟩

theorem slim_first_inclusion_base (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (hc : c 2 < 1 / 1000) (i : P.toLocalChartFamily.slim.finite_centres.toFinset) {p : X}
    (hpi : p ∈ ball i.1 (1000000 * Δ * ρ i.1))
    (hη : |(P.toLocalChartFamily.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p| ≤
      7 / 2 * (10 ^ 5 * Δ)) :
    (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E p) ∈
      C.toChain.slimBase := by
  have hΔ : 1 ≤ Δ := by
    cases C.toChain with
    | mk hstd => exact hstd.2.1
  have hV := C.toChain.slim_mem_patch_of_domain5 i hpi (by nlinarith)
  rw [C.stageMap_two_eq] at hV
  have hratio : (gafStageQ P.toLocalChartFamily P.zero 2).starProjection
      (C.toChain.E p) ∈ ⋃ k : P.toLocalChartFamily.slim.finite_centres.toFinset,
        {w | 9 / 10 * ρ k.1 < gafSlimMarker P.toLocalChartFamily P.zero k w ∧
          ‖(axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero k)) w‖ <
            4 * (10 ^ 5 * Δ) * gafSlimMarker P.toLocalChartFamily P.zero k w} := by
    obtain ⟨k, hk⟩ := mem_iUnion.mp (C.toChain.slim_first_inclusion hc i hpi hη)
    exact mem_iUnion.mpr ⟨k, hk.1, (norm_axisCoord_le _).trans_lt hk.2⟩
  exact ⟨⟨_, mem_iUnion.mpr ⟨i, hV⟩, rfl⟩, hratio⟩

theorem circle_total_subset_base (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (hc : c 2 < 1 / 1000) (p : X)
    (hp : (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p) ∈
      C.toChain.circleBase) :
    ∃ i : P.toLocalChartFamily.circle.finite_centres.toFinset, p ∈ ball i.1 (200 * ρ i.1) ∧
      ‖cgpCoord P.toLocalChartFamily P.zero (.inl i) p‖ < 401 / 100 ∧
      P.toLocalChartFamily.circle.cutoff i.1 p = 1 := by
  rw [C.circleBase_relOpen.1] at hp
  exact C.toChain.circle_total_subset hc p hp.2

theorem slim_total_subset_base (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (hc : c 2 < 1 / 1000) (p : X)
    (hp : (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E p) ∈
      C.toChain.slimBase) :
    ∃ i : P.toLocalChartFamily.slim.finite_centres.toFinset,
      p ∈ ball i.1 (1000000 * Δ * ρ i.1) ∧
      |(P.toLocalChartFamily.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p| <
        401 / 100 * (10 ^ 5 * Δ) ∧
      P.toLocalChartFamily.slim.cutoff i.1 p = 1 := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp hp.2
  obtain ⟨hm, hv⟩ := slim_stageQ (P := P) i (C.toChain.E p)
  have h1 := hi.1
  have h2 := hi.2
  rw [hm] at h1
  rw [hm, hv] at h2
  exact ⟨i, C.toChain.slim_cutoff_and_coordinate_of_axis_marker hc i p h1 h2.le⟩

theorem slim_fibre_mem_Y_axis (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) (hc : c 2 < 1 / 1000)
    (w : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (i : P.toLocalChartFamily.slim.finite_centres.toFinset)
    (hm : 9 / 10 * ρ i.1 < gafSlimMarker P.toLocalChartFamily P.zero i w)
    (hr : ‖(axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero i)) w‖ <
      4 * (10 ^ 5 * Δ) * gafSlimMarker P.toLocalChartFamily P.zero i w)
    (p : X) (hp : (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E p) = w) :
    p ∈ slimChartDomain P.toLocalChartAtlas i := by
  have hΔ1 : 1 ≤ Δ := by
    cases C.toChain with
    | mk hstd => exact hstd.2.1
  obtain ⟨hmk, hvk⟩ := slim_stageQ (P := P) i (C.toChain.E p)
  rw [hp] at hmk hvk
  obtain ⟨hpi, hη, -⟩ := C.toChain.slim_cutoff_and_coordinate_of_axis_marker hc i p (by rw [← hmk]; exact hm)
    (by rw [← hmk, ← hvk]; exact hr.le)
  exact ⟨hpi, by nlinarith⟩

theorem slim_whole_fibre_axis (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) (hc : c 2 < 1 / 1000)
    (w : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hW : w ∈ C.toChain.finalBase 2)
    (i : P.toLocalChartFamily.slim.finite_centres.toFinset)
    (hm : 9 / 10 * ρ i.1 < gafSlimMarker P.toLocalChartFamily P.zero i w)
    (hr : ‖(axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero i)) w‖ <
      4 * (10 ^ 5 * Δ) * gafSlimMarker P.toLocalChartFamily P.zero i w) :
    |EuclideanSpace.proj (0 : Fin 2) ((ρ i.1)⁻¹ •
        blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inl i)) w)| <
        4 * (10 ^ 5 * Δ) ∧
      (fun p => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E p)) ⁻¹' {w} =
        {p | p ∈ slimChartDomain P.toLocalChartAtlas i ∧ C.toChain.slimChartCoord i p =
          EuclideanSpace.proj (0 : Fin 2) ((ρ i.1)⁻¹ •
            blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
              (.inr (.inl i)) w)} ∧
      Nonempty ((fun p => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection
          (C.toChain.E p)) ⁻¹' {w} ≃ₜ
        {p | p ∈ slimChartDomain P.toLocalChartAtlas i ∧
          (P.toLocalChartFamily.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p =
            EuclideanSpace.proj (0 : Fin 2) ((ρ i.1)⁻¹ •
              blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
                (.inr (.inl i)) w)}) ∧
      IsConnected ((fun p => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection
        (C.toChain.E p)) ⁻¹' {w}) := by
  have hri := hρ i.1
  have hY := C.slim_fibre_mem_Y_axis hc w i hm hr
  have hV₀ : w ∈ C.toChain.slimPatch i := by
    obtain ⟨p₀, hp₀⟩ := C.slim_onto w hW
    have hY₀ := hY p₀ hp₀
    have hpatch := C.toChain.slim_mem_patch_of_domain5 i hY₀.1 hY₀.2
    rw [C.stageMap_two_eq, hp₀] at hpatch
    exact hpatch
  have hv : gafSlimMarker P.toLocalChartFamily P.zero i w = ρ i.1 :=
    C.slimPatch_marker i w hV₀
  have hcoord := slim_retained_coord_eq (P := P) i
  have ha : |EuclideanSpace.proj (0 : Fin 2) ((ρ i.1)⁻¹ •
      blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inl i)) w)| <
      4 * (10 ^ 5 * Δ) := by
    have h' : |(axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero i)) w| <
        4 * (10 ^ 5 * Δ) * ρ i.1 := by
      rw [← Real.norm_eq_abs]
      rw [hv] at hr
      exact hr
    rw [← hcoord w, smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hri),
      inv_mul_lt_iff₀ hri]
    linarith
  have hinj := (C.toChain.slim_chart_one_sheet C.rough i).1.injOn
  have heq : (fun p => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection
      (C.toChain.E p)) ⁻¹' {w} =
      {p | p ∈ slimChartDomain P.toLocalChartAtlas i ∧ C.toChain.slimChartCoord i p =
        EuclideanSpace.proj (0 : Fin 2) ((ρ i.1)⁻¹ •
          blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
            (.inr (.inl i)) w)} := by
    ext p
    constructor
    · intro hp
      have hp' : (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E p) = w := hp
      refine ⟨hY p hp', ?_⟩
      change EuclideanSpace.proj (0 : Fin 2) ((ρ i.1)⁻¹ •
        blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inl i))
          ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E p))) = _
      rw [hp']
    · rintro ⟨hpY, hpa⟩
      have hVp := C.toChain.slim_mem_patch_of_domain5 i hpY.1 hpY.2
      rw [C.stageMap_two_eq] at hVp
      change (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E p) = w
      exact hinj hVp hV₀ ((hcoord _).trans (hpa.trans (hcoord _).symm))
  have hlevel := C.toChain.slim_level hc i ha
  have hFhomeo := hlevel.1.map fun φ => (Homeomorph.setCongr heq).trans φ.symm
  refine ⟨ha, heq, hFhomeo, ?_⟩
  rw [heq]
  exact hlevel.2.1

theorem slim_stage_fibre (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) (hc : c 2 < 1 / 1000)
    (w : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hW : w ∈ C.toChain.finalBase 2)
    (i : P.toLocalChartFamily.slim.finite_centres.toFinset)
    (hm : 9 / 10 * ρ i.1 < gafSlimMarker P.toLocalChartFamily P.zero i w)
    (hr : ‖(axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero i)) w‖ <
      4 * (10 ^ 5 * Δ) * gafSlimMarker P.toLocalChartFamily P.zero i w) :
    ∃ w₀ ∈ C.toChain.slimPatch i, C.toChain.laterTransport 2 w₀ = w ∧
      C.toChain.stageMap 2 ⁻¹' {w₀} =
        (fun p => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E p)) ⁻¹'
          {w} := by
  obtain ⟨p₀, hp₀⟩ := C.slim_onto w hW
  have hY₀ := C.slim_fibre_mem_Y_axis hc w i hm hr p₀ hp₀
  have hV₀ := C.toChain.slim_mem_patch_of_domain5 i hY₀.1 hY₀.2
  rw [C.stageMap_two_eq, hp₀] at hV₀
  refine ⟨w, hV₀, rfl, ?_⟩
  ext p
  simp only [mem_preimage, mem_singleton_iff, C.stageMap_two_eq]

theorem circle_whole_fibre_smooth (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (hc : c 2 < 1 / 1000) (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10)
    (w : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hW : w ∈ C.toChain.finalBase 0)
    (i : P.toLocalChartFamily.circle.finite_centres.toFinset)
    (hm : 9 / 10 * ρ i.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inl i) w)
    (hr : ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i) w‖ <
      4 * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i) w) :
    ∃ f : Circle → X, IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E3) ∞ f ∧
      range f = (fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection
        (C.toChain.E p)) ⁻¹' {w} := by
  obtain ⟨-, heq, -, hconn⟩ := C.circle_whole_fibre hc hβ hd w hW i hm hr
  have hFc : IsCompact ((fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection
      (C.toChain.E p)) ⁻¹' {w}) :=
    (isClosed_singleton.preimage
      ((gafStageQ P.toLocalChartFamily P.zero 0).starProjection.continuous.comp
        C.toChain.stage_smooth.2.2.continuous)).isCompact
  have hreg : ∀ x ∈ circleChartDomain P.toLocalChartAtlas i,
      C.toChain.circleChartCoord i x = (ρ i.1)⁻¹ •
        blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i) w →
      Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) (C.toChain.circleChartCoord i) x) := by
    intro x hx hxa
    have hxF : x ∈ (fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection
        (C.toChain.E p)) ⁻¹' {w} := by
      rw [heq]
      exact ⟨hx, hxa⟩
    have hxw : (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E x) = w := hxF
    exact (C.circle_submersion hc hβ hd i x (by rw [hxw]; exact hm)
      (by rw [hxw]; exact hr)).2
  have key := exists_circle_embedding_level (isOpen_circleChartDomain _ i)
    (C.toChain.circle_smooth i).2 hreg
    (by simp only [finrank_euclideanSpace_fin]) (heq ▸ hFc) (heq ▸ hconn)
  rw [heq]
  exact key

end StageChainWithPlanes

end DifferentialGeometry.Geometry.Collapse
