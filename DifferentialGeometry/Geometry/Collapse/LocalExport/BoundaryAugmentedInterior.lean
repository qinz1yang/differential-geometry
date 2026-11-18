module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedInteriorKernels
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedWeakEdge
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimCutoffOn
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySupply
public import DifferentialGeometry.Topology.Support.Invariant

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Analysis DifferentialGeometry

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

namespace BoundarySupplyCore

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    W g δn n B oM)

abbrev IntTag : Type :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  letI := S.family.instMetricN
  letI := S.family.instChartedN
  letI := S.family.instMetricC
  S.family.circle.finite_centres.toFinset ⊕ S.family.slim.finite_centres.toFinset ⊕
    S.family.edgeB.finite_centres.toFinset ⊕ S.family.zero.finite_centres.toFinset ⊕ Bool

abbrev scaleTag : S.IntTag := .inr (.inr (.inr (.inr false)))

abbrev edgeTag : S.IntTag := .inr (.inr (.inr (.inr true)))

def intRadius : S.IntTag → W.pieceInterior ⊤ → ℝ :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  letI := S.family.instMetricN
  letI := S.family.instChartedN
  letI := S.family.instMetricC
  fun t => match t with
  | .inl j => fun _ => S.rho j.1
  | .inr (.inl j) => fun _ => S.rho j.1
  | .inr (.inr (.inl j)) => fun _ => S.rho j.1
  | .inr (.inr (.inr (.inl i))) => fun _ =>
      (S.family.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radius
  | .inr (.inr (.inr (.inr _))) => fun x => S.rho x

def intCutoff : S.IntTag → W.pieceInterior ⊤ → ℝ :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  letI := S.family.instMetricN
  letI := S.family.instChartedN
  letI := S.family.instMetricC
  fun t => match t with
  | .inl j => S.family.circle.cutoff j.1
  | .inr (.inl j) => S.family.slim.cutoff j.1
  | .inr (.inr (.inl j)) => S.family.edgeB.cutoff j.1
  | .inr (.inr (.inr (.inl i))) => fun x => Calculus.annularCutoff Calculus.cutoffProfile
      ((S.family.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radial x)
  | .inr (.inr (.inr (.inr false))) => fun _ => 1
  | .inr (.inr (.inr (.inr true))) => S.family.edgeBMarker

def intCoord : S.IntTag → W.pieceInterior ⊤ → ℝ² :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  letI := S.family.instMetricN
  letI := S.family.instChartedN
  letI := S.family.instMetricC
  fun t => match t with
  | .inl j => S.family.circle.coord j.1
  | .inr (.inl j) => fun x =>
      planeAxis ((S.family.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord x)
  | .inr (.inr (.inl j)) => fun x => planeAxis (S.family.edgeB.coord j.1 x)
  | .inr (.inr (.inr (.inl i))) => fun x =>
      planeAxis ((S.family.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radial x)
  | .inr (.inr (.inr (.inr false))) => fun _ => 0
  | .inr (.inr (.inr (.inr true))) => fun x => planeAxis (S.family.edgeBHeight x)

def interiorMapOn (x : W.pieceInterior ⊤) : BlockSpace (fun _ : S.IntTag => ℝ²) :=
  blockMap S.intRadius S.intCutoff S.intCoord x

open Classical in
def intSlotW (t : S.IntTag) (y : W.Carrier) : WithLp 2 (ℝ² × ℝ) :=
  if t = S.scaleTag then WithLp.toLp 2 (0, S.rho y)
  else Subtype.val.extend (fun x => S.interiorMapOn x t) 0 y

def interiorMapW (y : W.Carrier) : BlockSpace (fun _ : S.IntTag => ℝ²) :=
  WithLp.toLp 2 fun t => S.intSlotW t y

theorem interiorMapW_val (x : W.pieceInterior ⊤) :
    S.interiorMapW x.val = S.interiorMapOn x := by
  refine congrArg (WithLp.toLp 2) (funext fun t => ?_)
  by_cases ht : t = S.scaleTag
  · subst ht
    simp only [intSlotW, ↓reduceIte]
    change WithLp.toLp 2 ((0 : ℝ²), S.rho x.val) =
      WithLp.toLp 2 ((S.rho x * 1) • (0 : ℝ²), S.rho x * 1)
    rw [mul_one, smul_zero]
  · simp only [intSlotW, ht, ↓reduceIte]
    exact Subtype.val_injective.extend_apply _ _ x

def boundaryOriginalMap (y : W.Carrier) :
    BlockSpace (fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²) :=
  Collapse.boundaryOriginalMap S.boundaryCollar.toBoundaryCollar S.interiorMapW y

theorem boundaryOriginalMap_interior_projection (y : W.Carrier) :
    augmentedInteriorProj (S.boundaryOriginalMap y) = S.interiorMapW y :=
  rfl

theorem boundaryOriginalMap_boundary_block (y : W.Carrier) (bb : Fin S.boundaryCollar.cusp.count) :
    S.boundaryOriginalMap y (Sum.inr bb) = planeBlockEmbed (S.boundaryCollar.block bb y) :=
  rfl

theorem boundaryOriginalMap_safe {y : W.Carrier} {bb : Fin S.boundaryCollar.cusp.count}
    (hy : y ∈ S.boundaryCollar.safeBand bb) :
    S.boundaryOriginalMap y (Sum.inr bb) =
      WithLp.toLp 2 (planeAxis (S.boundaryCollar.height bb y), (1 : ℝ)) :=
  Collapse.boundaryOriginalMap_safe S.boundaryCollar.toBoundaryCollar S.interiorMapW hy

theorem boundaryOriginalMap_eq_interior_extension_off_collar_support {y : W.Carrier}
    (hy : y ∉ ⋃ bb, tsupport (S.boundaryCollar.block bb)) :
    S.boundaryOriginalMap y = augmentedInteriorIncl (S.interiorMapW y) :=
  Collapse.boundaryOriginalMap_eq_interior_extension_off_collar_support _ _ hy

theorem boundaryOriginalMap_edgePrime_formula (x : W.pieceInterior ⊤) :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    S.boundaryOriginalMap x.val (Sum.inl S.edgeTag) =
      WithLp.toLp 2 ((S.rho x * S.family.edgeBMarker x) •
          planeAxis (S.family.edgeBHeight x),
        S.rho x * S.family.edgeBMarker x) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  change S.interiorMapW x.val S.edgeTag = _
  rw [S.interiorMapW_val x]
  rfl

theorem baseConstant_le_augmentedConstant (hΔ : 0 < Δ) (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b) :
    2010000 + 2000000 * Δ ≤ 2010000 + 2000000 * Δ + 400 * V + (β 1)⁻¹ + b⁻¹ := by
  have h1 := inv_pos.mpr hβ1
  have h2 := inv_pos.mpr hb
  have := hΔ.le
  nlinarith

theorem contMDiff_interiorMapW (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ) (hμ : μ ≤ 1 / 100)
    (hτ : τ ≤ 1 / 100) (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b)
    (he : e ≤ 1 / 10) :
    ContMDiff W.model 𝓘(ℝ, BlockSpace (fun _ : S.IntTag => ℝ²)) ∞ S.interiorMapW := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ := S.family.instMetricN
  let _ := S.family.instChartedN
  let _ := S.family.instMetricC
  have hK0 := baseConstant_le_augmentedConstant hΔ hV hβ1 hb
  have hplane : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ²) ∞ planeAxis := planeAxis.contMDiff
  refine ((PiLp.continuousLinearEquiv 2 ℝ fun _ : S.IntTag => WithLp 2 (ℝ² × ℝ)).symm :
    (∀ _ : S.IntTag, WithLp 2 (ℝ² × ℝ)) →L[ℝ]
      BlockSpace (fun _ : S.IntTag => ℝ²)).contMDiff.comp
    (contMDiff_pi_space.2 fun t => ?_)
  by_cases ht : t = S.scaleTag
  · simp only [intSlotW, ht, ↓reduceIte]
    exact ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ² ℝ).symm :
      (ℝ² × ℝ) →L[ℝ] WithLp 2 (ℝ² × ℝ)).contMDiff.comp
        (contMDiff_const.prodMk_space S.scale_spec.1)
  simp only [intSlotW, ht, ↓reduceIte]
  rcases t with j | j | j | i | bb
  · have hj := (Set.Finite.mem_toFinset _).mp j.2
    have hj1 : ENNReal.ofReal 10 < distanceToBoundary W g j.1 :=
      (S.family.circle.centres_subset hj).1
    have htr := S.transport_spec.2.1 j.1 hj1
    have hrj := S.rho_pos j.1
    have hKr := mul_le_mul_of_nonneg_right hK0 hrj.le
    have hpos := mul_pos hΔ hrj
    have hsupp := S.family.circle.tsupport_subset_ball j.1 hj
    refine contMDiff_extend_zero_of_tsupport_subset_transportBall g S.completion.metric
      (r := 200 * S.rho j.1) (by positivity)
      (by linarith only [hKr, hrj, hpos]) (by linarith only [hKr, hrj, hpos]) htr.1 htr.2
      ((DifferentialGeometry.Topology.tsupport_smul_prod_subset (fun _ => S.rho j.1) (S.family.circle.cutoff j.1)
        (S.family.circle.coord j.1)).trans hsupp) ?_
    exact DifferentialGeometry.Analysis.contMDiff_block_slot isOpen_ball (S.family.circle.contMDiffOn_coord hj)
      (S.family.circle.contMDiff_cutoff j.1 hj) contMDiff_const hsupp
  · have hj := (Set.Finite.mem_toFinset _).mp j.2
    have hj1 : ENNReal.ofReal 10 < distanceToBoundary W g j.1 :=
      (S.family.slim.centres_subset hj).1
    have htr := S.transport_spec.2.1 j.1 hj1
    have hrj := S.rho_pos j.1
    have hKr := mul_le_mul_of_nonneg_right hK0 hrj.le
    have hpos := mul_pos hΔ hrj
    have hS : tsupport (S.family.slim.cutoff j.1) ⊆ Metric.ball j.1 (10 ^ 6 * Δ * S.rho j.1) :=
      (S.family.slim.tsupport_cutoff_subset j.1).trans
        (closedBall_subset_ball (by linarith only [hpos]))
    refine contMDiff_extend_zero_of_tsupport_subset_transportBall g S.completion.metric
      (r := 10 ^ 6 * Δ * S.rho j.1) (by positivity)
      (by linarith only [hKr, hrj, hpos]) (by linarith only [hKr, hrj, hpos]) htr.1 htr.2
      ((DifferentialGeometry.Topology.tsupport_smul_prod_subset (fun _ => S.rho j.1) (S.family.slim.cutoff j.1)
        (fun x => planeAxis ((S.family.slim.centre j.1 hj).coord x))).trans hS) ?_
    exact DifferentialGeometry.Analysis.contMDiff_block_slot isOpen_ball
      (hplane.comp_contMDiffOn (S.family.slim.centre j.1 hj).contMDiffOn_coord)
      (S.family.slim.contMDiff_cutoff j.1) contMDiff_const hS
  · have hj := (Set.Finite.mem_toFinset _).mp j.2
    have hj2 : ENNReal.ofReal 20 < distanceToBoundary W g j.1 :=
      S.family.edgeB.centres_subset hj
    have hj1 : ENNReal.ofReal 10 < distanceToBoundary W g j.1 :=
      lt_trans (ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨by norm_num, by norm_num⟩) hj2
    have htr := S.transport_spec.2.1 j.1 hj1
    have hrj := S.rho_pos j.1
    have hKr := mul_le_mul_of_nonneg_right hK0 hrj.le
    have hpos := mul_pos hΔ hrj
    have hS := (S.family.tsupport_edgeB_cutoff_subset hΛ hΔ hμ hτ hΔΛ hj).2.2
    refine contMDiff_extend_zero_of_tsupport_subset_transportBall g S.completion.metric
      (r := 100 * Δ * S.rho j.1) (by positivity)
      (by linarith only [hKr, hrj, hpos]) (by linarith only [hKr, hrj, hpos]) htr.1 htr.2
      ((DifferentialGeometry.Topology.tsupport_smul_prod_subset (fun _ => S.rho j.1) (S.family.edgeB.cutoff j.1)
        (fun x => planeAxis (S.family.edgeB.coord j.1 x))).trans hS) ?_
    exact DifferentialGeometry.Analysis.contMDiff_block_slot isOpen_ball
      (hplane.comp_contMDiffOn (S.family.edgeB.contMDiffOn_coord hj))
      (S.family.contMDiff_edgeB_cutoff hΛ hΔ hμ hτ hΔΛ j.1) contMDiff_const hS
  · have hi := (Set.Finite.mem_toFinset _).mp i.2
    have hI := S.transport_spec.2.2.2.2.2.1 i.1 hi
    have hcen := S.family.zero.zero_center i.1 hi
    have hr := (S.family.zero.zero i.1 hi).radius_pos
    have hO := Classical.choose_spec (S.family.zero.zero i.1 hi).radial_spec.2.1
    have hspec := (S.family.zero.zero i.1 hi).radial_spec.2.2.2.2.2.2.2.2.2.2.2
    have hts := hspec.choose_spec.2.2.2.2.2.1
    have hball : tsupport (fun x => Calculus.annularCutoff Calculus.cutoffProfile
        ((S.family.zero.zero i.1 hi).radial x)) ⊆
        Metric.ball i.1 (S.family.zero.zero i.1 hi).radius := by
      intro x hx
      have h := (hts hx).2
      have h' : ((S.family.zero.zero i.1 hi).radius)⁻¹ *
          dist x (S.family.zero.zero i.1 hi).center < 9 / 10 + e := h
      rw [hcen, inv_mul_lt_iff₀ hr] at h'
      rw [Metric.mem_ball]
      have her := mul_le_mul_of_nonneg_right he hr.le
      linarith only [h', her]
    have hdom : tsupport (fun x => Calculus.annularCutoff Calculus.cutoffProfile
        ((S.family.zero.zero i.1 hi).radial x)) ⊆
        Classical.choose (S.family.zero.zero i.1 hi).radial_spec.2.1 := by
      refine hts.trans (fun x hx => hO.2.1 ⟨?_, ?_⟩)
      · linarith only [hx.1, he]
      · linarith only [hx.2, he]
    refine contMDiff_extend_zero_of_tsupport_subset_transportBall g S.completion.metric
      (r := (S.family.zero.zero i.1 hi).radius) hr
      (by linarith only [hr]) (by linarith only [hr]) hI.1 hI.2
      ((DifferentialGeometry.Topology.tsupport_smul_prod_subset (fun _ => (S.family.zero.zero i.1 hi).radius)
        (fun x => Calculus.annularCutoff Calculus.cutoffProfile
          ((S.family.zero.zero i.1 hi).radial x))
        (fun x => planeAxis ((S.family.zero.zero i.1 hi).radial x))).trans hball) ?_
    exact DifferentialGeometry.Analysis.contMDiff_block_slot hO.1 (hplane.comp_contMDiffOn hO.2.2)
      hspec.choose_spec.2.2.1 contMDiff_const hdom
  · cases bb
    · exact absurd rfl ht
    · refine contMDiff_extend_zero_of_tsupport_subset_distanceToBoundary g (c := 10)
        (by norm_num) ?_ ?_
      · intro x hx
        have h : ENNReal.ofReal 10 < distanceToBoundary W g x :=
          S.family.tsupport_edgeBMarker_subset_region hΛ hΔ hμ hτ hΔΛ
            ((DifferentialGeometry.Topology.tsupport_smul_prod_subset (fun y : W.pieceInterior ⊤ => S.rho y)
              S.family.edgeBMarker
              (fun y => planeAxis (S.family.edgeBHeight y))) hx)
        exact h.le
      · have hH : ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ S.family.edgeBHeight
            S.family.edgeBDomain := by
          intro x hx
          obtain ⟨k, hk, hxk, hck, hk1, hk2⟩ := hx
          exact (S.family.edgeB.contMDiffAt_height_of_collar hk hxk hck.le hk1.le
            hk2.le).contMDiffWithinAt
        exact DifferentialGeometry.Analysis.contMDiff_block_slot S.family.isOpen_edgeBDomain
          (hplane.comp_contMDiffOn hH)
          (S.family.contMDiff_edgeBMarker hΛ hΔ hμ hτ hΔΛ) S.family.contMDiff_scale
          (S.family.tsupport_edgeBMarker_subset_domain hΛ hΔ hμ hτ hΔΛ)

theorem boundaryOriginalMap_smooth (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ) (hμ : μ ≤ 1 / 100)
    (hτ : τ ≤ 1 / 100) (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b)
    (he : e ≤ 1 / 10) :
    ContMDiff W.model 𝓘(ℝ, BlockSpace (fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²)) ∞
      S.boundaryOriginalMap :=
  Collapse.boundaryOriginalMap_smooth S.boundaryCollar.toBoundaryCollar S.interiorMapW
    (S.contMDiff_interiorMapW hΛ hΔ hμ hτ hΔΛ hV hβ1 hb he)

theorem boundaryOriginalMap_eq_activeFormula {x : W.pieceInterior ⊤}
    (hx : x.val ∉ ⋃ bb, tsupport (S.boundaryCollar.block bb)) :
    S.boundaryOriginalMap x.val = augmentedInteriorIncl (S.interiorMapOn x) := by
  rw [S.boundaryOriginalMap_eq_interior_extension_off_collar_support hx, S.interiorMapW_val]

end BoundarySupplyCore

end DifferentialGeometry.Geometry.Collapse
