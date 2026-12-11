module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedInteriorKernels
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedWeakEdge
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimCutoffOn
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySupply
public import DifferentialGeometry.Topology.Support.Invariant
public import DifferentialGeometry.Geometry.Metric.Family.Curvature

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Analysis DifferentialGeometry

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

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

def interiorMapOn (x : W.pieceInterior ⊤) : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²) :=
  DifferentialGeometry.Geometry.Metric.blockMap S.intRadius S.intCutoff S.intCoord x

open Classical in
def intSlotW (t : S.IntTag) (y : W.Carrier) : WithLp 2 (ℝ² × ℝ) :=
  if t = S.scaleTag then WithLp.toLp 2 (0, S.rho y)
  else Subtype.val.extend (fun x => S.interiorMapOn x t) 0 y

def interiorMapW (y : W.Carrier) : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²) :=
  WithLp.toLp 2 fun t => S.intSlotW t y

def boundaryOriginalMap (y : W.Carrier) :
    DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²) :=
  Collapse.boundaryOriginalMap S.boundaryCollar.toBoundaryCollar S.interiorMapW y

theorem baseConstant_le_augmentedConstant (hΔ : 0 < Δ) (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b) :
    2010000 + 2000000 * Δ ≤ 2010000 + 2000000 * Δ + 400 * V + (β 1)⁻¹ + b⁻¹ := by
  have h1 := inv_pos.mpr hβ1
  have h2 := inv_pos.mpr hb
  have := hΔ.le
  nlinarith

end BoundarySupplyCore

namespace LocalExport

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {w₀ εc : ℝ} (P : BoundaryCollar W g K A w₀ εc)
  (M : BoundaryCompletion W g) (Bscale : BoundaryScale W g w Λ)
  (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
    ζ Λz oM)

abbrev IntTag : Type :=
  letI := inducedMetricSpace M.metric
  letI := M.complete
  letI := F.instMetricN
  letI := F.instChartedN
  letI := F.instMetricC
  F.circle.finite_centres.toFinset ⊕ F.slim.finite_centres.toFinset ⊕
    F.edgeB.finite_centres.toFinset ⊕ F.zero.finite_centres.toFinset ⊕ Bool

variable {M} {Bscale} {F} in
abbrev scaleTag : IntTag M Bscale F := .inr (.inr (.inr (.inr false)))

variable {M} {Bscale} {F} in
abbrev edgeTag : IntTag M Bscale F := .inr (.inr (.inr (.inr true)))

def intRadius : IntTag M Bscale F → W.pieceInterior ⊤ → ℝ :=
  letI := inducedMetricSpace M.metric
  letI := M.complete
  letI := F.instMetricN
  letI := F.instChartedN
  letI := F.instMetricC
  fun t => match t with
  | .inl j => fun _ => Bscale.rho j.1
  | .inr (.inl j) => fun _ => Bscale.rho j.1
  | .inr (.inr (.inl j)) => fun _ => Bscale.rho j.1
  | .inr (.inr (.inr (.inl i))) => fun _ =>
      (F.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radius
  | .inr (.inr (.inr (.inr _))) => fun x => Bscale.rho x

def intCutoff : IntTag M Bscale F → W.pieceInterior ⊤ → ℝ :=
  letI := inducedMetricSpace M.metric
  letI := M.complete
  letI := F.instMetricN
  letI := F.instChartedN
  letI := F.instMetricC
  fun t => match t with
  | .inl j => F.circle.cutoff j.1
  | .inr (.inl j) => F.slim.cutoff j.1
  | .inr (.inr (.inl j)) => F.edgeB.cutoff j.1
  | .inr (.inr (.inr (.inl i))) => fun x => Calculus.annularCutoff Calculus.cutoffProfile
      ((F.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radial x)
  | .inr (.inr (.inr (.inr false))) => fun _ => 1
  | .inr (.inr (.inr (.inr true))) => F.edgeBMarker

def intCoord : IntTag M Bscale F → W.pieceInterior ⊤ → ℝ² :=
  letI := inducedMetricSpace M.metric
  letI := M.complete
  letI := F.instMetricN
  letI := F.instChartedN
  letI := F.instMetricC
  fun t => match t with
  | .inl j => F.circle.coord j.1
  | .inr (.inl j) => fun x =>
      planeAxis ((F.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord x)
  | .inr (.inr (.inl j)) => fun x => planeAxis (F.edgeB.coord j.1 x)
  | .inr (.inr (.inr (.inl i))) => fun x =>
      planeAxis ((F.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radial x)
  | .inr (.inr (.inr (.inr false))) => fun _ => 0
  | .inr (.inr (.inr (.inr true))) => fun x => planeAxis (F.edgeBHeight x)

def interiorMapOn (x : W.pieceInterior ⊤) : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : IntTag M Bscale F => ℝ²) :=
  DifferentialGeometry.Geometry.Metric.blockMap (intRadius M Bscale F) (intCutoff M Bscale F) (intCoord M Bscale F) x

open Classical in
def intSlotW (t : IntTag M Bscale F) (y : W.Carrier) : WithLp 2 (ℝ² × ℝ) :=
  if t = scaleTag then WithLp.toLp 2 (0, Bscale.rho y)
  else Subtype.val.extend (fun x => interiorMapOn M Bscale F x t) 0 y

def interiorMapW (y : W.Carrier) : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : IntTag M Bscale F => ℝ²) :=
  WithLp.toLp 2 fun t => intSlotW M Bscale F t y

theorem interiorMapW_val (x : W.pieceInterior ⊤) :
    interiorMapW M Bscale F x.val = interiorMapOn M Bscale F x := by
  refine congrArg (WithLp.toLp 2) (funext fun t => ?_)
  by_cases ht : t = scaleTag
  · subst ht
    simp only [intSlotW, ↓reduceIte]
    change WithLp.toLp 2 ((0 : ℝ²), Bscale.rho x.val) =
      WithLp.toLp 2 ((Bscale.rho x * 1) • (0 : ℝ²), Bscale.rho x * 1)
    rw [mul_one, smul_zero]
  · simp only [intSlotW, ht, ↓reduceIte]
    exact Subtype.val_injective.extend_apply _ _ x

def boundaryOriginalMap (y : W.Carrier) :
    DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : IntTag M Bscale F ⊕ Fin P.cusp.count => ℝ²) :=
  Collapse.boundaryOriginalMap P (interiorMapW M Bscale F) y

theorem boundaryOriginalMap_interior_projection (y : W.Carrier) :
    augmentedInteriorProj (boundaryOriginalMap P M Bscale F y) = interiorMapW M Bscale F y :=
  rfl

theorem boundaryOriginalMap_boundary_block (y : W.Carrier) (bb : Fin P.cusp.count) :
    boundaryOriginalMap P M Bscale F y (Sum.inr bb) = planeBlockEmbed (P.block bb y) :=
  rfl

theorem boundaryOriginalMap_safe {y : W.Carrier} {bb : Fin P.cusp.count}
    (hy : y ∈ P.safeBand bb) :
    boundaryOriginalMap P M Bscale F y (Sum.inr bb) =
      WithLp.toLp 2 (planeAxis (P.height bb y), (1 : ℝ)) :=
  Collapse.boundaryOriginalMap_safe P (interiorMapW M Bscale F) hy

theorem boundaryOriginalMap_eq_interior_extension_off_collar_support {y : W.Carrier}
    (hy : y ∉ ⋃ bb, tsupport (P.block bb)) :
    boundaryOriginalMap P M Bscale F y = augmentedInteriorIncl (interiorMapW M Bscale F y) :=
  Collapse.boundaryOriginalMap_eq_interior_extension_off_collar_support _ _ hy

theorem boundaryOriginalMap_edgePrime_formula (x : W.pieceInterior ⊤) :
    letI := inducedMetricSpace M.metric
    letI := M.complete
    boundaryOriginalMap P M Bscale F x.val (Sum.inl edgeTag) =
      WithLp.toLp 2 ((Bscale.rho x * F.edgeBMarker x) •
          planeAxis (F.edgeBHeight x),
        Bscale.rho x * F.edgeBMarker x) := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  change interiorMapW M Bscale F x.val edgeTag = _
  rw [interiorMapW_val M Bscale F x]
  rfl

theorem contMDiff_interiorMapW
    (htransportBall : boundaryTransportBall M Bscale β Δ V b)
    (htransportZero : boundaryTransportZeroBallMetrics M F)
    (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ) (hμ : μ ≤ 1 / 100)
    (hτ : τ ≤ 1 / 100) (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b)
    (he : e ≤ 1 / 10) :
    ContMDiff W.model 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : IntTag M Bscale F => ℝ²)) ∞
      (interiorMapW M Bscale F) := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  let _ := F.instMetricN
  let _ := F.instChartedN
  let _ := F.instMetricC
  have hK0 := DifferentialGeometry.Geometry.Collapse.BoundarySupplyCore.baseConstant_le_augmentedConstant hΔ hV hβ1 hb
  have hplane : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ²) ∞ planeAxis := planeAxis.contMDiff
  refine ((PiLp.continuousLinearEquiv 2 ℝ fun _ : IntTag M Bscale F => WithLp 2 (ℝ² × ℝ)).symm :
    (∀ _ : IntTag M Bscale F, WithLp 2 (ℝ² × ℝ)) →L[ℝ]
      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : IntTag M Bscale F => ℝ²)).contMDiff.comp
    (contMDiff_pi_module_iff.2 fun t => ?_)
  by_cases ht : t = scaleTag
  · simp only [intSlotW, ht, ↓reduceIte]
    exact ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ² ℝ).symm :
      (ℝ² × ℝ) →L[ℝ] WithLp 2 (ℝ² × ℝ)).contMDiff.comp
        (contMDiff_const.prodMk_space Bscale.smooth)
  simp only [intSlotW, ht, ↓reduceIte]
  rcases t with j | j | j | i | bb
  · have hj := (Set.Finite.mem_toFinset _).mp j.2
    have hj1 : ENNReal.ofReal 10 < distanceToBoundary W g j.1 :=
      (F.circle.centres_subset hj).1
    have htr := htransportBall j.1 hj1
    have hrj := Bscale.rho_pos j.1
    have hKr := mul_le_mul_of_nonneg_right hK0 hrj.le
    have hpos := mul_pos hΔ hrj
    have hsupp := F.circle.tsupport_subset_ball j.1 hj
    refine contMDiff_extend_zero_of_tsupport_subset_transportBall g M.metric
      (r := 200 * Bscale.rho j.1) (by positivity)
      (by linarith only [hKr, hrj, hpos]) (by linarith only [hKr, hrj, hpos]) htr.1 htr.2
      ((DifferentialGeometry.Topology.tsupport_smul_prod_subset (fun _ => Bscale.rho j.1)
        (F.circle.cutoff j.1) (F.circle.coord j.1)).trans hsupp) ?_
    exact DifferentialGeometry.Analysis.contMDiff_block_slot isOpen_ball
      (F.circle.contMDiffOn_coord hj) (F.circle.contMDiff_cutoff j.1 hj) contMDiff_const hsupp
  · have hj := (Set.Finite.mem_toFinset _).mp j.2
    have hj1 : ENNReal.ofReal 10 < distanceToBoundary W g j.1 :=
      (F.slim.centres_subset hj).1
    have htr := htransportBall j.1 hj1
    have hrj := Bscale.rho_pos j.1
    have hKr := mul_le_mul_of_nonneg_right hK0 hrj.le
    have hpos := mul_pos hΔ hrj
    have hS : tsupport (F.slim.cutoff j.1) ⊆ Metric.ball j.1 (10 ^ 6 * Δ * Bscale.rho j.1) :=
      (F.slim.tsupport_cutoff_subset j.1).trans
        (closedBall_subset_ball (by linarith only [hpos]))
    refine contMDiff_extend_zero_of_tsupport_subset_transportBall g M.metric
      (r := 10 ^ 6 * Δ * Bscale.rho j.1) (by positivity)
      (by linarith only [hKr, hrj, hpos]) (by linarith only [hKr, hrj, hpos]) htr.1 htr.2
      ((DifferentialGeometry.Topology.tsupport_smul_prod_subset (fun _ => Bscale.rho j.1)
        (F.slim.cutoff j.1)
        (fun x => planeAxis ((F.slim.centre j.1 hj).coord x))).trans hS) ?_
    exact DifferentialGeometry.Analysis.contMDiff_block_slot isOpen_ball
      (hplane.comp_contMDiffOn (F.slim.centre j.1 hj).contMDiffOn_coord)
      (F.slim.contMDiff_cutoff j.1) contMDiff_const hS
  · have hj := (Set.Finite.mem_toFinset _).mp j.2
    have hj2 : ENNReal.ofReal 20 < distanceToBoundary W g j.1 :=
      F.edgeB.centres_subset hj
    have hj1 : ENNReal.ofReal 10 < distanceToBoundary W g j.1 :=
      lt_trans (ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨by norm_num, by norm_num⟩) hj2
    have htr := htransportBall j.1 hj1
    have hrj := Bscale.rho_pos j.1
    have hKr := mul_le_mul_of_nonneg_right hK0 hrj.le
    have hpos := mul_pos hΔ hrj
    have hS := (F.tsupport_edgeB_cutoff_subset hΛ hΔ hμ hτ hΔΛ hj).2.2
    refine contMDiff_extend_zero_of_tsupport_subset_transportBall g M.metric
      (r := 100 * Δ * Bscale.rho j.1) (by positivity)
      (by linarith only [hKr, hrj, hpos]) (by linarith only [hKr, hrj, hpos]) htr.1 htr.2
      ((DifferentialGeometry.Topology.tsupport_smul_prod_subset (fun _ => Bscale.rho j.1)
        (F.edgeB.cutoff j.1) (fun x => planeAxis (F.edgeB.coord j.1 x))).trans hS) ?_
    exact DifferentialGeometry.Analysis.contMDiff_block_slot isOpen_ball
      (hplane.comp_contMDiffOn (F.edgeB.contMDiffOn_coord hj))
      (F.contMDiff_edgeB_cutoff hΛ hΔ hμ hτ hΔΛ j.1) contMDiff_const hS
  · have hi := (Set.Finite.mem_toFinset _).mp i.2
    have hI := htransportZero i.1 hi
    have hcen := F.zero.zero_center i.1 hi
    have hr := (F.zero.zero i.1 hi).radius_pos
    have hO := Classical.choose_spec (F.zero.zero i.1 hi).radial_spec.2.1
    have hspec := (F.zero.zero i.1 hi).radial_spec.2.2.2.2.2.2.2.2.2.2.2
    have hts := hspec.choose_spec.2.2.2.2.2.1
    have hball : tsupport (fun x => Calculus.annularCutoff Calculus.cutoffProfile
        ((F.zero.zero i.1 hi).radial x)) ⊆
        Metric.ball i.1 (F.zero.zero i.1 hi).radius := by
      intro x hx
      have h := (hts hx).2
      have h' : ((F.zero.zero i.1 hi).radius)⁻¹ *
          dist x (F.zero.zero i.1 hi).center < 9 / 10 + e := h
      rw [hcen, inv_mul_lt_iff₀ hr] at h'
      rw [Metric.mem_ball]
      have her := mul_le_mul_of_nonneg_right he hr.le
      linarith only [h', her]
    have hdom : tsupport (fun x => Calculus.annularCutoff Calculus.cutoffProfile
        ((F.zero.zero i.1 hi).radial x)) ⊆
        Classical.choose (F.zero.zero i.1 hi).radial_spec.2.1 := by
      refine hts.trans (fun x hx => hO.2.1 ⟨?_, ?_⟩)
      · linarith only [hx.1, he]
      · linarith only [hx.2, he]
    refine contMDiff_extend_zero_of_tsupport_subset_transportBall g M.metric
      (r := (F.zero.zero i.1 hi).radius) hr
      (by linarith only [hr]) (by linarith only [hr]) hI.1 hI.2
      ((DifferentialGeometry.Topology.tsupport_smul_prod_subset
        (fun _ => (F.zero.zero i.1 hi).radius)
        (fun x => Calculus.annularCutoff Calculus.cutoffProfile
          ((F.zero.zero i.1 hi).radial x))
        (fun x => planeAxis ((F.zero.zero i.1 hi).radial x))).trans hball) ?_
    exact DifferentialGeometry.Analysis.contMDiff_block_slot hO.1 (hplane.comp_contMDiffOn hO.2.2)
      hspec.choose_spec.2.2.1 contMDiff_const hdom
  · cases bb
    · exact absurd rfl ht
    · refine contMDiff_extend_zero_of_tsupport_subset_distanceToBoundary g (c := 10)
        (by norm_num) ?_ ?_
      · intro x hx
        have h : ENNReal.ofReal 10 < distanceToBoundary W g x :=
          F.tsupport_edgeBMarker_subset_region hΛ hΔ hμ hτ hΔΛ
            ((DifferentialGeometry.Topology.tsupport_smul_prod_subset
              (fun y : W.pieceInterior ⊤ => Bscale.rho y)
              F.edgeBMarker
              (fun y => planeAxis (F.edgeBHeight y))) hx)
        exact h.le
      · have hH : ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ F.edgeBHeight
            F.edgeBDomain := by
          intro x hx
          obtain ⟨k, hk, hxk, hck, hk1, hk2⟩ := hx
          exact (F.edgeB.contMDiffAt_height_of_collar hk hxk hck.le hk1.le
            hk2.le).contMDiffWithinAt
        exact DifferentialGeometry.Analysis.contMDiff_block_slot F.isOpen_edgeBDomain
          (hplane.comp_contMDiffOn hH)
          (F.contMDiff_edgeBMarker hΛ hΔ hμ hτ hΔΛ) F.contMDiff_scale
          (F.tsupport_edgeBMarker_subset_domain hΛ hΔ hμ hτ hΔΛ)

theorem boundaryOriginalMap_smooth
    (htransportBall : boundaryTransportBall M Bscale β Δ V b)
    (htransportZero : boundaryTransportZeroBallMetrics M F)
    (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ) (hμ : μ ≤ 1 / 100)
    (hτ : τ ≤ 1 / 100) (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b)
    (he : e ≤ 1 / 10) :
    ContMDiff W.model 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : IntTag M Bscale F ⊕ Fin P.cusp.count => ℝ²)) ∞
      (boundaryOriginalMap P M Bscale F) :=
  Collapse.boundaryOriginalMap_smooth P (interiorMapW M Bscale F)
    (contMDiff_interiorMapW M Bscale F htransportBall htransportZero hΛ hΔ hμ hτ hΔΛ hV hβ1 hb he)

theorem boundaryOriginalMap_eq_activeFormula {x : W.pieceInterior ⊤}
    (hx : x.val ∉ ⋃ bb, tsupport (P.block bb)) :
    boundaryOriginalMap P M Bscale F x.val = augmentedInteriorIncl (interiorMapOn M Bscale F x) := by
  rw [boundaryOriginalMap_eq_interior_extension_off_collar_support P M Bscale F hx,
    interiorMapW_val M Bscale F]

end LocalExport

namespace BoundarySupplyCore

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    W g δn n B oM)

theorem IntTag_eq_component :
    S.IntTag = LocalExport.IntTag S.boundaryCompletion S.scale S.charts :=
  rfl

theorem scaleTag_eq_component :
    S.scaleTag = LocalExport.scaleTag (M := S.boundaryCompletion) (Bscale := S.scale)
      (F := S.charts) :=
  rfl

theorem edgeTag_eq_component :
    S.edgeTag = LocalExport.edgeTag (M := S.boundaryCompletion) (Bscale := S.scale)
      (F := S.charts) :=
  rfl

theorem intRadius_eq_component :
    S.intRadius = LocalExport.intRadius S.boundaryCompletion S.scale S.charts := by
  funext t
  rcases t with j | j | j | i | bb
  · rfl
  · rfl
  · rfl
  · rfl
  · cases bb <;> rfl

theorem intCutoff_eq_component :
    S.intCutoff = LocalExport.intCutoff S.boundaryCompletion S.scale S.charts := by
  funext t
  rcases t with j | j | j | i | bb
  · rfl
  · rfl
  · rfl
  · rfl
  · cases bb <;> rfl

theorem intCoord_eq_component :
    S.intCoord = LocalExport.intCoord S.boundaryCompletion S.scale S.charts := by
  funext t
  rcases t with j | j | j | i | bb
  · rfl
  · rfl
  · rfl
  · rfl
  · cases bb <;> rfl

theorem interiorMapOn_eq_component :
    S.interiorMapOn = LocalExport.interiorMapOn S.boundaryCompletion S.scale S.charts := by
  funext x
  change DifferentialGeometry.Geometry.Metric.blockMap S.intRadius S.intCutoff S.intCoord x =
    DifferentialGeometry.Geometry.Metric.blockMap (LocalExport.intRadius S.boundaryCompletion S.scale S.charts)
      (LocalExport.intCutoff S.boundaryCompletion S.scale S.charts)
      (LocalExport.intCoord S.boundaryCompletion S.scale S.charts) x
  rw [S.intRadius_eq_component, S.intCutoff_eq_component, S.intCoord_eq_component]

theorem intSlotW_eq_component :
    S.intSlotW = LocalExport.intSlotW S.boundaryCompletion S.scale S.charts := by
  funext t y
  unfold intSlotW LocalExport.intSlotW
  rw [S.interiorMapOn_eq_component]

theorem interiorMapW_eq_component :
    S.interiorMapW = LocalExport.interiorMapW S.boundaryCompletion S.scale S.charts := by
  funext y
  unfold interiorMapW LocalExport.interiorMapW
  rw [S.intSlotW_eq_component]

theorem interiorMapW_val (x : W.pieceInterior ⊤) :
    S.interiorMapW x.val = S.interiorMapOn x := by
  rw [S.interiorMapW_eq_component, S.interiorMapOn_eq_component]
  exact LocalExport.interiorMapW_val S.boundaryCompletion S.scale S.charts x

theorem boundaryOriginalMap_eq_component :
    S.boundaryOriginalMap = LocalExport.boundaryOriginalMap S.boundaryCollar.toBoundaryCollar
      S.boundaryCompletion S.scale S.charts := by
  funext y
  unfold boundaryOriginalMap LocalExport.boundaryOriginalMap
  rw [S.interiorMapW_eq_component]

theorem boundaryOriginalMap_interior_projection (y : W.Carrier) :
    augmentedInteriorProj (S.boundaryOriginalMap y) = S.interiorMapW y := by
  rw [S.boundaryOriginalMap_eq_component, S.interiorMapW_eq_component]
  exact LocalExport.boundaryOriginalMap_interior_projection S.boundaryCollar.toBoundaryCollar
    S.boundaryCompletion S.scale S.charts y

theorem boundaryOriginalMap_boundary_block (y : W.Carrier) (bb : Fin S.boundaryCollar.cusp.count) :
    S.boundaryOriginalMap y (Sum.inr bb) = planeBlockEmbed (S.boundaryCollar.block bb y) :=
  LocalExport.boundaryOriginalMap_boundary_block S.boundaryCollar.toBoundaryCollar
    S.boundaryCompletion S.scale S.charts y bb

theorem boundaryOriginalMap_safe {y : W.Carrier} {bb : Fin S.boundaryCollar.cusp.count}
    (hy : y ∈ S.boundaryCollar.safeBand bb) :
    S.boundaryOriginalMap y (Sum.inr bb) =
      WithLp.toLp 2 (planeAxis (S.boundaryCollar.height bb y), (1 : ℝ)) :=
  LocalExport.boundaryOriginalMap_safe S.boundaryCollar.toBoundaryCollar S.boundaryCompletion
    S.scale S.charts hy

theorem boundaryOriginalMap_eq_interior_extension_off_collar_support {y : W.Carrier}
    (hy : y ∉ ⋃ bb, tsupport (S.boundaryCollar.block bb)) :
    S.boundaryOriginalMap y = augmentedInteriorIncl (S.interiorMapW y) := by
  rw [S.boundaryOriginalMap_eq_component, S.interiorMapW_eq_component]
  exact LocalExport.boundaryOriginalMap_eq_interior_extension_off_collar_support
    S.boundaryCollar.toBoundaryCollar S.boundaryCompletion S.scale S.charts hy

theorem boundaryOriginalMap_edgePrime_formula (x : W.pieceInterior ⊤) :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    S.boundaryOriginalMap x.val (Sum.inl S.edgeTag) =
      WithLp.toLp 2 ((S.rho x * S.family.edgeBMarker x) •
          planeAxis (S.family.edgeBHeight x),
        S.rho x * S.family.edgeBMarker x) :=
  LocalExport.boundaryOriginalMap_edgePrime_formula S.boundaryCollar.toBoundaryCollar
    S.boundaryCompletion S.scale S.charts x

theorem contMDiff_interiorMapW (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ) (hμ : μ ≤ 1 / 100)
    (hτ : τ ≤ 1 / 100) (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b)
    (he : e ≤ 1 / 10) :
    ContMDiff W.model 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²)) ∞ S.interiorMapW := by
  rw [S.interiorMapW_eq_component]
  exact LocalExport.contMDiff_interiorMapW S.boundaryCompletion S.scale S.charts S.transportBall
    S.transportZeroBallMetrics hΛ hΔ hμ hτ hΔΛ hV hβ1 hb he

theorem boundaryOriginalMap_smooth (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ) (hμ : μ ≤ 1 / 100)
    (hτ : τ ≤ 1 / 100) (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b)
    (he : e ≤ 1 / 10) :
    ContMDiff W.model 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²)) ∞
      S.boundaryOriginalMap := by
  rw [S.boundaryOriginalMap_eq_component]
  exact LocalExport.boundaryOriginalMap_smooth S.boundaryCollar.toBoundaryCollar
    S.boundaryCompletion S.scale S.charts S.transportBall S.transportZeroBallMetrics hΛ hΔ hμ hτ
    hΔΛ hV hβ1 hb he

theorem boundaryOriginalMap_eq_activeFormula {x : W.pieceInterior ⊤}
    (hx : x.val ∉ ⋃ bb, tsupport (S.boundaryCollar.block bb)) :
    S.boundaryOriginalMap x.val = augmentedInteriorIncl (S.interiorMapOn x) := by
  rw [S.boundaryOriginalMap_eq_component, S.interiorMapOn_eq_component]
  exact LocalExport.boundaryOriginalMap_eq_activeFormula S.boundaryCollar.toBoundaryCollar
    S.boundaryCompletion S.scale S.charts hx

end BoundarySupplyCore

end DifferentialGeometry.Geometry.Collapse
