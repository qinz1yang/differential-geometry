module

public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.CoreLayer2
public import DifferentialGeometry.Geometry.Collapse.BoundaryRigidityEstimates
public import DifferentialGeometry.Geometry.Metric.CloudBoundaryEstimates
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryMarkerContribution
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryChainEScaleB
public import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartFamilyApplications
public import DifferentialGeometry.Geometry.Collapse.LocalExport.ContributorSlot
public import DifferentialGeometry.Geometry.Fibration.GlobalBlockMap
public import DifferentialGeometry.Topology.Maps.RelativeInteriorRemoval

@[expose] public section

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse.BoundaryStage

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

attribute [local instance] DifferentialGeometry.Geometry.Collapse.connectedSpace_pieceInterior_top

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
  {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN)}
  {M : BoundaryCompletion W g}
  {Bscale : BoundaryScale W g w Λ}
  {F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM}
  {Φ : Slots P M F}

local notation "BI" => BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)
local notation "BA" => BoundaryAmbient BI (Fin P.cusp.count)

/-! ### Interior blocks of the original map -/

namespace BoundarySupplyCore

theorem circleBlock_boundaryOriginalMap (j : CircleIdx (M := M) (Bscale := Bscale) (F := F))
    (p : W.Carrier) :
    circleVector (P := P) j (boundaryOriginalMap P M Bscale F p) =
        (Bscale.rho j.1 * circleCutoffW j p) • circleCoordW j p ∧
      circleMarker (P := P) j (boundaryOriginalMap P M Bscale F p) =
        Bscale.rho j.1 * circleCutoffW j p := by
  have hslot : boundaryOriginalMap P M Bscale F p (Sum.inl (.inl j)) =
      Subtype.val.extend (fun x => interiorMapOn M Bscale F x (.inl j)) 0 p := by
    change intSlotW M Bscale F (.inl j) p = _
    rfl
  by_cases hp : ∃ q : W.pieceInterior ⊤, q.val = p
  · obtain ⟨q, rfl⟩ := hp
    rw [Subtype.val_injective.extend_apply] at hslot
    rw [circleCutoffW_val, circleCoordW_val]
    simp only [circleVector, circleMarker, blockVectorCLM_apply,
      blockMarkerCLM_apply, hslot]
    exact ⟨rfl, rfl⟩
  · rw [Function.extend_apply' _ _ _ hp] at hslot
    rw [circleCutoffW_of_notMem j hp, circleCoordW_of_notMem j hp]
    simp only [circleVector, circleMarker, blockVectorCLM_apply,
      blockMarkerCLM_apply, hslot, Pi.zero_apply, mul_zero, zero_smul]
    exact ⟨rfl, rfl⟩

theorem edgeBlock_boundaryOriginalMap (j : EdgeIdx (M := M) (Bscale := Bscale) (F := F))
    (p : W.Carrier) :
    edgeVector (P := P) j (boundaryOriginalMap P M Bscale F p) =
        (Bscale.rho j.1 * edgeCutoffW j p) • edgeCoordW j p ∧
      edgeMarker (P := P) j (boundaryOriginalMap P M Bscale F p) =
        Bscale.rho j.1 * edgeCutoffW j p := by
  have hslot : boundaryOriginalMap P M Bscale F p (Sum.inl (.inr (.inr (.inl j)))) =
      Subtype.val.extend (fun x => interiorMapOn M Bscale F x (.inr (.inr (.inl j)))) 0 p := by
    change intSlotW M Bscale F (.inr (.inr (.inl j))) p = _
    rfl
  by_cases hp : ∃ q : W.pieceInterior ⊤, q.val = p
  · obtain ⟨q, rfl⟩ := hp
    rw [Subtype.val_injective.extend_apply] at hslot
    rw [edgeCutoffW_val, edgeCoordW_val]
    simp only [edgeVector, edgeMarker, blockVectorCLM_apply,
      blockMarkerCLM_apply, hslot]
    exact ⟨rfl, rfl⟩
  · rw [Function.extend_apply' _ _ _ hp] at hslot
    rw [edgeCutoffW_of_notMem j hp, edgeCoordW_of_notMem j hp]
    simp only [edgeVector, edgeMarker, blockVectorCLM_apply,
      blockMarkerCLM_apply, hslot, Pi.zero_apply, mul_zero, zero_smul]
    exact ⟨rfl, rfl⟩

theorem slimBlock_boundaryOriginalMap (j : SlimIdx (M := M) (Bscale := Bscale) (F := F))
    (p : W.Carrier) :
    slimVector (P := P) j (boundaryOriginalMap P M Bscale F p) =
        (Bscale.rho j.1 * slimCutoffW j p) • slimCoordW j p ∧
      slimMarker (P := P) j (boundaryOriginalMap P M Bscale F p) =
        Bscale.rho j.1 * slimCutoffW j p := by
  have hslot : boundaryOriginalMap P M Bscale F p (Sum.inl (.inr (.inl j))) =
      Subtype.val.extend (fun x => interiorMapOn M Bscale F x (.inr (.inl j))) 0 p := by
    change intSlotW M Bscale F (.inr (.inl j)) p = _
    rfl
  by_cases hp : ∃ q : W.pieceInterior ⊤, q.val = p
  · obtain ⟨q, rfl⟩ := hp
    rw [Subtype.val_injective.extend_apply] at hslot
    rw [slimCutoffW_val, slimCoordW_val]
    simp only [slimVector, slimMarker, blockVectorCLM_apply,
      blockMarkerCLM_apply, hslot]
    exact ⟨rfl, rfl⟩
  · rw [Function.extend_apply' _ _ _ hp] at hslot
    rw [slimCutoffW_of_notMem j hp, slimCoordW_of_notMem j hp]
    simp only [slimVector, slimMarker, blockVectorCLM_apply,
      blockMarkerCLM_apply, hslot, Pi.zero_apply, mul_zero, zero_smul]
    exact ⟨rfl, rfl⟩

theorem norm_edgeCoordW_val (j : EdgeIdx (M := M) (Bscale := Bscale) (F := F))
    (q : W.pieceInterior ⊤) :
    ‖edgeCoordW j q.val‖ = |edgeEta M Bscale F j.1 q| := by
  rw [edgeCoordW_val, norm_planeAxis, edgeEta_eq_coord]

theorem circleEta_eq_circleCoordW (j : CircleIdx (M := M) (Bscale := Bscale) (F := F))
    (q : W.pieceInterior ⊤) :
    circleEta M Bscale F j.1 q = circleCoordW j q.val := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  rw [circleCoordW_val]
  simp only [circleEta, CircleFamilyOn.coord, hj, ↓reduceDIte]

theorem markerCLM_boundaryOriginalMap (m : MarkerIdx (M := M) (Bscale := Bscale) (F := F))
    (p : W.Carrier) :
    markerCLM (P := P) m (boundaryOriginalMap P M Bscale F p) =
      Bscale.rho (markerCentre m) * markerCutoffW m p := by
  rcases m with j | j | j
  · exact (circleBlock_boundaryOriginalMap j p).2
  · exact (slimBlock_boundaryOriginalMap j p).2
  · exact (edgeBlock_boundaryOriginalMap j p).2

theorem circle_dist_lt_ten (j : CircleIdx (M := M) (Bscale := Bscale) (F := F))
    (q : W.pieceInterior ⊤)
    (hq : letI := inducedMetricSpace M.metric; dist q j.1 < 200 * Bscale.rho j.1)
    (h8 : ‖circleCoordW j q.val‖ ≤ 8) :
    letI := inducedMetricSpace M.metric; dist q j.1 < 10 * Bscale.rho j.1 := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  rw [circleCoordW_val] at h8
  simp only [CircleFamilyOn.coord, hj, ↓reduceDIte] at h8
  exact F.toLocalChartFamilyWithRankBoundOn.toLocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn.dist_lt_of_norm_coord_le
    hj hq h8

theorem circle_coord_close (j : CircleIdx (M := M) (Bscale := Bscale) (F := F)) {q' q : W.Carrier}
    (h' : circleCutoffW j q' = 1) (h : circleCutoffW j q = 1) :
    Bscale.rho j.1 * ‖circleCoordW j q' - circleCoordW j q‖ ≤
      ‖boundaryOriginalMap P M Bscale F q' - boundaryOriginalMap P M Bscale F q‖ := by
  have e' := (circleBlock_boundaryOriginalMap (P := P) j q').1
  have e := (circleBlock_boundaryOriginalMap (P := P) j q).1
  rw [h', mul_one] at e'
  rw [h, mul_one] at e
  have hsub : circleVector (P := P) j
      (boundaryOriginalMap P M Bscale F q' - boundaryOriginalMap P M Bscale F q) =
      Bscale.rho j.1 • (circleCoordW j q' - circleCoordW j q) := by
    rw [map_sub, e', e, smul_sub]
  have hn := norm_circleVector_le (P := P) j
    (boundaryOriginalMap P M Bscale F q' - boundaryOriginalMap P M Bscale F q)
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (Bscale.rho_pos j.1.val)] at hn
  exact hn

theorem circle_dist_lt_of_cutoff_pos (j : CircleIdx (M := M) (Bscale := Bscale) (F := F))
    (q : W.pieceInterior ⊤) (hpos : 0 < circleCutoffW j q.val) :
    letI := inducedMetricSpace M.metric; dist q j.1 < 200 * Bscale.rho j.1 := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  rw [circleCutoffW_val] at hpos
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  exact mem_ball.mp (F.circle.tsupport_subset_ball j.1 hj (subset_tsupport _ hpos.ne'))

theorem circle_scale_comparable (hΛ : 0 ≤ Λ) (hΔ1 : 1 ≤ Δ)
    (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (j : CircleIdx (M := M) (Bscale := Bscale) (F := F)) (p : W.Carrier)
    (hpos : 0 < circleCutoffW j p) :
    3 / 4 * Bscale.rho j.1 ≤ Bscale.rho p ∧ Bscale.rho p ≤ 5 / 4 * Bscale.rho j.1 := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  have hΔ : 0 < Δ := by linarith
  by_cases hq : ∃ q : W.pieceInterior ⊤, q.val = p
  swap
  · rw [circleCutoffW_of_notMem j hq] at hpos
    exact absurd hpos (lt_irrefl 0)
  obtain ⟨q, rfl⟩ := hq
  rw [circleCutoffW_val] at hpos
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  have hqb : q ∈ ball j.1 (200 * Bscale.rho j.1) :=
    F.circle.tsupport_subset_ball j.1 hj (subset_tsupport _ hpos.ne')
  have hj1 : ENNReal.ofReal 10 < distanceToBoundary W g j.1 :=
    (F.circle.centres_subset hj).1
  have htr' := (htr j.1 hj1).2
  have hK0 := baseConstant_le_augmentedConstant hΔ hV hβ1 hb
  have hrj := Bscale.rho_pos j.1
  have hqK : q ∈ ball j.1 ((2010000 + 2000000 * Δ + 400 * V + (β 1)⁻¹ + b⁻¹) * Bscale.rho j.1) :=
    _root_.Metric.ball_subset_ball (by nlinarith) hqb
  have hjK : j.1 ∈ ball j.1 ((2010000 + 2000000 * Δ + 400 * V + (β 1)⁻¹ + b⁻¹) * Bscale.rho j.1) :=
    mem_ball_self (mul_pos (by nlinarith) hrj)
  have hdist : riemannianEDistOf g q.val j.1.val = edist q j.1 := htr' q hqK j.1 hjK
  have hedist : edist q j.1 < ENNReal.ofReal (200 * Bscale.rho j.1) :=
    edist_lt_ofReal.mpr (mem_ball.mp hqb)
  have hlip := Bscale.lipschitz q.val j.1.val
  have h1 : ENNReal.ofReal |Bscale.rho q.val - Bscale.rho j.1.val| ≤
      ENNReal.ofReal (Λ * (200 * Bscale.rho j.1)) := by
    refine hlip.trans ?_
    rw [hdist, ENNReal.ofReal_mul hΛ]
    exact mul_le_mul_right hedist.le _
  have h2 : |Bscale.rho q.val - Bscale.rho j.1.val| ≤ Λ * (200 * Bscale.rho j.1) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  have hΛ' : 200 * Λ ≤ 1 / 4 := by nlinarith
  have h3 : Λ * (200 * Bscale.rho j.1) ≤ 1 / 4 * Bscale.rho j.1 := by nlinarith
  have h4 := abs_le.mp (h2.trans h3)
  constructor <;> linarith [h4.1, h4.2]

theorem edgeCutoffW_identity (hΔ : 0 < Δ) (j : EdgeIdx (M := M) (Bscale := Bscale) (F := F))
    (p : W.Carrier) (hp : p ∈ edgeDomW j) (hη : ‖edgeCoordW j p‖ < 8 * Δ) :
    edgeCutoffW j p =
      1 - cfsRamp edgeTransition 8 9 (edgeHeightW (M := M) (Bscale := Bscale) (F := F) p / Δ) := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  obtain ⟨q, hq, rfl⟩ := hp
  rw [edgeCoordW_val, norm_planeAxis] at hη
  rw [edgeCutoffW_val, edgeHeightW_val]
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  rw [F.edgeB.cutoff_eq_formula hj hq, edgeCoordinateProfile_eq_one_sub_cfsRamp_abs,
    edgeHeightProfile_eq_one_sub_cfsRamp]
  have h0 : cfsRamp edgeTransition 8 9 |F.edgeB.coord j.1 q / Δ| = 0 := by
    refine cfsRamp_eq_zero (fun y hy => edgeTransition_eq_zero hy) (by norm_num) ?_
    rw [abs_div, abs_of_pos hΔ, div_le_iff₀ hΔ]
    linarith
  rw [h0, sub_zero, one_mul]
  rfl

theorem edgeCutoff_eq_one (hΔ : 0 < Δ) (j : EdgeIdx (M := M) (Bscale := Bscale) (F := F))
    (q : W.pieceInterior ⊤)
    (hd : letI := inducedMetricSpace M.metric; dist q j.1 < 100 * Δ * Bscale.rho j.1)
    (hη : |edgeEta M Bscale F j.1 q| < 8 * Δ) (ht : edgeHeightRaw M Bscale F q ≤ 8 * Δ) :
    edgeCutoffW j q.val = 1 := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  have hmem : q.val ∈ edgeDomW j := ⟨q, mem_ball.mpr hd, rfl⟩
  have hη' : ‖edgeCoordW j q.val‖ < 8 * Δ := by
    rw [norm_edgeCoordW_val]
    exact hη
  rw [edgeCutoffW_identity hΔ j q.val hmem hη', edgeHeightW_val]
  have h0 : cfsRamp edgeTransition 8 9 (edgeHeightRaw M Bscale F q / Δ) = 0 := by
    refine cfsRamp_eq_zero (fun y hy => edgeTransition_eq_zero hy) (by norm_num) ?_
    rw [div_le_iff₀ hΔ]
    exact ht
  rw [h0, sub_zero]

theorem markerCutoffW_eq_one_of_core7 (hΔ : 0 < Δ)
    (m : MarkerIdx (M := M) (Bscale := Bscale) (F := F))
    {q : W.pieceInterior ⊤} (hq : q ∈ markerCore7 M Bscale F m) :
    markerCutoffW m q.val = 1 := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  rcases m with j | j | j
  · obtain ⟨hd, hη⟩ := hq
    change circleCutoffW j q.val = 1
    rw [circleCutoffW_val]
    have hj := (Set.Finite.mem_toFinset _).mp j.2
    have hd' := inv_mul_dist_lt_of_mem_ball (X := W.pieceInterior ⊤)
      (ρ := fun x : W.pieceInterior ⊤ => Bscale.rho x) (Bscale.rho_pos j.1) (mem_ball.mpr hd)
    have hη' : ‖circleCoordW j q.val‖ ≤ 7 := by
      rw [← circleEta_eq_circleCoordW]
      exact hη
    rw [circleCoordW_val] at hη'
    simp only [CircleFamilyOn.coord, hj, ↓reduceDIte] at hη'
    exact F.circle.cutoff_eq_one j.1 hj q hd' (hη'.trans (by norm_num))
  · obtain ⟨hd, hη⟩ := hq
    change slimCutoffW j q.val = 1
    rw [slimCutoffW_val]
    have hj := (Set.Finite.mem_toFinset _).mp j.2
    rw [F.slim.cutoff_eq_centre_cutoff_of_mem hj]
    refine (F.slim.centre j.1 hj).cutoff_eq_one_of_abs_coord_le ?_ ?_
    · rw [mem_ball]
      convert hd using 2
      norm_num
    · rw [← slimEta_eq_coord j q]
      have : (7 : ℝ) * (100000 * Δ) ≤ 8 * 10 ^ 5 * Δ := by nlinarith
      linarith
  · obtain ⟨hd, hη, ht⟩ := hq
    change edgeCutoffW j q.val = 1
    have hdom : q.val ∈ edgeDomW j := ⟨q, mem_ball.mpr hd, rfl⟩
    have hc : ‖edgeCoordW j q.val‖ < 8 * Δ := by
      rw [norm_edgeCoordW_val]
      linarith
    rw [edgeCutoffW_identity hΔ j q.val hdom hc, edgeHeightW_val]
    have ht' : edgeHeightRaw M Bscale F q / Δ ≤ 8 := by
      rw [div_le_iff₀ hΔ]
      linarith
    rw [cfsRamp_eq_zero (fun _ ht => edgeTransition_eq_zero ht) (by norm_num) ht', sub_zero]

theorem scaleTag_notMem_stageTags {st : Fin 3} (hst : st ≠ 0) :
    scaleTag (M := M) (Bscale := Bscale) (F := F) ∉ BoundaryStage.stageTags M Bscale F st := by
  fin_cases st
  · exact absurd rfl hst
  · exact fun h => absurd ((BoundaryStage.mem_stageTags_one M Bscale F).mp h)
      (by simp [BoundaryStage.isSlimEdgeOrZero])
  · exact fun h => absurd ((BoundaryStage.mem_stageTags_two M Bscale F).mp h)
      (by simp [BoundaryStage.isSlimOrZero])

end BoundarySupplyCore

/-! ### The marker slots -/

def markerStageSlotsWithScale
    (P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN))
    (M : BoundaryCompletion W g)
    (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM) :
    Slots P M F where
  stageTags := BoundarySupplyCore.stageTagsWithScale
  stageCore := fun st =>
    ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
      markerStage (M := M) (Bscale := Bscale) (F := F) m = st}, markerCore7 M Bscale F m
  stageEnlargement := fun st =>
    ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
      markerStage (M := M) (Bscale := Bscale) (F := F) m = st}, BoundarySupplyCore.markerCore8 m
  cutoff := ![BoundarySupplyCore.cutoffZero (P := P), BoundarySupplyCore.cutoffOne (P := P),
    BoundarySupplyCore.cutoffTwo (P := P)]
  stageMap := boundaryOriginalMap P M Bscale F

def actualSlots
    (P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN))
    (M : BoundaryCompletion W g)
    (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM) :
    Slots P M F where
  stageTags := stageTags M Bscale F
  stageCore := fun st =>
    ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
      markerStage (M := M) (Bscale := Bscale) (F := F) m = st}, markerCore7 M Bscale F m
  stageEnlargement := fun st =>
    ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
      markerStage (M := M) (Bscale := Bscale) (F := F) m = st}, BoundarySupplyCore.markerCore8 m
  cutoff := ![BoundarySupplyCore.cutoffZero (P := P), BoundarySupplyCore.cutoffOne (P := P),
    BoundarySupplyCore.cutoffTwo (P := P)]
  stageMap := boundaryOriginalMap P M Bscale F

theorem actualSlots_stageCore (st : Fin 3) :
    (actualSlots P M Bscale F).stageCore st =
      ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st}, markerCore7 M Bscale F m :=
  rfl

theorem actualSlots_stageTags : (actualSlots P M Bscale F).stageTags = stageTags M Bscale F :=
  rfl

theorem markerCore7_subset_actualSlots_stageCore
    (m : MarkerIdx (M := M) (Bscale := Bscale) (F := F)) :
    markerCore7 M Bscale F m ⊆
      (markerStageSlotsWithScale P M Bscale F).stageCore
        (markerStage (M := M) (Bscale := Bscale) (F := F) m) :=
  subset_biUnion_of_mem (u := markerCore7 M Bscale F)
    (show m ∈ {m' : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
      markerStage (M := M) (Bscale := Bscale) (F := F) m' =
        markerStage (M := M) (Bscale := Bscale) (F := F) m} from rfl)

/-! ### Stage adjustments of a chain -/

theorem adjust_sub_le_stageProj_V2_BAUGD {D : AugmentedData P M Bscale F Φ} {st : Fin 3} {Kj : ℕ}
    {Ξ sg cw : ℝ} (σ : StageSlot D st Kj Ξ sg cw) {z : BA}
    (hx : Φ.stageProj st z ∈ Φ.stageCloud st)
    (hr : 0 < D.stageRadius st sg (Φ.stageProj st z))
    (hψ : Φ.cutoff st z ∈ Icc (0 : ℝ) 1) :
    ‖Φ.adjust st σ.map z - z‖ ≤ Ξ * D.stageRadius st sg (Φ.stageProj st z) := by
  have hz : ‖Φ.stageProj st z - Φ.stageProj st z‖ < D.stageRadius st sg (Φ.stageProj st z) := by
    rw [sub_self, norm_zero]
    exact hr
  have h := adjust_sub_le σ hx rfl hz hψ
  rwa [sub_self, norm_zero, add_zero] at h

theorem adjust_contDiffAt_of_stageProj_V2_BAUGD {D : AugmentedData P M Bscale F Φ} {st : Fin 3}
    {Kj : ℕ} {Ξ sg cw : ℝ} (σ : StageSlot D st Kj Ξ sg cw) {z : BA}
    (hx : Φ.stageProj st z ∈ Φ.stageCloud st)
    (hr : 0 < D.stageRadius st sg (Φ.stageProj st z))
    (hψ : ContDiffAt ℝ ∞ (Φ.cutoff st) z) : ContDiffAt ℝ ∞ (Φ.adjust st σ.map) z := by
  refine adjust_contDiffAt σ hx rfl ?_ hψ
  rw [sub_self, norm_zero]
  exact hr

theorem deriv_step_normal {Γ Sg eg : Fin 3 → ℝ} (DP : AugmentedPlaneModel P M Bscale F Φ Γ Sg eg)
    {st : Fin 3} (q : W.pieceInterior ⊤) (hcore : q ∈ Φ.stageCore st)
    (v : TangentSpace W.model q.val) :
    ‖(DP.stagePlane st (Φ.stageProj st (Φ.stageMap q.val)))ᗮ.starProjection
      ((Φ.stageQ st).starProjection (mvfderiv W.model Φ.stageMap q.val v))‖ ≤
      eg st * Real.sqrt (g.inner q.val v v) := by
  have e1 : (Φ.stageQ st).starProjection (mvfderiv W.model Φ.stageMap q.val v) =
      Φ.stageProj st (mvfderiv W.model Φ.stageMap q.val v) :=
    DFunLike.congr_fun (stageQ_starProjection (Φ := Φ) st) _
  exact (congrArg (fun u => ‖(DP.stagePlane st (Φ.stageProj st
    (Φ.stageMap q.val)))ᗮ.starProjection u‖) e1).trans_le
    (BoundaryAugmentedPlaneModel.normal (DP := DP) st _ ⟨q, hcore, rfl⟩ q rfl v)

theorem scaleMarker_adjust_zero (h0 : Φ.stageTags 0 = Finset.univ) (a : BA → BA) (z : BA) :
    scaleMarker M Bscale F P (Φ.adjust 0 a z) =
      scaleMarker M Bscale F P z + Φ.cutoff 0 z *
        (scaleMarker M Bscale F P (a z) - scaleMarker M Bscale F P z) := by
  have hP : ∀ u, (Φ.stageQ 0).starProjection u = u := fun u =>
    (DFunLike.congr_fun (stageQ_starProjection (Φ := Φ) 0) u).trans
      (DFunLike.congr_fun (Slots.stageProj_zero h0) u)
  simp only [Slots.adjust, adjustmentMap_apply, hP, map_add, map_smul,
    map_sub, smul_eq_mul]

section ChainP02a

variable {D : AugmentedData P M Bscale F Φ} {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ}
  {bcut bder κ : ℝ}

namespace BoundaryStageChain

variable (C : Chain D Kj Ξ Sg eg c cw bcut bder κ)

theorem g₁_apply_of_augmentedPlane (p : W.Carrier) :
    C.g₁ p = Φ.adjust 0 (C.slot 0).map (boundaryOriginalMap P M Bscale F p) :=
  rfl

theorem g₂_apply_of_augmentedPlane (p : W.Carrier) :
    C.g₂ p = Φ.adjust 1 (C.slot 1).map (C.g₁ p) :=
  rfl

theorem e_apply_of_augmented_plane_model (p : W.Carrier) :
    C.E p = Φ.adjust 2 (C.slot 2).map (C.g₂ p) :=
  rfl

theorem stage_succ_eq (st : Fin 3) (p : W.Carrier) :
    C.stage st.succ p = Φ.adjust st (C.slot st).map (C.stage st.castSucc p) := by
  fin_cases st <;> rfl

include C in
theorem cutoff_mem_Icc (st : Fin 3) (z : BA) : Φ.cutoff st z ∈ Icc (0 : ℝ) 1 := by
  have hB := C.cutoff_bindings
  fin_cases st
  · exact hB.1.2.1 z
  · exact hB.2.1.2.1 z
  · exact hB.2.2.2.1 z

include C in
theorem cutoff_deriv_zero (p : W.Carrier) :
    DifferentiableAt ℝ (Φ.cutoff 0) (Φ.stageMap p) ∧
      ‖fderiv ℝ (Φ.cutoff 0) (Φ.stageMap p)‖ ≤ bcut / Bscale.rho p := by
  have hB := C.cutoff_bindings
  exact ⟨(hB.1.1.differentiable (by simp)) _, hB.1.2.2.2.2 p⟩

theorem cutoff_deriv_one (p : W.Carrier) :
    DifferentiableAt ℝ (Φ.cutoff 1) (Φ.adjust 0 (C.slot 0).map (Φ.stageMap p)) ∧
      ‖fderiv ℝ (Φ.cutoff 1) (Φ.adjust 0 (C.slot 0).map (Φ.stageMap p))‖ ≤
        bcut / Bscale.rho p := by
  have hB := C.cutoff_bindings.2.1
  have h := hB.2.2.2.2 p 1 ⟨zero_le_one, le_rfl⟩
  have e := segment_one (Φ.stageMap p) (Φ.adjust 0 (C.slot 0).map (Φ.stageMap p))
  have hpos : 0 < scaleMarker M Bscale F P (Φ.adjust 0 (C.slot 0).map (Φ.stageMap p)) :=
    (congrArg (fun z => 0 < scaleMarker M Bscale F P z) e).mp h.1
  have hd : ‖fderiv ℝ (Φ.cutoff 1) (Φ.adjust 0 (C.slot 0).map (Φ.stageMap p))‖ ≤
      bcut / Bscale.rho p :=
    (congrArg (fun z => ‖fderiv ℝ (Φ.cutoff 1) z‖ ≤ bcut / Bscale.rho p) e).mp h.2
  have hopen : IsOpen {z : BA | 0 < scaleMarker M Bscale F P z} :=
    isOpen_lt continuous_const (scaleMarker M Bscale F P).continuous
  exact ⟨(hB.1.contDiffAt (hopen.mem_nhds hpos)).differentiableAt (by simp), hd⟩

theorem cutoff_deriv_two (p : W.Carrier) :
    DifferentiableAt ℝ (Φ.cutoff 2)
        (Φ.adjust 1 (C.slot 1).map (Φ.adjust 0 (C.slot 0).map (Φ.stageMap p))) ∧
      ‖fderiv ℝ (Φ.cutoff 2)
        (Φ.adjust 1 (C.slot 1).map (Φ.adjust 0 (C.slot 0).map (Φ.stageMap p)))‖ ≤
        bcut / Bscale.rho p := by
  have hB := C.cutoff_bindings.2.2
  have h := hB.2.2.2.2 p 1 ⟨zero_le_one, le_rfl⟩
  have e := segment_one (Φ.stageMap p)
    (Φ.adjust 1 (C.slot 1).map (Φ.adjust 0 (C.slot 0).map (Φ.stageMap p)))
  exact ⟨(hB.1.differentiable (by simp)) _,
    (congrArg (fun z => ‖fderiv ℝ (Φ.cutoff 2) z‖ ≤ bcut / Bscale.rho p) e).mp h⟩

theorem scaleBlend_eq_of_notMem {y : BA} (hy : y ∉ tsupport (Φ.cutoff 0)) :
    (fun z => scaleMarker M Bscale F P z + Φ.cutoff 0 z *
      (scaleMarker M Bscale F P ((C.slot 0).map z) - scaleMarker M Bscale F P z)) =ᶠ[𝓝 y]
      scaleMarker M Bscale F P := by
  filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hy] with z hz
  rw [image_eq_zero_of_notMem_tsupport hz, zero_mul, add_zero]

end BoundaryStageChain

namespace Chain

theorem row_chain (C : Chain D Kj Ξ Sg eg c cw bcut bder κ)
    (hzero : ∀ (z : BoundarySupplyCore.zeroIndex (M := M) (Bscale := Bscale) (F := F)) (i : Fin P.cusp.count),
      Disjoint (BoundarySupplyCore.zeroBall (M := M) (Bscale := Bscale) (F := F) z)
        ((P.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92}))
    (hu : ∀ i, ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (chainBoundaryU C.E i))
    {εd c₃ : ℝ} (hεd : εd < 1 / 1000000) (hc₃0 : 0 ≤ c₃) (hc₃ : c₃ < 1 / 100000)
    (hBI : ∀ (i : Fin P.cusp.count) (p : W.Carrier),
      |(augmentedBoundaryCoord i (C.E p)).1 - (P.toBoundaryCollar.block i p).1| < εd ∧
        |(augmentedBoundaryCoord i (C.E p)).2 - (P.toBoundaryCollar.block i p).2| < εd)
    (hBFM : ∀ (i : Fin P.cusp.count), ∀ p ∈ P.toBoundaryCollar.safeBand i,
      (augmentedBoundaryCoord i (C.E p)).2 = 1)
    (hBD : ∀ (i : Fin P.cusp.count), ∀ x ∈ P.toBoundaryCollar.collarBand i,
      38 ≤ P.toBoundaryCollar.height i x → P.toBoundaryCollar.height i x ≤ 42 →
      ∀ v : TangentSpace W.model x,
        |mvfderiv W.model (fun y => chainBoundaryU C.E i y -
            P.toBoundaryCollar.height i y) x v| ≤ c₃ * Real.sqrt (g.inner x v v)) :
    (∀ i, P.toBoundaryCollar.BoundaryCuspCoreComponent
        (chainBoundaryU C.E) (chainBoundaryV C.E) i) ∧
      BoundaryCollar.BoundaryGeometricOutput P.toBoundaryCollar
        (chainBoundaryU C.E) (chainBoundaryV C.E)
        (BoundarySupplyCore.zeroBall (M := M) (Bscale := Bscale) (F := F)) :=
  BoundarySupplyCore.row_supply hzero hu hεd hc₃0 hc₃ hBI hBFM hBD

end Chain

namespace BoundaryStageChainWithBounds

theorem edgeFaceSet_iff_of_E_eq {C : Chain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : Bases C}
    {Kc : CompactSlimChoice Bs} {ℓ : Kc.EdgeFaceLabel} {p q : W.Carrier}
    (hE : C.E q = C.E p) :
    q ∈ Kc.edgeFaceSet ℓ ↔ p ∈ Kc.edgeFaceSet ℓ := by
  have hst : ∀ st, C.stageMap st q = C.stageMap st p := fun st => by
    change Φ.stageProj st (C.E q) = Φ.stageProj st (C.E p)
    rw [hE]
  rcases ℓ with k | i | ⟨j, e⟩
  · change (9 / 10 * zeroRadius M Bscale F k ≤ C.zeroMarker k q ∧
        C.zeroCoord k q = 2 / 5 * C.zeroMarker k q) ↔
      (9 / 10 * zeroRadius M Bscale F k ≤ C.zeroMarker k p ∧
        C.zeroCoord k p = 2 / 5 * C.zeroMarker k p)
    simp only [Chain.zeroMarker, Chain.zeroCoord, hE]
  · change ((9 / 10 : ℝ) ≤ (C.markerPair i q).2 ∧ (C.markerPair i q).1 = 40 * (C.markerPair i q).2) ↔
      ((9 / 10 : ℝ) ≤ (C.markerPair i p).2 ∧ (C.markerPair i p).1 = 40 * (C.markerPair i p).2)
    simp only [Chain.markerPair, hE]
  · change q ∈ Bs.source 2 ∩ C.stageMap 2 ⁻¹' {_} ↔
      p ∈ Bs.source 2 ∩ C.stageMap 2 ⁻¹' {_}
    rw [Bs.slim_source_eq]
    simp only [mem_inter_iff, mem_preimage, hst 2]

theorem not_mem_relInterior_circleBase {C : Chain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : Bases C}
    (Kc : CompactSlimChoice Bs)
    (hRsat : Kc.remainder = Bs.source 0 ∩
      C.stageMap 0 ⁻¹' (C.stageMap 0 '' Kc.remainder)) {p : W.Carrier}
    (hp : p ∈ frontier Kc.M₂) (hpR : p ∈ Kc.remainder) :
    C.stageMap 0 p ∉ relInterior (Bs.base 0) (C.stageMap 0 '' Kc.remainder) := by
  intro h
  obtain ⟨-, O, hO, hyO, hOsub⟩ := mem_relInterior_iff.mp h
  have hU : IsOpen (Bs.source 0 ∩ C.stageMap 0 ⁻¹' O) :=
    (BoundaryStageChain.continuousOn_stageMap C 0).isOpen_inter_preimage
      (Bs.isOpen_source 0 (by decide)) hO
  have hpX : p ∈ Bs.source 0 := (hRsat ▸ hpR : p ∈ Bs.source 0 ∩ _).1
  have hsub : Bs.source 0 ∩ C.stageMap 0 ⁻¹' O ⊆ Kc.M₂ := by
    intro q hq
    have hbase : C.stageMap 0 q ∈ Bs.base 0 := Bs.image_eq 0 ▸ mem_image_of_mem _ hq.1
    have hqC : C.stageMap 0 q ∈ C.stageMap 0 '' Kc.remainder :=
      hOsub ⟨hq.2, hbase⟩
    have : q ∈ Kc.remainder := hRsat ▸ ⟨hq.1, hqC⟩
    exact this.1
  exact hp.2 (interior_maximal hsub hU ⟨hpX, hyO⟩)

theorem cuspFront_fibre_subset_direct {C : Chain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : Bases C}
    (i : Fin P.cusp.count) {p : W.Carrier} (hp : p ∈ C.cuspFront i) :
    Bs.fibre 2 (C.stageMap 2 p) ⊆ C.cuspFront i :=
  fun _ hq => cuspFront_saturated (C := C) 2 i hp hq.2

end BoundaryStageChainWithBounds

theorem card_le_two_of_horizontal_unique {C : Chain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : Bases C}
    (Kc : CompactSlimChoice Bs) {y : BA}
    (huniq : ∀ ℓ₁ ℓ₂ : Kc.EdgeFaceLabel, Bs.fibre 0 y ⊆ Kc.edgeFaceSet ℓ₁ →
      Bs.fibre 0 y ⊆ Kc.edgeFaceSet ℓ₂ → ℓ₁ = ℓ₂) :
    ((circleLabelsAt Kc y).filter fun f => f.isLeft).card ≤ 1 ∧
      (circleLabelsAt Kc y).card ≤ 2 := by
  have hH : ((circleLabelsAt Kc y).filter fun f => f.isLeft).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    rw [Finset.mem_filter, mem_circleLabelsAt] at ha hb
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg Sum.inl (huniq a b ha.1 hb.1)
    · simp at hb
    · simp at ha
    · simp at ha
  refine ⟨hH, ?_⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := circleLabelsAt Kc y)
    (fun f : CircleFaceLabel Kc => f.isLeft = true)
  have hV : ((circleLabelsAt Kc y).filter fun f => ¬ f.isLeft = true).card ≤ 1 := by
    refine (Finset.card_le_card fun f hf => ?_).trans (vertical_card_le_one Kc y)
    rw [Finset.mem_filter] at hf ⊢
    refine ⟨hf.1, ?_⟩
    rcases f with f | f
    · exact absurd rfl hf.2
    · rfl
  omega

namespace BoundaryZeroDomains

theorem slimPieceOf_subset_M₁ {C : Chain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : Bases C}
    (Z : BoundaryZeroDomains C Bs) (Kset : Set BA) :
    Bs.slimPieceOf Kset ⊆ C.zeroDomainCuspCoreInteriorComplement := by
  rintro q ⟨hqX, -, hqD⟩
  have hq : q ∈ Bs.source 2 ∩ C.stageMap 2 ⁻¹' Bs.slimBaseDomain := ⟨hqX, hqD⟩
  rw [Z.slimSource_inter_preimage] at hq
  exact hq.1

theorem isClosed_slimPieceOf {C : Chain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : Bases C}
    (Z : BoundaryZeroDomains C Bs) {Kset : Set BA}
    (hK : IsCompact Kset) (hKB : Kset ⊆ Bs.base 2) : IsClosed (Bs.slimPieceOf Kset) := by
  have heq : Bs.slimPieceOf Kset =
      (Bs.source 2 ∩ C.stageMap 2 ⁻¹' Kset) ∩ C.zeroDomainCuspCoreInteriorComplement := by
    ext q
    constructor
    · intro hq
      exact ⟨⟨hq.1, hq.2.1⟩, Z.slimPieceOf_subset_M₁ Kset hq⟩
    · rintro ⟨⟨hqX, hqK⟩, hqM⟩
      exact ⟨hqX, hqK, q, ⟨hqM, hqX⟩, rfl⟩
  rw [heq]
  exact ((Bs.proper 2 Kset hKB hK).inter_right (BoundaryStageChain.isClosed_M₁ C)).isClosed

end BoundaryZeroDomains

namespace CompactSlimChoice

theorem zero_exclusion_of_mem_M₂ {C : Chain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : Bases C}
    (Z : BoundaryZeroDomains C Bs) (Kc : CompactSlimChoice Bs) :
    letI := inducedMetricSpace M.metric
    letI := M.complete
    ∀ q : W.pieceInterior ⊤, q.val ∈ Kc.M₂ →
      (letI := F.instMetricN; letI := F.instChartedN
        letI := F.instMetricC
        ∀ z (hz : z ∈ F.zero.centres),
          38 / 100 * (F.zero.zero z hz).radius ≤ dist q z) := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  let _ := F.instMetricN
  let _ := F.instChartedN
  let _ := F.instMetricC
  intro q hq z hz
  by_contra h
  push Not at h
  let k : ZeroIdx (M := M) (Bscale := Bscale) (F := F) := ⟨z, (Set.Finite.mem_toFinset _).mpr hz⟩
  have hint : q.val ∈ interior (C.actualZeroDomain k) := Z.zero_cover k q h
  have hsub : C.actualZeroDomain k ⊆ (⋃ k, C.actualZeroDomain k) ∪ C.cuspCores :=
    fun x hx => Or.inl (mem_iUnion.mpr ⟨k, hx⟩)
  exact hq.1 (interior_mono hsub hint)

theorem frontier_sdiff_subset_remainder {C : Chain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : Bases C}
    (Kc : CompactSlimChoice Bs) :
    frontier Kc.M₂ \ relInterior (frontier Kc.M₂) Kc.horizontalFace ⊆
      Kc.remainder ∩ frontier Kc.M₂ := by
  rintro p ⟨hpf, hpr⟩
  have hsub : frontier Kc.M₂ ⊆ Kc.M₂ := (isClosed_M₂ Kc).frontier_subset
  refine ⟨⟨hsub hpf, fun hrel => hpr ?_⟩, hpf⟩
  obtain ⟨x, hx, rfl⟩ := hrel
  obtain ⟨t, htsub, hto, hxt⟩ := mem_interior.mp hx
  refine ⟨⟨x.val, hpf⟩, ?_, rfl⟩
  rw [mem_interior]
  refine ⟨Set.inclusion hsub ⁻¹' t, ?_, hto.preimage (continuous_inclusion hsub), hxt⟩
  intro z hz
  have hz' : (z : W.Carrier) ∈ Kc.M₂ ∩ Bs.source 1 := htsub hz
  exact ⟨z.2, hz'.2⟩

theorem pieces_of_rest {C : Chain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : Bases C}
    (Kc : CompactSlimChoice Bs) (er : RelativeEdgeRestriction Kc)
    (hX1 : Kc.remainder ⊆ Bs.source 0)
    (hV : Kc.verticalFace ⊆ Kc.remainder)
    (hF : Kc.remainder ∩ frontier Kc.M₂ ⊆
      frontier Kc.M₂ \ relInterior (frontier Kc.M₂) Kc.horizontalFace)
    (hsat : Bs.source 0 ∩ C.stageMap 0 ⁻¹' (C.stageMap 0 '' Kc.remainder) ⊆ Kc.remainder) :
    Kc.remainder ⊆ Bs.source 0 ∧ Kc.edgePiece ∩ Kc.remainder = Kc.verticalFace ∧
      Kc.remainder ∩ frontier Kc.M₂ =
        frontier Kc.M₂ \ relInterior (frontier Kc.M₂) Kc.horizontalFace ∧
      Kc.remainder = Bs.source 0 ∩ C.stageMap 0 ⁻¹' (C.stageMap 0 '' Kc.remainder) ∧
      ∀ p ∈ Kc.verticalFace ∩ Kc.horizontalFace, ∃! ℓ, er.faceFun ℓ (C.stageMap 1 p) = 0 := by
  refine ⟨hX1, ?_, ?_, ?_, fun p hp => corner_unique Kc er hp⟩
  · exact Subset.antisymm (edgePiece_inter_remainder_subset Kc)
      (fun p hp => ⟨hp.1, hV hp⟩)
  · exact Subset.antisymm hF (frontier_sdiff_subset_remainder Kc)
  · exact Subset.antisymm (fun x hx => ⟨hX1 hx, x, hx, rfl⟩) hsat

end CompactSlimChoice

theorem slimCut_faces {C : Chain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : Bases C}
    (Z : BoundaryZeroDomains C Bs) {Kset : Set BA} (hK : BoundarySlimCut Bs Kset) :
    Bs.slimPieceOf Kset ∩ Bs.M₂Of Kset =
        frontier (Bs.slimPieceOf Kset) \ frontier C.zeroDomainCuspCoreInteriorComplement ∧
      frontier (Bs.M₂Of Kset) =
        (frontier C.zeroDomainCuspCoreInteriorComplement \ Bs.slimPieceOf Kset) ∪
          (frontier (Bs.slimPieceOf Kset) \ frontier C.zeroDomainCuspCoreInteriorComplement) ∧
      Disjoint (frontier C.zeroDomainCuspCoreInteriorComplement \ Bs.slimPieceOf Kset)
        (frontier (Bs.slimPieceOf Kset) \ frontier C.zeroDomainCuspCoreInteriorComplement) := by
  obtain ⟨-, -, hfr, hdis, hfive, -⟩ := relative_interior_removal
    ((⋃ k, C.actualZeroDomain k) ∪ C.cuspCores) (Bs.slimPieceOf Kset)
    (Z.slimPieceOf_subset_M₁ Kset) hK.piece_regular
    (BoundarySlimCut.piece_inter_frontier_subset hK.faces_subset)
  exact ⟨hfive, hfr, hdis⟩

end ChainP02a

/-! ### Cut geometry of a buffered decomposition -/

section CutGeometry

variable {D : AugmentedData P M Bscale F Φ} {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ}
  {bcut bder κ : ℝ}

abbrev BoundaryStageGeometryOfBufferedDecomposition.stageGeometry
    {C : Chain D Kj Ξ Sg eg c cw bcut bder κ}
    {dec : BoundaryDecompositionSourceBufferedFive C}
    {zc : BoundaryZeroCuspExitOfBufferedDecomposition C dec}
    (G : BoundaryStageGeometryOfBufferedDecomposition zc) : SmoothDecompositionGeometry W zc.Et :=
  assembleBoundaryStagesC zc.zero zc.cusp G.slim G.edge G.circle

structure BoundaryLandingExitsOfBufferedDecomposition (C : Chain D Kj Ξ Sg eg c cw bcut bder κ)
    (dec : BoundaryDecompositionSourceBufferedFive C) where
  zc : BoundaryZeroCuspExitOfBufferedDecomposition C dec
  stages : BoundaryStageGeometryOfBufferedDecomposition zc
  slim : SlimCutPieces stages.stageGeometry stages.cut
  edgeFacts : EdgeCutFacts stages.stageGeometry stages.cut
  edgeModels : EdgeComponentModels (edgeBundleOfCut stages.stageGeometry stages.cut edgeFacts)
  circleFacts : CircleCutFacts stages.stageGeometry stages.cut
  cover : CutCoverFacts stages.stageGeometry stages.cut
  faces : JunctionFaceFacts stages.stageGeometry stages.cut
    ⟨slim, edgeFacts, circleFacts, edgeModels⟩
  rims : JunctionRimFacts stages.stageGeometry stages.cut
    ⟨slim, edgeFacts, circleFacts, edgeModels⟩
  corners : CornerCutFacts faces rims

namespace BoundaryStageChainWithBounds

variable {C : Chain D Kj Ξ Sg eg c cw bcut bder κ}
  {dec : BoundaryDecompositionSourceBufferedFive C}
  {zc : BoundaryZeroCuspExitOfBufferedDecomposition C dec}

theorem cut_slimSet_eq (G : BoundaryStageGeometryOfBufferedDecomposition zc) :
    G.cut.slimSet = dec.slim.piece :=
  (stageSetSrc G.slim_ident G.cut.D₃).trans (by rw [G.cut_D₃]; rfl)

theorem cut_edgeSet_eq (G : BoundaryStageGeometryOfBufferedDecomposition zc) :
    G.cut.edgeSet = dec.slim.edgePiece :=
  (edgeSetSrc_of_stage G.edge_ident G.edge_height G.edge_level).trans
    G.edgePiece_eq.symm

theorem cut_M₂_M₃_eq (G : BoundaryStageGeometryOfBufferedDecomposition zc) :
    G.cut.M₂ = dec.slim.M₂ ∧ G.cut.M₃ = dec.slim.remainder := by
  have hM2 : G.cut.M₂ = dec.slim.M₂ := by
    unfold CutChoice.M₂
    rw [regionM1_eq zc, cut_slimSet_eq G]
    rfl
  refine ⟨hM2, ?_⟩
  unfold CutChoice.M₃
  rw [hM2, cut_edgeSet_eq G]
  rfl

end BoundaryStageChainWithBounds

end CutGeometry

/-! ### One adjustment step at a slot -/

section SlotSteps

variable {Γ Sg eg : Fin 3 → ℝ} {DP : AugmentedPlaneModel P M Bscale F Φ Γ Sg eg} {Kj : ℕ}

namespace BoundaryStageSlot

theorem stage_radius_bounds_V3_BGR {st : Fin 3} (hsg : 0 < Sg st) {p : W.Carrier} {z : BA}
    (hloc : z ∈ tsupport (Φ.cutoff st) → ∃ q : W.pieceInterior ⊤, q.val = p ∧
      Φ.stageProj st (Φ.stageMap p) ∈ Φ.stageCloud st)
    (hz0 : z ∈ tsupport (Φ.cutoff st)) :
    3 / 5 * (Sg st * Bscale.rho p) ≤
        DP.stageRadius st (Sg st) (Φ.stageProj st (Φ.stageMap p)) ∧
      DP.stageRadius st (Sg st) (Φ.stageProj st (Φ.stageMap p)) ≤
        5 / 3 * (Sg st * Bscale.rho p) := by
  obtain ⟨q, hq, hx⟩ := hloc hz0
  have hc := BoundaryAugmentedPlaneModel.stageRadius_cmp (DP := DP) st hsg.le hx (q := q)
    (by rw [hq])
  rw [hq] at hc
  exact hc

theorem stage_step_value_V3_BGR {st : Fin 3} {Ξs cws : ℝ}
    (sl : StageSlot DP.toAugmentedData st Kj Ξs (Sg st) cws)
    (hΞ : 0 < Ξs) (hsg : 0 < Sg st)
    (hψ : ∀ z, Φ.cutoff st z ∈ Icc (0 : ℝ) 1)
    (p : W.Carrier) (z : BA)
    (hloc : z ∈ tsupport (Φ.cutoff st) → ∃ q : W.pieceInterior ⊤, q.val = p ∧
      Φ.stageProj st (Φ.stageMap p) ∈ Φ.stageCloud st)
    (hz : ‖z - Φ.stageMap p‖ < 3 / 5 * (Sg st * Bscale.rho p)) :
    ‖Φ.adjust st sl.map z - z‖ ≤
      ‖z - Φ.stageMap p‖ + Ξs * (5 / 3 * (Sg st * Bscale.rho p)) := by
  have hC : 0 ≤ ‖z - Φ.stageMap p‖ + Ξs * (5 / 3 * (Sg st * Bscale.rho p)) :=
    add_nonneg (norm_nonneg (z - Φ.stageMap p))
      (mul_nonneg hΞ.le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 3)
        (mul_nonneg hsg.le (Bscale.rho_pos p).le)))
  by_cases hz0 : z ∈ tsupport (Φ.cutoff st)
  · have hx : Φ.stageProj st (Φ.stageMap p) ∈ Φ.stageCloud st :=
      (hloc hz0).choose_spec.2
    have hb := stage_radius_bounds_V3_BGR (DP := DP) hsg hloc hz0
    have hd : ‖Φ.stageProj st z - Φ.stageProj st (Φ.stageMap p)‖ ≤ ‖z - Φ.stageMap p‖ :=
      norm_stageProj_sub_le st z (Φ.stageMap p)
    have hlt : ‖Φ.stageProj st z - Φ.stageProj st (Φ.stageMap p)‖ <
        DP.stageRadius st (Sg st) (Φ.stageProj st (Φ.stageMap p)) :=
      lt_of_le_of_lt hd (lt_of_lt_of_le hz hb.1)
    have h := adjust_sub_le sl hx rfl hlt (hψ z)
    have h2 : Ξs * DP.stageRadius st (Sg st) (Φ.stageProj st (Φ.stageMap p)) ≤
        Ξs * (5 / 3 * (Sg st * Bscale.rho p)) :=
      mul_le_mul_of_nonneg_left hb.2 hΞ.le
    linarith only [h, h2, hd]
  · rw [adjust_eq_of_notMem st sl.map hz0, sub_self, norm_zero]
    exact hC

theorem stage_value_V3_BAUGD_active {st : Fin 3} {Ξs cws : ℝ}
    (hΞ : 0 < Ξs) (hsg : 0 < Sg st) (hψ : ∀ z, Φ.cutoff st z ∈ Icc (0 : ℝ) 1)
    (p : W.Carrier) (z : BA)
    (hloc : z ∈ tsupport (Φ.cutoff st) → ∃ q : W.pieceInterior ⊤, q.val = p ∧
      Φ.stageProj st (Φ.stageMap p) ∈ Φ.stageCloud st)
    (hz : ‖z - Φ.stageMap p‖ < 3 / 5 * (Sg st * Bscale.rho p))
    (O : CloudManifold (gafStageDim st) Kj Ξs cws (Φ.stageCloud st) (Φ.stageCloudEnlarged st)
      (DP.toAugmentedData.stageRadius st (Sg st)) (DP.toAugmentedData.stagePlane st)) :
    ‖adjustmentMap (Φ.stageQ st) (fun y => (Φ.stageQ st).starProjection (O.ambient y))
        (Φ.cutoff st) z - z‖ ≤
      ‖z - Φ.stageMap p‖ + Ξs * (5 / 3 * (Sg st * Bscale.rho p)) := by
  have hπ := Φ.starProjection_stageQ st
  have hπu : (Φ.stageQ st).starProjection (Φ.stageMap p) = Φ.stageProj st (Φ.stageMap p) :=
    DFunLike.congr_fun hπ _
  have hloc' : z ∈ tsupport (Φ.cutoff st) →
      Φ.stageProj st (Φ.stageMap p) ∈ Φ.stageCloud st := fun h => by
    obtain ⟨-, -, hx⟩ := hloc h
    exact hx
  have hrx : z ∈ tsupport (Φ.cutoff st) →
      3 / 5 * (Sg st * Bscale.rho p) ≤
          DP.toAugmentedData.stageRadius st (Sg st) (Φ.stageProj st (Φ.stageMap p)) ∧
        DP.toAugmentedData.stageRadius st (Sg st) (Φ.stageProj st (Φ.stageMap p)) ≤
          5 / 3 * (Sg st * Bscale.rho p) := fun h => by
    obtain ⟨q, hq, hx⟩ := hloc h
    have hc := BoundaryAugmentedPlaneModel.stageRadius_cmp (DP := DP) st hsg.le hx (q := q)
      (by rw [hq])
    rw [hq] at hc
    exact hc
  by_cases hz0 : z ∈ tsupport (Φ.cutoff st)
  · have hx : Φ.stageProj st (Φ.stageMap p) ∈ Φ.stageCloud st := hloc' hz0
    have hxu : (Φ.stageQ st).starProjection (Φ.stageMap p) ∈ Φ.stageCloud st := by
      rw [hπu]; exact hx
    have hr1 : 3 / 5 * (Sg st * Bscale.rho p) ≤
        DP.toAugmentedData.stageRadius st (Sg st) (Φ.stageProj st (Φ.stageMap p)) :=
      (hrx hz0).1
    have hr1' : 3 / 5 * (Sg st * Bscale.rho p) ≤
        DP.toAugmentedData.stageRadius st (Sg st)
          ((Φ.stageQ st).starProjection (Φ.stageMap p)) := by
      rw [hπu]; exact hr1
    have hdist : dist ((Φ.stageQ st).starProjection z)
        ((Φ.stageQ st).starProjection (Φ.stageMap p)) ≤ ‖z - Φ.stageMap p‖ := by
      rw [dist_eq_norm, ← map_sub]
      exact Submodule.norm_starProjection_apply_le _ _
    have hw : (Φ.stageQ st).starProjection z ∈
        ball ((Φ.stageQ st).starProjection (Φ.stageMap p))
          (DP.toAugmentedData.stageRadius st (Sg st)
            ((Φ.stageQ st).starProjection (Φ.stageMap p))) := by
      rw [mem_ball]
      exact lt_of_le_of_lt hdist (lt_of_lt_of_le hz hr1')
    have hvalue := O.adjust_value_le (Φ.stageQ st) (Φ.cutoff st) hψ hxu hw
    have hr2 : DP.toAugmentedData.stageRadius st (Sg st) (Φ.stageProj st (Φ.stageMap p)) ≤
        5 / 3 * (Sg st * Bscale.rho p) :=
      (hrx hz0).2
    have hr2' : DP.toAugmentedData.stageRadius st (Sg st)
        ((Φ.stageQ st).starProjection (Φ.stageMap p)) ≤
        5 / 3 * (Sg st * Bscale.rho p) := by
      rw [hπu]; exact hr2
    have hε := O.eps_pos
    have h2 : Ξs * DP.toAugmentedData.stageRadius st (Sg st)
        ((Φ.stageQ st).starProjection (Φ.stageMap p)) ≤
        Ξs * (5 / 3 * (Sg st * Bscale.rho p)) := mul_le_mul_of_nonneg_left hr2' hε.le
    linarith
  · rw [adjustmentMap_eq_of_notMem_tsupport _ _ _ hz0, sub_self, norm_zero]
    have h1 : 0 ≤ Ξs * (5 / 3 * (Sg st * Bscale.rho p)) := by
      have := Bscale.rho_pos p
      positivity
    linarith [norm_nonneg (z - Φ.stageMap p)]

theorem stage_value {st : Fin 3} {Ξs cws : ℝ}
    (sl : StageSlot DP.toAugmentedData st Kj Ξs (Sg st) cws)
    (hΞ : 0 < Ξs) (hsg : 0 < Sg st) (hψ : ∀ z, Φ.cutoff st z ∈ Icc (0 : ℝ) 1)
    (p : W.Carrier) (z : BA)
    (hloc : z ∈ tsupport (Φ.cutoff st) → ∃ q : W.pieceInterior ⊤, q.val = p ∧
      Φ.stageProj st (Φ.stageMap p) ∈ Φ.stageCloud st)
    (hz : ‖z - Φ.stageMap p‖ < 3 / 5 * (Sg st * Bscale.rho p)) :
    ‖Φ.adjust st sl.map z - z‖ ≤
        ‖z - Φ.stageMap p‖ + Ξs * (5 / 3 * (Sg st * Bscale.rho p)) := by
  cases sl with
  | inactive hcore henl => exact stage_value_V3_BAUGD_inactive hΞ hsg p z hcore henl
  | active O =>
    rw [stage_value_V3_BAUGD_active_eq O]
    exact stage_value_V3_BAUGD_active hΞ hsg hψ p z hloc hz O

theorem stage_zero_step {st : Fin 3} {Ξs cws : ℝ}
    (sl : StageSlot DP.toAugmentedData st Kj Ξs (Sg st) cws)
    (hΞ : 0 < Ξs) (hsg : 0 < Sg st) (hSgΞ : Sg st ≤ Ξs / 10000)
    (hψ : ∀ z, Φ.cutoff st z ∈ Icc (0 : ℝ) 1) (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F))
    (hzt : zeroTag (M := M) (Bscale := Bscale) (F := F) k ∈ Φ.stageTags st) (p : W.Carrier)
    (z : BA)
    (hloc : z ∈ tsupport (Φ.cutoff st) → ∃ q : W.pieceInterior ⊤, q.val = p ∧
      Φ.stageProj st (Φ.stageMap p) ∈ Φ.stageCloud st)
    (hz : ‖z - Φ.stageMap p‖ < 3 / 5 * (Sg st * Bscale.rho p))
    (hρ : 200 * zeroRadius M Bscale F k / T < Bscale.rho p)
    (hJ : zeroBlockCLM (P := P) (M := M) (Bscale := Bscale) (F := F) k z = 0) :
    zeroBlockCLM (P := P) (M := M) (Bscale := Bscale) (F := F) k (Φ.adjust st sl.map z) = 0 := by
  cases sl with
  | inactive hcore henl =>
    have hid : Φ.adjust st (StageSlot.map (.inactive hcore henl :
        StageSlot DP.toAugmentedData st Kj Ξs (Sg st) cws)) = id :=
      Φ.adjust_id st
    rw [hid]
    exact hJ
  | active O =>
    have hmap : Φ.adjust st (StageSlot.map (.active O :
        StageSlot DP.toAugmentedData st Kj Ξs (Sg st) cws)) =
        adjustmentMap (Φ.stageQ st) (fun y => (Φ.stageQ st).starProjection (O.ambient y))
          (Φ.cutoff st) := rfl
    rw [hmap]
    have hπ := Φ.starProjection_stageQ st
    have hloc' : z ∈ tsupport (Φ.cutoff st) →
        Φ.stageProj st (Φ.stageMap p) ∈ Φ.stageCloud st := fun h => by
      obtain ⟨-, -, hx⟩ := hloc h
      exact hx
    have hrx : z ∈ tsupport (Φ.cutoff st) →
        3 / 5 * (Sg st * Bscale.rho p) ≤
            DP.stageRadius st (Sg st) (Φ.stageProj st (Φ.stageMap p)) ∧
          DP.stageRadius st (Sg st) (Φ.stageProj st (Φ.stageMap p)) ≤
            5 / 3 * (Sg st * Bscale.rho p) := fun h => by
      obtain ⟨q, hq, hx⟩ := hloc h
      have hc := BoundaryAugmentedPlaneModel.stageRadius_cmp (DP := DP) st hsg.le hx (q := q)
        (by rw [hq])
      rw [hq] at hc
      exact hc
    have h := CloudManifold.adjustmentMap_step_estimates_of_radius_comparison
      (H := BA) O (Φ.stageQ st)
      (Φ.stageProj st) (fun v => DFunLike.congr_fun hπ v) (Φ.cutoff st) hψ
      (zeroBlockCLM (P := P) (M := M) (Bscale := Bscale) (F := F) k)
      (Φ.orthogonal_stageQ_le_ker_tag hzt)
      (Φ.stageMap p) z 0 hloc' hrx hz
      (fun h0 y hyI hwin => by
        obtain ⟨q, rfl, hx⟩ := hloc h0
        exact BoundaryAugmentedPlaneModel.contributor_zeroBlock_window (DP := DP) hΞ st hSgΞ k hx
          hρ (O.I_subset hyI) hwin)
    exact h.2 hJ

end BoundaryStageSlot

end SlotSteps

/-! ### Contributor windows -/

namespace BoundaryStageReferences

variable {st : Fin 3} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {eta : W.pieceInterior ⊤ → W.pieceInterior ⊤ → E}
  {row : W.pieceInterior ⊤ → Fin P.cusp.count → E →L[ℝ] ℝ}
  (R : References P M Bscale F Φ st E eta row)

theorem pre_band_r (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    {r : ℝ} (hr : r ≤ 1 / 10000) {i : Fin P.cusp.count}
    {p : W.Carrier} (hp : p ∈ P.toBoundaryCollar.safeBand i)
    {y : BA} (hy : y ∈ Φ.stageCloud st)
    (hyx : dist y (Φ.stageProj st (Φ.stageMap p)) < r) :
    (R.planes.pre ⟨y, hy⟩).val ∈ P.toBoundaryCollar.collarBand i ∧
      31 < P.height i (R.planes.pre ⟨y, hy⟩).val ∧
      P.height i (R.planes.pre ⟨y, hy⟩).val < 79 ∧
      boundaryProfile (P.height i (R.planes.pre ⟨y, hy⟩).val) = 1 := by
  have hpre := R.pre_spec ⟨y, hy⟩
  have hcy : P.toBoundaryCollar.block i (R.planes.pre ⟨y, hy⟩).val =
      augmentedBoundaryCoord i y := by
    have h := congrArg (augmentedBoundaryCoord i) hpre.1
    rwa [Slots.augmentedBoundaryCoord_stageProj, hmap,
      BoundarySupplyCore.augmentedBoundaryCoord_boundaryOriginalMap] at h
  have hcx : augmentedBoundaryCoord i (Φ.stageProj st (Φ.stageMap p)) = (P.height i p, 1) := by
    rw [Slots.augmentedBoundaryCoord_stageProj, hmap,
      BoundarySupplyCore.augmentedBoundaryCoord_boundaryOriginalMap]
    exact P.toBoundaryCollar.block_eq_of_mem_safeBand i hp
  have hd1 := abs_augmentedBoundaryCoord_fst_sub_le y (Φ.stageProj st (Φ.stageMap p)) i
  have hd2 := abs_augmentedBoundaryCoord_snd_sub_le y (Φ.stageProj st (Φ.stageMap p)) i
  rw [← dist_eq_norm, ← hcy, hcx] at hd1 hd2
  have hu : |(P.toBoundaryCollar.block i (R.planes.pre ⟨y, hy⟩).val).1 - P.height i p| < r :=
    lt_of_le_of_lt hd1 hyx
  have hv : |(P.toBoundaryCollar.block i (R.planes.pre ⟨y, hy⟩).val).2 - 1| < r :=
    lt_of_le_of_lt hd2 hyx
  have hvpos : 0 < (P.toBoundaryCollar.block i (R.planes.pre ⟨y, hy⟩).val).2 := by
    have := (abs_lt.mp hv).1
    linarith only [this, hr]
  have hband : (R.planes.pre ⟨y, hy⟩).val ∈ P.toBoundaryCollar.collarBand i := by
    by_contra hnot
    have h0 := P.toBoundaryCollar.block_eq_zero_of_notMem_collarBand i hnot
    rw [h0] at hvpos
    exact lt_irrefl _ hvpos
  have hblk := P.toBoundaryCollar.block_eq_of_mem_collarBand i hband
  rw [hblk, boundaryBlock_fst] at hu
  rw [hblk, boundaryBlock_snd] at hv hvpos
  have hη0 : 0 ≤ P.height i p := by linarith only [hp.2.1]
  have hr1 : r < 1 := by linarith only [hr]
  have hdivr := DifferentialGeometry.Analysis.marker_division hu hv hη0 hp.2.2 hr1
  have hq : P.height i (R.planes.pre ⟨y, hy⟩).val *
      boundaryProfile (P.height i (R.planes.pre ⟨y, hy⟩).val) /
      boundaryProfile (P.height i (R.planes.pre ⟨y, hy⟩).val) =
      P.height i (R.planes.pre ⟨y, hy⟩).val := mul_div_cancel_right₀ _ hvpos.ne'
  rw [hq] at hdivr
  have hshift := height_shift_lt (r := r) (by linarith only [hr])
  have hηq := height_band hp.2.1 hp.2.2 (hdivr.trans hshift)
  have hχ : boundaryProfile (P.height i (R.planes.pre ⟨y, hy⟩).val) = 1 :=
    boundaryProfile_eq_one ⟨by linarith only [hηq.1], by linarith only [hηq.2]⟩
  exact ⟨hband, hηq.1, hηq.2, hχ⟩

theorem contributor_boundary_marker_slot (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    (hslot : ∀ a v (i : Fin P.cusp.count), R.planes.prune a v (Sum.inr i) = v (Sum.inr i))
    (hBA : letI := inducedMetricSpace M.metric
      ∀ a ∈ stageCentres M Bscale F st, ∀ i ∈ boundaryList P Bscale (Δ := Δ) st a,
        ∀ y : W.pieceInterior ⊤, dist y a < boundaryStageDomain Δ st * Bscale.rho a →
        |(P.height i y - P.height i a) / Bscale.rho a - row a i (eta a y - eta a a)| < θ)
    (hθ : θ < 1 / 100) {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hΛ : 0 ≤ Λ) (hΛC : Λ * boundaryStageDomain Δ st ≤ 1 / 2) {i : Fin P.cusp.count}
    {p : W.Carrier} (hp : p ∈ P.toBoundaryCollar.safeBand i)
    {y : BA} (hy : y ∈ Φ.stageCloud st)
    {r : ℝ} (hr : r ≤ 1 / 10000)
    (hyx : dist y (Φ.stageProj st (Φ.stageMap p)) < r) :
    boundaryMarkerCLM (M := M) (Bscale := Bscale) (F := F) i y = 1 ∧
      R.planes.plane y ≤ LinearMap.ker ((boundaryMarkerCLM (M := M) (Bscale := Bscale) (F := F) i :
        BA →L[ℝ] ℝ) : BA →ₗ[ℝ] ℝ) := by
  let _ := inducedMetricSpace M.metric
  have hpre := R.pre_spec ⟨y, hy⟩
  have ha := R.ref_mem ⟨y, hy⟩
  obtain ⟨hband, hη1, hη2, hχ⟩ := pre_band_r R hmap hr hp hy hyx
  have hηq : 31 < P.height i (R.planes.pre ⟨y, hy⟩).val ∧
      P.height i (R.planes.pre ⟨y, hy⟩).val < 79 := ⟨hη1, hη2⟩
  have hblk := P.toBoundaryCollar.block_eq_of_mem_collarBand i hband
  have hcy : P.toBoundaryCollar.block i (R.planes.pre ⟨y, hy⟩).val =
      augmentedBoundaryCoord i y := by
    have h := congrArg (augmentedBoundaryCoord i) hpre.1
    rwa [Slots.augmentedBoundaryCoord_stageProj, hmap,
      BoundarySupplyCore.augmentedBoundaryCoord_boundaryOriginalMap] at h
  refine ⟨?_, ?_⟩
  · change (augmentedBoundaryCoord i y).2 = 1
    rw [← hcy, hblk, boundaryBlock_snd, hχ]
  have hsupp : (R.planes.pre ⟨y, hy⟩).val ∈ tsupport (P.toBoundaryCollar.block i) := by
    refine subset_tsupport _ (Function.mem_support.mpr fun h0 => ?_)
    have := congrArg Prod.snd h0
    rw [hblk, boundaryBlock_snd, hχ] at this
    exact one_ne_zero this
  have hCpos : 0 < boundaryStageDomain Δ st * Bscale.rho (R.planes.ref ⟨y, hy⟩) :=
    lt_of_le_of_lt dist_nonneg hpre.2
  have hmeet : ∃ x ∈ tsupport (P.toBoundaryCollar.block i),
      riemannianEDistOf g (R.planes.ref ⟨y, hy⟩).val x <
        ENNReal.ofReal (boundaryStageDomain Δ st * Bscale.rho (R.planes.ref ⟨y, hy⟩)) := by
    refine ⟨_, hsupp, ?_⟩
    have h1 := riemannianEDistOf_val_le_completion W g M.metric
      M.inner_le (R.planes.ref ⟨y, hy⟩) (R.planes.pre ⟨y, hy⟩)
    rw [inducedMetricSpace_hmetric M.metric, dist_comm] at h1
    exact lt_of_le_of_lt h1 ((ENNReal.ofReal_lt_ofReal_iff hCpos).mpr hpre.2)
  have hi : i ∈ boundaryList P Bscale (Δ := Δ) st (R.planes.ref ⟨y, hy⟩) :=
    BoundaryCollar.mem_boundarySupportList_iff_edist.mpr hmeet
  have hRa := BoundarySupplyCore.rho_lt_two_of_meets hcusp hrd hprem hΛ hΛC hmeet
  have hRpos := Bscale.rho_pos (R.planes.ref ⟨y, hy⟩).val
  have hba := hBA _ ha i hi _ hpre.2
  have hθ0 : 0 < θ := lt_of_le_of_lt (abs_nonneg _) hba
  have hmodel : |boundaryModelHeight (P.height i (R.planes.ref ⟨y, hy⟩))
        (Bscale.rho (R.planes.ref ⟨y, hy⟩)) (row (R.planes.ref ⟨y, hy⟩) i)
        (eta (R.planes.ref ⟨y, hy⟩) (R.planes.ref ⟨y, hy⟩))
        (eta (R.planes.ref ⟨y, hy⟩) (R.planes.pre ⟨y, hy⟩)) -
      P.height i (R.planes.pre ⟨y, hy⟩).val| <
      Bscale.rho (R.planes.ref ⟨y, hy⟩) * θ := by
    simp only [boundaryModelHeight, map_sub]
    simp only [map_sub] at hba
    exact model_error_lt hRpos hba
  have hRθ : Bscale.rho (R.planes.ref ⟨y, hy⟩) * θ ≤ 1 := by
    have : Bscale.rho (R.planes.ref ⟨y, hy⟩) * θ ≤ 2 * rd * (1 / 100) :=
      mul_le_mul hRa.le hθ.le hθ0.le (by positivity)
    linarith
  have hh := model_height_band hηq.1 hηq.2 hmodel hRθ
  exact plane_le_ker_marker_of_listed_slot R hslot hy hi hh

theorem contributor_zero_window (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    {Γ sg eg : ℝ} (hR : BoundaryEnhancedPlaneSpecWithComparableRadii R Γ sg eg)
    (x₀ : W.pieceInterior ⊤) {Ξs : ℝ} (hΞ : 0 < Ξs) (hsg : 0 < sg) (hsgΞ : sg ≤ Ξs / 10000)
    {rd : ℝ} (hrd : 0 < rd)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hΛ : 0 ≤ Λ) (hΛC : Λ * boundaryStageDomain Δ st ≤ 1 / 2)
    {q : W.pieceInterior ⊤} (hρq : 20 * rd < Bscale.rho q)
    {x y : BA} (hx : x ∈ Φ.stageCloud st) (hqx : Φ.stageProj st (Φ.stageMap q.val) = x)
    (hy : y ∈ Φ.stageCloud st)
    (hwin : (closedBall y (80 * Ξs⁻¹ * (sg * Bscale.rho (R.planes.rsel x₀ y).val)) ∩
      ball x (8 * Ξs⁻¹ * (sg * Bscale.rho (R.planes.rsel x₀ x).val))).Nonempty)
    (i : Fin P.cusp.count) :
    boundaryBlockCLM (M := M) (Bscale := Bscale) (F := F) i y = 0 ∧
      R.planes.plane y ≤ LinearMap.ker ((boundaryBlockCLM (M := M) (Bscale := Bscale) (F := F) i :
        BA →L[ℝ] WithLp 2 (ℝ² × ℝ)) : BA →ₗ[ℝ] WithLp 2 (ℝ² × ℝ)) := by
  obtain ⟨u, hu1, hu2⟩ := hwin
  have hd : dist y x ≤ 88 * Ξs⁻¹ * max (sg * Bscale.rho (R.planes.rsel x₀ y).val)
      (sg * Bscale.rho (R.planes.rsel x₀ x).val) := by
    have h1 := mem_closedBall.mp hu1
    have h2 := (mem_ball.mp hu2).le
    have h3 := dist_triangle_left y x u
    have ha : 0 ≤ Ξs⁻¹ := (inv_pos.mpr hΞ).le
    have hleft := mul_le_mul_of_nonneg_left
      (le_max_left (sg * Bscale.rho (R.planes.rsel x₀ y).val)
        (sg * Bscale.rho (R.planes.rsel x₀ x).val))
      (show 0 ≤ 80 * Ξs⁻¹ from mul_nonneg (by norm_num) ha)
    have hright := mul_le_mul_of_nonneg_left
      (le_max_right (sg * Bscale.rho (R.planes.rsel x₀ y).val)
        (sg * Bscale.rho (R.planes.rsel x₀ x).val))
      (show 0 ≤ 8 * Ξs⁻¹ from mul_nonneg (by norm_num) ha)
    have hsum : 80 * Ξs⁻¹ * max (sg * Bscale.rho (R.planes.rsel x₀ y).val)
          (sg * Bscale.rho (R.planes.rsel x₀ x).val) +
        8 * Ξs⁻¹ * max (sg * Bscale.rho (R.planes.rsel x₀ y).val)
          (sg * Bscale.rho (R.planes.rsel x₀ x).val) =
        88 * Ξs⁻¹ * max (sg * Bscale.rho (R.planes.rsel x₀ y).val)
          (sg * Bscale.rho (R.planes.rsel x₀ x).val) := by ring
    linarith only [h1, h2, h3, hleft, hright, hsum]
  have hrw := radius_window R hR x₀ hΞ hsgΞ hx hy hd
  have hcx := rsel_cmp R hR x₀ hx hqx
  have hpre := pre_ge_rsel R hR x₀ hy
  have hρy : 3 / 5 * Bscale.rho (R.planes.rsel x₀ x).val ≤
      Bscale.rho (R.planes.rsel x₀ y).val := by
    have h := hrw.1
    have : sg * Bscale.rho (R.planes.rsel x₀ x).val / (5 / 3) =
        sg * (3 / 5 * Bscale.rho (R.planes.rsel x₀ x).val) := by ring
    rw [this] at h
    exact le_of_mul_le_mul_left h hsg
  refine contributor_boundary_zero_slot R hmap hcusp hR.prune_slot hrd hprem hΛ hΛC hy ?_ i
  linarith only [hrd, hρq, hcx.1, hρy, hpre]

end BoundaryStageReferences

namespace BoundaryAugmentedPlaneModel

theorem contributor_zero_window {Γ Sg eg : Fin 3 → ℝ}
    {DP : AugmentedPlaneModel P M Bscale F Φ Γ Sg eg}
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    {Ξs : ℝ} (hΞ : 0 < Ξs) (st : Fin 3) (hsg : 0 < Sg st)
    (hsgΞ : Sg st ≤ Ξs / 10000) {rd : ℝ} (hrd : 0 < rd)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000)
    {q : W.pieceInterior ⊤} (hρq : 20 * rd < Bscale.rho q)
    {x y : BA} (hx : x ∈ Φ.stageCloud st) (hqx : Φ.stageProj st (Φ.stageMap q.val) = x)
    (hy : y ∈ Φ.stageCloud st)
    (hwin : (closedBall y (80 * Ξs⁻¹ * DP.stageRadius st (Sg st) y) ∩
      ball x (8 * Ξs⁻¹ * DP.stageRadius st (Sg st) x)).Nonempty)
    (i : Fin P.cusp.count) :
    boundaryBlockCLM (M := M) (Bscale := Bscale) (F := F) i y = 0 ∧
      DP.stagePlane st y ≤ LinearMap.ker ((boundaryBlockCLM (M := M) (Bscale := Bscale) (F := F) i :
        BA →L[ℝ] WithLp 2 (ℝ² × ℝ)) : BA →ₗ[ℝ] WithLp 2 (ℝ² × ℝ)) := by
  have hΛC := lambda_mul_stageDomain_le hΛ hΔ hΛΔ st
  fin_cases st
  · exact BoundaryStageReferences.contributor_zero_window DP.circle hmap hcusp DP.circle_spec _
      hΞ hsg hsgΞ hrd hprem hΛ hΛC hρq hx hqx hy hwin i
  · exact BoundaryStageReferences.contributor_zero_window DP.edge hmap hcusp DP.edge_spec _
      hΞ hsg hsgΞ hrd hprem hΛ hΛC hρq hx hqx hy hwin i
  · exact BoundaryStageReferences.contributor_zero_window DP.slim hmap hcusp DP.slim_spec _
      hΞ hsg hsgΞ hrd hprem hΛ hΛC hρq hx hqx hy hwin i

end BoundaryAugmentedPlaneModel

end DifferentialGeometry.Geometry.Collapse.BoundaryStage
