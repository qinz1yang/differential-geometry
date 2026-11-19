module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedInterior
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryReplacementClosed

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal NNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Analysis DifferentialGeometry

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

theorem one_sub_cfsRamp_eq_edgeHeightProfile (u : ℝ) :
    1 - cfsRamp edgeTransition 8 9 u = edgeHeightProfile u := by
  unfold cfsRamp edgeTransition edgeHeightProfile descendingIntervalProfile
  ring

namespace BoundarySupplyCore

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    W g δn n B oM)

open Classical in
def edgeBlockU (j : W.pieceInterior ⊤)
    (y : BlockSpace (fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²)) : ℝ :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  if hj : j ∈ S.family.edgeB.centres then
    (y (Sum.inl (Sum.inr (Sum.inr (Sum.inl ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩))))).fst 0
  else 0

open Classical in
def edgeBlockV (j : W.pieceInterior ⊤)
    (y : BlockSpace (fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²)) : ℝ :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  if hj : j ∈ S.family.edgeB.centres then
    (y (Sum.inl (Sum.inr (Sum.inr (Sum.inl ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩))))).snd
  else 0

def heightT (x : W.pieceInterior ⊤) : ℝ :=
  (S.boundaryOriginalMap x.val (Sum.inl S.edgeTag)).fst 0 /
    (S.boundaryOriginalMap x.val (Sum.inl S.scaleTag)).snd

def heightSet : Set (W.pieceInterior ⊤) :=
  {x | S.heightT x ≤ 4 * Δ}

def edgePieceOriginal (M₂ : Set (W.pieceInterior ⊤)) : Set (W.pieceInterior ⊤) :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  {x | x ∈ M₂ ∧ x ∈ S.heightSet ∧ ∃ i ∈ S.family.edgeB.centres,
    S.edgeBlockV i (S.boundaryOriginalMap x.val) = S.rho i ∧
      |S.edgeBlockU i (S.boundaryOriginalMap x.val)| < 4 * Δ * S.rho i}

end BoundarySupplyCore

section Components

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {w₀ εc : ℝ} (P : BoundaryCollar W g K A w₀ εc)
  (M : BoundaryCompletion W g) (Bscale : BoundaryScale W g w Λ)
  (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
    ζ Λz oM)

open Classical in
def edgeBlockU (j : W.pieceInterior ⊤)
    (y : BlockSpace (fun _ : BoundaryMap.IntTag M Bscale F ⊕ Fin P.cusp.count => ℝ²)) : ℝ :=
  letI := inducedMetricSpace M.metric
  letI := M.complete
  if hj : j ∈ F.edgeB.centres then
    (y (Sum.inl (Sum.inr (Sum.inr (Sum.inl ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩))))).fst 0
  else 0

open Classical in
def edgeBlockV (j : W.pieceInterior ⊤)
    (y : BlockSpace (fun _ : BoundaryMap.IntTag M Bscale F ⊕ Fin P.cusp.count => ℝ²)) : ℝ :=
  letI := inducedMetricSpace M.metric
  letI := M.complete
  if hj : j ∈ F.edgeB.centres then
    (y (Sum.inl (Sum.inr (Sum.inr (Sum.inl ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩))))).snd
  else 0

def heightT (x : W.pieceInterior ⊤) : ℝ :=
  (BoundaryMap.boundaryOriginalMap P M Bscale F x.val (Sum.inl BoundaryMap.edgeTag)).fst 0 /
    (BoundaryMap.boundaryOriginalMap P M Bscale F x.val (Sum.inl BoundaryMap.scaleTag)).snd

def heightSet : Set (W.pieceInterior ⊤) :=
  {x | heightT P M Bscale F x ≤ 4 * Δ}

def edgePieceOriginal (M₂ : Set (W.pieceInterior ⊤)) : Set (W.pieceInterior ⊤) :=
  letI := inducedMetricSpace M.metric
  letI := M.complete
  {x | x ∈ M₂ ∧ x ∈ heightSet P M Bscale F ∧ ∃ i ∈ F.edgeB.centres,
    edgeBlockV P M Bscale F i (BoundaryMap.boundaryOriginalMap P M Bscale F x.val) = Bscale.rho i ∧
      |edgeBlockU P M Bscale F i (BoundaryMap.boundaryOriginalMap P M Bscale F x.val)| < 4 * Δ * Bscale.rho i}

theorem edgeBlockU_V_boundaryOriginalMap (x : W.pieceInterior ⊤) (j : W.pieceInterior ⊤) :
    letI := inducedMetricSpace M.metric
    letI := M.complete
    j ∈ F.edgeB.centres →
      edgeBlockU P M Bscale F j (BoundaryMap.boundaryOriginalMap P M Bscale F x.val) =
        Bscale.rho j * (F.edgeB.coord j x * F.edgeB.cutoff j x) ∧
      edgeBlockV P M Bscale F j (BoundaryMap.boundaryOriginalMap P M Bscale F x.val) =
        Bscale.rho j * F.edgeB.cutoff j x := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  intro hj
  have hslot : ∀ t : BoundaryMap.IntTag M Bscale F,
      BoundaryMap.boundaryOriginalMap P M Bscale F x.val (Sum.inl t) = BoundaryMap.interiorMapOn M Bscale F x t := by
    intro t
    change BoundaryMap.interiorMapW M Bscale F x.val t = _
    rw [BoundaryMap.interiorMapW_val M Bscale F x]
  constructor
  · unfold edgeBlockU
    rw [dite_eq_left hj, hslot]
    change ((Bscale.rho j * F.edgeB.cutoff j x) •
      planeAxis (F.edgeB.coord j x)) 0 = _
    simp [planeAxis_apply]
    ring
  · unfold edgeBlockV
    rw [dite_eq_left hj, hslot]
    rfl

theorem heightT_eq (x : W.pieceInterior ⊤) :
    letI := inducedMetricSpace M.metric
    letI := M.complete
    (BoundaryMap.boundaryOriginalMap P M Bscale F x.val (Sum.inl BoundaryMap.scaleTag)).snd = Bscale.rho x ∧
      (BoundaryMap.boundaryOriginalMap P M Bscale F x.val (Sum.inl BoundaryMap.edgeTag)).fst 0 =
        Bscale.rho x * F.edgeBMarker x * F.edgeBHeight x := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  constructor
  · change (BoundaryMap.interiorMapW M Bscale F x.val BoundaryMap.scaleTag).snd = _
    rw [BoundaryMap.interiorMapW_val M Bscale F x]
    change Bscale.rho x * 1 = Bscale.rho x
    rw [mul_one]
  · rw [BoundaryMap.boundaryOriginalMap_edgePrime_formula P M Bscale F x]
    change ((Bscale.rho x * F.edgeBMarker x) •
      planeAxis (F.edgeBHeight x)) 0 = _
    simp [planeAxis_apply]

theorem smoothing_div_rho_lt_of_mem_heightSet (hΔ : 1 ≤ Δ) (x i : W.pieceInterior ⊤) :
    letI := inducedMetricSpace M.metric
    letI := M.complete
    i ∈ F.edgeB.centres → x ∈ heightSet P M Bscale F →
      edgeBlockV P M Bscale F i (BoundaryMap.boundaryOriginalMap P M Bscale F x.val) = Bscale.rho i →
      F.edgeB.smoothing x / Bscale.rho x < 401 / 100 * Δ := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  intro hi hxV hv
  have hΔ0 : 0 < Δ := by linarith only [hΔ]
  have hri := Bscale.rho_pos i
  have hrx := Bscale.rho_pos x
  rw [(edgeBlockU_V_boundaryOriginalMap P M Bscale F x i hi).2] at hv
  have hζ : F.edgeB.cutoff i x = 1 := by
    have h0 : Bscale.rho i * (F.edgeB.cutoff i x - 1) = 0 := by
      rw [mul_sub, mul_one, hv, sub_self]
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h hri.ne'
    · linarith only [h]
  set t := F.edgeB.smoothing x / Bscale.rho x with htdef
  by_cases ht : 3 / 10 * Δ ≤ t
  · have hxB : x ∈ ball i (100 * Δ * Bscale.rho i) := by
      by_contra hx
      have h0 := F.edgeB.cutoff_eq_zero_of_notMem_ball hΔ0 hx
      rw [hζ] at h0
      exact one_ne_zero h0
    have hform := F.edgeB.cutoff_eq_formula hi hxB
    rw [hζ] at hform
    have hcp := intervalPlateauProfile_mem_Icc (-9) (-8) 8 9
      (F.edgeB.coord i x / Δ)
    have hhp := descendingIntervalProfile_mem_Icc 8 9 (F.edgeB.smoothing x / Bscale.rho x / Δ)
    have hform' : 1 = intervalPlateauProfile (-9) (-8) 8 9 (F.edgeB.coord i x / Δ) *
        descendingIntervalProfile 8 9 (F.edgeB.smoothing x / Bscale.rho x / Δ) := hform
    have hp1 : intervalPlateauProfile (-9) (-8) 8 9
        (F.edgeB.coord i x / Δ) = 1 := by
      apply le_antisymm hcp.2
      have hm := mul_le_mul_of_nonneg_left hhp.2 hcp.1
      linarith only [hform', hm]
    have hhp1 : edgeHeightProfile (t / Δ) = 1 := by
      change descendingIntervalProfile 8 9 (F.edgeB.smoothing x / Bscale.rho x / Δ) = 1
      rw [hp1, one_mul] at hform'
      exact hform'.symm
    have h89 : 1 - cfsRamp edgeTransition 8 9 (t / Δ) = 1 := by
      rw [one_sub_cfsRamp_eq_edgeHeightProfile, hhp1]
    have h13 : cfsRamp edgeTransition (1 / 5) (3 / 10) (t / Δ) = 1 :=
      cfsRamp_eq_one (fun y hy => edgeTransition_eq_one hy) (by norm_num)
        (by rw [le_div_iff₀ hΔ0]; exact ht)
    have hsum : 1 ≤ F.edgeBSum x := by
      unfold LocalChartFamilyWithEdgeFamilyOn.edgeBSum
      have hmem : i ∈ F.edgeB.finite_centres.toFinset := (Set.Finite.mem_toFinset _).mpr hi
      have h := Finset.single_le_sum
        (f := fun j : F.edgeB.finite_centres.toFinset => F.edgeB.cutoff j x)
        (fun j _ => (F.edgeB.cutoff_mem_Icc hΔ0 j x).1)
        (Finset.mem_univ (⟨i, hmem⟩ : F.edgeB.finite_centres.toFinset))
      have hi1 : F.edgeB.cutoff (⟨i, hmem⟩ : F.edgeB.finite_centres.toFinset).1
          x = 1 := hζ
      simp only at h
      linarith only [h, hi1]
    have hramp : cfsRamp edgeTransition (1 / 2) 1 (F.edgeBSum x) = 1 :=
      cfsRamp_eq_one (fun y hy => edgeTransition_eq_one hy) (by norm_num) hsum
    have hz : F.edgeBMarker x = 1 := by
      unfold LocalChartFamilyWithEdgeFamilyOn.edgeBMarker cgpEdgeH
      change cfsRamp edgeTransition (1 / 5) (3 / 10) (t / Δ) *
          (1 - cfsRamp edgeTransition 8 9 (t / Δ)) *
        cfsRamp edgeTransition (1 / 2) 1 (F.edgeBSum x) = 1
      rw [h13, h89, hramp]
      norm_num
    obtain ⟨hs, hA⟩ := heightT_eq P M Bscale F x
    have hT : heightT P M Bscale F x ≤ 4 * Δ := hxV
    unfold heightT at hT
    rw [hs, hA, hz] at hT
    have hTt : Bscale.rho x * 1 * F.edgeBHeight x / Bscale.rho x ≤ 4 * Δ := hT
    have hht : F.edgeBHeight x = t := rfl
    rw [hht] at hTt
    refine height (ρx := Bscale.rho x) (s := Bscale.rho x) (A := Bscale.rho x * 1 * t)
      (κ := 1) (c₃ := 1 / 1000) (β := 1 / 1000) hΔ hrx hrx (by linarith only [hrx]) ?_
        (by linarith only [ht, hΔ0])
      (by norm_num) (by norm_num) (by norm_num) hTt
    have h0 : Bscale.rho x * 1 * t - Bscale.rho x * t * 1 = 0 := by ring
    rw [h0, abs_zero]
    exact mul_pos (by norm_num : (0 : ℝ) < 1 / 1000) hrx
  · push Not at ht
    linarith only [ht, hΔ0]

theorem continuous_edgeBlock
    (htransportBall : boundaryTransportBall M Bscale β Δ V b)
    (htransportZero : boundaryTransportZeroBallMetrics M F)
    (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b) (he : e ≤ 1 / 10) :
    letI := inducedMetricSpace M.metric
    letI := M.complete
    Continuous (heightT P M Bscale F) ∧ ∀ j ∈ F.edgeB.centres,
      Continuous (fun x : W.pieceInterior ⊤ =>
        edgeBlockV P M Bscale F j (BoundaryMap.boundaryOriginalMap P M Bscale F x.val)) ∧
      Continuous (fun x : W.pieceInterior ⊤ =>
        edgeBlockU P M Bscale F j (BoundaryMap.boundaryOriginalMap P M Bscale F x.val)) := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  have hFc : Continuous fun x : W.pieceInterior ⊤ => BoundaryMap.boundaryOriginalMap P M Bscale F x.val :=
    (BoundaryMap.boundaryOriginalMap_smooth P M Bscale F htransportBall htransportZero hΛ hΔ hμ hτ hΔΛ hV hβ1 hb he).continuous.comp
      continuous_subtype_val
  have hslot : ∀ t, Continuous fun x : W.pieceInterior ⊤ => BoundaryMap.boundaryOriginalMap P M Bscale F x.val t :=
    fun t => (PiLp.continuous_apply 2 _ t).comp hFc
  refine ⟨?_, fun j hj => ?_⟩
  · have h1 : Continuous fun x : W.pieceInterior ⊤ =>
        (BoundaryMap.boundaryOriginalMap P M Bscale F x.val (Sum.inl BoundaryMap.edgeTag)).fst 0 :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp
        ((WithLp.continuous_fst (p := 2) (α := ℝ²) (β := ℝ)).comp (hslot _))
    have h2 : Continuous fun x : W.pieceInterior ⊤ =>
        (BoundaryMap.boundaryOriginalMap P M Bscale F x.val (Sum.inl BoundaryMap.scaleTag)).snd :=
      (WithLp.continuous_snd (p := 2) (α := ℝ²) (β := ℝ)).comp (hslot _)
    exact h1.div h2 fun x => by
      rw [(heightT_eq P M Bscale F x).1]
      exact (Bscale.rho_pos x).ne'
  let tj : BoundaryMap.IntTag M Bscale F ⊕ Fin P.cusp.count :=
    Sum.inl (Sum.inr (Sum.inr (Sum.inl ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩)))
  have hV' : (fun x : W.pieceInterior ⊤ => edgeBlockV P M Bscale F j (BoundaryMap.boundaryOriginalMap P M Bscale F x.val)) =
      fun x => (BoundaryMap.boundaryOriginalMap P M Bscale F x.val tj).snd := by
    funext x
    unfold edgeBlockV
    rw [dite_eq_left hj]
  have hU' : (fun x : W.pieceInterior ⊤ => edgeBlockU P M Bscale F j (BoundaryMap.boundaryOriginalMap P M Bscale F x.val)) =
      fun x => (BoundaryMap.boundaryOriginalMap P M Bscale F x.val tj).fst 0 := by
    funext x
    unfold edgeBlockU
    rw [dite_eq_left hj]
  refine ⟨?_, ?_⟩
  · rw [hV']
    exact (WithLp.continuous_snd (p := 2) (α := ℝ²) (β := ℝ)).comp (hslot tj)
  · rw [hU']
    exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp
      ((WithLp.continuous_fst (p := 2) (α := ℝ²) (β := ℝ)).comp (hslot tj))

end Components

theorem isClosed_edgePiece_original {Δ : ℝ} (hΔ : 2 ≤ Δ) :
    ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ ∃ η : ℝ, 0 < η ∧
    ∀ {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
      {Λ w σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
      {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
      {g : SmoothRiemannianMetric W.model W.Carrier} {n : ℕ}
      {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
      {w₀ εc : ℝ} (P : BoundaryCollar W g K A w₀ εc)
      (M : BoundaryCompletion W g) (Bscale : BoundaryScale W g w Λ)
      (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz oM),
      boundaryTransportBall M Bscale β Δ V b → boundaryTransportZeroBallMetrics M F →
      boundaryScaleIndexLower g Bscale.rho n →
      0 ≤ Λ → μ ≤ 1 / 10 ^ 8 → τ ≤ 1 / 10 ^ 8 → σc ≤ 1 / 1000 → 1140 * Δ ≤ 35 * (n : ℝ) →
      1000 * Δ ≤ T → 0 ≤ σs → σs ≤ 1 / 100 → 0 < b → b < 1 / 1000000 → s < 1 / 1000000 →
      β 2 < 1 / 1000000 → 0 ≤ V → 0 < β 1 → e ≤ 1 / 10 →
      σ⁻¹ ≤ Lmax → b ≤ η → 3 * b ≤ σ → b * (2 * (20 * Δ + 1)) ≤ 1 →
      1000000 * Δ * Λ < 1 / 100000 → μ * Δ < 1 / 10000 →
      letI := inducedMetricSpace M.metric
      letI := M.complete
      ∀ M₂ : Set (W.pieceInterior ⊤), IsClosed M₂ →
        (∀ q ∈ M₂, ENNReal.ofReal 35 ≤ distanceToBoundary W g q ∧
          (letI := F.instMetricN; letI := F.instChartedN
            letI := F.instMetricC
            ∀ z (hz : z ∈ F.zero.centres),
              38 / 100 * (F.zero.zero z hz).radius ≤ dist q z) ∧
          (∀ k (hk : k ∈ F.slim.centres), dist q k < 9 * Δ * Bscale.rho k →
            10 * Δ ≤ |(F.slim.centre k hk).coord q|)) →
        IsClosed (edgePieceOriginal P M Bscale F M₂) ∧
          (IsCompact M₂ → IsCompact (edgePieceOriginal P M Bscale F M₂)) := by
  obtain ⟨σ, hσ, hσ1, η, hη, hK⟩ := BoundaryLocalChartFamilyWithZeroSublevelTypes.isClosed_edgePiece hΔ
  refine ⟨σ, hσ, hσ1, η, hη, ?_⟩
  intro K A β Λ w σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz W _ g n oM w₀ εc P M Bscale F
    htransportBall htransportZero hscaleIndex hΛ hμ hτ hσc hn hT hσs hσs1 hb0 hb hs hβ2 hV hβ1 he hσL hbη h3b hbH hLΛ hμΔ
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  intro M₂ hM hM₂
  have hΔ0 : 0 < Δ := lt_of_lt_of_le (by norm_num) hΔ
  have hΔΛ : 100 * Δ * Λ ≤ 1 / 100 := by linarith only [hLΛ]
  obtain ⟨hTc, hc⟩ :=
    continuous_edgeBlock P M Bscale F htransportBall htransportZero hΛ hΔ0 (le_trans hμ (by norm_num))
      (le_trans hτ (by norm_num)) hΔΛ hV hβ1 hb0 he
  have hVc : IsClosed (heightSet P M Bscale F) := isClosed_le hTc continuous_const
  have hblock := fun x j hj => edgeBlockU_V_boundaryOriginalMap P M Bscale F x j hj
  have hERRu : ∀ j ∈ F.edgeB.centres, ∀ x,
      |edgeBlockU P M Bscale F j (BoundaryMap.boundaryOriginalMap P M Bscale F x.val) -
        Bscale.rho j * (F.edgeB.coord j x * F.edgeB.cutoff j x)| <
        (1 / 1000 : ℝ) * Bscale.rho x := by
    intro j hj x
    rw [(hblock x j hj).1, sub_self, abs_zero]
    exact mul_pos (by norm_num) (Bscale.rho_pos x)
  have hERRv : ∀ j ∈ F.edgeB.centres, ∀ x,
      |edgeBlockV P M Bscale F j (BoundaryMap.boundaryOriginalMap P M Bscale F x.val) -
        Bscale.rho j * F.edgeB.cutoff j x| < (1 / 1000 : ℝ) * Bscale.rho x := by
    intro j hj x
    rw [(hblock x j hj).2, sub_self, abs_zero]
    exact mul_pos (by norm_num) (Bscale.rho_pos x)
  have hFM : ∀ j ∈ F.edgeB.centres, ∀ x, dist x j < 100 * Δ * Bscale.rho j →
      |F.edgeB.coord j x| < 6 * Δ →
      F.edgeB.smoothing x / Bscale.rho x < 6 * Δ →
      edgeBlockV P M Bscale F j (BoundaryMap.boundaryOriginalMap P M Bscale F x.val) = Bscale.rho j := by
    intro j hj x hx hη ht
    rw [(hblock x j hj).2,
      F.edgeB.cutoff_eq_one_of_le hΔ0 hj (mem_ball.mpr hx)
        (le_of_lt (lt_trans hη (by linarith only [hΔ0])))
        (le_of_lt (lt_trans ht (by linarith only [hΔ0]))), mul_one]
  have hAM0 : ∀ j ∈ F.edgeB.centres, ∀ x, F.edgeB.cutoff j x = 0 →
      |edgeBlockV P M Bscale F j (BoundaryMap.boundaryOriginalMap P M Bscale F x.val)| ≤ Bscale.rho j / 32 := by
    intro j hj x h0
    rw [(hblock x j hj).2, h0, mul_zero, abs_zero]
    exact div_nonneg (le_of_lt (Bscale.rho_pos j)) (by norm_num)
  have hEZ : ∀ x ∈ heightSet P M Bscale F, ∀ i ∈ F.edgeB.centres,
      edgeBlockV P M Bscale F i (BoundaryMap.boundaryOriginalMap P M Bscale F x.val) = Bscale.rho i →
      |edgeBlockU P M Bscale F i (BoundaryMap.boundaryOriginalMap P M Bscale F x.val)| ≤ 4 * Δ * Bscale.rho i →
      F.edgeB.smoothing x / Bscale.rho x < 401 / 100 * Δ := by
    intro x hxV i hi hvi _
    exact smoothing_div_rho_lt_of_mem_heightSet P M Bscale F (le_trans (by norm_num) hΔ) x i hi hxV hvi
  have hEntry : ∀ x ∈ M₂, x ∈ heightSet P M Bscale F →
      (∃ j ∈ F.edgeB.centres,
        edgeBlockV P M Bscale F j (BoundaryMap.boundaryOriginalMap P M Bscale F x.val) = Bscale.rho j ∧
        |edgeBlockU P M Bscale F j (BoundaryMap.boundaryOriginalMap P M Bscale F x.val)| < 3 * Δ * Bscale.rho j) →
      x ∈ edgePieceOriginal P M Bscale F M₂ := by
    intro x hx hxV ⟨j, hj, hvj, huj⟩
    exact ⟨hx, hxV, j, hj, hvj,
      lt_trans huj (mul_lt_mul_of_pos_right (by linarith only [hΔ0]) (Bscale.rho_pos j))⟩
  have hres := hK W g M.metric M.inner_le Bscale.rho Bscale.rho_pos
    hscaleIndex (c₃ := 1 / 1000) hΛ hμ hτ hσc hn hT hσs hσs1 hb hs hβ2 (by norm_num)
    hσL hbη h3b hbH hLΛ hμΔ oM F (fun x => BoundaryMap.boundaryOriginalMap P M Bscale F x.val) id
    (edgeBlockU P M Bscale F) (edgeBlockV P M Bscale F) hERRu hERRv hFM hAM0
    M₂ (heightSet P M Bscale F) (edgePieceOriginal P M Bscale F M₂) hM hVc
    (fun j hj => ((hc j hj).1).continuousOn) (fun j hj => ((hc j hj).2).continuousOn) hM₂
    hEZ (fun x hx => hx) hEntry
  exact ⟨hres.2.1, hres.2.2⟩

namespace BoundarySupplyCore

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    W g δn n B oM)

theorem edgeBlockU_eq_component :
    S.edgeBlockU = Collapse.edgeBlockU S.boundaryCollar.toBoundaryCollar S.boundaryCompletion
      S.scale S.charts :=
  rfl

theorem edgeBlockV_eq_component :
    S.edgeBlockV = Collapse.edgeBlockV S.boundaryCollar.toBoundaryCollar S.boundaryCompletion
      S.scale S.charts :=
  rfl

theorem heightT_eq_component :
    S.heightT = Collapse.heightT S.boundaryCollar.toBoundaryCollar S.boundaryCompletion S.scale
      S.charts := by
  funext x
  unfold BoundarySupplyCore.heightT Collapse.heightT
  rw [S.boundaryOriginalMap_eq_component]

theorem heightSet_eq_component :
    S.heightSet = Collapse.heightSet S.boundaryCollar.toBoundaryCollar S.boundaryCompletion S.scale
      S.charts := by
  unfold BoundarySupplyCore.heightSet Collapse.heightSet
  rw [S.heightT_eq_component]

theorem edgePieceOriginal_eq_component :
    S.edgePieceOriginal = Collapse.edgePieceOriginal S.boundaryCollar.toBoundaryCollar
      S.boundaryCompletion S.scale S.charts := by
  funext M₂
  unfold BoundarySupplyCore.edgePieceOriginal Collapse.edgePieceOriginal
  rw [S.heightSet_eq_component, S.edgeBlockU_eq_component, S.edgeBlockV_eq_component,
    S.boundaryOriginalMap_eq_component]

theorem edgeBlockU_V_boundaryOriginalMap (x : W.pieceInterior ⊤) (j : W.pieceInterior ⊤) :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    j ∈ S.family.edgeB.centres →
      S.edgeBlockU j (S.boundaryOriginalMap x.val) =
        S.rho j * (S.family.edgeB.coord j x * S.family.edgeB.cutoff j x) ∧
      S.edgeBlockV j (S.boundaryOriginalMap x.val) =
        S.rho j * S.family.edgeB.cutoff j x := by
  rw [S.edgeBlockU_eq_component, S.edgeBlockV_eq_component, S.boundaryOriginalMap_eq_component]
  exact Collapse.edgeBlockU_V_boundaryOriginalMap S.boundaryCollar.toBoundaryCollar
    S.boundaryCompletion S.scale S.charts x j

theorem heightT_eq (x : W.pieceInterior ⊤) :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    (S.boundaryOriginalMap x.val (Sum.inl S.scaleTag)).snd = S.rho x ∧
      (S.boundaryOriginalMap x.val (Sum.inl S.edgeTag)).fst 0 =
        S.rho x * S.family.edgeBMarker x * S.family.edgeBHeight x := by
  rw [S.boundaryOriginalMap_eq_component]
  exact Collapse.heightT_eq S.boundaryCollar.toBoundaryCollar S.boundaryCompletion S.scale
    S.charts x

theorem smoothing_div_rho_lt_of_mem_heightSet (hΔ : 1 ≤ Δ) (x i : W.pieceInterior ⊤) :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    i ∈ S.family.edgeB.centres → x ∈ S.heightSet →
      S.edgeBlockV i (S.boundaryOriginalMap x.val) = S.rho i →
      S.family.edgeB.smoothing x / S.rho x < 401 / 100 * Δ := by
  rw [S.heightSet_eq_component, S.edgeBlockV_eq_component, S.boundaryOriginalMap_eq_component]
  exact Collapse.smoothing_div_rho_lt_of_mem_heightSet S.boundaryCollar.toBoundaryCollar
    S.boundaryCompletion S.scale S.charts hΔ x i

theorem continuous_edgeBlock (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b) (he : e ≤ 1 / 10) :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    Continuous S.heightT ∧ ∀ j ∈ S.family.edgeB.centres,
      Continuous (fun x : W.pieceInterior ⊤ =>
        S.edgeBlockV j (S.boundaryOriginalMap x.val)) ∧
      Continuous (fun x : W.pieceInterior ⊤ =>
        S.edgeBlockU j (S.boundaryOriginalMap x.val)) := by
  rw [S.heightT_eq_component, S.edgeBlockU_eq_component, S.edgeBlockV_eq_component,
    S.boundaryOriginalMap_eq_component]
  exact Collapse.continuous_edgeBlock S.boundaryCollar.toBoundaryCollar S.boundaryCompletion
    S.scale S.charts S.transportBall S.transportZeroBallMetrics hΛ hΔ hμ hτ hΔΛ hV hβ1 hb he

end BoundarySupplyCore

theorem BoundarySupplyCore.isClosed_edgePiece_original {Δ : ℝ} (hΔ : 2 ≤ Δ) :
    ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ ∃ η : ℝ, 0 < η ∧
    ∀ {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
      {βd εN Λ w σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
      {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
      {g : SmoothRiemannianMetric W.model W.Carrier} {δn : ℝ} {n : ℕ}
      {B : NearlyCuspidalBoundary W g K δn}
      {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
      (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz W g δn n B oM),
      0 ≤ Λ → μ ≤ 1 / 10 ^ 8 → τ ≤ 1 / 10 ^ 8 → σc ≤ 1 / 1000 → 1140 * Δ ≤ 35 * (n : ℝ) →
      1000 * Δ ≤ T → 0 ≤ σs → σs ≤ 1 / 100 → 0 < b → b < 1 / 1000000 → s < 1 / 1000000 →
      β 2 < 1 / 1000000 → 0 ≤ V → 0 < β 1 → e ≤ 1 / 10 →
      σ⁻¹ ≤ Lmax → b ≤ η → 3 * b ≤ σ → b * (2 * (20 * Δ + 1)) ≤ 1 →
      1000000 * Δ * Λ < 1 / 100000 → μ * Δ < 1 / 10000 →
      letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      ∀ M₂ : Set (W.pieceInterior ⊤), IsClosed M₂ →
        (∀ q ∈ M₂, ENNReal.ofReal 35 ≤ distanceToBoundary W g q ∧
          (letI := S.family.instMetricN; letI := S.family.instChartedN
            letI := S.family.instMetricC
            ∀ z (hz : z ∈ S.family.zero.centres),
              38 / 100 * (S.family.zero.zero z hz).radius ≤ dist q z) ∧
          (∀ k (hk : k ∈ S.family.slim.centres), dist q k < 9 * Δ * S.rho k →
            10 * Δ ≤ |(S.family.slim.centre k hk).coord q|)) →
        IsClosed (S.edgePieceOriginal M₂) ∧
          (IsCompact M₂ → IsCompact (S.edgePieceOriginal M₂)) := by
  obtain ⟨σ, hσ, hσ1, η, hη, hK⟩ := Collapse.isClosed_edgePiece_original hΔ
  refine ⟨σ, hσ, hσ1, η, hη, ?_⟩
  intro K A β βd εN Λ w σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz W _ g δn n B oM S
    hΛ hμ hτ hσc hn hT hσs hσs1 hb0 hb hs hβ2 hV hβ1 he hσL hbη h3b hbH hLΛ hμΔ
  rw [S.edgePieceOriginal_eq_component]
  exact hK S.boundaryCollar.toBoundaryCollar S.boundaryCompletion S.scale S.charts
    S.transportBall S.transportZeroBallMetrics S.scaleIndexLower hΛ hμ hτ hσc hn hT hσs hσs1 hb0
    hb hs hβ2 hV hβ1 he hσL hbη h3b hbH hLΛ hμΔ

end DifferentialGeometry.Geometry.Collapse
