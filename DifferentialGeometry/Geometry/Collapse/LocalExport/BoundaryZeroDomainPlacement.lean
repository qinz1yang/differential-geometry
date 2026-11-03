module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroDomainBindingMap

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

section Generic

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {gX : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf gX a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {ΛX : ℝ} {βX : ℕ → ℝ} {ΔX σsX : ℝ} {KX : ℕ}
  {σcX μX bX sX b'X s'X εX γcX βcX : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δX εrX eX TX VX : ℝ}
  {LmaxX τX γX vsX : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

theorem zspDomain_subset_ball
    (L : LocalChartFamilyWithEdgeFamilyOn X gX hmetric ρ hρ ΛX βX ΔX σsX KX σcX μX bX sX b'X s'X εX γcX βcX LmaxX τX
      γX δX εrX eX TX VX vsX U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X gX ρ hρ βX N C o δX εrX eX TX VX U₁ U₂)
    (k : Z.finite_centres.toFinset) (f : X → BlockSpace (fun _ : BlockTag L Z => ℝ²))
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1 / 1000)
    (hZE : ∀ p, ‖f p (.inr (.inr (.inr (.inl k)))) -
        globalBlockMap L Z p (.inr (.inr (.inr (.inl k))))‖ <
      δ₀ * (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius) :
    zeroDomain L Z k f ⊆ ball (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center
      ((402 / 1000 + eX) * (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius) := by
  have hR := (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos
  obtain ⟨-, hcl, -⟩ := radial_facts Z k
  have he0 : 0 < eX := lt_of_le_of_lt (abs_nonneg _) (hcl (Z.zero k.1
    ((Set.Finite.mem_toFinset _).mp k.2)).center)
  have hrad := zeroModel_radial_bounds L Z k f hδ₀ hZE
  have h45 : (4 / 10 : ℝ) = 2 / 5 := by norm_num
  rintro z (hz | ⟨hv, hu⟩)
  · refine _root_.Metric.ball_subset_ball ?_ hz
    nlinarith
  · have hη := (hrad z hv).2.1 (by rw [h45]; exact hu)
    have hd := abs_lt.mp (hcl z)
    rw [mem_ball]
    have h3 : ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)⁻¹ *
        dist z (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center < 402 / 1000 + eX := by
      linarith
    rw [inv_mul_lt_iff₀ hR] at h3
    linarith

theorem closedBall_subset_interior_zspDomain
    (L : LocalChartFamilyWithEdgeFamilyOn X gX hmetric ρ hρ ΛX βX ΔX σsX KX σcX μX bX sX b'X s'X εX γcX βcX LmaxX τX
      γX δX εrX eX TX VX vsX U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X gX ρ hρ βX N C o δX εrX eX TX VX U₁ U₂)
    (k : Z.finite_centres.toFinset) (f : X → BlockSpace (fun _ : BlockTag L Z => ℝ²))
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1 / 1000)
    (hZE : ∀ p, ‖f p (.inr (.inr (.inr (.inl k)))) -
        globalBlockMap L Z p (.inr (.inr (.inr (.inl k))))‖ <
      δ₀ * (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius) :
    closedBall (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center
        ((381 / 1000 - eX) * (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius) ⊆
      interior (zeroDomain L Z k f) := by
  have hR := (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos
  obtain ⟨hηc, hcl, -⟩ := radial_facts Z k
  have hann := zeroModel_annulus_bounds L Z k f hδ₀ hZE
  have h45 : (4 / 10 : ℝ) = 2 / 5 := by norm_num
  have hUo : IsOpen (ball (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center
      (35 / 100 * (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius) ∪
      {z | 3 / 10 < (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z ∧
        (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z < 381 / 1000}) :=
    isOpen_ball.union ((isOpen_lt continuous_const hηc).inter (isOpen_lt hηc continuous_const))
  refine Subset.trans ?_ (interior_maximal ?_ hUo)
  · intro z hz
    rw [mem_closedBall] at hz
    by_cases hb : dist z (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center <
        35 / 100 * (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius
    · exact Or.inl hb
    · push Not at hb
      have hd := abs_lt.mp (hcl z)
      have h1 : 35 / 100 ≤ ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)⁻¹ *
          dist z (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center := by
        rw [le_inv_mul_iff₀ hR]
        linarith
      have h2 : ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)⁻¹ *
          dist z (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center ≤ 381 / 1000 - eX := by
        rw [inv_mul_le_iff₀ hR]
        linarith
      exact Or.inr ⟨by linarith, by linarith⟩
  · rintro z (hz | ⟨h1, h2⟩)
    · exact Or.inl hz
    · obtain ⟨-, hv, hu⟩ := hann z h1.le h2
      rw [h45] at hu
      exact Or.inr ⟨by linarith, hu.le⟩

theorem isClosed_zspDomain
    (L : LocalChartFamilyWithEdgeFamilyOn X gX hmetric ρ hρ ΛX βX ΔX σsX KX σcX μX bX sX b'X s'X εX γcX βcX LmaxX τX
      γX δX εrX eX TX VX vsX U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X gX ρ hρ βX N C o δX εrX eX TX VX U₁ U₂)
    (k : Z.finite_centres.toFinset) (f : X → BlockSpace (fun _ : BlockTag L Z => ℝ²))
    (hf : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, BlockSpace (fun _ : BlockTag L Z => ℝ²)) ∞ f)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1 / 1000)
    (hZE : ∀ p, ‖f p (.inr (.inr (.inr (.inl k)))) -
        globalBlockMap L Z p (.inr (.inr (.inr (.inl k))))‖ <
      δ₀ * (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius) (he : eX < 1 / 40) :
    IsClosed (zeroDomain L Z k f) := by
  obtain ⟨hsub, -⟩ := zeroDomain_eq_sublevel_and_face L Z k f hδ₀ hZE he
  rw [← hsub]
  exact isClosed_le ((contMDiff_referenceLevel Z k).add
    (contMDiff_correction L Z k f hf)).continuous continuous_const

end Generic

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g
    δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (_root_.DifferentialGeometry.Geometry.Collapse.actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}

namespace BoundaryStageChain

variable (C : BoundaryStageChain DP.toBoundaryAugmentedData Kj Ξ Sg eg c cw bcut bder κ)

include C in
theorem delta_zero_lt (hΔ : 1 ≤ Δ) (hT : 1600 * (1000000 * Δ) ≤ T) :
    200 * c 2 / T < 1 / 1000 := by
  have hT0 : 0 < T := by nlinarith only [hT, hΔ]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hc2, -⟩ := C.numbers
  have hc20 : 0 ≤ c 2 := (C.c_pos_mono.1.le.trans C.c_pos_mono.2.1).trans
    C.c_pos_mono.2.2
  rw [div_lt_iff₀ hT0]
  nlinarith only [hc2, hc20, hT, hΔ]

theorem actualZeroDomain_subset_ball (hΔ : 1 ≤ Δ) (hT : 1600 * (1000000 * Δ) ≤ T)
    (he : e < 1 / 40) (k : S.ZeroIdx) :
    C.actualZeroDomain k ⊆ riemannianBallOf g k.1.val (S.zeroRadius k) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ := S.family.instMetricN
  let _ := S.family.instChartedN
  let _ := S.family.instMetricC
  have hT1 : 1 ≤ T := by nlinarith only [hT, hΔ]
  have hT0 : 0 < T := by linarith only [hT1]
  have hR := (S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos
  have hc : (S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center = k.1 :=
    S.family.zero.zero_center k.1 _
  rw [C.actualZeroDomain_eq_image hT1 he k]
  rintro _ ⟨x, hx, rfl⟩
  have hsub := by
    with_reducible
      exact zspDomain_subset_ball S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero k C.zeroBindMap
        (C.delta_zero_lt hΔ hT) (C.zeroBind hT0 he k)
  have hb := hsub hx
  rw [hc, mem_ball] at hb
  have hlt : dist x k.1 < S.zeroRadius k := by
    change dist x k.1 < (S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius
    nlinarith
  have h1 := riemannianEDistOf_val_le_completion W g S.completion.metric
    S.completion.inner_le k.1 x
  rw [inducedMetricSpace_hmetric S.completion.metric, dist_comm] at h1
  exact lt_of_le_of_lt h1 ((ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt dist_nonneg hlt)).mpr hlt)

theorem actualZeroDomain_cover (hΔ : 1 ≤ Δ) (hT : 1600 * (1000000 * Δ) ≤ T)
    (he : e ≤ 1 / 1000) (k : S.ZeroIdx) (q : W.pieceInterior ⊤)
    (hq : (letI := inducedMetricSpace S.completion.metric; dist q k.1) <
      38 / 100 * S.zeroRadius k) :
    q.val ∈ interior (C.actualZeroDomain k) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ := S.family.instMetricN
  let _ := S.family.instChartedN
  let _ := S.family.instMetricC
  have he40 : e < 1 / 40 := by linarith only [he]
  have hT1 : 1 ≤ T := by nlinarith only [hT, hΔ]
  have hT0 : 0 < T := by linarith only [hT1]
  have hR := (S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos
  have hc : (S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center = k.1 :=
    S.family.zero.zero_center k.1 _
  have hin := by
    with_reducible
      exact closedBall_subset_interior_zspDomain S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero k
        C.zeroBindMap (C.delta_zero_lt hΔ hT) (C.zeroBind hT0 he40 k)
  rw [hc] at hin
  have hqin : q ∈ interior (zeroDomain S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero k
      C.zeroBindMap) := by
    refine hin (mem_closedBall.mpr ?_)
    have h38 : (38 / 100 : ℝ) * S.zeroRadius k ≤ (381 / 1000 - e) *
        (S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius := by
      change (38 / 100 : ℝ) * (S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius
        ≤ _
      nlinarith
    exact (le_of_lt hq).trans h38
  rw [C.actualZeroDomain_eq_image hT1 he40 k]
  have hopen : IsOpenMap (Subtype.val : W.pieceInterior ⊤ → W.Carrier) :=
    (W.pieceInterior ⊤).isOpen.isOpenMap_subtype_val
  exact hopen.image_interior_subset _ ⟨q, hqin, rfl⟩

theorem isCompact_actualZeroDomain (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hμ : μ ≤ 1 / 100)
    (hτ : τ ≤ 1 / 100) (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b)
    (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T) (k : S.ZeroIdx) :
    IsCompact (C.actualZeroDomain k) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ := S.family.instMetricN
  let _ := S.family.instChartedN
  let _ := S.family.instMetricC
  have hP : ProperSpace (W.pieceInterior ⊤) :=
    inducedMetricSpace_properSpace_of_riemannianMetricComplete
      ((riemannianMetricComplete_iff_completeSpace
        (inducedMetricSpace_hmetric S.completion.metric)).mpr S.completion.complete)
  have hT1 : 1 ≤ T := by nlinarith only [hT, hΔ]
  have hT0 : 0 < T := by linarith only [hT1]
  have hΔ0 : 0 < Δ := by linarith only [hΔ]
  have he10 : e ≤ 1 / 10 := by linarith only [he]
  have hcl := by
    with_reducible
      exact isClosed_zspDomain S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero k C.zeroBindMap
        (C.contMDiff_zeroBindMap hΛ hΔ0 hμ hτ hΔΛ hV hβ1 hb he10)
        (C.delta_zero_lt hΔ hT) (C.zeroBind hT0 he k) he
  have hsub := by
    with_reducible
      exact zspDomain_subset_ball S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero k
        C.zeroBindMap (C.delta_zero_lt hΔ hT) (C.zeroBind hT0 he k)
  have hK : IsCompact (zeroDomain S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero k
      C.zeroBindMap) :=
    (isCompact_closedBall _ _).of_isClosed_subset hcl (hsub.trans ball_subset_closedBall)
  rw [C.actualZeroDomain_eq_image hT1 he k]
  exact hK.image continuous_subtype_val

theorem actualZeroDomain_pairwise_disjoint (hΔ : 1 ≤ Δ) (hT : 1600 * (1000000 * Δ) ≤ T)
    (he : e < 1 / 40) : Pairwise (Disjoint on C.actualZeroDomain) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ := S.family.instMetricN
  let _ := S.family.instChartedN
  let _ := S.family.instMetricC
  have hT1 : 1 ≤ T := by nlinarith only [hT, hΔ]
  have hT0 : 0 < T := by linarith only [hT1]
  have hsub : ∀ k : S.ZeroIdx, C.actualZeroDomain k ⊆ Subtype.val ''
      ball k.1 (S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius := by
    intro k
    have hR := (S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos
    have hc : (S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center = k.1 :=
      S.family.zero.zero_center k.1 _
    with_reducible_and_instances rw [C.actualZeroDomain_eq_image hT1 he k]
    refine image_mono fun x hx => ?_
    have hsub := by
      with_reducible_and_instances
        exact zspDomain_subset_ball S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero k
          C.zeroBindMap (C.delta_zero_lt hΔ hT) (C.zeroBind hT0 he k)
    have hb := hsub hx
    rw [hc, mem_ball] at hb
    rw [mem_ball]
    nlinarith
  intro i j hij
  have hne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
  have hd := by
    with_reducible_and_instances
      exact S.family.zero.disjoint i.1 ((Set.Finite.mem_toFinset _).mp i.2) j.1
        ((Set.Finite.mem_toFinset _).mp j.2) hne
  refine Disjoint.mono (hsub i) (hsub j) ?_
  rw [disjoint_image_iff Subtype.val_injective]
  exact hd

end BoundaryStageChain

end DifferentialGeometry.Geometry.Collapse
