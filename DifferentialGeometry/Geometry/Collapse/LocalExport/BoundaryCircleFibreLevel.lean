module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesCoreData
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCircleLevelCoordinates
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortConstantComparison
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryStageLocalSheet
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryWholeFibreConnected
public import DifferentialGeometry.Geometry.Comparison.AdaptedStabilityRiemannian
public import DifferentialGeometry.Geometry.Collapse.Fibration.CircleGramExternal
public import DifferentialGeometry.Geometry.Collapse.Fibration.OriginalSlabs
public import DifferentialGeometry.Topology.Connected.LocallyConstant
public import DifferentialGeometry.Topology.ProperMap.Embedding

@[expose] public section

section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Analysis
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open scoped ENNReal

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section Generic

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}
  {vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

theorem isCompact_circleSlab_of_localCover
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      U₁ U₂ Ue₁ Ue₂) {j : X} (hj : j ∈ L.circle.centres) {a : ℝ} (ha : a < 100) :
    IsCompact {p | p ∈ ball j (200 * ρ j) ∧ ‖circleCoord L j hj p‖ ≤ a} := by
  have hr := hρ j
  have hball200 : @ball X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hr)).toPseudoMetricSpace j (200) =
      @ball X mX.toPseudoMetricSpace j ((200) * ρ j) := by
    have h := MetricSpace.rescale_ball (m := mX) (ρ j)⁻¹ (inv_pos.mpr hr) j ((200) * ρ j)
    have hrad : (ρ j)⁻¹ * ((200) * ρ j) = (200) := by field_simp
    simpa [hrad] using h
  have hc0 := L.circle.chart_center j hj
  let c := L.circle.chart j hj
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr hr)
  have hc : c.center = j := hc0
  have h1 := c.isCompact_closedSlab ha
  rw [hc] at h1
  convert h1 using 1
  ext x
  exact and_congr_left' (Set.ext_iff.mp hball200 x).symm

theorem isConnected_circleLevel_of_localCover
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      U₁ U₂ Ue₁ Ue₂) {j : X} (hj : j ∈ L.circle.centres) {a : ℝ²} (ha : ‖a‖ < 100) :
    IsConnected {p | p ∈ ball j (200 * ρ j) ∧ circleCoord L j hj p = a} := by
  have hr := hρ j
  have hball200 : @ball X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hr)).toPseudoMetricSpace j (200) =
      @ball X mX.toPseudoMetricSpace j ((200) * ρ j) := by
    have h := MetricSpace.rescale_ball (m := mX) (ρ j)⁻¹ (inv_pos.mpr hr) j ((200) * ρ j)
    have hrad : (ρ j)⁻¹ * ((200) * ρ j) = (200) := by field_simp
    simpa [hrad] using h
  have hc0 := L.circle.chart_center j hj
  let c := L.circle.chart j hj
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr hr)
  have hc : c.center = j := hc0
  have hz : a ∈ normedBallOpens (F := ℝ²) 100 := mem_normedBallOpens_iff.mpr ha
  have hf := (c.fibres ⟨a, hz⟩).2
  have him := hf.image Subtype.val continuous_subtype_val.continuousOn
  convert him using 1
  ext x
  constructor
  · rintro ⟨hx, hxa⟩
    have hxR : x ∈ @ball X mR.toPseudoMetricSpace c.center 200 := by
      rw [hc]
      exact (Set.ext_iff.mp hball200 x).mpr hx
    have hxa' : c.coord x = a := hxa
    refine ⟨⟨x, hxR, ?_⟩, ?_, rfl⟩
    · change c.coord x ∈ ball (0 : ℝ²) 100
      rw [hxa', mem_ball_zero_iff]
      exact ha
    · exact Subtype.ext hxa'
  · intro hx
    obtain ⟨y, hy, hyx⟩ := hx
    have hy' : c.coord x = a := by
      rw [← hyx]
      exact congrArg Subtype.val hy
    have hxR' : x ∈ @ball X mR.toPseudoMetricSpace c.center 200 := hyx ▸ y.2.1
    rw [hc] at hxR'
    exact ⟨(Set.ext_iff.mp hball200 x).mp hxR', hy'⟩

theorem circle_gram_right_inverse
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      U₁ U₂ Ue₁ Ue₂) (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10) {j : X}
    (hj : j ∈ L.circle.centres) {x : X} (hx : x ∈ ball j (200 * ρ j)) :
    ∃ R : ℝ² →L[ℝ] E3,
      (show E3 →L[ℝ] ℝ² from mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) (circleCoord L j hj) x).comp R =
        ContinuousLinearMap.id ℝ ℝ² ∧
      ∀ w, (ρ j)⁻¹ * Real.sqrt (g.inner x (R w) (R w)) ≤ 2 * ‖w‖ := by
  have hrj := hρ j
  have hγ0 := circle_adaptation_error_nonneg L hj
  have hβ0 : 0 ≤ β 2 := by
    let Aj := L.circleAdapted j hj
    let _ := Aj.instY
    exact (@KleinerLottApprox.error_pos X _ (mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))) _ _ _ _
      Aj.split).le
  let _ := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr hrj)
  have hnorm : ∀ w : TangentSpace 𝓘(ℝ, E3) x, ‖w‖ = Real.sqrt ((ρ j)⁻¹ ^ 2 * g.inner x w w) :=
    fun w => norm_tangent_radialScaled g hrj x w
  have hηd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) (circleCoord L j hj) x :=
    ((circleCoord_contMDiffOn L hj).contMDiffAt
      (isOpen_ball.mem_nhds hx)).mdifferentiableAt (by simp)
  have hphys := (coord_sub_split_lt_and_lipschitz L hγ0 hj).2
  have hup : ∀ w : TangentSpace 𝓘(ℝ, E3) x, ‖w‖ = 1 →
      ‖mvfderiv 𝓘(ℝ, E3) (circleCoord L j hj) x w‖ ≤ 1 + γ := by
    intro w hw
    have h := DifferentialGeometry.Geometry.Comparison.norm_mvfderiv_le_of_lipschitzOn_riemannianEDistOf
      g hmetric isOpen_ball hx hηd
      (L := (1 + γ) / ρ j) (by positivity) hphys w
    have hs : Real.sqrt ((ρ j)⁻¹ ^ 2 * g.inner x w w) =
        (ρ j)⁻¹ * Real.sqrt (g.inner x w w) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.mpr hrj).le]
    have h1 : (ρ j)⁻¹ * Real.sqrt (g.inner x w w) = 1 := by rw [← hs, ← hnorm, hw]
    calc ‖mvfderiv 𝓘(ℝ, E3) (circleCoord L j hj) x w‖
        ≤ (1 + γ) / ρ j * Real.sqrt (g.inner x w w) := h
      _ = (1 + γ) * ((ρ j)⁻¹ * Real.sqrt (g.inner x w w)) := by ring
      _ = 1 + γ := by rw [h1, mul_one]
  have hlow : ∀ ξ : ℝ², ‖ξ‖ = 1 → ∃ w : TangentSpace 𝓘(ℝ, E3) x, ‖w‖ = 1 ∧
      1 - (γ + β 2) < inner ℝ (mvfderiv 𝓘(ℝ, E3) (circleCoord L j hj) x w) ξ := by
    intro ξ hξ
    obtain ⟨w, hw1, hw2⟩ := circleAdapted_gram_lower_local L hβ hj hx ξ hξ
    refine ⟨w, by rw [hnorm, hw1, Real.sqrt_one], ?_⟩
    have hcs : inner ℝ (mvfderiv 𝓘(ℝ, E3) (circleCoord L j hj) x w - ξ) ξ ≥
        -‖mvfderiv 𝓘(ℝ, E3) (circleCoord L j hj) x w - ξ‖ := by
      have h := real_inner_le_norm (-(mvfderiv 𝓘(ℝ, E3) (circleCoord L j hj) x w - ξ)) ξ
      rw [inner_neg_left, norm_neg, hξ, mul_one] at h
      linarith
    have hsplit : inner ℝ (mvfderiv 𝓘(ℝ, E3) (circleCoord L j hj) x w) ξ =
        inner ℝ (mvfderiv 𝓘(ℝ, E3) (circleCoord L j hj) x w - ξ) ξ +
          inner ℝ ξ ξ := by
      rw [inner_sub_left]
      ring
    have hξξ : inner ℝ ξ ξ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hξ]; norm_num
    linarith
  obtain ⟨-, R, hR, -, hR2⟩ := gram_external_right_inverse
    (mvfderiv 𝓘(ℝ, E3) (circleCoord L j hj) x) hγ0 (by linarith) hd hup hlow
  refine ⟨R, hR, fun w => ?_⟩
  have hn := norm_tangent_radialScaled g hrj x (R w)
  have hle : ‖R w‖ ≤ 2 * ‖w‖ :=
    (R.le_opNorm w).trans (mul_le_mul_of_nonneg_right hR2.le (norm_nonneg w))
  have hs : Real.sqrt ((ρ j)⁻¹ ^ 2 * g.inner x (R w) (R w)) =
      (ρ j)⁻¹ * Real.sqrt (g.inner x (R w) (R w)) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.mpr hrj).le]
  calc (ρ j)⁻¹ * Real.sqrt _ = Real.sqrt ((ρ j)⁻¹ ^ 2 * g.inner x (R w) (R w)) := hs.symm
    _ = ‖R w‖ := hn.symm
    _ ≤ 2 * ‖w‖ := hle

end Generic

end DifferentialGeometry.Geometry.Collapse
end
end

section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open scoped ENNReal

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundarySupplyCore

variable (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
  ζ Λz W g δn n B oM)

def circleY (j : S.CircleIdx) : Set (W.pieceInterior ⊤) :=
  letI := inducedMetricSpace S.completion.metric
  {q | dist q j.1 < 200 * S.rho j.1 ∧ ‖S.circleEta j.1 q‖ < 5}

theorem circleY_subset_ball (j : S.CircleIdx) :
    S.circleY j ⊆
      (letI := inducedMetricSpace S.completion.metric; ball j.1 (200 * S.rho j.1)) :=
  fun _ hq => hq.1

theorem isOpen_circleY (j : S.CircleIdx) : IsOpen (S.circleY j) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hj : j.1 ∈ S.family.circle.centres := (Set.Finite.mem_toFinset _).mp j.2
  have hη : ContinuousOn (S.circleEta j.1) (ball j.1 (200 * S.rho j.1)) := by
    rw [S.circleEta_eq_cgpCircleCoord j]
    exact (circleCoord_contMDiffOn S.family.toLocalChartFamilyWithEdgeFamilyOn hj).continuousOn
  have h := hη.isOpen_inter_preimage isOpen_ball
    (isOpen_lt continuous_norm (continuous_const (y := (5 : ℝ))))
  exact h

end BoundarySupplyCore

namespace BoundaryStageChainWithBounds

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem circle_adjusted_contMDiff (j : S.CircleIdx) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ²) ∞
      (fun q : W.pieceInterior ⊤ => S.circleKappa j (C.toChain.stageMap 0 q.val)) :=
  ((S.circleKappa j).comp ((actualSlots S).stageProj 0)).contDiff.comp_contMDiff
    ((C.stage_smooth 3).comp (isLocalDiffeomorph_pieceInterior_val W ⊤).contMDiff)

theorem circle_level_connected (hc : c 2 < 1 / 1000) (hβ : β 2 ≤ 1 / 10000000)
    (hd : γ + β 2 < 1 / 10) (j : S.CircleIdx) {a : ℝ²} (ha : ‖a‖ < 4) :
    IsConnected {q | q ∈ S.circleY j ∧
      S.circleKappa j (C.toChain.stageMap 0 q.val) = a} := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hj : j.1 ∈ S.family.circle.centres := (Set.Finite.mem_toFinset _).mp j.2
  have hr := S.rho_pos j.1
  obtain ⟨H, hH0, hH1, hcoord⟩ := C.circle_coordinates hc
  have e := S.circleEta_eq_cgpCircleCoord j
  set η' := circleCoord S.family.toLocalChartFamilyWithEdgeFamilyOn j.1 hj with hη'
  have eq : ∀ q, S.circleEta j.1 q = η' q := fun q => congrFun e q
  have hU := S.isOpen_circleY j
  have hη : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ²) ∞ η' (S.circleY j) :=
    (circleCoord_contMDiffOn S.family.toLocalChartFamilyWithEdgeFamilyOn hj).mono fun q hq => hq.1
  have hgη : ∀ y ∈ S.circleY j,
      ‖S.circleKappa j (C.toChain.stageMap 0 y.val) - η' y‖ < 1 / 800 := by
    intro y hy
    rw [← eq y]
    exact (hcoord j hy.1 (by linarith [hy.2])).1
  have hright : ∀ y ∈ S.circleY j, ∃ R : ℝ² →L[ℝ] E3,
      (show E3 →L[ℝ] ℝ² from mfderiv (𝓡 3) 𝓘(ℝ, ℝ²) η' y).comp R = ContinuousLinearMap.id ℝ ℝ² ∧
        ∀ w, (fun (q : W.pieceInterior ⊤) (v : E3) =>
          (S.rho j.1)⁻¹ * Real.sqrt (S.completion.metric.inner q v v)) y (R w) ≤ 2 * ‖w‖ :=
    fun y hy => circle_gram_right_inverse S.family.toLocalChartFamilyWithEdgeFamilyOn hβ hd hj hy.1
  have hDg : ∀ y ∈ S.circleY j, ∀ v : E3,
      ‖(show E3 →L[ℝ] ℝ² from mfderiv (𝓡 3) 𝓘(ℝ, ℝ²)
          (fun q : W.pieceInterior ⊤ => S.circleKappa j (C.toChain.stageMap 0 q.val)) y) v -
        (show E3 →L[ℝ] ℝ² from mfderiv (𝓡 3) 𝓘(ℝ, ℝ²) η' y) v‖ ≤
        H * (fun (q : W.pieceInterior ⊤) (v : E3) =>
          (S.rho j.1)⁻¹ * Real.sqrt (S.completion.metric.inner q v v)) y v := by
    intro y hy v
    have hD' := (hcoord j hy.1 (by linarith [hy.2])).2 v
    have e4 : mvfderiv (𝓡 3) (S.circleEta j.1) y v = mvfderiv (𝓡 3) η' y v :=
      congrArg (fun f => mvfderiv (𝓡 3) f y v) e
    exact (congrArg (fun t => ‖mvfderiv (𝓡 3) (fun x : W.pieceInterior ⊤ =>
      S.circleKappa j (C.toChain.stageMap 0 x.val)) y v - t‖) e4).symm.trans_le hD'
  have hQ : IsCompact {y | y ∈ S.circleY j ∧ ‖η' y‖ ≤ 401 / 100 * 1} := by
    convert isCompact_circleSlab_of_localCover S.family.toLocalChartFamilyWithEdgeFamilyOn hj (a := 401 / 100)
      (by norm_num) using 1
    ext x
    constructor
    · rintro ⟨⟨hx, -⟩, hxa⟩
      exact ⟨hx, by linarith⟩
    · rintro ⟨hx, hxa⟩
      exact ⟨⟨hx, lt_of_eq_of_lt (congrArg norm (eq x)) (by linarith)⟩, by linarith⟩
  have hconn : IsConnected {y | y ∈ S.circleY j ∧ η' y = a} := by
    convert isConnected_circleLevel_of_localCover S.family.toLocalChartFamilyWithEdgeFamilyOn hj (a := a) (by linarith)
      using 1
    ext x
    constructor
    · rintro ⟨⟨hx, -⟩, hxa⟩
      exact ⟨hx, hxa⟩
    · rintro ⟨hx, hxa⟩
      exact ⟨⟨hx, lt_of_eq_of_lt (congrArg norm ((eq x).trans hxa)) (by linarith)⟩, hxa⟩
  have : LocallyCompactSpace (W.pieceInterior ⊤) :=
    Manifold.locallyCompact_of_finiteDimensional (𝓡 3)
  exact connected_adjusted_level_of_isotopy (by simp) hU hη
    (C.circle_adjusted_contMDiff j).contMDiffOn le_rfl (by linarith) hgη _ hH0
    (by linarith) hright hDg hQ hconn

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
end
end


set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Topology
open scoped ENNReal

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

theorem norm_kappa_lt_four_of_piece {H F : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {κ : H →L[ℝ] F} {v : H →L[ℝ] ℝ} {R ℓ ζ : ℝ}
    (hR : 0 < R) (hℓ : 0 ≤ ℓ) (hv1 : ‖v‖ ≤ 1) {y z : H} (hyz : ‖y - z‖ ≤ R / 400)
    (hzv : v z = R * ζ) (hζ : ζ ≤ 1) (hy : y ∈ ratioPiece κ v R ℓ) : ‖κ y‖ < 4 * ℓ := by
  have hv : v y ≤ R * ζ + R / 400 := by
    have h1 : v y - v z ≤ ‖y - z‖ := by
      rw [← map_sub]
      exact (le_abs_self _).trans ((v.le_opNorm _).trans (by nlinarith [norm_nonneg (y - z)]))
    linarith
  have hRζ : R * ζ ≤ R := by nlinarith
  have h2 : R * ‖κ y‖ < 39 / 10 * ℓ * (R + R / 400) := by
    have h3 : 39 / 10 * ℓ * v y ≤ 39 / 10 * ℓ * (R + R / 400) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [hy.2]
  by_contra hn
  have hn' : 4 * ℓ ≤ ‖κ y‖ := not_lt.mp hn
  have : R * (4 * ℓ) ≤ R * ‖κ y‖ := mul_le_mul_of_nonneg_left hn' hR.le
  nlinarith

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundaryStageChainWithBounds

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem continuous_native (st : Fin 3) : Continuous (C.toChain.nativeStageMap st) :=
  ((actualSlots S).stageProj st).continuous.comp (C.stage_smooth st.succ).continuous

theorem exists_active_of_source (st : Fin 3) {p : W.Carrier}
    (hp : p ∈ C.baseSource st) :
    ∃ O : CloudManifold (gafStageDim st) Kj (Ξ st) (cw st)
      ((actualSlots S).stageCloud st) ((actualSlots S).stageCloudEnlarged st)
      (DP.stageRadius st (Sg st)) (DP.stagePlane st), C.toChain.slot st = .active O := by
  obtain ⟨-, hΔ, -⟩ := C.std
  rcases hsl : C.toChain.slot st with O | ⟨hc, he⟩
  · exact ⟨O, rfl⟩
  · exfalso
    fin_cases st
    · obtain ⟨j, q, rfl, hd, hη⟩ := C.circle_source_loc hp
      have hmem : q ∈ (actualSlots S).stageCore 0 :=
        Set.mem_iUnion₂.mpr ⟨Sum.inl j, rfl, hd, by linarith⟩
      exact (Set.eq_empty_iff_forall_notMem.mp hc) q hmem
    · obtain ⟨j, q, rfl, hd, hη, ht⟩ := C.edge_source_loc hp
      have hmem : q ∈ (actualSlots S).stageCore 1 :=
        Set.mem_iUnion₂.mpr ⟨Sum.inr (Sum.inr j), rfl, hd, by linarith, by linarith⟩
      exact (Set.eq_empty_iff_forall_notMem.mp hc) q hmem
    · obtain ⟨j, q, rfl, hd, hη⟩ := C.slim_source_loc hp
      have hmem : q ∈ (actualSlots S).stageCore 2 :=
        Set.mem_iUnion₂.mpr ⟨Sum.inr (Sum.inl j), rfl, hd, by linarith⟩
      exact (Set.eq_empty_iff_forall_notMem.mp hc) q hmem

include C in
theorem circle_mem_Y_of_piece (j : S.CircleIdx) {p : W.Carrier}
    (hp : C.toChain.stageMap 0 p ∈
      ratioPiece (S.circleKappa j) (S.circleMarker j) (S.rho j.1) 1) :
    ∃ q : W.pieceInterior ⊤, q.val = p ∧ q ∈ S.circleY j := by
  obtain ⟨q, hq, hd, hη⟩ := C.circle_loc j hp
  exact ⟨q, hq, hd, by linarith⟩

include C in
theorem circle_norm_kappa_lt (j : S.CircleIdx) {p : W.Carrier}
    (hp : C.toChain.stageMap 0 p ∈
      ratioPiece (S.circleKappa j) (S.circleMarker j) (S.rho j.1) 1) :
    ‖S.circleKappa j (C.toChain.stageMap 0 p)‖ < 4 := by
  have hE : C.toChain.stageMap 0 p = C.toChain.E p := stageProj_zero S (C.toChain.E p)
  have hp' := hp
  rw [hE] at hp'
  have hζ : 0 < S.markerCutoffW (Sum.inl j) p := C.marker_pos (Sum.inl j) hp'.1
  have herr := C.err_le (Sum.inl j) hζ
  have hv1 : ‖(S.circleMarker j :
      BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →L[ℝ] ℝ)‖ ≤ 1 :=
    norm_blockMarkerCLM_le _
  have h := norm_kappa_lt_four_of_piece (S.rho_pos j.1) zero_le_one hv1 herr
    (S.circleBlock_boundaryOriginalMap j p).2 (S.circleCutoffW_mem_Icc j p).2 hp'
  rw [hE]
  linarith

theorem circle_native_const (hc : c 2 < 1 / 1000) (hβ : β 2 ≤ 1 / 10000000)
    (hγ : γ ≤ 1 / 2) (hd : γ + β 2 < 1 / 10)
    (O : CloudManifold (gafStageDim 0) Kj (Ξ 0) (cw 0)
      ((actualSlots S).stageCloud 0) ((actualSlots S).stageCloudEnlarged 0)
      (DP.stageRadius 0 (Sg 0)) (DP.stagePlane 0))
    (hO : C.toChain.slot 0 = .active O) (j : S.CircleIdx) {a : ℝ²} (ha : ‖a‖ < 4) :
    ∀ x ∈ {q | q ∈ S.circleY j ∧ S.circleKappa j (C.toChain.stageMap 0 q.val) = a},
      ∀ x' ∈ {q | q ∈ S.circleY j ∧ S.circleKappa j (C.toChain.stageMap 0 q.val) = a},
        C.toChain.nativeStageMap 0 x.val = C.toChain.nativeStageMap 0 x'.val := by
  have hL := (C.circle_level_connected hc hβ hd j ha).isPreconnected
  have hh : ContinuousOn (fun q : W.pieceInterior ⊤ => C.toChain.nativeStageMap 0 q.val)
      {q | q ∈ S.circleY j ∧ S.circleKappa j (C.toChain.stageMap 0 q.val) = a} :=
    ((C.continuous_native 0).comp continuous_subtype_val).continuousOn
  refine isConstant_of_isPreconnected_of_locallyInjOn hL hh (Zs := O.zeroSet) ?_ (S.circleKappa j)
    (c := a) ?_ ?_
  · rintro q ⟨hq, -⟩
    exact C.toChain.native_scope 0 O hO q.val
      (C.circle_plateau_cutoff j hq.1 (by linarith [hq.2]))
  · rintro q ⟨-, hqa⟩
    exact (congrFun (C.circle_kappa_eq j) q.val).symm.trans hqa
  · rintro q ⟨hq, -⟩
    obtain ⟨V, δ, ζ, hV, hmem, -, -, -, hl⟩ :=
      C.circle_localInverse hβ hγ O hO j hq.1 (by linarith [hq.2])
    exact ⟨V, hV, hmem, fun w hw w' hw' heq =>
      (hl w hw).2.symm.trans ((congrArg ζ heq).trans (hl w' hw').2)⟩

theorem circle_fibre_eq_level (hc : c 2 < 1 / 1000) (hβ : β 2 ≤ 1 / 10000000)
    (hγ : γ ≤ 1 / 2) (hd : γ + β 2 < 1 / 10) (j : S.CircleIdx)
    {y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)}
    (hy : y ∈ C.baseSet 0)
    (hyj : y ∈ ratioPiece (S.circleKappa j) (S.circleMarker j) (S.rho j.1) 1) :
    {x : W.pieceInterior ⊤ | x.val ∈ C.baseSource 0 ∧ C.toChain.stageMap 0 x.val = y} =
      {x | x ∈ S.circleY j ∧
        S.circleKappa j (C.toChain.stageMap 0 x.val) = S.circleKappa j y} := by
  obtain ⟨p₀, hp₀, hfp₀⟩ := hy
  obtain ⟨O, hO⟩ := C.exists_active_of_source 0 hp₀
  have hpiece₀ : C.toChain.stageMap 0 p₀ ∈
      ratioPiece (S.circleKappa j) (S.circleMarker j) (S.rho j.1) 1 := by
    rw [hfp₀]; exact hyj
  have ha : ‖S.circleKappa j y‖ < 4 := by
    have h := C.circle_norm_kappa_lt j hpiece₀
    rwa [hfp₀] at h
  obtain ⟨q₀, hq₀, hq₀Y⟩ := C.circle_mem_Y_of_piece j hpiece₀
  have hq₀L : q₀ ∈ {x : W.pieceInterior ⊤ | x ∈ S.circleY j ∧
      S.circleKappa j (C.toChain.stageMap 0 x.val) = S.circleKappa j y} :=
    ⟨hq₀Y, by rw [hq₀, hfp₀]⟩
  ext x
  constructor
  · rintro ⟨-, hxy⟩
    have hpiece : C.toChain.stageMap 0 x.val ∈
        ratioPiece (S.circleKappa j) (S.circleMarker j) (S.rho j.1) 1 := by
      rw [hxy]; exact hyj
    obtain ⟨q, hq, hqY⟩ := C.circle_mem_Y_of_piece j hpiece
    have hqx : q = x := Subtype.ext hq
    rw [← hqx]
    exact ⟨hqY, by rw [hq, hxy]⟩
  · intro hx
    have hconst := C.circle_native_const hc hβ hγ hd O hO j ha x hx q₀ hq₀L
    have hxy : C.toChain.stageMap 0 x.val = y := by
      rw [C.toChain.factor 0 x.val, hconst,
        ← C.toChain.factor 0 q₀.val, hq₀, hfp₀]
    refine ⟨⟨?_, fun h => absurd h (by decide)⟩, hxy⟩
    rw [hxy, ← hfp₀]
    exact hp₀.1

theorem isConnected_circle_fibre (hc : c 2 < 1 / 1000) (hβ : β 2 ≤ 1 / 10000000)
    (hγ : γ ≤ 1 / 2) (hd : γ + β 2 < 1 / 10) (j : S.CircleIdx)
    {y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)}
    (hy : y ∈ C.baseSet 0)
    (hyj : y ∈ ratioPiece (S.circleKappa j) (S.circleMarker j) (S.rho j.1) 1) :
    IsConnected {x : W.pieceInterior ⊤ | x.val ∈ C.baseSource 0 ∧
      C.toChain.stageMap 0 x.val = y} := by
  rw [C.circle_fibre_eq_level hc hβ hγ hd j hy hyj]
  obtain ⟨p₀, hp₀, hfp₀⟩ := hy
  have hpiece₀ : C.toChain.stageMap 0 p₀ ∈
      ratioPiece (S.circleKappa j) (S.circleMarker j) (S.rho j.1) 1 := by
    rw [hfp₀]; exact hyj
  have ha := C.circle_norm_kappa_lt j hpiece₀
  rw [hfp₀] at ha
  exact C.circle_level_connected hc hβ hd j ha

theorem circle_later_isEmbedding (hc : c 2 < 1 / 1000) (hβ : β 2 ≤ 1 / 10000000)
    (hγ : γ ≤ 1 / 2) (hd : γ + β 2 < 1 / 10) :
    Topology.IsEmbedding (fun x : C.toChain.nativeStageMap 0 '' C.baseSource 0 =>
      C.toChain.later 0 x) := by
  have hfun : (fun p => C.toChain.later 0 (C.toChain.nativeStageMap 0 p)) =
      C.toChain.stageMap 0 := funext fun p => (C.toChain.factor 0 p).symm
  refine isEmbedding_of_proper_factor (C.continuous_native 0).continuousOn ?_ ?_ ?_
  · rintro _ ⟨p, -, rfl⟩
    exact (C.toChain.later_contDiffAt 0 p).continuousAt.continuousWithinAt
  · intro Kc hK hcK
    rw [hfun]
    have hK' : Kc ⊆ C.baseSet 0 := by rw [C.baseSet_eq_later_native 0]; exact hK
    exact C.proper_of_source_eq C.baseSource C.baseSet
      (C.baseSource_eq_preimage (by decide)) C.baseSource_one_eq_preimage
      (C.baseSource_eq_preimage (by decide)) 0 Kc hK' hcK
  · intro p hp p' hp' heq
    have hff : C.toChain.stageMap 0 p = C.toChain.stageMap 0 p' := by
      rw [C.toChain.factor 0 p, C.toChain.factor 0 p']
      exact heq
    obtain ⟨O, hO⟩ := C.exists_active_of_source 0 hp
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp.1
    have hj' : C.toChain.stageMap 0 p' ∈
        ratioPiece (S.circleKappa j) (S.circleMarker j) (S.rho j.1) 1 := by
      rw [← hff]; exact hj
    have ha := C.circle_norm_kappa_lt j hj
    obtain ⟨q, hq, hqY⟩ := C.circle_mem_Y_of_piece j hj
    obtain ⟨q', hq', hq'Y⟩ := C.circle_mem_Y_of_piece j hj'
    have h := C.circle_native_const hc hβ hγ hd O hO j ha q ⟨hqY, by rw [hq]⟩ q'
      ⟨hq'Y, by rw [hq', ← hff]⟩
    rw [hq, hq'] at h
    exact h

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
