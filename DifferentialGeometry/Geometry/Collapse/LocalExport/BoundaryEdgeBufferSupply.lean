module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeRimBlocks
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryReplacementWitness
public import DifferentialGeometry.Geometry.Collapse.EdgeDiskCollarSmoothEmbedding

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

theorem LocalChartFamilyWithEdgeFamilyOn.continuous_edgeBCoord
    (F : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      U₁ U₂ Ue₁ Ue₂) {j : X} (hj : j ∈ F.edgeB.centres) :
    Continuous (F.edgeB.coord j) := by
  rw [F.edgeB.coord_eq_coordOfMem_of_mem hj]
  unfold EdgeFamilyOn.coordOfMem
  let C := F.edgeB.chart j hj
  let hMc : CompleteSpace X := ‹CompleteSpace X›
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let bR := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
  let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let kR : CompleteSpace X :=
    (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
  exact C.lipschitz.continuous

theorem LocalChartFamilyWithEdgeFamilyOn.continuous_normalizedEdgeBHeight
    (F : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      U₁ U₂ Ue₁ Ue₂) :
    Continuous (fun y => F.edgeB.smoothing y / ρ y) :=
  F.edgeB.lipschitz_smoothing.continuous.div F.lipschitz_scale.continuous (fun y => (hρ y).ne')

theorem LocalChartFamilyWithEdgeFamilyOn.isOpen_edgeBSource
    (F : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      U₁ U₂ Ue₁ Ue₂) {j : X} (hj : j ∈ F.edgeB.centres) :
    IsOpen {p | p ∈ ball j (100 * Δ * ρ j) ∧ |F.edgeB.coord j p| < 5 * Δ ∧
      F.edgeB.smoothing p / ρ p < 5 * Δ} :=
  isOpen_ball.inter ((isOpen_lt (continuous_abs.comp (F.continuous_edgeBCoord hj))
    continuous_const).inter (isOpen_lt F.continuous_normalizedEdgeBHeight continuous_const))

theorem LocalChartFamilyWithEdgeFamilyOn.edgeB_buffer [ProperSpace X]
    (F : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      U₁ U₂ Ue₁ Ue₂)
    (hΔ : 1 ≤ Δ) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8) (hlam : 100 * Δ * Λ ≤ 1 / 10 ^ 8)
    (hσc : σc ≤ 1 / 1000) (hb : b * (1000 * Δ) ≤ 1) {j : X} (hj : j ∈ F.edgeB.centres) :
    let Y : Set X := {p | p ∈ ball j (100 * Δ * ρ j) ∧ |F.edgeB.coord j p| < 5 * Δ ∧
      F.edgeB.smoothing p / ρ p < 5 * Δ}
    Y ⊆ ball j (8 * Δ * ρ j) ∧
    ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (F.edgeB.coord j) Y ∧
    ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (edgeRowHeight Δ F.edgeB.smoothing ρ) Y ∧
    (∀ p ∈ Y, ∃ w : TangentSpace 𝓘(ℝ, E3) p, g.inner p w w = ρ j ^ 2 ∧
      99 / 100 < mvfderiv 𝓘(ℝ, E3) (F.edgeB.coord j) p w) ∧
    ∃ Q : Set X, IsCompact Q ∧ Q ⊆ Y ∧
      {p | p ∈ ball j (100 * Δ * ρ j) ∧ |F.edgeB.coord j p| < 21 / 5 * Δ ∧
        F.edgeB.smoothing p / ρ p < 21 / 5 * Δ} ⊆ interior Q := by
  intro Y
  have hΔ0 : 0 < Δ := by linarith only [hΔ]
  have hrj := hρ j
  have hcoordc := F.continuous_edgeBCoord hj
  have htc := F.continuous_normalizedEdgeBHeight
  have hencl := fun {x : X} {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 5)
      (hx : x ∈ ball j (100 * Δ * ρ j)) (hfx : |F.edgeB.coord j x| ≤ a * Δ)
      (htx : F.edgeB.smoothing x / ρ x ≤ a * Δ) =>
    F.edgeB_enclosure hΔ0 hμ hτ hlam hj ha0 ha hx hfx htx
  have hY8 : Y ⊆ ball j (8 * Δ * ρ j) := fun p hp =>
    (hencl (by norm_num) le_rfl hp.1 hp.2.1.le hp.2.2.le).1
  refine ⟨hY8, (F.edgeB.contMDiffOn_coord hj).mono fun p hp => hp.1, ?_, ?_, ?_⟩
  · intro p hp
    refine ContMDiffAt.contMDiffWithinAt ?_
    rcases lt_or_ge (F.edgeB.smoothing p / ρ p) Δ with hlow | hhigh
    · have hev : ∀ᶠ y in 𝓝 p, F.edgeB.smoothing y / ρ y < Δ :=
        htc.continuousAt.eventually (gt_mem_nhds hlow)
      have he : edgeRowHeight Δ F.edgeB.smoothing ρ =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
        filter_upwards [hev] with y hy
        unfold edgeRowHeight
        rw [edgeSublevelProfile_eq_zero (by rw [div_le_iff₀ hΔ0]; linarith only [hy]), mul_zero]
      exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq he
    · have ht := F.edgeB.contMDiffAt_height_of_collar hj hp.1
        (by linarith only [hp.2.1, hΔ0])
        (by linarith only [hhigh, hΔ0]) (by linarith only [hp.2.2, hΔ0])
      have hH : edgeRowHeight Δ F.edgeB.smoothing ρ =
          fun y => Δ * edgeSublevelProfile (F.edgeB.smoothing y / ρ y / Δ) := rfl
      rw [hH]
      exact contMDiffAt_const.mul
        (contDiff_edgeSublevelProfile.comp_contMDiffAt (ht.div_const Δ))
  · intro p hp
    have hd : (ρ j)⁻¹ * dist p j < 100 * Δ := inv_mul_dist_lt_of_mem_ball hrj hp.1
    have hcen := F.edgeB.chart_center j hj
    rw [F.edgeB.coord_eq_coordOfMem_of_mem hj]
    unfold EdgeFamilyOn.coordOfMem
    let C := F.edgeB.chart j hj
    let hMc : CompleteSpace X := ‹CompleteSpace X›
    let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    let bR := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
      Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
    let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
      radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    let kR : CompleteSpace X :=
      (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
    let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) X :=
      scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g
    have hcen' : C.center = j := hcen
    let _ := C.instY
    have hb0 : 0 < b := C.split.error_pos
    have hbΔ : b ≤ 1 / 1000 := by
      have : b * 1000 ≤ b * (1000 * Δ) := by
        exact mul_le_mul_of_nonneg_left (by linarith only [hΔ]) hb0.le
      linarith only [this, hb]
    have hinv : 300 * Δ + 2 * b < b⁻¹ := by
      have h1 : 1000 * Δ ≤ b⁻¹ := by
        rw [le_inv_comm₀ (by positivity) hb0]
        rw [div_eq_inv_mul] at hbΔ
        have : b ≤ 1 / (1000 * Δ) := by
          rw [le_div_iff₀ (by positivity)]
          linarith only [hb]
        rwa [one_div] at this
      linarith only [h1, hbΔ, hΔ]
    have hpC : p ∈ ball C.center (100 * Δ) := by rw [hcen']; exact hd
    have hnR : IsMetricNorm (I := 𝓘(ℝ, E3)) (M := X) gR := isMetricNorm_of_riemannianBundle gR
    have htest := C.test
    obtain ⟨w, hw, hlt⟩ := Geometry.exists_unit_lt_mvfderiv_of_rank_one gR hnR C.split htest
      (r := 100 * Δ) le_rfl (by linarith) (by linarith) (by linarith) hpC
    refine ⟨w, ?_, ?_⟩
    · have hw' : (ρ j)⁻¹ ^ 2 * g.inner p w w = 1 := hw
      have hr2 : 0 < ρ j ^ 2 := by positivity
      field_simp at hw'
      linarith only [hw', hr2]
    · refine lt_of_le_of_lt ?_ hlt
      rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
      nlinarith
  · let Qb : Set X := {p | dist p j ≤ 7 * Δ * ρ j ∧ |F.edgeB.coord j p| ≤ 21 / 5 * Δ ∧
      F.edgeB.smoothing p / ρ p ≤ 21 / 5 * Δ}
    have hQc : IsClosed Qb :=
      (isClosed_le (continuous_id.dist continuous_const) continuous_const).inter
        ((isClosed_le (continuous_abs.comp hcoordc) continuous_const).inter
          (isClosed_le htc continuous_const))
    have hQk : IsCompact Qb :=
      (isCompact_closedBall j (7 * Δ * ρ j)).of_isClosed_subset hQc
        (fun p hp => mem_closedBall.mpr hp.1)
    refine ⟨Qb, hQk, fun p hp =>
      ⟨mem_ball.mpr (by nlinarith only [hp.1, mul_pos hΔ0 hrj]),
        by linarith only [hp.2.1, hΔ0], by linarith only [hp.2.2, hΔ0]⟩, fun p hp => ?_⟩
    let O : Set X := {p | dist p j < 7 * Δ * ρ j ∧ |F.edgeB.coord j p| < 21 / 5 * Δ ∧
      F.edgeB.smoothing p / ρ p < 21 / 5 * Δ}
    have hO : IsOpen O :=
      (isOpen_lt (continuous_id.dist continuous_const) continuous_const).inter
        ((isOpen_lt (continuous_abs.comp hcoordc) continuous_const).inter
          (isOpen_lt htc continuous_const))
    have h6 := (hencl (a := 21 / 5) (by norm_num) (by norm_num) hp.1 hp.2.1.le hp.2.2.le).2
      le_rfl
    have hΔρ : 0 < Δ * ρ j := mul_pos hΔ0 hrj
    have hpO : p ∈ O := ⟨by nlinarith only [h6, hΔρ], hp.2.1, hp.2.2⟩
    exact interior_maximal (fun y (hy : y ∈ O) => (⟨hy.1.le, hy.2.1.le, hy.2.2.le⟩ : y ∈ Qb)) hO
      hpO

theorem LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn.edgeB_smoothDisk
    (F : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      ζ Λz U₁ U₂ Ue₁ Ue₂) (hΔ : 0 < Δ) {j : X} (hj : j ∈ F.edgeB.centres) :
    ∃ φ : ClosedCell 2 → X, IsSmoothEmbedding (𝓡∂ 2) 𝓘(ℝ, E3) ∞ φ ∧
      range φ = {p | p ∈ ball j (100 * Δ * ρ j) ∧ F.edgeB.coord j p = 0 ∧
        edgeRowHeight Δ F.edgeB.smoothing ρ p ≤ 4 * Δ} ∧
      range (φ ∘ cellBoundaryInclusion 2) = {p | p ∈ ball j (100 * Δ * ρ j) ∧
        F.edgeB.coord j p = 0 ∧ edgeRowHeight Δ F.edgeB.smoothing ρ p = 4 * Δ} := by
  have hrj := hρ j
  have hq : ∀ y, F.edgeB.smoothing y / ρ j / (ρ y / ρ j) = F.edgeB.smoothing y / ρ y :=
    fun y => by
      have := hρ y
      field_simp
  have hH : edgeRowHeight Δ (fun x => F.edgeB.smoothing x / ρ j) (fun x => ρ x / ρ j) =
      edgeRowHeight Δ F.edgeB.smoothing ρ := by
    funext y
    unfold edgeRowHeight
    rw [hq]
  set Bp : Set X := ball j (100 * Δ * ρ j) with hBp
  have hball : ∀ y, (ρ j)⁻¹ * dist y j < 100 * Δ ↔ y ∈ Bp := fun y => by
    rw [hBp, mem_ball, inv_mul_lt_iff₀ hrj]
    constructor <;> intro h <;> linarith only [h]
  have hD := F.edgeDiskB j hj
  have hcc := F.edgeB.chart_center j hj
  set η := F.edgeB.coord j with hηdef
  have hc0 : η = F.edgeB.coordOfMem j hj := F.edgeB.coord_eq_coordOfMem_of_mem hj
  let c := F.edgeB.chart j hj
  let hMc : CompleteSpace X := ‹CompleteSpace X›
  let _ := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let _ := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let _ : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
  let _ : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let _ : CompleteSpace X := (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
  have hc : η = c.coord := hc0
  obtain ⟨P, hP⟩ := hD
  have hPc : P.coord = η := by
    rw [hc]
    exact congrArg EdgeChart.coord hP
  have hPb : ∀ y, y ∈ ball P.center (100 * Δ) ↔ y ∈ Bp := fun y => by
    have hcen : P.center = j := (congrArg EdgeChart.center hP).trans hcc
    rw [hcen, ← hball y]
    rfl
  obtain ⟨φ, hφ, hr, hb⟩ := P.exists_smoothDisk hΔ
  refine ⟨φ, hφ, ?_, ?_⟩
  · rw [hr, hH, hPc]
    ext y
    simp only [mem_ofPred_eq, hPb]
  · rw [hb, hH, hPc]
    ext y
    simp only [mem_ofPred_eq, hPb]

end DifferentialGeometry.Geometry.Collapse
end

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundarySupplyCore

variable (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
  ζ Λz W g δn n B oM)

theorem isProper_interior :
    letI := inducedMetricSpace S.completion.metric
    ProperSpace (W.pieceInterior ⊤) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  exact inducedMetricSpace_properSpace_of_riemannianMetricComplete
    ((riemannianMetricComplete_iff_completeSpace
      (inducedMetricSpace_hmetric S.completion.metric)).mpr S.completion.complete)

def edgeH0 : W.pieceInterior ⊤ → ℝ :=
  edgeRowHeight Δ S.edgeSmoothing (fun x => S.rho x.val)

def edgeSource (j : S.EdgeIdx) : Set (W.pieceInterior ⊤) :=
  letI := inducedMetricSpace S.completion.metric
  {q | dist q j.1 < 100 * Δ * S.rho j.1 ∧ |S.edgeEta j.1 q| < 5 * Δ ∧
    S.edgeHeightRaw q < 5 * Δ}

theorem edgeEta_fun_eq (j : S.EdgeIdx) :
    S.edgeEta j.1 =
      (letI := inducedMetricSpace S.completion.metric
       letI := S.completion.complete
       S.family.edgeB.coord j.1) :=
  funext fun q => S.edgeEta_eq_coord j q

theorem mem_edgeB_centres (j : S.EdgeIdx) :
    (letI := inducedMetricSpace S.completion.metric
     letI := S.completion.complete
     j.1 ∈ S.family.edgeB.centres) :=
  (Set.Finite.mem_toFinset _).mp j.2

theorem isOpen_edgeSource (j : S.EdgeIdx) : IsOpen (S.edgeSource j) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have h := S.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn.toLocalChartFamilyWithEdgeFamilyOn.isOpen_edgeBSource
    (S.mem_edgeB_centres j)
  have he : S.edgeSource j = {p | p ∈ ball j.1 (100 * Δ * S.rho j.1) ∧
      |S.family.edgeB.coord j.1 p| < 5 * Δ ∧
      S.family.edgeB.smoothing p / S.rho p.val < 5 * Δ} := by
    ext q
    simp only [edgeSource, mem_ofPred_eq, mem_ball, S.edgeEta_eq_coord j q]
    rfl
  rw [he]
  exact h

theorem edge_buffer (hΔ : 1 ≤ Δ) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hlam : 100 * Δ * Λ ≤ 1 / 10 ^ 8) (hσc : σc ≤ 1 / 1000) (hb : b * (1000 * Δ) ≤ 1)
    (j : S.EdgeIdx) :
    (letI := inducedMetricSpace S.completion.metric
     S.edgeSource j ⊆ ball j.1 (8 * Δ * S.rho j.1)) ∧
    ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (S.edgeEta j.1) (S.edgeSource j) ∧
    ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ S.edgeH0 (S.edgeSource j) ∧
    (∀ q ∈ S.edgeSource j, ∃ w : TangentSpace (𝓡 3) q,
      S.completion.metric.inner q w w = S.rho j.1 ^ 2 ∧
      99 / 100 < mvfderiv (𝓡 3) (S.edgeEta j.1) q w) ∧
    ∃ Q : Set (W.pieceInterior ⊤), IsCompact Q ∧ Q ⊆ S.edgeSource j ∧
      (letI := inducedMetricSpace S.completion.metric
       {q | dist q j.1 < 100 * Δ * S.rho j.1 ∧ |S.edgeEta j.1 q| < 21 / 5 * Δ ∧
        S.edgeHeightRaw q < 21 / 5 * Δ} ⊆ interior Q) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ : ProperSpace (W.pieceInterior ⊤) := S.isProper_interior
  have h := S.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn.toLocalChartFamilyWithEdgeFamilyOn.edgeB_buffer hΔ hμ hτ hlam hσc hb
    (S.mem_edgeB_centres j)
  have he : S.edgeSource j = {p | p ∈ ball j.1 (100 * Δ * S.rho j.1) ∧
      |S.family.edgeB.coord j.1 p| < 5 * Δ ∧
      S.family.edgeB.smoothing p / S.rho p.val < 5 * Δ} := by
    ext q
    simp only [edgeSource, mem_ofPred_eq, mem_ball, S.edgeEta_eq_coord j q]
    rfl
  have hη := S.edgeEta_fun_eq j
  obtain ⟨h8, hηs, hHs, hdη, Q, hQ, hQY, hQi⟩ := h
  refine ⟨?_, ?_, ?_, ?_, Q, hQ, ?_, ?_⟩
  · rw [he]; exact h8
  · rw [he, hη]; exact hηs
  · rw [he]; exact hHs
  · intro q hq
    rw [he] at hq
    obtain ⟨w, hw, hlt⟩ := hdη q hq
    exact ⟨w, hw, by rw [hη]; exact hlt⟩
  · rw [he]; exact hQY
  · intro q hq
    refine hQi ⟨mem_ball.mpr hq.1, ?_, hq.2.2⟩
    rw [← S.edgeEta_eq_coord j q]
    exact hq.2.1

theorem edge_zeroDisk (hΔ : 0 < Δ) (j : S.EdgeIdx) :
    ∃ φ : ClosedCell 2 → W.pieceInterior ⊤, IsSmoothEmbedding (𝓡∂ 2) (𝓡 3) ∞ φ ∧
      range φ = (letI := inducedMetricSpace S.completion.metric
        {q | dist q j.1 < 100 * Δ * S.rho j.1 ∧ S.edgeEta j.1 q = 0 ∧
          S.edgeH0 q ≤ 4 * Δ}) ∧
      range (φ ∘ cellBoundaryInclusion 2) = (letI := inducedMetricSpace S.completion.metric
        {q | dist q j.1 < 100 * Δ * S.rho j.1 ∧ S.edgeEta j.1 q = 0 ∧
          S.edgeH0 q = 4 * Δ}) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  obtain ⟨φ, hφ, hr, hb⟩ := S.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn.edgeB_smoothDisk hΔ
    (S.mem_edgeB_centres j)
  refine ⟨φ, hφ, ?_, ?_⟩
  · rw [hr]
    ext q
    simp only [mem_ofPred_eq, mem_ball, S.edgeEta_eq_coord j q]
    rfl
  · rw [hb]
    ext q
    simp only [mem_ofPred_eq, mem_ball, S.edgeEta_eq_coord j q]
    rfl

end BoundarySupplyCore

end DifferentialGeometry.Geometry.Collapse
