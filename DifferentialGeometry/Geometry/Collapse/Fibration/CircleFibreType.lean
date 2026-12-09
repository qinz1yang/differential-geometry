module

public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainCircleFibration
public import DifferentialGeometry.Geometry.Collapse.LocalExport.SlimFibreSmoothTypeApplications
public import DifferentialGeometry.Geometry.Collapse.Fibration.SlimSlabs
public import DifferentialGeometry.Geometry.Collapse.Fibration.CircleSlimDerivativeBounds
public import DifferentialGeometry.Analysis.Calculus.LinearFunctionals
public import DifferentialGeometry.Geometry.Metric.WholeFiberLevelTypeNu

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

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

theorem nonempty_homeomorph_circleLevel_circle (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs
    K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (i : P.toLocalChartFamily.circle.finite_centres.toFinset)
    {a : ℝ²} (ha : ‖a‖ < 100) :
    Nonempty ({p | p ∈ ball i.1 (200 * ρ i.1) ∧
      cgpCoord P.toLocalChartFamily P.zero (.inl i) p = a} ≃ₜ Circle) := by
  have hj := (Set.Finite.mem_toFinset _).mp i.2
  have hr := hρ i.1
  have hball200 : @ball X (mX.rescale (ρ i.1)⁻¹ (inv_pos.mpr hr)).toPseudoMetricSpace i.1 (200) =
      @ball X mX.toPseudoMetricSpace i.1 ((200) * ρ i.1) := by
    have h := MetricSpace.rescale_ball (m := mX) (ρ i.1)⁻¹ (inv_pos.mpr hr) i.1 ((200) * ρ i.1)
    have hrad : (ρ i.1)⁻¹ * ((200) * ρ i.1) = (200) := by field_simp
    simpa [hrad] using h
  have hc0 := P.circle.chart_center i.1 hj
  let c := P.circle.chart i.1 hj
  let mR : MetricSpace X := mX.rescale (ρ i.1)⁻¹ (inv_pos.mpr hr)
  have hc : c.center = i.1 := hc0
  have hz : a ∈ normedBallOpens (F := ℝ²) 100 := mem_normedBallOpens_iff.mpr ha
  have hdim : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  have hmem : ∀ x : X, x ∈ @ball X mX.toPseudoMetricSpace i.1 (200 * ρ i.1) ↔
      x ∈ @ball X mR.toPseudoMetricSpace c.center 200 := by
    intro x
    rw [hc]
    exact (Set.ext_iff.mp hball200 x).symm
  let _ := regularFiberChartedSpace (diskPreimageMap (ball c.center 200) isOpen_ball c.coord
      c.contMDiffOn_coord.continuousOn 100) ⟨a, hz⟩
    (contMDiff_diskPreimageMap isOpen_ball c.contMDiffOn_coord 100)
    (fun x _ ↦ surjective_mfderiv_diskPreimageMap isOpen_ball c.contMDiffOn_coord c.rank 100 x)
  obtain ⟨φ⟩ := c.nonempty_circle_diffeomorph hdim ⟨a, hz⟩
  refine ⟨Homeomorph.trans ?_ φ.toHomeomorph.symm⟩
  exact
    { toFun := fun p => ⟨⟨p.1, (hmem p.1).mp p.2.1, by
          change c.coord p.1 ∈ ball (0 : ℝ²) 100
          have h2 : c.coord p.1 = a := p.2.2
          rw [h2, mem_ball_zero_iff]
          exact ha⟩, Subtype.ext p.2.2⟩
      invFun := fun y => ⟨y.1.1, (hmem y.1.1).mpr y.1.2.1, congrArg Subtype.val y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ((continuous_subtype_val.subtype_mk _).subtype_mk _)
      continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _) }

theorem SlimCentre.derivative {β₁ : ℝ} {j : X}
    (c : SlimCentre X g hmetric ρ hρ β₁ Δ σs K j) {x : X}
    (hx : dist x j < 91 / 100 * (10 ^ 6 * Δ) * ρ j) :
    ∃ w : TangentSpace 𝓘(ℝ, E3) x, (ρ j)⁻¹ ^ 2 * g.inner x w w = 1 ∧
      3 / 4 < mvfderiv 𝓘(ℝ, E3) c.coord x w := by
  have hr := hρ j
  have hd : (ρ j)⁻¹ * dist x j < 91 / 100 * (10 ^ 6 * Δ) := by
    rw [inv_mul_lt_iff₀ hr]
    linarith
  let P := c.zeroLevelChart
  let iZ := c.instZ
  let hMc : CompleteSpace X := complete_of_compact
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let bR := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
  let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let kR : CompleteSpace X := (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
  obtain ⟨w, hw, hdw⟩ := P.derivative x hd
  refine ⟨w, ?_, hdw⟩
  rw [scaleMetric_inner] at hw
  exact hw

def slimChartDomain (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
    Lmax τ γ δ εr e T V) (i : P.toLocalChartFamily.slim.finite_centres.toFinset) : Set X :=
  {p | p ∈ ball i.1 (1000000 * Δ * ρ i.1) ∧
    |(P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p| < 5 * (10 ^ 5 * Δ)}

def StageChain.slimChartCoord {P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s
    b' s' ε γc βc Lmax τ γ δ εr e T V} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : StageChain P Kj Ξ Γ S eg c cw) (i : P.toLocalChartFamily.slim.finite_centres.toFinset) :
    X → ℝ :=
  fun p => EuclideanSpace.proj (0 : Fin 2) ((ρ i.1)⁻¹ •
    blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inl i))
      ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.E p)))

theorem isOpen_slimChartDomain (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s'
    ε γc βc Lmax τ γ δ εr e T V) (i : P.toLocalChartFamily.slim.finite_centres.toFinset) :
    IsOpen (slimChartDomain P i) := by
  have hball : ball i.1 (1000000 * Δ * ρ i.1) = ball i.1 (10 ^ 6 * Δ * ρ i.1) := by norm_num
  have hc := (P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).contMDiffOn_coord.continuousOn
  have h := hc.abs.isOpen_inter_preimage isOpen_ball (isOpen_Iio (a := 5 * (10 ^ 5 * Δ)))
  rw [← hball] at h
  exact h

namespace StageChain

variable {P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

private theorem exists_gauge_rightInverse_of_unit_vector
    (D : E3 →L[ℝ] ℝ) (B : E3 →L[ℝ] E3 →L[ℝ] ℝ) (r : ℝ) (w : E3)
    (hw1 : r * B w w = 1) (hw : 3 / 4 < D w) :
    ∃ R : ℝ →L[ℝ] E3, D.comp R = ContinuousLinearMap.id ℝ ℝ ∧
      ∀ t, Real.sqrt (r * B (R t) (R t)) ≤ 4 / 3 * ‖t‖ := by
  set d : ℝ := D w with hd
  have hd0 : 0 < d := by linarith only [hw, hd]
  refine ⟨ContinuousLinearMap.toSpanSingleton ℝ (d⁻¹ • w), ?_, fun t => ?_⟩
  · refine ContinuousLinearMap.ext fun t => ?_
    change D (t • d⁻¹ • w) = t
    rw [map_smul, map_smul, ← hd, smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ hd0.ne', mul_one]
  · change Real.sqrt (r * B (t • d⁻¹ • w) (t • d⁻¹ • w)) ≤ 4 / 3 * ‖t‖
    have hsc : B (t • d⁻¹ • w) (t • d⁻¹ • w) = (t * d⁻¹) ^ 2 * B w w := by
      rw [smul_smul, map_smul, map_smul]
      simp only [smul_apply, smul_eq_mul, pow_two, mul_assoc]
    rw [hsc, show r * ((t * d⁻¹) ^ 2 * B w w) =
      (t * d⁻¹) ^ 2 * (r * B w w) by exact mul_left_comm _ _ _, hw1, mul_one,
      Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hd0), Real.norm_eq_abs]
    have h43 : d⁻¹ ≤ 4 / 3 := by
      rw [inv_le_comm₀ hd0 (by norm_num)]
      linarith only [hw, hd]
    calc |t| * d⁻¹ ≤ |t| * (4 / 3) := mul_le_mul_of_nonneg_left h43 (abs_nonneg t)
      _ = 4 / 3 * |t| := mul_comm _ _

theorem slim_level (C : StageChain P Kj Ξ Γ S eg c cw) (hc : c 2 < 1 / 1000)
    (i : P.toLocalChartFamily.slim.finite_centres.toFinset) {a : ℝ}
    (ha : |a| < 4 * (10 ^ 5 * Δ)) :
    Nonempty ({p | p ∈ slimChartDomain P i ∧
          (P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p = a} ≃ₜ
        {p | p ∈ slimChartDomain P i ∧ C.slimChartCoord i p = a}) ∧
      IsConnected {p | p ∈ slimChartDomain P i ∧ C.slimChartCoord i p = a} ∧
      IsConnected {p | p ∈ slimChartDomain P i ∧
        (P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p = a} := by
  have hj := (Set.Finite.mem_toFinset _).mp i.2
  set cc := P.slim.centre i.1 hj with hcc
  have hri := hρ i.1
  have hΔ1 : 1 ≤ Δ := C.conditions.std.2.1
  have hΔ0 : (0 : ℝ) < Δ := by linarith only [hΔ1]
  have hℓ : (1 : ℝ) ≤ 10 ^ 5 * Δ := by nlinarith only [hΔ1]
  have hball : ball i.1 (1000000 * Δ * ρ i.1) = ball i.1 (10 ^ 6 * Δ * ρ i.1) := by norm_num
  obtain ⟨H, hH, hder⟩ := C.slim_derivative
  have hU := isOpen_slimChartDomain P i
  have hη : ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ cc.coord (slimChartDomain P i) :=
    cc.contMDiffOn_coord.mono fun x hx => hball ▸ hx.1
  have hg : ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (C.slimChartCoord i) (slimChartDomain P i) :=
    (C.slim_smooth i).2.contMDiffOn
  have hgη : ∀ y ∈ slimChartDomain P i, ‖C.slimChartCoord i y - cc.coord y‖ < 1 / 800 := by
    intro y hy
    rw [Real.norm_eq_abs]
    exact C.slim_axis_value hc i hy.1 hy.2
  have hcK : max H 0 * (4 / 3) < 1 := by
    have : max H 0 < 1 / 1000 := max_lt (hH.trans hc) (by norm_num)
    linarith only [this]
  have hright : ∀ y ∈ slimChartDomain P i, ∃ R : ℝ →L[ℝ] E3,
      (show E3 →L[ℝ] ℝ from mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) cc.coord y).comp R =
          ContinuousLinearMap.id ℝ ℝ ∧
        ∀ w, Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner y (R w) (R w)) ≤ 4 / 3 * ‖w‖ := by
    intro y hy
    have hyd : dist y i.1 < 91 / 100 * (10 ^ 6 * Δ) * ρ i.1 :=
      cc.dist_lt_of_abs_coord_le (hball ▸ hy.1) (by nlinarith only [hΔ1, hy.2, abs_nonneg (cc.coord y)])
    obtain ⟨w, hw1, hw⟩ := cc.derivative hyd
    exact exists_gauge_rightInverse_of_unit_vector
      (show E3 →L[ℝ] ℝ from mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) cc.coord y)
      (g.inner y) ((ρ i.1)⁻¹ ^ 2) w hw1 hw
  have hDg : ∀ y ∈ slimChartDomain P i, ∀ v : E3,
      ‖(show E3 →L[ℝ] ℝ from mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (C.slimChartCoord i) y) v -
        (show E3 →L[ℝ] ℝ from mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) cc.coord y) v‖ ≤
        max H 0 * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner y v v) := by
    intro y hy v
    rw [Real.norm_eq_abs]
    refine (hder i y hy.1 (by nlinarith only [hΔ1, hy.2]) v).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  have hQ : IsCompact {y | y ∈ slimChartDomain P i ∧ ‖cc.coord y‖ ≤ 401 / 100 * (10 ^ 5 * Δ)} := by
    convert isCompact_slimSlab P.toLocalChartFamily hΔ0 i
      (a := 401 / 100 * (10 ^ 5 * Δ)) (by nlinarith only [hΔ0, hΔ1]) using 1
    ext x
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs]
    constructor
    · rintro ⟨⟨hx, -⟩, hxa⟩
      exact ⟨hball ▸ hx, hxa⟩
    · rintro ⟨hx, hxa⟩
      exact ⟨⟨hball ▸ hx, by nlinarith only [hxa, hΔ0]⟩, hxa⟩
  obtain ⟨φ⟩ := nonempty_homeomorph_level_on_open hU hη hg hℓ
    (by rw [Real.norm_eq_abs]; exact ha) hgη
    (fun y v => Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner y v v)) (le_max_right _ _) hcK hright hDg hQ
  have hconn0 : IsConnected {p | p ∈ slimChartDomain P i ∧ cc.coord p = a} := by
    obtain ⟨F, _, _, -, -, hFc, -, hemb⟩ := cc.fibre_smooth_type hΔ0
    obtain ⟨ι, hι, -, -, hrange⟩ := hemb a (by nlinarith only [ha, hΔ1])
    have hc' := isConnected_range hι.continuous
    rw [hrange] at hc'
    convert hc' using 1
    ext x
    constructor
    · rintro ⟨⟨hx, -⟩, hxa⟩
      exact ⟨hball ▸ hx, hxa⟩
    · rintro ⟨hx, hxa⟩
      exact ⟨⟨hball ▸ hx, by rw [hxa]; linarith only [ha, hΔ0]⟩, hxa⟩
  refine ⟨⟨φ⟩, ?_, hconn0⟩
  rw [isConnected_iff_connectedSpace] at hconn0 ⊢
  exact φ.connectedSpace_iff.mp hconn0

end StageChain

namespace StageChainWithAdjustmentBound

variable {vs ζ Λz : ℝ}
  {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
    V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} {cadj : ℝ}

theorem slim_level (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj)
    (i : P.toLocalChartFamily.slim.finite_centres.toFinset) {a : ℝ}
    (ha : |a| < 4 * (10 ^ 5 * Δ)) :
    Nonempty ({p | p ∈ slimChartDomain P.toLocalChartAtlas i ∧
          (P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p = a} ≃ₜ
        {p | p ∈ slimChartDomain P.toLocalChartAtlas i ∧
          C.toChain.slimChartCoord i p = a}) ∧
      IsConnected {p | p ∈ slimChartDomain P.toLocalChartAtlas i ∧
        C.toChain.slimChartCoord i p = a} := by
  have h := C.toChain.slim_level C.c_two_lt i ha
  exact ⟨h.1, h.2.1⟩

end StageChainWithAdjustmentBound

namespace StageChain

variable {P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem slim_gauge (C : StageChain P Kj Ξ Γ S eg c cw) (hc : c 2 < 1 / 1000) :
    ∃ H : ℝ, 0 ≤ H ∧ H < 1 / 1000 ∧
      ∀ (i : P.toLocalChartFamily.slim.finite_centres.toFinset), ∀ y ∈ slimChartDomain P i,
        (∃ R : ℝ →L[ℝ] E3,
          (show E3 →L[ℝ] ℝ from mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ)
            (P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord y).comp R =
              ContinuousLinearMap.id ℝ ℝ ∧
            ∀ w, Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner y (R w) (R w)) ≤ 4 / 3 * ‖w‖) ∧
        ∀ v : E3, ‖(show E3 →L[ℝ] ℝ from mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (C.slimChartCoord i) y) v -
          (show E3 →L[ℝ] ℝ from mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ)
            (P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord y) v‖ ≤
          H * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner y v v) := by
  obtain ⟨H, hH, hder⟩ := C.slim_derivative
  refine ⟨max H 0, le_max_right _ _, max_lt (hH.trans hc) (by norm_num), fun i y hy => ⟨?_, ?_⟩⟩
  · have hj := (Set.Finite.mem_toFinset _).mp i.2
    set cc := P.slim.centre i.1 hj with hcc
    have hball : ball i.1 (1000000 * Δ * ρ i.1) = ball i.1 (10 ^ 6 * Δ * ρ i.1) := by norm_num
    have hyd : dist y i.1 < 91 / 100 * (10 ^ 6 * Δ) * ρ i.1 :=
      cc.dist_lt_of_abs_coord_le (hball ▸ hy.1) (by nlinarith [hy.2, abs_nonneg (cc.coord y)])
    obtain ⟨w, hw1, hw⟩ := cc.derivative hyd
    obtain ⟨R, hR, hbound⟩ := exists_right_inverse_of_unit_vector
      (E := TangentSpace (𝓡 3) y)
      (show TangentSpace (𝓡 3) y →L[ℝ] ℝ from
        mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) cc.coord y) (g.inner y)
      (r := (ρ i.1)⁻¹ ^ 2) (w := w) hw1 hw
    exact ⟨R, hR, hbound⟩
  · intro v
    rw [Real.norm_eq_abs]
    refine (hder i y hy.1 (by
      nlinarith [hy.2,
        abs_nonneg ((P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord y)]) v).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)

end StageChain

namespace StageChainWithPlanes

variable {vs ζ Λz : ℝ}
  {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
    V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem circle_whole_fibre_circle (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (hc : c 2 < 1 / 1000) (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10)
    (w : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hW : w ∈ C.toChain.finalBase 0)
    (i : P.toLocalChartFamily.circle.finite_centres.toFinset)
    (hm : 9 / 10 * ρ i.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inl i) w)
    (hr : ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i) w‖ <
      4 * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i) w) :
    Nonempty ((fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection
      (C.toChain.E p)) ⁻¹' {w} ≃ₜ Circle) := by
  obtain ⟨ha, -, ⟨φ⟩, -⟩ := C.circle_whole_fibre hc hβ hd w hW i hm hr
  obtain ⟨ψ⟩ := nonempty_homeomorph_circleLevel_circle P.toLocalChartAtlas i
    (a := (ρ i.1)⁻¹ • blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inl i) w) (by linarith)
  have hset : {p | p ∈ circleChartDomain P.toLocalChartAtlas i ∧
      cgpCoord P.toLocalChartFamily P.zero (.inl i) p =
        (ρ i.1)⁻¹ • blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (.inl i) w} =
      {p | p ∈ ball i.1 (200 * ρ i.1) ∧ cgpCoord P.toLocalChartFamily P.zero (.inl i) p =
        (ρ i.1)⁻¹ • blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (.inl i) w} := by
    ext p
    constructor
    · rintro ⟨⟨hp, -⟩, hpa⟩
      exact ⟨hp, hpa⟩
    · rintro ⟨hp, hpa⟩
      exact ⟨⟨hp, by rw [hpa]; linarith⟩, hpa⟩
  exact ⟨(φ.trans (Homeomorph.setCongr hset)).trans ψ⟩

end StageChainWithPlanes

end DifferentialGeometry.Geometry.Collapse
