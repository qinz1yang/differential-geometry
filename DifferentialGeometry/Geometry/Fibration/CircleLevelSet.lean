module

public import DifferentialGeometry.Geometry.Fibration.CircleGramExternal
public import DifferentialGeometry.Geometry.Fibration.OriginalSlabs
public import DifferentialGeometry.Geometry.Fibration.CircleSlimDerivativeBounds
public import DifferentialGeometry.Geometry.Metric.WholeFiberLevelTypeNu

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.Ehresmann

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

def circleChartDomain (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
    Lmax τ γ δ εr e T V) (i : P.toLocalChartFamily.circle.finite_centres.toFinset) : Set X :=
  {p | p ∈ ball i.1 (200 * ρ i.1) ∧ ‖cgpCoord P.toLocalChartFamily P.zero (.inl i) p‖ < 5}

def StageChain.circleChartCoord {P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s
    b' s' ε γc βc Lmax τ γ δ εr e T V} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : StageChain P Kj Ξ Γ S eg c cw) (i : P.toLocalChartFamily.circle.finite_centres.toFinset) :
    X → ℝ² :=
  fun p => (ρ i.1)⁻¹ • blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
    (.inl i) ((gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E p))

theorem isOpen_circleChartDomain (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s'
    ε γc βc Lmax τ γ δ εr e T V) (i : P.toLocalChartFamily.circle.finite_centres.toFinset) :
    IsOpen (circleChartDomain P i) :=
  ((cgpCircleCoord_contMDiffOn P.toLocalChartFamily
    ((Set.Finite.mem_toFinset _).mp i.2)).continuousOn).isOpen_inter_preimage isOpen_ball
      (isOpen_lt continuous_norm continuous_const)

theorem isCompact_circleSlab (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b'
    s' ε γc βc Lmax τ γ δ εr e T V) (i : P.toLocalChartFamily.circle.finite_centres.toFinset)
    {a : ℝ} (ha : a < 100) :
    IsCompact {p | p ∈ ball i.1 (200 * ρ i.1) ∧
      ‖cgpCoord P.toLocalChartFamily P.zero (.inl i) p‖ ≤ a} := by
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
  have h1 := c.isCompact_closedSlab ha
  rw [hc] at h1
  convert h1 using 1
  ext x
  exact and_congr_left' (Set.ext_iff.mp hball200 x).symm

theorem isConnected_circleLevel (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s
    b' s' ε γc βc Lmax τ γ δ εr e T V) (i : P.toLocalChartFamily.circle.finite_centres.toFinset)
    {a : ℝ²} (ha : ‖a‖ < 100) :
    IsConnected {p | p ∈ ball i.1 (200 * ρ i.1) ∧
      cgpCoord P.toLocalChartFamily P.zero (.inl i) p = a} := by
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

namespace StageChain

variable {P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem circle_level (C : StageChain P Kj Ξ Γ S eg c cw) (hc : c 2 < 1 / 1000)
    (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10)
    (i : P.toLocalChartFamily.circle.finite_centres.toFinset) {a : ℝ²} (ha : ‖a‖ < 4) :
    Nonempty ({p | p ∈ circleChartDomain P i ∧ cgpCoord P.toLocalChartFamily P.zero (.inl i) p = a}
        ≃ₜ {p | p ∈ circleChartDomain P i ∧ C.circleChartCoord i p = a}) ∧
      IsConnected {p | p ∈ circleChartDomain P i ∧ C.circleChartCoord i p = a} ∧
      IsConnected {p | p ∈ circleChartDomain P i ∧
        cgpCoord P.toLocalChartFamily P.zero (.inl i) p = a} := by
  let U : Set X := circleChartDomain P i
  let η : X → ℝ² := cgpCoord P.toLocalChartFamily P.zero (.inl i)
  let gη : X → ℝ² := C.circleChartCoord i
  have hj := (Set.Finite.mem_toFinset _).mp i.2
  have hri := hρ i.1
  obtain ⟨H, hH, hder⟩ := C.circle_derivative
  have hU : IsOpen U := isOpen_circleChartDomain P i
  have hη : ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) ∞ η U :=
    (cgpCircleCoord_contMDiffOn P.toLocalChartFamily hj).mono fun x hx => hx.1
  have hg : ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) ∞ gη U :=
    (C.circle_smooth i).2.contMDiffOn
  have hgη : ∀ y ∈ U, ‖gη y - η y‖ < 1 / 800 := by
    intro y hy
    have hy' : y ∈ circleChartDomain P i := hy
    exact (C.circle_coordinate hc i hy'.1 hy'.2).1
  have hcK : max H 0 * 2 < 1 := by
    have : max H 0 < 1 / 1000 := max_lt (hH.trans hc) (by norm_num)
    linarith
  have hright : ∀ y ∈ U, ∃ R : ℝ² →L[ℝ] E3,
      (show E3 →L[ℝ] ℝ² from mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) η y).comp R =
          ContinuousLinearMap.id ℝ ℝ² ∧
        ∀ w, Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner y (R w) (R w)) ≤ 2 * ‖w‖ := by
    intro y hy
    have hy' : y ∈ circleChartDomain P i := hy
    have key := gram_right_inverse P hβ hd hj hy'.1
    let _ := radialScaledBundle g (ρ i.1)⁻¹ (inv_pos.mpr hri)
    obtain ⟨-, R, hR, -, hR2⟩ := key
    refine ⟨R, hR, fun w => ?_⟩
    have hn := norm_tangent_radialScaled g hri y (R w)
    calc Real.sqrt _ = ‖R w‖ := hn.symm
      _ ≤ ‖R‖ * ‖w‖ := R.le_opNorm w
      _ ≤ 2 * ‖w‖ := mul_le_mul_of_nonneg_right hR2.le (norm_nonneg w)
  have hDg : ∀ y ∈ U, ∀ v : E3,
      ‖(show E3 →L[ℝ] ℝ² from mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) gη y) v -
        (show E3 →L[ℝ] ℝ² from mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) η y) v‖ ≤
        max H 0 * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner y v v) := by
    intro y hy v
    have hy' : y ∈ circleChartDomain P i := hy
    refine (hder i y hy'.1 (by linarith [hy'.2]) v).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  have hQbase := isCompact_circleSlab P i (a := 401 / 100) (by norm_num)
  have hQset : {y | y ∈ U ∧ ‖η y‖ ≤ 401 / 100 * 1} =
      {y | y ∈ ball i.1 (200 * ρ i.1) ∧
        ‖cgpCoord P.toLocalChartFamily P.zero (.inl i) y‖ ≤ 401 / 100} := by
    ext x
    constructor
    · rintro ⟨hxU, hxa⟩
      have hx : x ∈ circleChartDomain P i := hxU
      exact ⟨hx.1, by simpa only [mul_one] using hxa⟩
    · rintro ⟨hx, hxa⟩
      exact ⟨⟨hx, by linarith⟩, by simpa only [mul_one] using hxa⟩
  rw [← hQset] at hQbase
  obtain ⟨φ⟩ := nonempty_homeomorph_level_on_open hU hη hg le_rfl (by linarith) hgη
    (fun y v => Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner y v v)) (le_max_right _ _) hcK hright hDg hQbase
  have hconn0base := isConnected_circleLevel P i (a := a) (by linarith)
  have hconn0set : {p | p ∈ U ∧ η p = a} =
      {p | p ∈ ball i.1 (200 * ρ i.1) ∧
        cgpCoord P.toLocalChartFamily P.zero (.inl i) p = a} := by
    ext x
    constructor
    · rintro ⟨hxU, hxa⟩
      have hx : x ∈ circleChartDomain P i := hxU
      exact ⟨hx.1, hxa⟩
    · rintro ⟨hx, hxa⟩
      exact ⟨⟨hx, by rw [hxa]; linarith⟩, hxa⟩
  rw [← hconn0set] at hconn0base
  have hconn0' : ConnectedSpace {p // p ∈ U ∧ η p = a} :=
    isConnected_iff_connectedSpace.mp hconn0base
  have hconn1' : ConnectedSpace {p // p ∈ U ∧ gη p = a} :=
    φ.connectedSpace_iff.mp hconn0'
  exact ⟨⟨φ⟩, isConnected_iff_connectedSpace.mpr hconn1', hconn0base⟩

end StageChain

end DifferentialGeometry.Geometry.Collapse
