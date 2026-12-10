module

public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainMarkerPlateaus
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainCircleCharts
public import DifferentialGeometry.Geometry.Collapse.Fibration.CircleGramExternal
public import DifferentialGeometry.Geometry.Collapse.Fibration.CircleSlimDerivativeBounds
public import DifferentialGeometry.Geometry.Collapse.Fibration.OriginalSlabs
public import DifferentialGeometry.Geometry.Metric.WholeFiberLevelTypeNu

open DifferentialGeometry.Geometry.Metric

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Metric

namespace DifferentialGeometry.Geometry.Collapse

section
noncomputable section


local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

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
  have hz : a ∈ DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallOpens (F := ℝ²) 100 := DifferentialGeometry.Topology.FiberBundle.mem_normedBallOpens_iff.mpr ha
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

end

end


local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

theorem isOpen_circleRatio (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s
    b' s' ε γc βc Lmax τ γ δ εr e T V) : IsOpen (circleRatio P) := by
  refine isOpen_iUnion fun i => ?_
  exact (isOpen_lt continuous_const (blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily
      P.zero => ℝ²) (.inl i)).continuous).inter
    (isOpen_lt (blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inl i)).continuous.norm (continuous_const.mul (blockMarkerCLM
        (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i)).continuous))

namespace StageChainWithPlanes

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem mem_circleBase (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (i : P.toLocalChartFamily.circle.finite_centres.toFinset) {p : X}
    (hp : p ∈ circleChartDomain P.toLocalChartAtlas i) :
    (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p) ∈
      C.toChain.finalBase 0 ∩ markedCondition (gafCircleVector P.toLocalChartAtlas i)
        (gafCircleMarker P.toLocalChartAtlas i) (ρ i.1) 1 := by
  rw [C.toChain.finalBase_inter_circle i, C.toChain.factor 0 p]
  exact ⟨_, C.toChain.circle_mem_patch_of_domain5 i hp.1 hp.2, rfl⟩

theorem circle_onto (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (w : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hw : w ∈ C.toChain.finalBase 0) :
    ∃ p, (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p) = w := by
  obtain ⟨w₀, hw₀, rfl⟩ := hw
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hw₀
  obtain ⟨p, -, hp⟩ := (C.toChain.circle_chart_one_sheet C.rough j).2.1 w₀ hj
  exact ⟨p, by rw [C.toChain.factor 0 p, hp]⟩

theorem circle_whole_fibre (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) (hc : c 2 < 1 / 1000)
    (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10)
    (w : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hW : w ∈ C.toChain.finalBase 0)
    (i : P.toLocalChartFamily.circle.finite_centres.toFinset)
    (hm : 9 / 10 * ρ i.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inl i) w)
    (hr : ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i) w‖ <
      4 * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i) w) :
    ‖(ρ i.1)⁻¹ • blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i) w‖
        < 4 ∧
      (fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p)) ⁻¹' {w} =
        {p | p ∈ circleChartDomain P.toLocalChartAtlas i ∧ C.toChain.circleChartCoord i p =
          (ρ i.1)⁻¹ • blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
            (.inl i) w} ∧
      Nonempty ((fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection
          (C.toChain.E p)) ⁻¹' {w} ≃ₜ
        {p | p ∈ circleChartDomain P.toLocalChartAtlas i ∧
          cgpCoord P.toLocalChartFamily P.zero (.inl i) p =
            (ρ i.1)⁻¹ • blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
              (.inl i) w}) ∧
      IsConnected ((fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection
        (C.toChain.E p)) ⁻¹' {w}) := by
  let projected : X → BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) :=
    fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p)
  let q : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → ℝ² :=
    fun y => (ρ i.1)⁻¹ • blockVectorCLM
      (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i) y
  have hri := hρ i.1
  have hπ : ∀ y, (gafStageQ P.toLocalChartFamily P.zero 0).starProjection y = y :=
    gafStageQ_zero_starProjection P.toLocalChartAtlas
  have hY : ∀ p, projected p = w → p ∈ circleChartDomain P.toLocalChartAtlas i := by
    intro p hp
    have hpE : C.toChain.E p = w := (hπ _).symm.trans hp
    have h1 : (1 - (1 : ℝ)) • cgpGlobalMap P.toLocalChartFamily P.zero p +
        (1 : ℝ) • C.toChain.E p = w := by
      simpa only [sub_self, zero_smul, zero_add, one_smul] using hpE
    obtain ⟨hpi, hη, -⟩ := C.toChain.circle hc i p 1 ⟨zero_le_one, le_rfl⟩
      (h1.symm ▸ hm) (h1.symm ▸ hr.le)
    exact ⟨hpi, by linarith only [hη]⟩
  obtain ⟨p₀, hp₀⟩ := C.circle_onto w hW
  have hY₀ := hY p₀ hp₀
  have hv : blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i) w =
      ρ i.1 := by
    have hpE : w = C.toChain.E p₀ := hp₀.symm.trans (hπ _)
    exact (congrArg (blockMarkerCLM
      (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i)) hpE).trans
      (C.first_plateau i hY₀.1 (by linarith only [hY₀.2]))
  have ha : ‖q w‖ < 4 := by
    change ‖(ρ i.1)⁻¹ • blockVectorCLM
      (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i) w‖ < 4
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hri)]
    apply (inv_mul_lt_iff₀ hri).2
    exact hr.trans_eq ((congrArg (fun r : ℝ => 4 * r) hv).trans (mul_comm _ _))
  have hW₀ : w ∈ C.toChain.finalBase 0 ∩ markedCondition
      (gafCircleVector P.toLocalChartAtlas i) (gafCircleMarker P.toLocalChartAtlas i)
      (ρ i.1) 1 := hp₀ ▸ C.mem_circleBase i hY₀
  have hinj := (C.circleBase_chart i).2.1.injOn
  have heq : projected ⁻¹' {w} =
      {p | p ∈ circleChartDomain P.toLocalChartAtlas i ∧ q (projected p) = q w} := by
    apply Set.ext
    intro p
    constructor
    · intro hp
      exact ⟨hY p hp, congrArg q hp⟩
    · rintro ⟨hpY, hpa⟩
      exact hinj (C.mem_circleBase i hpY) hW₀ hpa
  obtain ⟨⟨φ⟩, hconn, -⟩ := C.toChain.circle_level hc hβ hd i ha
  exact ⟨ha, heq, ⟨(Homeomorph.setCongr heq).trans φ.symm⟩, heq.symm ▸ hconn⟩

theorem circle_submersion (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) (hc : c 2 < 1 / 1000)
    (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10)
    (i : P.toLocalChartFamily.circle.finite_centres.toFinset) (p : X)
    (hm : 9 / 10 * ρ i.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inl i) ((gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p)))
    (hr : ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i)
        ((gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p))‖ <
      4 * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i)
        ((gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p))) :
    p ∈ circleChartDomain P.toLocalChartAtlas i ∧
      Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) (C.toChain.circleChartCoord i) p) := by
  have hj := (Set.Finite.mem_toFinset _).mp i.2
  have hri := hρ i.1
  have hπ : ∀ y, (gafStageQ P.toLocalChartFamily P.zero 0).starProjection y = y :=
    gafStageQ_zero_starProjection P.toLocalChartAtlas
  rw [hπ] at hm hr
  have h1 : (1 - (1 : ℝ)) • cgpGlobalMap P.toLocalChartFamily P.zero p +
      (1 : ℝ) • C.toChain.E p = C.toChain.E p := by
    rw [sub_self, zero_smul, zero_add, one_smul]
  obtain ⟨hpi, hη, -⟩ := C.toChain.circle hc i p 1 ⟨zero_le_one, le_rfl⟩
    (by rw [h1]; exact hm) (by rw [h1]; exact hr.le)
  refine ⟨⟨hpi, by linarith only [hη]⟩, ?_⟩
  obtain ⟨H, hH, hder⟩ := C.toChain.circle_derivative
  have key := gram_right_inverse P.toLocalChartAtlas hβ hd hj hpi
  let _ := radialScaledBundle g (ρ i.1)⁻¹ (inv_pos.mpr hri)
  obtain ⟨-, R, hR, -, hR2⟩ := key
  refine surjective_of_right_inverse_perturbation_nu
    (show E3 →L[ℝ] ℝ² from mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²)
      (cgpCoord P.toLocalChartFamily P.zero (.inl i)) p)
    (show E3 →L[ℝ] ℝ² from mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) (C.toChain.circleChartCoord i) p)
    R hR (fun v => Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner p v v)) (c := max H 0) (K := 2)
    (fun w => ?_) (fun v => ?_) (le_max_right _ _) ?_
  · have hn := norm_tangent_radialScaled g hri p (R w)
    calc Real.sqrt _ = ‖R w‖ := hn.symm
      _ ≤ ‖R‖ * ‖w‖ := R.le_opNorm w
      _ ≤ 2 * ‖w‖ := mul_le_mul_of_nonneg_right hR2.le (norm_nonneg w)
  · refine (hder i p hpi (by linarith only [hη]) v).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  · have : max H 0 < 1 / 1000 := max_lt (hH.trans hc) (by norm_num)
    linarith only [this]

end StageChainWithPlanes

namespace StageChainWithAdjustmentBound

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} {cadj : ℝ}

theorem circleFiberBundle (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj)
    (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10) :
    IsOpen (circleRatio P.toLocalChartAtlas) ∧
    (∀ w ∈ C.toChain.finalBase 0,
      ∃ p, (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p) = w) ∧
    (∀ w ∈ C.toChain.finalBase 0 ∩ circleRatio P.toLocalChartAtlas,
      IsConnected ((fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection
        (C.toChain.E p)) ⁻¹' {w})) ∧
    ∀ (i : P.toLocalChartFamily.circle.finite_centres.toFinset) (p : X),
      9 / 10 * ρ i.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (.inl i) ((gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p)) →
      ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i)
          ((gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p))‖ <
        4 * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i)
          ((gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p)) →
      Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) (C.toChain.circleChartCoord i) p) := by
  refine ⟨isOpen_circleRatio _, fun w hw => C.toStageChainWithPlanes.circle_onto w hw,
    fun w hw => ?_, fun i p hm hr =>
      (C.toStageChainWithPlanes.circle_submersion C.c_two_lt hβ hd i p hm hr).2⟩
  obtain ⟨hW, hR⟩ := hw
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hR
  exact (C.toStageChainWithPlanes.circle_whole_fibre C.c_two_lt hβ hd w hW i hi.1
    hi.2).2.2.2

end StageChainWithAdjustmentBound

end DifferentialGeometry.Geometry.Collapse
