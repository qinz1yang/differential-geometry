module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainCaps
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainSlots
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChain
public import DifferentialGeometry.Geometry.Collapse.Fibration.EdgePlaneApproximation
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageFirstScale
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageNearApplications

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem exists_chainStrategy (K : ℕ) (U : ClosedStaticThresholds (earlyDataShared K)) :
    ∃ U' : ClosedStaticThresholds (earlyDataShared K), ClosedStaticStrategyRefines U' U ∧
      ∀ T : ClosedStaticThresholds (earlyDataShared K), ClosedStrategyBelow T U' →
      ∀ R : ClosedStaticRegister (earlyDataShared K) T,
      ∀ {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
        {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
        {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Kf : ℕ} {δ εr Λz : ℝ}
        (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ R.later.scale.Λ R.β R.later.excl.Δ
          R.later.err.co.qs Kf R.later.err.co.qe R.later.err.bd.μ R.later.split.b R.later.err.s
          R.later.err.wk.b' R.later.err.wk.s' R.later.err.co.ε R.later.circle.γc
          R.later.circle.βc R.later.Lmax R.later.err.bd.τ R.later.circle.γ δ εr
          R.later.err.co.e₀ R.later.split.T₀ R.later.split.V R.later.err.co.ve R.later.err.co.ζ
          Λz),
        0 ≤ εr → εr < R.later.err.co.ε₀ →
        20 * Λz ≤ T.T₀Low R.stage R.later.circle R.later.excl R.later.err R.later.scale
          R.later.split.b R.later.split.β₁ →
        ∀ sel : Fin 3 → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X,
        (∀ st, ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero st,
          cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero st)
            (sel st x) = x) →
        ∃ C : StageChain P.toLocalChartAtlas K
            (fun j => (earlyDataShared K).Ξ j (R.stage.Γ j)) R.stage.Γ R.stage.Sig R.stage.e
            R.stage.c (stageCwAt R.stage),
          C.sel = sel := by
  classical
  have hfirst := fun (st : ClosedStage (earlyDataShared K)) (ν : ℝ) (hν : 0 < ν)
      (hν1 : ν < 1) =>
    first_test_pps (st.chain_ranges 0).1 (st.chain_ranges 0).2.1
      (st.chain_ranges 0).2.2.1 (st.chain_ranges 0).2.2.2.1
      (st.chain_ranges 0).2.2.2.2.1 (st.chain_ranges 0).2.2.2.2.2.1
      (st.chain_ranges 0).2.2.2.2.2.2.1 (st.chain_ranges 0).2.2.2.2.2.2.2.1 hν hν1
  choose! σf hσ hσ1 hfirst' using hfirst
  choose! η₂f γ₀f ηcf θf hη₂ hγ₀ hηc hθ hθ1 hrow1 using hfirst'
  choose! η₁f hη₁ hrow1' using hrow1
  have hedge := fun (st : ClosedStage (earlyDataShared K)) (Δ β₂ : ℝ) (hΔ : 1 ≤ Δ)
      (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1 / 1000000) =>
    edge_test_pp (Γ := st.Γ 1) (Sg := st.Sig 1) (eg := st.e 1) hΔ hβ₂ hβ₂1
      ⟨(st.chain_ranges 1).1, (st.chain_ranges 1).2.1⟩ (st.chain_ranges 1).2.2.1
      (lt_min (st.chain_ranges 1).2.2.2.1 (st.chain_ranges 1).2.2.2.2.1)
      (st.chain_ranges 1).2.2.2.2.2.1
      (lt_min (st.chain_ranges 1).2.2.2.2.2.2.1
        (lt_min (st.chain_ranges 1).2.2.2.2.2.2.2.1
          (st.chain_ranges 1).2.2.2.2.2.2.2.2.1))
  choose! Lc₁f η₀₁f hLc₁ hη₀₁ hrowE using hedge
  have hslim := fun (st : ClosedStage (earlyDataShared K)) (Δ β₂ : ℝ) (hΔ : 1 ≤ Δ)
      (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1) =>
    slim_test_pp (Γ := st.Γ 2) (sg := st.Sig 2) (eg := st.e 2) hΔ hβ₂ hβ₂1
      (st.chain_ranges 2).1 (st.chain_ranges 2).2.1 (st.chain_ranges 2).2.2.1
      (st.chain_ranges 2).2.2.2.1 (st.chain_ranges 2).2.2.2.2.1
      (st.chain_ranges 2).2.2.2.2.2.1 (st.chain_ranges 2).2.2.2.2.2.2.1
      (st.chain_ranges 2).2.2.2.2.2.2.2.1
  choose! θsf hθs hθs1 Lc₂f η₀₂f hLc₂ hη₀₂ hrowS using hslim
  refine ⟨U.withChainCaps σf η₂f γ₀f ηcf θf η₁f Lc₁f η₀₁f θsf Lc₂f η₀₂f,
    U.withChainCaps_refines _ _ _ _ _ _ _ _ _ _ _, ?_⟩
  intro T hT R X _ _ _ _ g hmetric ρ hρ Kf δ εr Λz P hεr0 hεr hΛz sel hsel
  have hβ₃ := R.later.β₃_pos
  have hβ₃1 : R.later.excl.β₃ < 1 :=
    R.later.β₃_lt.trans_le (hT.threshold_le_threeSplittingExclusionThreshold.trans (min_le_right _ _))
  have hν : 0 < R.later.excl.β₃ / 3 := by positivity
  have hν1 : R.later.excl.β₃ / 3 < 1 := by linarith only [hβ₃1]
  have hΔ0 := R.later.Δ_pos
  have hΔbig : 10 ^ 6 < R.later.excl.Δ := (le_max_left _ _).trans_lt R.later.Δ_gt
  have hΔ1200 : 1200 ≤ R.later.excl.Δ := by linarith only [hΔbig]
  have hΔ1 : 1 ≤ R.later.excl.Δ := by linarith only [hΔbig]
  have hβ₂ := R.later.β₂_pos
  have hβ₂a : R.later.excl.β₂ < 1 / 1000000 := by
    have := R.later.β₂_lt_audit
    norm_num at this ⊢
    exact this
  have hβ₂1 : R.later.excl.β₂ < 1 := by linarith only [hβ₂a]
  have hσR := hσ R.stage _ hν hν1
  obtain ⟨-, hσβ, hηβ, hγγ, hγcγ, hγc1, hβcη, herr, hμc, hbη, hβ₁η, hσT, hL₁T, hL₂T⟩ :=
    ClosedStaticRegister.chainCaps hT R hσR (hη₂ R.stage _ hν hν1) (hγ₀ R.stage _ hν hν1)
      (hηc R.stage _ hν hν1) (hθ R.stage _ hν hν1) (hη₁ R.stage _ hν hν1 _ hΔ1200)
      (hη₀₁ R.stage _ _ hΔ1 hβ₂ hβ₂a) (hθs R.stage _ _ hΔ1 hβ₂ hβ₂1)
      (hη₀₂ R.stage _ _ hΔ1 hβ₂ hβ₂1)
  obtain ⟨hqe1, hqeθ, -, hqeE, -, -, -, -, -, -, -⟩ :=
    lt_of_lt_chainErrCap (herr R.later.err.co.qe (by simp))
  obtain ⟨-, hqsθ, -, hqsE, -, -, -, hqsS, -, -, -⟩ :=
    lt_of_lt_chainErrCap (herr R.later.err.co.qs (by simp))
  obtain ⟨-, -, hveθ, -, hveE, -, -, -, hveS, -, -⟩ :=
    lt_of_lt_chainErrCap (herr R.later.err.co.ve (by simp))
  obtain ⟨hε1, -, -, -, -, -, -, -, -, -, -⟩ :=
    lt_of_lt_chainErrCap (herr R.later.err.co.ε (by simp))
  obtain ⟨-, hζθ, -, hζE, -, hζΔ, -, hζS, -, hζΔ', -⟩ :=
    lt_of_lt_chainErrCap (herr R.later.err.co.ζ (by simp))
  obtain ⟨-, -, hε₀θ, -, -, -, hε₀E, -, -, -, hε₀S⟩ :=
    lt_of_lt_chainErrCap (herr R.later.err.co.ε₀ (by simp))
  obtain ⟨hμθ, hμE⟩ := mul_lt_of_lt_chainSectionCap hΔ0 hμc
  have hΛ : 0 ≤ R.later.scale.Λ := R.later.Λ_pos.le
  have hμ : R.later.err.bd.μ ≤ 1 / 100 := by linarith only [R.later.μ_lt_hundred_millionth]
  have hτ : R.later.err.bd.τ ≤ 1 / 100 := by linarith only [R.later.τ_lt_hundred_millionth]
  have h4 : 1000000 * R.later.excl.Δ * R.later.scale.Λ < 1 / 100000 := by
    have h := R.later.regScale_L
    unfold closedLongLength at h
    norm_num at h ⊢
    linarith only [h]
  have hT₀ : 1600 * (1000000 * R.later.excl.Δ) ≤ R.later.split.T₀ := by
    have h := R.later.longLength_le_T₀
    unfold closedLongLength at h
    norm_num at h ⊢
    linarith only [h]
  have hTV := R.later.T₀_le_V
  have hVL := R.later.four_hundred_mul_V_lt_Lmax
  have hT₀p := R.later.T₀_pos
  have hT₀L : R.later.split.T₀ ≤ R.later.Lmax := by linarith only [hTV, hVL, hT₀p]
  have h5 : 4 * (10 + 2 * (2000000 * R.later.excl.Δ) + R.later.excl.Δ / 3) ≤ R.later.Lmax := by
    linarith only [hΔ1, hT₀, hT₀L]
  have he₀ := R.later.e₀_lt_fortieth
  have hΛzT : 20 * Λz ≤ R.later.split.T₀ := hΛz.trans ((le_max_right _ _).trans R.later.T₀_ge)
  have hεrε₀ := hεr
  have h31 : 1000 * tcpGraphConst * R.later.excl.Δ * R.later.scale.Λ < R.stage.e 0 := by
    have h := R.later.regScale_e
    have hC : (0 : ℝ) < tcpGraphConst := lt_of_lt_of_le one_pos one_le_tcpGraphConst
    have hC' : (earlyDataShared K).C 0 = tcpGraphConst := rfl
    rw [hC', lt_div_iff₀ (by positivity)] at h
    linarith only [h]
  have hβ3 : 3 * (R.later.excl.β₃ / 3) ≤ R.β 3 := by
    rw [R.β_three]
    linarith only
  have hβ3' : R.β 3 < 1 := by rw [R.β_three]; exact hβ₃1
  have hβ2σ : 3 * R.β 2 ≤ σf R.stage (R.later.excl.β₃ / 3) := by rw [R.β_two]; exact hσβ
  have hβ2η : R.β 2 ≤ η₂f R.stage (R.later.excl.β₃ / 3) := by rw [R.β_two]; exact hηβ
  have hβ1η₁ : R.β 1 ≤ η₁f R.stage (R.later.excl.β₃ / 3) R.later.excl.Δ := by
    rw [R.β_one]; exact (hβ₁η.trans_le (min_le_left _ _)).le
  have hβ1η₀₁ : R.β 1 ≤ η₀₁f R.stage R.later.excl.Δ R.later.excl.β₂ := by
    rw [R.β_one]; exact (hβ₁η.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have hβ1η₀₂ : R.β 1 ≤ η₀₂f R.stage R.later.excl.Δ R.later.excl.β₂ := by
    rw [R.β_one]; exact (hβ₁η.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
  have hs6 : R.later.err.s < 1 / 1000000 := by
    have := R.later.s_lt_audit
    norm_num at this ⊢
    exact this
  obtain ⟨plane₀, hp₀⟩ := hrow1' R.stage _ hν hν1 _ hΔ1200 P hΛ hμ hτ h4 h5 he₀ hT₀
    R.later.ε_pos.le hε1.le R.later.qe_pos.le hqeθ.le hμθ.le hβ3 hβ3' hβ2σ hβ2η hγγ
    R.later.γc_pos hγcγ hβcη (hbη.trans_le (min_le_left _ _)).le hβ1η₁ R.later.qs_pos hqsθ.le
    hveθ.le R.later.ζ_pos hζθ.le (hεr.trans hε₀θ).le hΛzT
    (hσT.trans hT₀L) h31
  obtain ⟨plane₁, hp₁⟩ := hrowE R.stage _ _ hΔ1 hβ₂ hβ₂a X g hmetric ρ hρ R.later.scale.Λ R.β
    R.later.err.co.qs Kf R.later.err.co.qe R.later.err.bd.μ R.later.split.b R.later.err.s
    R.later.err.wk.b' R.later.err.wk.s' R.later.err.co.ε R.later.circle.γc R.later.circle.βc
    R.later.Lmax R.later.err.bd.τ R.later.circle.γ δ εr R.later.err.co.e₀ R.later.split.T₀
    R.later.split.V R.later.err.co.ve R.later.err.co.ζ Λz P
    (hbη.trans_le (min_le_right _ _)).le hs6 hβ1η₀₁ (hL₁T.trans hT₀L) hΛ h4 hμ hτ hqeE.le hμE
    R.later.qs_pos hqsE.le hveE he₀
    hT₀ hΛzT R.later.ζ_pos hζE.le hζΔ.le (hεr.trans hε₀E)
  obtain ⟨plane₂, hp₂⟩ := hrowS R.stage _ _ hΔ1 hβ₂ hβ₂1 X g hmetric ρ hρ R.later.scale.Λ R.β
    R.later.err.co.qs Kf R.later.err.co.qe R.later.err.bd.μ R.later.split.b R.later.err.s
    R.later.err.wk.b' R.later.err.wk.s' R.later.err.co.ε R.later.circle.γc R.later.circle.βc
    R.later.Lmax R.later.err.bd.τ R.later.circle.γ δ εr R.later.err.co.e₀ R.later.split.T₀
    R.later.split.V R.later.err.co.ve R.later.err.co.ζ Λz P
    R.β_two hβ1η₀₂ (hL₂T.trans hT₀L) hΛ h4 he₀ hT₀ hΛzT R.later.qs_pos hqsS hveS
    R.later.ζ_pos hζS hζΔ' (hεr.trans hε₀S)
  have he8 : R.later.err.co.e₀ ≤ 1 / 8 := by linarith only [he₀]
  have O₀ := (R.stage.stageOutput 0 P hΛ hΔ1 hμ hτ he8 h4 (sel 0) (hsel 0) plane₀
    (fun x hx => (hp₀.1 x hx).1) (hp₀.2.1 (sel 0) (hsel 0))).some
  have O₁ := (R.stage.stageOutput 1 P hΛ hΔ1 hμ hτ he8 h4 (sel 1) (hsel 1) plane₁
    (fun x hx => (hp₁.1 x hx).1) (hp₁.2.1 (sel 1) (hsel 1))).some
  have O₂ := (R.stage.stageOutput 2 P hΛ hΔ1 hμ hτ he8 h4 (sel 2) (hsel 2) plane₂
    (fun x hx => (hp₂.1 x hx).1) (hp₂.2.1 (sel 2) (hsel 2))).some
  have hεr1 : εr ≤ 1 := by
    have := R.later.ε₀_lt.trans_le (min_le_left _ _)
    linarith only [hεr, this]
  let Plane := (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      Submodule ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
  let T0 : Plane → Prop := fun q0 =>
    ((∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
      Module.finrank ℝ (q0 x) = gafStageDim 0 ∧
        q0 x ≤ gafStageQ P.toLocalChartFamily P.zero 0) ∧
    (∀ sel' : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X,
      (∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 0,
        cgpProjMap P.toLocalChartFamily P.zero
          (gafStageTags P.toLocalChartFamily P.zero 0) (sel' x) = x) →
      ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
        hausdorffEDist (gafCloudEnlarged P.toLocalChartFamily P.zero 0 ∩
            ball x (R.stage.Sig 0 * ρ (sel' x) / R.stage.Γ 0))
          ((AffineSubspace.mk' x (q0 x) :
              Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) ∩
            ball x (R.stage.Sig 0 * ρ (sel' x) / R.stage.Γ 0)) ≤ ENNReal.ofReal (R.stage.Γ 0 * (R.stage.Sig 0 * ρ (sel' x)))) ∧
    (∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
      ∃ i : P.toLocalChartFamily.circle.finite_centres.toFinset,
      ∀ q, cgpGlobalMap P.toLocalChartFamily P.zero q = x →
      let Pq := (q0 x).orthogonalProjectionOnto.comp ((ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3)
        (cgpGlobalMap P.toLocalChartFamily P.zero) q)
      Function.Surjective Pq ∧
      (∀ v, ‖(ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) q v -
          (Pq v : DifferentialGeometry.Geometry.Metric.BlockSpace _)‖ ≤ R.stage.e 0 * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v)) ∧
      (∀ v, (∀ k, Pq k = 0 → g.inner q v k = 0) →
        1 / 2 * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v) ≤ ‖Pq v‖) ∧
      ∀ v, ‖Pq v‖ ≤ 3 * tcpGraphConst * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v)) ∧
    (∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
      q0 x ≤ LinearMap.ker ((blockMarkerCLM
        (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (cgpScaleTag P.toLocalChartFamily P.zero) :
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
        DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ)) ∧
    (∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0, ∀ q,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0) q =
        x →
      ∀ a : RetainedMarkerIndex P.toLocalChartFamily,
        ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 5 →
        q0 x ≤ LinearMap.ker ((blockMarkerCLM
          (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero a) :
            DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ)))
  let T1 : Plane → Prop := fun q1 =>
    ((∀ x ∈ gafCloud P.toLocalChartFamily P.zero 1,
      Module.finrank ℝ (q1 x) = gafStageDim 1 ∧
        q1 x ≤ gafStageQ P.toLocalChartFamily P.zero 1) ∧
    (∀ sel' : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X,
      (∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 1,
        cgpProjMap P.toLocalChartFamily P.zero
          (gafStageTags P.toLocalChartFamily P.zero 1) (sel' x) = x) →
      ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 1,
        hausdorffEDist (gafCloudEnlarged P.toLocalChartFamily P.zero 1 ∩
            ball x (R.stage.Sig 1 * ρ (sel' x) / R.stage.Γ 1))
          ((AffineSubspace.mk' x (q1 x) :
              Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) ∩
            ball x (R.stage.Sig 1 * ρ (sel' x) / R.stage.Γ 1)) ≤ ENNReal.ofReal (R.stage.Γ 1 * (R.stage.Sig 1 * ρ (sel' x)))) ∧
    (∀ x ∈ gafCloud P.toLocalChartFamily P.zero 1, ∃ i ∈ P.edge.centres,
      ∀ q : X,
      cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) q = x →
        (∀ w : TangentSpace 𝓘(ℝ, E3) q, (ρ i)⁻¹ ^ 2 * g.inner q w w = 1 →
          ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
              (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w -
            (q1 x).starProjection
              ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w)‖ < R.stage.e 1) ∧
        (∀ w : TangentSpace 𝓘(ℝ, E3) q, (ρ i)⁻¹ ^ 2 * g.inner q w w = 1 →
          ‖(q1 x).starProjection
              ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w)‖ ≤ 3 * egpGraphConst) ∧
        (∃ w₀ : TangentSpace 𝓘(ℝ, E3) q, (ρ i)⁻¹ ^ 2 * g.inner q w₀ w₀ = 1 ∧
          1 / 2 ≤ ‖(q1 x).starProjection ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3)
                (cgpProjMap P.toLocalChartFamily P.zero
                  (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w₀)‖) ∧
        (∀ k ∈ q1 x, ∃ w : TangentSpace 𝓘(ℝ, E3) q,
            (q1 x).starProjection
              ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w) = k)) ∧
    (∀ x ∈ gafCloud P.toLocalChartFamily P.zero 1, ∀ q,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 1) q =
        x →
      ∀ a : RetainedMarkerIndex P.toLocalChartFamily,
        ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 5 →
        q1 x ≤ LinearMap.ker ((blockMarkerCLM
          (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero a) :
            DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ)))
  let T2 : Plane → Prop := fun q2 =>
    ((∀ x ∈ gafCloud P.toLocalChartFamily P.zero 2,
      Module.finrank ℝ (q2 x) = gafStageDim 2 ∧
        q2 x ≤ gafStageQ P.toLocalChartFamily P.zero 2) ∧
    (∀ sel' : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X,
      (∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 2,
        cgpProjMap P.toLocalChartFamily P.zero
          (gafStageTags P.toLocalChartFamily P.zero 2) (sel' x) = x) →
      ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 2,
        hausdorffEDist (gafCloudEnlarged P.toLocalChartFamily P.zero 2 ∩
            ball x (R.stage.Sig 2 * ρ (sel' x) / R.stage.Γ 2))
          ((AffineSubspace.mk' x (q2 x) :
              Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) ∩
            ball x (R.stage.Sig 2 * ρ (sel' x) / R.stage.Γ 2)) ≤ ENNReal.ofReal (R.stage.Γ 2 * (R.stage.Sig 2 * ρ (sel' x)))) ∧
    (∀ x ∈ gafCloud P.toLocalChartFamily P.zero 2,
      ∃ i : P.toLocalChartFamily.slim.finite_centres.toFinset,
      ∀ q, cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) q =
        x →
      let Pq := (q2 x).orthogonalProjectionOnto.comp ((ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3)
        (cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero)) q)
      Function.Surjective Pq ∧
      (∀ v, ‖(ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
          (cgpSlimProjectionTags P.toLocalChartFamily P.zero)) q v - (Pq v : DifferentialGeometry.Geometry.Metric.BlockSpace _)‖ ≤
        R.stage.e 2 * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v)) ∧
      (∀ v, (∀ k, Pq k = 0 → g.inner q v k = 0) →
        1 / 2 * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v) ≤ ‖Pq v‖) ∧
      ∀ v, ‖Pq v‖ ≤ 3 * sgpGraphBound * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v)) ∧
    (∀ x ∈ gafCloud P.toLocalChartFamily P.zero 2, ∀ q,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 2) q =
        x →
      ∀ a : RetainedMarkerIndex P.toLocalChartFamily,
        ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 5 →
        q2 x ≤ LinearMap.ker ((blockMarkerCLM
          (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero a) :
            DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ)))
  let planeF : Fin 3 → Plane := ![plane₀, plane₁, plane₂]
  refine ⟨({
    sel := by
      exact sel
    plane := by
      exact planeF
    conditions := {
      std := by
        exact ⟨hΛ, hΔ1, hμ, hτ, h4, h5, he₀, hT₀, R.later.qs_pos.le,
          R.later.qs_le_hundredth,
          ⟨R.later.qe_pos.le, R.later.qe_lt_one.le⟩, ⟨R.later.γc_pos.le, hγc1⟩,
          ⟨hεr0, hεr1⟩⟩
      numbers := by
        exact R.stage.chain_numbers
      hsel := by
        exact hsel
      test0 := Eq.ndrec (motive := T0) hp₀ (show plane₀ = planeF 0 from rfl)
      test1 := Eq.ndrec (motive := T1) hp₁ (show plane₁ = planeF 1 from rfl)
      test2 := Eq.ndrec (motive := T2) hp₂ (show plane₂ = planeF 2 from rfl)
    }
    slot := by
      exact fun st => match st with
        | ⟨0, _⟩ => .active O₀
        | ⟨1, _⟩ => .active O₁
        | ⟨2, _⟩ => .active O₂
        | ⟨k + 3, hk⟩ => absurd hk (by omega)
  } : StageChain P.toLocalChartAtlas K
      (fun j => (earlyDataShared K).Ξ j (R.stage.Γ j)) R.stage.Γ R.stage.Sig R.stage.e
      R.stage.c (stageCwAt R.stage)), rfl⟩

end DifferentialGeometry.Geometry.Collapse
