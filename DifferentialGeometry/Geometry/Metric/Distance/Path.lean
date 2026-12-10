module

public import DifferentialGeometry.Geometry.Comparison.DistanceHessianLocal
public import DifferentialGeometry.Analysis.Calculus.Derivative.Curve
public import DifferentialGeometry.Geometry.Metric.PathApproximation
public import DifferentialGeometry.Geometry.Metric.PathLength
public import DifferentialGeometry.Topology.Manifold.Background

public section

set_option autoImplicit false

noncomputable section

open Bundle Set Manifold MeasureTheory Filter Topology
open DifferentialGeometry.Analysis.Calculus
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem exists_riemannianEDistOf_lt_of_lt_add [T2Space M] (g : SmoothRiemannianMetric I M)
    {x z : M} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h : riemannianEDistOf (I := I) g x z < ENNReal.ofReal (r₁ + r₂)) :
    ∃ w, riemannianEDistOf (I := I) g x w < ENNReal.ofReal r₁ ∧
      riemannianEDistOf (I := I) g w z < ENNReal.ofReal r₂ := by
  by_cases hxz : riemannianEDistOf (I := I) g x z < ENNReal.ofReal r₁
  · refine ⟨z, hxz, ?_⟩
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr₂
  rw [not_lt] at hxz
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := exists_lt_of_edistOf_lt g h
  set L := metricPathELength (I := I) g γ 0 1 with hL
  have hLtop : L ≠ ⊤ := ne_top_of_lt hlen
  have hLr : L.toReal < r₁ + r₂ := by
    have h' := (ENNReal.toReal_lt_toReal hLtop ENNReal.ofReal_ne_top).mpr hlen
    rwa [ENNReal.toReal_ofReal (by linarith)] at h'
  set m : ℝ := max (L.toReal - r₂) 0 with hm
  have hmr : m < r₁ := max_lt (by linarith) hr₁
  set c : ℝ := (m + r₁) / 2 with hc
  have hc0 : 0 ≤ c := by
    have : 0 ≤ m := le_max_right _ _
    rw [hc]
    linarith
  have hcr₁ : c < r₁ := by
    rw [hc]
    linarith
  have hcL : L.toReal - r₂ < c := by
    have : L.toReal - r₂ ≤ m := le_max_left _ _
    rw [hc]
    linarith
  have hcont : ContinuousOn (fun s => riemannianEDistOf (I := I) g x (γ s)) (Icc 0 1) :=
    (DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist g x).comp_continuousOn hγ.continuousOn
  have hmem : ENNReal.ofReal c ∈ Icc (riemannianEDistOf (I := I) g x (γ 0))
      (riemannianEDistOf (I := I) g x (γ 1)) := by
    rw [hγ0, hγ1, riemannianEDistOf_self]
    exact ⟨bot_le, (ENNReal.ofReal_le_ofReal hcr₁.le).trans hxz⟩
  obtain ⟨s, hs, hsc⟩ := intermediate_value_Icc zero_le_one hcont hmem
  refine ⟨γ s, ?_, ?_⟩
  · change riemannianEDistOf (I := I) g x (γ s) = _ at hsc
    rw [hsc]
    exact (ENNReal.ofReal_lt_ofReal_iff hr₁).mpr hcr₁
  · have h0 : riemannianEDistOf (I := I) g x (γ s) ≤ metricPathELength (I := I) g γ 0 s := by
      have h' := edistOf_le_metricPathELength g hs.1 (hγ.mono (Icc_subset_Icc le_rfl hs.2))
      rwa [hγ0] at h'
    have h1 : riemannianEDistOf (I := I) g (γ s) z ≤ metricPathELength (I := I) g γ s 1 := by
      have h' := edistOf_le_metricPathELength g hs.2 (hγ.mono (Icc_subset_Icc hs.1 le_rfl))
      rwa [hγ1] at h'
    have hadd : metricPathELength (I := I) g γ 0 s + metricPathELength (I := I) g γ s 1 = L := by
      let _ : RiemannianBundle (fun y : M => TangentSpace I y) := ⟨g.toRiemannianMetric⟩
      exact Manifold.pathELength_add (I := I) (γ := γ) hs.1 hs.2
    have hsum : ENNReal.ofReal c + riemannianEDistOf (I := I) g (γ s) z <
        ENNReal.ofReal c + ENNReal.ofReal r₂ := by
      calc
        _ ≤ metricPathELength (I := I) g γ 0 s + metricPathELength (I := I) g γ s 1 := by
          rw [← hsc]
          exact add_le_add h0 h1
        _ = L := hadd
        _ < ENNReal.ofReal (c + r₂) := by
          rw [← ENNReal.ofReal_toReal hLtop]
          exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
        _ = _ := ENNReal.ofReal_add hc0 hr₂.le
    exact (ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top).mp hsum


theorem ray_of_isometry {X : Type u} [PseudoEMetricSpace X] (dX : X → X → ℝ≥0∞)
    (hd : ∀ a b, edist a b = dX a b) {ρ : ℝ} (hρ : 0 < ρ) (g : C(Ico (0 : ℝ) ρ, X))
    (hg : Isometry g) (Rf : X → ℝ)
    (hblow : Tendsto (fun t => Rf (g t)) (comap (Subtype.val : Ico (0 : ℝ) ρ → ℝ) (𝓝 ρ)) atTop)
    (Nk : X → Prop)
    (hnk : ∀ᶠ t in comap (Subtype.val : Ico (0 : ℝ) ρ → ℝ) (𝓝 ρ), Nk (g t)) :
    ∃ γ : ℝ → X, (∀ t : Ico (0 : ℝ) ρ, γ t = g t) ∧ γ 0 = g ⟨0, le_rfl, hρ⟩ ∧
      (∀ t₁ ∈ Ico (0 : ℝ) ρ, ∀ t₂ ∈ Ico (0 : ℝ) ρ,
        dX (γ t₁) (γ t₂) = ENNReal.ofReal |t₁ - t₂|) ∧
      Tendsto (fun t => Rf (γ t)) (𝓝[<] ρ) atTop ∧
      ∃ t₀ : ℝ, 0 ≤ t₀ ∧ t₀ < ρ ∧ ∀ t ∈ Ico t₀ ρ, Nk (γ t) := by
  classical
  let γ : ℝ → X := fun t => if h : t ∈ Ico (0 : ℝ) ρ then g ⟨t, h⟩ else g ⟨0, le_rfl, hρ⟩
  have hγ : ∀ t : Ico (0 : ℝ) ρ, γ t = g t := fun t => by
    simp only [γ, Subtype.coe_prop, ↓reduceDIte, Subtype.coe_eta]
  refine ⟨γ, hγ, hγ ⟨0, le_rfl, hρ⟩, ?_, ?_, ?_⟩
  · intro t₁ h₁ t₂ h₂
    have e₁ : γ t₁ = g ⟨t₁, h₁⟩ := hγ ⟨t₁, h₁⟩
    have e₂ : γ t₂ = g ⟨t₂, h₂⟩ := hγ ⟨t₂, h₂⟩
    rw [e₁, e₂, ← hd, hg.edist_eq, edist_dist, Subtype.dist_eq, Real.dist_eq]
  · have hle : 𝓝[<] ρ ≤ map (Subtype.val : Ico (0 : ℝ) ρ → ℝ) (comap Subtype.val (𝓝 ρ)) := by
      rw [subtype_coe_map_comap]
      exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Ico_mem_nhdsLT hρ))
    refine Tendsto.mono_left ?_ hle
    rw [tendsto_map'_iff]
    exact hblow.congr fun t => by simp only [Function.comp_apply, hγ]
  · obtain ⟨U, hU, hUs⟩ := mem_comap.mp hnk
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨max 0 (ρ - ε / 2), le_max_left _ _, max_lt hρ (by linarith), ?_⟩
    intro t ht
    have ht0 : t ∈ Ico (0 : ℝ) ρ := ⟨(le_max_left _ _).trans ht.1, ht.2⟩
    have htU : t ∈ U := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [le_max_right 0 (ρ - ε / 2), ht.1, ht.2])
    have hN := hUs (show (⟨t, ht0⟩ : Ico (0 : ℝ) ρ) ∈ Subtype.val ⁻¹' U from htU)
    have e : γ t = g ⟨t, ht0⟩ := hγ ⟨t, ht0⟩
    rw [e]
    exact hN

section

open DifferentialGeometry.Topology.Manifold.Background

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem ray_continuousOn {LM : Type u} [TopologicalSpace LM] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace LM]
    [IsManifold ThreeModel ∞ LM] [T2Space LM] (gL : SmoothRiemannianMetric ThreeModel LM)
    {γ : ℝ → LM} {ρ : ℝ}
    (hγ : ∀ t₁ ∈ Ico (0 : ℝ) ρ, ∀ t₂ ∈ Ico (0 : ℝ) ρ,
      riemannianEDistOf gL (γ t₁) (γ t₂) = ENNReal.ofReal |t₁ - t₂|) :
    ContinuousOn γ (Ico (0 : ℝ) ρ) := by
  let _ : LocallyCompactSpace LM :=
    Manifold.locallyCompact_of_finiteDimensional (M := LM) ThreeModel
  let _ : Bundle.RiemannianBundle (TangentSpace ThreeModel : LM → Type _) :=
    ⟨gL.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace ThreeModel : LM → Type _) :=
    ⟨gL.inner, gL.contMDiff.continuous, fun _ _ _ => rfl⟩
  let _ : PseudoEMetricSpace LM := PseudoEMetricSpace.ofRiemannianMetric ThreeModel LM
  have hiso : Isometry (fun t : Ico (0 : ℝ) ρ => γ t) := by
    intro a b
    have h := hγ a a.2 b b.2
    change riemannianEDistOf gL (γ a) (γ b) = _
    rw [h, Subtype.edist_eq, edist_dist, Real.dist_eq]
  have hc : Continuous (fun t : Ico (0 : ℝ) ρ => γ t) := hiso.continuous
  exact continuousOn_iff_continuous_domRestrict.mpr hc

end

omit [FiniteDimensional ℝ E] in
theorem exists_path_lintegral_speed_lt_and_edist_lt_of_mem_closedBall
    (g : SmoothRiemannianMetric I M) {z y : M} {r eta : Real}
    (hr : 0 ≤ r) (heta : 0 < eta)
    (hy : y ∈ riemannianClosedBallOf (I := I) g z r) :
    ∃ gamma : Real → M, ContMDiff 𝓘(Real, Real) I 1 gamma ∧ gamma 0 = z ∧ gamma 1 = y ∧
      (∫⁻ tau in Set.Icc (0 : Real) 1, ENNReal.ofReal (Real.sqrt
        (g.inner (gamma tau) (mfderiv 𝓘(Real, Real) I gamma tau (realTangentOne tau))
          (mfderiv 𝓘(Real, Real) I gamma tau (realTangentOne tau))))) <
        ENNReal.ofReal (r + eta) ∧
      ∀ tau ∈ Set.Icc (0 : Real) 1,
        riemannianEDistOf (I := I) g z (gamma tau) < ENNReal.ofReal (r + eta) := by
  obtain ⟨gamma, hsm, h0, h1, hlen, hdist⟩ :=
    Geometry.Metric.exists_path_pathELength_lt_and_edist_lt_of_mem_closedBall
      (I := I) g hr heta hy
  refine ⟨gamma, hsm, h0, h1, ?_, hdist⟩
  have hIcc : (∫⁻ tau in Set.Icc (0 : Real) 1, ENNReal.ofReal (Real.sqrt
      (g.inner (gamma tau) (mfderiv 𝓘(Real, Real) I gamma tau (realTangentOne tau))
        (mfderiv 𝓘(Real, Real) I gamma tau (realTangentOne tau))))) =
      metricPathELength g gamma 0 1 := by
    rw [metricPathELength_eq]
    exact MeasureTheory.setLIntegral_congr Ioo_ae_eq_Icc.symm
  rw [hIcc]
  exact hlen

omit [FiniteDimensional ℝ E] in
theorem exists_clipped_path (g : SmoothRiemannianMetric I M) {x y : M} {r : ℝ≥0∞}
    (h : riemannianEDistOf g x y < r) :
    ∃ γ : ℝ → M, γ 0 = x ∧ γ 1 = y ∧
      ContMDiff 𝓘(ℝ, ℝ) I 1 γ ∧
      (∀ s, γ s = γ (projIcc (0 : ℝ) 1 zero_le_one s)) ∧
      metricPathELength g γ 0 1 < r := by
  exact DifferentialGeometry.exists_clipped_path_of_edist_lt (I := I) g h

omit [FiniteDimensional ℝ E] in
theorem path_mem_riemannianBallOf (g : SmoothRiemannianMetric I M) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) {R : ℝ}
    (hshort : metricPathELength g γ 0 1 < ENNReal.ofReal R) {z : ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1) :
    γ z ∈ riemannianBallOf g (γ 0) R := by
  have hd := edistOf_le_metricPathELength g hz.1
    (hγ.contMDiffOn.mono (Icc_subset_Icc le_rfl hz.2))
  exact (hd.trans (metricPathELength_mono _ γ le_rfl hz.2)).trans_lt hshort

end DifferentialGeometry
