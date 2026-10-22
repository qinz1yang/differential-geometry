import DifferentialGeometry.Geometry.Fibration.ActualStageChainEGaf0405
import DifferentialGeometry.Geometry.Fibration.ActualStageChainEGaf05Circle
import DifferentialGeometry.Geometry.Fibration.ActualStageChainGaf07Level

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] LocalChartPackets.instMetricN LocalChartPackets.instChartedN
  LocalChartPackets.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

theorem isOpen_gaf07CircleRatio_GAFC (P : LocalChartPackets X g hmetric ρ hρ Λ β Δ σs K σc μ b s
    b' s' ε γc βc Lmax τ γ δ εr e T V) : IsOpen (gaf07CircleRatio_G47 P) := by
  refine isOpen_iUnion fun i => ?_
  exact (isOpen_lt continuous_const (blockMarkerCLM (V := fun _ : CGPTag P.toLocalChartFamily
      P.zero => ℝ²) (.inl i)).continuous).inter
    (isOpen_lt (blockVectorCLM (V := fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²)
      (.inl i)).continuous.norm (continuous_const.mul (blockMarkerCLM
        (V := fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²) (.inl i)).continuous))

namespace Gaf02ChainE

variable {P : LocalChartPacketsC14 X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem final_mem_circleBase_GAFC (C : Gaf02ChainE P Kj Ξ Γ S eg c cw)
    (i : P.toLocalChartFamily.circle.finite_centres.toFinset) {p : X}
    (hp : p ∈ gaf07CircleY_GAFC P.toLocalChartPackets i) :
    (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p) ∈
      C.toChain.finalBase_BAS 0 ∩ markedCondition_BPRE (gafCircleVector P.toLocalChartPackets i)
        (gafCircleMarker P.toLocalChartPackets i) (ρ i.1) 1 := by
  rw [C.toChain.finalBase_inter_circle_BAS i, C.toChain.final_factor_BAS 0 p]
  exact ⟨_, C.toChain.circle_mem_patch_of_domain5_BAS i hp.1 hp.2, rfl⟩

theorem gaf07_circle_onto_GAFC (C : Gaf02ChainE P Kj Ξ Γ S eg c cw)
    (w : BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²))
    (hw : w ∈ C.toChain.finalBase_BAS 0) :
    ∃ p, (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p) = w := by
  obtain ⟨w₀, hw₀, rfl⟩ := hw
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hw₀
  obtain ⟨p, -, hp⟩ := (C.toChain.cgp07_circle_BAS C.rough j).2.1 w₀ hj
  exact ⟨p, by rw [C.toChain.final_factor_BAS 0 p, hp]⟩

theorem gaf07_circle_whole_fibre_GAFC (C : Gaf02ChainE P Kj Ξ Γ S eg c cw) (hc : c 2 < 1 / 1000)
    (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10)
    (w : BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²))
    (hW : w ∈ C.toChain.finalBase_BAS 0)
    (i : P.toLocalChartFamily.circle.finite_centres.toFinset)
    (hm : 9 / 10 * ρ i.1 < blockMarkerCLM (V := fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²)
      (.inl i) w)
    (hr : ‖blockVectorCLM (V := fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²) (.inl i) w‖ <
      4 * blockMarkerCLM (V := fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²) (.inl i) w) :
    ‖(ρ i.1)⁻¹ • blockVectorCLM (V := fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²) (.inl i) w‖
        < 4 ∧
      (fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p)) ⁻¹' {w} =
        {p | p ∈ gaf07CircleY_GAFC P.toLocalChartPackets i ∧ C.toChain.gaf07CircleCoord_GAFC i p =
          (ρ i.1)⁻¹ • blockVectorCLM (V := fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²)
            (.inl i) w} ∧
      Nonempty ((fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection
          (C.toChain.E p)) ⁻¹' {w} ≃ₜ
        {p | p ∈ gaf07CircleY_GAFC P.toLocalChartPackets i ∧
          cgpCoord P.toLocalChartFamily P.zero (.inl i) p =
            (ρ i.1)⁻¹ • blockVectorCLM (V := fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²)
              (.inl i) w}) ∧
      IsConnected ((fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection
        (C.toChain.E p)) ⁻¹' {w}) := by
  let projected : X → BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²) :=
    fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p)
  let q : BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²) → ℝ² :=
    fun y => (ρ i.1)⁻¹ • blockVectorCLM
      (V := fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²) (.inl i) y
  have hri := hρ i.1
  have hπ : ∀ y, (gafStageQ P.toLocalChartFamily P.zero 0).starProjection y = y :=
    gafStageQ_zero_starProjection_BAS P.toLocalChartPackets
  have hY : ∀ p, projected p = w → p ∈ gaf07CircleY_GAFC P.toLocalChartPackets i := by
    intro p hp
    have hpE : C.toChain.E p = w := (hπ _).symm.trans hp
    have h1 : (1 - (1 : ℝ)) • cgpGlobalMap P.toLocalChartFamily P.zero p +
        (1 : ℝ) • C.toChain.E p = w := by
      simpa only [sub_self, zero_smul, zero_add, one_smul] using hpE
    obtain ⟨hpi, hη, -⟩ := C.toChain.gaf06_circle_G47 hc i p 1 ⟨zero_le_one, le_rfl⟩
      (h1.symm ▸ hm) (h1.symm ▸ hr.le)
    exact ⟨hpi, by linarith only [hη]⟩
  obtain ⟨p₀, hp₀⟩ := C.gaf07_circle_onto_GAFC w hW
  have hY₀ := hY p₀ hp₀
  have hv : blockMarkerCLM (V := fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²) (.inl i) w =
      ρ i.1 := by
    have hpE : w = C.toChain.E p₀ := hp₀.symm.trans (hπ _)
    exact (congrArg (blockMarkerCLM
      (V := fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²) (.inl i)) hpE).trans
      (C.gaf05_first_plateau_G47 i hY₀.1 (by linarith only [hY₀.2]))
  have ha : ‖q w‖ < 4 := by
    change ‖(ρ i.1)⁻¹ • blockVectorCLM
      (V := fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²) (.inl i) w‖ < 4
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hri)]
    apply (inv_mul_lt_iff₀ hri).2
    exact hr.trans_eq ((congrArg (fun r : ℝ => 4 * r) hv).trans (mul_comm _ _))
  have hW₀ : w ∈ C.toChain.finalBase_BAS 0 ∩ markedCondition_BPRE
      (gafCircleVector P.toLocalChartPackets i) (gafCircleMarker P.toLocalChartPackets i)
      (ρ i.1) 1 := hp₀ ▸ C.final_mem_circleBase_GAFC i hY₀
  have hinj := (C.gaf05_circleBase_chart_GAFC i).2.1.injOn
  have heq : projected ⁻¹' {w} =
      {p | p ∈ gaf07CircleY_GAFC P.toLocalChartPackets i ∧ q (projected p) = q w} := by
    apply Set.ext
    intro p
    constructor
    · intro hp
      exact ⟨hY p hp, congrArg q hp⟩
    · rintro ⟨hpY, hpa⟩
      exact hinj (C.final_mem_circleBase_GAFC i hpY) hW₀ hpa
  obtain ⟨⟨φ⟩, hconn, -⟩ := C.toChain.gaf07_circle_level_GAFC hc hβ hd i ha
  exact ⟨ha, heq, ⟨(Homeomorph.setCongr heq).trans φ.symm⟩, heq.symm ▸ hconn⟩

theorem gaf07_circle_submersion_GAFC (C : Gaf02ChainE P Kj Ξ Γ S eg c cw) (hc : c 2 < 1 / 1000)
    (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10)
    (i : P.toLocalChartFamily.circle.finite_centres.toFinset) (p : X)
    (hm : 9 / 10 * ρ i.1 < blockMarkerCLM (V := fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²)
      (.inl i) ((gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p)))
    (hr : ‖blockVectorCLM (V := fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²) (.inl i)
        ((gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p))‖ <
      4 * blockMarkerCLM (V := fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²) (.inl i)
        ((gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p))) :
    p ∈ gaf07CircleY_GAFC P.toLocalChartPackets i ∧
      Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) (C.toChain.gaf07CircleCoord_GAFC i) p) := by
  have hj := (Set.Finite.mem_toFinset _).mp i.2
  have hri := hρ i.1
  have hπ : ∀ y, (gafStageQ P.toLocalChartFamily P.zero 0).starProjection y = y :=
    gafStageQ_zero_starProjection_BAS P.toLocalChartPackets
  rw [hπ] at hm hr
  have h1 : (1 - (1 : ℝ)) • cgpGlobalMap P.toLocalChartFamily P.zero p +
      (1 : ℝ) • C.toChain.E p = C.toChain.E p := by
    rw [sub_self, zero_smul, zero_add, one_smul]
  obtain ⟨hpi, hη, -⟩ := C.toChain.gaf06_circle_G47 hc i p 1 ⟨zero_le_one, le_rfl⟩
    (by rw [h1]; exact hm) (by rw [h1]; exact hr.le)
  refine ⟨⟨hpi, by linarith only [hη]⟩, ?_⟩
  obtain ⟨H, hH, hder⟩ := C.toChain.gaf07_circle_derivative_GAFC
  have key := tcp01_gram_right_inverse_FAM2 P.toLocalChartPackets hβ hd hj hpi
  let _ := radialScaledBundle g (ρ i.1)⁻¹ (inv_pos.mpr hri)
  obtain ⟨-, R, hR, -, hR2⟩ := key
  refine surjective_of_right_inverse_perturbation_nu_GAFC
    (show E3 →L[ℝ] ℝ² from mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²)
      (cgpCoord P.toLocalChartFamily P.zero (.inl i)) p)
    (show E3 →L[ℝ] ℝ² from mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) (C.toChain.gaf07CircleCoord_GAFC i) p)
    R hR (fun v => Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner p v v)) (c := max H 0) (K := 2)
    (fun w => ?_) (fun v => ?_) (le_max_right _ _) ?_
  · have hn := norm_tangent_radialScaled_KA4 g hri p (R w)
    calc Real.sqrt _ = ‖R w‖ := hn.symm
      _ ≤ ‖R‖ * ‖w‖ := R.le_opNorm w
      _ ≤ 2 * ‖w‖ := mul_le_mul_of_nonneg_right hR2.le (norm_nonneg w)
  · refine (hder i p hpi (by linarith only [hη]) v).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  · have : max H 0 < 1 / 1000 := max_lt (hH.trans hc) (by norm_num)
    linarith only [this]

end Gaf02ChainE

namespace Gaf02ChainEJA

variable {P : LocalChartPacketsC14 X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} {cadj : ℝ}

theorem gaf07_circle_bundle_GAFC (C : Gaf02ChainEJA P Kj Ξ Γ S eg c cw cadj)
    (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10) :
    IsOpen (gaf07CircleRatio_G47 P.toLocalChartPackets) ∧
    (∀ w ∈ C.toChain.finalBase_BAS 0,
      ∃ p, (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p) = w) ∧
    (∀ w ∈ C.toChain.finalBase_BAS 0 ∩ gaf07CircleRatio_G47 P.toLocalChartPackets,
      IsConnected ((fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection
        (C.toChain.E p)) ⁻¹' {w})) ∧
    ∀ (i : P.toLocalChartFamily.circle.finite_centres.toFinset) (p : X),
      9 / 10 * ρ i.1 < blockMarkerCLM (V := fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²)
        (.inl i) ((gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p)) →
      ‖blockVectorCLM (V := fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²) (.inl i)
          ((gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p))‖ <
        4 * blockMarkerCLM (V := fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²) (.inl i)
          ((gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p)) →
      Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) (C.toChain.gaf07CircleCoord_GAFC i) p) := by
  refine ⟨isOpen_gaf07CircleRatio_GAFC _, fun w hw => C.toGaf02ChainE.gaf07_circle_onto_GAFC w hw,
    fun w hw => ?_, fun i p hm hr =>
      (C.toGaf02ChainE.gaf07_circle_submersion_GAFC C.c_two_lt hβ hd i p hm hr).2⟩
  obtain ⟨hW, hR⟩ := hw
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hR
  exact (C.toGaf02ChainE.gaf07_circle_whole_fibre_GAFC C.c_two_lt hβ hd w hW i hi.1
    hi.2).2.2.2

end Gaf02ChainEJA

end DifferentialGeometry.Geometry.Collapse
