module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.SmoothCarrier.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Finite

open DifferentialGeometry.Topology.Manifold

variable {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace X]

theorem smoothCarrier_chart_mem_maximalAtlas (𝒜 : SmoothCompatibleAtlas E X ι) (j : ι) :
    CheegerGromov.Limit.SmoothCarrier.chart 𝒜 j ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ (CheegerGromov.Limit.SmoothCarrier 𝒜) :=
  IsManifold.subset_maximalAtlas (⟨j, rfl⟩ : CheegerGromov.Limit.SmoothCarrier.chart 𝒜 j ∈ atlas E (CheegerGromov.Limit.SmoothCarrier 𝒜))

theorem natCast_le_infty (K : ℕ) : (K : ℕ∞ω) ≤ ∞ := by
  exact_mod_cast le_top

theorem contMDiffOn_carrierChartParam_toFun (𝒜 : SmoothCompatibleAtlas E X ι) {K : ℕ}
    (ψ : OpenPartialHomeomorph E X) (j : ι) (κ : E ≃ₜ E)
    (hchart : 𝒜.chart j = ψ.symm.trans κ.toOpenPartialHomeomorph) (hκ : ContDiff ℝ K κ) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) K (fun u => CheegerGromov.Limit.SmoothCarrier.ofBase 𝒜 (ψ u)) ψ.source := by
  have hsymm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) K (CheegerGromov.Limit.SmoothCarrier.chart 𝒜 j).symm
      (CheegerGromov.Limit.SmoothCarrier.chart 𝒜 j).target :=
    (contMDiffOn_symm_of_mem_maximalAtlas (smoothCarrier_chart_mem_maximalAtlas 𝒜 j)).of_le
      (natCast_le_infty K)
  have hmaps : MapsTo κ ψ.source (CheegerGromov.Limit.SmoothCarrier.chart 𝒜 j).target := by
    intro u hu
    change κ u ∈ (𝒜.chart j).target
    rw [hchart]
    simpa using hu
  refine (hsymm.comp hκ.contMDiff.contMDiffOn hmaps).congr ?_
  intro u _
  change CheegerGromov.Limit.SmoothCarrier.ofBase 𝒜 (ψ u) = (𝒜.chart j).symm (κ u)
  rw [hchart, OpenPartialHomeomorph.coe_trans_symm]
  simp [CheegerGromov.Limit.SmoothCarrier.ofBase]
  rfl

theorem contMDiffOn_carrierChartParam_invFun (𝒜 : SmoothCompatibleAtlas E X ι) {K : ℕ}
    (ψ : OpenPartialHomeomorph E X) (j : ι) (κ : E ≃ₜ E)
    (hchart : 𝒜.chart j = ψ.symm.trans κ.toOpenPartialHomeomorph) (hκs : ContDiff ℝ K κ.symm) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) K (fun x => ψ.symm (CheegerGromov.Limit.SmoothCarrier.toBase 𝒜 x))
      (CheegerGromov.Limit.SmoothCarrier.toBase 𝒜 ⁻¹' ψ.target) := by
  have hch : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) K (CheegerGromov.Limit.SmoothCarrier.chart 𝒜 j)
      (CheegerGromov.Limit.SmoothCarrier.chart 𝒜 j).source :=
    (contMDiffOn_of_mem_maximalAtlas (smoothCarrier_chart_mem_maximalAtlas 𝒜 j)).of_le
      (natCast_le_infty K)
  have hsub : CheegerGromov.Limit.SmoothCarrier.toBase 𝒜 ⁻¹' ψ.target ⊆ (CheegerGromov.Limit.SmoothCarrier.chart 𝒜 j).source := by
    intro x hx
    change CheegerGromov.Limit.SmoothCarrier.toBase 𝒜 x ∈ (𝒜.chart j).source
    rw [hchart]
    simpa using hx
  refine (((hκs.contMDiff.contMDiffOn (s := univ)).comp hch (fun _ _ => mem_univ _)).mono hsub).congr ?_
  intro x _
  change ψ.symm (CheegerGromov.Limit.SmoothCarrier.toBase 𝒜 x) = κ.symm (𝒜.chart j (CheegerGromov.Limit.SmoothCarrier.toBase 𝒜 x))
  rw [hchart]
  simp

def carrierChartParam (𝒜 : SmoothCompatibleAtlas E X ι) {K : ℕ}
    (ψ : OpenPartialHomeomorph E X) (j : ι) (κ : E ≃ₜ E)
    (hchart : 𝒜.chart j = ψ.symm.trans κ.toOpenPartialHomeomorph) (hκ : ContDiff ℝ K κ)
    (hκs : ContDiff ℝ K κ.symm) :
    PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E (CheegerGromov.Limit.SmoothCarrier 𝒜) K where
  toPartialEquiv := ψ.toPartialEquiv
  open_source := ψ.open_source
  open_target := ψ.open_target
  contMDiffOn_toFun := contMDiffOn_carrierChartParam_toFun 𝒜 ψ j κ hchart hκ
  contMDiffOn_invFun := contMDiffOn_carrierChartParam_invFun 𝒜 ψ j κ hchart hκs

section Inner

variable [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) 1 X]

theorem mfderiv_symm_toBase_carrierChartParam (𝒜 : SmoothCompatibleAtlas E X ι) {K : ℕ}
    (hK : 1 ≤ K) (ψ : OpenPartialHomeomorph E X) (j : ι) (κ : E ≃ₜ E)
    (hchart : 𝒜.chart j = ψ.symm.trans κ.toOpenPartialHomeomorph) (hκ : ContDiff ℝ K κ)
    (hκs : ContDiff ℝ K κ.symm) (hψ : ψ.symm ∈ atlas E X)
    (hT : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) (CheegerGromov.Limit.SmoothCarrier.toBase 𝒜))
    {u : E} (hu : u ∈ ψ.source) (z : E) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ.symm
        (CheegerGromov.Limit.SmoothCarrier.toBase 𝒜 (carrierChartParam 𝒜 ψ j κ hchart hκ hκs u))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (CheegerGromov.Limit.SmoothCarrier.toBase 𝒜)
          (carrierChartParam 𝒜 ψ j κ hchart hκ hκs u)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (carrierChartParam 𝒜 ψ j κ hchart hκ hκs) u z)) : E) = z := by
  set σ := carrierChartParam 𝒜 ψ j κ hchart hκ hκs with hσ
  have hσu : CheegerGromov.Limit.SmoothCarrier.toBase 𝒜 (σ u) = ψ u := rfl
  have hK0 : (K : ℕ∞ω) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  have hσd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) σ u :=
    ((σ.contMDiffOn_toFun u hu).contMDiffAt (σ.open_source.mem_nhds hu)).mdifferentiableAt hK0
  have hTd := hT (σ u)
  have hψd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) ψ.symm (CheegerGromov.Limit.SmoothCarrier.toBase 𝒜 (σ u)) :=
    mdifferentiableAt_atlas hψ (by rw [hσu]; exact ψ.map_source hu)
  have hid : (ψ.symm ∘ (CheegerGromov.Limit.SmoothCarrier.toBase 𝒜 ∘ σ)) =ᶠ[𝓝 u] id := by
    filter_upwards [ψ.open_source.mem_nhds hu] with x hx
    exact ψ.left_inv hx
  have h1 := mfderiv_comp_apply u hTd hσd z
  have h2 := mfderiv_comp_apply u hψd (hTd.comp u hσd) z
  have h4 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (ψ.symm ∘ (CheegerGromov.Limit.SmoothCarrier.toBase 𝒜 ∘ σ)) u z = z := by
    rw [mfderiv_eq_fderiv, hid.fderiv_eq, fderiv_id]
    rfl
  exact (congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ.symm (CheegerGromov.Limit.SmoothCarrier.toBase 𝒜 (σ u))) h1.symm).trans
    (h2.symm.trans h4)

theorem carrierChartParam_inner (𝒜 : SmoothCompatibleAtlas E X ι) {K : ℕ} (hK : 1 ≤ K)
    (ψ : OpenPartialHomeomorph E X) (j : ι) (κ : E ≃ₜ E)
    (hchart : 𝒜.chart j = ψ.symm.trans κ.toOpenPartialHomeomorph) (hκ : ContDiff ℝ K κ)
    (hκs : ContDiff ℝ K κ.symm) (hψ : ψ.symm ∈ atlas E X)
    (hT : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) (CheegerGromov.Limit.SmoothCarrier.toBase 𝒜))
    (GX : X → E →L[ℝ] E →L[ℝ] ℝ) (GN : CheegerGromov.Limit.SmoothCarrier 𝒜 → E →L[ℝ] E →L[ℝ] ℝ)
    (B : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hGX : ∀ x ∈ ψ.target, ∀ v w : E, GX x v w =
      B (ψ.symm x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ.symm x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ.symm x w))
    (hGN : ∀ (x : CheegerGromov.Limit.SmoothCarrier 𝒜) (v w : E), GN x v w = GX (CheegerGromov.Limit.SmoothCarrier.toBase 𝒜 x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (CheegerGromov.Limit.SmoothCarrier.toBase 𝒜) x v)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (CheegerGromov.Limit.SmoothCarrier.toBase 𝒜) x w))
    {u : E} (hu : u ∈ ψ.source) (v w : E) :
    GN (carrierChartParam 𝒜 ψ j κ hchart hκ hκs u)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (carrierChartParam 𝒜 ψ j κ hchart hκ hκs) u v)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (carrierChartParam 𝒜 ψ j κ hchart hκ hκs) u w) = B u v w := by
  have hmem : CheegerGromov.Limit.SmoothCarrier.toBase 𝒜 (carrierChartParam 𝒜 ψ j κ hchart hκ hκs u) ∈ ψ.target :=
    ψ.map_source hu
  have hv := mfderiv_symm_toBase_carrierChartParam 𝒜 hK ψ j κ hchart hκ hκs hψ hT hu v
  have hw := mfderiv_symm_toBase_carrierChartParam 𝒜 hK ψ j κ hchart hκ hκs hψ hT hu w
  refine (hGN _ _ _).trans ((hGX _ hmem _ _).trans ?_)
  simp only [hv, hw]
  exact congrArg (fun y => B y v w) (ψ.left_inv hu)

end Inner

section Identification

variable (𝒜 : SmoothCompatibleAtlas E X ι) {K : ℕ}

theorem carrierChartParam_twoSided (ψ : OpenPartialHomeomorph E X) (j : ι) (κ : E ≃ₜ E)
    (hchart : 𝒜.chart j = ψ.symm.trans κ.toOpenPartialHomeomorph) (hκ : ContDiff ℝ K κ)
    (hκs : ContDiff ℝ K κ.symm) :
    (carrierChartParam 𝒜 ψ j κ hchart hκ hκs).source = ψ.source ∧
      (carrierChartParam 𝒜 ψ j κ hchart hκ hκs).target = CheegerGromov.Limit.SmoothCarrier.toBase 𝒜 ⁻¹' ψ.target ∧
      (∀ u, carrierChartParam 𝒜 ψ j κ hchart hκ hκs u = CheegerGromov.Limit.SmoothCarrier.ofBase 𝒜 (ψ u)) ∧
      (∀ x, (carrierChartParam 𝒜 ψ j κ hchart hκ hκs).symm x =
        ψ.symm (CheegerGromov.Limit.SmoothCarrier.toBase 𝒜 x)) ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) K (carrierChartParam 𝒜 ψ j κ hchart hκ hκs)
        (carrierChartParam 𝒜 ψ j κ hchart hκ hκs).source ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) K (carrierChartParam 𝒜 ψ j κ hchart hκ hκs).symm
        (carrierChartParam 𝒜 ψ j κ hchart hκ hκs).target :=
  ⟨rfl, rfl, fun _ => rfl, fun _ => rfl,
    contMDiffOn_carrierChartParam_toFun 𝒜 ψ j κ hchart hκ,
    contMDiffOn_carrierChartParam_invFun 𝒜 ψ j κ hchart hκs⟩

theorem carrierChartParam_trans_symm (ψa ψc : OpenPartialHomeomorph E X) (ja jc : ι)
    (κa κc : E ≃ₜ E) (hcha : 𝒜.chart ja = ψa.symm.trans κa.toOpenPartialHomeomorph)
    (hchc : 𝒜.chart jc = ψc.symm.trans κc.toOpenPartialHomeomorph) (hκa : ContDiff ℝ K κa)
    (hκas : ContDiff ℝ K κa.symm) (hκc : ContDiff ℝ K κc) (hκcs : ContDiff ℝ K κc.symm) :
    ((carrierChartParam 𝒜 ψa ja κa hcha hκa hκas).trans
        (carrierChartParam 𝒜 ψc jc κc hchc hκc hκcs).symm).source =
        (ψa.trans ψc.symm).source ∧
      IsOpen (ψa.trans ψc.symm).source ∧
      EqOn ((carrierChartParam 𝒜 ψa ja κa hcha hκa hκas).trans
          (carrierChartParam 𝒜 ψc jc κc hchc hκc hκcs).symm)
        (ψa.trans ψc.symm) (ψa.trans ψc.symm).source :=
  ⟨rfl, (ψa.trans ψc.symm).open_source, fun _ _ => rfl⟩

end Identification

end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Finite
