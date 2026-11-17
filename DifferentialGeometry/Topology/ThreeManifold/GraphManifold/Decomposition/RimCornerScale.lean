module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CertificateParts

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

theorem isOpen_rimBox (r : ℝ) : IsOpen (rimBox r) := by
  have h : rimBox r = (fun v : ℝ × ℝ => |v.1|) ⁻¹' Iio r ∩ (fun v : ℝ × ℝ => |v.2|) ⁻¹' Iio r :=
    rfl
  rw [h]
  exact (isOpen_Iio.preimage (continuous_fst.abs)).inter (isOpen_Iio.preimage (continuous_snd.abs))

def scaledChart (κ : PartialDiffeomorph I 𝓘(ℝ, ℝ × ℝ) M (ℝ × ℝ) ∞) (l r : ℝ) (hl : 0 < l)
    (hbox : ∀ v ∈ rimBox r, l • v ∈ κ.target) :
    PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) I (ℝ × ℝ) M ∞ where
  toFun v := κ.toPartialEquiv.symm (l • v)
  invFun c := l⁻¹ • κ c
  source := rimBox r
  target := κ.source ∩ (fun c => l⁻¹ • κ c) ⁻¹' rimBox r
  map_source' v hv := by
    refine ⟨κ.toPartialEquiv.map_target (hbox v hv), ?_⟩
    change l⁻¹ • κ (κ.toPartialEquiv.symm (l • v)) ∈ rimBox r
    rw [κ.toPartialEquiv.right_inv (hbox v hv), smul_smul, inv_mul_cancel₀ hl.ne', one_smul]
    exact hv
  map_target' c hc := hc.2
  left_inv' v hv := by
    rw [κ.toPartialEquiv.right_inv (hbox v hv), smul_smul, inv_mul_cancel₀ hl.ne', one_smul]
  right_inv' c hc := by
    rw [smul_smul, mul_inv_cancel₀ hl.ne', one_smul]
    exact κ.toPartialEquiv.left_inv hc.1
  open_source := isOpen_rimBox r
  open_target :=
    ((continuous_const_smul l⁻¹).comp_continuousOn κ.contMDiffOn.continuousOn).isOpen_inter_preimage
      κ.open_source (isOpen_rimBox r)
  contMDiffOn_toFun := by
    have hs : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun v : ℝ × ℝ => l • v) :=
      (contDiff_const_smul l).contMDiff
    exact κ.symm.contMDiffOn.comp hs.contMDiffOn fun v hv => hbox v hv
  contMDiffOn_invFun := by
    have hs : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun v : ℝ × ℝ => l⁻¹ • v) :=
      (contDiff_const_smul l⁻¹).contMDiff
    exact hs.comp_contMDiffOn (κ.contMDiffOn.mono fun c hc => hc.1)

theorem scaledChart_apply (κ : PartialDiffeomorph I 𝓘(ℝ, ℝ × ℝ) M (ℝ × ℝ) ∞) (l r : ℝ)
    (hl : 0 < l) (hbox : ∀ v ∈ rimBox r, l • v ∈ κ.target) (v : ℝ × ℝ) :
    scaledChart κ l r hl hbox v = κ.toPartialEquiv.symm (l • v) :=
  rfl

theorem scaledChart_source (κ : PartialDiffeomorph I 𝓘(ℝ, ℝ × ℝ) M (ℝ × ℝ) ∞) (l r : ℝ)
    (hl : 0 < l) (hbox : ∀ v ∈ rimBox r, l • v ∈ κ.target) :
    (scaledChart κ l r hl hbox).source = rimBox r :=
  rfl

theorem chart_scaledChart (κ : PartialDiffeomorph I 𝓘(ℝ, ℝ × ℝ) M (ℝ × ℝ) ∞) (l r : ℝ)
    (hl : 0 < l) (hbox : ∀ v ∈ rimBox r, l • v ∈ κ.target) {v : ℝ × ℝ} (hv : v ∈ rimBox r) :
    κ (scaledChart κ l r hl hbox v) = l • v :=
  κ.toPartialEquiv.right_inv (hbox v hv)

theorem scaledChart_mem_source (κ : PartialDiffeomorph I 𝓘(ℝ, ℝ × ℝ) M (ℝ × ℝ) ∞)
    (l r : ℝ) (hl : 0 < l) (hbox : ∀ v ∈ rimBox r, l • v ∈ κ.target) {v : ℝ × ℝ}
    (hv : v ∈ rimBox r) : scaledChart κ l r hl hbox v ∈ κ.source :=
  κ.toPartialEquiv.map_target (hbox v hv)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
