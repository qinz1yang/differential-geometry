module

public import DifferentialGeometry.Geometry.Neck.CylinderReference

@[expose] public section

noncomputable section
open Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

section CylinderCoOrientation

def CylinderFiberPreserving (Ψ : PartialDiffeomorph CylinderModel CylinderModel Cylinder Cylinder ∞) : Prop :=
  ∀ y : Cylinder, ∀ a : ℝ, (Ψ (y.1, a)).1 = (Ψ y).1

def CylinderAxiallyIncreasing (Ψ : PartialDiffeomorph CylinderModel CylinderModel Cylinder Cylinder ∞) : Prop :=
  ∀ y ∈ Ψ.source, 0 < fderiv ℝ (fun a : ℝ => (Ψ (y.1, a)).2) y.2 1

def CylinderCoOriented (Ψ : PartialDiffeomorph CylinderModel CylinderModel Cylinder Cylinder ∞) : Prop :=
  CylinderFiberPreserving Ψ ∧ CylinderFiberPreserving Ψ.symm ∧ CylinderAxiallyIncreasing Ψ

private theorem cylinder_axial_differentiableAt
    (Ψ : PartialDiffeomorph CylinderModel CylinderModel Cylinder Cylinder ∞) {y : Cylinder} (hy : y ∈ Ψ.source) :
    DifferentiableAt ℝ (fun a : ℝ => (Ψ (y.1, a)).2) y.2 := by
  have hcurve : ContMDiffAt 𝓘(ℝ, ℝ) CylinderModel ∞ (fun a : ℝ => (y.1, a)) y.2 :=
    (contMDiffAt_const (c := y.1)).prodMk contMDiffAt_id
  have hmap : ContMDiffAt CylinderModel CylinderModel ∞ (Ψ : Cylinder → Cylinder) y :=
    Ψ.contMDiffOn_toFun.contMDiffAt (Ψ.open_source.mem_nhds hy)
  exact (((hmap.comp y.2 hcurve).snd).mdifferentiableAt (by simp)).differentiableAt

end CylinderCoOrientation

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

theorem CylinderCoOriented.axial_fderiv_symm_pos {Ψ : PartialDiffeomorph CylinderModel CylinderModel Cylinder Cylinder ∞}
    (h : CylinderCoOriented Ψ) {z : Cylinder} (hz : z ∈ Ψ.target) :
    0 < fderiv ℝ (fun a : ℝ => (Ψ.symm (z.1, a)).2) z.2 1 := by
  have hmem : Ψ.symm z ∈ Ψ.source := Ψ.map_target' hz
  let η : ℝ → ℝ := fun a => (Ψ.symm (z.1, a)).2
  let G : ℝ → ℝ := fun b => (Ψ ((Ψ.symm z).1, b)).2
  have hG : 0 < fderiv ℝ G (η z.2) 1 :=
    h.2.2 (Ψ.symm z) hmem
  have hcont : ∀ᶠ a : ℝ in 𝓝 z.2, (z.1, a) ∈ Ψ.target := by
    have hpre : {a : ℝ | (z.1, a) ∈ Ψ.target} ∈ 𝓝 z.2 :=
      (Ψ.open_target.preimage (Continuous.prodMk_right z.1)).mem_nhds (by simpa using hz)
    exact Filter.eventually_of_mem hpre fun _ ha => ha
  have hev : (G ∘ η) =ᶠ[𝓝 z.2]
      fun a : ℝ => a := by
    refine Filter.eventually_of_mem hcont fun a ha => ?_
    change (Ψ ((Ψ.symm z).1, (Ψ.symm (z.1, a)).2)).2 = a
    have h1 : Ψ.symm (z.1, a) = ((Ψ.symm z).1, (Ψ.symm (z.1, a)).2) :=
      Prod.ext (h.2.1 z a) rfl
    rw [← h1]
    exact congrArg Prod.snd (Ψ.right_inv' ha)
  have hηdiff : DifferentiableAt ℝ η z.2 := cylinder_axial_differentiableAt Ψ.symm hz
  have hGdiff : DifferentiableAt ℝ G (η z.2) := cylinder_axial_differentiableAt Ψ hmem
  have hchain : fderiv ℝ (G ∘ η) z.2 =
      (fderiv ℝ G (η z.2)).comp (fderiv ℝ η z.2) := fderiv_comp z.2 hGdiff hηdiff
  have hmul (L : ℝ →L[ℝ] ℝ) (c : ℝ) : L c = c * L 1 := by
    have hc : c = c • (1 : ℝ) := by simp
    conv_lhs => rw [hc]
    rw [map_smul, smul_eq_mul]
  have hid : fderiv ℝ (G ∘ η) z.2 1 = 1 := by
    rw [hev.fderiv_eq]
    simp
  have hfinal : fderiv ℝ η z.2 1 * fderiv ℝ G (η z.2) 1 = 1 := by
    rw [hchain, ContinuousLinearMap.comp_apply, hmul] at hid
    exact hid
  exact pos_of_mul_pos_left (by rw [hfinal]; exact zero_lt_one) (le_of_lt hG)

end DifferentialGeometry.Geometry
