module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.TraceSign

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Topology.Manifold

theorem false_of_single_label_at_corner
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [IsManifold (𝓡 2) ∞ M] {C : Set M} {x : M} {U : TopologicalSpace.Opens M} {φ : M → ℝ}
    (hxU : x ∈ U) (hφ : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ φ U)
    (hφ0 : φ x = 0) (hdφ : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) φ x ≠ 0)
    (hC : ∀ y ∈ U, y ∈ C ↔ φ y ≤ 0)
    {κ : PartialDiffeomorph (𝓡 2) 𝓘(ℝ, ℝ × ℝ) M (ℝ × ℝ) ∞}
    (hxκ : x ∈ κ.source) (hκ0 : κ x = 0)
    (hquad : ∀ y ∈ κ.source, y ∈ C ↔ 0 ≤ (κ y).1 ∧ 0 ≤ (κ y).2) :
    False := by
  have htgt : (0 : ℝ × ℝ) ∈ κ.target := hκ0 ▸ κ.map_source hxκ
  have hsymm0 : κ.invFun 0 = x := by rw [← hκ0]; exact κ.left_inv hxκ
  let g : ℝ × ℝ → ℝ := fun q => φ (κ.invFun q)
  have hφat : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ φ x :=
    hφ.contMDiffAt (U.isOpen.mem_nhds hxU)
  have hsymmat : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ κ.invFun 0 :=
    (κ.contMDiffOn_invFun 0 htgt).contMDiffAt (κ.open_target.mem_nhds htgt)
  have hgat : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ g 0 := by
    have hφat' : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ φ (κ.invFun 0) := by
      rw [hsymm0]
      exact hφat
    exact hφat'.comp 0 hsymmat
  have hgd : DifferentiableAt ℝ g 0 :=
    mdifferentiableAt_iff_differentiableAt.1 (hgat.mdifferentiableAt (by decide))
  have hg0 : g 0 = 0 := by
    simp only [g, hsymm0, hφ0]
  have hgne : fderiv ℝ g 0 ≠ 0 := by
    intro h0
    apply hdφ
    have heq : φ =ᶠ[𝓝 x] g ∘ κ := by
      filter_upwards [κ.open_source.mem_nhds hxκ] with y hy
      simp only [g, Function.comp_apply]
      change φ y = φ (κ.toPartialEquiv.symm (κ.toPartialEquiv y))
      rw [κ.left_inv hy]
    have hκat : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) κ x :=
      κ.mdifferentiableAt (by decide) hxκ
    have hgat' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) g (κ x) := by
      rw [hκ0]
      exact hgat.mdifferentiableAt (by decide)
    rw [heq.mfderiv_eq, mfderiv_comp x hgat' hκat, hκ0, mfderiv_eq_fderiv, h0]
    rfl
  have hquad_ev : ∀ᶠ y in 𝓝 x, y ∈ C ↔ 0 ≤ (κ y).1 ∧ 0 ≤ (κ y).2 := by
    filter_upwards [κ.open_source.mem_nhds hxκ] with y hy
    exact hquad y hy
  have hsymm_cont : ContinuousAt κ.invFun 0 :=
    (κ.contMDiffOn_invFun.continuousOn).continuousAt (κ.open_target.mem_nhds htgt)
  have hsymm_tendsto : Tendsto κ.invFun (𝓝 0) (𝓝 x) := by
    rwa [ContinuousAt, hsymm0] at hsymm_cont
  have hquad' : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ),
      κ.invFun q ∈ C ↔ 0 ≤ q.1 ∧ 0 ≤ q.2 := by
    filter_upwards [hsymm_tendsto.eventually hquad_ev, κ.open_target.mem_nhds htgt]
      with q hq hqt
    rw [hq]
    change (0 ≤ (κ.toPartialEquiv (κ.toPartialEquiv.symm q)).1 ∧
      0 ≤ (κ.toPartialEquiv (κ.toPartialEquiv.symm q)).2) ↔ 0 ≤ q.1 ∧ 0 ≤ q.2
    rw [κ.right_inv hqt]
  have hQ : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ),
      g q ≤ 0 ↔ 0 ≤ q.1 ∧ 0 ≤ q.2 := by
    filter_upwards [hquad', hsymm_tendsto.eventually (U.isOpen.mem_nhds hxU)]
      with q hq hqU
    simpa only [g] using (hC (κ.invFun q) hqU).symm.trans hq
  exact ThreeManifold.GraphManifold.Decomposition.not_eventually_iff_quadrant_of_hasFDerivAt hgd.hasFDerivAt hg0 hgne hQ

end DifferentialGeometry.Topology.Manifold
