module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RimRimParam

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace Y] [ChartedSpace H Y]

theorem rimParam_eq_handle {U : TopologicalSpace.Opens Y} (Fl : ℝ → U ≃ₘ⟮I, I⟯ U)
    (D : ClosedCell 2 → Y) (Hm : ClosedCell 2 × Icc (0 : ℝ) 1 → Y)
    (hHm : ∀ p, ∃ hp : D p.1 ∈ U, Hm p = (Fl (p.2 : ℝ) ⟨D p.1, hp⟩ : Y))
    (C : EuclideanSpace ℝ (Fin 2) → Y) {δ κ : ℝ} (hκ : 0 < κ)
    (hDC : ∀ w : ClosedCell 2, 1 - δ < ‖(w : EuclideanSpace ℝ (Fin 2))‖ → D w = C w)
    (θ : Circle) {X : ℝ} (hX : -(κ * δ) < X) (w : ClosedCell 2)
    (hw : (w : EuclideanSpace ℝ (Fin 2)) = (1 + X / κ) • planeOfCircle θ) (t : Icc (0 : ℝ) 1) :
    rimParam Fl C κ (θ, (X, (t : ℝ))) = Hm (w, t) := by
  obtain ⟨hp, hHmw⟩ := hHm (w, t)
  have h1 : ‖planeOfCircle θ‖ = 1 := by
    unfold planeOfCircle
    rw [LinearIsometryEquiv.norm_map]
    exact Circle.norm_coe θ
  have hnw : ‖(w : EuclideanSpace ℝ (Fin 2))‖ = |1 + X / κ| := by
    rw [hw, norm_smul, h1, mul_one, Real.norm_eq_abs]
  have hXk : -δ < X / κ := by
    rw [lt_div_iff₀ hκ]
    linarith
  have hnorm : 1 - δ < ‖(w : EuclideanSpace ℝ (Fin 2))‖ := by
    rw [hnw]
    calc 1 - δ < 1 + X / κ := by linarith
      _ ≤ |1 + X / κ| := le_abs_self _
  have hDw : D w = C (rimPolar κ (θ, X)) := by
    rw [hDC w hnorm]
    exact congrArg C hw
  unfold rimParam
  rw [hHmw]
  have hU : C (rimPolar κ (θ, X)) ∈ U := hDw ▸ hp
  rw [flowExt_of_mem Fl hU]
  congr 2
  exact Subtype.ext hDw.symm

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
