module

public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem exists_bilin_limit_of_diagonal
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : ℝ → V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hs : ∀ᶠ R in atTop, ∀ v w, B R v w = B R w v)
    (hd : ∀ v, ∃ c : ℝ, Tendsto (fun R => B R v v) atTop (𝓝 c)) :
    ∃ L : V →ₗ[ℝ] V →ₗ[ℝ] ℝ,
      (∀ v w, L v w = L w v) ∧
      ∀ v w, Tendsto (fun R => B R v w) atTop (𝓝 (L v w)) := by
  classical
  choose q hq using hd
  let l : V → V → ℝ := fun v w => (q (v + w) - q v - q w) / 2
  have hl (v w : V) : Tendsto (fun R => B R v w) atTop (𝓝 (l v w)) := by
    have ht := (((hq (v + w)).sub (hq v)).sub (hq w)).div_const 2
    apply ht.congr'
    filter_upwards [hs] with R hR
    simp only [map_add, LinearMap.add_apply]
    rw [hR w v]
    ring
  let L : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ l
    (fun v v' w => by
      apply tendsto_nhds_unique (hl (v + v') w)
      simpa only [map_add, LinearMap.add_apply] using (hl v w).add (hl v' w))
    (fun c v w => by
      apply tendsto_nhds_unique (hl (c • v) w)
      simpa only [map_smul, LinearMap.smul_apply, smul_eq_mul] using
        tendsto_const_nhds.mul (hl v w))
    (fun v w w' => by
      apply tendsto_nhds_unique (hl v (w + w'))
      simpa only [map_add] using (hl v w).add (hl v w'))
    (fun c v w => by
      apply tendsto_nhds_unique (hl v (c • w))
      simpa only [map_smul, smul_eq_mul] using tendsto_const_nhds.mul (hl v w))
  refine ⟨L, ?_, hl⟩
  intro v w
  apply tendsto_nhds_unique (hl v w)
  apply (hl w v).congr'
  filter_upwards [hs] with R hR
  exact hR w v

end DifferentialGeometry.Analysis
