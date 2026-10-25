import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import DifferentialGeometry.Topology.Manifold.AddCircle
import DifferentialGeometry.Topology.Manifold.OpenEmbedding
import DifferentialGeometry.Topology.Manifold.Quotient
import DifferentialGeometry.Geometry.Exponential.Flat.TorusType
import DifferentialGeometry.Topology.Diffeomorph.FiniteProduct
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Topology.Manifold.PeriodicCover

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse.ZeroModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem exists_diffeomorph_addCircle_prod_apply_of_periodic_cover (hdim : Module.finrank ℝ E = 2)
    {c : E → M} (hc : IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ c) (hsurj : Surjective c)
    {u v : E} (hli : LinearIndependent ℝ ![u, v])
    (hfib : ∀ y z, c y = c z ↔ ∃ m n : ℤ, z - y = m • u + n • v) (q : E) :
    ∃ Φ : (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) ≃ₘ⟮𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ), I⟯ M,
      ∀ s t : ℝ, Φ ((s : AddCircle (1 : ℝ)), (t : AddCircle (1 : ℝ))) = c (q + s • u + t • v) := by
  let b : Module.Basis (Fin 2) ℝ E :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim])
  have hb0 : b 0 = u := by
    simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hb1 : b 1 = v := by
    simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hfib_b : ∀ y z, c y = c z ↔ z - y ∈ Submodule.span ℤ (Set.range b) := by
    intro y z
    rw [hfib]
    constructor
    · rintro ⟨m, n, hmn⟩
      rw [hmn, ← hb0, ← hb1]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ m (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ n (Submodule.subset_span ⟨1, rfl⟩))
    · intro h
      rw [Submodule.mem_span_range_iff_exists_fun] at h
      obtain ⟨k, hk⟩ := h
      refine ⟨k 0, k 1, ?_⟩
      rw [← hb0, ← hb1, ← hk, Fin.sum_univ_two]
  obtain ⟨Φ, hΦ⟩ := DifferentialGeometry.Topology.Manifold.exists_diffeomorph_finAddCircle_of_lattice_cover b hc hsurj hfib_b q
  let pi := Diffeomorph.piFinTwo (fun _ : Fin 2 => 𝓘(ℝ, ℝ))
    (fun _ => AddCircle (1 : ℝ)) ∞
  refine ⟨pi.symm.trans Φ, ?_⟩
  intro s t
  change Φ (pi.symm ((s : AddCircle (1 : ℝ)), (t : AddCircle (1 : ℝ)))) =
    c (q + s • u + t • v)
  have hpi : pi.symm ((s : AddCircle (1 : ℝ)), (t : AddCircle (1 : ℝ))) =
      fun i => ((![s, t] i : ℝ) : AddCircle (1 : ℝ)) := by
    apply pi.injective
    change pi (pi.symm ((s : AddCircle (1 : ℝ)), (t : AddCircle (1 : ℝ)))) =
      pi (fun i => ((![s, t] i : ℝ) : AddCircle (1 : ℝ)))
    rw [Diffeomorph.apply_symm_apply]
    simp [pi]
  rw [hpi, hΦ (fun i => ![s, t] i)]
  congr 1
  rw [Fin.sum_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hb0, hb1]
  abel

end DifferentialGeometry.Geometry.Collapse.ZeroModel
