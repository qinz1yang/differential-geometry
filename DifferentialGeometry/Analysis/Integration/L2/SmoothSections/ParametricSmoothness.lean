module

public import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.Defs

public section

noncomputable section

open Bundle Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem jointContMDiff_toModel_continuous_slice
    (g₀ : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : ℝ → SmoothCcTensor g₀ r s) (S : Set ℝ)
    (hjoint : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel r s ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel r s ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace r s I z) p.1 ((Φ p.2).toSection p.1))
      ((Set.univ : Set M) ×ˢ S))
    (x : M) :
    ContinuousOn (fun t : ℝ =>
      DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel ((Φ t).toSection x)) S := by
  have hmap : ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun t : ℝ => (x, t)) :=
    (contMDiff_const).prodMk contMDiff_id
  have hmaps : Set.MapsTo (fun t : ℝ => (x, t)) S ((Set.univ : Set M) ×ˢ S) :=
    fun t ht => ⟨Set.mem_univ _, ht⟩
  have hslice : ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel r s ℝ E)) ∞
      (fun t : ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel r s ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace r s I z) x ((Φ t).toSection x)) S :=
    hjoint.comp hmap.contMDiffOn hmaps
  have hcont_total : ContinuousOn (fun t : ℝ =>
      TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel r s ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace r s I z) x ((Φ t).toSection x)) S :=
    hslice.continuousOn
  set e := trivializationAt (DifferentialGeometry.Geometry.TensorField.TensorRSModel r s ℝ E)
    (fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace r s I z) x with he
  have hxbase : x ∈ e.baseSet := mem_baseSet_trivializationAt _ _ x
  have hcoord : ContinuousOn (fun t : ℝ =>
      (e (TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel r s ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace r s I z) x ((Φ t).toSection x))).2) S :=
    continuous_snd.comp_continuousOn (e.continuousOn_toFun.comp hcont_total
      (fun t _ => e.mem_source.mpr hxbase))
  have hfibre : ContinuousOn (fun t : ℝ => (Φ t).toSection x) S := by
    have hkey : ∀ t : ℝ, (Φ t).toSection x =
        (e.continuousLinearEquivAt ℝ x hxbase).symm
          ((e (TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel r s ℝ E)
            (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace r s I z) x
            ((Φ t).toSection x))).2) := by
      intro t
      have hp := Trivialization.apply_eq_prod_continuousLinearEquivAt
        (R := ℝ) (e := e) (b := x) hxbase ((Φ t).toSection x)
      have hsnd := congrArg Prod.snd hp
      simp only at hsnd
      rw [hsnd, ContinuousLinearEquiv.symm_apply_apply]
    have hrhs : ContinuousOn (fun t : ℝ =>
        (e.continuousLinearEquivAt ℝ x hxbase).symm
          ((e (TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel r s ℝ E)
            (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace r s I z) x
            ((Φ t).toSection x))).2)) S :=
      (e.continuousLinearEquivAt ℝ x hxbase).symm.continuous.comp_continuousOn hcoord
    exact hrhs.congr (fun t _ => hkey t)
  exact DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel_continuous.comp_continuousOn hfibre

end DifferentialGeometry
