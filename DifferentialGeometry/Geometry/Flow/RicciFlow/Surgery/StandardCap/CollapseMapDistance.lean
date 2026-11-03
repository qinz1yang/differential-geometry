module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.CollapseDomination
public import DifferentialGeometry.Geometry.Metric.CurveVariation.WeakLength

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Set Manifold TopologicalSpace DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry.RicciFlow.StandardCap

abbrev CollapseMapDistance.E3 := EuclideanSpace ℝ (Fin 3)
abbrev CollapseMapDistance.IC := (𝓡 2).prod 𝓘(ℝ)
private abbrev EC := EuclideanSpace ℝ (Fin 2) × ℝ
local instance CollapseMapDistance.instFactEqNatFinrankRealE3HAddOfNat : Fact (Module.finrank ℝ CollapseMapDistance.E3 = 2 + 1) := ⟨by simp⟩

theorem collapseMap_riemannianCurveLength_le_of_cylinder_lower {A B η : ℝ}
    (hA : 0 < A) (hAB : 2 * A < B) (hη : 0 < η)
    (g : SmoothRiemannianMetric CollapseMapDistance.IC (DifferentialGeometry.Geometry.Neck.openCylinder B))
    (hlower : ∀ q : DifferentialGeometry.Geometry.Neck.openCylinder B, ∀ v : TangentSpace CollapseMapDistance.IC q,
      η * (roundCylinderMetric (E := CollapseMapDistance.E3) (n := 2)).inner q.val v v ≤ g.inner q v v)
    (γ : ℝ → DifferentialGeometry.Geometry.Neck.openCylinder B) (a b : ℝ)
    (hγ : ContinuousOn γ (Icc a b)) :
    DifferentialGeometry.RicciFlow.Surgery.Topology.riemannianCurveLength
        (insertedMetric hA hAB hη g) (collapseMap hA hAB ∘ γ) a b ≤
      DifferentialGeometry.RicciFlow.Surgery.Topology.riemannianCurveLength g γ a b := by
  have h := collapseMap_eVariationOn_le_of_cylinder_lower hA hAB hη g hlower γ a b hγ
  rw [DifferentialGeometry.RicciFlow.Surgery.Topology.riemannianCurveLength_eq_eVariationOn
      (insertedMetric hA hAB hη g) (collapseMap hA hAB ∘ γ) a b,
    DifferentialGeometry.RicciFlow.Surgery.Topology.riemannianCurveLength_eq_eVariationOn
      g γ a b]
  exact h

theorem collapseMap_riemannianEDistOf_le_of_cylinder_lower {A B η : ℝ}
    (hA : 0 < A) (hAB : 2 * A < B) (hη : 0 < η)
    (g : SmoothRiemannianMetric CollapseMapDistance.IC (DifferentialGeometry.Geometry.Neck.openCylinder B))
    (hlower : ∀ q : DifferentialGeometry.Geometry.Neck.openCylinder B, ∀ v : TangentSpace CollapseMapDistance.IC q,
      η * (roundCylinderMetric (E := CollapseMapDistance.E3) (n := 2)).inner q.val v v ≤ g.inner q v v) :
    ∀ x y : DifferentialGeometry.Geometry.Neck.openCylinder B,
      riemannianEDistOf (insertedMetric hA hAB hη g) (collapseMap hA hAB x)
          (collapseMap hA hAB y) ≤
        riemannianEDistOf g x y := by
  let F : C(DifferentialGeometry.Geometry.Neck.openCylinder B, insertionBall B) :=
    ⟨collapseMap hA hAB, continuous_collapseMap hA hAB⟩
  have hF : ⇑F = collapseMap hA hAB := rfl
  have hloc : ∀ x : DifferentialGeometry.Geometry.Neck.openCylinder B,
      ∃ U ∈ 𝓝 x, ∀ (a b : ℝ)
        (γ : ℝ → DifferentialGeometry.Geometry.Neck.openCylinder B),
        a ≤ b → ContinuousOn γ (Icc a b) → MapsTo γ (Icc a b) U →
        DifferentialGeometry.RicciFlow.Surgery.Topology.riemannianCurveLength g γ a b ≠ ⊤ →
        DifferentialGeometry.RicciFlow.Surgery.Topology.riemannianCurveLength
            (insertedMetric hA hAB hη g) (⇑F ∘ γ) a b ≤
          1 * DifferentialGeometry.RicciFlow.Surgery.Topology.riemannianCurveLength
            g γ a b := by
    intro x
    exact ⟨univ, Filter.univ_mem, fun a b γ _ hγ _ _ => by
      rw [one_mul]
      simpa only [← hF] using
        collapseMap_riemannianCurveLength_le_of_cylinder_lower hA hAB hη g hlower γ a b hγ⟩
  have hmain := DifferentialGeometry.RicciFlow.Surgery.Topology.rfs_local_to_global_length_of_ne_zero
    g (insertedMetric hA hAB hη g) F 1 (by norm_num) hloc
  intro x y
  simpa [hF, one_mul] using hmain x y

end DifferentialGeometry.RicciFlow.StandardCap
