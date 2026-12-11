module

public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.SlotCurry.Defs

public section

noncomputable section

open Bundle Manifold Set
open scoped Manifold Topology ContDiff BigOperators RealInnerProductSpace

namespace DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.SlotCurry


open DifferentialGeometry.Geometry.TensorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem tensorInnerPointwise_succ_eq_sum_slot0Curry
    (g : SmoothRiemannianMetric I M) (s : ℕ) (x : M)
    (A B : TensorRSSpace 0 (s + 1) I x) :
    ∃ (n : ℕ) (e : Fin n → TangentSpace I x) (K₀ : Fin 0 → Fin n),
      n = Module.finrank ℝ (TangentSpace I x) ∧
      PointwiseInner.tensorInnerPointwise (I := I) (M := M) g 0 (s + 1) x
          (TensorRSSpace.toModel (𝕜 := ℝ) (E := E) (I := I) (M := M)
            (r := 0) (s := s + 1) (x := x) A)
          (TensorRSSpace.toModel (𝕜 := ℝ) (E := E) (I := I) (M := M)
            (r := 0) (s := s + 1) (x := x) B) =
        ∑ a : Fin n,
          PointwiseInner.tensorInnerPointwise (I := I) (M := M) g 0 s x
            (TensorRSSpace.toModel (𝕜 := ℝ) (E := E) (I := I) (M := M)
              (r := 0) (s := s) (x := x)
              (slot0Curry (I := I) (M := M) g x s e K₀ A a))
            (TensorRSSpace.toModel (𝕜 := ℝ) (E := E) (I := I) (M := M)
              (r := 0) (s := s) (x := x)
              (slot0Curry (I := I) (M := M) g x s e K₀ B a)) := by
  classical
  obtain ⟨n, e, bse, hn, hbse, horth, _hparseval, _hexp, _hrepr⟩ :=
    OrthonormalFrame.exists_tangent_orthonormalBasisS_with_norm_sum (I := I) (M := M) g s x
  have hn' : n = Module.finrank ℝ E := hn
  refine ⟨n, e, fun k => k.elim0, hn, ?_⟩
  set K₀ : Fin 0 → Fin n := fun k => k.elim0 with hK₀
  have hsingle : ∀ f : (Fin 0 → Fin n) → ℝ, (∑ K, f K) = f K₀ := fun f =>
    Finset.sum_eq_single_of_mem K₀ (Finset.mem_univ K₀)
      (fun K _ hK => absurd (Subsingleton.elim K K₀) hK)
  rw [tensorInnerPointwise_eq_sum_componentS_mul (I := I) (M := M) g 0 (s + 1) x e bse hn' hbse
    horth A B]
  rw [hsingle]
  rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (s + 1) => Fin n))
          (fun (pr : Fin n × (Fin s → Fin n)) =>
            fiberNormSqComponent (I := I) (M := M) g x 0 (s + 1) A n e K₀
                (Fin.cons pr.1 pr.2) *
              fiberNormSqComponent (I := I) (M := M) g x 0 (s + 1) B n e K₀
                (Fin.cons pr.1 pr.2))
          (fun J : Fin (s + 1) → Fin n =>
            fiberNormSqComponent (I := I) (M := M) g x 0 (s + 1) A n e K₀ J *
              fiberNormSqComponent (I := I) (M := M) g x 0 (s + 1) B n e K₀ J)
          (fun pr => by simp [Fin.consEquiv])]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [tensorInnerPointwise_eq_sum_componentS_mul (I := I) (M := M) g 0 s x e bse hn' hbse
    horth (slot0Curry (I := I) (M := M) g x s e K₀ A a)
    (slot0Curry (I := I) (M := M) g x s e K₀ B a)]
  rw [hsingle]
  refine Finset.sum_congr rfl (fun J' _ => ?_)
  rw [fiberNormSqComponent_slot0Curry (I := I) (M := M) g x s e K₀ A a J',
    fiberNormSqComponent_slot0Curry (I := I) (M := M) g x s e K₀ B a J']


end DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.SlotCurry

end
