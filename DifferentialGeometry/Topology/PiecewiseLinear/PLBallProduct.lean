import DifferentialGeometry.Topology.PiecewiseLinear.ConvexPolytope
import DifferentialGeometry.Topology.PiecewiseLinear.Product
import DifferentialGeometry.Topology.PiecewiseLinear.SimplexBoundary
import DifferentialGeometry.Topology.PiecewiseLinear.SimplexCoordinates

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

private noncomputable def modelVertex (m : ℕ) : Fin (m + 1) → (Fin m → ℝ) :=
  Fin.cases 0 fun i => Pi.single i (1 : ℝ)

private theorem modelVertex_affineIndependent (m : ℕ) :
    AffineIndependent ℝ (modelVertex m) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ (modelVertex m) 0]
  let e : Fin m ≃ {i : Fin (m + 1) // i ≠ 0} := finSuccAboveEquiv 0
  have hcomp : (fun i : Fin m => modelVertex m (e i) - modelVertex m 0) =
      fun i : Fin m => (Pi.single i (1 : ℝ) : Fin m → ℝ) := by
    funext i
    have hi : (e i : Fin (m + 1)) = Fin.succ i := by
      simp [e, finSuccAboveEquiv_apply]
    change modelVertex m (e i) - modelVertex m 0 = _
    rw [hi]
    simp [modelVertex]
  apply (linearIndependent_equiv e).mp
  change LinearIndependent ℝ (fun i : Fin m => modelVertex m (e i) -ᵥ modelVertex m 0)
  have hcomp' : (fun i : Fin m => modelVertex m (e i) -ᵥ modelVertex m 0) =
      fun i : Fin m => (Pi.single i (1 : ℝ) : Fin m → ℝ) := by
    simpa [vsub_eq_sub] using hcomp
  rw [hcomp']
  have h := (Pi.basisFun ℝ (Fin m)).linearIndependent
  have heq : (⇑(Pi.basisFun ℝ (Fin m)) : Fin m → Fin m → ℝ) = fun i => Pi.single i 1 := by
    funext i
    simp
  rwa [heq] at h

private theorem modelVertex_injective (m : ℕ) : Function.Injective (modelVertex m) :=
  (modelVertex_affineIndependent m).injective

private noncomputable abbrev modelVertices (m : ℕ) : Finset (Fin m → ℝ) :=
  Finset.univ.image (modelVertex m)

private theorem modelVertices_card (m : ℕ) : (modelVertices m).card = m + 1 := by
  rw [modelVertices, Finset.card_image_of_injective _ (modelVertex_injective m), Finset.card_univ,
    Fintype.card_fin]

private theorem modelVertices_affineIndependent (m : ℕ) :
    AffineIndependent ℝ (fun x : modelVertices m => (x : Fin m → ℝ)) := by
  have h := (modelVertex_affineIndependent m).range
  have hset : (modelVertices m : Set (Fin m → ℝ)) = Set.range (modelVertex m) := by
    ext x
    simp [modelVertices]
  let e : (modelVertices m : Set (Fin m → ℝ)) ≃ Set.range (modelVertex m) :=
    Set.equivOfEq hset
  exact (affineIndependent_equiv e).mpr (by simpa [e] using h)

private noncomputable def modelSimplex (m : ℕ) : Set (Fin m → ℝ) :=
  convexHull ℝ (modelVertices m : Set (Fin m → ℝ))

private theorem isHPolytope_modelSimplex (m : ℕ) : IsHPolytope (modelSimplex m) :=
  isHPolytope_convexHull_of_affineIndependent (modelVertices m)
    (modelVertices_affineIndependent m)

private theorem interior_modelSimplex_nonempty (m : ℕ) :
    (interior (modelSimplex m)).Nonempty := by
  rw [modelSimplex, interior_convexHull_eq_openSimplex (modelVertices_affineIndependent m)
    (by simpa using modelVertices_card m)]
  exact ⟨_, centroid_mem_openSimplex (Finset.card_pos.mp (by rw [modelVertices_card]; omega))⟩

private theorem isPLHomeomorphOn_modelSimplex (m : ℕ) :
    IsPLHomeomorphOn (Fintype.linearCombination ℝ (modelVertex m))
      (Convexity.StdSimplex.coordinateSet ℝ (Fin (m + 1))) (modelSimplex m) := by
  have h := isPLHomeomorphOn_linearCombination_of_affineIndependent (modelVertex_affineIndependent m)
  simpa [modelSimplex, modelVertices, Set.image_univ] using h

private theorem isPLBall_modelSimplex_prod (m n : ℕ) :
    IsPLBall (m + n) (modelSimplex m ×ˢ modelSimplex n) := by
  have hpoly : IsHPolytope (modelSimplex m ×ˢ modelSimplex n) :=
    (isHPolytope_modelSimplex m).prod (isHPolytope_modelSimplex n)
  have hinter : (interior (modelSimplex m ×ˢ modelSimplex n)).Nonempty := by
    rw [interior_prod_eq]
    exact (interior_modelSimplex_nonempty m).prod (interior_modelSimplex_nonempty n)
  have h := hpoly.isPLBall hinter
  simpa [Module.finrank_prod] using h

theorem IsPLBall.prod
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {m n : ℕ} {P : Set E} {Q : Set F} (hP : IsPLBall m P) (hQ : IsPLBall n Q) :
    IsPLBall (m + n) (P ×ˢ Q) := by
  obtain ⟨f, hf⟩ := hP
  obtain ⟨g, hg⟩ := hQ
  have hPmodel : IsPLHomeomorphOn
      (Fintype.linearCombination ℝ (modelVertex m) ∘
        Function.invFunOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin (m + 1))))
      P (modelSimplex m) :=
    hf.symm.trans (isPLHomeomorphOn_modelSimplex m)
  have hQmodel : IsPLHomeomorphOn
      (Fintype.linearCombination ℝ (modelVertex n) ∘
        Function.invFunOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1))))
      Q (modelSimplex n) :=
    hg.symm.trans (isPLHomeomorphOn_modelSimplex n)
  have hprod : IsPLHomeomorphOn
      (Prod.map
        (Fintype.linearCombination ℝ (modelVertex m) ∘
          Function.invFunOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin (m + 1))))
        (Fintype.linearCombination ℝ (modelVertex n) ∘
          Function.invFunOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1)))))
      (P ×ˢ Q) (modelSimplex m ×ˢ modelSimplex n) :=
    hPmodel.prodMap hQmodel
  exact (isPLBall_modelSimplex_prod m n).of_isPLHomeomorphOn hprod.symm

end DifferentialGeometry.Topology.PiecewiseLinear
