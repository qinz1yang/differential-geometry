module

public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Module.ULift
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Group.Bounded
public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.EuclideanLocalTop
public import DifferentialGeometry.Topology.Homology.ContractibleCoverChainEvaluation
public import DifferentialGeometry.Topology.Homology.IntegralChainMaps
public import DifferentialGeometry.Topology.ThreeManifold.OrientedChartNeighborhood
public import DifferentialGeometry.Topology.Homology.SphereGenerator
public import DifferentialGeometry.Topology.ThreeManifold.ChartSimplexBlend

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Bundle Manifold Set
open scoped Simplicial Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

universe u

variable (X : Type u) [TopologicalSpace X]

def subspaceInclusion (A : Set X) : TopCat.of A ⟶ TopCat.of X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

def subspaceChainInclusion (A : Set X) : Topology.IntegralChains A ⟶ Topology.IntegralChains X :=
  Topology.integralChainsFunctor.map (subspaceInclusion X A)

abbrev RelativeIntegralChains (A : Set X) : ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  cokernel (subspaceChainInclusion X A)

abbrev RelativeIntegralHomology (A : Set X) (n : ℕ) : ModuleCat.{u} ℤ :=
  (RelativeIntegralChains X A).homology n

def absoluteToRelative (A : Set X) (n : ℕ) :
    Topology.IntegralHomology X n ⟶ RelativeIntegralHomology X A n :=
  HomologicalComplex.homologyMap (cokernel.π (subspaceChainInclusion X A)) n

abbrev LocalIntegralHomology (x : X) (n : ℕ) :=
  RelativeIntegralHomology X ({x}ᶜ) n

variable {X} {Y : Type u} [TopologicalSpace Y]

def pairSubspaceMap (f : C(X, Y)) (A : Set X) (B : Set Y)
    (hf : Set.MapsTo f A B) : TopCat.of A ⟶ TopCat.of B :=
  TopCat.ofHom ⟨fun x => ⟨f x, hf x.property⟩,
    (f.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem pair_chain_square (f : C(X, Y)) (A : Set X) (B : Set Y)
    (hf : Set.MapsTo f A B) :
    subspaceChainInclusion X A ≫ Topology.integralChainsFunctor.map (TopCat.ofHom f) =
      Topology.integralChainsFunctor.map (pairSubspaceMap f A B hf) ≫ subspaceChainInclusion Y B := by
  change Topology.integralChainsFunctor.map (subspaceInclusion X A) ≫ _ =
    _ ≫ Topology.integralChainsFunctor.map (subspaceInclusion Y B)
  rw [← Functor.map_comp, ← Functor.map_comp]
  rfl

def relativeIntegralChainMap (f : C(X, Y)) (A : Set X) (B : Set Y)
    (hf : Set.MapsTo f A B) : RelativeIntegralChains X A ⟶ RelativeIntegralChains Y B :=
  cokernel.map (subspaceChainInclusion X A) (subspaceChainInclusion Y B)
    (Topology.integralChainsFunctor.map (pairSubspaceMap f A B hf))
    (Topology.integralChainsFunctor.map (TopCat.ofHom f)) (pair_chain_square f A B hf)

def relativeIntegralHomologyMap (n : ℕ) (f : C(X, Y)) (A : Set X) (B : Set Y)
    (hf : Set.MapsTo f A B) :
    RelativeIntegralHomology X A n ⟶ RelativeIntegralHomology Y B n :=
  HomologicalComplex.homologyMap (relativeIntegralChainMap f A B hf) n

theorem absoluteToRelative_naturality (n : ℕ) (f : C(X, Y))
    (A : Set X) (B : Set Y) (hf : Set.MapsTo f A B) :
    absoluteToRelative X A n ≫ relativeIntegralHomologyMap n f A B hf =
      Topology.integralHomologyMap n f ≫ absoluteToRelative Y B n := by
  change HomologicalComplex.homologyMap (cokernel.π (subspaceChainInclusion X A)) n ≫
      HomologicalComplex.homologyMap (relativeIntegralChainMap f A B hf) n =
    HomologicalComplex.homologyMap (Topology.integralChainsFunctor.map (TopCat.ofHom f)) n ≫
      HomologicalComplex.homologyMap (cokernel.π (subspaceChainInclusion Y B)) n
  calc
    _ = HomologicalComplex.homologyMap
        (cokernel.π (subspaceChainInclusion X A) ≫ relativeIntegralChainMap f A B hf) n :=
      (HomologicalComplex.homologyMap_comp _ _ n).symm
    _ = HomologicalComplex.homologyMap
        (Topology.integralChainsFunctor.map (TopCat.ofHom f) ≫ cokernel.π (subspaceChainInclusion Y B)) n :=
      congrArg (fun φ : Topology.IntegralChains X ⟶ RelativeIntegralChains Y B =>
        HomologicalComplex.homologyMap φ n) (cokernel.π_desc _ _ _)
    _ = _ := HomologicalComplex.homologyMap_comp _ _ n

theorem absoluteToRelative_injective_of_subsingleton (A : Set X) (n : ℕ)
    (h : Subsingleton (Topology.IntegralHomology A n)) :
    Function.Injective (absoluteToRelative X A n) :=
  DifferentialGeometry.Topology.integralAbsoluteToRelative_injective_of_subsingleton n A h

theorem absoluteToRelative_compl_singleton_injective_of_subsingleton (x : X)
    (h : Subsingleton (Topology.IntegralHomology ({x}ᶜ : Set X) 3)) :
    Function.Injective (absoluteToRelative X ({x}ᶜ) 3) :=
  absoluteToRelative_injective_of_subsingleton ({x}ᶜ) 3 h

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M]

private theorem orientation_map_comp_simplex
    {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module ℝ A] [Module ℝ B] [Module ℝ C]
    (a : A ≃ₗ[ℝ] B) (b : B ≃ₗ[ℝ] C) (o : Orientation ℝ A (Fin 3)) :
    Orientation.map (Fin 3) b (Orientation.map (Fin 3) a o) =
      Orientation.map (Fin 3) (a.trans b) o := by
  induction o using Quotient.inductionOn with
  | h o => rfl

private theorem exists_tetrahedron_radius (U : Set DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (hU : IsOpen U)
    (y : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (hy : y ∈ U) :
    ∃ r : ℝ, 0 < r ∧ ∀ q : Convexity.StdSimplex ℝ (Fin 4),
      y + r • positiveTetrahedron q ∈ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU y hy
  obtain ⟨R, hR, hbound⟩ :=
    (isCompact_range positiveTetrahedron.continuous).isBounded.exists_pos_norm_le
  let r : ℝ := ε / (R + 1)
  have hden : 0 < R + 1 := by linarith
  have hr : 0 < r := div_pos hε hden
  refine ⟨r, hr, ?_⟩
  intro q
  apply hball
  have hnorm : ‖positiveTetrahedron q‖ ≤ R := hbound _ ⟨q, rfl⟩
  have hlt : r * ‖positiveTetrahedron q‖ < ε := calc
    r * ‖positiveTetrahedron q‖ ≤ r * R := mul_le_mul_of_nonneg_left hnorm hr.le
    _ < r * (R + 1) := mul_lt_mul_of_pos_left (by linarith) hr
    _ = ε := div_mul_cancel₀ ε (ne_of_gt hden)
  simpa only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
    norm_smul, Real.norm_eq_abs, abs_of_pos hr] using hlt

theorem exists_orientedChartSimplex (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) (x : M) :
    Nonempty (OrientedChartSimplex o x) := by
  let e₀ := chartAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace x
  have hx₀ : x ∈ e₀.source := mem_chart_source DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace x
  have hd₀ : MDifferentiableAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel e₀ x := by
    have hd := mdifferentiableAt_extChartAt (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) hx₀
    exact hd
  obtain ⟨Dnative, hD⟩ := isInvertible_mfderiv_extChartAt (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
    (mem_extChartAt_source (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) x)
  let D : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x ≃L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace :=
    Dnative.trans (NormedSpace.fromTangentSpace (extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel x x))
  have hD₀ : D.toContinuousLinearMap =
      mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel e₀ x := hD
  obtain ⟨L, hL⟩ := Topology.ThreeManifold.exists_orientation_adjustment
    (Orientation.map (Fin 3) D.toLinearEquiv (o.orientation x))
  let e : OpenPartialHomeomorph M DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace :=
    e₀.trans L.toHomeomorph.toOpenPartialHomeomorph
  have hx : x ∈ e.source := by
    change x ∈ e₀.source ∩ e₀ ⁻¹' Set.univ
    exact ⟨hx₀, Set.mem_univ _⟩
  have hLd : HasMFDerivAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel L (e₀ x)
      (L : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) :=
    L.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt
  have hd : MDifferentiableAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel e x :=
    hLd.mdifferentiableAt.comp x hd₀
  have hderiv : mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel e x =
      (L : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace).comp D.toContinuousLinearMap := by
    have h := mfderiv_comp x hLd.mdifferentiableAt hd₀
    change mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel e x = _ at h
    rw [hLd.mfderiv, ← hD₀] at h
    exact h
  have hbij : Function.Bijective (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel e x) := by
    rw [hderiv]
    exact L.bijective.comp D.bijective
  have hlinear :
      LinearEquiv.ofBijective (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel e x).toLinearMap hbij =
        D.toLinearEquiv.trans L.toLinearEquiv := by
    ext v
    exact DFunLike.congr_fun hderiv v
  have hpositive : Orientation.map (Fin 3)
      (LinearEquiv.ofBijective (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel e x).toLinearMap hbij)
        (o.orientation x) = standardThreeOrientation := by
    exact (congrArg (fun f => Orientation.map (Fin 3) f (o.orientation x)) hlinear).trans
      ((orientation_map_comp_simplex D.toLinearEquiv L.toLinearEquiv
        (o.orientation x)).symm.trans hL)
  obtain ⟨r, hr, hins⟩ := exists_tetrahedron_radius e.target e.open_target
    (e x) (e.map_source hx)
  exact ⟨{
    chart := e
    center_mem := hx
    differentiableAt := hd
    derivative_bijective := hbij
    positive := hpositive
    radius := r
    radius_pos := hr
    simplex_inside := hins }⟩

def OrientedChartSimplex.relativeChain {o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M} {x : M}
    (S : OrientedChartSimplex o x) :
    DifferentialGeometry.Topology.Homology.integerCoefficients ⟶ (RelativeIntegralChains M ({x}ᶜ)).X 3 :=
  Topology.singularSimplexChain S.simplex ≫ (cokernel.π (subspaceChainInclusion M ({x}ᶜ))).f 3

def orientedSimplexFace (i : Fin 4) :
    C(Convexity.StdSimplex ℝ (Fin 3), Convexity.StdSimplex ℝ (Fin 4)) :=
  ⟨Convexity.StdSimplex.map (SimplexCategory.δ i).toOrderHom,
    Convexity.StdSimplex.continuous_map ℝ (SimplexCategory.δ i).toOrderHom⟩
private theorem orientedSimplexFace_zero (i : Fin 4) (q : Convexity.StdSimplex ℝ (Fin 3)) :
    (orientedSimplexFace i q).weights i = 0 := by
  change (q.weights.mapDomain i.succAbove) i = 0
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨j, hj⟩
  exact Fin.succAbove_ne i j hj

variable {o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M} {x : M}

private theorem orientedSimplex_face_ne_center (S : OrientedChartSimplex o x)
    (i : Fin 4) (q : Convexity.StdSimplex ℝ (Fin 3)) : S.simplex (orientedSimplexFace i q) ≠ x := by
  intro heq
  have hcoord := positiveTetrahedron_face_ne_zero (orientedSimplexFace i q) i
    (orientedSimplexFace_zero i q)
  have he := congrArg S.chart heq
  change S.chart (S.chart.symm
    (S.chart x + S.radius • positiveTetrahedron (orientedSimplexFace i q))) = S.chart x at he
  rw [S.chart.right_inv (S.simplex_inside (orientedSimplexFace i q))] at he
  have hs : S.radius • positiveTetrahedron (orientedSimplexFace i q) = 0 := by
    have h := congrArg (fun y : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace => y - S.chart x) he
    simpa only [add_sub_cancel_left, sub_self] using h
  exact hcoord ((smul_eq_zero.mp hs).resolve_left (ne_of_gt S.radius_pos))

private def orientedSimplex_puncturedFace (S : OrientedChartSimplex o x) (i : Fin 4) :
    C(Convexity.StdSimplex ℝ (Fin 3), ({x}ᶜ : Set M)) :=
  ⟨fun q => ⟨S.simplex (orientedSimplexFace i q), orientedSimplex_face_ne_center S i q⟩,
    (S.simplex.continuous.comp (orientedSimplexFace i).continuous).subtype_mk
      (fun q => orientedSimplex_face_ne_center S i q)⟩

private theorem orientedSimplex_face_chain (S : OrientedChartSimplex o x) (i : Fin 4) :
    Topology.singularSimplexChain (orientedSimplex_puncturedFace S i) ≫
      (subspaceChainInclusion M ({x}ᶜ)).f 2 =
        Topology.singularSimplexChain (S.simplex.comp (orientedSimplexFace i)) := by
  exact SSet.ι_chainComplexMap_f (TopCat.toSSet.obj (TopCat.of ({x}ᶜ : Set M)))
    (TopCat.toSSet.obj (TopCat.of M))
    (TopCat.toSSet.map (subspaceInclusion M ({x}ᶜ))) DifferentialGeometry.Topology.Homology.integerCoefficients
    ((TopCat.toSSetObjEquiv (TopCat.of ({x}ᶜ : Set M)) (.op ⦋2⦌)).symm
      (orientedSimplex_puncturedFace S i))

private theorem orientedSimplex_chain_boundary (S : OrientedChartSimplex o x) :
    Topology.singularSimplexChain S.simplex ≫ (Topology.IntegralChains M).d 3 2 =
      ∑ i : Fin 4, (-1 : ℤ) ^ i.val •
        Topology.singularSimplexChain (S.simplex.comp (orientedSimplexFace i)) := by
  exact (TopCat.toSSet.obj (TopCat.of M)).ιChainComplex_d (R := DifferentialGeometry.Topology.Homology.integerCoefficients)
    ((TopCat.toSSetObjEquiv (TopCat.of M) (.op ⦋3⦌)).symm S.simplex)

theorem OrientedChartSimplex.relativeChain_boundary {o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M} {x : M}
    (S : OrientedChartSimplex o x) :
    S.relativeChain ≫ (RelativeIntegralChains M ({x}ᶜ)).d 3 2 = 0 := by
  let quotientMap := cokernel.π (subspaceChainInclusion M ({x}ᶜ))
  have hπ : (subspaceChainInclusion M ({x}ᶜ)).f 2 ≫ quotientMap.f 2 = 0 := by
    exact congrArg (fun f => f.f 2) (cokernel.condition (subspaceChainInclusion M ({x}ᶜ)))
  have hf (i : Fin 4) :
      Topology.singularSimplexChain (S.simplex.comp (orientedSimplexFace i)) ≫ quotientMap.f 2 = 0 := by
    rw [← orientedSimplex_face_chain S i, Category.assoc, hπ, comp_zero]
  unfold OrientedChartSimplex.relativeChain
  change (Topology.singularSimplexChain S.simplex ≫ quotientMap.f 3) ≫ _ = 0
  rw [Category.assoc, quotientMap.comm 3 2, ← Category.assoc, orientedSimplex_chain_boundary]
  simp only [Preadditive.sum_comp, Linear.smul_comp, hf, smul_zero, Finset.sum_const_zero]

def OrientedChartSimplex.localClass {o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M} {x : M}
    (S : OrientedChartSimplex o x) : LocalIntegralHomology M x 3 :=
  ((RelativeIntegralChains M ({x}ᶜ)).liftCycles S.relativeChain 2
    ((ComplexShape.down ℕ).next_eq' (by rfl))
    S.relativeChain_boundary ≫ (RelativeIntegralChains M ({x}ᶜ)).homologyπ 3) (ULift.up 1)

private abbrev RelativePrismVertex := Fin 2 × Fin 4
private def relativePrismCells : Fin 4 → Fin 5 → RelativePrismVertex :=
  ![![(0, 0), (1, 0), (1, 1), (1, 2), (1, 3)], ![(0, 0), (0, 1), (1, 1), (1, 2), (1, 3)], ![(0, 0), (0, 1), (0, 2), (1, 2), (1, 3)], ![(0, 0), (0, 1), (0, 2), (0, 3), (1, 3)]]
private def relativePrismSides : Fin 12 → Fin 4 → RelativePrismVertex :=
  ![![(0, 0), (1, 0), (1, 2), (1, 3)], ![(0, 0), (1, 0), (1, 1), (1, 3)], ![(0, 0), (1, 0), (1, 1), (1, 2)], ![(0, 1), (1, 1), (1, 2), (1, 3)], ![(0, 0), (0, 1), (1, 1), (1, 3)], ![(0, 0), (0, 1), (1, 1), (1, 2)], ![(0, 1), (0, 2), (1, 2), (1, 3)], ![(0, 0), (0, 2), (1, 2), (1, 3)], ![(0, 0), (0, 1), (0, 2), (1, 2)], ![(0, 1), (0, 2), (0, 3), (1, 3)], ![(0, 0), (0, 2), (0, 3), (1, 3)], ![(0, 0), (0, 1), (0, 3), (1, 3)]]
private def relativePrismSideSigns : Fin 12 → ℤ := ![1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1]
private def relativePrismEnd (b : Fin 2) : Fin 4 → RelativePrismVertex := fun j => (b, j)

private def relativePrismFaces : Fin 4 → Fin 5 → Fin 4 → RelativePrismVertex :=
  ![![![(1, 0), (1, 1), (1, 2), (1, 3)], ![(0, 0), (1, 1), (1, 2), (1, 3)], ![(0, 0), (1, 0), (1, 2), (1, 3)], ![(0, 0), (1, 0), (1, 1), (1, 3)], ![(0, 0), (1, 0), (1, 1), (1, 2)]],
    ![![(0, 1), (1, 1), (1, 2), (1, 3)], ![(0, 0), (1, 1), (1, 2), (1, 3)], ![(0, 0), (0, 1), (1, 2), (1, 3)], ![(0, 0), (0, 1), (1, 1), (1, 3)], ![(0, 0), (0, 1), (1, 1), (1, 2)]],
    ![![(0, 1), (0, 2), (1, 2), (1, 3)], ![(0, 0), (0, 2), (1, 2), (1, 3)], ![(0, 0), (0, 1), (1, 2), (1, 3)], ![(0, 0), (0, 1), (0, 2), (1, 3)], ![(0, 0), (0, 1), (0, 2), (1, 2)]],
    ![![(0, 1), (0, 2), (0, 3), (1, 3)], ![(0, 0), (0, 2), (0, 3), (1, 3)], ![(0, 0), (0, 1), (0, 3), (1, 3)], ![(0, 0), (0, 1), (0, 2), (1, 3)], ![(0, 0), (0, 1), (0, 2), (0, 3)]]]

private theorem relativePrismFaces_eq (k : Fin 4) (i : Fin 5) :
    (fun j => relativePrismCells k (i.succAbove j)) = relativePrismFaces k i := by
  fin_cases k <;> fin_cases i <;> funext j <;> fin_cases j <;> rfl

private theorem relativePrismEnd_eq (b : Fin 2) :
    relativePrismEnd b = ![(b, 0), (b, 1), (b, 2), (b, 3)] := by
  funext j
  fin_cases j <;> rfl

private theorem relativePrism_finite_boundary {A : Type*} [AddCommGroup A]
    (F : (Fin 4 → RelativePrismVertex) → A) :
    (∑ k : Fin 4, (-1 : ℤ) ^ k.val •
      ∑ i : Fin 5, (-1 : ℤ) ^ i.val •
        F (fun j => relativePrismCells k (i.succAbove j))) =
      F (relativePrismEnd 1) - F (relativePrismEnd 0) +
        ∑ k : Fin 12, relativePrismSideSigns k • F (relativePrismSides k) := by
  simp only [relativePrismFaces_eq, relativePrismEnd_eq]
  norm_num [relativePrismFaces, relativePrismSides, relativePrismSideSigns,
    Fin.sum_univ_succ]
  abel

private def relativePrismAffine {n : ℕ} (v : Fin (n + 1) → RelativePrismVertex) :
    C(Convexity.StdSimplex ℝ (Fin (n + 1)), unitInterval × Convexity.StdSimplex ℝ (Fin 4)) where
  toFun q :=
    (⟨(Convexity.StdSimplex.map (fun j => (v j).1) q).weights 1,
      (Convexity.StdSimplex.map (fun j => (v j).1) q).weights_nonneg 1,
      Convexity.StdSimplex.weights_apply_le_one _ _⟩, Convexity.StdSimplex.map (fun j => (v j).2) q)
  continuous_toFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact (Convexity.StdSimplex.continuous_weights_apply ℝ 1).comp
        (Convexity.StdSimplex.continuous_map ℝ (fun j => (v j).1))
    · exact Convexity.StdSimplex.continuous_map ℝ (fun j => (v j).2)

private def relativePrismFace (n : ℕ) (i : Fin (n + 2)) :
    C(Convexity.StdSimplex ℝ (Fin (n + 1)), Convexity.StdSimplex ℝ (Fin (n + 2))) :=
  ⟨Convexity.StdSimplex.map (SimplexCategory.δ i).toOrderHom,
    Convexity.StdSimplex.continuous_map ℝ (SimplexCategory.δ i).toOrderHom⟩

private theorem relativePrismAffine_face {n : ℕ}
    (v : Fin (n + 2) → RelativePrismVertex) (i : Fin (n + 2)) :
    (relativePrismAffine v).comp (relativePrismFace n i) =
      relativePrismAffine (fun j => v (i.succAbove j)) := by
  apply ContinuousMap.ext
  intro q
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg (fun s : Convexity.StdSimplex ℝ (Fin 2) => s.weights 1)
      (q.map_map i.succAbove (fun j => (v j).1))
  · exact q.map_map i.succAbove (fun j => (v j).2)

private theorem relativePrismAffine_end (b : Fin 2) (q : Convexity.StdSimplex ℝ (Fin 4)) :
    relativePrismAffine (relativePrismEnd b) q = (⟨b.val, by
      constructor
      · exact Nat.cast_nonneg _
      · exact_mod_cast (show b.val ≤ 1 by omega)⟩, q) := by
  apply Prod.ext
  · apply Subtype.ext
    change (Convexity.StdSimplex.map (fun _ : Fin 4 => b) q).weights 1 = (b.val : ℝ)
    rw [Convexity.StdSimplex.map_const]
    fin_cases b <;> simp
  · exact q.map_id

private theorem relativePrism_side_missing (k : Fin 12) :
    ∃ i : Fin 4, ∀ j : Fin 4, (relativePrismSides k j).2 ≠ i := by
  fin_cases k <;> decide

private theorem relativePrism_side_boundary (k : Fin 12)
    (q : Convexity.StdSimplex ℝ (Fin 4)) :
    ∃ i : Fin 4, (relativePrismAffine (relativePrismSides k) q).2.weights i = 0 := by
  obtain ⟨i, hi⟩ := relativePrism_side_missing k
  refine ⟨i, ?_⟩
  change (q.weights.mapDomain (fun j => (relativePrismSides k j).2)) i = 0
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨j, hj⟩
  exact hi j hj

private theorem relativePrism_singular_boundary {X : Type u} [TopologicalSpace X] {n : ℕ}
    (s : C(Convexity.StdSimplex ℝ (Fin (n + 2)), X)) :
    Topology.singularSimplexChain s ≫ (Topology.IntegralChains X).d (n + 1) n =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        Topology.singularSimplexChain (s.comp (relativePrismFace n i)) := by
  exact (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex_d (R := DifferentialGeometry.Topology.Homology.integerCoefficients)
    ((TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋n + 1⦌)).symm s)

private def relativePrismChain {X : Type u} [TopologicalSpace X]
    {f g : C(Convexity.StdSimplex ℝ (Fin 4), X)} (H : f.Homotopy g) :
    DifferentialGeometry.Topology.Homology.integerCoefficients ⟶ (Topology.IntegralChains X).X 4 :=
  ∑ k : Fin 4, (-1 : ℤ) ^ k.val •
    Topology.singularSimplexChain (H.toContinuousMap.comp (relativePrismAffine (relativePrismCells k)))

private theorem relativePrism_end_maps {X : Type u} [TopologicalSpace X]
    {f g : C(Convexity.StdSimplex ℝ (Fin 4), X)} (H : f.Homotopy g) :
    H.toContinuousMap.comp (relativePrismAffine (relativePrismEnd 0)) = f ∧
      H.toContinuousMap.comp (relativePrismAffine (relativePrismEnd 1)) = g := by
  constructor
  · ext q
    change H (relativePrismAffine (relativePrismEnd 0) q) = f q
    have he : relativePrismAffine (relativePrismEnd 0) q = (0, q) := by
      convert relativePrismAffine_end 0 q using 1
      norm_num
    rw [he]
    exact H.map_zero_left q
  · ext q
    change H (relativePrismAffine (relativePrismEnd 1) q) = g q
    have he : relativePrismAffine (relativePrismEnd 1) q = (1, q) := by
      convert relativePrismAffine_end 1 q using 1
      norm_num
    rw [he]
    exact H.map_one_left q

private theorem relativePrismChain_boundary {X : Type u} [TopologicalSpace X]
    {f g : C(Convexity.StdSimplex ℝ (Fin 4), X)} (H : f.Homotopy g) :
    relativePrismChain H ≫ (Topology.IntegralChains X).d 4 3 =
      Topology.singularSimplexChain g - Topology.singularSimplexChain f +
        ∑ k : Fin 12, relativePrismSideSigns k •
          Topology.singularSimplexChain (H.toContinuousMap.comp (relativePrismAffine (relativePrismSides k))) := by
  simp only [relativePrismChain, Preadditive.sum_comp, Linear.smul_comp,
    relativePrism_singular_boundary, ContinuousMap.comp_assoc, relativePrismAffine_face]
  have h := relativePrism_finite_boundary
    (fun v => Topology.singularSimplexChain (H.toContinuousMap.comp (relativePrismAffine v)))
  simpa only [(relativePrism_end_maps H).1, (relativePrism_end_maps H).2] using h

private def relativePrism_puncturedSide {X : Type u} [TopologicalSpace X] (x : X)
    {f g : C(Convexity.StdSimplex ℝ (Fin 4), X)} (H : f.Homotopy g)
    (hside : ∀ (t : unitInterval) (q : Convexity.StdSimplex ℝ (Fin 4)),
      (∃ i : Fin 4, q.weights i = 0) → H (t, q) ≠ x) (k : Fin 12) :
    C(Convexity.StdSimplex ℝ (Fin 4), ({x}ᶜ : Set X)) :=
  ⟨fun q => ⟨H (relativePrismAffine (relativePrismSides k) q),
    hside _ _ (relativePrism_side_boundary k q)⟩,
    (H.continuous.comp (relativePrismAffine (relativePrismSides k)).continuous).subtype_mk
      (fun q => hside _ _ (relativePrism_side_boundary k q))⟩

private theorem relativePrism_side_zero {X : Type u} [TopologicalSpace X] (x : X)
    {f g : C(Convexity.StdSimplex ℝ (Fin 4), X)} (H : f.Homotopy g)
    (hside : ∀ (t : unitInterval) (q : Convexity.StdSimplex ℝ (Fin 4)),
      (∃ i : Fin 4, q.weights i = 0) → H (t, q) ≠ x) (k : Fin 12) :
    Topology.singularSimplexChain (H.toContinuousMap.comp (relativePrismAffine (relativePrismSides k))) ≫
      (cokernel.π (subspaceChainInclusion X ({x}ᶜ))).f 3 = 0 := by
  have hf : Topology.singularSimplexChain (relativePrism_puncturedSide x H hside k) ≫
      (subspaceChainInclusion X ({x}ᶜ)).f 3 =
        Topology.singularSimplexChain (H.toContinuousMap.comp (relativePrismAffine (relativePrismSides k))) :=
    SSet.ι_chainComplexMap_f (TopCat.toSSet.obj (TopCat.of ({x}ᶜ : Set X)))
      (TopCat.toSSet.obj (TopCat.of X))
      (TopCat.toSSet.map (subspaceInclusion X ({x}ᶜ))) DifferentialGeometry.Topology.Homology.integerCoefficients
      ((TopCat.toSSetObjEquiv (TopCat.of ({x}ᶜ : Set X)) (.op ⦋3⦌)).symm
        (relativePrism_puncturedSide x H hside k))
  have hzero : (subspaceChainInclusion X ({x}ᶜ)).f 3 ≫
      (cokernel.π (subspaceChainInclusion X ({x}ᶜ))).f 3 = 0 :=
    congrArg (fun φ => φ.f 3) (cokernel.condition (subspaceChainInclusion X ({x}ᶜ)))
  rw [← hf, Category.assoc, hzero, comp_zero]

theorem OrientedChartSimplex.localClass_eq_of_simplexFamily
    {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] {o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M} {x : M}
    (S T : OrientedChartSimplex o x) (H : S.simplex.Homotopy T.simplex)
    (hside : ∀ (t : unitInterval) (q : Convexity.StdSimplex ℝ (Fin 4)),
      (∃ i : Fin 4, q.weights i = 0) → H (t, q) ≠ x) :
    S.localClass = T.localClass := by
  let K := RelativeIntegralChains M ({x}ᶜ)
  let quotientMap := cokernel.π (subspaceChainInclusion M ({x}ᶜ))
  let W : DifferentialGeometry.Topology.Homology.integerCoefficients ⟶ K.X 4 := -(relativePrismChain H ≫ quotientMap.f 4)
  have hb : S.relativeChain - T.relativeChain = W ≫ K.d 4 3 := by
    have h := congrArg (fun φ : DifferentialGeometry.Topology.Homology.integerCoefficients ⟶ (Topology.IntegralChains M).X 3 =>
      φ ≫ quotientMap.f 3) (relativePrismChain_boundary H)
    have hside' (k : Fin 12) :
        Topology.singularSimplexChain (H.toContinuousMap.comp
          (relativePrismAffine (relativePrismSides k))) ≫ quotientMap.f 3 = 0 :=
      relativePrism_side_zero x H hside k
    simp only [Preadditive.add_comp, Preadditive.sub_comp, Preadditive.sum_comp,
      Linear.smul_comp, hside', smul_zero, Finset.sum_const_zero, add_zero] at h
    have hd := quotientMap.comm 4 3
    dsimp [W]
    rw [Preadditive.neg_comp, Category.assoc, hd, ← Category.assoc, h]
    change S.relativeChain - T.relativeChain = -(T.relativeChain - S.relativeChain)
    abel
  let z (R : OrientedChartSimplex o x) : DifferentialGeometry.Topology.Homology.integerCoefficients ⟶ K.cycles 3 :=
    K.liftCycles R.relativeChain 2 ((ComplexShape.down ℕ).next_eq' (by rfl))
      R.relativeChain_boundary
  have hz : z S - z T =
      K.liftCycles (S.relativeChain - T.relativeChain) 2
        ((ComplexShape.down ℕ).next_eq' (by rfl)) (by
          rw [Preadditive.sub_comp, S.relativeChain_boundary, T.relativeChain_boundary, sub_self]) := by
    apply (cancel_mono (K.iCycles 3)).mp
    simp only [Preadditive.sub_comp, HomologicalComplex.liftCycles_i, z]
  have hzero : (z S - z T) ≫ K.homologyπ 3 = 0 := by
    rw [hz]
    exact K.liftCycles_homologyπ_eq_zero_of_boundary _ 2
      ((ComplexShape.down ℕ).next_eq' (by rfl)) W hb
  have he : z S ≫ K.homologyπ 3 = z T ≫ K.homologyπ 3 := by
    simpa only [Preadditive.sub_comp, sub_eq_zero] using hzero
  exact congrArg (fun φ : DifferentialGeometry.Topology.Homology.integerCoefficients ⟶ LocalIntegralHomology M x 3 =>
    φ (ULift.up 1)) he

private def tetrahedronContract (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1)
    (q : Convexity.StdSimplex ℝ (Fin 4)) : Convexity.StdSimplex ℝ (Fin 4) :=
  { weights := Finsupp.equivFunOnFinite.symm (fun j => a * q.weights j + (1 - a) / 4)
    nonneg := by
      intro j
      exact add_nonneg (mul_nonneg ha.1 (q.weights_nonneg j))
        (div_nonneg (sub_nonneg.mpr ha.2) (by norm_num))
    total := by
      rw [Finsupp.sum_fintype _ _ (by simp)]
      simp only [Finsupp.coe_equivFunOnFinite_symm,
        Finset.sum_add_distrib, ← Finset.mul_sum, q.total_of_fintype,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring }

private theorem positiveTetrahedron_contract (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1)
    (q : Convexity.StdSimplex ℝ (Fin 4)) :
    positiveTetrahedron (tetrahedronContract a ha q) = a • positiveTetrahedron q := by
  ext i
  rw [positiveTetrahedron_coordinate]
  change (a * q.weights i.succ + (1 - a) / 4) - (a * q.weights 0 + (1 - a) / 4) =
    a * positiveTetrahedron q i
  rw [positiveTetrahedron_coordinate]
  ring

private theorem positive_simplex_smaller_radius
    {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] {o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M} {x : M}
    (S : OrientedChartSimplex o x) {r : ℝ} (hr : 0 ≤ r) (hrS : r ≤ S.radius)
    (q : Convexity.StdSimplex ℝ (Fin 4)) :
    S.chart x + r • positiveTetrahedron q ∈ S.chart.target := by
  let a := r / S.radius
  have ha : a ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hr S.radius_pos.le, (div_le_one S.radius_pos).mpr hrS⟩
  have he : S.radius • positiveTetrahedron (tetrahedronContract a ha q) =
      r • positiveTetrahedron q := by
    rw [positiveTetrahedron_contract, smul_smul]
    congr 1
    dsimp [a]
    field_simp [ne_of_gt S.radius_pos]
  have h := S.simplex_inside (tetrahedronContract a ha q)
  rw [he] at h
  exact h

theorem OrientedChartSimplex.exists_sameChart_simplexFamily
    {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] {o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M} {x : M}
    (S T : OrientedChartSimplex o x) (hchart : S.chart = T.chart) :
    ∃ H : S.simplex.Homotopy T.simplex,
      ∀ (t : unitInterval) (q : Convexity.StdSimplex ℝ (Fin 4)),
        (∃ i : Fin 4, q.weights i = 0) → H (t, q) ≠ x := by
  let r (t : unitInterval) : ℝ := (1 - (t : ℝ)) * S.radius + (t : ℝ) * T.radius
  have hrLower (t : unitInterval) : min S.radius T.radius ≤ r t := by
    have h₁ := mul_nonneg (sub_nonneg.mpr t.property.2)
      (sub_nonneg.mpr (min_le_left S.radius T.radius))
    have h₂ := mul_nonneg t.property.1
      (sub_nonneg.mpr (min_le_right S.radius T.radius))
    dsimp [r]
    nlinarith
  have hrPos (t : unitInterval) : 0 < r t :=
    lt_of_lt_of_le (lt_min S.radius_pos T.radius_pos) (hrLower t)
  have hrUpper (t : unitInterval) : r t ≤ max S.radius T.radius := by
    have h₁ := mul_nonneg (sub_nonneg.mpr t.property.2)
      (sub_nonneg.mpr (le_max_left S.radius T.radius))
    have h₂ := mul_nonneg t.property.1
      (sub_nonneg.mpr (le_max_right S.radius T.radius))
    dsimp [r]
    nlinarith
  have hinside (t : unitInterval) (q : Convexity.StdSimplex ℝ (Fin 4)) :
      S.chart x + r t • positiveTetrahedron q ∈ S.chart.target := by
    by_cases hST : S.radius ≤ T.radius
    · have hrT : r t ≤ T.radius := by simpa only [max_eq_right hST] using hrUpper t
      have h := positive_simplex_smaller_radius T (hrPos t).le hrT q
      simpa only [← hchart] using h
    · have hrS : r t ≤ S.radius := by
        simpa only [max_eq_left (le_of_not_ge hST)] using hrUpper t
      exact positive_simplex_smaller_radius S (hrPos t).le hrS q
  let H : S.simplex.Homotopy T.simplex := {
    toFun := fun p => S.chart.symm (S.chart x + r p.1 • positiveTetrahedron p.2)
    continuous_toFun := S.chart.continuousOn_symm.comp_continuous
      (by
        have hr : Continuous r := by dsimp [r]; fun_prop
        exact continuous_const.add ((hr.comp continuous_fst).smul
          (positiveTetrahedron.continuous.comp continuous_snd)))
      (fun p => hinside p.1 p.2)
    map_zero_left := fun q => by
      change S.chart.symm (S.chart x + r 0 • positiveTetrahedron q) = S.simplex q
      simp [r, OrientedChartSimplex.simplex]
    map_one_left := fun q => by
      change S.chart.symm (S.chart x + r 1 • positiveTetrahedron q) = T.simplex q
      rw [hchart]
      simp [r, OrientedChartSimplex.simplex] }
  refine ⟨H, ?_⟩
  intro t q hboundary hzero
  obtain ⟨i, hi⟩ := hboundary
  have hq := positiveTetrahedron_face_ne_zero q i hi
  have he := congrArg S.chart hzero
  change S.chart (S.chart.symm (S.chart x + r t • positiveTetrahedron q)) = S.chart x at he
  rw [S.chart.right_inv (hinside t q)] at he
  have hs : r t • positiveTetrahedron q = 0 := by
    have h := congrArg (fun y : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace => y - S.chart x) he
    simpa only [add_sub_cancel_left, sub_self] using h
  exact hq ((smul_eq_zero.mp hs).resolve_left (ne_of_gt (hrPos t)))

theorem OrientedChartSimplex.localClass_eq_of_sameChart
    {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] {o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M} {x : M}
    (S T : OrientedChartSimplex o x) (hchart : S.chart = T.chart) :
    S.localClass = T.localClass := by
  obtain ⟨H, hH⟩ := S.exists_sameChart_simplexFamily T hchart
  exact S.localClass_eq_of_simplexFamily T H hH

theorem OrientedChartSimplex.localClass_eq_of_positive_charts
    (S T : OrientedChartSimplex o x) : S.localClass = T.localClass := by
  obtain ⟨H, hH⟩ := S.exists_positiveCharts_simplexFamily T
  exact S.localClass_eq_of_simplexFamily T H hH

theorem exists_unique_localOrientationClass (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) (x : M) :
    ∃! xi : LocalIntegralHomology M x 3, ∀ S : OrientedChartSimplex o x, S.localClass = xi := by
  obtain ⟨S⟩ := exists_orientedChartSimplex o x
  exact ⟨S.localClass, fun T => T.localClass_eq_of_positive_charts S,
    fun xi hxi => (hxi S).symm⟩

def localOrientationClass (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) (x : M) :
    LocalIntegralHomology M x 3 :=
  Classical.choose (exists_unique_localOrientationClass o x)

theorem localOrientationClass_spec (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) (x : M)
    (S : OrientedChartSimplex o x) : S.localClass = localOrientationClass o x :=
  (Classical.choose_spec (exists_unique_localOrientationClass o x)).1 S

omit [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] in
noncomputable def localIntegralHomologyEquivInt (x : M) :
    LocalIntegralHomology M x 3 ≃ₗ[ℤ] ℤ := by
  haveI : T1Space M := ChartedSpace.t1Space DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M
  let uliftChart := (Homeomorph.ulift (X := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)).symm.toOpenPartialHomeomorph
  letI : InnerProductSpace ℝ (ULift.{u} DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) :=
    { inner := fun x y => inner ℝ x.down y.down
      norm_sq_eq_re_inner := fun x => norm_sq_eq_re_inner x.down
      conj_inner_symm := fun x y => inner_conj_symm x.down y.down
      add_left := fun x y z => inner_add_left x.down y.down z.down
      smul_left := fun x y r => inner_smul_left x.down y.down r }
  letI : ChartedSpace (ULift.{u} DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) M :=
    { atlas := (fun e : OpenPartialHomeomorph M DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace => e.trans uliftChart) ''
        atlas DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M
      chartAt := fun x => (chartAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace x).trans uliftChart
      mem_chart_source := fun x => by
        rw [OpenPartialHomeomorph.trans_source]
        exact ⟨mem_chart_source DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace x, trivial⟩
      chart_mem_atlas := fun x => ⟨chartAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace x, chart_mem_atlas DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace x, rfl⟩ }
  have hfin : Module.finrank ℝ (ULift.{u} DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) = 1 + 2 :=
    (ULift.moduleEquiv (R := ℝ) (M := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)).finrank_eq.trans (by simp)
  exact DifferentialGeometry.Topology.integralManifoldLocalTopEquiv
    (E := ULift.{u} DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) 1 hfin M x

theorem localOrientationClass_generator_of_isUnit (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) (x : M)
    (h : IsUnit (localIntegralHomologyEquivInt (M := M) x (localOrientationClass o x))) :
    Function.Bijective (fun z : ℤ => z • localOrientationClass o x) := by
  have localOrientationClass_generator_of_isUnit_aux :
      ∀ (e : LocalIntegralHomology M x 3 ≃ₗ[ℤ] ℤ),
        IsUnit (e (localOrientationClass o x)) →
          Function.Bijective (fun z : ℤ => z • localOrientationClass o x) := by
    intro e he
    obtain ⟨u, hu⟩ := he
    have hfun : (fun z : ℤ => z • localOrientationClass o x) =
        fun z : ℤ => e.symm ((z : ℤ) * (u : ℤ)) := by
      funext z
      apply e.injective
      rw [map_zsmul, hu, smul_eq_mul, LinearEquiv.apply_symm_apply]
    rw [hfun]
    constructor
    · intro a b hab
      have h2 : (a : ℤ) * (u : ℤ) = (b : ℤ) * (u : ℤ) := e.symm.injective hab
      exact mul_right_cancel₀ (Units.ne_zero u) h2
    · intro w
      refine ⟨e w * ((u⁻¹ : ℤˣ) : ℤ), ?_⟩
      change e.symm ((e w * ((u⁻¹ : ℤˣ) : ℤ)) * (u : ℤ)) = w
      rw [mul_assoc, Units.inv_mul, mul_one, e.symm_apply_apply]
  exact localOrientationClass_generator_of_isUnit_aux
    (localIntegralHomologyEquivInt (M := M) x) h

section ZsmulGenerator

variable {A : Type*} [AddCommGroup A] [Module ℤ A]

theorem isUnit_apply_iff_bijective_zsmul (e : A ≃ₗ[ℤ] ℤ) (c : A) :
    IsUnit (e c) ↔ Function.Bijective (fun z : ℤ => z • c) :=
  (DifferentialGeometry.Topology.isGenerator_iff_exists_isUnit e c).symm.trans
    (DifferentialGeometry.Topology.bijective_zsmul_iff_forall_exists_zsmul e c).symm

theorem isUnit_apply_iff_exists_surjective_functional (e : A ≃ₗ[ℤ] ℤ) (c : A) :
    IsUnit (e c) ↔ ∃ φ : A →ₗ[ℤ] ℤ, Function.Surjective φ ∧ φ c = 1 :=
  (DifferentialGeometry.Topology.isGenerator_iff_exists_isUnit e c).symm.trans
    (DifferentialGeometry.Topology.isGenerator_iff_exists_surjective_functional e c)

theorem isUnit_apply_iff_forall_exists_zsmul (e : A ≃ₗ[ℤ] ℤ) (c : A) :
    IsUnit (e c) ↔ ∀ a : A, ∃ k : ℤ, a = k • c :=
  (DifferentialGeometry.Topology.isGenerator_iff_exists_isUnit e c).symm

theorem bijective_zsmul_iff_of_linearEquiv {B : Type*} [AddCommGroup B] [Module ℤ B]
    (f : A ≃ₗ[ℤ] B) (c : A) :
    Function.Bijective (fun z : ℤ => z • f c) ↔ Function.Bijective (fun z : ℤ => z • c) := by
  have hfun : (fun z : ℤ => z • f c) = ⇑f ∘ fun z : ℤ => z • c := by
    funext z
    rw [Function.comp_apply, map_zsmul]
  rw [hfun]
  exact Equiv.comp_bijective (fun z : ℤ => z • c) f.toEquiv

end ZsmulGenerator

theorem localOrientationClass_generator_iff_isUnit (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) (x : M) :
    Function.Bijective (fun z : ℤ => z • localOrientationClass o x) ↔
      IsUnit (localIntegralHomologyEquivInt (M := M) x (localOrientationClass o x)) :=
  (isUnit_apply_iff_bijective_zsmul (localIntegralHomologyEquivInt (M := M) x)
    (localOrientationClass o x)).symm

theorem localOrientationClass_generator_iff_exists_surjective_functional
    (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) (x : M) :
    Function.Bijective (fun z : ℤ => z • localOrientationClass o x) ↔
      ∃ φ : LocalIntegralHomology M x 3 →ₗ[ℤ] ℤ,
        Function.Surjective φ ∧ φ (localOrientationClass o x) = 1 :=
  (localOrientationClass_generator_iff_isUnit o x).trans
    (isUnit_apply_iff_exists_surjective_functional _ _)

theorem localOrientationClass_generator_iff_forall_exists_zsmul
    (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) (x : M) :
    Function.Bijective (fun z : ℤ => z • localOrientationClass o x) ↔
      ∀ a : LocalIntegralHomology M x 3, ∃ k : ℤ, a = k • localOrientationClass o x :=
  (localOrientationClass_generator_iff_isUnit o x).trans
    (isUnit_apply_iff_forall_exists_zsmul _ _)

theorem localOrientationClass_generator_of_exists_surjective_functional
    (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) (x : M)
    (φ : LocalIntegralHomology M x 3 →ₗ[ℤ] ℤ) (hφ : Function.Surjective φ)
    (h : φ (localOrientationClass o x) = 1) :
    Function.Bijective (fun z : ℤ => z • localOrientationClass o x) :=
  (localOrientationClass_generator_iff_exists_surjective_functional o x).mpr ⟨φ, hφ, h⟩

section

open DifferentialGeometry.Topology

def integralSimplexChainMap {X : Type u} [TopologicalSpace X] (n : ℕ)
    (σ : C(Convexity.StdSimplex ℝ (Fin (n + 1)), X)) :
    integralSingularCoefficients ⟶ (integralSingularChains X).X n :=
  (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
    ((TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋n⦌)).symm σ)

def euclideanPuncturedFace {X : Type u} [TopologicalSpace X] (p : X)
    (σ : C(Convexity.StdSimplex ℝ (Fin 4), X))
    (hσ : ∀ (i : Fin 4) (q : Convexity.StdSimplex ℝ (Fin 3)), σ (orientedSimplexFace i q) ≠ p)
    (i : Fin 4) : C(Convexity.StdSimplex ℝ (Fin 3), ({p}ᶜ : Set X)) :=
  ⟨fun q => ⟨σ (orientedSimplexFace i q), hσ i q⟩,
    (σ.continuous.comp (orientedSimplexFace i).continuous).subtype_mk _⟩

set_option backward.isDefEq.respectTransparency false in
private theorem euclideanPuncturedFace_chain {X : Type u} [TopologicalSpace X] (p : X)
    (σ : C(Convexity.StdSimplex ℝ (Fin 4), X))
    (hσ : ∀ (i : Fin 4) (q : Convexity.StdSimplex ℝ (Fin 3)), σ (orientedSimplexFace i q) ≠ p)
    (i : Fin 4) :
    integralSimplexChainMap 2 (euclideanPuncturedFace p σ hσ i) ≫
      (integralSingularChainMap (singularSubspaceInclusion ({(p : X)}ᶜ : Set X))).f 2 =
        integralSimplexChainMap 2 (σ.comp (orientedSimplexFace i)) :=
  SSet.ι_chainComplexMap_f (TopCat.toSSet.obj (TopCat.of ({p}ᶜ : Set X)))
    (TopCat.toSSet.obj (TopCat.of X))
    (TopCat.toSSet.map (TopCat.ofHom (singularSubspaceInclusion ({(p : X)}ᶜ : Set X))))
    integralSingularCoefficients
    ((TopCat.toSSetObjEquiv (TopCat.of ({p}ᶜ : Set X)) (.op ⦋2⦌)).symm
      (euclideanPuncturedFace p σ hσ i))

set_option backward.isDefEq.respectTransparency false in
private theorem euclideanSimplexChain_boundary {X : Type u} [TopologicalSpace X]
    (σ : C(Convexity.StdSimplex ℝ (Fin 4), X)) :
    integralSimplexChainMap 3 σ ≫ (integralSingularChains X).d 3 2 =
      ∑ i : Fin 4, (-1 : ℤ) ^ i.val •
        integralSimplexChainMap 2 (σ.comp (orientedSimplexFace i)) :=
  (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex_d (R := integralSingularCoefficients)
    ((TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋3⦌)).symm σ)

set_option backward.isDefEq.respectTransparency false in
theorem euclideanRelativeChain_boundary {X : Type u} [TopologicalSpace X] (p : X)
    (σ : C(Convexity.StdSimplex ℝ (Fin 4), X))
    (hσ : ∀ (i : Fin 4) (q : Convexity.StdSimplex ℝ (Fin 3)), σ (orientedSimplexFace i q) ≠ p) :
    (integralSimplexChainMap 3 σ ≫ (cokernel.π (integralSingularChainMap
      (singularSubspaceInclusion ({(p : X)}ᶜ : Set X)))).f 3) ≫
      (integralRelativeChains ({(p : X)}ᶜ : Set X)).d 3 2 = 0 := by
  let quotientMap := cokernel.π (integralSingularChainMap
    (singularSubspaceInclusion ({(p : X)}ᶜ : Set X)))
  have hπ : (integralSingularChainMap (singularSubspaceInclusion ({(p : X)}ᶜ : Set X))).f 2 ≫
      quotientMap.f 2 = 0 :=
    congrArg (fun f => f.f 2) (cokernel.condition
      (integralSingularChainMap (singularSubspaceInclusion ({(p : X)}ᶜ : Set X))))
  have hf (i : Fin 4) :
      integralSimplexChainMap 2 (σ.comp (orientedSimplexFace i)) ≫ quotientMap.f 2 = 0 := by
    rw [← euclideanPuncturedFace_chain p σ hσ i, Category.assoc, hπ, comp_zero]
  change (integralSimplexChainMap 3 σ ≫ quotientMap.f 3) ≫
    (cokernel (integralSingularChainMap (singularSubspaceInclusion ({(p : X)}ᶜ : Set X)))).d 3 2 = 0
  rw [Category.assoc, quotientMap.comm 3 2, ← Category.assoc, euclideanSimplexChain_boundary]
  simp only [Preadditive.sum_comp, Linear.smul_comp, hf, smul_zero, Finset.sum_const_zero]

def simplexLocalClass {X : Type u} [TopologicalSpace X] (p : X)
    (σ : C(Convexity.StdSimplex ℝ (Fin 4), X))
    (hσ : ∀ (i : Fin 4) (q : Convexity.StdSimplex ℝ (Fin 3)), σ (orientedSimplexFace i q) ≠ p) :
    integralLocalHomology 3 p :=
  ((integralRelativeChains ({(p : X)}ᶜ : Set X)).liftCycles
      (integralSimplexChainMap 3 σ ≫ (cokernel.π (integralSingularChainMap
        (singularSubspaceInclusion ({(p : X)}ᶜ : Set X)))).f 3) 2
      ((ComplexShape.down ℕ).next_eq' (by rfl))
      (euclideanRelativeChain_boundary p σ hσ) ≫
    (integralRelativeChains ({(p : X)}ᶜ : Set X)).homologyπ 3) (ULift.up 1)

def liftedPositiveTetrahedron :
    C(Convexity.StdSimplex ℝ (Fin 4), DifferentialGeometry.Topology.liftedSphereSpace.{u} 1) where
  toFun q := (ULift.up (positiveTetrahedron q) : DifferentialGeometry.Topology.liftedSphereSpace.{u} 1)
  continuous_toFun :=
    (Homeomorph.ulift (X := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) : DifferentialGeometry.Topology.liftedSphereSpace.{u} 1 ≃ₜ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace).symm.continuous.comp
      positiveTetrahedron.continuous

theorem liftedPositiveTetrahedron_face_ne_zero (i : Fin 4)
    (q : Convexity.StdSimplex ℝ (Fin 3)) :
    liftedPositiveTetrahedron (orientedSimplexFace i q) ≠ (0 : DifferentialGeometry.Topology.liftedSphereSpace.{u} 1) := by
  intro hh
  exact positiveTetrahedron_face_ne_zero (orientedSimplexFace i q) i
    (orientedSimplexFace_zero i q) (ULift.up_inj.mp hh)

def euclideanStandardSimplexClass : integralLocalHomology 3 (0 : DifferentialGeometry.Topology.liftedSphereSpace.{u} 1) :=
  simplexLocalClass (0 : DifferentialGeometry.Topology.liftedSphereSpace.{u} 1) liftedPositiveTetrahedron
    (fun i q => liftedPositiveTetrahedron_face_ne_zero i q)

def puncturedSimplexBoundary {X : Type u} [TopologicalSpace X] (p : X)
    (σ : C(Convexity.StdSimplex ℝ (Fin 4), X))
    (hσ : ∀ (i : Fin 4) (q : Convexity.StdSimplex ℝ (Fin 3)), σ (orientedSimplexFace i q) ≠ p) :
    integralSingularCoefficients ⟶ (integralSingularChains ({(p : X)}ᶜ : Set X)).X 2 :=
  ∑ i : Fin 4, (-1 : ℤ) ^ i.val • integralSimplexChainMap 2 (euclideanPuncturedFace p σ hσ i)

theorem puncturedSimplexBoundary_chain {X : Type u} [TopologicalSpace X] (p : X)
    (σ : C(Convexity.StdSimplex ℝ (Fin 4), X))
    (hσ : ∀ (i : Fin 4) (q : Convexity.StdSimplex ℝ (Fin 3)), σ (orientedSimplexFace i q) ≠ p) :
    puncturedSimplexBoundary p σ hσ ≫
        (integralSingularChainMap (singularSubspaceInclusion ({(p : X)}ᶜ : Set X))).f 2 =
      integralSimplexChainMap 3 σ ≫ (integralSingularChains X).d 3 2 := by
  rw [puncturedSimplexBoundary, Preadditive.sum_comp]
  rw [Finset.sum_congr rfl (fun i _ => by
    rw [Linear.smul_comp, euclideanPuncturedFace_chain p σ hσ i])]
  rw [← euclideanSimplexChain_boundary σ]

theorem puncturedSimplexBoundary_boundary {X : Type u} [TopologicalSpace X] (p : X)
    (σ : C(Convexity.StdSimplex ℝ (Fin 4), X))
    (hσ : ∀ (i : Fin 4) (q : Convexity.StdSimplex ℝ (Fin 3)), σ (orientedSimplexFace i q) ≠ p) :
    puncturedSimplexBoundary p σ hσ ≫
      (integralSingularChains ({(p : X)}ᶜ : Set X)).d 2 1 = 0 := by
  rw [← cancel_mono
    ((integralSingularChainMap (singularSubspaceInclusion ({(p : X)}ᶜ : Set X))).f 1)]
  rw [zero_comp, Category.assoc,
    ← (integralSingularChainMap (singularSubspaceInclusion ({(p : X)}ᶜ : Set X))).comm 2 1,
    ← Category.assoc, puncturedSimplexBoundary_chain p σ hσ, Category.assoc,
    HomologicalComplex.d_comp_d, comp_zero]

theorem integralRelativeConnecting_simplexLocalClass {X : Type u} [TopologicalSpace X] (p : X)
    (σ : C(Convexity.StdSimplex ℝ (Fin 4), X))
    (hσ : ∀ (i : Fin 4) (q : Convexity.StdSimplex ℝ (Fin 3)), σ (orientedSimplexFace i q) ≠ p) :
    integralRelativeConnecting 2 ({(p : X)}ᶜ : Set X) (simplexLocalClass p σ hσ) =
      (((integralSingularChains ({(p : X)}ᶜ : Set X)).liftCycles
        (puncturedSimplexBoundary p σ hσ) 1 ((ComplexShape.down ℕ).next_eq' (by rfl))
        (puncturedSimplexBoundary_boundary p σ hσ)) ≫
        (integralSingularChains ({(p : X)}ᶜ : Set X)).homologyπ 2) (ULift.up 1) :=
  integralRelativeConnecting_liftCycles_apply 1 ({(p : X)}ᶜ : Set X)
    (integralSimplexChainMap 3 σ) (euclideanRelativeChain_boundary p σ hσ)
    (puncturedSimplexBoundary p σ hσ) (puncturedSimplexBoundary_boundary p σ hσ)
    (puncturedSimplexBoundary_chain p σ hσ)

def euclideanStandardSimplexBoundaryClass :
    integralSingularHomology 2
      ({(0 : DifferentialGeometry.Topology.liftedSphereSpace.{u} 1)}ᶜ :
        Set (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1)) :=
  (((integralSingularChains ({(0 : DifferentialGeometry.Topology.liftedSphereSpace.{u} 1)}ᶜ :
      Set (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1))).liftCycles
      (puncturedSimplexBoundary (0 : DifferentialGeometry.Topology.liftedSphereSpace.{u} 1)
        liftedPositiveTetrahedron (fun i q => liftedPositiveTetrahedron_face_ne_zero i q))
      1 ((ComplexShape.down ℕ).next_eq' (by rfl)) (puncturedSimplexBoundary_boundary _ _ _)) ≫
    (integralSingularChains ({(0 : DifferentialGeometry.Topology.liftedSphereSpace.{u} 1)}ᶜ :
      Set (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1))).homologyπ 2) (ULift.up 1)

theorem integralRelativeConnecting_euclideanStandardSimplexClass :
    integralRelativeConnecting 2
        ({(0 : DifferentialGeometry.Topology.liftedSphereSpace.{u} 1)}ᶜ)
        euclideanStandardSimplexClass =
      euclideanStandardSimplexBoundaryClass :=
  integralRelativeConnecting_simplexLocalClass 0 liftedPositiveTetrahedron
    (fun i q => liftedPositiveTetrahedron_face_ne_zero i q)

theorem euclideanStandardSimplexClass_generator_iff_isUnit_boundaryClass :
    Function.Bijective (fun z : ℤ => z • euclideanStandardSimplexClass.{u}) ↔
      IsUnit (integralSphereTopHomologyEquiv 1
        (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1) (liftedSphereSpace_finrank 1)
        (integralPuncturedSpaceSphereHomologyEquiv
          (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1) 2
          euclideanStandardSimplexBoundaryClass)) := by
  rw [← isUnit_apply_iff_bijective_zsmul
    (integralEuclideanLocalTopZeroEquiv (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1) 1
      (liftedSphereSpace_finrank 1)) euclideanStandardSimplexClass]
  have h : integralEuclideanLocalTopZeroEquiv (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1) 1
      (liftedSphereSpace_finrank 1) euclideanStandardSimplexClass =
      integralSphereTopHomologyEquiv 1 (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1)
        (liftedSphereSpace_finrank 1)
        (integralPuncturedSpaceSphereHomologyEquiv
          (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1) 2
          (integralRelativeConnecting 2
            ({(0 : DifferentialGeometry.Topology.liftedSphereSpace.{u} 1)}ᶜ)
            euclideanStandardSimplexClass)) := by
    unfold integralEuclideanLocalTopZeroEquiv
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply]
    rfl
  rw [h, integralRelativeConnecting_euclideanStandardSimplexClass]

theorem euclideanStandardSimplexClass_generator_iff_forall_exists_zsmul :
    Function.Bijective (fun z : ℤ => z • euclideanStandardSimplexClass.{u}) ↔
      ∀ a : integralSingularHomology 2
          ({(0 : DifferentialGeometry.Topology.liftedSphereSpace.{u} 1)}ᶜ :
            Set (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1)),
        ∃ k : ℤ, a = k • euclideanStandardSimplexBoundaryClass :=
  (euclideanStandardSimplexClass_generator_iff_isUnit_boundaryClass).trans
    (isUnit_apply_iff_forall_exists_zsmul
      ((integralPuncturedSpaceSphereHomologyEquiv
        (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1) 2).trans
        (integralSphereTopHomologyEquiv 1 (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1)
          (liftedSphereSpace_finrank 1)))
      euclideanStandardSimplexBoundaryClass)

theorem integralSimplexChainMap_naturality {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) (f : C(X, Y)) (s : C(Convexity.StdSimplex ℝ (Fin (n + 1)), X)) :
    integralSimplexChainMap n s ≫ (integralSingularChainMap f).f n = integralSimplexChainMap n (f.comp s) := by
  have h := SSet.ι_chainComplexMap_f (TopCat.toSSet.obj (TopCat.of X))
    (TopCat.toSSet.obj (TopCat.of Y)) (TopCat.toSSet.map (TopCat.ofHom f))
    integralSingularCoefficients ((TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋n⦌)).symm s)
  have hσ : (ConcreteCategory.hom ((TopCat.toSSet.map (TopCat.ofHom f)).app (Opposite.op ⦋n⦌)))
      (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm s) =
      ((TopCat.of Y).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm (f.comp s) := by
    apply (TopCat.toSSetObjEquiv (TopCat.of Y) (Opposite.op ⦋n⦌)).injective
    rw [Equiv.apply_symm_apply]
    exact integralSingularSimplexMap_apply n f _
  rw [hσ] at h
  exact h

theorem integralRelativeHomologyMap_liftCycles_apply
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) (f : C(X, Y)) {A : Set X} {B : Set Y} (hf : MapsTo f A B)
    (z : integralSingularCoefficients ⟶ (integralRelativeChains A).X (n + 1))
    (hz : z ≫ (integralRelativeChains A).d (n + 1) n = 0)
    (h : (z ≫ (integralRelativeChainMap f hf).f (n + 1)) ≫
      (integralRelativeChains B).d (n + 1) n = 0) :
    integralRelativeHomologyMap (n + 1) f hf
      ((((integralRelativeChains A).liftCycles z n ((ComplexShape.down ℕ).next_eq' (by rfl)) hz) ≫
        (integralRelativeChains A).homologyπ (n + 1)) (ULift.up 1)) =
      ((((integralRelativeChains B).liftCycles (z ≫ (integralRelativeChainMap f hf).f (n + 1)) n
        ((ComplexShape.down ℕ).next_eq' (by rfl)) h) ≫
        (integralRelativeChains B).homologyπ (n + 1)) (ULift.up 1)) := by
  have hm :
      ((integralRelativeChains A).liftCycles z n ((ComplexShape.down ℕ).next_eq' (by rfl)) hz ≫
          (integralRelativeChains A).homologyπ (n + 1)) ≫
        HomologicalComplex.homologyMap (integralRelativeChainMap f hf) (n + 1) =
      (integralRelativeChains B).liftCycles (z ≫ (integralRelativeChainMap f hf).f (n + 1)) n
        ((ComplexShape.down ℕ).next_eq' (by rfl)) h ≫
      (integralRelativeChains B).homologyπ (n + 1) := by
    rw [Category.assoc, HomologicalComplex.homologyπ_naturality, ← Category.assoc,
      HomologicalComplex.liftCycles_comp_cyclesMap]
  exact congrArg (fun k => k (ULift.up 1)) hm

set_option backward.isDefEq.respectTransparency false in
theorem relativeChain_subspaceInclusion_apply {X : Type u} [TopologicalSpace X] (A : Set X) (p : A)
    (σ : C(Convexity.StdSimplex ℝ (Fin 4), A)) :
    (integralSimplexChainMap 3 σ ≫ (cokernel.π (integralSingularChainMap
        (singularSubspaceInclusion ({(p : A)}ᶜ : Set A)))).f 3) ≫
      (integralRelativeChainMap (singularSubspaceInclusion A)
        (A := ({(p : A)}ᶜ : Set A)) (B := ({(p : X)}ᶜ : Set X))
        (fun _ hy hyx => hy (Subtype.ext hyx))).f 3 =
      integralSimplexChainMap 3 (⟨fun q => (σ q : X), σ.continuous.subtype_val⟩ :
        C(Convexity.StdSimplex ℝ (Fin 4), X)) ≫
      (cokernel.π (integralSingularChainMap
        (singularSubspaceInclusion ({(p : X)}ᶜ : Set X)))).f 3 := by
  have hnat := congrArg (fun k => k.f 3) (integralRelativeChainMap_π
    (singularSubspaceInclusion A)
    (A := ({(p : A)}ᶜ : Set A)) (B := ({(p : X)}ᶜ : Set X))
    (fun _ hy hyx => hy (Subtype.ext hyx)))
  simp only [HomologicalComplex.comp_f] at hnat
  rw [Category.assoc, hnat, ← Category.assoc, integralSimplexChainMap_naturality]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem relativeChain_map_apply {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) {A : Set X} {B : Set Y} (hg : MapsTo g A B)
    (σ : C(Convexity.StdSimplex ℝ (Fin 4), X))
    (σ' : C(Convexity.StdSimplex ℝ (Fin 4), Y)) (hσ' : σ' = g.comp σ) :
    (integralSimplexChainMap 3 σ ≫ (cokernel.π (integralSingularChainMap
        (singularSubspaceInclusion A))).f 3) ≫
      (integralRelativeChainMap g hg).f 3 =
      integralSimplexChainMap 3 σ' ≫
        (cokernel.π (integralSingularChainMap (singularSubspaceInclusion B))).f 3 := by
  have hnat := congrArg (fun k => k.f 3) (integralRelativeChainMap_π g hg)
  simp only [HomologicalComplex.comp_f] at hnat
  rw [Category.assoc, hnat, ← Category.assoc, integralSimplexChainMap_naturality, hσ']

set_option backward.isDefEq.respectTransparency false in
theorem integralLocalHomologyNeighborhoodIso_hom_liftCycles {X : Type u} [TopologicalSpace X] [T1Space X]
    (U : Set X) (hU : IsOpen U) (p : X) (hp : p ∈ U)
    (z : integralSingularCoefficients ⟶ (integralRelativeChains ({(⟨p, hp⟩ : U)}ᶜ : Set U)).X 3)
    (hz : z ≫ (integralRelativeChains ({(⟨p, hp⟩ : U)}ᶜ : Set U)).d 3 2 = 0)
    (z' : integralSingularCoefficients ⟶ (integralRelativeChains ({(p : X)}ᶜ : Set X)).X 3)
    (hz' : z' ≫ (integralRelativeChains ({(p : X)}ᶜ : Set X)).d 3 2 = 0)
    (hzz : z ≫ (integralRelativeChainMap (singularSubspaceInclusion U)
      (A := ({(⟨p, hp⟩ : U)}ᶜ : Set U)) (B := ({(p : X)}ᶜ : Set X))
      (neighborhoodPointComplement_mapsTo p U hp)).f 3 = z') :
    (integralLocalHomologyNeighborhoodIso 3 p U hU hp).hom.hom
      ((((integralRelativeChains ({(⟨p, hp⟩ : U)}ᶜ : Set U)).liftCycles z 2
        ((ComplexShape.down ℕ).next_eq' (by rfl)) hz) ≫
        (integralRelativeChains ({(⟨p, hp⟩ : U)}ᶜ : Set U)).homologyπ 3) (ULift.up 1)) =
      ((((integralRelativeChains ({(p : X)}ᶜ : Set X)).liftCycles z' 2
        ((ComplexShape.down ℕ).next_eq' (by rfl)) hz') ≫
        (integralRelativeChains ({(p : X)}ᶜ : Set X)).homologyπ 3) (ULift.up 1)) := by
  rw [integralLocalHomologyNeighborhoodIso_hom]
  rw [integralRelativeHomologyMap_liftCycles_apply (n := 2) (f := singularSubspaceInclusion U)
    (A := ({(⟨p, hp⟩ : U)}ᶜ : Set U)) (B := ({(p : X)}ᶜ : Set X))
    (hf := neighborhoodPointComplement_mapsTo p U hp) (z := z) (hz := hz)
    (h := hzz.symm ▸ hz')]
  exact congrArg (fun k : integralSingularCoefficients ⟶
      (integralRelativeChains ({(p : X)}ᶜ : Set X)).homology 3 => k (ULift.up 1))
    (chainComplex_liftCycles_homologyπ_congr 2 _ _ _ _ hzz)

set_option backward.isDefEq.respectTransparency false in
theorem integralLocalHomologyNeighborhoodIso_inv_liftCycles {X : Type u} [TopologicalSpace X] [T1Space X]
    (U : Set X) (hU : IsOpen U) (p : X) (hp : p ∈ U)
    (z : integralSingularCoefficients ⟶ (integralRelativeChains ({(⟨p, hp⟩ : U)}ᶜ : Set U)).X 3)
    (hz : z ≫ (integralRelativeChains ({(⟨p, hp⟩ : U)}ᶜ : Set U)).d 3 2 = 0)
    (z' : integralSingularCoefficients ⟶ (integralRelativeChains ({(p : X)}ᶜ : Set X)).X 3)
    (hz' : z' ≫ (integralRelativeChains ({(p : X)}ᶜ : Set X)).d 3 2 = 0)
    (hzz : z ≫ (integralRelativeChainMap (singularSubspaceInclusion U)
      (A := ({(⟨p, hp⟩ : U)}ᶜ : Set U)) (B := ({(p : X)}ᶜ : Set X))
      (neighborhoodPointComplement_mapsTo p U hp)).f 3 = z') :
    (integralLocalHomologyNeighborhoodIso 3 p U hU hp).inv.hom
      ((((integralRelativeChains ({(p : X)}ᶜ : Set X)).liftCycles z' 2
        ((ComplexShape.down ℕ).next_eq' (by rfl)) hz') ≫
        (integralRelativeChains ({(p : X)}ᶜ : Set X)).homologyπ 3) (ULift.up 1)) =
      ((((integralRelativeChains ({(⟨p, hp⟩ : U)}ᶜ : Set U)).liftCycles z 2
        ((ComplexShape.down ℕ).next_eq' (by rfl)) hz) ≫
        (integralRelativeChains ({(⟨p, hp⟩ : U)}ᶜ : Set U)).homologyπ 3) (ULift.up 1)) := by
  rw [← integralLocalHomologyNeighborhoodIso_hom_liftCycles U hU p hp z hz z' hz' hzz]
  exact Iso.hom_inv_id_apply (integralLocalHomologyNeighborhoodIso 3 p U hU hp) _

set_option backward.isDefEq.respectTransparency false in
theorem integralLocalHomologyHomeomorphIso_hom_liftCycles {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (g : X ≃ₜ Y) (p : X)
    (z : integralSingularCoefficients ⟶ (integralRelativeChains ({(p : X)}ᶜ : Set X)).X 3)
    (hz : z ≫ (integralRelativeChains ({(p : X)}ᶜ : Set X)).d 3 2 = 0)
    (z' : integralSingularCoefficients ⟶ (integralRelativeChains ({(g p : Y)}ᶜ : Set Y)).X 3)
    (hz' : z' ≫ (integralRelativeChains ({(g p : Y)}ᶜ : Set Y)).d 3 2 = 0)
    (hzz : z ≫ (integralRelativeChainMap (⟨g, g.continuous⟩ : C(X, Y))
      (A := ({(p : X)}ᶜ : Set X)) (B := ({(g p : Y)}ᶜ : Set Y))
      (fun _ hy => g.injective.ne hy)).f 3 = z') :
    (integralLocalHomologyHomeomorphIso 3 g p).hom.hom
      ((((integralRelativeChains ({(p : X)}ᶜ : Set X)).liftCycles z 2
        ((ComplexShape.down ℕ).next_eq' (by rfl)) hz) ≫
        (integralRelativeChains ({(p : X)}ᶜ : Set X)).homologyπ 3) (ULift.up 1)) =
      ((((integralRelativeChains ({(g p : Y)}ᶜ : Set Y)).liftCycles z' 2
        ((ComplexShape.down ℕ).next_eq' (by rfl)) hz') ≫
        (integralRelativeChains ({(g p : Y)}ᶜ : Set Y)).homologyπ 3) (ULift.up 1)) := by
  rw [integralLocalHomologyHomeomorphIso, integralRelativeHomologyHomeomorphIso_hom]
  rw [integralRelativeHomologyMap_liftCycles_apply (n := 2) (f := (⟨g, g.continuous⟩ : C(X, Y)))
    (A := ({(p : X)}ᶜ : Set X)) (B := ({(g p : Y)}ᶜ : Set Y))
    (hf := fun _ hy => g.injective.ne hy) (z := z) (hz := hz)
    (h := hzz.symm ▸ hz')]
  exact congrArg (fun k : integralSingularCoefficients ⟶
      (integralRelativeChains ({(g p : Y)}ᶜ : Set Y)).homology 3 => k (ULift.up 1))
    (chainComplex_liftCycles_homologyπ_congr 2 _ _ _ _ hzz)

private theorem bijective_zsmul_iff_of_linearEquiv_apply {A B : Type*} [AddCommGroup A] [Module ℤ A]
    [AddCommGroup B] [Module ℤ B] (f : A ≃ₗ[ℤ] B) (c : A) (c' : B) (h : f c = c') :
    Function.Bijective (fun z : ℤ => z • c) ↔ Function.Bijective (fun z : ℤ => z • c') := by
  rw [← h]
  exact (bijective_zsmul_iff_of_linearEquiv f c).symm

private theorem bijective_zsmul_simplexLocalClass_of_basepoint_eq {X : Type u} [TopologicalSpace X]
    {p q : X} (hp : p = q) (σ : C(Convexity.StdSimplex ℝ (Fin 4), X))
    (hσp : ∀ (i : Fin 4) (t : Convexity.StdSimplex ℝ (Fin 3)), σ (orientedSimplexFace i t) ≠ p)
    (hσq : ∀ (i : Fin 4) (t : Convexity.StdSimplex ℝ (Fin 3)), σ (orientedSimplexFace i t) ≠ q)
    (h : Function.Bijective (fun z : ℤ => z • simplexLocalClass q σ hσq)) :
    Function.Bijective (fun z : ℤ => z • simplexLocalClass p σ hσp) := by
  subst hp
  have heq : simplexLocalClass p σ hσq = simplexLocalClass p σ hσp := by
    unfold simplexLocalClass
    exact congrArg (fun k => k (ULift.up 1))
      (chainComplex_liftCycles_homologyπ_congr
        (K := integralRelativeChains ({(p : X)}ᶜ)) 2 _ _ _ _ rfl)
  rwa [heq] at h

private theorem simplexLocalClass_neighborhood_transport
    {X : Type u} [TopologicalSpace X] [T1Space X]
    (U : Set X) (hU : IsOpen U) (p : X) (hp : p ∈ U)
    (σ : C(Convexity.StdSimplex ℝ (Fin 4), U))
    (hσ : ∀ (i : Fin 4) (q : Convexity.StdSimplex ℝ (Fin 3)),
      σ (orientedSimplexFace i q) ≠ (⟨p, hp⟩ : U))
    (σ' : C(Convexity.StdSimplex ℝ (Fin 4), X))
    (hσ' : ∀ (i : Fin 4) (q : Convexity.StdSimplex ℝ (Fin 3)),
      σ' (orientedSimplexFace i q) ≠ p)
    (heq : σ' = (singularSubspaceInclusion U).comp σ) :
    (integralLocalHomologyNeighborhoodIso 3 p U hU hp).toLinearEquiv
      (simplexLocalClass (⟨p, hp⟩ : U) σ hσ) = simplexLocalClass p σ' hσ' := by
  unfold simplexLocalClass
  exact integralLocalHomologyNeighborhoodIso_hom_liftCycles U hU p hp
    _ (euclideanRelativeChain_boundary (⟨p, hp⟩ : U) σ hσ)
    _ (euclideanRelativeChain_boundary p σ' hσ')
    (relativeChain_map_apply (singularSubspaceInclusion U)
      (neighborhoodPointComplement_mapsTo p U hp) σ σ' heq)

private theorem simplexLocalClass_homeomorph_transport
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (g : X ≃ₜ Y) (p : X)
    (σ : C(Convexity.StdSimplex ℝ (Fin 4), X))
    (hσ : ∀ (i : Fin 4) (q : Convexity.StdSimplex ℝ (Fin 3)),
      σ (orientedSimplexFace i q) ≠ p)
    (σ' : C(Convexity.StdSimplex ℝ (Fin 4), Y))
    (hσ' : ∀ (i : Fin 4) (q : Convexity.StdSimplex ℝ (Fin 3)),
      σ' (orientedSimplexFace i q) ≠ g p)
    (heq : σ' = (⟨g, g.continuous⟩ : C(X, Y)).comp σ) :
    (integralLocalHomologyHomeomorphIso 3 g p).toLinearEquiv
      (simplexLocalClass p σ hσ) = simplexLocalClass (g p) σ' hσ' := by
  unfold simplexLocalClass
  exact integralLocalHomologyHomeomorphIso_hom_liftCycles g p
    _ (euclideanRelativeChain_boundary p σ hσ)
    _ (euclideanRelativeChain_boundary (g p) σ' hσ')
    (relativeChain_map_apply (⟨g, g.continuous⟩ : C(X, Y))
      (fun _ hy => g.injective.ne hy) σ σ' heq)

private theorem simplexLocalClass_generator_neighborhood_iff
    {X : Type u} [TopologicalSpace X] [T1Space X]
    (U : Set X) (hU : IsOpen U) (p : X) (hp : p ∈ U)
    (σ : C(Convexity.StdSimplex ℝ (Fin 4), U))
    (hσ : ∀ (i : Fin 4) (q : Convexity.StdSimplex ℝ (Fin 3)),
      σ (orientedSimplexFace i q) ≠ (⟨p, hp⟩ : U))
    (σ' : C(Convexity.StdSimplex ℝ (Fin 4), X))
    (hσ' : ∀ (i : Fin 4) (q : Convexity.StdSimplex ℝ (Fin 3)),
      σ' (orientedSimplexFace i q) ≠ p)
    (heq : σ' = (singularSubspaceInclusion U).comp σ) :
    Function.Bijective (fun z : ℤ => z • simplexLocalClass (⟨p, hp⟩ : U) σ hσ) ↔
      Function.Bijective (fun z : ℤ => z • simplexLocalClass p σ' hσ') :=
  bijective_zsmul_iff_of_linearEquiv_apply
    (integralLocalHomologyNeighborhoodIso 3 p U hU hp).toLinearEquiv _ _
    (simplexLocalClass_neighborhood_transport U hU p hp σ hσ σ' hσ' heq)

private theorem simplexLocalClass_generator_homeomorph_iff
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (g : X ≃ₜ Y) (p : X)
    (σ : C(Convexity.StdSimplex ℝ (Fin 4), X))
    (hσ : ∀ (i : Fin 4) (q : Convexity.StdSimplex ℝ (Fin 3)),
      σ (orientedSimplexFace i q) ≠ p)
    (σ' : C(Convexity.StdSimplex ℝ (Fin 4), Y))
    (hσ' : ∀ (i : Fin 4) (q : Convexity.StdSimplex ℝ (Fin 3)),
      σ' (orientedSimplexFace i q) ≠ g p)
    (heq : σ' = (⟨g, g.continuous⟩ : C(X, Y)).comp σ) :
    Function.Bijective (fun z : ℤ => z • simplexLocalClass p σ hσ) ↔
      Function.Bijective (fun z : ℤ => z • simplexLocalClass (g p) σ' hσ') :=
  bijective_zsmul_iff_of_linearEquiv_apply
    (integralLocalHomologyHomeomorphIso 3 g p).toLinearEquiv _ _
    (simplexLocalClass_homeomorph_transport g p σ hσ σ' hσ' heq)

private theorem simplexLocalClass_generator_openPartialHomeomorph_iff
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [T1Space X] [T1Space Y]
    (e : OpenPartialHomeomorph X Y) (p : X) (hp : p ∈ e.source)
    (σ : C(Convexity.StdSimplex ℝ (Fin 4), X))
    (hσ : ∀ (i : Fin 4) (q : Convexity.StdSimplex ℝ (Fin 3)),
      σ (orientedSimplexFace i q) ≠ p)
    (hsource : ∀ q, σ q ∈ e.source)
    (τ : C(Convexity.StdSimplex ℝ (Fin 4), Y))
    (hτ : ∀ (i : Fin 4) (q : Convexity.StdSimplex ℝ (Fin 3)),
      τ (orientedSimplexFace i q) ≠ e p)
    (heq : ∀ q, τ q = e (σ q)) :
    Function.Bijective (fun z : ℤ => z • simplexLocalClass p σ hσ) ↔
      Function.Bijective (fun z : ℤ => z • simplexLocalClass (e p) τ hτ) := by
  let σU : C(Convexity.StdSimplex ℝ (Fin 4), e.source) :=
    ⟨fun q => ⟨σ q, hsource q⟩, σ.continuous.subtype_mk hsource⟩
  have hσU : ∀ (i : Fin 4) (q : Convexity.StdSimplex ℝ (Fin 3)),
      σU (orientedSimplexFace i q) ≠ (⟨p, hp⟩ : e.source) :=
    fun i q hh => hσ i q (congrArg Subtype.val hh)
  let τV : C(Convexity.StdSimplex ℝ (Fin 4), e.target) :=
    ⟨fun q => ⟨e (σ q), e.map_source (hsource q)⟩,
      (e.continuousOn.comp_continuous σ.continuous hsource).subtype_mk _⟩
  let p₀ : e.target := e.toHomeomorphSourceTarget (⟨p, hp⟩ : e.source)
  have hτV : ∀ (i : Fin 4) (q : Convexity.StdSimplex ℝ (Fin 3)),
      τV (orientedSimplexFace i q) ≠ p₀ :=
    fun i q hh => hσ i q (e.injOn (hsource (orientedSimplexFace i q)) hp
      (congrArg Subtype.val hh))
  have hU := simplexLocalClass_generator_neighborhood_iff e.source e.open_source
    p hp σU hσU σ hσ rfl
  have hV := simplexLocalClass_generator_homeomorph_iff e.toHomeomorphSourceTarget
    (⟨p, hp⟩ : e.source) σU hσU τV hτV rfl
  have hT := simplexLocalClass_generator_neighborhood_iff e.target e.open_target
    p₀.val p₀.property τV hτV τ hτ (ContinuousMap.ext heq)
  exact hU.symm.trans (hV.trans hT)

theorem localOrientationClass_generator_of_euclideanStandardSimplex
    (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) (x : M)
    (h : Function.Bijective (fun z : ℤ => z • euclideanStandardSimplexClass.{u})) :
    Function.Bijective (fun z : ℤ => z • localOrientationClass o x) := by
  classical
  have : T1Space M := ChartedSpace.t1Space DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M
  obtain ⟨S⟩ := exists_orientedChartSimplex o x
  let LM := DifferentialGeometry.Topology.liftedSphereSpace.{u} 1
  let uliftSymm : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₜ LM :=
    (Homeomorph.ulift (X := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) : LM ≃ₜ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace).symm
  let chartU : OpenPartialHomeomorph M LM := S.chart.trans uliftSymm.toOpenPartialHomeomorph
  have hxU : x ∈ chartU.source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨S.center_mem, Set.mem_univ _⟩
  have hSU : ∀ q : Convexity.StdSimplex ℝ (Fin 4), S.simplex q ∈ chartU.source := by
    intro q
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨S.chart.map_target (S.simplex_inside q), Set.mem_univ _⟩
  have hSface : ∀ (i : Fin 4) (q : Convexity.StdSimplex ℝ (Fin 3)),
      S.simplex (orientedSimplexFace i q) ≠ x := fun i q => orientedSimplex_face_ne_center S i q
  have hclassX : simplexLocalClass x S.simplex hSface = localOrientationClass o x :=
    localOrientationClass_spec o x S
  rw [← hclassX]
  let tauU : C(Convexity.StdSimplex ℝ (Fin 4), LM) :=
    ⟨fun q => chartU (S.simplex q), chartU.continuousOn.comp_continuous S.simplex.continuous hSU⟩
  have hchartU (q : Convexity.StdSimplex ℝ (Fin 4)) :
      tauU q = (ULift.up (S.chart x + S.radius • positiveTetrahedron q) : LM) := by
    change uliftSymm (S.chart (S.chart.symm (S.chart x + S.radius • positiveTetrahedron q))) =
      (ULift.up (S.chart x + S.radius • positiveTetrahedron q) : LM)
    rw [S.chart.right_inv (S.simplex_inside q)]
    rfl
  have htauUne : ∀ (i : Fin 4) (q : Convexity.StdSimplex ℝ (Fin 3)),
      tauU (orientedSimplexFace i q) ≠ chartU x := by
    intro i q hh
    exact hSface i q (chartU.injOn (hSU (orientedSimplexFace i q)) hxU hh)
  apply (simplexLocalClass_generator_openPartialHomeomorph_iff chartU x hxU
    S.simplex hSface hSU tauU htauUne (fun _ => rfl)).mpr
  let g : LM ≃ₜ LM := (Homeomorph.addRight (-(chartU x))).trans
    (Homeomorph.smulOfNeZero (S.radius⁻¹) (inv_ne_zero (ne_of_gt S.radius_pos)))
  have hzero : g (chartU x) = (0 : LM) := by
    change S.radius⁻¹ • (chartU x + -(chartU x)) = (0 : LM)
    rw [add_neg_cancel, smul_zero]
  have heq : liftedPositiveTetrahedron = (⟨g, g.continuous⟩ : C(LM, LM)).comp tauU := by
    apply ContinuousMap.ext
    intro q
    change (ULift.up (positiveTetrahedron q) : LM) = g (tauU q)
    rw [hchartU q]
    change (ULift.up (positiveTetrahedron q) : LM) =
      ULift.up (S.radius⁻¹ • ((S.chart x + S.radius • positiveTetrahedron q) + -(S.chart x)))
    have hcancel : S.chart x + S.radius • positiveTetrahedron q + -(S.chart x) =
        S.radius • positiveTetrahedron q := by abel
    rw [hcancel, smul_smul, inv_mul_cancel₀ (ne_of_gt S.radius_pos), one_smul]
  have hliftedne : ∀ (i : Fin 4) (q : Convexity.StdSimplex ℝ (Fin 3)),
      liftedPositiveTetrahedron (orientedSimplexFace i q) ≠ g (chartU x) := by
    intro i q
    rw [hzero]
    exact liftedPositiveTetrahedron_face_ne_zero i q
  apply (simplexLocalClass_generator_homeomorph_iff g (chartU x)
    tauU htauUne liftedPositiveTetrahedron hliftedne heq).mpr
  exact bijective_zsmul_simplexLocalClass_of_basepoint_eq hzero liftedPositiveTetrahedron hliftedne
    (fun i q => liftedPositiveTetrahedron_face_ne_zero i q) h

end

end DifferentialGeometry.Topology.ThreeManifold
