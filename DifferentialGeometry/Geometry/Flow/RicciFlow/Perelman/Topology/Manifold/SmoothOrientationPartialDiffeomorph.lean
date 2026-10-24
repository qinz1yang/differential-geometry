import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import DifferentialGeometry.Topology.Manifold.Orientation
import DifferentialGeometry.Topology.Manifold.SmoothOrientationCompatible
import DifferentialGeometry.Topology.Manifold.SmoothOrientationComposition

noncomputable section

open Set Function Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

def standardOrientation {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    Orientation ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) (Fin n) :=
  ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map
    (NormedSpace.fromTangentSpace x).symm.toLinearEquiv).orientation

def standardOrientationModel {n : ℕ} :
    Orientation ℝ (EuclideanSpace ℝ (Fin n))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) :=
  Orientation.reindex ℝ (EuclideanSpace ℝ (Fin n)) (finCongr (by simp)) (standardOrientation 0)

private theorem alternatingMap_domDomCongr_compLinearMap
    {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {ι ι' : Type*} (e : ι ≃ ι')
    (f : M ≃ₗ[R] N) (v : M [⋀^ι]→ₗ[R] R) :
    AlternatingMap.domDomCongr e (v.compLinearMap (f.symm : N →ₗ[R] M)) =
      AlternatingMap.compLinearMap (AlternatingMap.domDomCongr e v) (f.symm : N →ₗ[R] M) := by
  ext g
  change v (fun i => f.symm (g (e i))) = v (fun i => f.symm (g (e i)))
  rfl

private theorem orientation_reindex_map_comm
    {R M N : Type*} [CommRing R] [PartialOrder R] [IsStrictOrderedRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {ι ι' : Type*} (e : ι ≃ ι') (f : M ≃ₗ[R] N) (o : Orientation R M ι) :
    Orientation.reindex R N e (Orientation.map ι f o) =
      Orientation.map ι' f (Orientation.reindex R M e o) := by
  induction o using Module.Ray.ind R with
  | h v hv =>
    have hfun : AlternatingMap.domDomCongr e (v.compLinearMap (f.symm : N →ₗ[R] M)) =
        AlternatingMap.compLinearMap (AlternatingMap.domDomCongr e v) (f.symm : N →ₗ[R] M) :=
      alternatingMap_domDomCongr_compLinearMap e f v
    simp only [Orientation.map_apply, Orientation.reindex_apply, hfun]

def reindexManifoldOrientationBy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H M' : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [TopologicalSpace M'] [ChartedSpace H M']
    [IsManifold I ∞ M'] {n m : ℕ} (e : Fin n ≃ Fin m)
    (o : _root_.DifferentialGeometry.ManifoldOrientation I M' n) :
    _root_.DifferentialGeometry.ManifoldOrientation I M' m where
  dimension_eq := o.dimension_eq.trans (by simpa using Fintype.card_congr e)
  orientation x := Orientation.reindex ℝ E e (o.orientation x)
  locally_constant p x hx := by
    obtain ⟨U, hUo, hxU, hU, h⟩ := o.locally_constant p x hx
    refine ⟨U, hUo, hxU, hU, fun y hy => ?_⟩
    have h1 := orientation_reindex_map_comm (R := ℝ) (M := TangentSpace I y) (N := E) e
      (DifferentialGeometry.tangentChartEquiv I M' p y (hU hy)) (o.orientation y)
    have h2 := orientation_reindex_map_comm (R := ℝ) (M := TangentSpace I x) (N := E) e
      (DifferentialGeometry.tangentChartEquiv I M' p x hx) (o.orientation x)
    exact h1.symm.trans ((congrArg (Orientation.reindex ℝ E e) (h y hy)).trans h2)

theorem orientation_map_chartTangentEquiv_of_pullbackSmoothOrientation_eq
    {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (o : ManifoldOrientation (𝓡 n) M n)
    (φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n)
      (EuclideanSpace ℝ (Fin n)) M ∞)
    (hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) ∞ (fun u => φ u))
    (hbij : ∀ u, Bijective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (fun u => φ u) u))
    (h : pullbackSmoothOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n)
          (fun u => φ u) hφ hbij
          (smoothOrientationOfManifoldOrientation (𝓡 n)
            (reindexManifoldOrientationBy (𝓡 n) (finCongr (by simp)) o))
        = euclideanSmoothOrientation (EuclideanSpace ℝ (Fin n)) standardOrientationModel) :
    ∀ x, ∀ hx : x ∈ φ.source,
      Orientation.map (Fin n)
        ((PartialDiffeomorph.isLocalDiffeomorphAt
          (𝓡 n) (𝓡 n) ∞ φ hx).mfderivToContinuousLinearEquiv
          (by simp)).toLinearEquiv
        (standardOrientation x) = o.orientation (φ x) := by
  intro x hx
  let csIdx : Fin n ≃ Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := finCongr (by simp)
  set hld := PartialDiffeomorph.isLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ φ hx with hlddef
  set D := differentialEquivOfBijective 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n)
    (fun u => φ u) hbij x with hD
  have hcoe : (hld.mfderivToContinuousLinearEquiv
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)).toContinuousLinearMap
      = mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (fun u => φ u) x :=
    IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe hld _
  have hDcoe : D.toContinuousLinearMap
      = mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (fun u => φ u) x :=
    ContinuousLinearMap.ext (fun v => by
      change D v = mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (fun u => φ u) x v
      exact differentialEquivOfBijective_apply 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n)
        (fun u => φ u) hbij x v)
  have hL : (hld.mfderivToContinuousLinearEquiv
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)).toLinearEquiv = D.toLinearEquiv := by
    apply LinearEquiv.ext
    intro v
    change (hld.mfderivToContinuousLinearEquiv (by simp : (∞ : WithTop ℕ∞) ≠ 0)) v = D v
    have hcoe_v : (hld.mfderivToContinuousLinearEquiv (by simp : (∞ : WithTop ℕ∞) ≠ 0)) v
        = mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (fun u => φ u) x v :=
      congrArg (fun L => L v) hcoe
    rw [hcoe_v]
    exact (differentialEquivOfBijective_apply 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n)
      (fun u => φ u) hbij x v).symm
  rw [hL]
  have hval : (pullbackSmoothOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n)
      (fun u => φ u) hφ hbij (smoothOrientationOfManifoldOrientation (𝓡 n)
        (reindexManifoldOrientationBy (𝓡 n) csIdx o))).val x
      = (euclideanSmoothOrientation (EuclideanSpace ℝ (Fin n)) standardOrientationModel).val x := by
    rw [h]
  have hiff := (pullbackSmoothOrientation_eq_iff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n)
    (fun u => φ u) hφ hbij
    (smoothOrientationOfManifoldOrientation (𝓡 n)
      (reindexManifoldOrientationBy (𝓡 n) csIdx o))
    (euclideanSmoothOrientation (EuclideanSpace ℝ (Fin n)) standardOrientationModel) x).mp hval
  rw [euclideanSmoothOrientation_apply] at hiff
  have hN : (smoothOrientationOfManifoldOrientation (𝓡 n)
      (reindexManifoldOrientationBy (𝓡 n) csIdx o)).val (φ x)
      = Orientation.reindex ℝ (EuclideanSpace ℝ (Fin n)) csIdx (o.orientation (φ x)) := rfl
  rw [hN] at hiff
  have h2 : Orientation.map (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))))
        D.toLinearEquiv standardOrientationModel
      = Orientation.reindex ℝ (EuclideanSpace ℝ (Fin n)) csIdx (o.orientation (φ x)) := by
    simpa only [tangentOrientationEquiv, finCongr_refl, Orientation.reindex_refl,
      Equiv.trans_apply, Equiv.refl_apply] using hiff
  have hstep : Orientation.reindex ℝ (EuclideanSpace ℝ (Fin n)) csIdx
        (Orientation.map (Fin n) D.toLinearEquiv (standardOrientation x))
      = Orientation.map (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))))
          D.toLinearEquiv standardOrientationModel := by
    have h1 := orientation_reindex_map_comm (R := ℝ)
      (M := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)
      (N := EuclideanSpace ℝ (Fin n)) csIdx D.toLinearEquiv (standardOrientation x)
    have hstd' : Orientation.reindex ℝ
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) csIdx
        (standardOrientation x) = standardOrientationModel := rfl
    exact h1.trans (congrArg (fun z => Orientation.map
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) D.toLinearEquiv z) hstd')
  apply (Orientation.reindex ℝ (EuclideanSpace ℝ (Fin n)) csIdx).injective
  exact hstep.trans h2

end DifferentialGeometry.Topology.Manifold
