module

public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SectionalScalarBound
public import DifferentialGeometry.Geometry.Exponential.Flat.ShortGeodesicFlatCover
public import DifferentialGeometry.Topology.Manifold.ClosedSolidTorusOrientation
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.TorusGluing
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

@[expose] public section


set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Function
open scoped Manifold ContDiff Topology

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature.DimensionTwo
  DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection DifferentialGeometry.Topology.ThreeManifold
namespace DifferentialGeometry.Geometry.Exponential.Flat

abbrev TorusPlane := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)

theorem finrank_torusPlane : Module.finrank ℝ TorusPlane = 2 := by
  rw [Module.finrank_prod, finrank_euclideanSpace_fin]

def TorusT : Type := Circle × Circle

instance : TopologicalSpace TorusT := inferInstanceAs (TopologicalSpace (Circle × Circle))
instance : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
    TorusT :=
  inferInstanceAs (ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
    (Circle × Circle))
instance : IsManifold torusModel ∞ TorusT :=
  inferInstanceAs (IsManifold torusModel ∞ (Circle × Circle))
instance : T2Space TorusT := inferInstanceAs (T2Space (Circle × Circle))
instance : CompactSpace TorusT := inferInstanceAs (CompactSpace (Circle × Circle))
instance : ConnectedSpace TorusT := inferInstanceAs (ConnectedSpace (Circle × Circle))
instance : SigmaCompactSpace TorusT := inferInstanceAs (SigmaCompactSpace (Circle × Circle))

def torusOrientation : ManifoldOrientation torusModel TorusT 2 :=
  productOrientation (𝓡 1) (𝓡 1) (by norm_num) (by norm_num)
    DifferentialGeometry.Topology.Manifold.circlePositiveOrientation
    DifferentialGeometry.Topology.Manifold.circlePositiveOrientation

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem exists_exp_lattice_torusT (g : SmoothRiemannianMetric torusModel TorusT)
    (hflat : ∀ (x : TorusT) (v w : TangentSpace torusModel x),
      metricRm04StandardAt g x v w w v = 0) (p : TorusT) :
    ∃ (F : TorusPlane → TorusT) (v₁ v₂ : TorusPlane),
      Continuous F ∧ Surjective F ∧ LinearIndependent ℝ ![v₁, v₂] ∧
      (∀ y z : TorusPlane, F y = F z ↔ ∃ m n : ℤ, z - y = m • v₁ + n • v₂) ∧
      F 0 = p ∧
      ContMDiff 𝓘(ℝ, ℝ) torusModel ∞ (fun s : ℝ => F (s • v₁)) ∧
      Geodesic.Equation.IsGeodesic (I := torusModel) g (fun s : ℝ => F (s • v₁)) := by
  have hdim : Module.finrank ℝ TorusPlane = 2 := finrank_torusPlane
  let : NeZero (Module.finrank ℝ TorusPlane) := ⟨by rw [hdim]; norm_num⟩
  have hfull : ∀ x (v w z u : TangentSpace torusModel x),
      metricRm04StandardAt g x v w z u = 0 := by
    intro x v w z u
    obtain ⟨a, b, hab⟩ := exists_linearIndependent_pair_of_finrank_eq_two (I := torusModel)
      (M := TorusT) hdim x
    have hden := Riemann.sectionalCurvatureDenominator_pos_of_linearIndependent g x a b hab
    have h1 := metricRm04StandardAt_sectional_eq_of_finrank_eq_two g hdim x a b
    rw [hflat x a b] at h1
    have hs : metricScalarAt (I := torusModel) g x = 0 := by
      have : metricScalarAt (I := torusModel) g x / 2 = 0 := by
        rcases mul_eq_zero.mp h1.symm with h | h
        · exact h
        · exact absurd h hden.ne'
      linarith
    exact metricRm04StandardAt_eq_zero_of_scalar_eq_zero_of_finrank_eq_two g hdim hs v w z u
  have hR : ∀ x (X Y W : TangentSpace torusModel x),
      riemannOp (leviCivitaConnection (I := torusModel) g) x X Y W = 0 := by
    intro x X Y W
    by_contra hne
    have hpos := g.pos x _ hne
    have hEq :
        metricRm04StandardAt (I := torusModel) g x X Y W
            (((riemannOp (leviCivitaConnection (I := torusModel) g) x) X) Y W) =
          g.inner x
            (((riemannOp (leviCivitaConnection (I := torusModel) g) x) X) Y W)
            (((riemannOp (leviCivitaConnection (I := torusModel) g) x) X) Y W) :=
      eq_inner_riem g x X Y W
        (((riemannOp (leviCivitaConnection (I := torusModel) g) x) X) Y W)
    rw [← hEq, hfull] at hpos
    exact lt_irrefl 0 hpos
  let : IsManifold torusModel 1 TorusT :=
    IsManifold.of_le (I := torusModel) (M := TorusT) (n := (∞ : WithTop ℕ∞)) (by decide)
  let : RiemannianBundle (fun x : TorusT => TangentSpace torusModel x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle TorusPlane (fun x : TorusT => TangentSpace torusModel x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace TorusT := EMetricSpace.ofRiemannianMetric torusModel TorusT
  let : CompleteSpace TorusT := (RiemannianMetricComplete.of_compact g).complete
  have hEg : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := torusModel) (M := TorusT) g := fun z v =>
    DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := torusModel) g z v
  obtain ⟨v₁, v₂, hloc, hsurj, hli, hfib⟩ :=
    exists_exp_lattice_of_flat (I := torusModel) (M := TorusT) hdim torusOrientation g
      hEg hR p
  have hray : ∀ s : ℝ,
      expMapIntrinsic (I := torusModel) g hEg p (show TangentSpace torusModel p from s • v₁) =
        intrinsicGeodesic (I := torusModel) g hEg p (show TangentSpace torusModel p from v₁) s :=
    fun s => intrinsicGeodesic_smul (I := torusModel) g hEg p
      (show TangentSpace torusModel p from v₁) s
  have hfun : (fun s : ℝ => expMapIntrinsic (I := torusModel) g hEg p
      (show TangentSpace torusModel p from s • v₁)) =
      intrinsicGeodesic (I := torusModel) g hEg p (show TangentSpace torusModel p from v₁) :=
    funext hray
  refine ⟨fun z => expMapIntrinsic (I := torusModel) g hEg p (show TangentSpace torusModel p from z),
    v₁, v₂, hloc.contMDiff.continuous, hsurj, hli, hfib, ?_, ?_, ?_⟩
  · have h := hray 0
    rw [zero_smul] at h
    rw [intrinsicGeodesic_zero] at h
    exact h
  · change ContMDiff 𝓘(ℝ, ℝ) torusModel ∞ (fun s : ℝ => expMapIntrinsic (I := torusModel) g hEg p
      (show TangentSpace torusModel p from s • v₁))
    rw [hfun]
    exact intrinsicGeodesic_contMDiff (I := torusModel) g hEg p _
  · change Geodesic.Equation.IsGeodesic (I := torusModel) g (fun s : ℝ => expMapIntrinsic
      (I := torusModel) g hEg p (show TangentSpace torusModel p from s • v₁))
    rw [hfun]
    exact intrinsicGeodesic_isGeodesic (I := torusModel) g hEg p _

theorem exists_exp_lattice_torus (g : SmoothRiemannianMetric torusModel Topology.Torus)
    (hflat : ∀ (x : Topology.Torus) (v w : TangentSpace torusModel x),
      metricRm04StandardAt g x v w w v = 0) (p : Topology.Torus) :
    ∃ (F : TorusPlane → Topology.Torus) (v₁ v₂ : TorusPlane),
      Continuous F ∧ Surjective F ∧ LinearIndependent ℝ ![v₁, v₂] ∧
      (∀ y z : TorusPlane, F y = F z ↔ ∃ m n : ℤ, z - y = m • v₁ + n • v₂) ∧
      F 0 = p ∧
      ContMDiff 𝓘(ℝ, ℝ) torusModel ∞ (fun s : ℝ => F (s • v₁)) ∧
      Geodesic.Equation.IsGeodesic (I := torusModel) g (fun s : ℝ => F (s • v₁)) :=
  exists_exp_lattice_torusT (g : SmoothRiemannianMetric torusModel TorusT) hflat (p : TorusT)

end DifferentialGeometry.Geometry.Exponential.Flat
