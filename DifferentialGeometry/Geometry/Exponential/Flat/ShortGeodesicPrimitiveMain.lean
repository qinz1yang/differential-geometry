module

public import DifferentialGeometry.Geometry.Exponential.Flat.TorusClosedGeodesic
public import DifferentialGeometry.Topology.FundamentalGroup.MarkedMapComposition

public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology Set Function DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff ContinuousMap
namespace DifferentialGeometry.Geometry.Exponential.Flat

theorem exists_primitive_closed_geodesic (g : SmoothRiemannianMetric torusModel Torus)
    (hflat : ∀ (x : Torus) (v w : TangentSpace torusModel x),
      DifferentialGeometry.Geometry.Curvature.metricRm04StandardAt g x v w w v = 0) :
    ∃ loop : freeLoop Torus,
      _root_.Topology.IsEmbedding loop ∧
      ContMDiff 𝓘(ℝ, ℝ) torusModel ∞ (loopLift loop) ∧
      DifferentialGeometry.Geometry.Geodesic.Equation.IsGeodesic (I := torusModel) g
        (loopLift loop) ∧
      ∃ e : FundamentalGroup Torus (loop 0) ≃* Multiplicative ℤ × Multiplicative ℤ,
        e (loopDegreeClass loop 1) = (Multiplicative.ofAdd 1, 1) := by
  let x : Torus := ((1 : Circle), (1 : Circle))
  let a : FundamentalGroup Torus x :=
    DifferentialGeometry.Topology.torusFundamentalGroup.symm
      ((Multiplicative.ofAdd (1 : ℤ)), 1)
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
  let γ : freeLoop Torus := pathToCircle p
  have hbase : γ 0 = x := pathToCircle_zero p
  have hpath : intLoop γ 1 = p.cast hbase hbase := by
    apply Path.ext
    funext t
    rw [intLoop_apply, Path.cast_coe]
    dsimp only [γ]
    simpa only [Int.cast_one, one_mul] using pathToCircle_coe p t
  have hloop : loopDegreeClass γ 1 =
      FundamentalGroup.fromPath ((Path.Homotopic.Quotient.mk p).cast hbase hbase) := by
    unfold loopDegreeClass
    rw [hpath, Path.Homotopic.Quotient.mk_cast]
  have hchange_cast : ∀ {y : Torus} (hy : y = x),
      fundamentalGroupChangeBasepoint (hy.symm ▸ Path.refl x)
        (FundamentalGroup.fromPath ((Path.Homotopic.Quotient.mk p).cast hy hy)) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) := by
    intro y hy
    subst hy
    rw [fundamentalGroupChangeBasepoint_refl]
    change FundamentalGroup.fromPath ((Path.Homotopic.Quotient.mk p).cast rfl rfl) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)
    rw [Path.Homotopic.Quotient.cast_rfl_rfl]
  let e : FundamentalGroup Torus (γ 0) ≃* Multiplicative ℤ × Multiplicative ℤ :=
    (fundamentalGroupChangeBasepoint (hbase.symm ▸ Path.refl x)).trans
      DifferentialGeometry.Topology.torusFundamentalGroup
  have he : e (loopDegreeClass γ 1) = (Multiplicative.ofAdd 1, 1) := by
    dsimp only [e]
    rw [hloop]
    change DifferentialGeometry.Topology.torusFundamentalGroup
      (fundamentalGroupChangeBasepoint (hbase.symm ▸ Path.refl x)
        (FundamentalGroup.fromPath ((Path.Homotopic.Quotient.mk p).cast hbase hbase))) = _
    rw [hchange_cast hbase]
    change DifferentialGeometry.Topology.torusFundamentalGroup
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) = _
    rw [hp]
    dsimp only [a]
    exact (DifferentialGeometry.Topology.torusFundamentalGroup).apply_symm_apply
      ((Multiplicative.ofAdd (1 : ℤ)), 1)
  obtain ⟨loop, hemb, hsm, hgeo, hprim, β, hβ⟩ :=
    DifferentialGeometry.Geometry.Exponential.Flat.exists_closed_geodesic_of_primitive_class
      g hflat γ ⟨e, he⟩
  exact ⟨loop, hemb, hsm, hgeo, hprim⟩

end DifferentialGeometry.Geometry.Exponential.Flat
