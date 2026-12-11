module

public import DifferentialGeometry.Topology.Manifold.Diffeomorph.Sigma
public import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas.Interior
public import DifferentialGeometry.Topology.ThreeManifold.PairedBallSeam
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.PairedCuttingSphere
public import DifferentialGeometry.Topology.Homeomorph.QuotientDescent
public import DifferentialGeometry.Topology.ThreeManifold.PairedBallGluing

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Metric
open scoped Manifold ContDiff

open Set Metric

section

namespace DifferentialGeometry.Topology.ThreeManifold

universe u v w
abbrev PairedBallEmptySmooth.PairedBallEmpty.E3 := EuclideanSpace ℝ (Fin 3)
variable {V : Type v} {E : Type w} [IsEmpty E]
  (N : V → ConnectedClosedOrientedManifold.{u} 3)
  (endpoint : E → Bool → V)
  (chart : (e : E) → (t : Bool) →
    OrientedBallChart (N (endpoint e t)).toClosedOrientedManifold)

def puncturedFactorHomeomorphOfIsEmpty (v : V) :
    PairedBallGluing.PuncturedFactor N endpoint chart v ≃ₜ (N v).Carrier := by
  let h (x : (N v).Carrier) : (⟨v, x⟩ : Σ v, (N v).Carrier) ∉
      ⋃ p, PairedBallGluing.flagMap N endpoint chart p '' ball (0 : PairedBallEmptySmooth.PairedBallEmpty.E3) 1 := by
    intro hx
    obtain ⟨p, _⟩ := mem_iUnion.mp hx
    exact isEmptyElim p.1
  exact
    { toFun := Subtype.val
      invFun := fun x => ⟨x, h x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk h }

@[simp] theorem puncturedFactorHomeomorphOfIsEmpty_apply (v : V)
    (x : PairedBallGluing.PuncturedFactor N endpoint chart v) :
    puncturedFactorHomeomorphOfIsEmpty N endpoint chart v x = x.val := rfl

def quotientHomeomorphOfIsEmpty
    (hdisj : Pairwise fun p q =>
      Disjoint (PairedBallGluing.flagMap N endpoint chart p '' closedBall (0 : PairedBallEmptySmooth.PairedBallEmpty.E3) 2)
        (PairedBallGluing.flagMap N endpoint chart q '' closedBall (0 : PairedBallEmptySmooth.PairedBallEmpty.E3) 2))
    (attachment : E → BoundaryAttachment) :
    Quot (fun x y => ∃ e, seamRel N endpoint chart hdisj e (attachment e) x y) ≃ₜ
      (Σ v, (N v).Carrier) :=
  (Homeomorph.Quot.emptyRelation _ (fun _ _ ⟨e, _⟩ => isEmptyElim e)).trans
    (Homeomorph.sigmaCongrRight (puncturedFactorHomeomorphOfIsEmpty N endpoint chart))

@[simp] theorem quotientHomeomorphOfIsEmpty_mk
    (hdisj : Pairwise fun p q =>
      Disjoint (PairedBallGluing.flagMap N endpoint chart p '' closedBall (0 : PairedBallEmptySmooth.PairedBallEmpty.E3) 2)
        (PairedBallGluing.flagMap N endpoint chart q '' closedBall (0 : PairedBallEmptySmooth.PairedBallEmpty.E3) 2))
    (attachment : E → BoundaryAttachment) (v : V) (x : PairedBallGluing.PuncturedFactor N endpoint chart v) :
    quotientHomeomorphOfIsEmpty N endpoint chart hdisj attachment (Quot.mk _ ⟨v, x⟩) =
      ⟨v, x.val⟩ := rfl

end DifferentialGeometry.Topology.ThreeManifold

end

namespace DifferentialGeometry.Topology.ThreeManifold

universe u v w
abbrev PairedBallEmptySmooth.E3 := EuclideanSpace ℝ (Fin 3)
variable {V : Type v} {E : Type w} [IsEmpty E]
  (N : V → ConnectedClosedOrientedManifold.{u} 3)
  (endpoint : E → Bool → V)
  (chart : (e : E) → (b : Bool) →
    OrientedBallChart (N (endpoint e b)).toClosedOrientedManifold)
  (hdisj : Pairwise fun p q =>
    Disjoint (PairedBallGluing.flagMap N endpoint chart p '' closedBall (0 : PairedBallEmptySmooth.E3) 2)
      (PairedBallGluing.flagMap N endpoint chart q '' closedBall (0 : PairedBallEmptySmooth.E3) 2))
  (attachment : E → BoundaryAttachment)
  (C : ∀ v, SmoothBoundaryAtlas (𝓡 3) 3
    {x : (N v).Carrier | (⟨v, x⟩ : Σ v, (N v).Carrier) ∉
      ⋃ p, PairedBallGluing.flagMap N endpoint chart p '' ball (0 : PairedBallEmptySmooth.E3) 1})

theorem exists_smooth_quotient_atlas_of_isEmpty :
    let _ : ∀ v, ChartedSpace (EuclideanHalfSpace 3)
      (PairedBallGluing.PuncturedFactor N endpoint chart v) := fun v => (C v).toChartedSpace
    ∃ Qcharts : ChartedSpace PairedBallEmptySmooth.E3
      (Quot (fun x y => ∃ e, seamRel N endpoint chart hdisj e (attachment e) x y)),
      let _ := Qcharts
      IsManifold (𝓡 3) ∞
        (Quot (fun x y => ∃ e, seamRel N endpoint chart hdisj e (attachment e) x y)) ∧
      IsLocalDiffeomorph (𝓡∂ 3) (𝓡 3) ∞
        (Surgery.FiniteCap.allCoreInclusion N endpoint chart hdisj attachment) ∧
      (∀ e, IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
        (Surgery.FiniteCap.allSeamChart N endpoint chart hdisj attachment e)) ∧
      ∃ D : Diffeomorph (𝓡 3) (𝓡 3)
          (Quot (fun x y => ∃ e, seamRel N endpoint chart hdisj e (attachment e) x y))
          (Σ v, (N v).Carrier) ∞,
        ∀ q, D q = quotientHomeomorphOfIsEmpty N endpoint chart hdisj attachment q := by
  let _ : ∀ v, ChartedSpace (EuclideanHalfSpace 3)
    (PairedBallGluing.PuncturedFactor N endpoint chart v) := fun v => (C v).toChartedSpace
  let _ : ∀ v, IsManifold (𝓡∂ 3) ∞ (PairedBallGluing.PuncturedFactor N endpoint chart v) :=
    fun v => (C v).isManifold
  let H := quotientHomeomorphOfIsEmpty N endpoint chart hdisj attachment
  let Qcharts := DifferentialGeometry.Manifold.Homeomorph.pullbackChartedSpace (H := PairedBallEmptySmooth.E3) H
  let _ := Qcharts
  let _ := DifferentialGeometry.Manifold.Homeomorph.instIsManifoldPullback (I := 𝓡 3) (n := ∞) H
  refine ⟨Qcharts, inferInstance, ?_, fun e => isEmptyElim e,
    DifferentialGeometry.Manifold.Homeomorph.pullbackDiffeomorph (I := 𝓡 3) (n := ∞) H,
    fun _ => rfl⟩
  apply isLocalDiffeomorph_pullback_of_comp H
  let f : (Σ v, PairedBallGluing.PuncturedFactor N endpoint chart v) → Σ v, (N v).Carrier :=
    fun x => ⟨x.fst, x.snd.val⟩
  have hf : IsLocalDiffeomorph (𝓡∂ 3) (𝓡 3) ∞ f := by
    apply (isLocalDiffeomorph_sigma_iff f).mpr
    intro v
    change IsLocalDiffeomorph (𝓡∂ 3) (𝓡 3) ∞
      ((Sigma.mk (β := fun w => (N w).Carrier) v) ∘
        (Subtype.val : PairedBallGluing.PuncturedFactor N endpoint chart v → (N v).Carrier))
    apply DifferentialGeometry.isLocalDiffeomorph_comp
      (isLocalDiffeomorph_sigmaMk (I := 𝓡 3) (M := fun w => (N w).Carrier) v)
    intro x
    apply (C v).isLocalDiffeomorphAt_subtype_val
    have hK : {x : (N v).Carrier | (⟨v, x⟩ : Σ v, (N v).Carrier) ∉
        ⋃ p, PairedBallGluing.flagMap N endpoint chart p '' ball (0 : PairedBallEmptySmooth.E3) 1} = univ := by
      ext x
      simp
    simpa only [hK, interior_univ] using (mem_univ x.val)
  change IsLocalDiffeomorph (𝓡∂ 3) (𝓡 3) ∞
    (f ∘ (Subtype.val : Surgery.FiniteCap.allCore N endpoint chart hdisj → Σ v, PairedBallGluing.PuncturedFactor N endpoint chart v))
  exact DifferentialGeometry.isLocalDiffeomorph_comp hf
    (DifferentialGeometry.isLocalDiffeomorph_subtype_val (Surgery.FiniteCap.allCore N endpoint chart hdisj))

end DifferentialGeometry.Topology.ThreeManifold
