module

public import DifferentialGeometry.Geometry.Hyperbolic.Cusp.Defs
public import DifferentialGeometry.Geometry.Hyperbolic.FiniteVolumeModel
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.GraphPresentation
public import DifferentialGeometry.Topology.LoopSpace.CircleDegree
public import DifferentialGeometry.Topology.Manifold.ComponentLift
public import DifferentialGeometry.Topology.Manifold.Components
public import DifferentialGeometry.Topology.Manifold.HalfLine

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Geometrization.GraphPresentation
open Manifold Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Hyperbolic
universe u

structure HyperbolicTruncation (H : FiniteVolumeHyperbolicModel.{u}) where
  core : CompactCarrier.{u}
  connected : ConnectedSpace core.Carrier
  inclusion : C(core.Carrier, H.Carrier)
  embedding : IsSmoothEmbedding core.model (𝓡 3) ∞ inclusion
  interior_image : IsOpen (inclusion '' (core.interior : Set core.Carrier))
  count : ℕ
  boundary : BoundaryTori core count
  boundary_exhausted : core.model.boundary core.Carrier = boundary.image
  cusp : Fin count → HyperbolicCusp
  cuspMap : Fin count → CuspHalfSpace → H.Carrier
  cuspEmbedding : ∀ i, IsSmoothEmbedding halfCollarModel (𝓡 3) ∞ (cuspMap i)
  cuspIsometry : ∀ i p (v w : TangentSpace halfCollarModel p),
    H.metric.inner (cuspMap i p)
      (mfderiv halfCollarModel (𝓡 3) (cuspMap i) p v)
      (mfderiv halfCollarModel (𝓡 3) (cuspMap i) p w) = (cusp i).metric.inner p v w
  cusp_zero : ∀ i x, cuspMap i (x, halfZero) = inclusion (boundary.torusMap i x)
  cusp_disjoint : Pairwise (fun i j => Disjoint (range (cuspMap i)) (range (cuspMap j)))
  intersection : ∀ i, range inclusion ∩ range (cuspMap i) = range (fun x : Torus => cuspMap i (x, halfZero))
  exhausts : range inclusion ∪ (⋃ i, range (cuspMap i)) = univ


namespace HyperbolicTruncation

variable {H : FiniteVolumeHyperbolicModel.{u}}

theorem cuspMap_eq (T : HyperbolicTruncation H) {q q' : Fin T.count} {c c' : CuspHalfSpace}
    (h : T.cuspMap q c = T.cuspMap q' c') : q = q' ∧ c = c' := by
  have hq : q = q' := by
    by_contra hne
    exact Set.disjoint_left.mp (T.cusp_disjoint hne) ⟨c, rfl⟩ ⟨c', h.symm⟩
  subst hq
  exact ⟨rfl, (T.cuspEmbedding q).isEmbedding.injective h⟩

theorem cuspSlice_inner_eq (τ : HyperbolicTruncation H) (j : Fin τ.count) (loop : freeLoop Torus)
    (hs : ContMDiff 𝓘(ℝ, ℝ) torusModel ∞ (loopLift loop)) (s : ℝ) :
    H.metric.inner (τ.cuspMap j (loopLift loop s, halfZero))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => τ.cuspMap j (loopLift loop s, halfZero)) s 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => τ.cuspMap j (loopLift loop s, halfZero)) s 1) =
      (τ.cusp j).torusMetric.inner (loopLift loop s)
        (mfderiv 𝓘(ℝ, ℝ) torusModel (loopLift loop) s 1)
        (mfderiv 𝓘(ℝ, ℝ) torusModel (loopLift loop) s 1) := by
  have hφ : ContMDiff 𝓘(ℝ, ℝ) halfCollarModel ∞
      (fun s : ℝ => ((loopLift loop s, halfZero) : Torus × EuclideanHalfSpace 1)) :=
    hs.prodMk contMDiff_const
  have hψ : ContMDiff halfCollarModel (𝓡 3) ∞ (τ.cuspMap j) := (τ.cuspEmbedding j).contMDiff
  have hdφ : MDifferentiableAt 𝓘(ℝ, ℝ) halfCollarModel
      (fun s : ℝ => ((loopLift loop s, halfZero) : Torus × EuclideanHalfSpace 1)) s :=
    (hφ s).mdifferentiableAt (by simp)
  have hdψ : MDifferentiableAt halfCollarModel (𝓡 3) (τ.cuspMap j) (loopLift loop s, halfZero) :=
    (hψ _).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := halfCollarModel) (I'' := 𝓡 3) s hdψ hdφ
  have hprod : mfderiv 𝓘(ℝ, ℝ) halfCollarModel
      (fun s : ℝ => ((loopLift loop s, halfZero) : Torus × EuclideanHalfSpace 1)) s =
      (mfderiv 𝓘(ℝ, ℝ) torusModel (loopLift loop) s).prod
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 1) (fun _ : ℝ => (halfZero : EuclideanHalfSpace 1)) s) :=
    mfderiv_prodMk ((hs s).mdifferentiableAt (by simp)) mdifferentiableAt_const
  have e : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => τ.cuspMap j (loopLift loop s, halfZero)) s 1 =
      mfderiv halfCollarModel (𝓡 3) (τ.cuspMap j) (loopLift loop s, halfZero)
        (mfderiv 𝓘(ℝ, ℝ) halfCollarModel
          (fun s : ℝ => ((loopLift loop s, halfZero) : Torus × EuclideanHalfSpace 1)) s 1) := by
    rw [show (fun s => τ.cuspMap j (loopLift loop s, halfZero)) =
      (τ.cuspMap j) ∘ (fun s : ℝ => ((loopLift loop s, halfZero) : Torus × EuclideanHalfSpace 1))
      from rfl, hcomp]
    rfl
  have hv1 : (mfderiv 𝓘(ℝ, ℝ) halfCollarModel
      (fun s : ℝ => ((loopLift loop s, halfZero) : Torus × EuclideanHalfSpace 1)) s 1).1 =
      mfderiv 𝓘(ℝ, ℝ) torusModel (loopLift loop) s 1 :=
    congrArg (fun L => (L 1).1) hprod
  have hv2 : (mfderiv 𝓘(ℝ, ℝ) halfCollarModel
      (fun s : ℝ => ((loopLift loop s, halfZero) : Torus × EuclideanHalfSpace 1)) s 1).2 = 0 := by
    have := congrArg (fun L => (L 1).2) hprod
    refine this.trans ?_
    simp only [mfderiv_const]
    rfl
  have hz : Real.exp (-(halfZero : EuclideanHalfSpace 1).val 0) = 1 := by
    have h0 : (halfZero : EuclideanHalfSpace 1).val 0 = 0 := rfl
    rw [h0, neg_zero, Real.exp_zero]
  rw [e, τ.cuspIsometry j _ _ _, (τ.cusp j).metric_formula, hv1, hv2]
  simp [hz]

theorem cuspMap_not_mem_range_inclusion (T : HyperbolicTruncation H) (q : Fin T.count)
    {p : CuspHalfSpace} (hp : 0 < p.2.val 0) :
    T.cuspMap q p ∉ range T.inclusion := by
  intro hmem
  have h1 : T.cuspMap q p ∈ range T.inclusion ∩ range (T.cuspMap q) := ⟨hmem, p, rfl⟩
  rw [T.intersection q] at h1
  obtain ⟨x, hx⟩ := h1
  have hxp : (x, halfZero) = p := (T.cuspEmbedding q).isEmbedding.injective hx
  rw [← hxp] at hp
  exact lt_irrefl _ hp

end HyperbolicTruncation

private theorem halfSpaceOneLift_val_zero' (t : ℝ) : (halfSpaceOneLift t).1 0 = max t 0 := rfl

private theorem halfSpaceOneLift_val_zero_self' (y : EuclideanHalfSpace 1) :
    halfSpaceOneLift (y.1 0) = y := by
  rw [halfSpaceOneLift_eq]
  have heq : (⟨max 0 (y.1 0), le_max_left 0 (y.1 0)⟩ : Ici (0 : ℝ)) =
      halfSpaceOneHomeomorph y := Subtype.ext (max_eq_right y.2)
  rw [heq]
  exact halfSpaceOneHomeomorph.symm_apply_apply y

private theorem isPreconnected_cuspDomain' : IsPreconnected cuspDomain := by
  have hS : IsPreconnected ((univ : Set Torus) ×ˢ Ico (0 : ℝ) 100) :=
    isPreconnected_univ.prod isPreconnected_Ico
  have hcont : ContinuousOn
      (fun q : Torus × ℝ => ((q.1, halfSpaceOneLift q.2) : CuspHalfSpace))
      ((univ : Set Torus) ×ˢ Ico (0 : ℝ) 100) := by
    refine continuousOn_fst.prodMk ?_
    exact contMDiffOn_halfSpaceOneLift.continuousOn.comp continuousOn_snd
      (fun q hq => (mem_Ico.mp hq.2).1)
  have himg := hS.image _ hcont
  convert himg using 1
  ext p
  constructor
  · intro hp
    refine ⟨(p.1, p.2.1 0), ⟨mem_univ _, p.2.2, hp⟩, ?_⟩
    exact Prod.ext rfl (halfSpaceOneLift_val_zero_self' p.2)
  · rintro ⟨q, ⟨-, hq0, hq1⟩, rfl⟩
    change max q.2 0 < 100
    exact max_lt hq1 (by norm_num)

theorem exists_compLift {Q : ClosedOrientedManifold.{u} 3}
    (C : ConnectedComponents Q.Carrier)
    (L : CuspHalfSpace → Q.Carrier) (hL : ContMDiffOn halfCollarModel (𝓡 3) ∞ L cuspDomain)
    (q₀ : CuspHalfSpace) (hq₀ : q₀ ∈ cuspDomain)
    (hq₀C : ConnectedComponents.mk (L q₀) = C) :
    ∃ L' : CuspHalfSpace → (Q.component C).Carrier,
      (∀ p ∈ cuspDomain, (L' p).val = L p) ∧
      ContMDiffOn halfCollarModel (𝓡 3) ∞ L' cuspDomain := by
  have hC : (Q.componentOpen C : Set Q.Carrier) = connectedComponent (L q₀) := by
    rw [DifferentialGeometry.Topology.ClosedOrientedManifold.componentOpen_coe, ← hq₀C,
      DifferentialGeometry.Topology.ClosedOrientedManifold.componentSet_mk]
  exact DifferentialGeometry.exists_contMDiffOn_componentLift
    (C := Q.componentOpen C) (s := cuspDomain) (f := L)
    (x₀ := q₀) isPreconnected_cuspDomain' hL hq₀ hC

end DifferentialGeometry.Geometry.Hyperbolic
