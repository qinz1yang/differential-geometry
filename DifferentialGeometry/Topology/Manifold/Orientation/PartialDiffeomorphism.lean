module

public import DifferentialGeometry.Topology.Manifold.Orientation.LocalDiffeomorphism
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationOpen
public import DifferentialGeometry.Topology.Manifold.OrientationDiffeomorphTransport
public import DifferentialGeometry.Topology.VectorBundle.DiscCoreTransport

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Bundle Manifold DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff
namespace DifferentialGeometry.Topology.Manifold

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

def partialDiffeoSubtype (G : PartialDiffeomorph I I N N ∞) :
    (⟨G.source, G.open_source⟩ : TopologicalSpace.Opens N) ≃ₘ⟮I, I⟯
      (⟨G.target, G.open_target⟩ : TopologicalSpace.Opens N) where
  toFun x := ⟨G x.1, G.map_source x.2⟩
  invFun y := ⟨G.symm y.1, G.symm.map_source y.2⟩
  left_inv x := Subtype.ext (G.left_inv x.2)
  right_inv y := Subtype.ext (G.right_inv y.2)
  contMDiff_toFun := by
    refine (ContMDiff.subtypeVal_comp_iff _ _).mp ?_
    exact G.contMDiffOn.comp_contMDiff contMDiff_subtype_val (fun x => x.2)
  contMDiff_invFun := by
    refine (ContMDiff.subtypeVal_comp_iff _ _).mp ?_
    exact G.symm.contMDiffOn.comp_contMDiff contMDiff_subtype_val (fun x => x.2)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ N] in
theorem mfderiv_partialDiffeoSubtype (G : PartialDiffeomorph I I N N ∞)
    (x : (⟨G.source, G.open_source⟩ : TopologicalSpace.Opens N)) (v : TangentSpace I x) :
    mfderiv I I (partialDiffeoSubtype G) x v = mfderiv I I G x.1 v := by
  have h1 : (Subtype.val : (⟨G.target, G.open_target⟩ : TopologicalSpace.Opens N) → N) ∘
      (partialDiffeoSubtype G) = G ∘ (Subtype.val) := rfl
  have e1 := mfderiv_comp (I := I) (I' := I) (I'' := I) x
    ((contMDiff_subtype_val (I := I) (n := ∞)).mdifferentiableAt (by simp)
      (x := partialDiffeoSubtype G x))
    ((partialDiffeoSubtype G).contMDiff.mdifferentiableAt (by simp))
  have e2 := mfderiv_comp (I := I) (I' := I) (I'' := I) x
    ((G.contMDiffOn.contMDiffAt (G.open_source.mem_nhds x.2)).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (I := I) (n := ∞)).mdifferentiableAt (by simp) (x := x))
  rw [h1] at e1
  rw [e2, DifferentialGeometry.mfderiv_subtype_val] at e1
  have := DFunLike.congr_fun e1 v
  rw [DifferentialGeometry.mfderiv_subtype_val] at this
  exact this.symm

set_option backward.isDefEq.respectTransparency false in
theorem orientation_propagate {n : ℕ} (G : PartialDiffeomorph I I N N ∞)
    (hconn : IsPreconnected G.target) (O : ManifoldOrientation I N n) {y0 : N}
    (hy0 : y0 ∈ G.source)
    (h0 : Orientation.map (Fin n)
      ((G.isLocalDiffeomorphAt I I ∞ hy0).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
      (O.orientation y0) = O.orientation (G y0))
    {y : N} (hy : y ∈ G.source) :
    Orientation.map (Fin n)
      ((G.isLocalDiffeomorphAt I I ∞ hy).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
      (O.orientation y) = O.orientation (G y) := by
  have htarget : PreconnectedSpace (⟨G.target, G.open_target⟩ : TopologicalSpace.Opens N) :=
    isPreconnected_iff_preconnectedSpace.mp hconn
  let e := partialDiffeoSubtype G
  have hsource : PreconnectedSpace (⟨G.source, G.open_source⟩ : TopologicalSpace.Opens N) := by
    have himg : IsPreconnected
        (e.symm '' (univ : Set (⟨G.target, G.open_target⟩ : TopologicalSpace.Opens N))) :=
      IsPreconnected.image (preconnectedSpace_iff_univ.mp htarget)
        (fun x : (⟨G.target, G.open_target⟩ : TopologicalSpace.Opens N) => e.symm x)
        (continuousOn_univ.mpr e.symm.contMDiff.continuous)
    have hrange : Set.range (fun x : (⟨G.target, G.open_target⟩ : TopologicalSpace.Opens N) =>
        e.symm x) = univ := Set.range_eq_univ.mpr e.symm.surjective
    rw [Set.image_univ, hrange] at himg
    exact preconnectedSpace_iff_univ.mpr himg
  have key : ∀ x : (⟨G.source, G.open_source⟩ : TopologicalSpace.Opens N),
      ((e.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv =
        ((G.isLocalDiffeomorphAt I I ∞ x.2).mfderivToContinuousLinearEquiv (by simp)
          |>.toLinearEquiv : TangentSpace I x ≃ₗ[ℝ] TangentSpace I (e x)) := by
    intro x
    ext v
    exact mfderiv_partialDiffeoSubtype G x v
  have h := DifferentialGeometry.Topology.Manifold.orientation_map_eq_of_isPreconnected_source
    (G := e) e.isLocalDiffeomorph (OM := O.restrictOpen _) (ON := O.restrictOpen _)
    (x₀ := ⟨y0, hy0⟩) (by
      rw [key, DifferentialGeometry.ManifoldOrientation.restrictOpen_orientation,
        DifferentialGeometry.ManifoldOrientation.restrictOpen_orientation]
      exact h0) ⟨y, hy⟩
  rw [key] at h
  rw [DifferentialGeometry.ManifoldOrientation.restrictOpen_orientation,
    DifferentialGeometry.ManifoldOrientation.restrictOpen_orientation] at h
  exact h

omit [FiniteDimensional ℝ E] in
theorem orientation_of_eventuallyEq_id {n : ℕ} (G : PartialDiffeomorph I I N N ∞)
    (O : ManifoldOrientation I N n) {y0 : N} (hy0 : y0 ∈ G.source)
    (h : G =ᶠ[nhds y0] id) :
    Orientation.map (Fin n)
      ((G.isLocalDiffeomorphAt I I ∞ hy0).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
      (O.orientation y0) = O.orientation (G y0) := by
  have hd : mfderiv I I G y0 = ContinuousLinearMap.id ℝ _ := by
    rw [h.mfderiv_eq]; exact mfderiv_id
  have key : ∀ (w : N) (_ : w = y0) (L : TangentSpace I y0 ≃ₗ[ℝ] TangentSpace I w),
      (∀ v, L v = v) → Orientation.map (Fin n) L (O.orientation y0) = O.orientation w := by
    rintro w rfl L hL
    have : L = LinearEquiv.refl ℝ _ := LinearEquiv.ext hL
    rw [this, Orientation.map_refl]; rfl
  refine key (G y0) h.eq_of_nhds _ (fun v => ?_)
  change mfderiv I I G y0 v = v
  rw [hd]; rfl

end General

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

theorem nonempty_smoothOrientation_of_ball_chart
    {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
    (o : ManifoldOrientation I3 M 3)
    {Ns : Type*} [TopologicalSpace Ns] [ChartedSpace E3 Ns]
    (Ψ : PartialDiffeomorph I3 I3 M Ns ∞) (hΨ : Ψ.target = univ)
    {EB F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {V : B → Type*} [TopologicalSpace (TotalSpace F V)] [∀ b, NormedAddCommGroup (V b)]
    [∀ b, NormedSpace ℝ (V b)] [FiberBundle F V] [VectorBundle ℝ F V]
    [ContMDiffVectorBundle ∞ F V IB]
    (D : Diffeomorph (IB.prod 𝓘(ℝ, F)) I3 (TotalSpace F V) Ns ∞) :
    Nonempty (SmoothOrientation (IB.prod 𝓘(ℝ, F)) (TotalSpace F V)) := by
  let o' : ManifoldOrientation I3 M (Module.finrank ℝ E3) :=
    Eq.rec (motive := fun m _ => ManifoldOrientation I3 M m) o o.dimension_eq.symm
  let oM := smoothOrientationOfManifoldOrientation I3 o'
  let U : TopologicalSpace.Opens M := ⟨Ψ.source, Ψ.open_source⟩
  have hmem : ∀ y : Ns, y ∈ Ψ.symm.source := by
    intro y
    rw [PartialDiffeomorph.symm_source, hΨ]
    exact mem_univ y
  let f : Ns → U := fun y => ⟨Ψ.symm y, by
    have h := Ψ.symm.map_source (hmem y)
    rwa [show Ψ.symm.target = Ψ.source from rfl] at h⟩
  let e : U ≃ₜ Ns :=
    { toFun := fun x : U => Ψ x.val
      invFun := f
      left_inv := fun x : U => by
        apply Subtype.ext
        exact Ψ.left_inv x.property
      right_inv := fun y : Ns => Ψ.right_inv (hmem y)
      continuous_toFun := Ψ.contMDiffOn.continuousOn.comp_continuous continuous_subtype_val
        (fun x => x.property)
      continuous_invFun := by
        apply Continuous.subtype_mk
        exact Ψ.contMDiffOn_invFun.continuousOn.comp_continuous continuous_id hmem }
  have hf : ContMDiff I3 I3 ∞ (fun x : U => Ψ x.val) := by
    intro x
    rw [contMDiffAt_subtype_iff]
    exact Ψ.contMDiffOn.contMDiffAt (Ψ.open_source.mem_nhds x.property)
  have hg : ContMDiff I3 I3 ∞ e.symm := by
    intro y
    change ContMDiffAt I3 I3 ∞ f y
    have hcomp : ContMDiffAt I3 I3 ∞ (fun y : Ns => (f y).val) y := by
      simpa [f] using Ψ.contMDiffOn_invFun.contMDiffAt (by rw [hΨ]; exact Filter.univ_mem)
    exact (ContMDiffAt.subtypeVal_comp_iff U f y).mp hcomp
  let Φ : Diffeomorph I3 (IB.prod 𝓘(ℝ, F)) U (TotalSpace F V) ∞ :=
    { toEquiv := e.toEquiv.trans D.toEquiv.symm
      contMDiff_toFun := D.symm.contMDiff.comp hf
      contMDiff_invFun := hg.comp D.contMDiff }
  exact DifferentialGeometry.Manifold.nonempty_smoothOrientation_of_diffeomorph
    (I := I3) (J := IB.prod 𝓘(ℝ, F)) (o := restrictSmoothOrientation I3 U oM) Φ

end DifferentialGeometry.Topology.Manifold
