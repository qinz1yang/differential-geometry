module

public import DifferentialGeometry.Geometry.Exponential.Inverse.Branch
public import DifferentialGeometry.Geometry.Exponential.Variation.Smoothness

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Exponential.DiagonalExponential




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

structure DiagonalInverseBranch
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) where
  hom : OpenPartialHomeomorph (TangentBundle I M) (M × M)
  zero_mem :
    (⟨p, (0 : TangentSpace I p)⟩ : TangentBundle I M) ∈ hom.source
  hom_eq : EqOn (fun u ↦ hom u) (Variation.Smoothness.diagExp (I := I) g hEnorm) hom.source
  inv_contMDiffOn : ContMDiffOn (I.prod I) I.tangent ∞ hom.symm hom.target

namespace DiagonalInverseBranch

def inv
    {g : SmoothRiemannianMetric I M}
    {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g}
    {p : M} (B : DiagonalInverseBranch (I := I) g hEnorm p) :
    M × M → TangentBundle I M :=
  B.hom.symm

def dom
    {g : SmoothRiemannianMetric I M}
    {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g}
    {p : M} (B : DiagonalInverseBranch (I := I) g hEnorm p) : Set (M × M) :=
  B.hom.target

theorem right_inv
    {g : SmoothRiemannianMetric I M}
    {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g}
    {p : M} (B : DiagonalInverseBranch (I := I) g hEnorm p)
    {y : M × M} (hy : y ∈ B.dom) :
    Variation.Smoothness.diagExp (I := I) g hEnorm (B.inv y) = y := by
  have hu : B.inv y ∈ B.hom.source := B.hom.map_target hy
  calc
    Variation.Smoothness.diagExp (I := I) g hEnorm (B.inv y) = B.hom (B.inv y) :=
      (B.hom_eq hu).symm
    _ = y := by simpa only [inv] using B.hom.right_inv hy

theorem left_inv
    {g : SmoothRiemannianMetric I M}
    {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g}
    {p : M} (B : DiagonalInverseBranch (I := I) g hEnorm p)
    {u : TangentBundle I M} (hu : u ∈ B.hom.source) :
    B.inv (Variation.Smoothness.diagExp (I := I) g hEnorm u) = u := by
  calc
    B.inv (Variation.Smoothness.diagExp (I := I) g hEnorm u) = B.inv (B.hom u) :=
      congrArg B.inv (B.hom_eq hu).symm
    _ = u := by simpa only [inv] using B.hom.left_inv hu

theorem inv_eq_of_exp
    {g : SmoothRiemannianMetric I M}
    {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g}
    {p y pt : M} (B : DiagonalInverseBranch (I := I) g hEnorm p)
    {v : TangentSpace I y}
    (hvsrc : (⟨y, v⟩ : TangentBundle I M) ∈ B.hom.source)
    (hexp : Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm y v = pt) :
    B.inv (y, pt) = (⟨y, v⟩ : TangentBundle I M) := by
  have hdiag :
      Variation.Smoothness.diagExp (I := I) g hEnorm (⟨y, v⟩ : TangentBundle I M) = (y, pt) := by
    change (y, Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm y v) = (y, pt)
    rw [hexp]
  rw [← hdiag]
  exact B.left_inv hvsrc

theorem proj_eq
    {g : SmoothRiemannianMetric I M}
    {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g}
    {p : M} (B : DiagonalInverseBranch (I := I) g hEnorm p)
    {y : M × M} (hy : y ∈ B.dom) :
    (B.inv y).proj = y.1 := by
  simpa only [Variation.diagExp_fst] using congrArg Prod.fst (B.right_inv hy)

theorem inv_vector_contMDiffOn_at_fixed_target
    {g : SmoothRiemannianMetric I M}
    {hEnorm : ∀ (x : M) (w : TangentSpace I x),
      ‖w‖₊ = ENNReal.ofReal (Real.sqrt (g.inner x w w))}
    {p pt : M} (B : DiagonalInverseBranch (I := I) g hEnorm p) {S : Set M}
    (hdom : ∀ y ∈ S, (y, pt) ∈ B.dom) :
    ContMDiffOn I I.tangent ∞
      (T% fun y => show TangentSpace I y from (B.inv (y, pt)).snd) S := by
  have hpair : ContMDiffOn I (I.prod I) ∞ (fun y : M ↦ (y, pt)) S :=
    (contMDiff_id.prodMk contMDiff_const).contMDiffOn
  have hinv : ContMDiffOn I I.tangent ∞
      (fun y : M ↦ B.inv (y, pt)) S := by
    have hcomp := B.inv_contMDiffOn.comp hpair hdom
    refine hcomp.congr ?_
    exact fun _ _ => rfl
  refine hinv.congr ?_
  intro y hy
  refine TotalSpace.ext (B.proj_eq (hdom y hy)).symm ?_
  exact heq_of_eq rfl

theorem inv_contMDiffOn_at_fixed_base
    {g : SmoothRiemannianMetric I M}
    {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g}
    {p pt : M} (B : DiagonalInverseBranch (I := I) g hEnorm p) {S : Set M}
    (hdom : ∀ y ∈ S, (pt, y) ∈ B.dom) :
    ContMDiffOn I I.tangent ∞ (fun y : M ↦ B.inv (pt, y)) S := by
  have hpair : ContMDiffOn I (I.prod I) ∞ (fun y : M ↦ (pt, y)) S :=
    (contMDiff_const.prodMk contMDiff_id).contMDiffOn
  have hcomp := B.inv_contMDiffOn.comp hpair hdom
  refine hcomp.congr ?_
  exact fun _ _ => rfl

theorem inv_fiberCoordinates_contMDiffOn_at_fixed_base
    {g : SmoothRiemannianMetric I M}
    {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g}
    {c p : M} (B : DiagonalInverseBranch (I := I) g hEnorm c) {S : Set M}
    (hdom : ∀ z ∈ S, (p, z) ∈ B.dom) :
    ContMDiffOn I 𝓘(Real, E) ∞
      (fun z : M => ((B.inv (p, z)).snd : E)) S := by
  have hinv : ContMDiffOn I I.tangent ∞
      (fun z : M => B.inv (p, z)) S :=
    B.inv_contMDiffOn_at_fixed_base hdom
  have hmaps :
      MapsTo (fun z : M => B.inv (p, z)) S
        (Geodesic.Equation.geodesicChartDomain (I := I) p) := by
    intro z hz
    apply Geodesic.Equation.mem_geodesicChartDomain_of_proj
    rw [B.proj_eq (hdom z hz)]
    exact mem_chart_source H p
  have hcoord : ContMDiffOn I 𝓘(Real, E) ∞
      (fun z : M => TangentBundle.chartFiberCoord (I := I) p (B.inv (p, z))) S :=
    (Geodesic.Equation.chartFiberCoord_contMDiffOn (I := I) p).comp hinv hmaps
  refine hcoord.congr ?_
  intro z hz
  have hproj : (B.inv (p, z)).proj = p := B.proj_eq (hdom z hz)
  have htotal :
      B.inv (p, z) =
        (⟨p, (show TangentSpace I p from (B.inv (p, z)).snd)⟩ :
          TangentBundle I M) := by
    apply TotalSpace.ext hproj
    exact heq_of_eq rfl
  rw [htotal]
  exact (Geodesic.Maximal.chartFiberCoord_mk_self (I := I) p
    (show TangentSpace I p from (B.inv (p, z)).snd)).symm

theorem exp_eq
    {g : SmoothRiemannianMetric I M}
    {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g}
    {p : M} (B : DiagonalInverseBranch (I := I) g hEnorm p)
    {y : M × M} (hy : y ∈ B.dom) :
    Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm y.1 (B.inv y).snd = y.2 := by
  have h :
      Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm (B.inv y).proj (B.inv y).snd = y.2 := by
    have hright := congrArg Prod.snd (B.right_inv hy)
    change
      Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm (B.inv y).proj (B.inv y).snd = y.2 at hright
    exact hright
  rwa [B.proj_eq hy] at h

noncomputable def fixed
    {g : SmoothRiemannianMetric I M}
    {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g}
    {c : M} (B : DiagonalInverseBranch (I := I) g hEnorm c) (p : M) :
    Inverse.Branch.ExponentialInverseBranch (I := I) g hEnorm p := by
  classical
  let e := trivializationAt E (TangentSpace I) p
  have hp : p ∈ e.baseSet := by
    change p ∈ (trivializationAt E (TangentSpace I) p).baseSet
    rw [TangentBundle.trivializationAt_baseSet]
    exact mem_chart_source H p
  have hpair : ContMDiff 𝓘(Real, E) (I.prod 𝓘(Real, E)) ∞
      (fun v : E => (p, v)) :=
    contMDiff_const.prodMk contMDiff_id
  have hmaps : ∀ v : E, (p, v) ∈ e.target := by
    intro v
    rw [Bundle.Trivialization.target_eq]
    exact ⟨hp, Set.mem_univ _⟩
  have hsymm : ContMDiff 𝓘(Real, E) I.tangent ∞
      (fun v : E => e.toOpenPartialHomeomorph.symm (p, v)) := by
    apply contMDiffOn_univ.mp
    exact e.contMDiffOn_symm.comp hpair.contMDiffOn
      (fun v _ => hmaps v)
  have heq : (fun v : E => e.toOpenPartialHomeomorph.symm (p, v)) =
      (fun v : E => (⟨p, v⟩ : TangentBundle I M)) := by
    funext v
    have hsrc : (⟨p, v⟩ : TangentBundle I M) ∈ e.source := by
      rw [e.mem_source]
      exact hp
    have heval :
        e.toOpenPartialHomeomorph (⟨p, v⟩ : TangentBundle I M) = (p, v) := by
      apply Prod.ext
      · rfl
      · exact Geodesic.Maximal.chartFiberCoord_mk_self (I := I) p v
    rw [← heval]
    exact e.left_inv hsrc
  have hfiber : ContMDiff 𝓘(Real, E) I.tangent ∞
      (fun v : E => (⟨p, v⟩ : TangentBundle I M)) := by
    rw [← heq]
    exact hsymm
  let Φ : PartialDiffeomorph 𝓘(Real, E) I E M ∞ :=
    { toFun := fun u : E =>
        Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p
          (show TangentSpace I p from u)
      invFun := fun y : M => ((B.inv (p, y)).snd : E)
      source :=
        {u : E | (⟨p, show TangentSpace I p from u⟩ :
          TangentBundle I M) ∈ B.hom.source}
      target := {y : M | (p, y) ∈ B.dom}
      map_source' := by
        intro u hu
        have hmap := B.hom.map_source hu
        have hEq :
            B.hom
                (⟨p, show TangentSpace I p from u⟩ :
                  TangentBundle I M) =
              (p, Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p
                (show TangentSpace I p from u)) := by
          simpa only [Variation.Smoothness.diagExp] using B.hom_eq hu
        have hpair :
            (p, Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p
              (show TangentSpace I p from u)) ∈ B.hom.target :=
          hEq ▸ hmap
        exact hpair
      map_target' := by
        intro y hy
        have hsrc : B.inv (p, y) ∈ B.hom.source :=
          B.hom.map_target hy
        have htotal :
            B.inv (p, y) =
              (⟨p, show TangentSpace I p from (B.inv (p, y)).snd⟩ :
                TangentBundle I M) := by
          apply TotalSpace.ext (B.proj_eq hy)
          exact heq_of_eq rfl
        change
          (⟨p, show TangentSpace I p from (B.inv (p, y)).snd⟩ :
            TangentBundle I M) ∈ B.hom.source
        rw [← htotal]
        exact hsrc
      left_inv' := by
        intro u hu
        have hleft := B.left_inv hu
        have hdiag :
            Variation.Smoothness.diagExp (I := I) g hEnorm
                (⟨p, show TangentSpace I p from u⟩ : TangentBundle I M) =
              (p, Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p
                (show TangentSpace I p from u)) := by
          rfl
        rw [hdiag] at hleft
        exact congrArg (fun z : TangentBundle I M => (z.snd : E)) hleft
      right_inv' := by
        intro y hy
        exact B.exp_eq hy
      open_source := B.hom.open_source.preimage hfiber.continuous
      open_target :=
        B.hom.open_target.preimage (continuous_const.prodMk continuous_id)
      contMDiffOn_toFun :=
        (Intrinsic.intrinsicFiber_smooth (I := I) g hEnorm p).contMDiffOn
      contMDiffOn_invFun :=
        B.inv_fiberCoordinates_contMDiffOn_at_fixed_base (S := {y : M | (p, y) ∈ B.dom})
          (fun y hy => hy) }
  exact ⟨Φ, fun _ _ => rfl⟩

@[simp] theorem fixed_source
    {g : SmoothRiemannianMetric I M}
    {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g}
    {c p : M} (B : DiagonalInverseBranch (I := I) g hEnorm c) (u : E) :
    u ∈ (B.fixed p).hom.source ↔
      (⟨p, show TangentSpace I p from u⟩ : TangentBundle I M) ∈
        B.hom.source :=
  Iff.rfl

@[simp] theorem fixed_target
    {g : SmoothRiemannianMetric I M}
    {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g}
    {c p : M} (B : DiagonalInverseBranch (I := I) g hEnorm c) (y : M) :
    y ∈ (B.fixed p).dom ↔ (p, y) ∈ B.dom :=
  Iff.rfl

theorem inv_eq_normal_lt
    [T2Space (TangentBundle I M)]
    {g : SmoothRiemannianMetric I M}
    {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g}
    {p y q : M} (B : DiagonalInverseBranch (I := I) g hEnorm p)
    (hy : (y, q) ∈ B.dom)
    (hsmall : Real.sqrt
      (g.inner y (B.inv (y, q)).snd (B.inv (y, q)).snd) <
        expDiffeoRadius (I := I) g hEnorm y) :
    B.inv (y, q) =
      (⟨y, (show TangentSpace I y from
        Comparison.NormalCoordinates.normalChartAt (I := I) g y q)⟩ : TangentBundle I M) := by
  have hsrc := expDiffeo_mem_of_lt (I := I) g hEnorm y hsmall
  have hcompat := expDiffeo_eq_intr (I := I) g hEnorm y hsmall
  have hexp : Comparison.NormalCoordinates.expMapDiffeo (I := I) g y
      (show TangentSpace I y from (B.inv (y, q)).snd) = q :=
    hcompat.trans (B.exp_eq hy)
  have hcoord : (Comparison.NormalCoordinates.normalChartAt (I := I) g y q : E) =
      (B.inv (y, q)).snd := by
    have hleft := (Comparison.NormalCoordinates.expMapDiffeo (I := I) g y).left_inv hsrc
    rw [hexp] at hleft
    exact hleft
  refine TotalSpace.ext (B.proj_eq hy) ?_
  exact heq_of_eq hcoord.symm

theorem center_mem
    {g : SmoothRiemannianMetric I M}
    {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g}
    {p : M} (B : DiagonalInverseBranch (I := I) g hEnorm p) :
    (p, p) ∈ B.dom := by
  let z : TangentBundle I M := ⟨p, (0 : TangentSpace I p)⟩
  have hz : z ∈ B.hom.source := B.zero_mem
  have hmap : B.hom z ∈ B.hom.target := B.hom.map_source hz
  have heq : B.hom z = Variation.Smoothness.diagExp (I := I) g hEnorm z := by
    simpa only using B.hom_eq hz
  have hdiag : Variation.Smoothness.diagExp (I := I) g hEnorm z = (p, p) := by
    apply Prod.ext
    · rfl
    · exact expMapIntrinsic_zero (I := I) g hEnorm p
  rw [heq, hdiag] at hmap
  exact hmap

theorem center_inv
    {g : SmoothRiemannianMetric I M}
    {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g}
    {p : M} (B : DiagonalInverseBranch (I := I) g hEnorm p) :
    B.inv (p, p) =
      (⟨p, (0 : TangentSpace I p)⟩ : TangentBundle I M) := by
  let z : TangentBundle I M := ⟨p, (0 : TangentSpace I p)⟩
  have hz : z ∈ B.hom.source := B.zero_mem
  have hleft := B.left_inv hz
  have hdiag : Variation.Smoothness.diagExp (I := I) g hEnorm z = (p, p) := by
    apply Prod.ext
    · rfl
    · exact expMapIntrinsic_zero (I := I) g hEnorm p
  rw [hdiag] at hleft
  exact hleft

end DiagonalInverseBranch



end DifferentialGeometry.Geometry.Exponential.DiagonalExponential
