module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import DifferentialGeometry.Geometry.Metric.ParameterPullbackFamily
public import DifferentialGeometry.Geometry.Metric.Pullback.Cross
public import DifferentialGeometry.Topology.Manifold.ModelChange.StandardModel
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import DifferentialGeometry.Geometry.Metric.Distance.LocalBall
public import DifferentialGeometry.Geometry.Metric.Family.Continuity
public import DifferentialGeometry.Geometry.Metric.Family.QuadraticBounds
public import DifferentialGeometry.Geometry.Metric.Family.Regularity.Pair
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Geometry.Manifold.VectorBundle.Hom
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.VectorBundle.Constructions

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Metric.Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

theorem MetricFamilySmoothOn.of_pullback
    {D : Analysis.TimeInterval.RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : MetricFamilySmoothOn D g) (h : ℝ → SmoothRiemannianMetric J N)
    (f : N → M) (hf : ContMDiff J I ∞ f)
    (hinner : ∀ t x (v w : TangentSpace J x),
      (h t).inner x v w = (g t).inner (f x) (mfderiv J I f x v) (mfderiv J I f x w)) :
    MetricFamilySmoothOn D h where
  coeff x v w := by
    simp only [hinner]
    exact hg.coeff (f x) _ _
  coeff_cont x v w := by
    simp only [hinner]
    exact hg.coeff_cont (f x) _ _
  metricTensor_cont := by
    apply tensor0SFamilyContinuousOnSet.congr
      (hg.metricTensor_cont.pullback_of_contMDiff _ f (hf.of_le (by norm_num)))
    intro t _ x
    ext slots
    exact (hinner t x (slots 0) (slots 1)).symm
  frameCompSmooth := by
    intro Idx _ frame u hframe i j
    have hmg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
        (D.regular ×ˢ (Set.univ : Set M)) := by
      intro p hp
      exact (hg.metricCLMSmoothAt (D.regular_isOpen.mem_nhds hp.1)).contMDiffWithinAt
    have hmap : ContMDiff (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod I) ∞
        (fun p : ℝ × N => (p.1, f p.2)) :=
      contMDiff_fst.prodMk (hf.comp contMDiff_snd)
    have hmg' := hmg.comp hmap.contMDiffOn (fun p hp => ⟨hp.1, Set.mem_univ _⟩ :
      Set.MapsTo (fun p : ℝ × N => (p.1, f p.2)) (D.regular ×ˢ u) (D.regular ×ˢ Set.univ))
    have hv (k : Idx) : ContMDiffOn (𝓘(ℝ, ℝ).prod J) (J.prod 𝓘(ℝ, F)) ∞
        (fun p : ℝ × N => TotalSpace.mk' F p.2 (frame k p.2)) (D.regular ×ˢ u) :=
      (hframe.contMDiffOn k).comp contMDiffOn_snd (fun p hp => hp.2)
    have hvf (k : Idx) := (hf.contMDiff_tangentMap le_rfl).comp_contMDiffOn (hv k)
    have happ := ContMDiffOn.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (F₃ := ℝ)
      (E₁ := TangentSpace I) (E₂ := TangentSpace I) (E₃ := Bundle.Trivial M ℝ)
      (b := fun p : ℝ × N => f p.2) hmg' (hvf i) (hvf j)
    have hscalar : ContMDiffOn (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × N => (g p.1).inner (f p.2)
          (mfderiv J I f p.2 (frame i p.2)) (mfderiv J I f p.2 (frame j p.2)))
        (D.regular ×ˢ u) := by
      intro p hp
      have hs := happ p hp
      rw [Bundle.contMDiffWithinAt_totalSpace_iff] at hs
      exact hs.2
    apply hscalar.congr
    intro p _
    exact hinner p.1 p.2 _ _

theorem MetricFamilySmoothOn.pullback
    [T2Space M]
    {D : Analysis.TimeInterval.RealTimeInterval}
    (g : ℝ → SmoothRiemannianMetric J N) (hg : MetricFamilySmoothOn (I := J) D g)
    (Φ : M ≃ₘ⟮I, J⟯ N) :
    MetricFamilySmoothOn (I := I) D (fun t => DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (g t) Φ) :=
  hg.of_pullback (fun t => DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (g t) Φ) Φ Φ.contMDiff
    (fun t x v w => DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner (g t) Φ x v w)


section ParameterPullback

variable {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q] [T2Space Q]

private theorem pullbackMetric_comp_conj
    {A : Type*} [TopologicalSpace A] [ChartedSpace E A] [IsManifold 𝓘(ℝ, E) ∞ A] [T2Space A]
    (φ : Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ A) (g : SmoothRiemannianMetric I Q)
    (Φ : Q ≃ₘ⟮I, I⟯ Q) :
    DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g φ.symm)
        ((φ.symm.trans Φ).trans φ) =
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g Φ) φ.symm := by
  have hcancel : (((φ.symm.trans Φ).trans φ).trans φ.symm) = (φ.symm.trans Φ) := by
    ext x
    simp only [Diffeomorph.coe_trans, Function.comp_apply, φ.symm_apply_apply]
  have hL : DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g φ.symm)
        ((φ.symm.trans Φ).trans φ) =
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g (φ.symm.trans Φ) := by
    rw [← DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_pullbackMetric,
      DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_trans (g := g)
        (Φ := (φ.symm.trans Φ).trans φ) (Ψ := φ.symm), hcancel]
  have hR : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g Φ) φ.symm =
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g (φ.symm.trans Φ) := by
    rw [← DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_pullbackMetric (g := g) (Φ := Φ),
      DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_trans (g := g) (Φ := φ.symm) (Ψ := Φ)]
  rw [hL, hR]

theorem MetricFamilySmoothOn.parameterPullback
    (c : DifferentialGeometry.Topology.Manifold.ModelChange.StandardModelCopy I Q E)
    {D : Analysis.TimeInterval.RealTimeInterval} {G : ℝ → SmoothRiemannianMetric I Q}
    (hG : MetricFamilySmoothOn D G)
    {Φ : ℝ → Q ≃ₘ⟮I, I⟯ Q} {T : Set ℝ} (hT : IsOpen T)
    (hΦ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × Q => Φ p.1 p.2) (T ×ˢ univ))
    (D' : Analysis.TimeInterval.RealTimeInterval) (hopen : D'.carrier = D'.regular)
    (hsub : D'.carrier ⊆ T ∩ D.regular) :
    MetricFamilySmoothOn D' (fun t => DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (G t) (Φ t)) := by
  let φ : Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ c.Q := c.equiv
  let G' : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) c.Q :=
    fun t => DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (G t) φ.symm
  have hG' : MetricFamilySmoothOn D G' :=
    MetricFamilySmoothOn.of_pullback (I := I) (M := Q) (J := 𝓘(ℝ, E)) (N := c.Q)
      hG G' (fun x => φ.symm x) φ.symm.contMDiff
      (fun t x v w => DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner (G t) φ.symm x v w)
  let Φ' : ℝ → c.Q ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ c.Q :=
    fun t => (φ.symm.trans (Φ t)).trans φ
  have hΦ'sm : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (fun p : ℝ × c.Q => Φ' p.1 p.2) (T ×ˢ univ) := by
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod I) ∞
        (fun p : ℝ × c.Q => (p.1, φ.symm p.2)) (T ×ˢ univ) :=
      contMDiffOn_fst.prodMk
        (φ.symm.contMDiff.comp_contMDiffOn contMDiffOn_snd)
    have h2 := hΦ.comp h1 (fun p hp => ⟨hp.1, Set.mem_univ _⟩)
    have h3 := φ.contMDiff.comp_contMDiffOn h2
    exact h3.congr (fun p _ => by
      simp only [Φ', Diffeomorph.coe_trans, Function.comp_apply])
  have h' := DifferentialGeometry.Geometry.metricFamilySmoothOn_parameterPullback
    (M := c.Q) hG' hT hΦ'sm D' hopen hsub
  refine MetricFamilySmoothOn.of_pullback (I := 𝓘(ℝ, E)) (M := c.Q) (J := I) (N := Q)
    h' (fun t => DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (G t) (Φ t)) (fun x => φ x) φ.contMDiff ?_
  intro t x v w
  have hinner := congrArg (fun (m : SmoothRiemannianMetric 𝓘(ℝ, E) c.Q) =>
      m.inner (φ x) (mfderiv I 𝓘(ℝ, E) (φ : Q → c.Q) x v)
        (mfderiv I 𝓘(ℝ, E) (φ : Q → c.Q) x w))
    (pullbackMetric_comp_conj φ (G t) (Φ t))
  rw [hinner, DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner]
  have hinv : ∀ v : TangentSpace I x,
      mfderiv 𝓘(ℝ, E) I (φ.symm : c.Q → Q) (φ x)
        (mfderiv I 𝓘(ℝ, E) (φ : Q → c.Q) x v) = v := by
    intro v
    have h1 : MDifferentiableAt I 𝓘(ℝ, E) (φ : Q → c.Q) x :=
      φ.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ, E) I (φ.symm : c.Q → Q) (φ x) :=
      φ.symm.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
    have hid : (fun y => φ.symm (φ y)) = id :=
      funext fun y => φ.symm_apply_apply y
    have hcomp := mfderiv_comp (I := I) (I' := 𝓘(ℝ, E)) (I'' := I)
      (f := (φ : Q → c.Q)) (g := (φ.symm : c.Q → Q)) x h2 h1
    simp only [Function.comp_def] at hcomp
    rw [hid, mfderiv_id] at hcomp
    exact (congrArg
      (fun (L : TangentSpace I x →L[ℝ] TangentSpace I x) => L v) hcomp).symm
  rw [hinv v, hinv w, φ.symm_apply_apply]


end ParameterPullback

end DifferentialGeometry.Geometry.Metric.Family

end

noncomputable section
open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn

variable {E F H H' X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J ∞ Y]

theorem metric_lower_on_compact_of_localPullMetric
    {D : Analysis.TimeInterval.RealTimeInterval} {G : ℝ → SmoothRiemannianMetric I X}
    (hG : MetricFamilySmoothOn (I := I) (M := X) D G)
    (g : ℝ → SmoothRiemannianMetric J Y)
    (f : X → Y) (hf : IsLocalDiffeomorph I J ∞ f) (hinj : Function.Injective f)
    {A B : Set ℝ} (hB : IsCompact B) (hBD : B ⊆ D.carrier) (hAB : A ⊆ B)
    {K : Set Y} (hK : IsCompact K) (hKrange : K ⊆ range f)
    (gRef : SmoothRiemannianMetric J Y)
    (hmetric : ∀ t ∈ A, G t = localPullMetric (g t) f hf) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ A, ∀ y ∈ K, ∀ v : TangentSpace J y,
      c * gRef.inner y v v ≤ (g t).inner y v v := by
  have hemb : _root_.Topology.IsOpenEmbedding f :=
    .of_continuous_injective_isOpenMap hf.contMDiff.continuous hinj hf.isOpenMap
  have hpre : IsCompact (f ⁻¹' K) :=
    hemb.isEmbedding.isInducing.isCompact_preimage' hK hKrange
  obtain ⟨c, hc, hbound⟩ := hG.metric_lower_on_compact_time hB hBD hpre
    (localPullMetric gRef f hf)
  refine ⟨c, hc, ?_⟩
  intro t ht y hy v
  obtain ⟨x, rfl⟩ := hKrange hy
  obtain ⟨w, hw⟩ := (hf.mfderivToContinuousLinearEquiv (by simp) x).surjective v
  have hh := hbound t (hAB ht) x hy w
  rw [hmetric t ht, localPullMetric_inner, localPullMetric_inner] at hh
  change mfderiv I J f x w = v at hw
  simpa only [hw] using hh

end DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn

end

set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn

variable {E F H H' X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J ∞ Y] [T2Space Y]

theorem exists_pos_isCompact_riemannianClosedBallOf_metric_lower_of_localPullMetric
    {D : Analysis.TimeInterval.RealTimeInterval} {G : ℝ → SmoothRiemannianMetric I X}
    (hG : MetricFamilySmoothOn (I := I) (M := X) D G)
    (g : ℝ → SmoothRiemannianMetric J Y)
    (f : X → Y) (hf : IsLocalDiffeomorph I J ∞ f) (hinj : Function.Injective f)
    (p : Y) (hp : p ∈ range f) {A L : Set ℝ} (hL : IsCompact L) (hAL : A ⊆ L)
    (τ : ℝ → ℝ) (hτ : ContinuousOn τ L) (hτD : MapsTo τ L D.carrier)
    (gRef : SmoothRiemannianMetric J Y)
    (hmetric : ∀ u ∈ A, G (τ u) = localPullMetric (g (τ u)) f hf) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧ IsCompact (riemannianClosedBallOf gRef p r) ∧
      riemannianClosedBallOf gRef p r ⊆ range f ∧
      ∀ u ∈ A, ∀ y ∈ riemannianClosedBallOf gRef p r, ∀ v : TangentSpace J y,
        c * gRef.inner y v v ≤ (g (τ u)).inner y v v := by
  obtain ⟨r, hr, hcpt, hball⟩ :=
    Geometry.Metric.exists_pos_isCompact_riemannianClosedBallOf_subset_of_mem_nhds
      gRef p (hf.isOpenMap.isOpen_range.mem_nhds hp)
  have hmet : ∀ t ∈ τ '' A, G t = localPullMetric (g t) f hf := by
    rintro t ⟨u, hu, rfl⟩
    exact hmetric u hu
  obtain ⟨c, hc, hbound⟩ := hG.metric_lower_on_compact_of_localPullMetric g f hf hinj
    (hL.image_of_continuousOn hτ) (by rintro t ⟨u, hu, rfl⟩; exact hτD hu)
    (image_mono hAL) hcpt hball gRef hmet
  exact ⟨r, c, hr, hc, hcpt, hball, fun u hu y hy v => hbound (τ u) ⟨u, hu, rfl⟩ y hy v⟩

end DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn
