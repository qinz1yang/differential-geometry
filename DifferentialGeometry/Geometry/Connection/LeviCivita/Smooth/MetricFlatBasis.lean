import Mathlib.Geometry.Manifold.VectorBundle.Hom
import DifferentialGeometry.Geometry.Connection.LeviCivita.Characterization.Torsion
import DifferentialGeometry.Geometry.Connection.LocalFrameRegularity
import DifferentialGeometry.Geometry.Coordinates.MetricCompatibility.Inverse
import DifferentialGeometry.Geometry.Connection.LeviCivita.Coordinates.LocalFrame

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Connection

attribute [local instance] Fintype.ofFinite Classical.propDecidable

open Bundle
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M]

omit [SigmaCompactSpace M] [T2Space M] in
theorem leviCivitaConnectionOfMetric_isLeviCivita_smoothFile
    (g : SmoothRiemannianMetric I M) :
    IsLeviCivita (I := I) (leviCivitaConnectionOfMetric (I := I) g) g :=
  leviCivitaConnectionOfMetric_isLeviCivita (I := I) g

private def localMetricCoeff
    {ι : Type*}
    (e : Trivialization E (TotalSpace.proj : TotalSpace E (TangentSpace I : M → Type _) → M))
    [MemTrivializationAtlas e] (b : Module.Basis ι Real E) (g : SmoothRiemannianMetric I M)
    (i j : ι) (y : M) : Real :=
  g.inner y (e.localFrame b i y) (e.localFrame b j y)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem localFrame_contMDiffAt
    {ι : Type*}
    (e : Trivialization E (TotalSpace.proj : TotalSpace E (TangentSpace I : M → Type _) → M))
    [MemTrivializationAtlas e] (b : Module.Basis ι Real E)
    {x : M} (hx : x ∈ e.baseSet) (i : ι) :
    ContMDiffAt I (I.prod 𝓘(Real, E)) ∞ (T% (e.localFrame b i)) x :=
  (e.isLocalFrameOn_localFrame_baseSet I ∞ b).contMDiffAt
    e.open_baseSet hx i

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem localMetricCoeff_contMDiffAt
    {ι : Type*}
    (e : Trivialization E (TotalSpace.proj : TotalSpace E (TangentSpace I : M → Type _) → M))
    [MemTrivializationAtlas e] (b : Module.Basis ι Real E)
    (g : SmoothRiemannianMetric I M) {x : M} (hx : x ∈ e.baseSet)
    (i j : ι) :
    ContMDiffAt I 𝓘(Real, Real) ∞
      (fun y : M => localMetricCoeff (I := I) e b g i j y) x := by
  have hg :
      ContMDiffAt I
        (I.prod 𝓘(Real, E →L[Real] E →L[Real] Real)) ∞
        (fun y : M =>
          (⟨y, g.inner y⟩ :
            TotalSpace (E →L[Real] E →L[Real] Real)
              (fun y : M =>
                TangentSpace I y →L[Real] TangentSpace I y →L[Real] Real)))
        x :=
    (g.contMDiff.contMDiffAt (x := x)).of_le (by simp)
  have hi := localFrame_contMDiffAt (I := I) e b hx i
  have hj := localFrame_contMDiffAt (I := I) e b hx j
  have htotal :
      ContMDiffAt I (I.prod 𝓘(Real, Real)) ∞
        (fun y : M =>
          (⟨y, localMetricCoeff (I := I) e b g i j y⟩ :
            TotalSpace Real (Bundle.Trivial M Real))) x := by
    simpa [localMetricCoeff] using
      ContMDiffAt.clm_bundle_apply₂ (F₁ := E) (F₂ := E) hg hi hj
  rw [contMDiffAt_totalSpace] at htotal
  exact htotal.2

private noncomputable def coordCLM {ι : Type*} (b : Module.Basis ι Real E) (i : ι) :
    E →L[Real] Real :=
  LinearMap.toContinuousLinearMap (b.coord i)

private noncomputable def basisBilin {ι : Type*} (b : Module.Basis ι Real E) (i j : ι) :
    E →L[Real] E →L[Real] Real :=
  (coordCLM (E := E) b i).smulRight (coordCLM (E := E) b j)

omit [CompleteSpace E] in
private theorem basisBilin_apply {ι : Type*} (b : Module.Basis ι Real E) (i j : ι)
    (v w : E) :
    basisBilin (E := E) b i j v w = b.coord i v * b.coord j w := by
  simp [basisBilin, coordCLM]

noncomputable def localMetricFlatBasis {ι : Type*} [Fintype ι]
    (e : Trivialization E (TotalSpace.proj : TotalSpace E (TangentSpace I : M → Type _) → M))
    [MemTrivializationAtlas e] (b : Module.Basis ι Real E)
    (g : SmoothRiemannianMetric I M) (y : M) :
    E →L[Real] E →L[Real] Real :=
  ∑ i : ι, ∑ j : ι,
    localMetricCoeff (I := I) e b g i j y • basisBilin (E := E) b i j

omit [SigmaCompactSpace M] [T2Space M] in
omit [CompleteSpace E] in
private theorem localMetricFlatBasis_apply {ι : Type*} [Fintype ι]
    (e : Trivialization E (TotalSpace.proj : TotalSpace E (TangentSpace I : M → Type _) → M))
    [MemTrivializationAtlas e] (b : Module.Basis ι Real E)
    (g : SmoothRiemannianMetric I M) (y : M) (v w : E) :
    localMetricFlatBasis (I := I) e b g y v w =
      ∑ i : ι, ∑ j : ι,
        localMetricCoeff (I := I) e b g i j y * b.coord i v * b.coord j w := by
  simp [localMetricFlatBasis, basisBilin_apply, mul_assoc]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem localFrame_sum_coord_smul
    {ι : Type*} [Fintype ι]
    (e : Trivialization E (TotalSpace.proj : TotalSpace E (TangentSpace I : M → Type _) → M))
    [MemTrivializationAtlas e] (b : Module.Basis ι Real E)
    {x : M} (hx : x ∈ e.baseSet) (v : E) :
    (∑ i : ι, b.coord i v • e.localFrame b i x) = e.symmL Real x v := by
  calc
    (∑ i : ι, b.coord i v • e.localFrame b i x)
        = ∑ i : ι, b.coord i v • e.symmL Real x (b i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [e.localFrame_apply_of_mem_baseSet (b := b) hx]
          exact congrArg ((b.coord i v) • ·) (e.symmL_apply hx (b i)).symm
    _ = e.symmL Real x (∑ i : ι, b.coord i v • b i) := by
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro i _
          simp [map_smul]
    _ = e.symmL Real x v := by
          have hsum : (∑ i : ι, b.coord i v • b i) = v := by
            simp [b.sum_repr v]
          rw [hsum]

omit [SigmaCompactSpace M] [T2Space M] in
omit [CompleteSpace E] in
theorem localMetricFlatBasis_eq_inner {ι : Type*} [Fintype ι]
    (e : Trivialization E (TotalSpace.proj : TotalSpace E (TangentSpace I : M → Type _) → M))
    [MemTrivializationAtlas e] (b : Module.Basis ι Real E)
    (g : SmoothRiemannianMetric I M) {x : M} (hx : x ∈ e.baseSet) (v w : E) :
    localMetricFlatBasis (I := I) e b g x v w =
      g.inner x (e.symmL Real x v) (e.symmL Real x w) := by
  have hv := localFrame_sum_coord_smul (I := I) e b hx v
  have hw := localFrame_sum_coord_smul (I := I) e b hx w
  calc
    localMetricFlatBasis (I := I) e b g x v w
        = g.inner x
            (∑ i : ι, b.coord i v • e.localFrame b i x)
            (∑ j : ι, b.coord j w • e.localFrame b j x) := by
          suffices h :
              ∑ i, ∑ j, (b.repr v) i *
                  ((b.repr w) j * ((g.inner x) (e.localFrame b i x)) (e.localFrame b j x)) =
                ∑ i, ∑ j, (b.repr v) j *
                  ((b.repr w) i * ((g.inner x) (e.localFrame b j x)) (e.localFrame b i x)) by
            simpa [localMetricFlatBasis_apply, localMetricCoeff, map_sum, map_smul,
              smul_eq_mul, Finset.mul_sum, mul_left_comm, mul_comm] using h
          conv_rhs => rw [Finset.sum_comm]
    _ = g.inner x (e.symmL Real x v) (e.symmL Real x w) := by
          rw [hv, hw]

omit [SigmaCompactSpace M] [T2Space M] in
omit [CompleteSpace E] in
theorem localMetricFlatBasis_isInvertible {ι : Type*} [Fintype ι]
    (e : Trivialization E (TotalSpace.proj : TotalSpace E (TangentSpace I : M → Type _) → M))
    [MemTrivializationAtlas e] (b : Module.Basis ι Real E)
    (g : SmoothRiemannianMetric I M) {x : M} (hx : x ∈ e.baseSet) :
    (localMetricFlatBasis (I := I) e b g x).IsInvertible := by
  have : CompleteSpace (E →L[Real] Real) := inferInstance
  let A : E →ₗ[Real] (E →L[Real] Real) :=
    (localMetricFlatBasis (I := I) e b g x).toLinearMap
  have hker : LinearMap.ker A = ⊥ := by
    ext v
    constructor
    · intro hv
      change A v = 0 at hv
      have hself :
          localMetricFlatBasis (I := I) e b g x v v = 0 := by
        exact congrArg (fun L : E →L[Real] Real => L v) hv
      have hinner :
          g.inner x (e.symmL Real x v) (e.symmL Real x v) = 0 := by
        simpa [localMetricFlatBasis_eq_inner (I := I) e b g hx v v] using hself
      by_contra hvne
      have hsymm_ne : e.symmL Real x v ≠ 0 := by
        intro hzero
        have hmap := congrArg (e.continuousLinearMapAt Real x) hzero
        have hcancel :
            e.continuousLinearMapAt Real x (e.symmL Real x v) = v :=
          e.continuousLinearMapAt_symmL (R := Real) hx v
        rw [hcancel] at hmap
        exact hvne (by simpa using hmap)
      exact False.elim ((ne_of_gt (g.pos x (e.symmL Real x v) hsymm_ne)) hinner)
    · intro hv
      have hv0 : v = 0 := by simpa using hv
      simp [A, hv0]
  have hdim :
      Module.finrank Real E = Module.finrank Real (E →L[Real] Real) := by
    calc
      Module.finrank Real E = Module.finrank Real (Module.Dual Real E) :=
        Subspace.dual_finrank_eq.symm
      _ = Module.finrank Real (E →L[Real] Real) :=
        (LinearMap.toContinuousLinearMap :
          (E →ₗ[Real] Real) ≃ₗ[Real] (E →L[Real] Real)).finrank_eq
  let Aequiv : E ≃ₗ[Real] (E →L[Real] Real) :=
    A.linearEquivOfInjective (LinearMap.ker_eq_bot.mp hker) hdim
  let Acle : E ≃L[Real] (E →L[Real] Real) :=
    Aequiv.toContinuousLinearEquiv
  have hA : (Acle : E →L[Real] E →L[Real] Real) =
      localMetricFlatBasis (I := I) e b g x := by
    ext v w
    change Aequiv v w = localMetricFlatBasis (I := I) e b g x v w
    rw [LinearMap.linearEquivOfInjective_apply]
    rfl
  rw [← hA]
  exact ContinuousLinearMap.isInvertible_equiv

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem localMetricFlatBasis_contMDiffAt {ι : Type*} [Fintype ι]
    (e : Trivialization E (TotalSpace.proj : TotalSpace E (TangentSpace I : M → Type _) → M))
    [MemTrivializationAtlas e] (b : Module.Basis ι Real E)
    (g : SmoothRiemannianMetric I M) {x : M} (hx : x ∈ e.baseSet) :
    ContMDiffAt I 𝓘(Real, E →L[Real] E →L[Real] Real) ∞
      (fun y => localMetricFlatBasis (I := I) e b g y) x := by
  unfold localMetricFlatBasis
  refine ContMDiffAt.sum fun i _ => ContMDiffAt.sum fun j _ => ?_
  exact (localMetricCoeff_contMDiffAt (I := I) e b g hx i j).smul contMDiffAt_const

private noncomputable def localInvMetricCoeff {ι : Type*} [Fintype ι]
    (e : Trivialization E (TotalSpace.proj : TotalSpace E (TangentSpace I : M → Type _) → M))
    [MemTrivializationAtlas e] (b : Module.Basis ι Real E)
    (g : SmoothRiemannianMetric I M) (k l : ι) (y : M) : Real :=
  b.coord k
    ((ContinuousLinearMap.inverse (localMetricFlatBasis (I := I) e b g y))
      (coordCLM (E := E) b l))

omit [CompleteSpace E] in
omit [SigmaCompactSpace M] [T2Space M] in
private theorem localInvMetricCoeff_contMDiffAt_of_isInvertible {ι : Type*} [Fintype ι]
    (e : Trivialization E (TotalSpace.proj : TotalSpace E (TangentSpace I : M → Type _) → M))
    [MemTrivializationAtlas e] (b : Module.Basis ι Real E)
    (g : SmoothRiemannianMetric I M) {x : M} (hx : x ∈ e.baseSet)
    (hInv : (localMetricFlatBasis (I := I) e b g x).IsInvertible) (k l : ι) :
    ContMDiffAt I 𝓘(Real, Real) ∞
      (fun y : M => localInvMetricCoeff (I := I) e b g k l y) x := by
  have : CompleteSpace E := FiniteDimensional.complete Real E
  let εl : E →L[Real] Real := coordCLM (E := E) b l
  let εk : E →L[Real] Real := coordCLM (E := E) b k
  have hflat :=
    localMetricFlatBasis_contMDiffAt (I := I) e b g hx
  have hinv :
      ContMDiffAt I 𝓘(Real, (E →L[Real] Real) →L[Real] E) ∞
        (fun y : M =>
          ContinuousLinearMap.inverse (localMetricFlatBasis (I := I) e b g y)) x := by
    simpa [Function.comp_def] using
      (hInv.contDiffAt_map_inverse (n := ∞)).contMDiffAt.comp x hflat
  have happ :
      ContMDiffAt I 𝓘(Real, E) ∞
        (fun y : M =>
          ContinuousLinearMap.inverse (localMetricFlatBasis (I := I) e b g y) εl) x := by
    simpa [εl] using hinv.clm_apply contMDiffAt_const
  simpa [localInvMetricCoeff, εk, εl, coordCLM] using
    (contMDiffAt_const (c := εk)).clm_apply happ

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem localInvMetricCoeff_contMDiffAt {ι : Type*} [Fintype ι]
    (e : Trivialization E (TotalSpace.proj : TotalSpace E (TangentSpace I : M → Type _) → M))
    [MemTrivializationAtlas e] (b : Module.Basis ι Real E)
    (g : SmoothRiemannianMetric I M) {x : M} (hx : x ∈ e.baseSet) (k l : ι) :
    ContMDiffAt I 𝓘(Real, Real) ∞
      (fun y : M => localInvMetricCoeff (I := I) e b g k l y) x :=
  localInvMetricCoeff_contMDiffAt_of_isInvertible (I := I) e b g hx
    (localMetricFlatBasis_isInvertible (I := I) e b g hx) k l

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem coordGInvMdiff
    (g : SmoothRiemannianMetric I M) (x₀ : M) {x : M}
    (hx : x ∈ coordinateFrameSet (I := I) x₀)
    (k l : CoordinateIdx (𝕜 := Real) E) :
    MDifferentiableAt I 𝓘(Real, Real)
      (fun y : M =>
        inverseMetricFlatModelInChartComponent (I := I) g x₀ k l
          (extChartAt I x₀ y)) x := by
  let e := coordinateTrivializationAt (I := I) x₀
  let b := Module.finBasis Real E
  have hxE : x ∈ e.baseSet := by
    simpa [e, coordinateFrameSet, coordinateTrivializationAt] using hx
  have hlocal :
      MDifferentiableAt I 𝓘(Real, Real)
        (fun y : M => localInvMetricCoeff (I := I) e b g k l y) x :=
    (localInvMetricCoeff_contMDiffAt (I := I) e b g hxE k l).mdifferentiableAt
      (by simp)
  have heq :
      (fun y : M =>
        inverseMetricFlatModelInChartComponent (I := I) g x₀ k l
          (extChartAt I x₀ y))
        =ᶠ[nhds x]
      fun y : M => localInvMetricCoeff (I := I) e b g k l y := by
    filter_upwards [e.open_baseSet.mem_nhds hxE] with y hy
    have hyCoord : y ∈ coordinateFrameSet (I := I) x₀ := by
      simpa [e, coordinateFrameSet, coordinateTrivializationAt] using hy
    have hflat :
        metricFlatModelInChart (I := I) g x₀ (extChartAt I x₀ y) =
          localMetricFlatBasis (I := I) e b g y := by
      ext v w
      rw [flatChart_apply (I := I) g x₀ hyCoord v w]
      rw [localMetricFlatBasis_eq_inner (I := I) e b g hy v w]
    unfold inverseMetricFlatModelInChartComponent localInvMetricCoeff
    rw [hflat]
    simp [e, b, coordCLM]
  exact hlocal.congr_of_eventuallyEq heq

omit [SigmaCompactSpace M] [T2Space M] in
theorem lc_christoffel_contMDiffAt {ι : Type*} [Finite ι]
    (e : Trivialization E (TotalSpace.proj : TotalSpace E (TangentSpace I : M → Type _) → M))
    [MemTrivializationAtlas e] (b : Module.Basis ι Real E)
    (g : SmoothRiemannianMetric I M) {x : M} (hx : x ∈ e.baseSet)
    (i j k : ι) :
    ContMDiffAt I 𝓘(Real, Real) ∞
      (fun y : M =>
        e.localFrameCoeff I b k y
          ((leviCivitaConnectionOfMetric (I := I) g (e.localFrame b j) y)
            (e.localFrame b i y))) x :=
  (leviCivitaConnectionOfMetric_christoffel_contMDiffOn (I := I) e b g e.baseSet
    (subset_refl _) i j k).contMDiffAt (e.open_baseSet.mem_nhds hx)

end DifferentialGeometry.Geometry.Connection
