module

public import Mathlib.Analysis.Calculus.MeanValue
public import DifferentialGeometry.Analysis.Parabolic.HarmonicMapHeatFlow.StateMass
public import DifferentialGeometry.Analysis.Calculus.ParametricLipschitz
public import DifferentialGeometry.Analysis.Integration.Measure.Parametric.LipschitzIntegral

@[expose] public section

open DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Filter Manifold MeasureTheory Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold ENNReal NNReal Topology ContDiff

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  [SigmaCompactSpace M] [BoundarylessManifold I M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M

private local instance : BorelSpace M := ⟨rfl⟩

private noncomputable def harmonicMapFlowCBasis (ι : Type*) [Fintype ι] :
    Module.Basis ι ℝ (EuclideanSpace ℝ ι) :=
  (EuclideanSpace.basisFun ι ℝ).toBasis

private noncomputable def harmonicMapFlowCoord (ι : Type*) [Fintype ι] (i : ι) :
    EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  ((harmonicMapFlowCBasis ι).coord i).toContinuousLinearMap

@[simp] private theorem harmonicMapFlowCoord_apply
    (ι : Type*) [Fintype ι] (i : ι) (v : EuclideanSpace ℝ ι) :
    harmonicMapFlowCoord ι i v = (harmonicMapFlowCBasis ι).coord i v := rfl

private noncomputable def harmonicMapFlowMUnit
    (ι : Type*) [Fintype ι] (i j : ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  (harmonicMapFlowCoord ι i).smulRight (harmonicMapFlowCoord ι j)

@[simp] private theorem harmonicMapFlowMUnit_apply
    (ι : Type*) [Fintype ι] (i j : ι) (v w : EuclideanSpace ℝ ι) :
    harmonicMapFlowMUnit ι i j v w =
      (harmonicMapFlowCBasis ι).coord i v * (harmonicMapFlowCBasis ι).coord j w := by
  simp [harmonicMapFlowMUnit, ContinuousLinearMap.smulRight_apply, smul_eq_mul]

private theorem harmonicMapFlowBilinExpand
    (ι : Type*) [Fintype ι]
    (B : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ)
    (v w : EuclideanSpace ℝ ι) :
    B v w = ∑ i, ∑ j,
      (harmonicMapFlowCBasis ι).coord i v * (harmonicMapFlowCBasis ι).coord j w *
        B (harmonicMapFlowCBasis ι i) (harmonicMapFlowCBasis ι j) := by
  let b := harmonicMapFlowCBasis ι
  have hcoord : ∀ (u : EuclideanSpace ℝ ι) (i : ι),
      b.coord i u = b.repr u i :=
    fun u i ↦ Module.Basis.coord_apply b i u
  have hv : B v = ∑ i, b.repr v i • B (b i) := by
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [map_smul]
  have hw : ∀ i, B (b i) w = ∑ j, b.repr w j • B (b i) (b j) := by
    intro i
    conv_lhs => rw [← b.sum_repr w]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    rw [map_smul]
  calc
    B v w = (∑ i, b.repr v i • B (b i)) w := by rw [hv]
    _ = ∑ i, b.repr v i • B (b i) w := by
      rw [sum_apply]
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      rw [smul_apply]
    _ = ∑ i, b.repr v i • ∑ j, b.repr w j • B (b i) (b j) := by
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      rw [hw i]
    _ = ∑ i, ∑ j,
        b.coord i v * b.coord j w * B (b i) (b j) := by
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl (fun j _ ↦ ?_)
      rw [smul_eq_mul, smul_eq_mul, hcoord, hcoord]
      ring

private theorem harmonicMapFlowBilin_eq_sum
    (ι : Type*) [Fintype ι]
    (B : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) :
    B = ∑ i, ∑ j, B (harmonicMapFlowCBasis ι i) (harmonicMapFlowCBasis ι j) • harmonicMapFlowMUnit ι i j := by
  ext v w
  rw [harmonicMapFlowBilinExpand ι B v w]
  simp only [sum_apply, smul_apply,
    harmonicMapFlowMUnit_apply, smul_eq_mul]
  refine Finset.sum_congr rfl (fun i _ ↦
    Finset.sum_congr rfl (fun j _ ↦ ?_))
  ring

omit [BoundarylessManifold I M] [ConnectedSpace M] in
private theorem harmonicMapFlowSpectralMassPointwise_mfderiv_apply
    (q : SmoothRiemannianMetric I M)
    (S : Finset (TensorEigenIdx (I := I) (M := M) q 0 1))
    (u v w : EuclideanSpace ℝ {i // i ∈ S}) (x : M) :
    harmonicMapFlowSpectralMassPointwise (I := I) (M := M) q S u x v w =
      q.inner (harmonicMapFlowSpectralMap (I := I) (M := M) q S x u)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ {i // i ∈ S}) I
          (harmonicMapFlowSpectralMap (I := I) (M := M) q S x) u
          ((tangentSpaceModelContinuousLinearEquiv
            (I := 𝓘(ℝ, EuclideanSpace ℝ {i // i ∈ S}))
            u).symm.toContinuousLinearMap v))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ {i // i ∈ S}) I
          (harmonicMapFlowSpectralMap (I := I) (M := M) q S x) u
          ((tangentSpaceModelContinuousLinearEquiv
            (I := 𝓘(ℝ, EuclideanSpace ℝ {i // i ∈ S}))
            u).symm.toContinuousLinearMap w)) := by
  simp only [harmonicMapFlowSpectralMassPointwise_apply, harmonicMapFlowSpectralVariation_def,
    ContinuousLinearMap.comp_apply]

omit [BoundarylessManifold I M]
  [ConnectedSpace M] in
theorem harmonicMapFlowSpectralMassPointwise_contMDiff
    (q : SmoothRiemannianMetric I M)
    (S : Finset (TensorEigenIdx (I := I) (M := M) q 0 1)) :
    ∃ R : ℝ, 0 < R ∧
      ContMDiffOn (𝓘(ℝ, EuclideanSpace ℝ {i // i ∈ S}).prod I)
        𝓘(ℝ, EuclideanSpace ℝ {i // i ∈ S} →L[ℝ]
          EuclideanSpace ℝ {i // i ∈ S} →L[ℝ] ℝ)
        (1 : ℕ∞)
        (fun p : EuclideanSpace ℝ {i // i ∈ S} × M ↦
          harmonicMapFlowSpectralMassPointwise (I := I) (M := M) q S p.1 p.2)
        (Metric.ball 0 R ×ˢ (Set.univ : Set M)) := by
  classical
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let P := 𝓘(ℝ, EuclideanSpace ℝ {i // i ∈ S}).prod I
  let b : {i // i ∈ S} → EuclideanSpace ℝ {i // i ∈ S} :=
    fun i ↦ harmonicMapFlowCBasis {i // i ∈ S} i
  let dir : Option {i // i ∈ S} → EuclideanSpace ℝ {i // i ∈ S}
    | none => 0
    | some i => b i
  have hdir := fun a : Option {i // i ∈ S} ↦
    harmonicMapFlowSpectralCoefficient_contMDiff (I := I) (M := M) q S (dir a)
  let rad := fun a : Option {i // i ∈ S} ↦ (hdir a).choose
  have hrad : ∀ a : Option {i // i ∈ S}, 0 < rad a :=
    fun a ↦ (hdir a).choose_spec.1
  have hsec := fun a : Option {i // i ∈ S} ↦ (hdir a).choose_spec.2
  let R : ℝ := (Finset.univ : Finset (Option {i // i ∈ S})).inf'
    Finset.univ_nonempty rad
  have hR : 0 < R := by
    dsimp only [R]
    rw [Finset.lt_inf'_iff]
    intro a _
    exact hrad a
  have hRle : ∀ a : Option {i // i ∈ S}, R ≤ rad a := by
    intro a
    dsimp only [R]
    exact Finset.inf'_le (s := Finset.univ) (f := rad) (Finset.mem_univ a)
  let D : Set (EuclideanSpace ℝ {i // i ∈ S} × M) :=
    Metric.ball 0 R ×ˢ (Set.univ : Set M)
  have hsecR := fun a : Option {i // i ∈ S} ↦
    (hsec a).mono (Set.prod_mono
      (_root_.Metric.ball_subset_ball (hRle a)) (Set.Subset.rfl))
  have hmap : ContMDiffOn P I (2 : ℕ∞)
      (fun p : EuclideanSpace ℝ {i // i ∈ S} × M ↦
        harmonicMapFlowSpectralMap (I := I) (M := M) q S p.2 p.1) D := by
    intro p hp
    have hat := hsecR none p hp
    rw [Bundle.contMDiffWithinAt_totalSpace] at hat
    exact hat.1
  have hmetric : ContMDiffOn P
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) (1 : ℕ∞)
      (fun p : EuclideanSpace ℝ {i // i ∈ S} × M ↦
        TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun y : M ↦
            TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
          (harmonicMapFlowSpectralMap (I := I) (M := M) q S p.2 p.1)
          (q.inner (harmonicMapFlowSpectralMap (I := I) (M := M) q S p.2 p.1))) D := by
    exact (q.contMDiff.of_le (by simp)).comp_contMDiffOn
      (hmap.of_le (by decide))
  have hcoeff : ∀ i j : {i // i ∈ S}, ContMDiffOn P 𝓘(ℝ) (1 : ℕ∞)
      (fun p : EuclideanSpace ℝ {i // i ∈ S} × M ↦
        harmonicMapFlowSpectralMassPointwise (I := I) (M := M) q S p.1 p.2 (b i) (b j)) D := by
    intro i j
    have happ := ContMDiffOn.clm_bundle_apply₂
      (F₁ := E) (F₂ := E) (F₃ := ℝ)
      (E₁ := fun y : M ↦ TangentSpace I y)
      (E₂ := fun y : M ↦ TangentSpace I y)
      (E₃ := fun _ : M ↦ ℝ)
      (b := fun p : EuclideanSpace ℝ {i // i ∈ S} × M ↦
        harmonicMapFlowSpectralMap (I := I) (M := M) q S p.2 p.1) hmetric
      ((hsecR (some i)).of_le (by decide))
      ((hsecR (some j)).of_le (by decide))
    intro p hp
    have hat := happ p hp
    rw [Bundle.contMDiffWithinAt_totalSpace] at hat
    have hraw := hat.2
    simp only [Bundle.Trivial.fiberBundle_trivializationAt',
      Bundle.Trivial.trivialization_apply] at hraw
    apply hraw.congr
    · intro y hy
      exact
        harmonicMapFlowSpectralMassPointwise_mfderiv_apply (I := I) (M := M)
          q S y.1 (b i) (b j) y.2
    · exact
        harmonicMapFlowSpectralMassPointwise_mfderiv_apply (I := I) (M := M)
          q S p.1 (b i) (b j) p.2
  have hsum : ContMDiffOn P
      𝓘(ℝ, EuclideanSpace ℝ {i // i ∈ S} →L[ℝ]
        EuclideanSpace ℝ {i // i ∈ S} →L[ℝ] ℝ) (1 : ℕ∞)
      (fun p : EuclideanSpace ℝ {i // i ∈ S} × M ↦ ∑ i, ∑ j,
        harmonicMapFlowSpectralMassPointwise (I := I) (M := M) q S p.1 p.2 (b i) (b j) •
          harmonicMapFlowMUnit {i // i ∈ S} i j) D := by
    refine contMDiffOn_finsetSum (fun i _ ↦ ?_)
    refine contMDiffOn_finsetSum (fun j _ ↦ ?_)
    exact (hcoeff i j).smul contMDiffOn_const
  refine ⟨R, hR, ?_⟩
  exact hsum.congr (by
    intro p hp
    exact (harmonicMapFlowBilin_eq_sum {i // i ∈ S}
        (harmonicMapFlowSpectralMassPointwise (I := I) (M := M) q S p.1 p.2)))

omit [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
  [ConnectedSpace M] in
private theorem continuous_slice_of_continuousOn_prod
    {V W : Type*} [TopologicalSpace V] [TopologicalSpace W]
    (F : V → M → W) {s : Set V}
    (hF : ContinuousOn (fun p : V × M ↦ F p.1 p.2)
      (s ×ˢ (Set.univ : Set M)))
    {u : V} (hu : u ∈ s) :
    Continuous (F u) := by
  rw [← continuousOn_univ]
  exact hF.comp (continuousOn_const.prodMk continuousOn_id)
    (fun x _ ↦ ⟨hu, Set.mem_univ x⟩)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  [SigmaCompactSpace M] [BoundarylessManifold I M] [ConnectedSpace M] in
private theorem mdifferentiable_coeff_slice
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : V → M → M) {R : ℝ}
    (hF : ContMDiffOn (𝓘(ℝ, V).prod I) I (1 : ℕ∞)
      (fun p : V × M ↦ F p.1 p.2)
      (Metric.ball 0 R ×ˢ (Set.univ : Set M)))
    {u : V} (hu : u ∈ Metric.ball 0 R) (x : M) :
    MDifferentiableAt 𝓘(ℝ, V) I (fun z : V ↦ F z x) u := by
  have hp : (u, x) ∈
      Metric.ball (0 : V) R ×ˢ (Set.univ : Set M) :=
    ⟨hu, Set.mem_univ _⟩
  have hopen : IsOpen
      (Metric.ball (0 : V) R ×ˢ (Set.univ : Set M)) :=
    Metric.isOpen_ball.prod isOpen_univ
  have hjoint := (hF (u, x) hp).contMDiffAt (hopen.mem_nhds hp)
  have hincl : ContMDiffAt 𝓘(ℝ, V) (𝓘(ℝ, V).prod I) (1 : ℕ∞)
      (fun z : V ↦ (z, x)) u :=
    contMDiffAt_id.prodMk contMDiffAt_const
  exact (hjoint.comp u hincl).mdifferentiableAt (by norm_num)

omit [BoundarylessManifold I M]
  [ConnectedSpace M] in
theorem harmonicMapFlowSpectralMassPointwise_continuous
    (q : SmoothRiemannianMetric I M)
    (S : Finset (TensorEigenIdx (I := I) (M := M) q 0 1)) :
    ∃ R : ℝ, 0 < R ∧
      ∀ u : EuclideanSpace ℝ {i // i ∈ S}, u ∈ Metric.ball 0 R →
        Continuous
          (fun x : M ↦ harmonicMapFlowSpectralMassPointwise (I := I) (M := M) q S u x) := by
  obtain ⟨R, hR, hmass⟩ :=
    harmonicMapFlowSpectralMassPointwise_contMDiff (I := I) (M := M) q S
  refine ⟨R, hR, ?_⟩
  intro u hu
  exact continuous_slice_of_continuousOn_prod
    (fun z x ↦ harmonicMapFlowSpectralMassPointwise (I := I) (M := M) q S z x)
    hmass.continuousOn hu

omit [BoundarylessManifold I M]
  [ConnectedSpace M] in
theorem harmonicMapFlowSpectralMassPointwise_lipschitzOn
    (q : SmoothRiemannianMetric I M)
    (S : Finset (TensorEigenIdx (I := I) (M := M) q 0 1)) :
    ∃ R : ℝ, 0 < R ∧ ∃ L : ℝ≥0, ∀ x : M,
      LipschitzOnWith L
        (fun u : EuclideanSpace ℝ {i // i ∈ S} ↦
          harmonicMapFlowSpectralMassPointwise (I := I) (M := M) q S u x)
        (Metric.closedBall 0 R) := by
  obtain ⟨R, hR, hmass⟩ := harmonicMapFlowSpectralMassPointwise_contMDiff (I := I) (M := M) q S
  obtain ⟨r, hr, L, hlip, _⟩ :=
    DifferentialGeometry.Analysis.Calculus.exists_forall_lipschitzOn_closedBall_of_contMDiffOn
      (I := I) (M := M)
      (fun u x ↦ harmonicMapFlowSpectralMassPointwise (I := I) (M := M) q S u x) hR hmass
  exact ⟨r, hr, L, hlip⟩

omit [BoundarylessManifold I M] [ConnectedSpace M] in
theorem harmonicMapFlowSpectralMassOperator_lipschitzOn
    (q h : SmoothRiemannianMetric I M)
    (S : Finset (TensorEigenIdx (I := I) (M := M) q 0 1)) :
    ∃ R : ℝ, 0 < R ∧ ∃ L : ℝ≥0,
      LipschitzOnWith L
        (harmonicMapFlowSpectralMassOperator (I := I) (M := M) q h S)
        (Metric.closedBall 0 R) := by
  let : NormedAddCommGroup
      (EuclideanSpace ℝ {i // i ∈ S} →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ
      (EuclideanSpace ℝ {i // i ∈ S} →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup
      (EuclideanSpace ℝ {i // i ∈ S} →L[ℝ]
        EuclideanSpace ℝ {i // i ∈ S} →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ
      (EuclideanSpace ℝ {i // i ∈ S} →L[ℝ]
        EuclideanSpace ℝ {i // i ∈ S} →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedSpace
  let μ := riemannianVolumeMeasure (I := I) (M := M) h
  have : IsFiniteMeasure μ :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := I) (M := M) h
  obtain ⟨R, hR, hmass⟩ := harmonicMapFlowSpectralMassPointwise_contMDiff (I := I) (M := M) q S
  obtain ⟨r, hr, Lp, hpLip, hpCont⟩ :=
    DifferentialGeometry.Analysis.Calculus.exists_forall_lipschitzOn_closedBall_of_contMDiffOn
      (I := I) (M := M)
      (fun u x ↦ harmonicMapFlowSpectralMassPointwise (I := I) (M := M) q S u x) hR hmass
  let vol : ℝ≥0 := ⟨μ.real Set.univ, measureReal_nonneg⟩
  refine ⟨r, hr, Lp * vol, ?_⟩
  apply DifferentialGeometry.Integral.Measure.lipschitzOn_integral_of_forall_lipschitzOn
    μ hpLip
  intro v hv
  exact integrableOn_univ.mp
    ((continuous_slice_of_continuousOn_prod
      (fun z x ↦ harmonicMapFlowSpectralMassPointwise (I := I) (M := M) q S z x)
      hpCont hv).continuousOn.integrableOn_compact isCompact_univ)

omit [BoundarylessManifold I M]
  [ConnectedSpace M] in
theorem harmonicMapFlowMassFamily_lipschitzOn
    (q : SmoothRiemannianMetric I M)
    (S : Finset (TensorEigenIdx (I := I) (M := M) q 0 1))
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} (B : ℝ≥0)
    (hvol : ∀ t ∈ K,
      (riemannianVolumeMeasure (I := I) (M := M) (g t)).real Set.univ ≤ B) :
    ∃ R : ℝ, 0 < R ∧ ∃ L : ℝ≥0, ∀ t ∈ K,
      LipschitzOnWith L
        (harmonicMapFlowSpectralMassOperator (I := I) (M := M) q (g t) S)
        (Metric.closedBall 0 R) := by
  obtain ⟨R, hR, hmass⟩ := harmonicMapFlowSpectralMassPointwise_contMDiff (I := I) (M := M) q S
  obtain ⟨r, hr, Lp, hpLip, hpCont⟩ :=
    DifferentialGeometry.Analysis.Calculus.exists_forall_lipschitzOn_closedBall_of_contMDiffOn
      (I := I) (M := M)
      (fun u x ↦ harmonicMapFlowSpectralMassPointwise (I := I) (M := M) q S u x) hR hmass
  let L : ℝ≥0 := Lp * B
  refine ⟨r, hr, L, ?_⟩
  intro t ht
  let : NormedAddCommGroup
      (EuclideanSpace ℝ {i // i ∈ S} →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ
      (EuclideanSpace ℝ {i // i ∈ S} →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup
      (EuclideanSpace ℝ {i // i ∈ S} →L[ℝ]
        EuclideanSpace ℝ {i // i ∈ S} →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ
      (EuclideanSpace ℝ {i // i ∈ S} →L[ℝ]
        EuclideanSpace ℝ {i // i ∈ S} →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedSpace
  let μ := riemannianVolumeMeasure (I := I) (M := M) (g t)
  have : IsFiniteMeasure μ :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := I) (M := M) (g t)
  let vol : ℝ≥0 := ⟨μ.real Set.univ, measureReal_nonneg⟩
  have hlip : LipschitzOnWith (Lp * vol)
      (harmonicMapFlowSpectralMassOperator (I := I) (M := M) q (g t) S)
      (Metric.closedBall 0 r) := by
    apply DifferentialGeometry.Integral.Measure.lipschitzOn_integral_of_forall_lipschitzOn
      μ hpLip
    intro v hv
    exact integrableOn_univ.mp
      ((continuous_slice_of_continuousOn_prod
        (fun z x ↦ harmonicMapFlowSpectralMassPointwise (I := I) (M := M) q S z x)
        hpCont hv).continuousOn.integrableOn_compact isCompact_univ)
  refine hlip.weaken ?_
  dsimp only [L]
  exact mul_le_mul_right (show vol ≤ B from hvol t ht) Lp

omit [BoundarylessManifold I M]
  [ConnectedSpace M] in
theorem harmonicMapFlowSpectralMassOperator_self_lipschitzOn
    (q : SmoothRiemannianMetric I M)
    (S : Finset (TensorEigenIdx (I := I) (M := M) q 0 1)) :
    ∃ R : ℝ, 0 < R ∧ ∃ L : ℝ≥0,
      LipschitzOnWith L
        (harmonicMapFlowSpectralMassOperator (I := I) (M := M) q q S)
        (Metric.closedBall 0 R) :=
  harmonicMapFlowSpectralMassOperator_lipschitzOn (I := I) (M := M) q q S

omit [BoundarylessManifold I M] [ConnectedSpace M] in
theorem harmonicMapFlowSpectralMass_zero
    (q h : SmoothRiemannianMetric I M)
    (S : Finset (TensorEigenIdx (I := I) (M := M) q 0 1)) :
    harmonicMapFlowSpectralMassOperator (I := I) (M := M) q h S 0 =
      harmonicMapFlowFiniteDimensionalMass (I := I) (M := M) q h
        (harmonicMapFlowSpectralInclusion (I := I) (M := M) q S) := by
  let : NormedAddCommGroup
      (EuclideanSpace ℝ {i // i ∈ S} →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ
      (EuclideanSpace ℝ {i // i ∈ S} →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup
      (EuclideanSpace ℝ {i // i ∈ S} →L[ℝ]
        EuclideanSpace ℝ {i // i ∈ S} →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ
      (EuclideanSpace ℝ {i // i ∈ S} →L[ℝ]
        EuclideanSpace ℝ {i // i ∈ S} →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedSpace
  obtain ⟨Rm, hRm, hmass⟩ := harmonicMapFlowSpectralMassPointwise_contMDiff (I := I) (M := M) q S
  obtain ⟨Ra, hRa, hmap⟩ :=
    harmonicMapFlowSpectralMap_contMDiff (I := I) (M := M) q S 1
  let μ := riemannianVolumeMeasure (I := I) (M := M) h
  have : IsFiniteMeasure μ :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := I) (M := M) h
  have hzero_m : (0 : EuclideanSpace ℝ {i // i ∈ S}) ∈ Metric.ball 0 Rm := by
    simpa only [Metric.mem_ball, dist_self] using hRm
  have hzero_a : (0 : EuclideanSpace ℝ {i // i ∈ S}) ∈ Metric.ball 0 Ra := by
    simpa only [Metric.mem_ball, dist_self] using hRa
  have hcont : Continuous
      (fun x : M ↦ harmonicMapFlowSpectralMassPointwise (I := I) (M := M) q S 0 x) := by
    exact continuous_slice_of_continuousOn_prod
      (fun z x ↦ harmonicMapFlowSpectralMassPointwise (I := I) (M := M) q S z x)
      hmass.continuousOn hzero_m
  have hint : Integrable
      (fun x : M ↦ harmonicMapFlowSpectralMassPointwise (I := I) (M := M) q S 0 x)
      μ :=
    integrableOn_univ.mp
      (hcont.continuousOn.integrableOn_compact isCompact_univ)
  have hmd : ∀ x : M,
      MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ {i // i ∈ S}) I
        (fun z : EuclideanSpace ℝ {i // i ∈ S} ↦
          harmonicMapFlowAdd (I := I) (M := M) q
            (harmonicMapFlowSpectralInclusion (I := I) (M := M) q S z) x) 0 := by
    intro x
    simpa only [DifferentialGeometry.Analysis.Parabolic.harmonicMapFlowSpectralMap_def] using
      mdifferentiable_coeff_slice
        (fun z y ↦ harmonicMapFlowSpectralMap (I := I) (M := M) q S y z)
        hmap hzero_a x
  ext v w
  calc
    harmonicMapFlowSpectralMassOperator (I := I) (M := M) q h S 0 v w =
        harmonicMapFlowStateMass (I := I) (M := M) q h
          (harmonicMapFlowSpectralInclusion (I := I) (M := M) q S 0)
          (harmonicMapFlowSpectralInclusion (I := I) (M := M) q S v)
          (harmonicMapFlowSpectralInclusion (I := I) (M := M) q S w) :=
      harmonicMapFlowSpectralMass_state (I := I) (M := M) q h S 0 v w hmd hint
    _ = harmonicMapFlowMass (I := I) (M := M) q h
          (harmonicMapFlowSpectralInclusion (I := I) (M := M) q S v)
          (harmonicMapFlowSpectralInclusion (I := I) (M := M) q S w) := by
      rw [map_zero, harmonicMapFlowStateMass_zero_eq]
    _ = harmonicMapFlowFiniteDimensionalMass (I := I) (M := M) q h
          (harmonicMapFlowSpectralInclusion (I := I) (M := M) q S) v w := by
      rw [harmonicMapFlowFiniteDimensionalMass_apply]

omit [BoundarylessManifold I M] [ConnectedSpace M] in
theorem harmonicMapFlowSpectralMass_lower
    (q h : SmoothRiemannianMetric I M)
    (S : Finset (TensorEigenIdx (I := I) (M := M) q 0 1))
    (C : ℝ≥0∞) (hC0 : C ≠ 0) (hCtop : C ≠ ⊤)
    (hvol : riemannianVolumeMeasure (I := I) (M := M) q ≤
      C • riemannianVolumeMeasure (I := I) (M := M) h)
    (v : EuclideanSpace ℝ {i // i ∈ S}) :
    C.toReal⁻¹ * ‖v‖ * ‖v‖ ≤
      harmonicMapFlowSpectralMassOperator (I := I) (M := M) q h S 0 v v := by
  rw [harmonicMapFlowSpectralMass_zero (I := I) (M := M) q h S]
  exact harmonicMapFlowFiniteDimensionalMass_lower (I := I) (M := M) q h C hC0 hCtop hvol
    (harmonicMapFlowSpectralInclusion (I := I) (M := M) q S)
    (harmonicMapFlowSpectralInclusion_mass_self_eq_norm_sq (I := I) (M := M) q S) v

omit [BoundarylessManifold I M]
  [ConnectedSpace M] in
theorem harmonicMapFlowStateTime_continuousOn
    (q : SmoothRiemannianMetric I M)
    (S : Finset (TensorEigenIdx (I := I) (M := M) q 0 1)) :
    ∃ R : ℝ, 0 < R ∧
      ∀ (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ}, IsCompact K →
      (∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)), ContinuousOn
        (fun p : ℝ × M ↦ DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (K ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) →
      ∀ u : EuclideanSpace ℝ {i // i ∈ S}, u ∈ Metric.ball 0 R →
      ∀ v w : EuclideanSpace ℝ {i // i ∈ S},
        ContinuousOn
          (fun t ↦ harmonicMapFlowStateMass (I := I) (M := M) q (g t)
            (harmonicMapFlowSpectralInclusion (I := I) (M := M) q S u)
            (harmonicMapFlowSpectralInclusion (I := I) (M := M) q S v)
            (harmonicMapFlowSpectralInclusion (I := I) (M := M) q S w)) K := by
  obtain ⟨Rm, hRm, hmass⟩ := harmonicMapFlowSpectralMassPointwise_contMDiff (I := I) (M := M) q S
  obtain ⟨Ra, hRa, hmap⟩ :=
    harmonicMapFlowSpectralMap_contMDiff (I := I) (M := M) q S 1
  let R := min Rm Ra
  have hR : 0 < R := lt_min hRm hRa
  refine ⟨R, hR, ?_⟩
  intro g K hK hgram u hu v w
  have hu_m : u ∈ Metric.ball
      (0 : EuclideanSpace ℝ {i // i ∈ S}) Rm :=
    _root_.Metric.ball_subset_ball (min_le_left Rm Ra) hu
  have hu_a : u ∈ Metric.ball
      (0 : EuclideanSpace ℝ {i // i ∈ S}) Ra :=
    _root_.Metric.ball_subset_ball (min_le_right Rm Ra) hu
  have hpt : Continuous
      (fun x : M ↦ harmonicMapFlowSpectralMassPointwise (I := I) (M := M) q S u x) := by
    exact continuous_slice_of_continuousOn_prod
      (fun z x ↦ harmonicMapFlowSpectralMassPointwise (I := I) (M := M) q S z x)
      hmass.continuousOn hu_m
  have hscalar : Continuous
      (fun x : M ↦ harmonicMapFlowSpectralMassPointwise (I := I) (M := M) q S u x v w) :=
    (hpt.clm_apply continuous_const).clm_apply continuous_const
  have hmd : ∀ x : M,
      MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ {i // i ∈ S}) I
        (fun z : EuclideanSpace ℝ {i // i ∈ S} ↦
          harmonicMapFlowAdd (I := I) (M := M) q
            (harmonicMapFlowSpectralInclusion (I := I) (M := M) q S z) x) u := by
    intro x
    simpa only [DifferentialGeometry.Analysis.Parabolic.harmonicMapFlowSpectralMap_def] using
      mdifferentiable_coeff_slice
        (fun z y ↦ harmonicMapFlowSpectralMap (I := I) (M := M) q S y z)
        hmap hu_a x
  have heq : (fun x : M ↦
      q.inner
        (harmonicMapFlowAdd (I := I) (M := M) q
          (harmonicMapFlowSpectralInclusion (I := I) (M := M) q S u) x)
        (harmonicMapFlowStateVariation (I := I) (M := M) q
          (harmonicMapFlowSpectralInclusion (I := I) (M := M) q S u)
          (harmonicMapFlowSpectralInclusion (I := I) (M := M) q S v) x)
        (harmonicMapFlowStateVariation (I := I) (M := M) q
          (harmonicMapFlowSpectralInclusion (I := I) (M := M) q S u)
          (harmonicMapFlowSpectralInclusion (I := I) (M := M) q S w) x)) =
      (fun x : M ↦ harmonicMapFlowSpectralMassPointwise (I := I) (M := M) q S u x v w) := by
    funext x
    rw [harmonicMapFlowSpectralVariation_state (I := I) (M := M) q S u v x (hmd x),
      harmonicMapFlowSpectralVariation_state (I := I) (M := M) q S u w x (hmd x),
      harmonicMapFlowSpectralMassPointwise_apply, DifferentialGeometry.Analysis.Parabolic.harmonicMapFlowSpectralMap_def]
  unfold harmonicMapFlowStateMass
  apply integral_family_cont (I := I) (M := M) hK hgram
  have hspace : Continuous (fun x : M ↦
      q.inner
        (harmonicMapFlowAdd (I := I) (M := M) q
          (harmonicMapFlowSpectralInclusion (I := I) (M := M) q S u) x)
        (harmonicMapFlowStateVariation (I := I) (M := M) q
          (harmonicMapFlowSpectralInclusion (I := I) (M := M) q S u)
          (harmonicMapFlowSpectralInclusion (I := I) (M := M) q S v) x)
        (harmonicMapFlowStateVariation (I := I) (M := M) q
          (harmonicMapFlowSpectralInclusion (I := I) (M := M) q S u)
          (harmonicMapFlowSpectralInclusion (I := I) (M := M) q S w) x)) := by
    rw [heq]
    exact hscalar
  exact (hspace.comp continuous_snd).continuousOn

end DifferentialGeometry.Analysis.Parabolic

end
