module

public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.IteratedComponents
public import Mathlib.Geometry.Manifold.Sheaf.Basic
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative
public import DifferentialGeometry.Geometry.Metric.Convergence.Defs
public import DifferentialGeometry.Geometry.Metric.Path.Composition
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

@[expose] public section

noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology BigOperators
open DifferentialGeometry.Geometry.Connection.Realization
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Coordinates.Connection
open DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor

namespace DifferentialGeometry.Geometry.Metric

universe u
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [IsManifold I 1 M] [IsManifold I 2 M]
  [VectorBundle ℝ E (TangentSpace I : M → Type _)]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]

def SmoothMetricFamilyUpTo {d : ℕ} (b : Module.Basis (Fin d) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ) : Prop :=
  ∀ p : M, ∀ t ∈ J,
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      U ⊆ (trivializationAt E (TangentSpace I) p).baseSet ∧
      ∃ V : Set ℝ, IsOpen V ∧ t ∈ V ∧
      ∃ A : ℝ × M → Matrix (Fin d) (Fin d) ℝ,
        (∀ i j : Fin d, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
          (fun z => A z i j) (V ×ˢ U)) ∧
        ∀ s ∈ V ∩ J, ∀ x ∈ U, ∀ i j : Fin d,
          A (s, x) i j = (g s).inner x
            ((trivializationAt E (TangentSpace I) p).localFrame b i x)
            ((trivializationAt E (TangentSpace I) p).localFrame b j x)

namespace Convergence.CovariantDerivative

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [IsManifold I 2 M]
  [VectorBundle ℝ E (TangentSpace I : M → Type _)]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
theorem spatialLift_contMDiffOn {U : Set M} {V : Set ℝ}
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun x => TotalSpace.mk' E x (X x)) U) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ × E)) ∞
      (fun q : ℝ × M =>
        (⟨q, (0, X q.2)⟩ : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M)))
      (V ×ˢ U) := by
  have hzero : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × M =>
        (⟨q.1, (0 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) (V ×ˢ U) :=
    ((Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)).comp
      contMDiff_fst).contMDiffOn
  have hspace : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => TotalSpace.mk' E q.2 (X q.2)) (V ×ˢ U) :=
    hX.comp contMDiff_snd.contMDiffOn (fun _ hq => hq.2)
  exact contMDiff_equivTangentBundleProd_symm.comp_contMDiffOn (hzero.prodMk hspace)

omit [CompleteSpace E] [I.Boundaryless] [SigmaCompactSpace M] [IsManifold I 2 M]
  [VectorBundle ℝ E (TangentSpace I : M → Type _)]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
theorem spatialDerivative_contMDiffOn {U : Set M} {V : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (f : ℝ × M → ℝ)
    (X : (x : M) → TangentSpace I x)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ f (V ×ˢ U))
    (hX : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun x => TotalSpace.mk' E x (X x)) U) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M =>
        mvfderiv (I := I) (fun x => f (q.1, x)) q.2 (X q.2)) (V ×ˢ U) := by
  have hlift := spatialLift_contMDiffOn (I := I) (V := V) X hX
  have hderiv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M =>
        mvfderiv (I := 𝓘(ℝ, ℝ).prod I) f q (0, X q.2)) (V ×ˢ U) :=
    fun q hq => (contMDiffAt_mvfderiv_apply (hV.prod hU) hq hf hlift).contMDiffWithinAt
  apply hderiv.congr
  intro q hq
  have hdf := (hf.contMDiffAt ((hV.prod hU).mem_nhds hq)).mdifferentiableAt (by simp)
  have hchain := mvfderiv_comp_apply q.2 hdf
    (mdifferentiableAt_const.prodMk mdifferentiableAt_id) (X q.2)
  simp only [id_eq, mfderiv_prod_right] at hchain
  exact hchain

omit [CompleteSpace E] [I.Boundaryless] [SigmaCompactSpace M] [IsManifold I 2 M]
  [VectorBundle ℝ E (TangentSpace I : M → Type _)]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
theorem spatialIterCovComp_contMDiffOn {U : Set M} {V : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V) {d : ℕ} {r : ℕ}
    (frame : Fin d → (x : M) → TangentSpace I x)
    (chr : M → Fin d → Fin d → Fin d → ℝ)
    (base : ℝ × M → (Fin r → Fin d) → ℝ)
    (hframe : ∀ d', ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun x => TotalSpace.mk' E x (frame d' x)) U)
    (hchr : ∀ d' i j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => chr x d' i j) U)
    (hbase : ∀ m, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q => base q m) (V ×ˢ U)) (a : ℕ) :
    ∀ n : Fin (r + a) → Fin d,
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M => iterCovComp (I := I) frame chr
          (fun x => base (q.1, x)) a q.2 n) (V ×ˢ U) := by
  classical
  induction a with
  | zero => exact hbase
  | succ a ih =>
    intro n
    change ContMDiffOn _ _ ∞
      (fun q : ℝ × M =>
        mvfderiv (I := I)
          (fun x => iterCovComp (I := I) frame chr
            (fun y => base (q.1, y)) a x (Fin.tail n)) q.2 (frame (n 0) q.2) -
        ∑ s : Fin (r + a), ∑ p : Fin d,
          chr q.2 (n 0) (Fin.tail n s) p *
            iterCovComp (I := I) frame chr (fun y => base (q.1, y))
              a q.2 (Function.update (Fin.tail n) s p)) (V ×ˢ U)
    refine (spatialDerivative_contMDiffOn (I := I) hU hV _ _
      (ih (Fin.tail n)) (hframe (n 0))).sub ?_
    intro q hq
    refine ContMDiffWithinAt.sum fun s _ => ContMDiffWithinAt.sum fun p _ => ?_
    have hc : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M => chr q.2 (n 0) (Fin.tail n s) p) (V ×ˢ U) :=
      (hchr (n 0) (Fin.tail n s) p).comp contMDiff_snd.contMDiffOn (fun _ hq => hq.2)
    exact (hc.mul (ih (Function.update (Fin.tail n) s p))) q hq

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [IsManifold I 2 M] in
theorem localFrame_christoffel_contMDiffOn {d : ℕ} (b : Module.Basis (Fin d) ℝ E)
    (p : M) (gRef : SmoothRiemannianMetric I M) :
    let e := trivializationAt E (TangentSpace I) p
    ∀ i j k : Fin d, ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun x => christoffelSymbolInFrame (leviCivitaConnection gRef)
        (e.localFrame b) (e.isLocalFrameOn_localFrame_baseSet I 1 b) x i j k)
      e.baseSet := by
  intro e i j k
  have hf := e.isLocalFrameOn_localFrame_baseSet I ∞ b
  have hcov := leviCivitaConnection_contMDiffCovariantDerivativeLocally gRef
  have hD := (hcov e.open_baseSet).contMDiff (by
    simpa using hf.contMDiffOn j)
  have hA := hD.clm_bundle_apply (hf.contMDiffOn i)
  exact contMDiffOn_baseSet_localFrameCoeff (e := e) b hA k

omit [I.Boundaryless] [SigmaCompactSpace M] [IsManifold I 2 M] in
theorem exists_covariantComponent_extension {d : ℕ} (b : Module.Basis (Fin d) ℝ E)
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (hg : SmoothMetricFamilyUpTo b g J)
    (gRef : SmoothRiemannianMetric I M) (p : M) {t : ℝ} (ht : t ∈ J) (a : ℕ) :
    let e := trivializationAt E (TangentSpace I) p
    let frame := e.localFrame b
    let chr := fun x => christoffelSymbolInFrame (leviCivitaConnection gRef)
      frame (e.isLocalFrameOn_localFrame_baseSet I 1 b) x
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ e.baseSet ∧
      ∃ V : Set ℝ, IsOpen V ∧ t ∈ V ∧
        ∃ A : ℝ × M → (Fin (2 + a) → Fin d) → ℝ,
          (∀ n, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
            (fun q => A q n) (V ×ˢ U)) ∧
          ∀ s ∈ V ∩ J, ∀ x ∈ U, ∀ n,
            A (s, x) n = iterCovComp (I := I) frame chr
              (frameComp0S (metricTensorField (g s)) frame) a x n := by
  intro e frame chr
  obtain ⟨U, hU, hpU, hUb, V, hV, htV, B, hB, heq⟩ := hg p t ht
  let base : ℝ × M → (Fin 2 → Fin d) → ℝ :=
    fun q n => B q (n 0) (n 1)
  let A : ℝ × M → (Fin (2 + a) → Fin d) → ℝ :=
    fun q n => iterCovComp (I := I) frame chr (fun x => base (q.1, x)) a q.2 n
  refine ⟨U, hU, hpU, hUb, V, hV, htV, A, ?_, ?_⟩
  · exact spatialIterCovComp_contMDiffOn (I := I) hU hV frame chr base
      (fun i => ((e.isLocalFrameOn_localFrame_baseSet I ∞ b).contMDiffOn i).mono hUb)
      (fun i j k => (localFrame_christoffel_contMDiffOn (I := I) b p gRef i j k).mono hUb)
      (fun n => hB (n 0) (n 1)) a
  · intro s hs x hx n
    apply congrFun (Convergence.iterCovComp_congr_on (I := I) hU frame chr (fun y hy => ?_) a x hx) n
    funext m
    change B (s, y) (m 0) (m 1) =
      (g s).inner y (frame (m 0) y) (frame (m 1) y)
    exact heq s hs y hy (m 0) (m 1)

end Convergence.CovariantDerivative

end DifferentialGeometry.Geometry.Metric
