module

public import DifferentialGeometry.Geometry.Connection.Convergence.Components
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Bounds.AllTimes
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Solution.TimeRegularity
public import DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.GoodFrame
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Arity
public import DifferentialGeometry.Geometry.Curvature.Bounds.Tower
public import Mathlib.Order.CompletePartialOrder
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative
public import DifferentialGeometry.Geometry.Metric.Convergence.IntegrableVelocityTower

@[expose] public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci


open scoped _root_.Manifold ContDiff _root_.Topology
open _root_.Bundle DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open DifferentialGeometry.Geometry.Coordinates.Connection

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [VectorBundle Real E (TangentSpace I : M → Type _)]
variable [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]

omit [Module.Finite ℝ E] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] [IsManifold I 2 M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
omit [IsManifold I 1 M] in
private theorem normSq0S_nonneg'
    [Module.Finite ℝ E]
    (g : SmoothRiemannianMetric I M) (x : M) (s : Nat)
    (A : TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x) :
    0 ≤ DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x s A := by
  classical
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) g x
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis
      (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric
        (Idx := Fin (Module.finrank Real (TangentSpace I x)))) := by
    have h := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal (I := I) g basis hON
    intro i j
    simpa [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric] using h i j
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.normSq0S_identity_eq_sum_sq (I := I) g x s basis hinv A]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Module.Finite ℝ E] [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
    [IsManifold I 1 M] [I.Boundaryless] [IsManifold I 2 M]
    [SigmaCompactSpace M] in
private theorem mcdNorm_eq_at
    [Module.Finite ℝ E]
    (h gRef : SmoothRiemannianMetric I M) (N : Nat) (x : M) :
    DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) N h gRef x =
      Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) gRef x (2 + N)
        (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (I := I) gRef 2
          (MetricCompatibility.Tensor.metricTensorField (I := I) h) N x)) := by
  classical
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) gRef x
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) gRef x basis
      (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric
        (Idx := Fin (Module.finrank Real (TangentSpace I x)))) := by
    have h' := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal (I := I) gRef basis hON
    intro i j
    simpa [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric] using h' i j
  exact DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.metricCovDerivNorm_eq_iterCov (I := I) h gRef N basis hinv

def MovingShiBoundOn
    (U : Set M) (β ψ : Real)
    (gSeq : Nat -> Real -> SmoothRiemannianMetric I M)
    (N : Nat) (KShi : Real) : Prop :=
  forall s : Nat, s <= N -> forall i : Nat,
    forall t : Real, t ∈ Set.Icc β ψ -> forall x : M, x ∈ U ->
      Real.sqrt
        (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) (gSeq i t) x (2 + s)
          (Bounds.ricCovTower (I := I) (gSeq i t) (gSeq i t) s x)) <= KShi




noncomputable def ricciRecurrenceConstant
    (d N : Nat) (Bmax : Real) (Cg : Nat → Real) (c : Nat) : Real :=
  Geometry.Metric.Convergence.inverseContractionAffineRecurrenceConstant (DifferentialGeometry.Geometry.Metric.Convergence.velInvC d Bmax) (3 / 2) (DifferentialGeometry.Geometry.Metric.Convergence.velKg N Cg) c

noncomputable def ricDBound
    (d N : Nat) (Bmax : Real) (Cg : Nat → Real) (c : Nat) : Real :=
  ricciRecurrenceConstant d N Bmax Cg c * (1 + DifferentialGeometry.Geometry.Metric.Convergence.velKg N Cg)

noncomputable def ricCompC
    (d N : Nat) (Bmax : Real) (Cg : Nat → Real) (KShi : Real) : Real × Real :=
  aNConst 2 N (ricDBound d N Bmax Cg)
    (ricciRecurrenceConstant d N Bmax Cg (N - 1)) (DifferentialGeometry.Geometry.Metric.Convergence.velShiC N Bmax KShi)


structure RicTowerCoeffs where
  slope : Real
  offset : Real

noncomputable def ricTowerCoeffs
    (d N : Nat) (Bmax : Real) (Cg : Nat → Real) (KShi : Real) :
    RicTowerCoeffs :=
  { slope := DifferentialGeometry.Geometry.Metric.Convergence.velFrameC d ^ (2 + N) *
      (ricCompC d N Bmax Cg KShi).1 * 2 ^ (2 + N)
    offset := DifferentialGeometry.Geometry.Metric.Convergence.velFrameC d ^ (2 + N) *
      (ricCompC d N Bmax Cg KShi).2 }

private theorem ricShiC_nonneg
    {N : Nat} {Bmax KShi : Real} (hBmax1 : 1 ≤ Bmax) (hKShi0 : 0 ≤ KShi) :
    0 ≤ DifferentialGeometry.Geometry.Metric.Convergence.velShiC N Bmax KShi := by
  unfold DifferentialGeometry.Geometry.Metric.Convergence.velShiC
  positivity

private theorem ricciRecurrenceConstant_nonneg
    (d N : Nat) (Bmax : Real) (Cg : Nat → Real) (c : Nat) :
    0 ≤ ricciRecurrenceConstant d N Bmax Cg c :=
  Geometry.Metric.Convergence.inverse_contraction_affine_recurrence_constant_nonneg _ _ _ _

private theorem ricDBound_nonneg
    (d N : Nat) (Bmax : Real) (Cg : Nat → Real) (c : Nat) :
    0 ≤ ricDBound d N Bmax Cg c := by
  exact mul_nonneg (ricciRecurrenceConstant_nonneg d N Bmax Cg c)
    (by
      have hkg : 0 ≤ DifferentialGeometry.Geometry.Metric.Convergence.velKg N Cg := by
        rw [DifferentialGeometry.Geometry.Metric.Convergence.velKg]
        exact Finset.sum_nonneg fun j _ => by positivity
      linarith)

private theorem ricCompC_fst_nonneg
    (d N : Nat) (Bmax : Real) (Cg : Nat → Real) (KShi : Real)
    (hBmax1 : 1 ≤ Bmax) (hKShi0 : 0 ≤ KShi) :
    0 ≤ (ricCompC d N Bmax Cg KShi).1 :=
  aNConst_fst_nonneg (fun c => ricDBound_nonneg d N Bmax Cg c)
    (ricciRecurrenceConstant_nonneg d N Bmax Cg (N - 1))
    (ricShiC_nonneg hBmax1 hKShi0)

private theorem ricCompC_snd_nonneg
    (d N : Nat) (Bmax : Real) (Cg : Nat → Real) (KShi : Real)
    (hBmax1 : 1 ≤ Bmax) (hKShi0 : 0 ≤ KShi) :
    0 ≤ (ricCompC d N Bmax Cg KShi).2 :=
  aNConst_snd_nonneg (fun c => ricDBound_nonneg d N Bmax Cg c)
    (ricciRecurrenceConstant_nonneg d N Bmax Cg (N - 1))
    (ricShiC_nonneg hBmax1 hKShi0)

theorem ricCoeffs_nonneg
    (d N : Nat) (Bmax : Real) (Cg : Nat → Real) (KShi : Real)
    (hBmax1 : 1 ≤ Bmax) (hKShi0 : 0 ≤ KShi) :
    0 ≤ (ricTowerCoeffs d N Bmax Cg KShi).slope ∧
      0 ≤ (ricTowerCoeffs d N Bmax Cg KShi).offset := by
  have hComp1 := ricCompC_fst_nonneg d N Bmax Cg KShi hBmax1 hKShi0
  have hComp2 := ricCompC_snd_nonneg d N Bmax Cg KShi hBmax1 hKShi0
  have hFrame : 0 ≤ DifferentialGeometry.Geometry.Metric.Convergence.velFrameC d := by
    unfold DifferentialGeometry.Geometry.Metric.Convergence.velFrameC
    positivity
  change
    0 ≤ DifferentialGeometry.Geometry.Metric.Convergence.velFrameC d ^ (2 + N) * (ricCompC d N Bmax Cg KShi).1 * 2 ^ (2 + N) ∧
      0 ≤ DifferentialGeometry.Geometry.Metric.Convergence.velFrameC d ^ (2 + N) * (ricCompC d N Bmax Cg KShi).2
  exact ⟨mul_nonneg (mul_nonneg (pow_nonneg hFrame _) hComp1) (by positivity),
    mul_nonneg (pow_nonneg hFrame _) hComp2⟩

omit [Module.Finite ℝ E] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem perDomain_bound
    [Module.Finite ℝ E]
    (gRef : SmoothRiemannianMetric I M)
    (e₀ : Trivialization E (TotalSpace.proj : TotalSpace E (TangentSpace I : M → Type _) → M))
    [MemTrivializationAtlas e₀]
    (basisE : Module.Basis (Fin (Module.finrank Real E)) Real E)
    {w : Set M} (hwopen : IsOpen w) (hwsub : w ⊆ e₀.baseSet)
    (eps : Real) (heps0 : 0 ≤ eps)
    (hepsSm : (Fintype.card (Fin (Module.finrank Real E)) : Real) * eps ≤ 1 / 2)
    (hGnear : ∀ z ∈ w, ∀ i j : Fin (Module.finrank Real E),
      |Geometry.Metric.Convergence.gramE (I := I) e₀ gRef basisE z i j - (if i = j then 1 else 0)| ≤ eps)
    (hFwd : ∀ z, ∀ hz : z ∈ e₀.baseSet, z ∈ w →
      ∀ (s : ℕ) (A : TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) s z),
        (∑ I0 : Fin s → Fin (Module.finrank Real E),
          TensorField.Coordinates.component0S (I := I)
            ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).toBasisAt hz) A I0 ^ 2) ≤
          2 ^ s * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) gRef z s A)
    (N : ℕ) (hN : 1 ≤ N)
    (Bmax : Real) (hBmax1 : 1 ≤ Bmax)
    (Cg : ℕ → Real)
    (KShi : Real) (hKShi0 : 0 ≤ KShi) :
      ∀ g : SmoothRiemannianMetric I M,
        (∀ z ∈ w, ∀ v : TangentSpace I z,
          Bmax⁻¹ * gRef.inner z v v ≤ g.inner z v v ∧
          Bmax⁻¹ * g.inner z v v ≤ gRef.inner z v v ∧
          gRef.inner z v v ≤ Bmax * g.inner z v v) →
        (∀ z ∈ w, ∀ j : ℕ, 1 ≤ j → j < N →
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) j g gRef z ≤ Cg j) →
        (∀ z ∈ w, ∀ s : ℕ, s ≤ N →
          Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g z (2 + s)
            (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (I := I) g 2
              (CovariantDerivative.ricciSection (I := I) (M := M)
                (leviCivitaConnection (I := I) g)
                (leviCivitaConnection_contMDiffCovariantDerivativeLocally
                  (I := I) (M := M) g)) s z)) ≤ KShi) →
        ∀ x ∈ w,
          compL2 (iterCovComp (I := I)
              (fun a y' => e₀.localFrame basisE a y')
              (fun y' => christoffelSymbolInFrame
                (leviCivitaConnection (I := I) gRef)
                (fun a y'' => e₀.localFrame basisE a y'')
                ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
              (frameComp0S (I := I)
                (CovariantDerivative.ricciSection (I := I) (M := M)
                  (leviCivitaConnection (I := I) g)
                  (leviCivitaConnection_contMDiffCovariantDerivativeLocally
                    (I := I) (M := M) g))
                (fun a y' => e₀.localFrame basisE a y')) N x) ≤
            (ricCompC (Module.finrank Real E) N Bmax Cg KShi).1 *
              compL2 (iterCovComp (I := I)
              (fun a y' => e₀.localFrame basisE a y')
              (fun y' => christoffelSymbolInFrame
                (leviCivitaConnection (I := I) gRef)
                (fun a y'' => e₀.localFrame basisE a y'')
                ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
              (frameComp0S (I := I) (metricTensorField (I := I) g)
                (fun a y' => e₀.localFrame basisE a y')) N x) +
              (ricCompC (Module.finrank Real E) N Bmax Cg KShi).2 := by
  classical
  have hBmax0 : (0 : Real) < Bmax := lt_of_lt_of_le one_pos hBmax1
  have hKg0 : 0 ≤ DifferentialGeometry.Geometry.Metric.Convergence.velKg N Cg := by
    rw [DifferentialGeometry.Geometry.Metric.Convergence.velKg]
    exact Finset.sum_nonneg fun j _ => by positivity
  have hKShiC0 : 0 ≤ DifferentialGeometry.Geometry.Metric.Convergence.velShiC N Bmax KShi :=
    ricShiC_nonneg hBmax1 hKShi0
  have hCLb := fun c : ℕ => connection_difference_component_bound_in_frame (I := I) hwopen gRef
    (fun a y' => e₀.localFrame basisE a y')
    ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub)
    (fun d => (Geometry.Metric.Convergence.frame_e_mdiffOn e₀ basisE d).mono hwsub)
    (fun d i j => ((Geometry.Metric.Convergence.lcChrist_e_mdiffOn e₀ gRef basisE d i j).mono hwsub).congr
      (fun z hz => Geometry.Metric.Convergence.chrInFrame_mono (I := I) (leviCivitaConnection (I := I) gRef)
        (fun a y' => e₀.localFrame basisE a y')
        (e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE) hwsub hz d i j))
    (DifferentialGeometry.Geometry.Metric.Convergence.velInvC (Module.finrank Real E) Bmax) (DifferentialGeometry.Geometry.Metric.Convergence.velKg N Cg) c
  have hCL0 := fun c : ℕ =>
    ricciRecurrenceConstant_nonneg (Module.finrank Real E) N Bmax Cg c
  have haN := aN_component_bound (r₀ := 2) (rg := 2) (I := I) hwopen
    (fun a y' => e₀.localFrame basisE a y')
    (fun y' => christoffelSymbolInFrame
      (leviCivitaConnection (I := I) gRef)
      (fun a y'' => e₀.localFrame basisE a y'')
      ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
    (fun d => (Geometry.Metric.Convergence.frame_e_mdiffOn e₀ basisE d).mono hwsub)
    (fun d i j => ((Geometry.Metric.Convergence.lcChrist_e_mdiffOn e₀ gRef basisE d i j).mono hwsub).congr
      (fun z hz => Geometry.Metric.Convergence.chrInFrame_mono (I := I) (leviCivitaConnection (I := I) gRef)
        (fun a y' => e₀.localFrame basisE a y')
        (e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE) hwsub hz d i j))
    N hN (ricDBound (Module.finrank Real E) N Bmax Cg)
    (fun c => ricDBound_nonneg (Module.finrank Real E) N Bmax Cg c)
    (ricciRecurrenceConstant (Module.finrank Real E) N Bmax Cg (N - 1))
    (DifferentialGeometry.Geometry.Metric.Convergence.velShiC N Bmax KShi) hKShiC0
  intro g hequivW hmcd hShiPt x hx
  have hchrGw : ∀ d i j : Fin (Module.finrank Real E), ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun y => christoffelSymbolInFrame
        (leviCivitaConnection (I := I) g)
        (fun a y'' => e₀.localFrame basisE a y'')
        ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y d i j) w :=
    fun d i j => ((Geometry.Metric.Convergence.lcChrist_e_mdiffOn e₀ g basisE d i j).mono hwsub).congr
      (fun z hz => Geometry.Metric.Convergence.chrInFrame_mono (I := I) (leviCivitaConnection (I := I) g)
        (fun a y' => e₀.localFrame basisE a y')
        (e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE) hwsub hz d i j)
  have hgsmW := fun k => (Geometry.Metric.Convergence.gCompField_mdiffOn e₀ g basisE k).mono hwsub
  have hRicSmW := fun k => (Geometry.Metric.Convergence.ricCompField_mdiffOn e₀ g basisE k).mono hwsub
  have hGinvW : ∀ z ∈ w, compL2 (Geometry.Metric.Convergence.ginvCompField (I := I) e₀ g basisE z) ≤
      DifferentialGeometry.Geometry.Metric.Convergence.velInvC (Module.finrank Real E) Bmax := by
    intro z hz
    simpa only [DifferentialGeometry.Geometry.Metric.Convergence.velInvC, Fintype.card_fin] using
      Geometry.Metric.Convergence.movingGinv_le (I := I) e₀ g gRef basisE Bmax hBmax0
        (fun v => (hequivW z hz v).1) eps heps0 hepsSm (fun i j => hGnear z hz i j)
  have hinvW : ∀ z ∈ w, ∀ c e : Fin (Module.finrank Real E),
      (∑ l, frameComp0S (I := I) (metricTensorField (I := I) g)
          (fun a y' => e₀.localFrame basisE a y') z
          (Fin.snoc (fun _ : Fin 1 => l) c) *
        Geometry.Metric.Convergence.ginvCompField (I := I) e₀ g basisE z (Fin.snoc (fun _ : Fin 1 => e) l)) =
      if c = e then 1 else 0 :=
    fun z hz c e => Geometry.Metric.Convergence.ginv_hinv (I := I) e₀ g basisE (hwsub hz) c e
  have hgB : ∀ z ∈ w, ∀ j : ℕ, 1 ≤ j → j ≤ N - 1 →
      compL2 (iterCovComp (I := I)
        (fun a y' => e₀.localFrame basisE a y')
        (fun y' => christoffelSymbolInFrame
          (leviCivitaConnection (I := I) gRef)
          (fun a y'' => e₀.localFrame basisE a y'')
          ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
        (frameComp0S (I := I) (metricTensorField (I := I) g)
          (fun a y' => e₀.localFrame basisE a y')) j z) ≤ DifferentialGeometry.Geometry.Metric.Convergence.velKg N Cg := by
    intro z hz j h1 hjN
    have htow := Geometry.Metric.Convergence.compL2_tower_le (I := I) gRef gRef
      (MetricCompatibility.Tensor.metricTensorField (I := I) g)
      (fun a y' => e₀.localFrame basisE a y')
      ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) hwopen hz
      (fun s A => hFwd z (hwsub hz) hz s A) j
    have hmc := mcdNorm_eq_at (I := I) g gRef j z
    have hcg := hmcd z hz j h1 (by omega)
    have hKgterm : (2 : Real) ^ (2 + j) * max (Cg j) 0 ≤ DifferentialGeometry.Geometry.Metric.Convergence.velKg N Cg := by
      rw [DifferentialGeometry.Geometry.Metric.Convergence.velKg]
      exact Finset.single_le_sum
        (f := fun j' => (2 : Real) ^ (2 + j') * max (Cg j') 0)
        (fun j' _ => by positivity) (Finset.mem_range.mpr (by omega))
    have h2p : (0 : Real) ≤ 2 ^ (2 + j) := by positivity
    calc compL2 (iterCovComp (I := I)
          (fun a y' => e₀.localFrame basisE a y')
          (fun y' => christoffelSymbolInFrame
            (leviCivitaConnection (I := I) gRef)
            (fun a y'' => e₀.localFrame basisE a y'')
            ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
          (frameComp0S (I := I) (metricTensorField (I := I) g)
            (fun a y' => e₀.localFrame basisE a y')) j z)
        ≤ 2 ^ (2 + j) * Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) gRef z (2 + j)
            (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (I := I) gRef 2
              (MetricCompatibility.Tensor.metricTensorField (I := I) g) j z)) := htow
      _ = 2 ^ (2 + j) * DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) j g gRef z := by rw [hmc]
      _ ≤ 2 ^ (2 + j) * max (Cg j) 0 :=
          mul_le_mul_of_nonneg_left (le_trans hcg (le_max_left _ _)) h2p
      _ ≤ DifferentialGeometry.Geometry.Metric.Convergence.velKg N Cg := hKgterm
  have hDlow : ∀ c : ℕ, c < N - 1 → ∀ z ∈ w,
      compL2 (Geometry.Metric.Convergence.iterCovCompU (I := I)
        (fun a y' => e₀.localFrame basisE a y')
        (fun y' => christoffelSymbolInFrame
          (leviCivitaConnection (I := I) gRef)
          (fun a y'' => e₀.localFrame basisE a y'')
          ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
        (Geometry.Metric.Convergence.christoffelDifferenceField
          (fun y' => christoffelSymbolInFrame
            (leviCivitaConnection (I := I) g)
            (fun a y'' => e₀.localFrame basisE a y'')
            ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
          (fun y' => christoffelSymbolInFrame
            (leviCivitaConnection (I := I) gRef)
            (fun a y'' => e₀.localFrame basisE a y'')
            ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')) c z) ≤
      ricDBound (Module.finrank Real E) N Bmax Cg c := by
    intro c hc z hz
    have h := hCLb c g hchrGw hgsmW (Geometry.Metric.Convergence.ginvCompField (I := I) e₀ g basisE)
      hinvW hGinvW (fun z' hz' j h1 h2 => hgB z' hz' j h1 (by omega)) z hz
    have hg := hgB z hz (c + 1) (by omega) (by omega)
    have hnn : (0 : Real) ≤ compL2 (iterCovComp (I := I)
        (fun a y' => e₀.localFrame basisE a y')
        (fun y' => christoffelSymbolInFrame
          (leviCivitaConnection (I := I) gRef)
          (fun a y'' => e₀.localFrame basisE a y'')
          ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
        (frameComp0S (I := I) (metricTensorField (I := I) g)
          (fun a y' => e₀.localFrame basisE a y')) (c + 1) z) := compL2_nonneg _
    rw [ricDBound, ricciRecurrenceConstant]
    exact h.trans
      (mul_le_mul_of_nonneg_left (by nlinarith [hg]) (hCL0 c))
  have hDtop : ∀ z ∈ w,
      compL2 (Geometry.Metric.Convergence.iterCovCompU (I := I)
        (fun a y' => e₀.localFrame basisE a y')
        (fun y' => christoffelSymbolInFrame
          (leviCivitaConnection (I := I) gRef)
          (fun a y'' => e₀.localFrame basisE a y'')
          ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
        (Geometry.Metric.Convergence.christoffelDifferenceField
          (fun y' => christoffelSymbolInFrame
            (leviCivitaConnection (I := I) g)
            (fun a y'' => e₀.localFrame basisE a y'')
            ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
          (fun y' => christoffelSymbolInFrame
            (leviCivitaConnection (I := I) gRef)
            (fun a y'' => e₀.localFrame basisE a y'')
            ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')) (N - 1) z) ≤
      ricciRecurrenceConstant (Module.finrank Real E) N Bmax Cg (N - 1) *
        (1 + compL2 (iterCovComp (I := I)
        (fun a y' => e₀.localFrame basisE a y')
        (fun y' => christoffelSymbolInFrame
          (leviCivitaConnection (I := I) gRef)
          (fun a y'' => e₀.localFrame basisE a y'')
          ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
        (frameComp0S (I := I) (metricTensorField (I := I) g)
          (fun a y' => e₀.localFrame basisE a y')) N z)) := by
    intro z hz
    have h := hCLb (N - 1) g hchrGw hgsmW (Geometry.Metric.Convergence.ginvCompField (I := I) e₀ g basisE)
      hinvW hGinvW (fun z' hz' j h1 h2 => hgB z' hz' j h1 h2) z hz
    rw [show N - 1 + 1 = N from by omega] at h
    simpa only [ricciRecurrenceConstant] using h
  have hShiComp : ∀ z ∈ w, ∀ s : ℕ, s ≤ N →
      compL2 (iterCovComp (I := I)
        (fun a y' => e₀.localFrame basisE a y')
        (fun y' => christoffelSymbolInFrame
          (leviCivitaConnection (I := I) g)
          (fun a y'' => e₀.localFrame basisE a y'')
          ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
        (frameComp0S (I := I)
          (CovariantDerivative.ricciSection (I := I) (M := M)
            (leviCivitaConnection (I := I) g)
            (leviCivitaConnection_contMDiffCovariantDerivativeLocally
              (I := I) (M := M) g))
          (fun a y' => e₀.localFrame basisE a y')) s z) ≤ DifferentialGeometry.Geometry.Metric.Convergence.velShiC N Bmax KShi := by
    intro z hz s hsN
    have htow := Geometry.Metric.Convergence.compL2_tower_le (I := I) g gRef
      (CovariantDerivative.ricciSection (I := I) (M := M)
        (leviCivitaConnection (I := I) g)
        (leviCivitaConnection_contMDiffCovariantDerivativeLocally
          (I := I) (M := M) g))
      (fun a y' => e₀.localFrame basisE a y')
      ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) hwopen hz
      (fun s' A => hFwd z (hwsub hz) hz s' A) s
    have hswap := (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.normSq0S_le_of_metric_equiv (I := I) g gRef z (2 + s)
      hBmax1 (fun v => ⟨(hequivW z hz v).2.1, (hequivW z hz v).2.2⟩)
      (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (I := I) g 2
        (CovariantDerivative.ricciSection (I := I) (M := M)
          (leviCivitaConnection (I := I) g)
          (leviCivitaConnection_contMDiffCovariantDerivativeLocally
            (I := I) (M := M) g)) s z)).2
    rw [zpow_natCast] at hswap
    have hnn := normSq0S_nonneg' (I := I) g z (2 + s)
      (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (I := I) g 2
        (CovariantDerivative.ricciSection (I := I) (M := M)
          (leviCivitaConnection (I := I) g)
          (leviCivitaConnection_contMDiffCovariantDerivativeLocally
            (I := I) (M := M) g)) s z)
    have hsqv := hShiPt z hz s hsN
    have hval : DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g z (2 + s)
        (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (I := I) g 2
          (CovariantDerivative.ricciSection (I := I) (M := M)
            (leviCivitaConnection (I := I) g)
            (leviCivitaConnection_contMDiffCovariantDerivativeLocally
              (I := I) (M := M) g)) s z) ≤ KShi ^ 2 := by
      calc DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g z (2 + s)
            (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (I := I) g 2
              (CovariantDerivative.ricciSection (I := I) (M := M)
                (leviCivitaConnection (I := I) g)
                (leviCivitaConnection_contMDiffCovariantDerivativeLocally
                  (I := I) (M := M) g)) s z)
          = Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g z (2 + s)
              (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (I := I) g 2
                (CovariantDerivative.ricciSection (I := I) (M := M)
                  (leviCivitaConnection (I := I) g)
                  (leviCivitaConnection_contMDiffCovariantDerivativeLocally
                    (I := I) (M := M) g)) s z)) ^ 2 := (Real.sq_sqrt hnn).symm
        _ ≤ KShi ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqv 2
    have hBp : (0 : Real) ≤ Bmax ^ (2 + s) := by positivity
    have hgRefBound : DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) gRef z (2 + s)
        (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (I := I) g 2
          (CovariantDerivative.ricciSection (I := I) (M := M)
            (leviCivitaConnection (I := I) g)
            (leviCivitaConnection_contMDiffCovariantDerivativeLocally
              (I := I) (M := M) g)) s z) ≤ Bmax ^ (2 + s) * KShi ^ 2 :=
      le_trans hswap (mul_le_mul_of_nonneg_left hval hBp)
    have hsqrtBound : Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) gRef z (2 + s)
        (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (I := I) g 2
          (CovariantDerivative.ricciSection (I := I) (M := M)
            (leviCivitaConnection (I := I) g)
            (leviCivitaConnection_contMDiffCovariantDerivativeLocally
              (I := I) (M := M) g)) s z)) ≤ Bmax ^ (2 + s) * KShi := by
      calc Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) gRef z (2 + s)
            (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (I := I) g 2
              (CovariantDerivative.ricciSection (I := I) (M := M)
                (leviCivitaConnection (I := I) g)
                (leviCivitaConnection_contMDiffCovariantDerivativeLocally
                  (I := I) (M := M) g)) s z))
          ≤ Real.sqrt (Bmax ^ (2 + s) * KShi ^ 2) := Real.sqrt_le_sqrt hgRefBound
        _ = Real.sqrt (Bmax ^ (2 + s)) * Real.sqrt (KShi ^ 2) :=
            Real.sqrt_mul (by positivity) _
        _ = Real.sqrt (Bmax ^ (2 + s)) * KShi := by
            rw [Real.sqrt_sq hKShi0]
        _ ≤ Bmax ^ (2 + s) * KShi := by
            refine mul_le_mul_of_nonneg_right ?_ hKShi0
            have h2 : (Bmax ^ (2 + s)) ≤ (Bmax ^ (2 + s)) ^ 2 := by
              have h1 : (1 : Real) ≤ Bmax ^ (2 + s) := one_le_pow₀ hBmax1
              nlinarith
            calc Real.sqrt (Bmax ^ (2 + s))
                ≤ Real.sqrt ((Bmax ^ (2 + s)) ^ 2) := Real.sqrt_le_sqrt h2
              _ = Bmax ^ (2 + s) := Real.sqrt_sq (by positivity)
    have h2mono : (2 : Real) ^ (2 + s) ≤ 2 ^ (2 + N) :=
      pow_le_pow_right₀ one_le_two (by omega)
    have hBmono : Bmax ^ (2 + s) ≤ Bmax ^ (2 + N) :=
      pow_le_pow_right₀ hBmax1 (by omega)
    calc compL2 (iterCovComp (I := I)
          (fun a y' => e₀.localFrame basisE a y')
          (fun y' => christoffelSymbolInFrame
            (leviCivitaConnection (I := I) g)
            (fun a y'' => e₀.localFrame basisE a y'')
            ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
          (frameComp0S (I := I)
            (CovariantDerivative.ricciSection (I := I) (M := M)
              (leviCivitaConnection (I := I) g)
              (leviCivitaConnection_contMDiffCovariantDerivativeLocally
                (I := I) (M := M) g))
            (fun a y' => e₀.localFrame basisE a y')) s z)
        ≤ 2 ^ (2 + s) * Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) gRef z (2 + s)
            (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (I := I) g 2
              (CovariantDerivative.ricciSection (I := I) (M := M)
                (leviCivitaConnection (I := I) g)
                (leviCivitaConnection_contMDiffCovariantDerivativeLocally
                  (I := I) (M := M) g)) s z)) := htow
      _ ≤ 2 ^ (2 + s) * (Bmax ^ (2 + s) * KShi) :=
          mul_le_mul_of_nonneg_left hsqrtBound (by positivity)
      _ ≤ 2 ^ (2 + N) * (Bmax ^ (2 + N) * KShi) := by
          have hb : Bmax ^ (2 + s) * KShi ≤ Bmax ^ (2 + N) * KShi :=
            mul_le_mul_of_nonneg_right hBmono hKShi0
          have hnn2 : (0 : Real) ≤ Bmax ^ (2 + s) * KShi := by positivity
          calc (2 : Real) ^ (2 + s) * (Bmax ^ (2 + s) * KShi)
              ≤ 2 ^ (2 + N) * (Bmax ^ (2 + s) * KShi) :=
                mul_le_mul_of_nonneg_right h2mono hnn2
            _ ≤ 2 ^ (2 + N) * (Bmax ^ (2 + N) * KShi) :=
                mul_le_mul_of_nonneg_left hb (by positivity)
      _ = DifferentialGeometry.Geometry.Metric.Convergence.velShiC N Bmax KShi := by rw [DifferentialGeometry.Geometry.Metric.Convergence.velShiC]; ring
  exact haN
    (fun y' => christoffelSymbolInFrame
      (leviCivitaConnection (I := I) g)
      (fun a y'' => e₀.localFrame basisE a y'')
      ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
    hchrGw
    (frameComp0S (I := I)
      (CovariantDerivative.ricciSection (I := I) (M := M)
        (leviCivitaConnection (I := I) g)
        (leviCivitaConnection_contMDiffCovariantDerivativeLocally
          (I := I) (M := M) g))
      (fun a y' => e₀.localFrame basisE a y'))
    hRicSmW hDlow
    (frameComp0S (I := I) (metricTensorField (I := I) g)
      (fun a y' => e₀.localFrame basisE a y'))
    hDtop hShiComp x hx

omit [Module.Finite ℝ E] [I.Boundaryless] [SigmaCompactSpace M] in
theorem ric_tower_on
    [Module.Finite ℝ E]
    {U : Set M} (hU : IsOpen U)
    (gRef g : SmoothRiemannianMetric I M)
    (N : Nat) (hN : 1 ≤ N)
    (Bmax : Real) (hBmax1 : 1 ≤ Bmax)
    (Cg : Nat → Real)
    (KShi : Real) (hKShi0 : 0 ≤ KShi)
    (hequiv : DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn (I := I) U gRef g Bmax)
    (hBprev : ∀ r : Nat, 1 ≤ r → r < N → ∀ x ∈ U,
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) r g gRef x ≤ Cg r)
    (hShi : ∀ s : Nat, s ≤ N → ∀ x ∈ U,
      Real.sqrt
        (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x (2 + s)
          (Bounds.ricCovTower (I := I) g g s x)) ≤ KShi) :
    ∀ x ∈ U,
      Real.sqrt
        (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) gRef x (2 + N)
          (Bounds.ricCovTower (I := I) g gRef N x)) ≤
        (ricTowerCoeffs (Module.finrank Real E) N Bmax Cg KShi).slope *
            DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) N g gRef x +
          (ricTowerCoeffs (Module.finrank Real E) N Bmax Cg KShi).offset := by
  classical
  intro x hxU
  obtain ⟨basisE, u', eps, hopen, hxu, hsubB, heps0, hepsSm, hGnear,
      _hON, hFwd, hRev⟩ := Geometry.Metric.Convergence.exists_goodFrame_compBound (I := I) gRef x
  have hwopen : IsOpen (u' ∩ U) := hopen.inter hU
  have hxw : x ∈ u' ∩ U := ⟨hxu, hxU⟩
  have hwsub : u' ∩ U ⊆
      (trivializationAt E (TangentSpace I : M → Type _) x).baseSet :=
    Set.inter_subset_left.trans hsubB
  have hequivSymm := DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricUniformEquivalentOn_symm (I := I) hequiv
  have hpack : ∀ z ∈ u' ∩ U, ∀ v : TangentSpace I z,
      Bmax⁻¹ * gRef.inner z v v ≤ g.inner z v v ∧
      Bmax⁻¹ * g.inner z v v ≤ gRef.inner z v v ∧
      gRef.inner z v v ≤ Bmax * g.inner z v v := by
    intro z hz v
    exact ⟨(hequiv.2 z hz.2 v).1, (hequivSymm.2 z hz.2 v).1,
      (hequivSymm.2 z hz.2 v).2⟩
  have hmcdW : ∀ z ∈ u' ∩ U, ∀ j : Nat, 1 ≤ j → j < N →
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) j g gRef z ≤ Cg j :=
    fun z hz j h1 hj => hBprev j h1 hj z hz.2
  have hShiW : ∀ z ∈ u' ∩ U, ∀ s : Nat, s ≤ N →
      Real.sqrt
        (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g z (2 + s)
          (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (I := I) g 2
            (CovariantDerivative.ricciSection (I := I) (M := M)
              (leviCivitaConnection (I := I) g)
              (leviCivitaConnection_contMDiffCovariantDerivativeLocally
                (I := I) (M := M) g)) s z)) ≤ KShi := by
    intro z hz s hs
    simpa only [Bounds.ricCovTower] using hShi s hs z hz.2
  have hAN := perDomain_bound (I := I) gRef
    (trivializationAt E (TangentSpace I : M → Type _) x) basisE
    hwopen hwsub eps heps0 hepsSm
    (fun z hz i j => hGnear z hz.1 i j)
    (fun z hz hzw s A => hFwd z hz hzw.1 s A)
    N hN Bmax hBmax1 Cg KShi hKShi0 g hpack hmcdW hShiW x hxw
  have hxbase : x ∈
      (trivializationAt E (TangentSpace I : M → Type _) x).baseSet :=
    hsubB hxu
  have hCu1 : (1 : Real) ≤ DifferentialGeometry.Geometry.Metric.Convergence.velFrameC (Module.finrank Real E) := by
    unfold DifferentialGeometry.Geometry.Metric.Convergence.velFrameC
    have hd0 : (0 : Real) ≤ Module.finrank Real E := Nat.cast_nonneg _
    nlinarith
  have hCuP0 : (0 : Real) ≤ DifferentialGeometry.Geometry.Metric.Convergence.velFrameC (Module.finrank Real E) ^ (2 + N) := by
    positivity
  have hframeBase :=
    (trivializationAt E (TangentSpace I : M → Type _) x)
      |>.isLocalFrameOn_localFrame_baseSet I 1 basisE
  have hframeW := hframeBase.mono hwsub
  have hLHS := Geometry.Metric.Convergence.sqrt_tower_le_compL2 (I := I) gRef
    (CovariantDerivative.ricciSection (I := I) (M := M)
      (leviCivitaConnection (I := I) g)
      (leviCivitaConnection_contMDiffCovariantDerivativeLocally
        (I := I) (M := M) g))
    (fun a y' => (trivializationAt E (TangentSpace I : M → Type _) x).localFrame
      basisE a y')
    hframeW
    hwopen hxw (DifferentialGeometry.Geometry.Metric.Convergence.velFrameC (Module.finrank Real E)) hCu1
    (fun s A => by
      have hsum :
          (∑ I0, TensorField.Coordinates.component0S (I := I)
            (hframeW.toBasisAt hxw) A I0 ^ 2) =
            ∑ I0, TensorField.Coordinates.component0S (I := I)
              (hframeBase.toBasisAt hxbase) A I0 ^ 2 := by
        apply Finset.sum_congr rfl
        intro I0 _
        congr 1
      rw [DifferentialGeometry.Geometry.Metric.Convergence.velFrameC, hsum]
      simpa only [Fintype.card_fin] using hRev x hxbase hxu s A) N
  have hRHS := Geometry.Metric.Convergence.compL2_tower_le (I := I) gRef gRef
    (MetricCompatibility.Tensor.metricTensorField (I := I) g)
    (fun a y' => (trivializationAt E (TangentSpace I : M → Type _) x).localFrame
      basisE a y')
    (((trivializationAt E (TangentSpace I : M → Type _) x).isLocalFrameOn_localFrame_baseSet
      I 1 basisE).mono hwsub)
    hwopen hxw (fun s A => hFwd x hxbase hxu s A) N
  have hmc := mcdNorm_eq_at (I := I) g gRef N x
  have hComp0 :
      0 ≤ (ricCompC (Module.finrank Real E) N Bmax Cg KShi).1 :=
    ricCompC_fst_nonneg (Module.finrank Real E) N Bmax Cg KShi hBmax1 hKShi0
  calc
    Real.sqrt
        (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) gRef x (2 + N)
          (Bounds.ricCovTower (I := I) g gRef N x))
        ≤ DifferentialGeometry.Geometry.Metric.Convergence.velFrameC (Module.finrank Real E) ^ (2 + N) *
            compL2 (iterCovComp (I := I)
              (fun a y' => (trivializationAt E
                (TangentSpace I : M → Type _) x).localFrame basisE a y')
              (fun y' => christoffelSymbolInFrame
                (leviCivitaConnection (I := I) gRef)
                (fun a y'' => (trivializationAt E
                  (TangentSpace I : M → Type _) x).localFrame basisE a y'')
                (((trivializationAt E
                  (TangentSpace I : M → Type _) x).isLocalFrameOn_localFrame_baseSet
                    I 1 basisE).mono hwsub) y')
              (frameComp0S (I := I)
                (CovariantDerivative.ricciSection (I := I) (M := M)
                  (leviCivitaConnection (I := I) g)
                  (leviCivitaConnection_contMDiffCovariantDerivativeLocally
                    (I := I) (M := M) g))
                (fun a y' => (trivializationAt E
                  (TangentSpace I : M → Type _) x).localFrame basisE a y')) N x) := hLHS
    _ ≤ DifferentialGeometry.Geometry.Metric.Convergence.velFrameC (Module.finrank Real E) ^ (2 + N) *
          ((ricCompC (Module.finrank Real E) N Bmax Cg KShi).1 *
              compL2 (iterCovComp (I := I)
                (fun a y' => (trivializationAt E
                  (TangentSpace I : M → Type _) x).localFrame basisE a y')
                (fun y' => christoffelSymbolInFrame
                  (leviCivitaConnection (I := I) gRef)
                  (fun a y'' => (trivializationAt E
                    (TangentSpace I : M → Type _) x).localFrame basisE a y'')
                  (((trivializationAt E
                    (TangentSpace I : M → Type _) x).isLocalFrameOn_localFrame_baseSet
                      I 1 basisE).mono hwsub) y')
                (frameComp0S (I := I) (metricTensorField (I := I) g)
                  (fun a y' => (trivializationAt E
                    (TangentSpace I : M → Type _) x).localFrame basisE a y')) N x) +
            (ricCompC (Module.finrank Real E) N Bmax Cg KShi).2) :=
      mul_le_mul_of_nonneg_left hAN hCuP0
    _ ≤ DifferentialGeometry.Geometry.Metric.Convergence.velFrameC (Module.finrank Real E) ^ (2 + N) *
          ((ricCompC (Module.finrank Real E) N Bmax Cg KShi).1 *
              (2 ^ (2 + N) * DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) N g gRef x) +
            (ricCompC (Module.finrank Real E) N Bmax Cg KShi).2) := by
      refine mul_le_mul_of_nonneg_left ?_ hCuP0
      refine add_le_add ?_ le_rfl
      refine mul_le_mul_of_nonneg_left ?_ hComp0
      calc
        compL2 (iterCovComp (I := I)
            (fun a y' => (trivializationAt E
              (TangentSpace I : M → Type _) x).localFrame basisE a y')
            (fun y' => christoffelSymbolInFrame
              (leviCivitaConnection (I := I) gRef)
              (fun a y'' => (trivializationAt E
                (TangentSpace I : M → Type _) x).localFrame basisE a y'')
              (((trivializationAt E
                (TangentSpace I : M → Type _) x).isLocalFrameOn_localFrame_baseSet
                  I 1 basisE).mono hwsub) y')
            (frameComp0S (I := I) (metricTensorField (I := I) g)
              (fun a y' => (trivializationAt E
                (TangentSpace I : M → Type _) x).localFrame basisE a y')) N x)
            ≤ 2 ^ (2 + N) *
                Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) gRef x (2 + N)
                  (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (I := I) gRef 2
                    (MetricCompatibility.Tensor.metricTensorField (I := I) g) N x)) := hRHS
        _ = 2 ^ (2 + N) * DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) N g gRef x := by
          rw [hmc]
    _ = (ricTowerCoeffs (Module.finrank Real E) N Bmax Cg KShi).slope *
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) N g gRef x +
        (ricTowerCoeffs (Module.finrank Real E) N Bmax Cg KShi).offset := by
      change
        DifferentialGeometry.Geometry.Metric.Convergence.velFrameC (Module.finrank Real E) ^ (2 + N) *
            ((ricCompC (Module.finrank Real E) N Bmax Cg KShi).1 *
                (2 ^ (2 + N) * DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) N g gRef x) +
              (ricCompC (Module.finrank Real E) N Bmax Cg KShi).2) =
          (DifferentialGeometry.Geometry.Metric.Convergence.velFrameC (Module.finrank Real E) ^ (2 + N) *
              (ricCompC (Module.finrank Real E) N Bmax Cg KShi).1 * 2 ^ (2 + N)) *
              DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) N g gRef x +
            DifferentialGeometry.Geometry.Metric.Convergence.velFrameC (Module.finrank Real E) ^ (2 + N) *
              (ricCompC (Module.finrank Real E) N Bmax Cg KShi).2
      ring

omit [Module.Finite ℝ E] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem ric_tower_const
    [Module.Finite ℝ E]
    {K U : Set M}
    {gRef : SmoothRiemannianMetric I M}
    (hKc : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (N : Nat) (hN : 1 <= N)
    (Bmax : Real) (hBmax1 : 1 ≤ Bmax)
    (Cg : Nat -> Real)
    (KShi : Real) (hKShi0 : 0 ≤ KShi) :
    exists Cpp Cppp : Real, 0 <= Cpp ∧ 0 <= Cppp ∧
      forall {β ψ : Real}
        {gSeq : Nat -> Real -> SmoothRiemannianMetric I M}
        (B : Real -> Real)
        (_hequiv : DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOnWindow (I := I) U β ψ gRef gSeq B)
        (_hBmax : ∀ t ∈ Set.Icc β ψ, B t ≤ Bmax)
        (_hBprev : forall r : Nat, 1 <= r -> r < N ->
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricCovDerivOrderBoundOnWindow (I := I) U β ψ gSeq gRef r (Cg r))
        (_hShi : MovingShiBoundOn (I := I) U β ψ gSeq N KShi),
        forall i : Nat, forall t : Real, t ∈ Set.Icc β ψ ->
          forall x : M, x ∈ K ->
            Real.sqrt
              (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) gRef x (2 + N)
                (Bounds.ricCovTower (I := I) (gSeq i t) gRef N x)) <=
              Cpp * DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) N (gSeq i t) gRef x + Cppp := by
  classical
  choose basisE u' eps hopen hxu hsubB heps0 hepsSm hGnear hON hFwd hRev using
    fun x : M => Geometry.Metric.Convergence.exists_goodFrame_compBound (I := I) gRef x
  obtain ⟨tF, htF⟩ := hKc.elim_finite_subcover (fun x : M => u' x ∩ U)
    (fun x => (hopen x).inter hU)
    (fun z hz => Set.mem_iUnion.mpr ⟨z, ⟨hxu z, hKU hz⟩⟩)
  let Cpp' : M → Real :=
    fun _ => (ricCompC (Module.finrank Real E) N Bmax Cg KShi).1
  let Cppp' : M → Real :=
    fun _ => (ricCompC (Module.finrank Real E) N Bmax Cg KShi).2
  have hpp0 : ∀ x₀ : M, 0 ≤ Cpp' x₀ := fun _ =>
    ricCompC_fst_nonneg (Module.finrank Real E) N Bmax Cg KShi hBmax1 hKShi0
  have hppp0 : ∀ x₀ : M, 0 ≤ Cppp' x₀ := fun _ =>
    ricCompC_snd_nonneg (Module.finrank Real E) N Bmax Cg KShi hBmax1 hKShi0
  have hPDb := fun x₀ : M => perDomain_bound (I := I) gRef
    (trivializationAt E (TangentSpace I : M → Type _) x₀) (basisE x₀)
    ((hopen x₀).inter hU)
    ((Set.inter_subset_left).trans (hsubB x₀))
    (eps x₀) (heps0 x₀) (hepsSm x₀)
    (fun z hz i j => hGnear x₀ z hz.1 i j)
    (fun z hz hzw s A => hFwd x₀ z hz hzw.1 s A)
    N hN Bmax hBmax1 Cg KShi hKShi0
  set Cu : Real :=
    (3 / 2) * ((Fintype.card (Fin (Module.finrank Real E)) : Real) + 1) with hCudef
  have hCu1 : (1 : Real) ≤ Cu := by
    rw [hCudef]
    have hc0 : (0 : Real) ≤ (Fintype.card (Fin (Module.finrank Real E)) : Real) :=
      Nat.cast_nonneg _
    nlinarith
  have hCuP0 : (0 : Real) ≤ Cu ^ (2 + N) := by positivity
  set CppF : Real := ∑ x₀ ∈ tF, Cu ^ (2 + N) * Cpp' x₀ * 2 ^ (2 + N) with hCppFdef
  set CpppF : Real := ∑ x₀ ∈ tF, Cu ^ (2 + N) * Cppp' x₀ with hCpppFdef
  have hCppF0 : 0 ≤ CppF := Finset.sum_nonneg fun x₀ _ =>
    mul_nonneg (mul_nonneg hCuP0 (hpp0 x₀)) (by positivity)
  have hCpppF0 : 0 ≤ CpppF := Finset.sum_nonneg fun x₀ _ =>
    mul_nonneg hCuP0 (hppp0 x₀)
  refine ⟨CppF, CpppF, hCppF0, hCpppF0, ?_⟩
  intro β ψ gSeq B hequiv hBmax hBprev hShi i t ht x hxK
  have hxcov := htF hxK
  rw [Set.mem_iUnion₂] at hxcov
  obtain ⟨x₀, hx₀F, hxw⟩ := hxcov
  have hequivIt := hequiv i t ht
  have hBt1 : (1 : Real) ≤ B t := hequivIt.1
  have hBtBm : B t ≤ Bmax := hBmax t ht
  have hBt0 : (0 : Real) < B t := lt_of_lt_of_le one_pos hBt1
  have hBm0 : (0 : Real) < Bmax := lt_of_lt_of_le one_pos hBmax1
  have hpack : ∀ z ∈ (u' x₀ ∩ U), ∀ v : TangentSpace I z,
      Bmax⁻¹ * gRef.inner z v v ≤ (gSeq i t).inner z v v ∧
      Bmax⁻¹ * (gSeq i t).inner z v v ≤ gRef.inner z v v ∧
      gRef.inner z v v ≤ Bmax * (gSeq i t).inner z v v := by
    intro z hz v
    have h2 := hequivIt.2 z hz.2 v
    have hgr0 : 0 ≤ gRef.inner z v v := by
      rcases eq_or_ne v 0 with rfl | hv
      · simp
      · exact (gRef.pos z v hv).le
    have hg0 : 0 ≤ (gSeq i t).inner z v v := by
      rcases eq_or_ne v 0 with rfl | hv
      · simp
      · exact ((gSeq i t).pos z v hv).le
    have hinvBB : Bmax⁻¹ ≤ (B t)⁻¹ := by
      rw [← one_div, ← one_div]
      exact one_div_le_one_div_of_le hBt0 hBtBm
    refine ⟨?_, ?_, ?_⟩
    · have h1' := h2.1
      nlinarith [hinvBB, hgr0, h2.1]
    · have hup : (gSeq i t).inner z v v ≤ Bmax * gRef.inner z v v :=
        le_trans h2.2 (by nlinarith [hgr0])
      calc Bmax⁻¹ * (gSeq i t).inner z v v
          ≤ Bmax⁻¹ * (Bmax * gRef.inner z v v) :=
            mul_le_mul_of_nonneg_left hup (by positivity)
        _ = gRef.inner z v v := by field_simp
    · have hstep : gRef.inner z v v ≤ B t * (gSeq i t).inner z v v := by
        calc gRef.inner z v v
            = B t * ((B t)⁻¹ * gRef.inner z v v) := by field_simp
          _ ≤ B t * (gSeq i t).inner z v v :=
              mul_le_mul_of_nonneg_left h2.1 hBt0.le
      nlinarith [hg0, hBtBm, hstep]
  have hmcdW : ∀ z ∈ (u' x₀ ∩ U), ∀ j : ℕ, 1 ≤ j → j < N →
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) j (gSeq i t) gRef z ≤ Cg j :=
    fun z hz j h1 hj => hBprev j h1 hj i t ht z hz.2
  have hShiW : ∀ z ∈ (u' x₀ ∩ U), ∀ s : ℕ, s ≤ N →
      Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) (gSeq i t) z (2 + s)
        (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (I := I) (gSeq i t) 2
          (CovariantDerivative.ricciSection (I := I) (M := M)
            (leviCivitaConnection (I := I) (gSeq i t))
            (leviCivitaConnection_contMDiffCovariantDerivativeLocally
              (I := I) (M := M) (gSeq i t))) s z)) ≤ KShi :=
    fun z hz s hs => hShi s hs i t ht z hz.2
  have hAN := hPDb x₀ (gSeq i t) hpack hmcdW hShiW x hxw
  have hxbase : x ∈ (trivializationAt E (TangentSpace I : M → Type _) x₀).baseSet :=
    ((Set.inter_subset_left).trans (hsubB x₀)) hxw
  have hwsub₀ : (u' x₀ ∩ U) ⊆ (trivializationAt E (TangentSpace I : M → Type _) x₀).baseSet :=
    (Set.inter_subset_left).trans (hsubB x₀)
  have hLHS := Geometry.Metric.Convergence.sqrt_tower_le_compL2 (I := I) gRef
    (CovariantDerivative.ricciSection (I := I) (M := M)
      (leviCivitaConnection (I := I) (gSeq i t))
      (leviCivitaConnection_contMDiffCovariantDerivativeLocally
        (I := I) (M := M) (gSeq i t)))
    (fun a y' => (trivializationAt E (TangentSpace I : M → Type _) x₀).localFrame (basisE x₀) a y')
    (((trivializationAt E (TangentSpace I : M → Type _) x₀).isLocalFrameOn_localFrame_baseSet
        I 1 (basisE x₀)).mono hwsub₀)
    ((hopen x₀).inter hU) hxw Cu hCu1
    (fun s A => hRev x₀ x hxbase hxw.1 s A) N
  have hRHS := Geometry.Metric.Convergence.compL2_tower_le (I := I) gRef gRef
    (MetricCompatibility.Tensor.metricTensorField (I := I) (gSeq i t))
    (fun a y' => (trivializationAt E (TangentSpace I : M → Type _) x₀).localFrame (basisE x₀) a y')
    (((trivializationAt E (TangentSpace I : M → Type _) x₀).isLocalFrameOn_localFrame_baseSet
        I 1 (basisE x₀)).mono hwsub₀)
    ((hopen x₀).inter hU) hxw
    (fun s A => hFwd x₀ x hxbase hxw.1 s A) N
  have hmc := mcdNorm_eq_at (I := I) (gSeq i t) gRef N x
  have hmcd0 : 0 ≤ DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) N (gSeq i t) gRef x := by
    rw [hmc]
    exact Real.sqrt_nonneg _
  have hppF : Cu ^ (2 + N) * Cpp' x₀ * 2 ^ (2 + N) ≤ CppF := by
    rw [hCppFdef]
    exact Finset.single_le_sum
      (f := fun x₁ => Cu ^ (2 + N) * Cpp' x₁ * 2 ^ (2 + N))
      (fun x₁ _ => mul_nonneg (mul_nonneg hCuP0 (hpp0 x₁)) (by positivity)) hx₀F
  have hpppF : Cu ^ (2 + N) * Cppp' x₀ ≤ CpppF := by
    rw [hCpppFdef]
    exact Finset.single_le_sum
      (f := fun x₁ => Cu ^ (2 + N) * Cppp' x₁)
      (fun x₁ _ => mul_nonneg hCuP0 (hppp0 x₁)) hx₀F
  have hcompRic0 : 0 ≤ compL2 (iterCovComp (I := I)
      (fun a y' => (trivializationAt E (TangentSpace I : M → Type _) x₀).localFrame
        (basisE x₀) a y')
      (fun y' => christoffelSymbolInFrame
        (leviCivitaConnection (I := I) gRef)
        (fun a y'' => (trivializationAt E (TangentSpace I : M → Type _) x₀).localFrame
          (basisE x₀) a y'')
        (((trivializationAt E (TangentSpace I : M → Type _) x₀).isLocalFrameOn_localFrame_baseSet
            I 1 (basisE x₀)).mono hwsub₀) y')
      (frameComp0S (I := I) (metricTensorField (I := I) (gSeq i t))
        (fun a y' => (trivializationAt E (TangentSpace I : M → Type _) x₀).localFrame
          (basisE x₀) a y')) N x) :=
    compL2_nonneg _
  calc Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) gRef x (2 + N)
        (Bounds.ricCovTower (I := I) (gSeq i t) gRef N x))
      ≤ Cu ^ (2 + N) * compL2 (iterCovComp (I := I)
          (fun a y' => (trivializationAt E (TangentSpace I : M → Type _) x₀).localFrame
            (basisE x₀) a y')
          (fun y' => christoffelSymbolInFrame
            (leviCivitaConnection (I := I) gRef)
            (fun a y'' => (trivializationAt E (TangentSpace I : M → Type _) x₀).localFrame
              (basisE x₀) a y'')
            (((trivializationAt E
              (TangentSpace I : M → Type _) x₀).isLocalFrameOn_localFrame_baseSet
                I 1 (basisE x₀)).mono hwsub₀) y')
          (frameComp0S (I := I)
            (CovariantDerivative.ricciSection (I := I) (M := M)
              (leviCivitaConnection (I := I) (gSeq i t))
              (leviCivitaConnection_contMDiffCovariantDerivativeLocally
                (I := I) (M := M) (gSeq i t)))
            (fun a y' => (trivializationAt E (TangentSpace I : M → Type _) x₀).localFrame
              (basisE x₀) a y')) N x) := hLHS
    _ ≤ Cu ^ (2 + N) * (Cpp' x₀ * compL2 (iterCovComp (I := I)
          (fun a y' => (trivializationAt E (TangentSpace I : M → Type _) x₀).localFrame
            (basisE x₀) a y')
          (fun y' => christoffelSymbolInFrame
            (leviCivitaConnection (I := I) gRef)
            (fun a y'' => (trivializationAt E (TangentSpace I : M → Type _) x₀).localFrame
              (basisE x₀) a y'')
            (((trivializationAt E
              (TangentSpace I : M → Type _) x₀).isLocalFrameOn_localFrame_baseSet
                I 1 (basisE x₀)).mono hwsub₀) y')
          (frameComp0S (I := I) (metricTensorField (I := I) (gSeq i t))
            (fun a y' => (trivializationAt E (TangentSpace I : M → Type _) x₀).localFrame
              (basisE x₀) a y')) N x) + Cppp' x₀) :=
        mul_le_mul_of_nonneg_left hAN hCuP0
    _ ≤ Cu ^ (2 + N) * (Cpp' x₀ * (2 ^ (2 + N) *
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) N (gSeq i t) gRef x) + Cppp' x₀) := by
        refine mul_le_mul_of_nonneg_left ?_ hCuP0
        refine add_le_add ?_ le_rfl
        refine mul_le_mul_of_nonneg_left ?_ (hpp0 x₀)
        calc compL2 (iterCovComp (I := I)
              (fun a y' => (trivializationAt E (TangentSpace I : M → Type _) x₀).localFrame
                (basisE x₀) a y')
              (fun y' => christoffelSymbolInFrame
                (leviCivitaConnection (I := I) gRef)
                (fun a y'' => (trivializationAt E (TangentSpace I : M → Type _) x₀).localFrame
                  (basisE x₀) a y'')
                (((trivializationAt E
                  (TangentSpace I : M → Type _) x₀).isLocalFrameOn_localFrame_baseSet
                    I 1 (basisE x₀)).mono hwsub₀) y')
              (frameComp0S (I := I) (metricTensorField (I := I) (gSeq i t))
                (fun a y' => (trivializationAt E (TangentSpace I : M → Type _) x₀).localFrame
                  (basisE x₀) a y')) N x)
            ≤ 2 ^ (2 + N) * Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) gRef x (2 + N)
                (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (I := I) gRef 2
                  (MetricCompatibility.Tensor.metricTensorField (I := I) (gSeq i t)) N x)) := hRHS
          _ = 2 ^ (2 + N) * DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) N (gSeq i t) gRef x := by
              rw [hmc]
    _ = (Cu ^ (2 + N) * Cpp' x₀ * 2 ^ (2 + N)) *
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) N (gSeq i t) gRef x +
        Cu ^ (2 + N) * Cppp' x₀ := by ring
    _ ≤ CppF * DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) N (gSeq i t) gRef x + CpppF :=
        add_le_add (mul_le_mul_of_nonneg_right hppF hmcd0) hpppF

omit [Module.Finite ℝ E] [I.Boundaryless] [SigmaCompactSpace M] in
theorem ric_bound
    [Module.Finite ℝ E]
    {K U : Set M} {β ψ : Real}
    {gSeq : Nat -> Real -> SmoothRiemannianMetric I M}
    {gRef : SmoothRiemannianMetric I M}
    (hU : IsOpen U) (hKU : K ⊆ U)
    (N : Nat) (hN : 1 <= N)
    (B : Real -> Real)
    (hequiv : DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOnWindow (I := I) U β ψ gRef gSeq B)
    (Bmax : Real) (hBmax1 : 1 ≤ Bmax)
    (hBmax : ∀ t ∈ Set.Icc β ψ, B t ≤ Bmax)
    (Cg : Nat -> Real)
    (hBprev : forall r : Nat, 1 <= r -> r < N ->
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricCovDerivOrderBoundOnWindow (I := I) U β ψ gSeq gRef r (Cg r))
    (KShi : Real) (hKShi0 : 0 ≤ KShi)
    (hShi : MovingShiBoundOn (I := I) U β ψ gSeq N KShi) :
    exists Cpp Cppp : Real, 0 <= Cpp ∧ 0 <= Cppp ∧
      forall i : Nat, forall t : Real, t ∈ Set.Icc β ψ ->
        forall x : M, x ∈ K ->
          Real.sqrt
            (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) gRef x (2 + N)
              (Bounds.ricCovTower (I := I) (gSeq i t) gRef N x)) <=
            Cpp * DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) N (gSeq i t) gRef x + Cppp := by
  let coeffs := ricTowerCoeffs (Module.finrank ℝ E) N Bmax Cg KShi
  obtain ⟨hslope, hoffset⟩ :=
    ricCoeffs_nonneg (Module.finrank ℝ E) N Bmax Cg KShi hBmax1 hKShi0
  refine ⟨coeffs.slope, coeffs.offset, hslope, hoffset, ?_⟩
  intro i t ht x hx
  exact ric_tower_on (I := I) hU gRef (gSeq i t) N hN Bmax hBmax1 Cg KShi hKShi0
    (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricUniformEquivalentOn_of_le (hequiv i t ht) (hBmax t ht))
    (fun r h1 hr z hz => hBprev r h1 hr i t ht z hz)
    (fun s hs z hz => hShi s hs i t ht z hz) x (hKU hx)

noncomputable def nablaRicReal
    (gSeq : Nat → Real → SmoothRiemannianMetric I M)
    (gRef : SmoothRiemannianMetric I M) (p : Nat) :
    Nat → Real → (x : M) →
      TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) (p + 2) x :=
  fun i s x =>
    (Bounds.ricCovTower (I := I) (gSeq i s) gRef p x).domDomCongr (DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.acEquiv p)

omit [Module.Finite ℝ E] [I.Boundaryless]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
    [IsManifold I 2 M] [SigmaCompactSpace M] in
theorem nablaRicReal_normSq
    [Module.Finite ℝ E]
    (gSeq : Nat → Real → SmoothRiemannianMetric I M)
    (gRef : SmoothRiemannianMetric I M) (p i : Nat) (s : Real) (x : M) :
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) gRef x (p + 2)
        (nablaRicReal (I := I) gSeq gRef p i s x) =
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) gRef x (2 + p)
        (Bounds.ricCovTower (I := I) (gSeq i s) gRef p x) := by
  classical
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) gRef x
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) gRef x basis
      (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric
        (Idx := Fin (Module.finrank Real (TangentSpace I x)))) := by
    have h' := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal (I := I) gRef basis hON
    intro i' j'
    simpa [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric] using h' i' j'
  exact DifferentialGeometry.Geometry.Metric.TensorInner.Estimates.normSq0S_domDomCongr (I := I) gRef x basis hinv (DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.acEquiv p)
    (Bounds.ricCovTower (I := I) (gSeq i s) gRef p x)

omit [Module.Finite ℝ E] [I.Boundaryless] [SigmaCompactSpace M] in
theorem ric_bound_field_on
    [Module.Finite ℝ E]
    {U : Set M} {β ψ : Real}
    {gSeq : Nat → Real → SmoothRiemannianMetric I M}
    {gRef : SmoothRiemannianMetric I M}
    (hU : IsOpen U)
    (N : Nat) (hN : 1 ≤ N)
    (Bmax : Real) (hBmax1 : 1 ≤ Bmax)
    (hequiv : ∀ i : Nat, ∀ t ∈ Set.Icc β ψ,
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn (I := I) U gRef (gSeq i t) Bmax)
    (Cg : Nat → Real)
    (hBprev : ∀ r : Nat, 1 ≤ r → r < N →
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricCovDerivOrderBoundOnWindow (I := I) U β ψ gSeq gRef r (Cg r))
    (KShi : Real) (hKShi0 : 0 ≤ KShi)
    (hShi : MovingShiBoundOn (I := I) U β ψ gSeq N KShi) :
    ∀ i : Nat, ∀ t ∈ Set.Icc β ψ, ∀ x ∈ U,
      Real.sqrt
        (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) gRef x (N + 2)
          (nablaRicReal (I := I) gSeq gRef N i t x)) ≤
        (ricTowerCoeffs (Module.finrank Real E) N Bmax Cg KShi).slope *
            DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) N (gSeq i t) gRef x +
          (ricTowerCoeffs (Module.finrank Real E) N Bmax Cg KShi).offset := by
  intro i t ht x hx
  rw [nablaRicReal_normSq]
  exact ric_tower_on (I := I) hU gRef (gSeq i t) N hN Bmax hBmax1 Cg KShi hKShi0
    (hequiv i t ht)
    (fun r h1 hr z hz => hBprev r h1 hr i t ht z hz)
    (fun s hs z hz => hShi s hs i t ht z hz) x hx

omit [Module.Finite ℝ E] [I.Boundaryless] [SigmaCompactSpace M] in
theorem ric_bound_const
    [Module.Finite ℝ E]
    {K U : Set M}
    {gRef : SmoothRiemannianMetric I M}
    (hKc : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (N : Nat) (hN : 1 <= N)
    (Bmax : Real) (hBmax1 : 1 ≤ Bmax)
    (Cg : Nat -> Real)
    (KShi : Real) (hKShi0 : 0 ≤ KShi) :
    exists Cpp Cppp : Real, 0 <= Cpp ∧ 0 <= Cppp ∧
      forall {β ψ : Real}
        {gSeq : Nat -> Real -> SmoothRiemannianMetric I M}
        (B : Real -> Real)
        (_hequiv : DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOnWindow (I := I) U β ψ gRef gSeq B)
        (_hBmax : ∀ t ∈ Set.Icc β ψ, B t ≤ Bmax)
        (_hBprev : forall r : Nat, 1 <= r -> r < N ->
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricCovDerivOrderBoundOnWindow (I := I) U β ψ gSeq gRef r (Cg r))
        (_hShi : MovingShiBoundOn (I := I) U β ψ gSeq N KShi),
        forall i : Nat, forall s : Real, s ∈ Set.Icc β ψ ->
          forall x : M, x ∈ K ->
            Real.sqrt
              (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) gRef x (N + 2)
                (nablaRicReal (I := I) gSeq gRef N i s x)) <=
              Cpp * DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) N (gSeq i s) gRef x + Cppp := by
  obtain ⟨Cpp, Cppp, hCpp, hCppp, hfield⟩ :=
    ric_tower_const (I := I) hKc hU hKU N hN Bmax hBmax1 Cg KShi hKShi0
  refine ⟨Cpp, Cppp, hCpp, hCppp, ?_⟩
  intro β ψ gSeq B hequiv hBmax hBprev hShi i s hs x hx
  rw [nablaRicReal_normSq]
  exact hfield B hequiv hBmax hBprev hShi i s hs x hx

omit [Module.Finite ℝ E] [I.Boundaryless] [SigmaCompactSpace M] in
theorem ric_bound_field
    [Module.Finite ℝ E]
    {K U : Set M} {β ψ : Real}
    {gSeq : Nat -> Real -> SmoothRiemannianMetric I M}
    {gRef : SmoothRiemannianMetric I M}
    (hKc : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (N : Nat) (hN : 1 <= N)
    (B : Real -> Real)
    (hequiv : DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOnWindow (I := I) U β ψ gRef gSeq B)
    (Bmax : Real) (hBmax1 : 1 ≤ Bmax)
    (hBmax : ∀ t ∈ Set.Icc β ψ, B t ≤ Bmax)
    (Cg : Nat -> Real)
    (hBprev : forall r : Nat, 1 <= r -> r < N ->
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricCovDerivOrderBoundOnWindow (I := I) U β ψ gSeq gRef r (Cg r))
    (KShi : Real) (hKShi0 : 0 ≤ KShi)
    (hShi : MovingShiBoundOn (I := I) U β ψ gSeq N KShi) :
    exists Cpp Cppp : Real, 0 <= Cpp ∧ 0 <= Cppp ∧
      forall i : Nat, forall s : Real, s ∈ Set.Icc β ψ ->
        forall x : M, x ∈ K ->
          Real.sqrt
            (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) gRef x (N + 2)
              (nablaRicReal (I := I) gSeq gRef N i s x)) <=
            Cpp * DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) N (gSeq i s) gRef x + Cppp := by
  obtain ⟨Cpp, Cppp, h0, h1, hb⟩ :=
    ric_bound_const (I := I) hKc hU hKU N hN Bmax hBmax1 Cg KShi hKShi0
  exact ⟨Cpp, Cppp, h0, h1,
    hb (β := β) (ψ := ψ) (gSeq := gSeq) B hequiv hBmax hBprev hShi⟩

omit [Module.Finite ℝ E] [I.Boundaryless] [IsManifold I 2 M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
    [SigmaCompactSpace M] in
omit [IsManifold I 1 M] in
theorem normsq_evolution_of_comp
    [Module.Finite ℝ E]
    {K : Set M} {β ψ : Real}
    {gSeq : Nat -> Real -> SmoothRiemannianMetric I M}
    {gRef : SmoothRiemannianMetric I M} {p : Nat}
    {nablaRic : Nat -> Real -> (x : M) ->
      TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) (p + 2) x}
    (hev : ∀ i : Nat, ∀ x ∈ K, ∀ s ∈ Set.Icc β ψ,
      ∀ v : Fin (p + 2) → TangentSpace I x,
        HasDerivAt
          (fun r : Real => DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv (I := I) (gSeq i r) gRef p x v)
          (((-2 : Real) • nablaRic i s x) v) s) :
    Compactness.Metric.Bounds.MetricCovOrderNormSqEvolutionOn (I := I) K β ψ gSeq gRef p nablaRic := by
  intro i x hx s hs
  classical
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) gRef x
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) gRef x basis
      (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric
        (Idx := Fin (Module.finrank Real (TangentSpace I x)))) := by
    have h' := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal (I := I) gRef basis hON
    intro i' j'
    simpa [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric] using h' i' j'
  have hcomp : ∀ I0 : Fin (p + 2) → Fin (Module.finrank Real (TangentSpace I x)),
      HasDerivAt
        (fun r => TensorField.Coordinates.component0S (I := I) basis
          (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv (I := I) (gSeq i r) gRef p x) I0)
        (TensorField.Coordinates.component0S (I := I) basis
          ((-2 : Real) • nablaRic i s x) I0) s := by
    intro I0
    have happ := hev i x hx s hs (fun q => basis (I0 q))
    simpa [TensorField.Coordinates.component0S_apply] using happ
  have hU_eq : (fun r : Real => DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) p (gSeq i r) gRef x ^ 2) =
      (fun r : Real => ∑ I0 : Fin (p + 2) → Fin (Module.finrank Real (TangentSpace I x)),
        TensorField.Coordinates.component0S (I := I) basis
          (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv (I := I) (gSeq i r) gRef p x) I0 ^ 2) := by
    funext r
    have hnn := normSq0S_nonneg' (I := I) gRef x (p + 2)
      (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv (I := I) (gSeq i r) gRef p x)
    rw [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm, Real.sq_sqrt hnn,
      DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.normSq0S_identity_eq_sum_sq (I := I) gRef x (p + 2) basis hinv]
  have hders : HasDerivAt
      (fun r : Real => ∑ I0 : Fin (p + 2) → Fin (Module.finrank Real (TangentSpace I x)),
        TensorField.Coordinates.component0S (I := I) basis
          (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv (I := I) (gSeq i r) gRef p x) I0 ^ 2)
      (∑ I0 : Fin (p + 2) → Fin (Module.finrank Real (TangentSpace I x)),
        2 * TensorField.Coordinates.component0S (I := I) basis
          (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv (I := I) (gSeq i s) gRef p x) I0 *
        TensorField.Coordinates.component0S (I := I) basis
          ((-2 : Real) • nablaRic i s x) I0) s := by
    have hterms : ∀ I0 ∈ (Finset.univ :
        Finset (Fin (p + 2) → Fin (Module.finrank Real (TangentSpace I x)))),
        HasDerivAt
          (fun r => TensorField.Coordinates.component0S (I := I) basis
            (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv (I := I) (gSeq i r) gRef p x) I0 ^ 2)
          (2 * TensorField.Coordinates.component0S (I := I) basis
            (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv (I := I) (gSeq i s) gRef p x) I0 *
           TensorField.Coordinates.component0S (I := I) basis
            ((-2 : Real) • nablaRic i s x) I0) s := by
      intro I0 _
      apply ((hcomp I0).pow 2).congr_deriv
      norm_num
    have hsum := HasDerivAt.sum hterms
    have hfn : (∑ I0 : Fin (p + 2) → Fin (Module.finrank Real (TangentSpace I x)),
        fun r : Real => TensorField.Coordinates.component0S (I := I) basis
          (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv (I := I) (gSeq i r) gRef p x) I0 ^ 2) =
        (fun r : Real =>
          ∑ I0 : Fin (p + 2) → Fin (Module.finrank Real (TangentSpace I x)),
            TensorField.Coordinates.component0S (I := I) basis
              (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv (I := I) (gSeq i r) gRef p x) I0 ^ 2) := by
      funext r
      simp [Finset.sum_apply]
    rw [hfn] at hsum
    exact hsum
  refine ⟨∑ I0 : Fin (p + 2) → Fin (Module.finrank Real (TangentSpace I x)),
    2 * TensorField.Coordinates.component0S (I := I) basis
      (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv (I := I) (gSeq i s) gRef p x) I0 *
    TensorField.Coordinates.component0S (I := I) basis
      ((-2 : Real) • nablaRic i s x) I0, ?_, ?_⟩
  · rw [hU_eq]
    exact hders
  · have habs : |∑ I0 : Fin (p + 2) → Fin (Module.finrank Real (TangentSpace I x)),
        2 * TensorField.Coordinates.component0S (I := I) basis
          (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv (I := I) (gSeq i s) gRef p x) I0 *
        TensorField.Coordinates.component0S (I := I) basis
          ((-2 : Real) • nablaRic i s x) I0| ≤
        (∑ I0 : Fin (p + 2) → Fin (Module.finrank Real (TangentSpace I x)),
          TensorField.Coordinates.component0S (I := I) basis
            (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv (I := I) (gSeq i s) gRef p x) I0 ^ 2) +
        ∑ I0 : Fin (p + 2) → Fin (Module.finrank Real (TangentSpace I x)),
          TensorField.Coordinates.component0S (I := I) basis
            ((-2 : Real) • nablaRic i s x) I0 ^ 2 := by
      calc |∑ I0 : Fin (p + 2) → Fin (Module.finrank Real (TangentSpace I x)),
            2 * TensorField.Coordinates.component0S (I := I) basis
              (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv (I := I) (gSeq i s) gRef p x) I0 *
            TensorField.Coordinates.component0S (I := I) basis
              ((-2 : Real) • nablaRic i s x) I0|
          ≤ ∑ I0 : Fin (p + 2) → Fin (Module.finrank Real (TangentSpace I x)),
            |2 * TensorField.Coordinates.component0S (I := I) basis
              (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv (I := I) (gSeq i s) gRef p x) I0 *
            TensorField.Coordinates.component0S (I := I) basis
              ((-2 : Real) • nablaRic i s x) I0| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ I0 : Fin (p + 2) → Fin (Module.finrank Real (TangentSpace I x)),
            (TensorField.Coordinates.component0S (I := I) basis
              (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv (I := I) (gSeq i s) gRef p x) I0 ^ 2 +
             TensorField.Coordinates.component0S (I := I) basis
              ((-2 : Real) • nablaRic i s x) I0 ^ 2) := by
            refine Finset.sum_le_sum fun I0 _ => ?_
            refine abs_le.mpr ⟨?_, ?_⟩
            · nlinarith [sq_nonneg (TensorField.Coordinates.component0S (I := I) basis
                (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv (I := I) (gSeq i s) gRef p x) I0 +
              TensorField.Coordinates.component0S (I := I) basis
                ((-2 : Real) • nablaRic i s x) I0)]
            · nlinarith [sq_nonneg (TensorField.Coordinates.component0S (I := I) basis
                (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv (I := I) (gSeq i s) gRef p x) I0 -
              TensorField.Coordinates.component0S (I := I) basis
                ((-2 : Real) • nablaRic i s x) I0)]
        _ = (∑ I0 : Fin (p + 2) → Fin (Module.finrank Real (TangentSpace I x)),
              TensorField.Coordinates.component0S (I := I) basis
                (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv (I := I) (gSeq i s) gRef p x) I0 ^ 2) +
            ∑ I0 : Fin (p + 2) → Fin (Module.finrank Real (TangentSpace I x)),
              TensorField.Coordinates.component0S (I := I) basis
                ((-2 : Real) • nablaRic i s x) I0 ^ 2 :=
            Finset.sum_add_distrib
    have hUs : (∑ I0 : Fin (p + 2) → Fin (Module.finrank Real (TangentSpace I x)),
        TensorField.Coordinates.component0S (I := I) basis
          (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv (I := I) (gSeq i s) gRef p x) I0 ^ 2) =
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) p (gSeq i s) gRef x ^ 2 := by
      have := congrFun hU_eq s
      exact this.symm
    have hnablaSq : (∑ I0 : Fin (p + 2) → Fin (Module.finrank Real (TangentSpace I x)),
        TensorField.Coordinates.component0S (I := I) basis
          ((-2 : Real) • nablaRic i s x) I0 ^ 2) =
        (2 * Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) gRef x (p + 2)
          (nablaRic i s x))) ^ 2 := by
      have hnn := normSq0S_nonneg' (I := I) gRef x (p + 2) (nablaRic i s x)
      have hsum : (∑ I0 : Fin (p + 2) → Fin (Module.finrank Real (TangentSpace I x)),
          TensorField.Coordinates.component0S (I := I) basis
            ((-2 : Real) • nablaRic i s x) I0 ^ 2) =
          DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) gRef x (p + 2)
            ((-2 : Real) • nablaRic i s x) :=
        (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.normSq0S_identity_eq_sum_sq (I := I) gRef x (p + 2)
          basis hinv _).symm
      have hsmul : DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) gRef x (p + 2)
          ((-2 : Real) • nablaRic i s x) =
          4 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) gRef x (p + 2) (nablaRic i s x) := by
        rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.normSq0S_identity_eq_sum_sq (I := I) gRef x (p + 2) basis hinv,
          DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.normSq0S_identity_eq_sum_sq (I := I) gRef x (p + 2) basis hinv,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun I0 _ => ?_
        have hc : TensorField.Coordinates.component0S (I := I) basis
            ((-2 : Real) • nablaRic i s x) I0 =
            (-2 : Real) * TensorField.Coordinates.component0S (I := I) basis
              (nablaRic i s x) I0 := by
          rw [TensorField.Coordinates.component0S_apply, TensorField.Coordinates.component0S_apply]
          simp
        rw [hc]
        ring
      rw [hsum, hsmul, mul_pow, Real.sq_sqrt hnn]
      norm_num
    rw [hUs, hnablaSq] at habs
    exact habs

omit [Module.Finite ℝ E] [I.Boundaryless]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
    [SigmaCompactSpace M] in
theorem hevComp_of_solutions
    [Module.Finite ℝ E]
    {β ψ : Real}
    {gSeq : Nat -> Real -> SmoothRiemannianMetric I M}
    {gRef : SmoothRiemannianMetric I M} {N : Nat}
    (D : Nat -> Analysis.TimeInterval.RealTimeInterval)
    (S : (i : Nat) -> DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : ∀ i : Nat, IsSolutionOn (I := I) (S i) (D i))
    (hmet : ∀ (i : Nat) (r : Real), (S i).metric r = gSeq i r)
    (hreg : ∀ i : Nat, Set.Icc β ψ ⊆ (D i).regular)
    (hswap : ∀ i : Nat, ∀ p : ℕ, p < N →
      ∀ V : Fin (p + 2) → ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M → Type _), ∀ x₀ : M,
      FixedBaseExtDerivTimeDerivativeOnRegular (I := I) (D i).carrier (D i).regular
        ({x₀} : Set M)
        (fun r p' => (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covDerivOfField (I := I) gRef (Compactness.Metric.Solution.solutionMetricField (I := I) (S i) r) p) p'
          (fun a : Fin (p + 2) => V a p'))
        (fun r p' => (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covDerivOfField (I := I) gRef (Compactness.Metric.Solution.solutionEvolutionField (I := I) (S i) r) p) p'
          (fun a : Fin (p + 2) => V a p'))) :
    ∀ i : Nat, ∀ x, ∀ s ∈ Set.Icc β ψ,
      ∀ v : Fin (N + 2) → TangentSpace I x,
        HasDerivAt
          (fun r : Real => DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv (I := I) (gSeq i r) gRef N x v)
          (((-2 : Real) • nablaRicReal (I := I) gSeq gRef N i s x) v) s := by
  intro i x s hs v
  have h := Compactness.Metric.Solution.solutionTower_hasDerivAt (I := I) gRef (S i) (hS i) N (hswap i)
    N le_rfl s (hreg i hs) x v
  have hfun : (fun r : Real =>
      (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covDerivOfField (I := I) gRef (Compactness.Metric.Solution.solutionMetricField (I := I) (S i) r) N) x v)
      = fun r : Real => DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv (I := I) (gSeq i r) gRef N x v := by
    funext r
    simp only [Compactness.Metric.Solution.solutionMetricField, hmet i r]
    rfl
  have hsolng : Compactness.Metric.Solution.solutionRicField (I := I) (S i) s
      = CovariantDerivative.ricciSection (I := I) (M := M)
          (leviCivitaConnection (I := I) (gSeq i s))
          (leviCivitaConnection_contMDiffCovariantDerivativeLocally
            (I := I) (M := M) (gSeq i s)) := by
    simp only [Compactness.Metric.Solution.solutionRicField, hmet i s]
  have hric : Bounds.ricCovTower (I := I) (gSeq i s) gRef N
      = DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (I := I) gRef 2
          (CovariantDerivative.ricciSection (I := I) (M := M)
            (leviCivitaConnection (I := I) (gSeq i s))
            (leviCivitaConnection_contMDiffCovariantDerivativeLocally
              (I := I) (M := M) (gSeq i s))) N := rfl
  have hsec : (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covDerivOfField (I := I) gRef (Compactness.Metric.Solution.solutionRicField (I := I) (S i) s) N) x
      = nablaRicReal (I := I) gSeq gRef N i s x := by
    rw [hsolng, DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.covDerivOfField_eq_iterCov, ← hric]
    change ContinuousMultilinearMap.domDomCongr (DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.acEquiv N)
        (Bounds.ricCovTower (I := I) (gSeq i s) gRef N x)
      = nablaRicReal (I := I) gSeq gRef N i s x
    change
      (Bounds.ricCovTower (I := I) (gSeq i s) gRef N x).domDomCongr (DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.acEquiv N) =
        (Bounds.ricCovTower (I := I) (gSeq i s) gRef N x).domDomCongr (DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.acEquiv N)
    rfl
  have hval : (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covDerivOfField (I := I) gRef (Compactness.Metric.Solution.solutionEvolutionField (I := I) (S i) s) N) x v
      = ((-2 : Real) • nablaRicReal (I := I) gSeq gRef N i s x) v := by
    simp only [Compactness.Metric.Solution.solutionEvolutionField]
    rw [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covDerivOfField_smul, ContMDiffSection.coe_smul, Pi.smul_apply, hsec]
  rw [hfun, hval] at h
  exact h

omit [Module.Finite ℝ E] [I.Boundaryless] [SigmaCompactSpace M] in
theorem covOrderBound_stage_on
    [Module.Finite ℝ E]
    {U : Set M} {β ψ t0 : Real}
    {gSeq : Nat → Real → SmoothRiemannianMetric I M}
    {gRef : SmoothRiemannianMetric I M}
    (hU : IsOpen U)
    (N : Nat) (hN : 1 ≤ N)
    (Bmax : Real) (hBmax1 : 1 ≤ Bmax)
    (hequiv : ∀ i : Nat, ∀ t ∈ Set.Icc β ψ,
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn (I := I) U gRef (gSeq i t) Bmax)
    (Cg : Nat → Real)
    (hBprev : ∀ r : Nat, 1 ≤ r → r < N →
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricCovDerivOrderBoundOnWindow (I := I) U β ψ gSeq gRef r (Cg r))
    (KShi : Real) (hKShi0 : 0 ≤ KShi)
    (hShi : MovingShiBoundOn (I := I) U β ψ gSeq N KShi)
    (ht0 : t0 ∈ Set.Icc β ψ)
    (hevComp : ∀ i : Nat, ∀ x ∈ U, ∀ s ∈ Set.Icc β ψ,
      ∀ v : Fin (N + 2) → TangentSpace I x,
        HasDerivAt
          (fun r : Real => DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv (I := I) (gSeq i r) gRef N x v)
          (((-2 : Real) • nablaRicReal (I := I) gSeq gRef N i s x) v) s)
    (initialC : Real) (hinitC0 : 0 ≤ initialC)
    (hinit : ∀ i : Nat, ∀ x ∈ U,
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) N (gSeq i t0) gRef x ≤ initialC)
    (timeRadius : Real)
    (htime : ∀ t ∈ Set.Icc β ψ, |t - t0| ≤ timeRadius) :
    DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricCovDerivOrderBoundOnWindow (I := I) U β ψ gSeq gRef N
      (Compactness.Metric.Bounds.metricCovOrderEvolutionConstant
        (ricTowerCoeffs (Module.finrank Real E) N Bmax Cg KShi).slope
        (ricTowerCoeffs (Module.finrank Real E) N Bmax Cg KShi).offset
        timeRadius initialC) := by
  have hcoeff := ricCoeffs_nonneg (Module.finrank Real E) N Bmax Cg KShi
    hBmax1 hKShi0
  exact Compactness.Metric.Bounds.metricCovOrderWindow_of_evolution (I := I)
    { t0_mem := ht0
      nablaRic := nablaRicReal (I := I) gSeq gRef N
      normsq_evolution := normsq_evolution_of_comp (I := I) hevComp
      Cpp := (ricTowerCoeffs (Module.finrank Real E) N Bmax Cg KShi).slope
      Cppp := (ricTowerCoeffs (Module.finrank Real E) N Bmax Cg KShi).offset
      Cpp_nonneg := hcoeff.1
      Cppp_nonneg := hcoeff.2
      ric_bound := ric_bound_field_on (I := I) hU N hN Bmax hBmax1 hequiv
        Cg hBprev KShi hKShi0 hShi
      initialC := initialC
      initialC_nonneg := hinitC0
      initial_bound := hinit
      timeRadius := timeRadius
      time_abs_le := htime }

omit [Module.Finite ℝ E] [I.Boundaryless] [SigmaCompactSpace M] in
theorem covOrderBound_stage
    [Module.Finite ℝ E]
    {K U : Set M} {β ψ t0 : Real}
    {gSeq : Nat -> Real -> SmoothRiemannianMetric I M}
    {gRef : SmoothRiemannianMetric I M}
    (hKc : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (N : Nat) (hN : 1 <= N)
    (B : Real -> Real)
    (hequiv : DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOnWindow (I := I) U β ψ gRef gSeq B)
    (Bmax : Real) (hBmax1 : 1 ≤ Bmax)
    (hBmax : ∀ t ∈ Set.Icc β ψ, B t ≤ Bmax)
    (Cg : Nat -> Real)
    (hBprev : forall r : Nat, 1 <= r -> r < N ->
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricCovDerivOrderBoundOnWindow (I := I) U β ψ gSeq gRef r (Cg r))
    (KShi : Real) (hKShi0 : 0 ≤ KShi)
    (hShi : MovingShiBoundOn (I := I) U β ψ gSeq N KShi)
    (ht0 : t0 ∈ Set.Icc β ψ)
    (hevComp : ∀ i : Nat, ∀ x ∈ K, ∀ s ∈ Set.Icc β ψ,
      ∀ v : Fin (N + 2) → TangentSpace I x,
        HasDerivAt
          (fun r : Real => DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv (I := I) (gSeq i r) gRef N x v)
          (((-2 : Real) • nablaRicReal (I := I) gSeq gRef N i s x) v) s)
    (initialC : Real) (hinitC0 : 0 ≤ initialC)
    (hinit : forall i : Nat, forall x : M, x ∈ K ->
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) N (gSeq i t0) gRef x <= initialC)
    (timeRadius : Real)
    (htime : forall t : Real, t ∈ Set.Icc β ψ -> |t - t0| <= timeRadius) :
    exists Cw : Real,
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricCovDerivOrderBoundOnWindow (I := I) K β ψ gSeq gRef N Cw := by
  obtain ⟨Cpp, Cppp, hpp0, hppp0, hfield⟩ := ric_bound_field (I := I) hKc hU hKU
    N hN B hequiv Bmax hBmax1 hBmax Cg hBprev KShi hKShi0 hShi
  refine ⟨Compactness.Metric.Bounds.metricCovOrderEvolutionConstant Cpp Cppp timeRadius initialC, ?_⟩
  exact Compactness.Metric.Bounds.metricCovOrderWindow_of_evolution (I := I)
    { t0_mem := ht0
      nablaRic := nablaRicReal (I := I) gSeq gRef N
      normsq_evolution := normsq_evolution_of_comp (I := I) hevComp
      Cpp := Cpp
      Cppp := Cppp
      Cpp_nonneg := hpp0
      Cppp_nonneg := hppp0
      ric_bound := hfield
      initialC := initialC
      initialC_nonneg := hinitC0
      initial_bound := hinit
      timeRadius := timeRadius
      time_abs_le := htime }

omit [Module.Finite ℝ E] [I.Boundaryless] [SigmaCompactSpace M] in
theorem covOrderBound_tower
    [Module.Finite ℝ E]
    {K U : Set M} {β ψ t0 : Real}
    {gSeq : Nat -> Real -> SmoothRiemannianMetric I M}
    {gRef : SmoothRiemannianMetric I M}
    (hKc : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (N : Nat)
    (B : Real -> Real)
    (hequiv : DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOnWindow (I := I) U β ψ gRef gSeq B)
    (Bmax : Real) (hBmax1 : 1 ≤ Bmax)
    (hBmax : ∀ t ∈ Set.Icc β ψ, B t ≤ Bmax)
    (KShi : Real) (hKShi0 : 0 ≤ KShi)
    (hShi : MovingShiBoundOn (I := I) U β ψ gSeq N KShi)
    (ht0 : t0 ∈ Set.Icc β ψ)
    (hev : ∀ r : Nat, 1 ≤ r → r ≤ N → ∀ i : Nat, ∀ x ∈ U, ∀ s ∈ Set.Icc β ψ,
      ∀ v : Fin (r + 2) → TangentSpace I x,
        HasDerivAt
          (fun r' : Real => DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv (I := I) (gSeq i r') gRef r x v)
          (((-2 : Real) • nablaRicReal (I := I) gSeq gRef r i s x) v) s)
    (initialC : Nat -> Real) (hinitC0 : ∀ r : Nat, 0 ≤ initialC r)
    (hinit : ∀ r : Nat, 1 ≤ r → r ≤ N → ∀ i : Nat, ∀ x ∈ U,
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) r (gSeq i t0) gRef x <= initialC r)
    (timeRadius : Real)
    (htime : forall t : Real, t ∈ Set.Icc β ψ -> |t - t0| <= timeRadius) :
    ∀ r : Nat, 1 ≤ r → r ≤ N →
      exists Cw : Real,
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricCovDerivOrderBoundOnWindow (I := I) K β ψ gSeq gRef r Cw := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  suffices hmain : ∀ r : Nat, 1 ≤ r → r ≤ N →
      ∀ K' : Set M, IsCompact K' → ∀ U' : Set M, IsOpen U' → K' ⊆ U' → U' ⊆ U →
        exists Cw : Real,
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricCovDerivOrderBoundOnWindow (I := I) K' β ψ gSeq gRef r Cw by
    intro r h1 hrN
    exact hmain r h1 hrN K hKc U hU hKU (subset_refl U)
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ihr =>
    intro h1 hrN K' hK'c U' hU' hK'U' hU'U
    obtain ⟨L, hLc, hKL, hLU⟩ := exists_compact_between hK'c hU' hK'U'
    have hLsubU : (interior L : Set M) ⊆ U := fun x hx =>
      hU'U (hLU (interior_subset hx))
    have hex : ∀ q : Nat, ∃ Cq : Real, 1 ≤ q → q < r →
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricCovDerivOrderBoundOnWindow (I := I) (interior L) β ψ gSeq gRef q Cq := by
      intro q
      by_cases hq : 1 ≤ q ∧ q < r
      · obtain ⟨Cq, hCq⟩ := ihr q hq.2 hq.1 (le_trans (le_of_lt hq.2) hrN)
          L hLc U' hU' hLU hU'U
        exact ⟨Cq, fun _ _ =>
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovOrderWindow_mono (I := I) interior_subset hCq⟩
      · exact ⟨0, fun ha hb => absurd ⟨ha, hb⟩ hq⟩
    choose Cg hCg using hex
    exact covOrderBound_stage (I := I) hK'c isOpen_interior hKL r h1 B
      (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricUniformEquivalentOnWindow_mono (I := I) hLsubU hequiv)
      Bmax hBmax1 hBmax Cg
      (fun q hq1 hqr => hCg q hq1 hqr)
      KShi hKShi0
      (fun s hs i t ht x hx => hShi s (le_trans hs hrN) i t ht x (hLsubU hx))
      ht0
      (fun i x hx s hs v => hev r h1 hrN i x (hU'U (hK'U' hx)) s hs v)
      (initialC r) (hinitC0 r)
      (fun i x hx => hinit r h1 hrN i x (hU'U (hK'U' hx)))
      timeRadius htime

omit [Module.Finite ℝ E] [SigmaCompactSpace M] in
theorem covOrderBound_of_solution
    [Module.Finite ℝ E]
    {K U : Set M} {β ψ t0 : Real}
    {gSeq : Nat -> Real -> SmoothRiemannianMetric I M}
    {gRef : SmoothRiemannianMetric I M}
    (hKc : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (N : Nat)
    (D : Nat -> Analysis.TimeInterval.RealTimeInterval)
    (S : (i : Nat) -> DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : ∀ i : Nat, IsSolutionOn (I := I) (S i) (D i))
    (hmet : ∀ (i : Nat) (r : Real), (S i).metric r = gSeq i r)
    (hreg : ∀ i : Nat, Set.Icc β ψ ⊆ (D i).regular)
    (B : Real -> Real)
    (hequiv : DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOnWindow (I := I) U β ψ gRef gSeq B)
    (Bmax : Real) (hBmax1 : 1 ≤ Bmax)
    (hBmax : ∀ t ∈ Set.Icc β ψ, B t ≤ Bmax)
    (KShi : Real) (hKShi0 : 0 ≤ KShi)
    (hShi : MovingShiBoundOn (I := I) U β ψ gSeq N KShi)
    (ht0 : t0 ∈ Set.Icc β ψ)
    (hDreg : ∀ i : Nat, ∀ {t : Real}, t ∈ (D i).regular → (D i).regular ∈ 𝓝 t)
    (initialC : Nat -> Real) (hinitC0 : ∀ r : Nat, 0 ≤ initialC r)
    (hinit : ∀ r : Nat, 1 ≤ r → r ≤ N → ∀ i : Nat, ∀ x ∈ U,
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) r (gSeq i t0) gRef x <= initialC r)
    (timeRadius : Real)
    (htime : forall t : Real, t ∈ Set.Icc β ψ -> |t - t0| <= timeRadius) :
    ∀ r : Nat, 1 ≤ r → r ≤ N →
      exists Cw : Real,
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricCovDerivOrderBoundOnWindow (I := I) K β ψ gSeq gRef r Cw := by
  refine covOrderBound_tower (I := I) hKc hU hKU N B hequiv Bmax hBmax1 hBmax
    KShi hKShi0 hShi ht0 ?_ initialC hinitC0 hinit timeRadius htime
  intro r h1 hrN i x _hx
  exact hevComp_of_solutions (I := I) D S hS hmet hreg
    (fun j p hp V x₀ =>
      Compactness.Metric.Solution.solutionTowerSwap_regularity (I := I) gRef (S j) (hS j) N (hDreg j)
        p (lt_of_lt_of_le hp hrN) V x₀) i x


end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci

section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [VectorBundle Real E (TangentSpace I : M → Type _)]
variable [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem cov_order_stage_bound
    [Module.Finite ℝ E]
    {K U : Set M} {gRef : SmoothRiemannianMetric I M}
    (hKc : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (N : Nat) (hN : 1 ≤ N)
    (Bmax : Real) (hBmax1 : 1 ≤ Bmax)
    (Cg : Nat → Real)
    (KShi : Real) (hKShi0 : 0 ≤ KShi)
    (initialC : Real) (hinitC0 : 0 ≤ initialC)
    (timeRadius : Real) :
    ∃ Cw : Real,
      ∀ {β ψ t0 : Real}
        {gSeq : Nat → Real → SmoothRiemannianMetric I M}
        (B : Real → Real)
        (_hequiv : DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOnWindow (I := I) U β ψ gRef gSeq B)
        (_hBmax : ∀ t ∈ Set.Icc β ψ, B t ≤ Bmax)
        (_hBprev : ∀ r : Nat, 1 ≤ r → r < N →
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricCovDerivOrderBoundOnWindow (I := I) U β ψ gSeq gRef r (Cg r))
        (_hShi : MovingShiBoundOn (I := I) U β ψ gSeq N KShi)
        (_ht0 : t0 ∈ Set.Icc β ψ)
        (_hevComp : ∀ i : Nat, ∀ x ∈ K, ∀ s ∈ Set.Icc β ψ,
          ∀ v : Fin (N + 2) → TangentSpace I x,
            HasDerivAt
              (fun r : Real => DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv (I := I) (gSeq i r) gRef N x v)
              (((-2 : Real) • nablaRicReal (I := I) gSeq gRef N i s x) v) s)
        (_hinit : ∀ i : Nat, ∀ x : M, x ∈ K →
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) N (gSeq i t0) gRef x ≤ initialC)
        (_htime : ∀ t : Real, t ∈ Set.Icc β ψ → |t - t0| ≤ timeRadius),
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricCovDerivOrderBoundOnWindow (I := I) K β ψ gSeq gRef N Cw := by
  obtain ⟨Cpp, Cppp, hCpp, hCppp, hfield⟩ :=
    ric_bound_const (I := I) hKc hU hKU N hN Bmax hBmax1 Cg KShi hKShi0
  refine ⟨Compactness.Metric.Bounds.metricCovOrderEvolutionConstant Cpp Cppp timeRadius initialC, ?_⟩
  intro β ψ t0 gSeq B hequiv hBmax hBprev hShi ht0 hevComp hinit htime
  exact Compactness.Metric.Bounds.metricCovOrderWindow_of_evolution (I := I)
    { t0_mem := ht0
      nablaRic := nablaRicReal (I := I) gSeq gRef N
      normsq_evolution := normsq_evolution_of_comp (I := I) hevComp
      Cpp := Cpp
      Cppp := Cppp
      Cpp_nonneg := hCpp
      Cppp_nonneg := hCppp
      ric_bound := hfield B hequiv hBmax hBprev hShi
      initialC := initialC
      initialC_nonneg := hinitC0
      initial_bound := hinit
      timeRadius := timeRadius
      time_abs_le := htime }

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem cov_order_tower_bound
    [Module.Finite ℝ E]
    {K U : Set M} {gRef : SmoothRiemannianMetric I M}
    (hKc : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (N : Nat)
    (Bmax : Real) (hBmax1 : 1 ≤ Bmax)
    (KShi : Real) (hKShi0 : 0 ≤ KShi)
    (initialC : Nat → Real) (hinitC0 : ∀ r : Nat, 0 ≤ initialC r)
    (timeRadius : Real) :
    ∀ r : Nat, 1 ≤ r → r ≤ N →
      ∃ Cw : Real,
        ∀ {β ψ t0 : Real}
          {gSeq : Nat → Real → SmoothRiemannianMetric I M}
          (B : Real → Real)
          (_hequiv : DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOnWindow (I := I) U β ψ gRef gSeq B)
          (_hBmax : ∀ t ∈ Set.Icc β ψ, B t ≤ Bmax)
          (_hShi : MovingShiBoundOn (I := I) U β ψ gSeq N KShi)
          (_ht0 : t0 ∈ Set.Icc β ψ)
          (_hev : ∀ q : Nat, 1 ≤ q → q ≤ N →
            ∀ i : Nat, ∀ x ∈ U, ∀ s ∈ Set.Icc β ψ,
              ∀ v : Fin (q + 2) → TangentSpace I x,
                HasDerivAt
                  (fun r' : Real => DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv (I := I) (gSeq i r') gRef q x v)
                  (((-2 : Real) • nablaRicReal (I := I) gSeq gRef q i s x) v) s)
          (_hinit : ∀ q : Nat, 1 ≤ q → q ≤ N →
            ∀ i : Nat, ∀ x ∈ U,
              DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q (gSeq i t0) gRef x ≤ initialC q)
          (_htime : ∀ t : Real, t ∈ Set.Icc β ψ → |t - t0| ≤ timeRadius),
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricCovDerivOrderBoundOnWindow (I := I) K β ψ gSeq gRef r Cw := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let Stable := fun (K' : Set M) (r : Nat) (Cw : Real) =>
    ∀ {β ψ t0 : Real}
      {gSeq : Nat → Real → SmoothRiemannianMetric I M}
      (B : Real → Real)
      (_hequiv : DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOnWindow (I := I) U β ψ gRef gSeq B)
      (_hBmax : ∀ t ∈ Set.Icc β ψ, B t ≤ Bmax)
      (_hShi : MovingShiBoundOn (I := I) U β ψ gSeq N KShi)
      (_ht0 : t0 ∈ Set.Icc β ψ)
      (_hev : ∀ q : Nat, 1 ≤ q → q ≤ N →
        ∀ i : Nat, ∀ x ∈ U, ∀ s ∈ Set.Icc β ψ,
          ∀ v : Fin (q + 2) → TangentSpace I x,
            HasDerivAt
              (fun r' : Real => DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv (I := I) (gSeq i r') gRef q x v)
              (((-2 : Real) • nablaRicReal (I := I) gSeq gRef q i s x) v) s)
      (_hinit : ∀ q : Nat, 1 ≤ q → q ≤ N →
        ∀ i : Nat, ∀ x ∈ U,
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q (gSeq i t0) gRef x ≤ initialC q)
      (_htime : ∀ t : Real, t ∈ Set.Icc β ψ → |t - t0| ≤ timeRadius),
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricCovDerivOrderBoundOnWindow (I := I) K' β ψ gSeq gRef r Cw
  have hmain : ∀ r : Nat, 1 ≤ r → r ≤ N →
      ∀ K' : Set M, IsCompact K' →
        ∀ U' : Set M, IsOpen U' → K' ⊆ U' → U' ⊆ U →
          ∃ Cw : Real, Stable K' r Cw := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ihr =>
      intro h1 hrN K' hK'c U' hU' hK'U' hU'U
      obtain ⟨L, hLc, hKL, hLU⟩ := exists_compact_between hK'c hU' hK'U'
      have hLsubU : (interior L : Set M) ⊆ U := fun x hx =>
        hU'U (hLU (interior_subset hx))
      have hex : ∀ q : Nat, ∃ Cq : Real, 1 ≤ q → q < r → Stable L q Cq := by
        intro q
        by_cases hq : 1 ≤ q ∧ q < r
        · obtain ⟨Cq, hCq⟩ := ihr q hq.2 hq.1 (le_trans (le_of_lt hq.2) hrN)
            L hLc U' hU' hLU hU'U
          exact ⟨Cq, fun _ _ => hCq⟩
        · exact ⟨0, fun ha hb => absurd ⟨ha, hb⟩ hq⟩
      choose Cg hCg using hex
      obtain ⟨Cw, hCw⟩ := cov_order_stage_bound (I := I) hK'c isOpen_interior hKL
        r h1 Bmax hBmax1 Cg KShi hKShi0 (initialC r) (hinitC0 r) timeRadius
      refine ⟨Cw, ?_⟩
      dsimp only [Stable]
      intro β ψ t0 gSeq B hequiv hBmax hShi ht0 hev hinit htime
      exact hCw B
        (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricUniformEquivalentOnWindow_mono (I := I) hLsubU hequiv)
        hBmax
        (fun q hq1 hqr => DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovOrderWindow_mono (I := I) interior_subset
          (hCg q hq1 hqr B hequiv hBmax hShi ht0 hev hinit htime))
        (fun s hs i t ht x hx => hShi s (le_trans hs hrN) i t ht x (hLsubU hx))
        ht0
        (fun i x hx s hs v => hev r h1 hrN i x (hU'U (hK'U' hx)) s hs v)
        (fun i x hx => hinit r h1 hrN i x (hU'U (hK'U' hx)))
        htime
  intro r h1 hrN
  simpa only [Stable] using hmain r h1 hrN K hKc U hU hKU (subset_refl U)


end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci

end
