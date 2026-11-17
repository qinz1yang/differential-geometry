module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Geometry.Hyperbolic.Hyperboloid.CoveringIsometry
public import DifferentialGeometry.Geometry.Hyperbolic.Hyperboloid.IsometrySmooth
public import DifferentialGeometry.Topology.Covering.Smooth.Descent
public import DifferentialGeometry.Geometry.Hyperbolic.FiniteVolumeModel
public import DifferentialGeometry.Geometry.Metric.Pullback.Local

@[expose] public section

noncomputable section

open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Hyperbolic

universe u

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ V H} {J : ModelWithCorners ℝ W H'}
  {M N : Type*} [PseudoEMetricSpace M] [PseudoEMetricSpace N]
  [ChartedSpace H M] [ChartedSpace H' N]

theorem contMDiff_isometryEquiv_of_covering {n : ℕ∞ω}
    (q : Hyperboloid E → M) (p : Hyperboloid F → N)
    (hq : IsCoveringMap q) (hp : IsCoveringMap p)
    (hqs : Function.Surjective q) (hps : Function.Surjective p)
    (hqball : ∀ x r, 0 < r → q '' Metric.ball x r = Metric.eball (q x) (ENNReal.ofReal r))
    (hpball : ∀ x r, 0 < r → p '' Metric.ball x r = Metric.eball (p x) (ENNReal.ofReal r))
    (hqd : IsLocalDiffeomorph 𝓘(ℝ, E) I n q) (hpd : ContMDiff 𝓘(ℝ, F) J n p)
    (a : M ≃ᵢ N) : ContMDiff I J n a := by
  let _ : ContractibleSpace (Hyperboloid E) := Hyperboloid.spaceHomeomorph.contractibleSpace
  let _ : LocallyPathConnectedSpace (Hyperboloid E) :=
    (Hyperboloid.spaceHomeomorph (E := E)).symm.locallyPathConnectedSpace
  let u : C(Hyperboloid E, N) := (a : C(M, N)).comp ⟨q, hq.continuous⟩
  obtain ⟨y₀, hy₀⟩ := hps (u Hyperboloid.origin)
  obtain ⟨f, ⟨_, hproj⟩, _⟩ := hp.existsUnique_continuousMap_lifts u Hyperboloid.origin y₀ hy₀
  have hcomm (x : Hyperboloid E) : p (f x) = a (q x) := congrFun hproj x
  obtain ⟨e, he⟩ := Hyperboloid.exists_isometryEquiv_eq_lift q p hq hp hqball hpball a f hcomm
  have hecomm (x : Hyperboloid E) : p (e x) = a (q x) := by rw [he]; exact hcomm x
  exact IsometryEquiv.contMDiff_of_covering (E := E) (F := F) (V := V) (W := W)
    (I := I) (J := J) q p hq hp hqs hqd hpd a e
    (Hyperboloid.contMDiff_isometryEquiv e) hecomm


theorem inner_mfderiv_symm (H H' : FiniteVolumeHyperbolicModel.{u})
    (e : H.Carrier ≃ H'.Carrier) (he : ContMDiff (𝓡 3) (𝓡 3) ∞ e)
    (he' : ContMDiff (𝓡 3) (𝓡 3) ∞ e.symm)
    (hiso : ∀ p, localPullInner H'.metric e p = H.metric.inner p)
    (y : H'.Carrier) (a b : TangentSpace (𝓡 3) y) :
    H.metric.inner (e.symm y) (mfderiv (𝓡 3) (𝓡 3) e.symm y a)
      (mfderiv (𝓡 3) (𝓡 3) e.symm y b) = H'.metric.inner y a b := by
  have hinf : (∞ : WithTop ℕ∞) ≠ 0 := by decide
  have hcomp : ∀ c : TangentSpace (𝓡 3) y,
      mfderiv (𝓡 3) (𝓡 3) e (e.symm y) (mfderiv (𝓡 3) (𝓡 3) e.symm y c) = c := by
    intro c
    have h1 := mfderiv_comp_apply (I := 𝓡 3) (I' := 𝓡 3) (I'' := 𝓡 3) y
      ((he (e.symm y)).mdifferentiableAt hinf) ((he' y).mdifferentiableAt hinf) (v := c)
    have h2 : (e ∘ e.symm) = id := funext e.apply_symm_apply
    rw [← h1, h2, mfderiv_id]
    rfl
  have key := congrArg (fun L => L (mfderiv (𝓡 3) (𝓡 3) e.symm y a)
    (mfderiv (𝓡 3) (𝓡 3) e.symm y b)) (hiso (e.symm y))
  simp only [localPullInner_apply, hcomp] at key
  rw [← key]
  have hy : e (e.symm y) = y := e.apply_symm_apply y
  have hgen : ∀ z : H'.Carrier, z = y → H'.metric.inner z a b = H'.metric.inner y a b := by
    rintro z rfl; rfl
  exact hgen _ hy

theorem localPullInner_comp_isometry_target {Hs : FiniteVolumeHyperbolicModel.{u}}
    (H H' : FiniteVolumeHyperbolicModel.{u}) (e : H.Carrier ≃ H'.Carrier)
    (he : ContMDiff (𝓡 3) (𝓡 3) ∞ e) (he' : ContMDiff (𝓡 3) (𝓡 3) ∞ e.symm)
    (hiso : ∀ p, localPullInner H'.metric e p = H.metric.inner p)
    (U : TopologicalSpace.Opens Hs.Carrier) (f : Hs.Carrier → H'.Carrier)
    (hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U) (q : Hs.Carrier) (hq : q ∈ U) :
    localPullInner (I := 𝓡 3) H.metric (fun z => e.symm (f z)) q =
      localPullInner (I := 𝓡 3) H'.metric f q := by
  have hinf : (∞ : WithTop ℕ∞) ≠ 0 := by decide
  ext v w
  rw [localPullInner_apply, localPullInner_apply]
  have hfq : MDifferentiableAt (𝓡 3) (𝓡 3) f q :=
    (hf.contMDiffAt (U.isOpen.mem_nhds hq)).mdifferentiableAt hinf
  have hcomp : ∀ c : TangentSpace (𝓡 3) q,
      mfderiv (𝓡 3) (𝓡 3) (fun z => e.symm (f z)) q c =
        mfderiv (𝓡 3) (𝓡 3) e.symm (f q) (mfderiv (𝓡 3) (𝓡 3) f q c) := fun c =>
    mfderiv_comp_apply (I := 𝓡 3) (I' := 𝓡 3) (I'' := 𝓡 3) q
      ((he' (f q)).mdifferentiableAt hinf) hfq (v := c)
  rw [hcomp v, hcomp w]
  exact inner_mfderiv_symm H H' e he he' hiso (f q) _ _

end DifferentialGeometry.Geometry.Hyperbolic
