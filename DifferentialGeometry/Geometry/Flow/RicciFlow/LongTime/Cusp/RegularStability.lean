module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.InteriorImmersion
public import DifferentialGeometry.Geometry.MinimalSurface.Variation.MorreyStabilityInequality
public import DifferentialGeometry.Topology.SigmaCompactOpen

@[expose] public section

set_option autoImplicit false
noncomputable section

open Bundle Filter Manifold Set TopologicalSpace MeasureTheory
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.MinimalSurface
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff Topology

local notation "D" => TopologicalSpace.Opens.mk (Metric.ball (0 : ℂ) 1) Metric.isOpen_ball

private local instance : MeasurableSpace D := borel D
private local instance : BorelSpace D := ⟨rfl⟩

namespace DifferentialGeometry.RicciFlow.LongTime

local instance RegularStability.leviCivitaConnection_isContMDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [BoundarylessManifold I M] (g : SmoothRiemannianMetric I M) :
    CovariantDerivative.ContMDiffCovariantDerivative
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g) ∞ :=
  DifferentialGeometry.Geometry.Connection.LeviCivita_isContMDiff (I := I) g

universe u

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
  {cores : PersistentHyperbolicCores F K}

theorem PrescribedCuspMeridianTop.exists_regular_stability_inequality
    (M : PrescribedCuspMeridianTop cores) (tmin : ℝ) :
    ∃ T₀ : ℝ, M.exterior.start ≤ T₀ ∧ ∀ (T : ℝ) (_ : T₀ ≤ T) (t : ℝ) (_ : T ≤ t),
      ∃ (U : Opens (postStage F.observation t).Carrier) (G : SmoothRiemannianMetric (𝓡 3) U)
        (γU : freeLoop U) (q : C(closedDisk, U)) (Q : ℂ → U)
        (hQ : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ (fun p : D => Q p))
        (hQi : ∀ p : D, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun p : D => Q p) p)),
        IsMorreyDisk G γU q ∧ SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Q ∧
        ∀ (ν : ∀ p : D, TangentSpace (𝓡 3) (Q p))
          (_ : ContMDiff 𝓘(ℝ, ℂ) ((𝓡 3).tangent) ∞
            (fun p : D => (⟨Q p, ν p⟩ : TangentBundle (𝓡 3) U)))
          (_ : ∀ p : D, G.inner (Q p) (ν p) (ν p) = 1)
          (_ : ∀ (p : D) (v : ℂ), G.inner (Q p) (ν p)
            (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun r : D => Q r) p v) = 0)
          (φ : D → ℝ) (_ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ φ) (_ : HasCompactSupport φ)
          (b : ∀ p : D, Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) p))
          (_ : ∀ (p : D) (i j : Fin 2),
            (G.pullback (fun r : D => Q r) hQ hQi).inner p (b p i) (b p j) =
              if i = j then 1 else 0),
          let gN := G.pullback (fun r : D => Q r) hQ hQi
          let μ := riemannianVolumeMeasure (I := 𝓘(ℝ, ℂ)) (M := D) gN
          let J : D → ℝ := fun p =>
            let II := secondFundamentalFormAmbientAt gN G (fun r : D => Q r) p
            gN.inner p (gradFun gN φ p) (gradFun gN φ p) -
              φ p ^ 2 * ((∑ i : Fin 2, G.inner (Q p) ((riemannOp (leviCivitaConnection G) (Q p)) (ν p)
                  (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) Q p (b p i)) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) Q p (b p i)))
                  (ν p)) +
                ∑ i : Fin 2, ∑ j : Fin 2, G.inner (Q p) (II (b p i) (b p j)) (II (b p i) (b p j)))
          Integrable J μ ∧ 0 ≤ ∫ p : D, J p ∂μ := by
  obtain ⟨a, ha, T₀, h₀, -, -, hH⟩ :=
    M.exists_eventual_confined_morrey_disk_interior_immersion tmin
  refine ⟨T₀, h₀, fun T h t ht => ?_⟩
  obtain ⟨ρ, hρ, hreg, -, -, γU, q, -, hsm, hMor, hrange, -, hneg, -, -, -, ⟨Q, hQ⟩, hinj⟩ :=
    hH T h t ht
  have hd3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hQs := hQ.contMDiff_unitBall
  have hQi := injective_mfderiv_unitBall (hinj Q hQ)
  refine ⟨_, _, γU, q, Q, hQs, hQi, hMor, hQ, ?_⟩
  intro ν hν hunit hnormal φ hφ hφc b hb
  have hW : Set.range q ⊆ Subtype.val ⁻¹' {x | ρ x ≤ 0} := by
    rintro _ ⟨z, rfl⟩
    have h1 := hrange ⟨z, rfl⟩
    rw [hreg] at h1
    exact h1
  have hint : ∀ p ∈ Metric.ball (0 : ℂ) 1, Q p ∈ interior (Subtype.val ⁻¹' {x | ρ x ≤ 0}) := by
    intro p hp
    have hpc : p ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall hp
    have hn := hneg ⟨p, hpc⟩ (by simpa only [Metric.mem_ball, dist_zero_right] using hp)
    have hQp : Q p = q ⟨p, hpc⟩ := hQ.1 ⟨p, hpc⟩
    rw [mem_interior]
    refine ⟨Subtype.val ⁻¹' {x | ρ x < 0}, fun x hx => le_of_lt (show ρ x < 0 from hx),
      isOpen_lt (hρ.continuous.comp continuous_subtype_val) continuous_const, ?_⟩
    rw [hQp]
    exact hn
  exact hMor.stability_inequality_regular hd3 hsm hQ _ hW D subset_rfl hQs hQi hint
    ν hν hunit hnormal φ hφ hφc b hb

end DifferentialGeometry.RicciFlow.LongTime

end
