module

public import DelaunayDirect.GPMotion.InfinitesimalRigidity
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion

open scoped Classical

section Sites

variable {ι : Type*} {p : ι → Pt} {i j k : ι}

def similarityGenerators (p : ι → Pt) : Fin 4 → ι → Pt :=
  ![fun _ => !₂[1, 0], fun _ => !₂[0, 1], quarterTurn ∘ p, p]

theorem sum_smul_similarityGenerators (p : ι → Pt) (a : Fin 4 → ℝ) :
    ∑ k, a k • similarityGenerators p k =
      rigidVelocity p !₂[a 0, a 1] (a 2) + a 3 • p := by
  rw [Fin.sum_univ_four]
  funext i
  change a 0 • (!₂[1, 0] : Pt) + a 1 • !₂[0, 1] + a 2 • quarterTurn (p i) + a 3 • p i =
    !₂[a 0, a 1] + a 2 • quarterTurn (p i) + a 3 • p i
  rw [add_left_inj, add_left_inj]
  ext r
  fin_cases r <;> simp

theorem mem_span_similarityGenerators_iff {w : ι → Pt} :
    w ∈ Submodule.span ℝ (Set.range (similarityGenerators p)) ↔
      ∃ (t : Pt) (ω ρ : ℝ), w = rigidVelocity p t ω + ρ • p := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨_, _, _, sum_smul_similarityGenerators p a⟩
  · rintro ⟨t, ω, ρ, rfl⟩
    refine ⟨![t 0, t 1, ω, ρ], ?_⟩
    rw [sum_smul_similarityGenerators]
    change rigidVelocity p !₂[t 0, t 1] ω + ρ • p = _
    have ht : (!₂[t 0, t 1] : Pt) = t := by ext r; fin_cases r <;> rfl
    rw [ht]

variable [Fintype ι]

theorem logLengthRate_similarity (h : p i ≠ p j) (t : Pt) (ω ρ : ℝ) :
    logLengthRate p i j (rigidVelocity p t ω + ρ • p) = ρ := by
  rw [logLengthRate_eq_iff_perp_sub_smul h, add_sub_cancel_right, inner_rigidVelocity_sub]

theorem angleRate_similarity (hn : ¬Collinear ℝ ({p i, p j, p k} : Set Pt))
    (t : Pt) (ω ρ : ℝ) :
    angleRate p i j k (rigidVelocity p t ω + ρ • p) = 0 := by
  rw [angleRate_eq_cot hn, logLengthRate_similarity (ne₁₃_of_not_collinear hn),
    logLengthRate_similarity (ne₁₂_of_not_collinear hn),
    logLengthRate_similarity (ne₂₃_of_not_collinear hn).symm]
  ring

theorem linearIndependent_similarityGenerators (h : p i ≠ p j) :
    LinearIndependent ℝ (similarityGenerators p) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  rw [sum_smul_similarityGenerators] at ha
  have hρ := (logLengthRate_similarity h !₂[a 0, a 1] (a 2) (a 3)).symm
  rw [ha, map_zero] at hρ
  rw [hρ, zero_smul, add_zero] at ha
  have hd := (rigidVelocity_sub p !₂[a 0, a 1] (a 2) i j).symm
  rw [ha, Pi.zero_apply, Pi.zero_apply, sub_zero] at hd
  have hω := (smul_eq_zero.mp hd).resolve_right
    ((map_ne_zero_iff quarterTurn quarterTurn.injective).mpr (sub_ne_zero.mpr h.symm))
  have ht : (!₂[a 0, a 1] : Pt) = 0 := by simpa [rigidVelocity, hω] using congrFun ha i
  intro k
  fin_cases k
  · exact congrArg x ht
  · exact congrArg y ht
  · exact hω
  · exact hρ

end Sites

variable {S : Finset Pt} (D : DelaunayTriangulation S)

theorem edgeAngleRate_similarity (e : Sym2 S) (t : Pt) (ω ρ : ℝ) :
    edgeAngleRate D e (rigidVelocity Subtype.val t ω + ρ • (Subtype.val : S → Pt)) = 0 := by
  induction e using Sym2.inductionOn with
  | mk i j =>
    rw [edgeAngleRate_apply]
    refine Finset.sum_eq_zero fun z hz => ?_
    obtain ⟨T, h⟩ := mem_oppositeSites.mp hz
    apply angleRate_similarity
    rw [Set.insert_comm]
    exact h.noncollinear

def angleRows (E : Finset (Sym2 S)) (e : E) : Module.Dual ℝ (S → Pt) :=
  (edgeAngleRate D e.val).toLinearMap

def angleDifferential (E : Finset (Sym2 S)) : (S → Pt) →ₗ[ℝ] (E → ℝ) :=
  LinearMap.pi (angleRows D E)

theorem angleDifferential_apply (E : Finset (Sym2 S)) (w : S → Pt) (e : E) :
    angleDifferential D E w e = edgeAngleRate D e.val w := rfl

theorem mem_ker_angleDifferential_iff (E : Finset (Sym2 S)) (w : S → Pt) :
    w ∈ (angleDifferential D E).ker ↔ ∀ e ∈ E, edgeAngleRate D e w = 0 := by
  rw [LinearMap.mem_ker, funext_iff]
  exact Subtype.forall

theorem ker_angleDifferential :
    (angleDifferential D D.graph.edgeFinset).ker =
      Submodule.span ℝ (Set.range (similarityGenerators (Subtype.val : S → Pt))) := by
  refine Submodule.ext fun w => ?_
  rw [mem_ker_angleDifferential_iff, mem_span_similarityGenerators_iff]
  refine ⟨exists_similarity_of_edgeAngleRate_eq_zero, ?_⟩
  rintro ⟨t, ω, ρ, rfl⟩ e _
  exact edgeAngleRate_similarity D e t ω ρ

theorem finrank_ker_angleDifferential :
    Module.finrank ℝ (angleDifferential D D.graph.edgeFinset).ker = 4 := by
  obtain ⟨T, hT⟩ := D.nonempty
  obtain ⟨i, j, z, h⟩ := exists_incidentTriangle_of_mem hT
  rw [ker_angleDifferential, finrank_span_eq_card
    (linearIndependent_similarityGenerators (Subtype.val_injective.ne h.ne)), Fintype.card_fin]

theorem finrank_siteVelocities (S : Finset Pt) :
    Module.finrank ℝ (S → Pt) = 2 * S.card := by
  rw [Module.finrank_pi_fintype, finrank_euclideanSpace_fin, Finset.sum_const,
    Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_comm]

theorem finrank_range_angleDifferential :
    Module.finrank ℝ (angleDifferential D D.graph.edgeFinset).range = 2 * S.card - 4 := by
  have h := (angleDifferential D D.graph.edgeFinset).finrank_range_add_finrank_ker
  rw [finrank_ker_angleDifferential, finrank_siteVelocities] at h
  exact Nat.eq_sub_of_add_eq h

theorem finrank_span_angleRows_eq_range (E : Finset (Sym2 S)) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range (angleRows D E))) =
      Module.finrank ℝ (angleDifferential D E).range := by
  have hk : (Submodule.span ℝ (Set.range (angleRows D E))).dualCoannihilator =
      (angleDifferential D E).ker := by
    rw [SetLike.ext'_iff, Submodule.coe_dualCoannihilator_span]
    ext w
    rw [Set.mem_ofPred_eq, Set.forall_mem_range, SetLike.mem_coe, LinearMap.mem_ker, funext_iff]
    rfl
  have h := Subspace.finrank_add_finrank_dualCoannihilator_eq
    (Submodule.span ℝ (Set.range (angleRows D E)))
  rw [hk] at h
  exact Nat.add_right_cancel (h.trans (angleDifferential D E).finrank_range_add_finrank_ker.symm)

theorem finrank_span_angleRows :
    Module.finrank ℝ (Submodule.span ℝ (Set.range (angleRows D D.graph.edgeFinset))) =
      2 * S.card - 4 := by
  rw [finrank_span_angleRows_eq_range, finrank_range_angleDifferential]

end DelaunayDirect.GPMotion
