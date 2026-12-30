module

public import DelaunayDirect.DelaunayCompletion.CapOrder
public import DelaunayDirect.DelaunayCompletion.CapGeometry

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion

open Real

theorem unitDir_add_int_mul_two_pi (θ : ℝ) (q : ℤ) :
    unitDir (θ + q * (2 * π)) = unitDir θ := by
  rw [unitDir, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi, unitDir]

namespace CapFamily

variable {M b s : ℕ} {i : ℤ} {m : ℤ → ℕ} {p : ℤ × ℕ}

theorem slotResidue_add_div_mul (hM : 0 < M) (k : ℤ) :
    (slotResidue M k : ℤ) + k / M * M = k := by
  rw [slotResidue, Int.toNat_of_nonneg (Int.emod_nonneg k (by omega : (M : ℤ) ≠ 0)),
    mul_comm, Int.emod_add_mul_ediv]

theorem slotResidue_add_mul (M : ℕ) (k q : ℤ) :
    slotResidue M (k + q * M) = slotResidue M k := by
  rw [slotResidue, Int.add_mul_emod_self_right, slotResidue]

def stepArg (m : ℤ → ℕ) (α φ : ℤ → ℝ) (p : ℤ × ℕ) : ℝ :=
  if p.2 < m p.1 then α p.1 - φ p.1 else α p.1 + φ p.1

def initialArg (b : ℕ) (m : ℤ → ℕ) (α φ : ℤ → ℝ) (k : ℤ) : ℝ :=
  let M := start m b
  stepArg m α φ (occurrence b m (slotResidue M k)) + ((k / M : ℤ) : ℝ) * (2 * π)

variable (α φ : ℤ → ℝ)

theorem initialArg_slot (hp : p ∈ stepIndices (Finset.Ico (0 : ℤ) b) m) :
    initialArg b m α φ (slot m p) = stepArg m α φ p := by
  have hr := slot_lt_period hp
  have hq : (slot m p : ℤ) / start m b = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  simp only [initialArg, slotResidue_natCast hr, occurrence_slot hp, hq, Int.cast_zero,
    zero_mul, add_zero]

theorem initialArg_add_mul (hM : 0 < start m b) (k q : ℤ) :
    initialArg b m α φ (k + q * start m b) = initialArg b m α φ k + q * (2 * π) := by
  have hn : (start m b : ℤ) ≠ 0 := by omega
  simp only [initialArg, slotResidue_add_mul, Int.add_mul_ediv_right k q hn,
    Int.cast_add, add_mul, add_assoc]

theorem initialArg_turn (hM : 0 < start m b) (k : ℤ) :
    initialArg b m α φ (k + start m b) = initialArg b m α φ k + 2 * π := by
  simpa using initialArg_add_mul α φ hM k 1

theorem initialArg_slot_add_mul (hp : p ∈ stepIndices (Finset.Ico (0 : ℤ) b) m) (q : ℤ) :
    initialArg b m α φ (slot m p + q * start m b) = stepArg m α φ p + q * (2 * π) := by
  have hM := (Nat.zero_le _).trans_lt (slot_lt_period hp)
  rw [initialArg_add_mul α φ hM, initialArg_slot α φ hp]

theorem initialArg_first (hi : i ∈ Finset.Ico (0 : ℤ) b) (hs : s < m i) (q : ℤ) :
    initialArg b m α φ (slot m (i, s) + q * start m b) = α i - φ i + q * (2 * π) := by
  have hp := mem_stepIndices.mpr ⟨hi, show s < 2 * m i by omega⟩
  rw [initialArg_slot_add_mul α φ hp, stepArg, ite_eq_left hs]

theorem initialArg_second (hi : i ∈ Finset.Ico (0 : ℤ) b) (hs : s < m i) (q : ℤ) :
    initialArg b m α φ (slot m (i, m i + s) + q * start m b) = α i + φ i + q * (2 * π) := by
  have hp := mem_stepIndices.mpr ⟨hi, show m i + s < 2 * m i by omega⟩
  rw [initialArg_slot_add_mul α φ hp, stepArg, ite_eq_right (Nat.le_add_right (m i) s).not_gt]

end CapFamily

open CapFamily

variable {b : ℕ} {D : CapBoundary b} {h : ℝ} {m : ℤ → ℕ} {φ : ℤ → ℝ}

theorem CapBoundary.Admissible.step_period_pos (ha : D.Admissible h m φ) :
    0 < start m b := by
  have hi : (0 : ℤ) ∈ Finset.Ico (0 : ℤ) b :=
    Finset.mem_Ico.mpr ⟨le_rfl, Int.natCast_pos.mpr D.period_pos⟩
  have hs := Nat.mul_pos (by decide : 0 < 2) (ha.side 0).count_pos
  exact (Nat.zero_le _).trans_lt (slot_lt_period (mem_stepIndices.mpr ⟨hi, hs⟩))

namespace CapFamily

variable {ι : Type*} {f : ℤ → ℕ → ι} {P : ι → Pt} {ha : D.Admissible h m φ}

structure Positioned (ha : D.Admissible h m φ) (f : ℤ → ℕ → ι) (P : ι → Pt) : Prop where
  base_vector : ∀ i ∈ Finset.Ico (0 : ℤ) b,
    P (f i (2 * m i)) - P (f i 0) = D.L i • unitDir (D.α i)
  path : ∀ i (hi : i ∈ Finset.Ico (0 : ℤ) b), ∀ s ≤ 2 * m i,
    P (f i s) = (ha.straightCap i (P (f i 0)) (P (f i (2 * m i))) (base_vector i hi)).path s

namespace Positioned

variable (place : Positioned ha f P) (join : MatchingEndpoints b m f)
include place join

theorem boundary_step_slot {p : ℤ × ℕ} (hp : p ∈ stepIndices (Finset.Ico (0 : ℤ) b) m) :
    let V := boundaryVertex b m f
    let k : ℤ := slot m p
    P (V (k + 1)) - P (V k) = h • unitDir (stepArg m D.α φ p) ∧
      dist (P (V k)) (P (V (k + 1))) = h := by
  obtain ⟨i, s⟩ := p
  obtain ⟨hi, hs⟩ := mem_stepIndices.mp hp
  obtain ⟨hx, hy⟩ := Prod.mk.inj (boundaryVertex_slot (fun j _ => (ha.side j).count_pos)
    join hi hs)
  dsimp only
  rw [hx, hy, place.path i hi s hs.le, place.path i hi (s + 1) hs]
  exact (ha.straightCap i _ _ (place.base_vector i hi)).path_step ⟨s, hs⟩

theorem boundary_step (k : ℤ) :
    let V := boundaryVertex b m f
    P (V (k + 1)) - P (V k) = h • unitDir (initialArg b m D.α φ k) ∧
      dist (P (V k)) (P (V (k + 1))) = h := by
  let r := slotResidue (start m b) k
  have hr : r < start m b := slotResidue_lt ha.step_period_pos k
  obtain ⟨hp, he⟩ := occurrence_spec hr
  have hs := place.boundary_step_slot join hp
  dsimp only at hs ⊢
  rw [he] at hs
  have ends := boundaryVertex_step (fun j _ => (ha.side j).count_pos) join ha.step_period_pos
  have er := ends r
  rw [slotResidue_natCast hr] at er
  obtain ⟨hx, hy⟩ := Prod.mk.inj ((ends k).trans er.symm)
  rw [hx, hy, initialArg, unitDir_add_int_mul_two_pi]
  exact hs

open IndexedFaces

theorem initial_boundary [DecidableEq ι] {F : Finset (ι × ι × ι)}
    (c : CapFamily F (Finset.Ico (0 : ℤ) b) m f)
    (cover : ∀ x y, Exposed F x y → (x, y) ∈ (Finset.Ico (0 : ℤ) b).image (base m f)) :
    let M := start m b
    let V := boundaryVertex b m f
    let β := initialArg b m D.α φ
    Function.Periodic V (M : ℤ) ∧
      Set.BijOn (fun k : ℤ => (V k, V (k + 1))) (Finset.Ico (0 : ℤ) M)
        {p | Exposed (capped F (Finset.Ico (0 : ℤ) b) m f) p.1 p.2} ∧
      (∀ k : ℤ, β (k + M) = β k + 2 * π) ∧
      ∀ k : ℤ, P (V (k + 1)) - P (V k) = h • unitDir (β k) ∧
        dist (P (V k)) (P (V (k + 1))) = h := by
  obtain ⟨periodic, sides⟩ := c.cyclic_boundary cover join
  exact ⟨periodic, sides, initialArg_turn D.α φ ha.step_period_pos, place.boundary_step join⟩

end Positioned
end CapFamily
end DelaunayDirect.DelaunayCompletion
