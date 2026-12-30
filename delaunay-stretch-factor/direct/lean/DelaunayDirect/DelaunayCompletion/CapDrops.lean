module

public import DelaunayDirect.DelaunayCompletion.CapArguments

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion

open Real

def Inversion (β : ℤ → ℝ) (r s : ℤ) : Prop := r < s ∧ β s < β r

variable {b : ℕ} {m : ℤ → ℕ}

namespace CapFamily

theorem exists_slot_of_lt_period {r : ℕ} (hr : r < start m b) :
    ∃ (i : ℤ) (u : ℕ), (i, u) ∈ stepIndices (Finset.Ico (0 : ℤ) b) m ∧ slot m (i, u) = r :=
  ⟨(occurrence b m r).1, (occurrence b m r).2, occurrence_spec hr⟩

variable (α φ : ℤ → ℝ) (hM : 0 < start m b)
include hM

theorem initialArg_drop_add_mul (r s q : ℤ) :
    let β := initialArg b m α φ
    β (r + q * start m b) - β (s + q * start m b) = β r - β s := by
  dsimp only
  rw [initialArg_add_mul α φ hM, initialArg_add_mul α φ hM, add_sub_add_right_eq_sub]

theorem initialArg_drop_residue (r s : ℤ) :
    let u : ℤ := slotResidue (start m b) r
    let β := initialArg b m α φ
    β r - β s = β u - β (u + (s - r)) := by
  intro u β
  let q := r / start m b
  have hr : u + q * start m b = r := slotResidue_add_div_mul hM r
  have hs : u + (s - r) + q * start m b = s := by omega
  have hd := initialArg_drop_add_mul α φ hM u (u + (s - r)) q
  rwa [hs, hr] at hd

theorem initialArg_drop_mod_gap (r s : ℤ) :
    let M := start m b
    let d : ℤ := slotResidue M (s - r)
    let q := (s - r) / M
    let β := initialArg b m α φ
    β r - β s = β r - β (r + d) - q * (2 * π) := by
  intro M d q β
  have hd : d + q * M = s - r := slotResidue_add_div_mul hM (s - r)
  have hs : r + d + q * M = s := by omega
  have he := initialArg_add_mul α φ hM (r + d) q
  rw [hs] at he
  unfold β
  rw [he, sub_add_eq_sub_sub]

end CapFamily

open CapFamily

namespace CapBoundary.Admissible

variable {D : CapBoundary b} {h : ℝ} {φ : ℤ → ℝ} (ha : D.Admissible h m φ)
include ha

theorem stepArg_mem (i : ℤ) (u : ℕ) :
    stepArg m D.α φ (i, u) ∈ Set.Icc (D.α i - φ i) (D.α i + φ i) := by
  have hle : D.α i - φ i ≤ D.α i + φ i := by
    linarith only [((ha.side i).acute (D.acute i).1).1]
  rw [stepArg]
  split
  · exact ⟨le_rfl, hle⟩
  · exact ⟨hle, le_rfl⟩

theorem stepArg_mono (i : ℤ) : Monotone fun u => stepArg m D.α φ (i, u) := by
  intro u v huv
  dsimp only
  by_cases hu : u < m i
  · rw [stepArg, ite_eq_left hu]
    exact (ha.stepArg_mem i v).1
  · have hv := ((le_of_not_gt hu).trans huv).not_gt
    rw [stepArg, stepArg, ite_eq_right hu, ite_eq_right hv]

theorem stepArg_turn (i : ℤ) (u : ℕ) :
    stepArg m D.α φ (i + b, u) = stepArg m D.α φ (i, u) + 2 * π := by
  simp only [stepArg, ha.count_periodic i, D.turn i, ha.angle_periodic i]
  split <;> ring

theorem stepArg_drop_le (i j : ℤ) (u v : ℕ) :
    stepArg m D.α φ (i, u) - stepArg m D.α φ (j, v) ≤
      D.α i + φ i - D.α j + φ j := by
  calc
    _ ≤ D.α i + φ i - (D.α j - φ j) :=
      sub_le_sub (ha.stepArg_mem i u).2 (ha.stepArg_mem j v).1
    _ = _ := by ring

theorem stepArg_drop_lt {i j : ℤ} (hij : i < j) (hjb : j < i + b) (u v : ℕ) :
    stepArg m D.α φ (i, u) - stepArg m D.α φ (j, v) < π / 2 :=
  (ha.stepArg_drop_le i j u v).trans_lt (ha.drop i j hij hjb)

theorem stepArg_drop_next (i : ℤ) (u v : ℕ) :
    stepArg m D.α φ (i, u) - stepArg m D.α φ (i + b, v) ≤ 2 * φ i - 2 * π ∧
      2 * φ i - 2 * π < 0 := by
  have hd := ha.stepArg_drop_le i (i + b) u v
  rw [D.turn i, ha.angle_periodic i] at hd
  exact ⟨by linarith only [hd], by linarith only [(ha.side i).angle_lt, pi_pos]⟩

theorem initialArg_pair_drops {r s : ℕ} (hrs : r < s) (hs : s < start m b) :
    let β := initialArg b m D.α φ
    β r - β s < π / 2 ∧ β s - β ((r : ℤ) + start m b) < π / 2 := by
  obtain ⟨i, u, hp, rfl⟩ := exists_slot_of_lt_period (hrs.trans hs)
  obtain ⟨j, v, hq, rfl⟩ := exists_slot_of_lt_period hs
  obtain ⟨hi, hu⟩ := mem_stepIndices.mp hp
  obtain ⟨hj, hv⟩ := mem_stepIndices.mp hq
  obtain ⟨hi₀, hib⟩ := Finset.mem_Ico.mp hi
  obtain ⟨hj₀, hjb⟩ := Finset.mem_Ico.mp hj
  dsimp only
  rw [initialArg_turn D.α φ ha.step_period_pos, initialArg_slot _ _ hp,
    initialArg_slot _ _ hq, ← ha.stepArg_turn]
  rcases (slot_lt_slot_iff hi₀ hj₀ hu hv).mp hrs with hij | ⟨rfl, huv⟩
  · exact ⟨ha.stepArg_drop_lt hij (by omega) u v,
      ha.stepArg_drop_lt (by omega) (by omega) v u⟩
  · have hn := ha.stepArg_drop_next i v u
    exact ⟨(sub_nonpos.mpr (ha.stepArg_mono i huv.le)).trans_lt pi_div_two_pos,
      (hn.1.trans_lt hn.2).trans pi_div_two_pos⟩

variable {r s : ℤ}

theorem initialArg_short_drop (hrs : r < s) (hgap : s - r < start m b) :
    initialArg b m D.α φ r - initialArg b m D.α φ s < π / 2 := by
  let M := start m b
  let t := slotResidue M r
  let u := (t : ℤ) + (s - r)
  have ht : t < M := slotResidue_lt ha.step_period_pos r
  rw [initialArg_drop_residue D.α φ ha.step_period_pos]
  by_cases hu : u < M
  · have hd := (ha.initialArg_pair_drops (r := t) (s := u.toNat) (by omega) (by omega)).1
    rwa [Int.toNat_of_nonneg (show 0 ≤ u by omega)] at hd
  · have hv : (u - M).toNat < t := by omega
    have hd := (ha.initialArg_pair_drops hv ht).2
    rwa [show ((u - M).toNat : ℤ) + M = u by omega] at hd

theorem initialArg_lt_of_period_le (hgap : (start m b : ℤ) ≤ s - r) :
    initialArg b m D.α φ r < initialArg b m D.α φ s := by
  let M := start m b
  let d : ℤ := slotResidue M (s - r)
  let q := (s - r) / M
  let β := initialArg b m D.α φ
  have hM : (0 : ℤ) < M := Int.natCast_pos.mpr ha.step_period_pos
  have hq : 1 ≤ q := (Int.le_ediv_iff_mul_le hM).mpr (by rwa [one_mul])
  have hturn : 2 * π ≤ (q : ℝ) * (2 * π) :=
    le_mul_of_one_le_left (by positivity) (by exact_mod_cast hq)
  have hd : d < M := Int.ofNat_lt.mpr (slotResidue_lt ha.step_period_pos (s - r))
  have hshort : β r - β (r + d) < π / 2 := by
    rcases (show 0 ≤ d from Int.natCast_nonneg _).eq_or_lt with he | hp
    · rw [← he, add_zero, sub_self]
      exact pi_div_two_pos
    · exact ha.initialArg_short_drop (by omega) (by omega)
  have he : β r - β s = β r - β (r + d) - q * (2 * π) :=
    initialArg_drop_mod_gap D.α φ ha.step_period_pos r s
  change β r < β s
  linarith only [he, hshort, hturn, pi_pos]

theorem initial_inversion_bounds (hinv : Inversion (initialArg b m D.α φ) r s) :
    s - r ∈ Set.Ioo (0 : ℤ) (start m b) ∧
      initialArg b m D.α φ r - initialArg b m D.α φ s ∈ Set.Ioo 0 (π / 2) := by
  have hgap : s - r < start m b :=
    lt_of_not_ge fun hle => (ha.initialArg_lt_of_period_le hle).not_gt hinv.2
  exact ⟨⟨sub_pos.mpr hinv.1, hgap⟩, sub_pos.mpr hinv.2, ha.initialArg_short_drop hinv.1 hgap⟩

end CapBoundary.Admissible
end DelaunayDirect.DelaunayCompletion
