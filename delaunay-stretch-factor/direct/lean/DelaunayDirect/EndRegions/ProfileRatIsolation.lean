import DelaunayDirect.EndRegions.ProfileRatNewton

noncomputable section
namespace DelaunayDirect.EndRegions.ProfileRatInterval

open Real Set

variable {E A B L U P F : ProfileRatInterval} {Z : ℕ → ProfileRatInterval} {n : ℕ}

lemma real_neg (h : F.snd < 0) : (F.real : Set ℝ) ⊆ Iio 0 :=
  fun _ hx => hx.2.trans_lt (show (F.snd : ℝ) < 0 by exact_mod_cast h)

lemma real_pos (h : 0 < F.fst) : (F.real : Set ℝ) ⊆ Ioi 0 :=
  fun _ hx => (show (0 : ℝ) < F.fst by exact_mod_cast h).trans_le hx.1

def bisect (Z : ℕ → ProfileRatInterval) : ℕ → ProfileRatInterval
  | 0 => ⟨(1 / 16, 3 / 4), by norm_num⟩
  | i + 1 =>
    let X := bisect Z i
    if (Z i).snd < 0 then ⟨(X.mid, X.snd), by unfold mid; linarith only [X.fst_le_snd]⟩
    else ⟨(X.fst, X.mid), by unfold mid; linarith only [X.fst_le_snd]⟩

abbrev BisectionCheck (E A B L U : ProfileRatInterval) (Z : ℕ → ProfileRatInterval)
    (n : ℕ) (P : ProfileRatInterval) : Prop :=
  HpCheck E A B (1 / 16) L ∧ L.snd < 0 ∧ HpCheck E A B (3 / 4) U ∧ 0 < U.fst ∧
  (∀ i < n, HpCheck E A B (bisect Z i).mid (Z i) ∧ ((Z i).snd < 0 ∨ 0 < (Z i).fst)) ∧
  n ≤ 10 ∧ (n < 10 → HpCheck E A B (bisect Z n).mid (Z n) ∧
    (Z n).fst ≤ 0 ∧ 0 ≤ (Z n).snd) ∧ bisect Z n ≤ P

private lemma midpoint {i : ℕ}
    (h : IsProfileBisection E.real A.real B.real (fun j => (Z j).real) i P.real.fst P.real.snd)
    (hf : HpCheck E A B P.mid F) :
    profileHpRange E.real A.real B.real {(P.real.fst + P.real.snd) / 2} ⊆ (F.real : Set ℝ) := by
  obtain ⟨hl, hlu, hu, _⟩ := h.signs
  have hm : P.real.center ∈ Ioo (0 : ℝ) 1 := by
    unfold ProfileInterval.center
    constructor <;> linarith
  change profileHpRange _ _ _ {P.real.center} ⊆ _
  rw [real_center] at hm ⊢
  exact hf.range (by exact_mod_cast hm.1) (by exact_mod_cast hm.2)

namespace BisectionCheck

variable (h : BisectionCheck E A B L U Z n P)
include h

theorem run : IsProfileBisection E.real A.real B.real (fun j => (Z j).real) n
    (bisect Z n).real.fst (bisect Z n).real.snd := by
  obtain ⟨hL, hl, hU, hu, steps, rest⟩ := h
  clear rest
  induction n with
  | zero =>
    simp only [bisect, real, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    apply IsProfileBisection.start
    · simpa only [real, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
        (hL.range (by norm_num) (by norm_num)).trans (real_neg hl)
    · simpa only [real, Rat.cast_div, Rat.cast_ofNat] using
        (hU.range (by norm_num) (by norm_num)).trans (real_pos hu)
  | succ i ih =>
    have prev := ih (fun j hj => steps j (Nat.lt_succ_of_lt hj))
    obtain ⟨hf, hs⟩ := steps i (Nat.lt_succ_self _)
    have hr := midpoint prev hf
    simp only [bisect]
    split
    · rename_i hn
      simpa only [real, mid, Rat.cast_add, Rat.cast_div, Rat.cast_ofNat] using
        prev.lower hr (real_neg hn)
    · rename_i hn
      simpa only [real, mid, Rat.cast_add, Rat.cast_div, Rat.cast_ofNat] using
        prev.upper hr (real_pos (hs.resolve_left hn))

theorem isolate {t : ℝ} {R : ℕ → ProfileRatInterval} (h₀ : P = R 0)
    (ha : profileRef * cos t ∈ A.real) (hb : profileRef * sin t ∈ B.real)
    (hv : 0 < E.fst) (hb₁ : 1 < B.fst)
    (steps : ∀ i < 6, ∃ F G : ProfileInterval, IsProfileNewtonTest E.real A.real B.real F G
      (R i).real.fst (R i).real.snd (R (i + 1)).real.fst (R (i + 1)).real.snd) :
    IsProfileEntryIsolation t E.real A.real B.real (fun i => (Z i).real)
      (fun i => (R i).real.fst) (fun i => (R i).real.snd) := by
  have prev := h.run
  obtain ⟨_, _, _, _, _, hn, stop, hP⟩ := h
  rw [h₀] at hP
  refine ⟨ha, hb, real_pos hv, fun _ hx => (show (1 : ℝ) < B.fst by exact_mod_cast hb₁).trans_le
    hx.1, ⟨n, _, _, hn, prev, ?_, NonemptyInterval.coe_subset_coe.mpr (real_mono hP)⟩, ?_⟩
  · intro he
    obtain ⟨hf, hl, hu⟩ := stop he
    refine ⟨midpoint prev hf, ?_⟩
    change (0 : ℝ) ∈ Icc ((Z n).fst : ℝ) ((Z n).snd : ℝ)
    exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩
  · intro i hi
    obtain ⟨F, G, hstep⟩ := steps i hi
    exact ⟨_, _, hstep⟩

end BisectionCheck
end DelaunayDirect.EndRegions.ProfileRatInterval
