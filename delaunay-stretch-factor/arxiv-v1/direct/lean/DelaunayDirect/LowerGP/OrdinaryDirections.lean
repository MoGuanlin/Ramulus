module

public import DelaunayDirect.LowerGP.CoreBlocks
public import DelaunayDirect.LowerGP.TerminalBounds
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Real Set Filter Topology

variable {R : ODERootData} {h : ℝ}

namespace OrdinaryRun

def bearingErrorBound (R : ODERootData) (ℓ₀ z₀ A : ℝ) : ℝ :=
  A + angleDriftBound R ℓ₀ z₀ + 2 / scale R ℓ₀ z₀

end OrdinaryRun

namespace OrdinaryPath

open OrdinaryRun OrdinaryStep

variable {B : OrdinaryRun R} (W : OrdinaryPath B) {ℓ₀ A : ℝ} {j : ℕ}
local notation "z" => B.phase j
local notation "a" => param R z
local notation "d" => turn B.h (B.length j) a

theorem abs_bearing_sub_le (V : B.Valid ℓ₀) (h₀ : |W.θ₀ - B.z₀| ≤ A * B.h)
    (hj : j < B.stop) :
    |W.bearing j - (W.ν * z + W.ν * (W.move j).sign * arccos (R.sigma z))| ≤
      bearingErrorBound R ℓ₀ B.z₀ A * B.h := by
  have S := V.ordinaryStep hj.le
  have he := abs_direction_sub_le W.active₀.sign (W.move j) (W.angle j) z a d
  have hφ : direction (W.move j) z W.ν a 0 =
      W.ν * z + W.ν * (W.move j).sign * arccos (R.sigma z) := by
    rw [direction, add_zero, param, arccos_eq_pi_div_two_sub_arcsin, mul_add, mul_assoc]
  rw [hφ, abs_of_pos S.step.turn_pos] at he
  exact he.trans ((add_le_add (W.abs_angle_sub_phase_le V h₀ hj.le) S.turn_le).trans_eq
    (by unfold bearingErrorBound; ring))

end OrdinaryPath

namespace BlockBounds

def bearingCoeff (b : BlockBounds R) : ℝ :=
  OrdinaryRun.bearingErrorBound R b.ℓ₀ b.z₀ b.angleCoeff

namespace State

variable {b : BlockBounds R} (E : b.State h)

def ordinaryBearings (s : ℝ) : List ℝ :=
  (E.path.indices s E.run.stop).map E.path.bearing

theorem bearings_eq (s : ℝ) :
    E.bearings s = E.ordinaryBearings s ++ ContactFan.bearings E.path s (ContactFan.stop E.path) :=
  rfl

theorem exists_phase_of_mem {s φ : ℝ} (hφ : φ ∈ E.ordinaryBearings s) :
    ∃ z ∈ Icc b.z₀ R.p, |φ - (E.path.ν * z + s * arccos (R.sigma z))| ≤ b.bearingCoeff * h := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hφ
  obtain ⟨hj, hs⟩ := E.path.mem_indices.mp hj
  refine ⟨_, E.entry.valid.phase_mem hj.le, ?_⟩
  rw [← hs]
  exact E.path.abs_bearing_sub_le E.entry.valid E.entry.angle hj

def OrdinaryIn (upper lower : Set ℝ) : Prop :=
  (∀ φ ∈ E.ordinaryBearings (-1), φ ∈ upper) ∧
  (∀ φ ∈ E.ordinaryBearings 1, φ ∈ lower)

end State

end BlockBounds

theorem eventually_Icc_subset_Ioo {a l u b : ℝ} (c : ℝ) (gap : a < l ∧ u < b) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, Icc (l - c * h) (u + c * h) ⊆ Ioo a b := by
  filter_upwards [eventually_mul_mesh_lt c (lt_min (sub_pos.mpr gap.1) (sub_pos.mpr gap.2))]
    with h hh
  obtain ⟨hl, hu⟩ := lt_min_iff.mp hh
  exact Icc_subset_Ioo (by linarith only [hl]) (by linarith only [hu])

private theorem mem_expanded_Icc {φ ψ l u e : ℝ} (hψ : ψ ∈ Icc l u) (he : |φ - ψ| ≤ e) :
    φ ∈ Icc (l - e) (u + e) := by
  obtain ⟨hl, hu⟩ := abs_le.mp he
  exact ⟨by linarith only [hψ.1, hl], by linarith only [hψ.2, hu]⟩

namespace BlockBounds

variable (b : BlockBounds R)

theorem eventually_first_ordinary :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ E : b.State h, E.path.ν = 1 →
      E.OrdinaryIn (Ioo (-1.75) (-0.74)) (Ioo (-0.28) 0.72) := by
  filter_upwards [eventually_Icc_subset_Ioo b.bearingCoeff R.lower_first_upper,
    eventually_Icc_subset_Ioo b.bearingCoeff R.lower_first_lower] with h hu hl E hν
  have bounds {z : ℝ} (hz : z ∈ Icc b.z₀ R.p) :
      z ∈ Icc (-R.D) R.p ∧ arccos (R.sigma z) ∈ Icc (arccos 0.89) (arccos 0.55) := by
    have hz' := Icc_subset_Icc_left b.phase_mem.1 hz
    obtain ⟨hx, hy⟩ := E.entry.valid.cert.sigma_bounds z hz'
    exact ⟨hz', arccos_le_arccos hy.le, arccos_le_arccos hx.le⟩
  constructor
  · intro φ hφ
    obtain ⟨z, hz, he⟩ := E.exists_phase_of_mem hφ
    obtain ⟨hz', hx⟩ := bounds hz
    rw [hν, one_mul, neg_one_mul, ← sub_eq_add_neg] at he
    exact hu (mem_expanded_Icc ⟨sub_le_sub hz'.1 hx.2, sub_le_sub hz'.2 hx.1⟩ he)
  · intro φ hφ
    obtain ⟨z, hz, he⟩ := E.exists_phase_of_mem hφ
    obtain ⟨hz', hx⟩ := bounds hz
    rw [hν, one_mul, one_mul] at he
    exact hl (mem_expanded_Icc ⟨add_le_add hz'.1 hx.1, add_le_add hz'.2 hx.2⟩ he)

theorem eventually_later_ordinary (hq : b.z₀ = R.q) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ E : b.State h,
      E.OrdinaryIn (Ioo (-1.96) (-0.45)) (Ioo 0.45 1.96) := by
  filter_upwards [eventually_Icc_subset_Ioo b.bearingCoeff R.lower_later_positive,
    eventually_Icc_subset_Ioo b.bearingCoeff R.lower_later_magnitude] with h hp hm E
  have magnitude {z φ ν : ℝ} (hz : z ∈ Icc b.z₀ R.p) (hν : ν = 1 ∨ ν = -1)
      (he : |φ - (ν * z + arccos (R.sigma z))| ≤ b.bearingCoeff * h) : φ ∈ Ioo 0.45 1.96 := by
    rw [hq] at hz
    have C := E.entry.valid.cert
    have hx := arccos_le_arccos (C.sigma_late z hz).le
    have hy := arccos_le_arccos (C.sigma_bounds z (Icc_subset_Icc_left R.q_mem.1 hz)).1.le
    rcases hν with rfl | rfl
    · rw [one_mul] at he
      exact hp (mem_expanded_Icc ⟨add_le_add hz.1 hx, add_le_add hz.2 hy⟩ he)
    · rw [neg_one_mul] at he
      exact hm (mem_expanded_Icc
        ⟨add_le_add (neg_le_neg hz.2) hx, add_le_add (neg_le_neg hz.1) hy⟩ he)
  constructor
  · intro φ hφ
    obtain ⟨z, hz, he⟩ := E.exists_phase_of_mem hφ
    have hν : -E.path.ν = 1 ∨ -E.path.ν = -1 := by
      rcases E.path.active₀.sign with hs | hs <;> simp [hs]
    have hh : -φ ∈ Ioo 0.45 1.96 := by
      apply magnitude hz hν
      rw [neg_mul, neg_add_eq_sub, ← neg_sub (E.path.ν * z), neg_sub_neg, abs_sub_comm]
      rwa [neg_one_mul, ← sub_eq_add_neg] at he
    exact ⟨by linarith only [hh.2], by linarith only [hh.1]⟩
  · intro φ hφ
    obtain ⟨z, hz, he⟩ := E.exists_phase_of_mem hφ
    rw [one_mul] at he
    exact magnitude hz E.path.active₀.sign he

end BlockBounds

namespace FixedBlocks

open BlockBounds

variable {K i : ℕ} (F : FixedBlocks R h K)

def OrdinaryDirections (hi : i < K) : Prop :=
  let E := F.state i hi.le
  if i = 0 then E.OrdinaryIn (Ioo (-1.75) (-0.74)) (Ioo (-0.28) 0.72)
  else E.OrdinaryIn (Ioo (-1.96) (-0.45)) (Ioo 0.45 1.96)

theorem eventually_ordinary_directions_at (R : ODERootData) (hi : i < K) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ F : FixedBlocks R h K, F.OrdinaryDirections hi := by
  rcases Nat.eq_zero_or_pos i with rfl | hi'
  · filter_upwards [(stage R 0).eventually_first_ordinary] with h he F
    exact he (F.state 0 hi.le) (by rw [F.state_sign, pow_zero])
  · filter_upwards [(stage R i).eventually_later_ordinary (stage_phase R hi')] with h he F
    rw [OrdinaryDirections, ite_eq_right hi'.ne']
    exact he _

theorem eventually_ordinary_directions (C : DirectLowerNumericCert R) (K : ℕ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ F : FixedBlocks R h K, ∀ i (hi : i < K), F.OrdinaryDirections hi := by
  have ha : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i : Fin K, ∀ F : FixedBlocks R h K,
      F.OrdinaryDirections i.isLt :=
    eventually_all.mpr fun i => eventually_ordinary_directions_at R i.isLt
  filter_upwards [eventually C K, ha] with h F hall
  exact ⟨F, fun i hi => hall ⟨i, hi⟩ F⟩

end FixedBlocks

end DelaunayDirect.LowerGP
