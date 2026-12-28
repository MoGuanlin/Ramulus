module

public import DelaunayStretch.Criticality.DetourInequality
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open Ladder Side Set
open scoped Real

variable {n m : ℕ} {U : ℝ}

namespace Disk

variable (O : Disk) {p q : Pt}

def shortSide : Side := if y O.center ≤ 0 then upper else lower

theorem shortSide_sq_le (hp : p ∈ O.closedDisk) (hs : 0 ≤ O.shortSide.height p) :
    (x p - x O.center) ^ 2 + (|y p| + |y O.center|) ^ 2 ≤ O.radius ^ 2 := by
  have he : |y p - y O.center| = |y p| + |y O.center| := by
    by_cases h : y O.center ≤ 0
    · rw [shortSide, ite_eq_left h, height] at hs
      rw [abs_of_nonneg (sub_nonneg.mpr (h.trans hs)), abs_of_nonneg hs, abs_of_nonpos h,
        sub_eq_add_neg]
    · rw [shortSide, ite_eq_right h, height, neg_nonneg] at hs
      have hc := le_of_not_ge h
      rw [abs_of_nonpos (sub_nonpos.mpr (hs.trans hc)), abs_of_nonpos hs, abs_of_nonneg hc,
        neg_sub, sub_eq_neg_add]
  have hd := (sq_le_sq₀ dist_nonneg O.radius_pos.le).mpr ((O.mem_closedDisk _).mp hp)
  rwa [dist_sq_coordinates, ← sq_abs (y p - y O.center), he] at hd

theorem dist_axialMidpoint_le (hp : p ∈ O.closedDisk) (hs : 0 ≤ O.shortSide.height p) :
    dist p (!₂[x O.center, 0] : Pt) ≤ Real.sqrt (O.radius ^ 2 - y O.center ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  rw [dist_sq_coordinates]
  change (x p - x O.center) ^ 2 + (y p - 0) ^ 2 ≤ _
  nlinarith only [O.shortSide_sq_le hp hs, sq_abs (y p), sq_abs (y O.center),
    mul_nonneg (abs_nonneg (y p)) (abs_nonneg (y O.center))]

theorem shortSide_bounds (hp : p ∈ O.closedDisk) (hs : 0 ≤ O.shortSide.height p) :
    x p ∈ Icc O.axialLeft O.axialRight ∧ |y p| ≤ O.radius - |y O.center| := by
  have h := O.shortSide_sq_le hp hs
  constructor
  · have hx : (x p - x O.center) ^ 2 ≤ O.radius ^ 2 - y O.center ^ 2 := by
      nlinarith only [h, sq_abs (y O.center), sq_nonneg |y p|,
        mul_nonneg (abs_nonneg (y p)) (abs_nonneg (y O.center))]
    rwa [Real.sq_le ((sq_nonneg _).trans hx), le_sub_iff_add_le', sub_le_iff_le_add',
      ← sub_eq_add_neg] at hx
  · rw [le_sub_iff_add_le, ← sq_le_sq₀ (add_nonneg (abs_nonneg _) (abs_nonneg _)) O.radius_pos.le]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans h

theorem dist_le_axial_width (hp : p ∈ O.closedDisk) (hs : 0 ≤ O.shortSide.height p)
    (hq : q ∈ O.closedDisk) (ht : 0 ≤ O.shortSide.height q) :
    dist p q ≤ O.axialRight - O.axialLeft := by
  rw [axialRight, axialLeft, add_sub_sub_cancel]
  exact (dist_triangle_right p q _).trans
    (add_le_add (O.dist_axialMidpoint_le hp hs) (O.dist_axialMidpoint_le hq ht))

end Disk

namespace DiskChain

variable (C : DiskChain n)

theorem dist_contact_eq_sub {i k : Fin (n + 2)} (hik : i ≤ k) :
    dist (C.contact i) (C.contact k) = x (C.contact k) - x (C.contact i) := by
  apply (sq_eq_sq₀ dist_nonneg (sub_nonneg.mpr (C.contacts.monotone hik))).mp
  rw [dist_sq_coordinates, C.axis, C.axis]
  ring

theorem brokenLength_contact : brokenLength C.contact = C.L := by
  have hall : Finset.Iic (Fin.last n) = Finset.univ :=
    Finset.eq_univ_of_forall fun i => Finset.mem_Iic.mpr (Fin.le_last i)
  have h := Fin.sum_Iic_sub (Fin.last n) (fun i => x (C.contact i))
  rw [hall, Fin.succ_last, C.finish, C.start, ← C.L_eq] at h
  exact (Finset.sum_congr rfl fun i _ => C.dist_contact_eq_sub i.castSucc_lt_succ.le).trans h

theorem endpointVisits_contact : C.endpointVisits C.contact = ∅ :=
  Finset.eq_empty_of_forall_notMem fun j =>
    (C.notMem_endpointVisits_iff C.contact_mem_G j).mpr (C.contact_mem j)

theorem brokenLength_update_contact (j : Fin n) (p : Pt) :
    brokenLength (Function.update C.contact j.castSucc.succ p) =
      C.L + (incidentLength C.contact j p -
        dist (C.contact j.castSucc.castSucc) (C.contact j.succ.succ)) := by
  have h₁ := j.castSucc.castSucc_lt_succ.le
  have h₂ := Fin.succ_le_succ_iff.mpr j.castSucc_lt_succ.le
  have h := brokenLength_update_sub C.contact j p
  rw [C.brokenLength_contact, incidentLength, incidentLength, C.dist_contact_eq_sub h₁,
    C.dist_contact_eq_sub h₂] at h
  rw [incidentLength, C.dist_contact_eq_sub (h₁.trans h₂)]
  linarith only [h]

theorem brokenLength_update_contact_le (j : Fin n) (p : Pt) :
    brokenLength (Function.update C.contact j.castSucc.succ p) ≤
      C.L + 2 * dist (C.contact j.castSucc.castSucc) p := by
  rw [C.brokenLength_update_contact, incidentLength]
  linarith only [dist_triangle_left p (C.contact j.succ.succ) (C.contact j.castSucc.castSucc)]

theorem dist_contact_shortSide_le (j : Fin n) :
    dist (C.contact j.castSucc.castSucc) (C.pos (.gate j (C.disk j.castSucc).shortSide)) ≤
      (C.disk j.castSucc).axialRight - (C.disk j.castSucc).axialLeft := by
  let s := (C.disk j.castSucc).shortSide
  refine (C.disk j.castSucc).dist_le_axial_width
    (C.entrance_gate_subset_closedDisk _ (C.contact_mem_G _))
    ((s.height_eq_zero_iff _).mpr (C.axis _)).ge
    (Metric.sphere_subset_closedBall (C.gate_on j s).1) ?_
  simpa only [tag_gate] using C.tag_height_nonneg j.castSucc.succ s

theorem update_contact_mem_fixedVisits (j : Fin n) (s : Side) :
    Function.update C.contact j.castSucc.succ (C.pos (.gate j s)) ∈ C.fixedVisits j s := by
  refine ⟨C.update_mem_gateVisits C.contact_mem_G ?_, Function.update_self ..⟩
  simpa only [tag_gate] using C.tag_mem_G j.castSucc.succ s

theorem exists_short_detour (j : Fin n) :
    ∃ z ∈ C.gateVisits, C.endpointVisits z = {j} ∧ brokenLength z ≤ 3 * C.L := by
  have hz := C.update_contact_mem_fixedVisits j (C.disk j.castSucc).shortSide
  refine ⟨_, hz.1, ?_, (C.brokenLength_update_contact_le j _).trans ?_⟩
  · rw [C.endpointVisits_update, C.endpointVisits_contact, Finset.insert_empty]
  · linarith only [C.dist_contact_shortSide_le j, C.axial_width_le_L j.castSucc]

end DiskChain

theorem ChainInequalityUpTo.step (hU : ChainInequalityUpTo n U) (hn : 1 ≤ n) :
    ChainInequalityUpTo (n + 1) (U * 3) := by
  have h₀ := Real.pi_div_two_pos.le.trans
    (chainInequalityUpTo_iff.mp hU (pi_div_two_mem_chainRatios hn))
  intro m C hm
  rcases (Nat.le_of_succ_le_succ hm).eq_or_lt with rfl | hlt
  · obtain ⟨z, hz, hc, hlen⟩ := C.exists_short_detour ⟨0, hn⟩
    have hcut : (C.endpointVisits z).Nonempty := by rw [hc]; exact Finset.singleton_nonempty _
    rw [mul_assoc]
    exact (C.detour_inequality_of_bound h₀ hU hz hcut).trans (mul_le_mul_of_nonneg_left hlen h₀)
  · exact (hU C hlt).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right h₀ (by norm_num)) C.L_pos.le)

theorem chainInequalityUpTo_coarse (n : ℕ) :
    ChainInequalityUpTo (n + 1) (π / 2 * 3 ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, mul_one]
    exact chainInequalityUpTo_iff.mpr isGreatest_chainRatios_one.2
  | succ n ih =>
    rw [pow_succ, ← mul_assoc]
    exact ih.step (Nat.succ_pos n)

@[simp] theorem chainRatios_zero : chainRatios 0 = ∅ := by
  ext r
  simp [chainRatios]

theorem bddAbove_chainRatios (n : ℕ) : BddAbove (chainRatios n) := by
  cases n with
  | zero => rw [chainRatios_zero]; exact bddAbove_empty
  | succ n => exact ⟨_, chainInequalityUpTo_iff.mp (chainInequalityUpTo_coarse n)⟩

theorem isLUB_chainRatios (hn : 1 ≤ n) : IsLUB (chainRatios n) (R_n n) :=
  isLUB_csSup ⟨_, pi_div_two_mem_chainRatios hn⟩ (bddAbove_chainRatios n)

theorem R_n_pos (hn : 1 ≤ n) : 0 < R_n n :=
  Real.pi_div_two_pos.trans_le (pi_div_two_le_R_n hn (bddAbove_chainRatios n))

@[simp] theorem R_n_zero : R_n 0 = 0 := by rw [R_n, chainRatios_zero, Real.sSup_empty]
end DelaunayStretch
