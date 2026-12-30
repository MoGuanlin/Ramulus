import DelaunayDirect.EndRegions.ProfileMeshAssembly
import DelaunayDirect.EndRegions.ProfileRootNewton
import Mathlib.Tactic.IntervalCases

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real Set ProfileRatInterval

variable {a : ℝ}

namespace ProfileRoot

def bracket : ℕ → ProfileRatInterval
  | 0 => ball 1059588687064904615697671503719305189250551093657 160 858993461 35
  | 1 => ball 1080244294231808609967950506150971848524239051161 160 699377057 42
  | 2 => ball 1080174133063883578173394667106832011401665026457 160 971685889 58
  | 3 => ball 1080174132320885778462467951989936131475645241753 160 947200317 90
  | 4 => ball 1080174132320885778379064815765770368260107970777 160 889707019 155
  | _ => ball 135021766540110722297383101970721296032382134213 157 536870913 188

def residual : ℕ → ProfileRatInterval
  | 0 => ball (-17172221839940043421204767347768962807838677291) 159 270532609 188
  | 1 => ball 58712531401107870272051654800243287722667823 159 270532609 188
  | 2 => ball 1243490055532037842042422709088309085077 160 270532609 188
  | 3 => ball 69792246028185076006661481123 159 270532609 188
  | 4 => ball 879396991 159 270532609 188
  | _ => ball (-1) 160 270532609 188

def slope : ℕ → ProfileRatInterval
  | 0 => ball 3744581464141173 51 642889169 35
  | 1 => ball 15074876523240071 53 1033761325 43
  | 2 => ball 471079907042779 48 726008843 58
  | 3 => ball 2023272794097220652017359 80 353616389 89
  | 4 => ball 74645590848021341856188728947675331645324281 145 333275653 154
  | _ => ball 305748340113495416242949033769678158419151171263 157 337108993 187

theorem step (i : ℕ) (hi : i < 7) :
    IsProfileRootNewtonStep (bracket i).real (residual i).real (slope i).real
      (bracket (i + 1)).real := by
  apply RootCheck.step
  interval_cases i <;> decide +kernel

lemma start : Icc (7 / 10 : ℝ) (75 / 100) ⊆ ((bracket 0).real : Set ℝ) := by
  have h : (bracket 0).fst ≤ 7 / 10 ∧ 75 / 100 ≤ (bracket 0).snd := by decide +kernel
  refine Icc_subset_Icc ?_ ?_
  · simpa only [Rat.cast_div, Rat.cast_ofNat, real] using (Rat.cast_le (K := ℝ)).mpr h.1
  · simpa only [Rat.cast_div, Rat.cast_ofNat, real] using (Rat.cast_le (K := ℝ)).mpr h.2

theorem mem_bracket (ha : IsCosineRoot a) (i : ℕ) (hi : i ≤ 7) : a ∈ (bracket i).real := by
  induction i with
  | zero => exact start ⟨ha.1.le, ha.2.1.le⟩
  | succ i ih => exact (step i hi).mem ha (ih (Nat.le_of_succ_le hi))

theorem radius : (bracket 7).real.radius < 1 / 10 ^ 40 := by
  have h : ((bracket 7).snd - (bracket 7).fst) / 2 < 1 / 10 ^ 40 := by decide +kernel
  simpa only [ProfileInterval.radius, real, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat,
    Rat.cast_one, Rat.cast_pow] using (Rat.cast_lt (K := ℝ)).mpr h

theorem error (ha : IsCosineRoot a) : dist a (bracket 7).real.center < 1 / 10 ^ 40 :=
  (ProfileInterval.dist_le_radius (mem_bracket ha 7 le_rfl)).trans_lt radius

def halfPi : ProfileRatInterval :=
  ball 1147860701762054730346201299935827782113538756105 159 536870913 189

def origin : ProfileRatInterval :=
  ball 607773635601611841156668892052942597984010219253 159 402653185 187

def z : ProfileRatInterval :=
  ball 123060635447132551467488429680142780962159603391 157 437248001 187

def v : ProfileRatInterval :=
  ball 26818491721890627904394655980436761826404824929 158 573005445 186

def cs : ProfileRatInterval :=
  ball 1164450407841348314850526322651955026744824187077 159 1 159

theorem halfPi_mem : π / 2 ∈ halfPi.real := by
  have h : 0 < halfPi.fst ∧ halfPi.snd ≤ 3 ∧
      0 < cosLo halfPi.fst ∧ cosHi halfPi.snd < 0 := by decide +kernel
  obtain ⟨hl, hu, hp, hn⟩ := h
  obtain ⟨hx, hy⟩ := endpoints hl hu
  have hπ : π / 2 ∈ Icc (0 : ℝ) π := ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  constructor
  · apply (strictAntiOn_cos.le_iff_ge hπ hx).mp
    rw [cos_pi_div_two]
    exact le_trans (by exact_mod_cast hp.le) (cos_bounds hl).1
  · apply (strictAntiOn_cos.le_iff_ge hy hπ).mp
    rw [cos_pi_div_two]
    exact (cos_bounds (hl.trans_le halfPi.fst_le_snd)).2.trans (by exact_mod_cast hn.le)

theorem origin_round : halfPi.real - (bracket 7).real ≤ origin.real := by
  have h : halfPi - bracket 7 ≤ origin := by decide +kernel
  simpa only [NonemptyInterval.le_def, NonemptyInterval.fst_sub, NonemptyInterval.snd_sub,
    real, ← Rat.cast_sub, Rat.cast_le] using h

theorem mem_origin (ha : IsCosineRoot a) : r0_of a ∈ origin.real :=
  ProfileInterval.widen origin_round
    (NonemptyInterval.sub_mem_sub _ _ halfPi_mem (mem_bracket ha 7 le_rfl))

theorem cosine {t : ℝ} (ht : t ∈ origin.real) : cos t ∈ z.real :=
  cos_mem ht (by decide +kernel)

lemma ref_mem : profileRef ∈ cs.real := by
  have h : cs.fst ≤ 1.59349860184618 ∧ 1.59349860184618 ≤ cs.snd := by decide +kernel
  rw [show profileRef = ((1.59349860184618 : ℚ) : ℝ) by norm_num [profileRef]]
  exact ⟨Rat.cast_le.mpr h.1, Rat.cast_le.mpr h.2⟩

theorem state {c y : ℝ} (hc : c ∈ cs.real) (hy : y ∈ z.real) : c * y - 1 ∈ v.real := by
  have h : 0 ≤ cs.fst ∧ 0 ≤ z.fst ∧ v.fst ≤ cs.fst * z.fst - 1 ∧
      cs.snd * z.snd - 1 ≤ v.snd := by decide +kernel
  obtain ⟨hc₀, hz₀, hl, hu⟩ := h
  have hc' : (0 : ℝ) ≤ cs.fst := by exact_mod_cast hc₀
  have hz' : (0 : ℝ) ≤ z.fst := by exact_mod_cast hz₀
  have h₁ := mul_le_mul hc.1 hy.1 hz' (hc'.trans hc.1)
  have h₂ := mul_le_mul hc.2 hy.2 (hz'.trans hy.1) ((hc'.trans hc.1).trans hc.2)
  change _ ∈ Icc (v.fst : ℝ) (v.snd : ℝ)
  simp only [real] at h₁ h₂
  exact ⟨le_trans (by exact_mod_cast hl) (sub_le_sub h₁ le_rfl),
    (sub_le_sub h₂ le_rfl).trans (by exact_mod_cast hu)⟩

theorem initialZ (ha : IsCosineRoot a) : cos (r0_of a) ∈ z.real := cosine (mem_origin ha)

theorem initialV (ha : IsCosineRoot a) : profileRef * cos (r0_of a) - 1 ∈ v.real :=
  state ref_mem (initialZ ha)

end ProfileRoot

theorem IsProfileTableTest.of_root {n : ℕ} {R : ℕ → ProfileRowData} (ha : IsCosineRoot a)
    (hv : ProfileRoot.v.real ≤ (R 0).v) (hz : ProfileRoot.z.real ≤ (R 0).mesh.z)
    (hs : ∀ i < n, IsProfileRowTest (profileTime a i) (R i) (R (i + 1)).v (R (i + 1)).mesh.z) :
    IsProfileTableTest a n R :=
  ⟨ProfileInterval.widen hv (ProfileRoot.initialV ha),
    ProfileInterval.widen hz (ProfileRoot.initialZ ha), hs⟩

end DelaunayDirect.EndRegions
