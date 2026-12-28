module

public import DelaunayDirect.LowerGP.OrdinaryDirections
public import DelaunayDirect.LowerGP.CoreClosing
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Real Set Filter Topology

variable {R : ODERootData} {h : ℝ} {i j K : ℕ}

private theorem fan_bearing_mem (θ a : ℝ) {d : ℝ} (hd : 0 < d) (hi : i < j) :
    θ + (π / 2 - a + (2 * i + 1) * d) ∈
      Ioo (θ + π / 2 - a) (θ + π / 2 - a + 2 * (j * d)) := by
  have hi' := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt hi)) hd.le
  rw [Nat.cast_succ, add_mul, one_mul] at hi'
  exact ⟨by linarith only [hd, mul_nonneg (Nat.cast_nonneg i) hd.le],
    by linarith only [hd, hi']⟩

namespace ContactFan

variable {B : OrdinaryRun R} (W : OrdinaryPath B)

def unsignedBearing (i : ℕ) : ℝ :=
  W.angle B.stop + (π / 2 - arcsin R.s + (2 * i + 1) * d B)

theorem bearing_eq (i : ℕ) : bearing W i = W.ν * unsignedBearing W i := rfl

theorem mem_bearings_iff {s φ : ℝ} :
    φ ∈ bearings W s j ↔ W.ν = s ∧ ∃ i < j, s * unsignedBearing W i = φ := by
  by_cases hs : W.ν = s <;> simp [bearings, hs, bearing_eq]

theorem unsignedBearing_mem_expanded {e δ : ℝ} (hd : 0 < d B)
    (hθ : |W.angle B.stop - R.p| ≤ e)
    (hv : |stop W * d B - (R.s + R.t_star)| ≤ δ) (hi : i < stop W) :
    unsignedBearing W i ∈ Icc (R.p + arccos R.s - (e + 2 * δ))
      (R.p + R.s + R.t_star + arccos R.t_star + (e + 2 * δ)) := by
  have hf := fan_bearing_mem (W.angle B.stop) (arcsin R.s) hd hi
  rw [unsignedBearing, arccos_eq_pi_div_two_sub_arcsin, arccos_eq_pi_div_two_sub_arcsin]
  exact ⟨by linarith only [hf.1, (abs_le.mp hθ).1, (abs_nonneg _).trans hv],
    by linarith only [hf.2, (abs_le.mp hθ).2, (abs_le.mp hv).2, param_sub_root R]⟩

theorem bearings_mem (H : ∀ i < stop W, unsignedBearing W i ∈ Ioo 0.45 1.96) :
    (∀ φ ∈ bearings W (-1) (stop W), φ ∈ Ioo (-1.96) (-0.45)) ∧
    (∀ φ ∈ bearings W 1 (stop W), φ ∈ Ioo 0.45 1.96) := by
  constructor
  · intro φ hφ
    obtain ⟨_, i, hi, rfl⟩ := (mem_bearings_iff W).mp hφ
    rw [neg_one_mul]
    exact ⟨neg_lt_neg (H i hi).2, neg_lt_neg (H i hi).1⟩
  · intro φ hφ
    obtain ⟨_, i, hi, rfl⟩ := (mem_bearings_iff W).mp hφ
    rw [one_mul]
    exact H i hi

end ContactFan

namespace BlockBounds

open ContactFan OrdinaryRun

variable (b : BlockBounds R)

def contactBearingCoeff : ℝ :=
  b.angleCoeff + angleDriftBound R b.ℓ₀ b.z₀ + 11 / scale R b.ℓ₀ b.z₀

variable {b} in
def State.ContactDirections (E : b.State h) : Prop :=
  ∀ i < stop E.path, unsignedBearing E.path i ∈ Ioo 0.45 1.96

theorem eventually_contact_directions :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ E : b.State h, Transition E.entry → E.ContactDirections := by
  filter_upwards [eventually_Icc_subset_Ioo b.contactBearingCoeff R.lower_contact_fan]
    with h hgap E T i hi
  have hθ := E.path.abs_angle_stop_sub_p_lt E.entry.valid E.entry.angle
  have hv := abs_angle_sub_root_lt E.path E.entry.valid T.small
  apply hgap
  rw [show b.contactBearingCoeff * h =
    (b.angleCoeff + angleDriftBound R b.ℓ₀ b.z₀ + 1 / scale R b.ℓ₀ b.z₀) * h +
      2 * (5 * (h / scale R b.ℓ₀ b.z₀)) by unfold contactBearingCoeff; ring]
  exact unsignedBearing_mem_expanded E.path (d_mem E.entry.valid).1 hθ.le hv.le hi

end BlockBounds

namespace ClosingFan.Path

variable {L : ℝ} (W : Path h L)
local notation "J" => count h L
local notation "b" => angle h L

theorem bearing_mem (hi : i < J) :
    W.bearing i ∈ Ioo (W.θ₀ + π / 2 - b) (W.θ₀ + π / 2 + b) := by
  have hf := fan_bearing_mem W.θ₀ b W.valid.d_mem.1 hi
  rw [W.valid.count_mul_d, show W.θ₀ + π / 2 - b + 2 * b = W.θ₀ + π / 2 + b by ring] at hf
  exact hf

theorem bearings_mem {l u : ℝ} (hl : l ≤ W.θ₀ + π / 2 - b) (hu : W.θ₀ + π / 2 + b ≤ u) :
    ∀ φ ∈ W.bearings J, φ ∈ Ioo l u := by
  simp only [bearings, List.forall_mem_map, List.mem_range]
  exact fun _ hi => Ioo_subset_Ioo hl hu (W.bearing_mem hi)

end ClosingFan.Path

namespace FixedBlocks

open BlockBounds ClosingFan

theorem eventually_closing_directions (C : DirectLowerNumericCert R) (he : Even K) (hK : 2 ≤ K) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ (F : FixedBlocks R h K)
      (V : ClosingFan.Valid h (dist F.last.path.P₀.A F.last.path.P₀.B)),
      F.last.precedingAngle < F.closingAngle ∧
      ∀ φ ∈ (F.closingPath he V).bearings F.closingCount, φ ∈ Ioo 0.45 1.96 := by
  let δ := min (R.q + π / 2 - b₀ - 0.45) (1.96 - (R.q + π / 2 + b₀))
  have hp : 0 < δ / 2 := half_pos (lt_min (sub_pos.mpr R.lower_closing_fan.1)
    (sub_pos.mpr R.lower_closing_fan.2))
  have hl : δ ≤ R.q + π / 2 - b₀ - 0.45 := min_le_left ..
  have hu : δ ≤ 1.96 - (R.q + π / 2 + b₀) := min_le_right ..
  filter_upwards [eventually_closing_angle C he hK hp,
    eventually_mul_mesh_lt (stage R K).angleCoeff hp] with h hf hm
  obtain ⟨F, _, V, hb, hr⟩ := hf
  have hθ := abs_lt.mp ((F.abs_angle_sub_q_le (two_pos.trans_le hK)).trans_lt hm)
  have hb' := (abs_lt.mp hb).2
  refine ⟨F, V, hr, (F.closingPath he V).bearings_mem ?_ ?_⟩
  · change 0.45 ≤ F.last.path.θ₀ + π / 2 - F.closingAngle
    linarith only [hl, hθ.1, hb']
  · change F.last.path.θ₀ + π / 2 + F.closingAngle ≤ 1.96
    linarith only [hu, hθ.2, hb']

theorem eventually_contact_directions (R : ODERootData) (K : ℕ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ F : FixedBlocks R h K, ∀ i (hi : i < K),
      (F.state i hi.le).ContactDirections := by
  have ha : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i : Fin K, ∀ E : (stage R i).State h,
      Transition E.entry → E.ContactDirections :=
    eventually_all.mpr fun i => (stage R i).eventually_contact_directions
  filter_upwards [ha] with h hall F i hi
  exact hall ⟨i, hi⟩ _ (F.transition hi)

structure ForwardDirections (F : FixedBlocks R h K) (he : Even K)
    (V : ClosingFan.Valid h (dist F.last.path.P₀.A F.last.path.P₀.B)) : Prop where
  ordinary : ∀ i (hi : i < K), F.OrdinaryDirections hi
  contact : ∀ i (hi : i < K), (F.state i hi.le).ContactDirections
  closing : ∀ φ ∈ (F.closingPath he V).bearings F.closingCount, φ ∈ Ioo 0.45 1.96

theorem eventually_forward_directions (C : DirectLowerNumericCert R) (he : Even K) (hK : 2 ≤ K) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ (F : FixedBlocks R h K)
      (V : ClosingFan.Valid h (dist F.last.path.P₀.A F.last.path.P₀.B)),
      F.last.precedingAngle < F.closingAngle ∧ F.ForwardDirections he V := by
  filter_upwards [eventually_ordinary_directions C K, eventually_contact_directions R K,
    eventually_closing_directions C he hK] with h ho hc hf
  obtain ⟨_, ho⟩ := ho
  obtain ⟨F, V, hr, hb⟩ := hf
  exact ⟨F, V, hr, ho, hc F, hb⟩

variable (F : FixedBlocks R h K) (he : Even K)
    (V : ClosingFan.Valid h (dist F.last.path.P₀.A F.last.path.P₀.B))

def upperBearings : List ℝ :=
  InitialFan.bearings h (InitialFan.stop h) ++ F.blockBearings (-1) K le_rfl

def lowerBearings : List ℝ :=
  F.blockBearings 1 K le_rfl ++ (F.closingPath he V).bearings F.closingCount

private theorem exists_block_suffix (hK : 0 < K) {s : ℝ} {I : Set ℝ}
    (hc : let W := (F.state 0 hK.le).path
          ∀ φ ∈ ContactFan.bearings W s (ContactFan.stop W), φ ∈ I)
    (hl : ∀ i, 0 < i → ∀ hi : i < K, ∀ φ ∈ (F.state i hi.le).bearings s, φ ∈ I) :
    ∃ tail, F.blockBearings s K le_rfl = (F.state 0 hK.le).ordinaryBearings s ++ tail ∧
      ∀ φ ∈ tail, φ ∈ I := by
  cases K with
  | zero => exact (Nat.lt_irrefl _ hK).elim
  | succ k =>
    rw [blockBearings, List.finRange_succ, List.flatMap_cons, State.bearings_eq,
      List.append_assoc]
    refine ⟨_, rfl, List.forall_mem_append.mpr ⟨hc, List.forall_mem_flatMap.mpr ?_⟩⟩
    intro j hj
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hj
    exact hl _ (Nat.succ_pos _) i.succ.isLt

namespace ForwardDirections

variable {F he V} (H : F.ForwardDirections he V)
include H

theorem later_mem (hp : 0 < i) (hi : i < K) :
    let E := F.state i hi.le
    (∀ φ ∈ E.bearings (-1), φ ∈ Ioo (-1.96) (-0.45)) ∧
    (∀ φ ∈ E.bearings 1, φ ∈ Ioo 0.45 1.96) := by
  have ho := H.ordinary i hi
  rw [OrdinaryDirections, ite_eq_right hp.ne'] at ho
  have hc := ContactFan.bearings_mem _ (H.contact i hi)
  dsimp only
  rw [State.bearings_eq, State.bearings_eq]
  exact ⟨List.forall_mem_append.mpr ⟨ho.1, hc.1⟩, List.forall_mem_append.mpr ⟨ho.2, hc.2⟩⟩

theorem upper (hK : 0 < K) :
    let first := (F.state 0 hK.le).ordinaryBearings (-1)
    ∃ tail, F.upperBearings = InitialFan.bearings h (InitialFan.stop h) ++ (first ++ tail) ∧
      (∀ φ ∈ first, φ ∈ Ioo (-1.75) (-0.74)) ∧ (∀ φ ∈ tail, φ ∈ Ioo (-1.96) (-0.45)) := by
  have hc := ContactFan.bearings_mem _ (H.contact 0 hK)
  obtain ⟨tail, ht, hm⟩ := F.exists_block_suffix hK hc.1 (fun _ hp hi => (H.later_mem hp hi).1)
  exact ⟨tail, by rw [upperBearings, ht], (H.ordinary 0 hK).1, hm⟩

theorem lower (hK : 0 < K) :
    let first := (F.state 0 hK.le).ordinaryBearings 1
    ∃ tail, F.lowerBearings he V = first ++ tail ∧
      (∀ φ ∈ first, φ ∈ Ioo (-0.28) 0.72) ∧ (∀ φ ∈ tail, φ ∈ Ioo 0.45 1.96) := by
  have hc := ContactFan.bearings_mem _ (H.contact 0 hK)
  obtain ⟨tail, ht, hm⟩ := F.exists_block_suffix hK hc.2 (fun _ hp hi => (H.later_mem hp hi).2)
  exact ⟨tail ++ (F.closingPath he V).bearings F.closingCount,
    by rw [lowerBearings, ht, List.append_assoc], (H.ordinary 0 hK).2,
    List.forall_mem_append.mpr ⟨hm, H.closing⟩⟩

end ForwardDirections

end FixedBlocks

end DelaunayDirect.LowerGP
