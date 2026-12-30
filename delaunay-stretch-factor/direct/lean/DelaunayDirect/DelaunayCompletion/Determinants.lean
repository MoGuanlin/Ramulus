module

public import DelaunayDirect.Basic
import Mathlib.Geometry.Euclidean.Circumcenter
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion

def orient (a b c : Pt) : ℝ :=
  (x b - x a) * (y c - y a) - (y b - y a) * (x c - x a)

def liftDet (a b c d : Pt) : ℝ :=
  (x a ^ 2 + y a ^ 2) * orient b c d - (x b ^ 2 + y b ^ 2) * orient a c d +
  (x c ^ 2 + y c ^ 2) * orient a b d - (x d ^ 2 + y d ^ 2) * orient a b c

theorem orient_eq_zero_of_collinear {a b c : Pt}
    (h : Collinear ℝ ({a, b, c} : Set Pt)) : orient a b c = 0 := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (p₀ := a) (by simp)).mp h
  obtain ⟨r, hr⟩ := hv b (by simp)
  obtain ⟨s, hs⟩ := hv c (by simp)
  rw [hr, hs]
  simp only [orient, x, y, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem liftDet_eq_powers (O : Disk) (a b c d : Pt) :
    liftDet a b c d = O.power a * orient b c d - O.power b * orient a c d +
      O.power c * orient a b d - O.power d * orient a b c := by
  simp only [liftDet, Disk.power, dist_sq_coordinates, orient]
  ring

theorem liftDet_eq_neg_power {O : Disk} {a b c : Pt} (ha : a ∈ O.circle)
    (hb : b ∈ O.circle) (hc : c ∈ O.circle) (d : Pt) :
    liftDet a b c d = -orient a b c * O.power d := by
  rw [liftDet_eq_powers O, (O.power_eq_zero_iff a).mpr ha, (O.power_eq_zero_iff b).mpr hb,
    (O.power_eq_zero_iff c).mpr hc]
  ring

theorem mem_openDisk_iff_det_pos {O : Disk} {a b c : Pt} (ha : a ∈ O.circle)
    (hb : b ∈ O.circle) (hc : c ∈ O.circle) (hne : orient a b c ≠ 0) (d : Pt) :
    d ∈ O.openDisk ↔ 0 < orient a b c * liftDet a b c d := by
  rw [← O.power_neg_iff, liftDet_eq_neg_power ha hb hc,
    show orient a b c * (-orient a b c * O.power d) =
      orient a b c ^ 2 * -O.power d by ring,
    mul_pos_iff_of_pos_left (sq_pos_of_ne_zero hne), neg_pos]

variable {ι : Type*} {p q : ι → Pt}

structure StrictTests (p : ι → Pt) : Prop where
  triple : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → orient (p i) (p j) (p k) ≠ 0
  quad : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    liftDet (p i) (p j) (p k) (p l) ≠ 0

structure PreservesSigns (p q : ι → Pt) : Prop where
  triple : ∀ i j k, orient (p i) (p j) (p k) ≠ 0 →
    0 < orient (p i) (p j) (p k) * orient (q i) (q j) (q k)
  quad : ∀ i j k l, liftDet (p i) (p j) (p k) (p l) ≠ 0 →
    0 < liftDet (p i) (p j) (p k) (p l) * liftDet (q i) (q j) (q k) (q l)

theorem StrictTests.transfer (hp : StrictTests p) (h : PreservesSigns p q) : StrictTests q where
  triple i j k hij hik hjk :=
    right_ne_zero_of_mul (h.triple i j k (hp.triple i j k hij hik hjk)).ne'
  quad i j k l hij hik hil hjk hjl hkl :=
    right_ne_zero_of_mul (h.quad i j k l (hp.quad i j k l hij hik hil hjk hjl hkl)).ne'

theorem PreservesSigns.mem_openDisk_iff (h : PreservesSigns p q) (hp : StrictTests p)
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {O P : Disk} (hi : p i ∈ O.circle) (hj : p j ∈ O.circle) (hk : p k ∈ O.circle)
    (hi' : q i ∈ P.circle) (hj' : q j ∈ P.circle) (hk' : q k ∈ P.circle)
    (l : ι) : p l ∈ O.openDisk ↔ q l ∈ P.openDisk := by
  by_cases he : i = l ∨ j = l ∨ k = l
  · have hl : p l ∈ O.circle ∧ q l ∈ P.circle := by
      rcases he with rfl | rfl | rfl <;> constructor <;> assumption
    rw [← O.power_neg_iff, ← P.power_neg_iff,
      (O.power_eq_zero_iff _).mpr hl.1, (P.power_eq_zero_iff _).mpr hl.2]
  push Not at he
  have h₁ := hp.triple i j k hij hik hjk
  have h₂ := (hp.transfer h).triple i j k hij hik hjk
  rw [mem_openDisk_iff_det_pos hi hj hk h₁, mem_openDisk_iff_det_pos hi' hj' hk' h₂]
  have hs := mul_pos (h.triple i j k h₁)
    (h.quad i j k l (hp.quad i j k l hij hik he.1 hjk he.2.1 he.2.2))
  rw [mul_mul_mul_comm] at hs
  rcases mul_pos_iff.mp hs with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
  · exact iff_of_true h₃ h₄
  · exact iff_of_false h₃.not_gt h₄.not_gt

theorem exists_circumdisk {a b c : Pt} (h : orient a b c ≠ 0) :
    ∃ O : Disk, a ∈ O.circle ∧ b ∈ O.circle ∧ c ∈ O.circle := by
  have hn : ¬Collinear ℝ ({a, b, c} : Set Pt) := fun hc => h (orient_eq_zero_of_collinear hc)
  let T : Affine.Simplex ℝ Pt 2 := ⟨![a, b, c], affineIndependent_iff_not_collinear_set.mpr hn⟩
  exact ⟨⟨T.circumcenter, T.circumradius, T.circumradius_pos⟩, T.mem_circumsphere 0,
    T.mem_circumsphere 1, T.mem_circumsphere 2⟩

def EmptyTriple (p : ι → Pt) (i j k : ι) : Prop :=
  i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∃ O : Disk,
    p i ∈ O.circle ∧ p j ∈ O.circle ∧ p k ∈ O.circle ∧ ∀ l, p l ∉ O.openDisk

theorem PreservesSigns.emptyTriple_iff (h : PreservesSigns p q) (hp : StrictTests p)
    (i j k : ι) : EmptyTriple p i j k ↔ EmptyTriple q i j k := by
  unfold EmptyTriple
  refine and_congr_right fun hij => and_congr_right fun hik => and_congr_right fun hjk => ?_
  constructor
  · rintro ⟨O, hi, hj, hk, hempty⟩
    obtain ⟨P, hi', hj', hk'⟩ := exists_circumdisk ((hp.transfer h).triple i j k hij hik hjk)
    exact ⟨P, hi', hj', hk', fun l hl =>
      hempty l ((h.mem_openDisk_iff hp hij hik hjk hi hj hk hi' hj' hk' l).mpr hl)⟩
  · rintro ⟨P, hi', hj', hk', hempty⟩
    obtain ⟨O, hi, hj, hk⟩ := exists_circumdisk (hp.triple i j k hij hik hjk)
    exact ⟨O, hi, hj, hk, fun l hl =>
      hempty l ((h.mem_openDisk_iff hp hij hik hjk hi hj hk hi' hj' hk' l).mp hl)⟩

end DelaunayDirect.DelaunayCompletion
