module

public import DelaunayDirect.GPMotion.ParabolaSites
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion

open Matrix

def incircleMatrix {R : Type*} [CommRing R] (u v : Fin 4 → R) : Matrix (Fin 4) (Fin 4) R :=
  .of fun i => ![u i, v i, u i ^ 2 + v i ^ 2, 1]

theorem det_incircleMatrix {R : Type*} [CommRing R] (u v : Fin 4 → R) :
    (incircleMatrix u v).det = -(liftMatrix u v).det := by
  have he : incircleMatrix u v = (liftMatrix u v).submatrix id (finRotate 4) := by
    ext i j
    fin_cases j <;> rfl
  have hs : Equiv.Perm.sign (finRotate 4) = -1 := by rw [sign_finRotate]; decide
  rw [he, det_permute', hs]
  simp

variable (p : Fin 4 → Pt)

theorem det_liftMatrix_sub_plane (L : LiftPlane) :
    ((liftMatrix (x ∘ p) (y ∘ p)).updateCol 3 fun i => height (p i) - L.eval (p i)).det =
      (liftMatrix (x ∘ p) (y ∘ p)).det := by
  let c : Fin 4 → ℝ := ![-L.a, -2 * x L.c, -2 * y L.c, 1]
  have he : (fun i => height (p i) - L.eval (p i)) =
      fun i => ∑ j, c j • liftMatrix (x ∘ p) (y ∘ p) i j := by
    funext i
    rw [← liftMatrix_height p i]
    simp [LiftPlane.eval, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_four,
      c, liftMatrix, x, y]
    ring
  rw [he, det_updateCol_sum, show c 3 = 1 from rfl, one_smul]

theorem det_liftMatrix_eq_orient_mul_slack {L : LiftPlane}
    (ha : L.eval (p 0) = height (p 0)) (hb : L.eval (p 1) = height (p 1))
    (hc : L.eval (p 2) = height (p 2)) :
    (liftMatrix (x ∘ p) (y ∘ p)).det =
      orientDet (p 0) (p 1) (p 2) * (height (p 3) - L.eval (p 3)) := by
  let B := (liftMatrix (x ∘ p) (y ∘ p)).updateCol 3 fun i => height (p i) - L.eval (p i)
  have hz (i : Fin 3) : B i.castSucc (Fin.last 3) = 0 := by
    change height (p i.castSucc) - L.eval (p i.castSucc) = 0
    fin_cases i <;> simp [ha, hb, hc]
  have hm : B.submatrix Fin.castSucc Fin.castSucc =
      orientMatrix (x ∘ p ∘ Fin.castSucc) (y ∘ p ∘ Fin.castSucc) := by
    ext i j
    fin_cases j <;> rfl
  rw [← det_liftMatrix_sub_plane p L, det_succ_column B (Fin.last 3), Fin.sum_univ_castSucc,
    Fin.succAbove_last, hm, det_orientMatrix]
  simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, zero_add]
  rw [show (-1 : ℝ) ^ ((Fin.last 3).val + (Fin.last 3).val) = 1 by norm_num, one_mul,
    mul_comm]
  rfl

theorem det_incircleMatrix_eq_neg_orient_mul_slack {L : LiftPlane}
    (ha : L.eval (p 0) = height (p 0)) (hb : L.eval (p 1) = height (p 1))
    (hc : L.eval (p 2) = height (p 2)) :
    (incircleMatrix (x ∘ p) (y ∘ p)).det =
      -orientDet (p 0) (p 1) (p 2) * (height (p 3) - L.eval (p 3)) := by
  rw [det_incircleMatrix, det_liftMatrix_eq_orient_mul_slack p ha hb hc, neg_mul]

private theorem vecMul_liftMatrix_eq_zero_iff (w : Fin 4 → ℝ) :
    w ᵥ* liftMatrix (x ∘ p) (y ∘ p) = 0 ↔
      ∑ i, w i = 0 ∧ ∑ i, w i • (p i, height (p i)) = 0 := by
  have hh (i) : height (p i) = x (p i) ^ 2 + y (p i) ^ 2 := (liftMatrix_height p i).symm
  rw [funext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_two,
    Prod.ext_iff, PiLp.ext_iff, Fin.forall_fin_two]
  simp [vecMul, dotProduct, liftMatrix, hh, Prod.fst_sum, Prod.snd_sum, WithLp.ofLp_sum,
    Finset.sum_apply, x, y, and_assoc]

theorem det_liftMatrix_eq_zero_iff_coplanar :
    (liftMatrix (x ∘ p) (y ∘ p)).det = 0 ↔
      Coplanar ℝ (Set.range fun i => (p i, height (p i))) := by
  rw [← exists_vecMul_eq_zero_iff, coplanar_iff_finrank_le_two,
    finrank_vectorSpan_le_iff_not_affineIndependent ℝ _ (Fintype.card_fin 4),
    affineIndependent_iff_of_fintype]
  constructor
  · rintro ⟨w, hw, he⟩ hi
    obtain ⟨hs, hz⟩ := (vecMul_liftMatrix_eq_zero_iff p w).mp he
    exact hw (funext (hi w hs (by rwa [Finset.weightedVSub_eq_linear_combination _ hs])))
  · intro h
    by_contra hn
    apply h
    intro w hs hz i
    rw [Finset.weightedVSub_eq_linear_combination _ hs] at hz
    have hw : w = 0 := by_contra fun hw =>
      hn ⟨w, hw, (vecMul_liftMatrix_eq_zero_iff p w).mpr ⟨hs, hz⟩⟩
    rw [hw, Pi.zero_apply]

theorem exists_disk_of_not_collinear {a b c : Pt} (h : ¬Collinear ℝ ({a, b, c} : Set Pt)) :
    ∃ O : Disk, a ∈ O.circle ∧ b ∈ O.circle ∧ c ∈ O.circle := by
  obtain ⟨L, hL⟩ := LiftPlane.exists_through (affineIndependent_iff_not_collinear_set.mpr h)
  let S := Set.range ![a, b, c]
  have hb : L.Below S := by
    rintro _ ⟨i, rfl⟩
    exact (hL i).le
  have hc (i : Fin 3) : ![a, b, c] i ∈ L.contacts S := ⟨Set.mem_range_self i, hL i⟩
  obtain ⟨O, _, _, he⟩ := LiftPlane.contact_disk hb (hc 0) (hc 1) (ne₁₂_of_not_collinear h)
  exact ⟨O, (he.subset (hc 0)).2, (he.subset (hc 1)).2, (he.subset (hc 2)).2⟩

theorem det_liftMatrix_eq_orient_mul_power {O : Disk}
    (ha : p 0 ∈ O.circle) (hb : p 1 ∈ O.circle) (hc : p 2 ∈ O.circle) :
    (liftMatrix (x ∘ p) (y ∘ p)).det =
      orientDet (p 0) (p 1) (p 2) * O.power (p 3) := by
  have he {a : Pt} (ha : a ∈ O.circle) :
      (LiftPlane.radial O.center O.radius).eval a = height a := by
    rw [eq_comm, ← sub_eq_zero, LiftPlane.radial_slack]
    exact (O.power_eq_zero_iff a).mpr ha
  rw [det_liftMatrix_eq_orient_mul_slack p (he ha) (he hb) (he hc), LiftPlane.radial_slack]
  rfl

variable (hn : ¬Collinear ℝ ({p 0, p 1, p 2} : Set Pt))
include hn

theorem det_liftMatrix_eq_zero_iff_mem_circle {O : Disk}
    (ha : p 0 ∈ O.circle) (hb : p 1 ∈ O.circle) (hc : p 2 ∈ O.circle) :
    (liftMatrix (x ∘ p) (y ∘ p)).det = 0 ↔ p 3 ∈ O.circle := by
  rw [det_liftMatrix_eq_orient_mul_power p ha hb hc, mul_eq_zero,
    orientDet_eq_zero_iff_collinear, or_iff_right hn, O.power_eq_zero_iff]

theorem det_liftMatrix_eq_zero_iff_cocircular :
    (liftMatrix (x ∘ p) (y ∘ p)).det = 0 ↔
      ∃ O : Disk, p 0 ∈ O.circle ∧ p 1 ∈ O.circle ∧ p 2 ∈ O.circle ∧ p 3 ∈ O.circle := by
  constructor
  · obtain ⟨O, ha, hb, hc⟩ := exists_disk_of_not_collinear hn
    exact fun hd => ⟨O, ha, hb, hc, (det_liftMatrix_eq_zero_iff_mem_circle p hn ha hb hc).mp hd⟩
  · rintro ⟨O, ha, hb, hc, hd⟩
    exact (det_liftMatrix_eq_zero_iff_mem_circle p hn ha hb hc).mpr hd

theorem coplanar_lifts_iff_cocircular :
    Coplanar ℝ (Set.range fun i => (p i, height (p i))) ↔
      ∃ O : Disk, p 0 ∈ O.circle ∧ p 1 ∈ O.circle ∧ p 2 ∈ O.circle ∧ p 3 ∈ O.circle := by
  rw [← det_liftMatrix_eq_zero_iff_coplanar, det_liftMatrix_eq_zero_iff_cocircular p hn]

theorem mem_openDisk_iff_incircle_pos {O : Disk}
    (ha : p 0 ∈ O.circle) (hb : p 1 ∈ O.circle) (hc : p 2 ∈ O.circle) :
    p 3 ∈ O.openDisk ↔
      0 < orientDet (p 0) (p 1) (p 2) * (incircleMatrix (x ∘ p) (y ∘ p)).det := by
  have ho := mt (orientDet_eq_zero_iff_collinear _ _ _).mp hn
  rw [← O.power_neg_iff, det_incircleMatrix, det_liftMatrix_eq_orient_mul_power p ha hb hc,
    mul_neg, ← mul_assoc, ← sq, ← mul_neg, mul_pos_iff_of_pos_left (sq_pos_of_ne_zero ho), neg_pos]

end DelaunayDirect.GPMotion
