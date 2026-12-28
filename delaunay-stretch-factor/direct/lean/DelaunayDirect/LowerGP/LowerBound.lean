module

public import DelaunayDirect.LowerGP.PerturbedRatio
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Order.Filter.AtTopBot.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section

namespace DelaunayDirect
namespace LowerGP

open Filter Set

variable {R : ODERootData}

theorem Dyadic.exists_even_eventually_rational_perturbation (C : DirectLowerNumericCert R)
    {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ∃ K : ℕ, Even K ∧ 2 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧ R.U_star - a₀ / 4 < ratio R K n ∧
      ∃ (S : Finset Point) (T : LegalDelaunay S) (a b : S) (f : S → ℝ),
        a ≠ b ∧ 0.88 < dist a b ∧ Admissible T f ∧ ratio R K n = (f a - f b) / dist a b ∧
        ∀ ρ ξ : ℝ, 0 < ρ → 0 < ξ → ∃ P : RationalPerturbation T f ρ ξ,
          R.U_star - a₀ / 2 < P.ratio a b ∧
          R.U_star - a₀ / 2 <
            d_D P.legal.default (P.move a) (P.move b) / dist (P.move a) (P.move b) := by
  have hδ : 0 < a₀ / 4 := by positivity
  obtain ⟨K, he, hK, ht⟩ := (Nat.frequently_even.and_eventually
    ((eventually_ge_atTop 2).and (eventually_ratio_gt C hδ))).exists
  refine ⟨K, he, hK, ?_⟩
  filter_upwards [ht he, eventually_rational_perturbation C he hK] with n hr hn
  obtain ⟨hn, S, T, a, b, f, hab, hd, hf, heq, hp⟩ := hn
  refine ⟨hn, hr, S, T, a, b, f, hab, hd, hf, heq, fun ρ ξ hρ hξ => ?_⟩
  obtain ⟨P, hl, hs⟩ := hp ρ (a₀ / 4) ξ hρ hδ hξ
  have hgap : R.U_star - a₀ / 2 < ratio R K n - a₀ / 4 := by linarith only [hr]
  exact ⟨P, hgap.trans hl, hgap.trans hs⟩

theorem strictAdmissible_iff_sq {S : Finset Point} {T : LegalDelaunay S} {f : S → ℝ} :
    StrictAdmissible T f ↔
      ∀ ⦃x y : S⦄, T.graph.Adj x y → (f x - f y) ^ 2 < dist x y ^ 2 := by
  have h (x y : S) : (f x - f y) ^ 2 < dist x y ^ 2 ↔ |f x - f y| < dist x y := by
    rw [← sq_abs, sq_lt_sq₀ (abs_nonneg _) dist_nonneg]
  exact ⟨fun hf x y he => (h x y).mpr (hf he), fun hf x y he => (h x y).mp (hf he)⟩

theorem lt_labelRatio_iff_sq {S : Finset Point} {a b : S} (hab : a ≠ b)
    (q : S → ℚ) {t : ℝ} (ht : 0 ≤ t) :
    t < ((q a : ℝ) - q b) / dist a b ↔
      q b < q a ∧ t ^ 2 * dist a b ^ 2 < ((q a : ℝ) - q b) ^ 2 := by
  have hd := dist_pos.mpr hab
  have hm := mul_nonneg ht hd.le
  rw [lt_div_iff₀ hd, ← mul_pow, ← Rat.cast_lt (K := ℝ)]
  constructor
  · intro h
    have hp := hm.trans_lt h
    exact ⟨sub_pos.mp hp, (sq_lt_sq₀ hm hp.le).mpr h⟩
  · rintro ⟨hp, hs⟩
    exact (sq_lt_sq₀ hm (sub_pos.mpr hp).le).mp hs

theorem bounds_of_sq_tests {S : Finset Point} {T : LegalDelaunay S} {a b : S} (hab : a ≠ b)
    {q : S → ℚ} (he : ∀ ⦃x y : S⦄, T.graph.Adj x y → ((q x : ℝ) - q y) ^ 2 < dist x y ^ 2)
    {t : ℝ} (ht : 0 ≤ t) (hq : q b < q a)
    (hs : t ^ 2 * dist a b ^ 2 < ((q a : ℝ) - q b) ^ 2) :
    StrictAdmissible T (fun p => q p) ∧ t < ((q a : ℝ) - q b) / dist a b ∧
      t < d_D T a b / dist a b := by
  have hf : StrictAdmissible T (fun p => q p) := strictAdmissible_iff_sq.mpr he
  have hr := (lt_labelRatio_iff_sq hab q ht).mpr ⟨hq, hs⟩
  exact ⟨hf, hr, hr.trans_le (div_le_div_of_nonneg_right
    (le_of_abs_le (hf.admissible.le_d_D a b)) dist_nonneg)⟩

theorem exists_rational_candidate (C : DirectLowerNumericCert R) {a₀ B : ℚ}
    (ha : (a₀ : ℝ) ∈ Ioo 0 1) (hB : (B : ℝ) ∈ Ico R.U_star (R.U_star + a₀ / 4)) :
    ∃ (S : Finset Point) (T : LegalDelaunay S) (a b : S) (q : S → ℚ),
      (∀ p : S, RationalPoint p) ∧ GeneralPosition S ∧ (∀ L : LegalDelaunay S, L = T) ∧
      a ≠ b ∧ (∀ ⦃x y : S⦄, T.graph.Adj x y → ((q x : ℝ) - q y) ^ 2 < dist x y ^ 2) ∧
      q b < q a ∧ ((B : ℝ) - a₀) ^ 2 * dist a b ^ 2 < ((q a : ℝ) - q b) ^ 2 := by
  obtain ⟨_, _, _, hn⟩ := Dyadic.exists_even_eventually_rational_perturbation C ha.1
  obtain ⟨_, _, _, S, T, a, b, f, hab, _, _, _, hp⟩ := hn.exists
  obtain ⟨P, hr, _⟩ := hp a₀ a₀ ha.1 ha.1
  have hne := P.move.injective.ne hab
  have ht := sub_pos.mpr (ha.2.trans (R.price_bounds.1.trans_le hB.1))
  have hgap : (B : ℝ) - a₀ < R.U_star - a₀ / 2 := by linarith only [ha.1, hB.2]
  exact ⟨P.sites, P.legal.default, P.move a, P.move b, P.label, P.rational, P.generalPosition,
    P.legal.uniq, hne, strictAdmissible_iff_sq.mp P.strict,
    (lt_labelRatio_iff_sq hne P.label ht.le).mp (hgap.trans hr)⟩

theorem delaunay_direct_lower_bound (C : DirectLowerNumericCert R) (ε : ℝ) (hε : 0 < ε) :
    ∃ (S : Finset Point) (T : LegalDelaunay S) (a b : S) (q : S → ℚ),
      (∀ p : S, RationalPoint p) ∧ GeneralPosition S ∧ (∀ L : LegalDelaunay S, L = T) ∧
      a ≠ b ∧ StrictAdmissible T (fun p => q p) ∧ q b < q a ∧
      R.U_star - ε < ((q a : ℝ) - q b) / dist a b ∧
      R.U_star - ε < d_D T a b / dist a b := by
  obtain ⟨a₀, ha, hsmall⟩ := exists_rat_btwn (lt_min zero_lt_one hε)
  obtain ⟨ha₁, haε⟩ := lt_min_iff.mp hsmall
  have hδ : 0 < (a₀ : ℝ) / 4 := by positivity
  obtain ⟨B, hlo, hhi⟩ := exists_rat_btwn (lt_add_of_pos_right R.U_star hδ)
  obtain ⟨S, T, a, b, q, hrat, hgp, hu, hab, he, hq, hs⟩ :=
    exists_rational_candidate C (a₀ := a₀) (B := B) ⟨ha, ha₁⟩ ⟨hlo.le, hhi⟩
  have ht := sub_pos.mpr (ha₁.trans (R.price_bounds.1.trans hlo))
  obtain ⟨hf, hr, hd⟩ := bounds_of_sq_tests hab he ht.le hq hs
  have hl := sub_lt_sub hlo haε
  exact ⟨S, T, a, b, q, hrat, hgp, hu, hab, hf, hq, hl.trans hr, hl.trans hd⟩

theorem exists_generalPosition_stretch (C : DirectLowerNumericCert R) {ε : ℝ} (hε : 0 < ε) :
    ∃ r ∈ stretchSet GeneralPosition, R.U_star - ε < r := by
  obtain ⟨S, T, a, b, _, _, hgp, _, hab, _, _, _, hs⟩ := delaunay_direct_lower_bound C ε hε
  exact ⟨_, ⟨S, T, a, b, hgp, hab, rfl⟩, hs⟩

theorem U_star_le_C_D_gp (C : DirectLowerNumericCert R)
    (hb : BddAbove (stretchSet GeneralPosition)) : R.U_star ≤ C_D_gp :=
  le_C_D_gp_of_witnesses hb fun _ => exists_generalPosition_stretch C

theorem numeric_lower_bound (C : DirectLowerNumericCert R)
    (hb : BddAbove (stretchSet GeneralPosition)) : 1.59349860184618 < C_D_gp :=
  R.price_bracket.1.trans_le (U_star_le_C_D_gp C hb)

theorem lower_bound_chain (C : DirectLowerNumericCert R)
    (hb : BddAbove (stretchSet fun _ => True)) :
    1.59349860184618 < R.U_star ∧ R.U_star ≤ C_D_gp ∧ C_D_gp ≤ C_D :=
  ⟨R.price_bracket.1, U_star_le_C_D_gp C (hb.mono stretchSet_gp_subset), C_D_gp_le_C_D hb⟩

end LowerGP

export LowerGP (delaunay_direct_lower_bound U_star_le_C_D_gp)

end DelaunayDirect
