module

public import DelaunayChains.SaturatedGates.WedgeTurns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates
open Filter Topology

variable {a c b p : Pt} {O : Disk} {α : Type*} {l : Filter α} {B : α → Pt}

theorem realign_y_eq_zero_iff (hac : a ≠ c) :
    y (realign 0 a c b) = 0 ↔ Collinear ℝ ({a, c, b} : Set Pt) := by
  have hline (t : ℝ) : realign 0 a c (AffineMap.lineMap a c t) =
      t • (!₂[dist a c, 0] : Pt) := by
    have he : realign 0 a c (AffineMap.lineMap a c t) =
        AffineMap.lineMap (realign 0 a c a) (realign 0 a c c) t :=
      (realign 0 a c).toAffineEquiv.apply_lineMap a c t
    rw [he, realign_left, realign_right, zero_add, AffineMap.lineMap_apply_module',
      sub_zero, add_zero]
  constructor
  · intro hy
    rw [Set.pair_comm c b, Set.insert_comm a b]
    apply collinear_insert_of_mem_affineSpan_pair
    refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨x (realign 0 a c b) / dist a c, ?_⟩
    apply (realign 0 a c).injective
    rw [hline]
    exact PiLp.ext (Fin.forall_fin_two.mpr
      ⟨div_mul_cancel₀ _ (dist_ne_zero.mpr hac), (mul_zero _).trans hy.symm⟩)
  · intro h
    have hm := h.mem_affineSpan_of_mem_of_ne (p₃ := b) (by simp) (by simp) (by simp) hac
    obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hm
    rw [hline]
    exact mul_zero t

private theorem bisectors_iff {d : ℝ} {z : Pt} (hd : 0 < d) (hy : y z ≠ 0) :
    dist !₂[d, 0] p = dist 0 p ∧ dist z p = dist 0 p ↔
      x p = d / 2 ∧ y p = (x z ^ 2 + y z ^ 2 - d * x z) / (2 * y z) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, ← sq_eq_sq₀ dist_nonneg dist_nonneg,
    dist_sq_coordinates, dist_sq_coordinates, dist_sq_coordinates,
    eq_div_iff (mul_ne_zero two_ne_zero hy)]
  change (d - x p) ^ 2 + (0 - y p) ^ 2 = (0 - x p) ^ 2 + (0 - y p) ^ 2 ∧
    (x z - x p) ^ 2 + (y z - y p) ^ 2 = (0 - x p) ^ 2 + (0 - y p) ^ 2 ↔ _
  constructor
  · rintro ⟨h₁, h₂⟩
    have hx : x p = d / 2 := by
      apply mul_left_cancel₀ hd.ne'
      linarith only [h₁]
    rw [hx] at h₂
    exact ⟨hx, by linarith only [h₂]⟩
  · rintro ⟨hx, he⟩
    rw [hx]
    exact ⟨by ring, by linarith only [he]⟩

def redrawCenter (a c b : Pt) : Pt :=
  let e := realign 0 a c
  let d := dist a c
  let z := e b
  e.symm !₂[d / 2, (x z ^ 2 + y z ^ 2 - d * x z) / (2 * y z)]

theorem eq_redrawCenter_iff (h : ¬Collinear ℝ ({a, c, b} : Set Pt)) :
    p = redrawCenter a c b ↔ dist c p = dist a p ∧ dist b p = dist a p := by
  have hac := ne₁₂_of_not_collinear h
  have hy := (realign_y_eq_zero_iff hac).not.mpr h
  rw [← dist_realign 0 a c c p, ← dist_realign 0 a c a p, ← dist_realign 0 a c b p,
    realign_left, realign_right, zero_add, bisectors_iff (dist_pos.mpr hac) hy,
    ← (realign 0 a c).injective.eq_iff, redrawCenter, AffineIsometryEquiv.apply_symm_apply]
  exact ⟨fun he => ⟨congrArg x he, congrArg y he⟩, fun he => PiLp.ext (Fin.forall_fin_two.mpr he)⟩

theorem tendsto_redrawCenter (h : ¬Collinear ℝ ({a, c, b} : Set Pt)) (hB : Tendsto B l (𝓝 b)) :
    Tendsto (fun t => redrawCenter a c (B t)) l (𝓝 (redrawCenter a c b)) := by
  have hy := (realign_y_eq_zero_iff (ne₁₂_of_not_collinear h)).not.mpr h
  have hz := ((realign 0 a c).continuous.tendsto b).comp hB
  have hx := tendsto_x hz
  have hv := tendsto_y hz
  have hh := (((hx.pow 2).add (hv.pow 2)).sub (hx.const_mul (dist a c))).div
    (hv.const_mul 2) (mul_ne_zero two_ne_zero hy)
  exact ((realign 0 a c).symm.continuous.tendsto _).comp
    (tendsto_vec₂ (tendsto_const_nhds (x := dist a c / 2)) hh)

structure InscribedTriple (O : Disk) (a c b : Pt) : Prop where
  noncollinear : ¬Collinear ℝ ({a, c, b} : Set Pt)
  apex : a ∈ O.circle
  fixed : c ∈ O.circle
  moving : b ∈ O.circle

def redrawDisk (O : Disk) (a c b : Pt) : Disk := diskThrough O a (redrawCenter a c b)

namespace InscribedTriple

variable (h : InscribedTriple O a c b)
include h

theorem swap : InscribedTriple O a b c :=
  ⟨by rw [Set.pair_comm b c]; exact h.noncollinear, h.apex, h.moving, h.fixed⟩

theorem center_eq : redrawCenter a c b = O.center := by
  apply Eq.symm
  rw [eq_redrawCenter_iff h.noncollinear, (O.mem_circle a).mp h.apex]
  exact ⟨(O.mem_circle c).mp h.fixed, (O.mem_circle b).mp h.moving⟩

theorem initial : redrawDisk O a c b = O := by
  simp [redrawDisk, diskThrough, h.center_eq, (O.mem_circle a).mp h.apex, O.radius_pos]

theorem redraw (hB : Tendsto B l (𝓝 b)) :
    DiskTendsto (fun t => redrawDisk O a c (B t)) l O ∧
      ∀ᶠ t in l, InscribedTriple (redrawDisk O a c (B t)) a c (B t) := by
  have hp := tendsto_redrawCenter h.noncollinear hB
  rw [h.center_eq] at hp
  obtain ⟨hd, ha⟩ := diskThrough_spec h.apex hp
  have hac := ne₁₂_of_not_collinear h.noncollinear
  have hy := (realign_y_eq_zero_iff hac).not.mpr h.noncollinear
  have hv := tendsto_y (((realign 0 a c).continuous.tendsto b).comp hB)
  refine ⟨hd, ?_⟩
  filter_upwards [ha, hv.eventually_ne hy] with t hat hyt
  have hn : ¬Collinear ℝ ({a, c, B t} : Set Pt) := (realign_y_eq_zero_iff hac).not.mp hyt
  obtain ⟨hc, hb⟩ := (eq_redrawCenter_iff hn).mp rfl
  have hr := (Disk.mem_circle _ _).mp hat
  exact ⟨hn, hat, (Disk.mem_circle _ _).mpr (hc.trans hr), (Disk.mem_circle _ _).mpr (hb.trans hr)⟩

end InscribedTriple

open Ladder

theorem Wedge.inscribed {n : ℕ} {C : DiskChain n} {i : Fin (n + 1)} {s : Side}
    (h : Wedge C i s) :
    InscribedTriple (C.disk i) (C.pos (tag i.castSucc s))
      (C.pos (tag i.castSucc (opposite s))) (C.pos (tag i.succ (opposite s))) :=
  ⟨h.noncollinear, C.entrance_on i s, C.entrance_on i _, C.exit_on i _⟩

end DelaunayChains.SaturatedGates
