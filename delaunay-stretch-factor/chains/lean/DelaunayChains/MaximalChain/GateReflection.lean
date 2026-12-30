module

public import DelaunayChains.MaximalChain.WedgeVariation
public import DelaunayChains.MaximalChain.ChordPositions
public import Mathlib.Geometry.Euclidean.Projection
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import DelaunayChains.ChainReduction.Faces
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open AffineSubspace EuclideanGeometry Filter Topology Ladder Side

def centerAngle (A B : Disk) : ℝ :=
  Real.arctan ((y B.center - y A.center) / (x B.center - x A.center))

theorem reflection_mem_circle_iff {L : AffineSubspace ℝ Pt} [Nonempty L]
    {O : Disk} (h : O.center ∈ L) (p : Pt) : reflection L p ∈ O.circle ↔ p ∈ O.circle := by
  rw [O.mem_circle, O.mem_circle, dist_comm, dist_reflection_eq_of_mem _ h, dist_comm]

namespace IsChord

variable {A B : Disk} {a b : Pt} (ha : IsChord A a b) (hb : IsChord B a b)

theorem center_mem_perpBisector (h : IsChord A a b) : A.center ∈ perpBisector a b :=
  mem_perpBisector_iff_dist_eq'.mpr
    (((A.mem_circle a).mp h.upper_on).trans ((A.mem_circle b).mp h.lower_on).symm)

variable (hx : x A.center < x B.center)
include ha hb hx

theorem centerAngle_eq : centerAngle A B = chordPhi a b := by
  change Real.arctan (y (B.center - A.center) / x (B.center - A.center)) = _
  rw [ha.center_step hb, ha.normal_eq]
  let d := chordOffset B a b - chordOffset A a b
  change Real.arctan (d * Real.sin (chordPhi a b) / (d * Real.cos (chordPhi a b))) = _
  rw [mul_div_mul_left _ _ (sub_pos.mpr (ha.offset_lt hb hx)).ne', ← Real.tan_eq_sin_div_cos,
    Real.arctan_tan ha.phi_mem.1 ha.phi_mem.2]

theorem reflection_upper : reflection line[ℝ, A.center, B.center] a = b := by
  have hline : line[ℝ, A.center, B.center] ≤ perpBisector a b :=
    affineSpan_pair_le_of_mem_of_mem ha.center_mem_perpBisector hb.center_mem_perpBisector
  have hne : A ≠ B := fun e => hx.ne (congrArg (fun O => x O.center) e)
  have hm : reflection line[ℝ, A.center, B.center] a ∈ A.circle ∩ B.circle :=
    ⟨(reflection_mem_circle_iff (left_mem_affineSpan_pair ℝ _ _) _).mpr ha.upper_on,
      (reflection_mem_circle_iff (right_mem_affineSpan_pair ℝ _ _) _).mpr hb.upper_on⟩
  refine (Disk.eq_or_eq_of_mem_circles hne ha.ne ⟨ha.upper_on, hb.upper_on⟩
    ⟨ha.lower_on, hb.lower_on⟩ hm).resolve_left fun he => ?_
  exact ha.ne (left_mem_perpBisector.mp (hline ((reflection_eq_self_iff a).mp he)))

theorem reflection_angle {O : Disk} (ho : IsChord O a b) :
    O.arcPos lower (reflection line[ℝ, A.center, B.center] a) =
      O.arcPos upper a + 2 * centerAngle A B := by
  rw [ha.reflection_upper hb hx, ha.centerAngle_eq hb hx, ho.arcPos_eq.1, ho.arcPos_eq.2]
  ring

end IsChord

variable {n : ℕ}

theorem HasLabeledGates.lower_arcPos {O : Fin (n + 1) → Disk} {p : Fin n → Side → Pt}
    (h : HasLabeledGates O p) (k : Fin n) (i : Fin (n + 1)) (hi : i = k.castSucc ∨ i = k.succ) :
    (O i).arcPos lower (p k lower) =
      (O i).arcPos upper (p k upper) + 2 * centerAngle (O k.castSucc) (O k.succ) := by
  have ha := h.isChord _ k (.inl rfl)
  have hb := h.isChord _ k (.inr rfl)
  have hx := h.centers k.castSucc_lt_succ
  simpa only [ha.reflection_upper hb hx] using ha.reflection_angle hb hx (h.isChord i k hi)

namespace wedgeVariation

variable (C : DiskChain (n + 1)) (j : Fin n)

def angleChange (k : Fin (n + 1)) (s : ℝ) : ℝ :=
  centerAngle ((wedgeVariation C j s).disk k.castSucc) ((wedgeVariation C j s).disk k.succ) -
    centerAngle (C.disk k.castSucc) (C.disk k.succ)

theorem tendsto_angleChange (k : Fin (n + 1)) :
    Tendsto (angleChange C j k) (𝓝[>] 0) (𝓝 0) := by
  have hx (i) := (continuous_x.tendsto _).comp (tendsto_disk C j i).center
  have hy (i) := (continuous_y.tendsto _).comp (tendsto_disk C j i).center
  have hslope := ((hy k.succ).sub (hy k.castSucc)).div ((hx k.succ).sub (hx k.castSucc))
    (sub_pos.mpr (C.centers k.castSucc_lt_succ)).ne'
  have hφ := (Real.continuous_arctan.tendsto _).comp hslope
  have h := hφ.sub_const (centerAngle (C.disk k.castSucc) (C.disk k.succ))
  rw [centerAngle, sub_self] at h
  exact h

theorem angleChange_signs {s : ℝ} (hs : 0 < s) :
    0 < angleChange C j j.castSucc s ∧ angleChange C j j.succ s < 0 := by
  constructor
  · rw [angleChange, middle, disk_eq C j s j.castSucc.castSucc_lt_succ.ne, sub_pos]
    exact Real.arctan_strictMono (div_lt_div_of_pos_right
      (sub_lt_sub_right (lt_add_of_pos_right _ hs) _)
      (sub_pos.mpr (C.centers j.castSucc.castSucc_lt_succ)))
  · rw [angleChange, Fin.castSucc_succ, middle, disk_eq C j s j.succ.castSucc_lt_succ.ne', sub_neg]
    exact Real.arctan_strictMono (div_lt_div_of_pos_right
      (sub_lt_sub_left (lt_add_of_pos_right _ hs) _)
      (sub_pos.mpr (C.centers j.succ.castSucc_lt_succ)))

variable {C j} (h : UpperWedge C j)
include h

theorem eventually_lower_arcPos :
    ∀ᶠ s in 𝓝[>] 0, ∀ (k : Fin (n + 1)) (i : Fin (n + 2)),
      (i = k.castSucc ∨ i = k.succ) → i ≠ j.castSucc.succ →
      (C.disk i).arcPos lower ((wedgeVariation C j s).pos (.gate k lower)) =
        (C.disk i).arcPos lower (C.pos (.gate k lower)) + 2 * angleChange C j k s := by
  have h₀ : HasLabeledGates C.disk (fun k b => C.pos (.gate k b)) :=
    ⟨C.centers, C.crossing, C.straddle⟩
  filter_upwards [eventually_contacts C j, eventually_upper h] with s ht hu k i hi hne
  have he := ht.toHasLabeledGates.lower_arcPos k i hi
  rw [disk_eq C j s hne, hu] at he
  rw [he, h₀.lower_arcPos k i hi, angleChange]
  ring

theorem eventually_lower_rotation :
    ∀ᶠ s in 𝓝[>] 0, ∀ (k : Fin (n + 1)) (i : Fin (n + 2)),
      (i = k.castSucc ∨ i = k.succ) → i ≠ j.castSucc.succ →
      (wedgeVariation C j s).pos (.gate k lower) =
        rotateAbout (C.disk i).center (2 * angleChange C j k s) (C.pos (.gate k lower)) := by
  filter_upwards [eventually_contacts C j, eventually_lower_arcPos h] with s ht he k i hi hne
  have hp := (ht.toHasLabeledGates.isChord i k hi).lower_on
  rw [disk_eq C j s hne] at hp
  conv_lhs => rw [← (C.disk i).arcPoint_arcPos lower hp, he k i hi hne]
  conv_rhs => rw [← (C.disk i).arcPoint_arcPos lower (gate_on_incident C i k hi lower),
    rotateAbout_arcPoint, rotationSign, one_mul]

end wedgeVariation
end DelaunayChains.MaximalChain
