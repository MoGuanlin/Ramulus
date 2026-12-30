module

public import DelaunayDirect.UpperDirect.TerminalCyclicThreeFaces

@[expose] public section

noncomputable section

namespace DelaunayDirect.TerminalRefinement

open Real Set

private def OnEar (r u b i : Fin 5) : Prop :=
  ∃ A C, s(A, C) = s(r, u) ∧ s(A, b) = s(i, i + 1) ∧ ∃ l, s(b, C) = s(l, l + 1)

private theorem fan_sides (r i : Fin 5) :
    OnEar r (r + 2) (r + 1) i ∨ OnEar r (r + 3) (r + 4) i ∨ i = r + 2 := by
  simp only [OnEar, Sym2.eq_iff]
  decide +revert

private theorem fan_arcs (r : Fin 5) :
    OppositeArcs r (r + 2) (r + 1) (r + 3) ∧
    OppositeArcs r (r + 3) (r + 4) (r + 2) := by
  decide +revert

private theorem OnEar.other {r u b i j A C : Fin 5} (hj : OnEar r u b j)
    (hs : s(A, C) = s(r, u)) (hi : s(A, b) = s(i, i + 1)) (hij : i ≠ j) :
    s(b, C) = s(j, j + 1) := by
  have hinj : Function.Injective (fun l : Fin 5 => s(l, l + 1)) := by
    simp only [Function.Injective, Sym2.eq_iff]
    decide
  obtain ⟨G, H, ht, hg, _⟩ := hj
  rcases Sym2.eq_iff.mp (hs.trans ht.symm) with ⟨rfl, _⟩ | ⟨_, rfl⟩
  · exact (hij (hinj (hi.symm.trans hg))).elim
  · exact Sym2.eq_swap.trans hg

variable {P ρ x y : ℝ} {R : SideReading} {θ h : Fin 5 → ℝ} {i j r : Fin 5}

namespace Ordered

variable (hθ : Ordered θ) (c : ℂ) (hρ : 0 < ρ) (hh : SideBounds ρ θ h)
  (hr : OrientationIndependent R) (hc : TriangleComparison P R)
  {u v b k m : Fin 5}
include hθ hρ hh hr hc

private theorem comparison_from_ear (hm : s(u, v) = s(m, m + 1))
    (ho : OppositeArcs r u b v) (ho' : OppositeArcs r v k u)
    (hru : |h u - h r| ≤ dist (circleMap c ρ (θ r)) (circleMap c ρ (θ u)))
    (hrv : |h v - h r| ≤ dist (circleMap c ρ (θ r)) (circleMap c ρ (θ v)))
    (hi : OnEar r u b i) (hj : OnEar r u b j ∨ OnEar r v k j ∨ j = m)
    (hij : i ≠ j) (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    sideValue R ρ θ h j (π - oppositeAngle θ j) y - sideValue R ρ θ h i (oppositeAngle θ i) x ≤
      P * dist (mark c ρ θ j y) (mark c ρ θ i x) := by
  let p t := circleMap c ρ (θ t)
  obtain ⟨A, C, hs, hi, l, hl⟩ := hi
  have hac := label_bound_of_pair p hs.symm hru
  have hbc := hθ.side_bound_of_pair c hρ hh hl
  have harc := ho.of_pair hs.symm
  rcases hj with hj | hj | rfl
  · obtain ⟨hab, hAC, hBC⟩ := harc.distinct
    have hi' := Sym2.eq_swap.trans hi
    have hu : TriangleBounds p h b A C :=
      ⟨hθ.not_collinear c hρ hab.symm hBC hAC, hθ.side_bound_of_pair c hρ hh hi', hac, hbc⟩
    exact hθ.comparison_one_face c hρ hh hr hc hu hi' (hj.other hs hi hij) hx hy
  · obtain ⟨G, H, ht, hj, l', hl'⟩ := hj
    exact hθ.comparison_three_faces_of_chord_bounds c hρ hh hr hc hi hs ht.symm hj
      harc ho'.symm hbc hac (hθ.side_bound_of_pair c hρ hh hm) hrv
      (hθ.side_bound_of_pair c hρ hh (Sym2.eq_swap.trans hl')) hx hy
  · exact hθ.comparison_two_faces_of_chord_bounds c hρ hh hr hc hi
      (hs.trans Sym2.eq_swap) hm harc hbc hac hrv hx hy

private theorem comparison_from_middle (hi : s(u, v) = s(i, i + 1))
    (ho : OppositeArcs r u b v)
    (hru : |h u - h r| ≤ dist (circleMap c ρ (θ r)) (circleMap c ρ (θ u)))
    (hrv : |h v - h r| ≤ dist (circleMap c ρ (θ r)) (circleMap c ρ (θ v)))
    (hj : OnEar r u b j) (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    sideValue R ρ θ h j (π - oppositeAngle θ j) y - sideValue R ρ θ h i (oppositeAngle θ i) x ≤
      P * dist (mark c ρ θ j y) (mark c ρ θ i x) := by
  let p t := circleMap c ρ (θ t)
  obtain ⟨A, C, hs, hj, l, hl⟩ := hj
  exact hθ.comparison_two_faces_of_chord_bounds c hρ hh hr hc hi
    (Sym2.eq_swap.trans hs.symm) hj ho.swap.symm
    (label_bound_of_pair p Sym2.eq_swap hrv) (label_bound_of_pair p Sym2.eq_swap hru)
    (hθ.side_bound_of_pair c hρ hh (Sym2.eq_swap.trans hl)) hx hy

theorem comparison_pentagon_of_fan
    (h₂ : |h (r + 2) - h r| ≤ dist (circleMap c ρ (θ r)) (circleMap c ρ (θ (r + 2))))
    (h₃ : |h (r + 3) - h r| ≤ dist (circleMap c ρ (θ r)) (circleMap c ρ (θ (r + 3))))
    (hij : i ≠ j) (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    sideValue R ρ θ h j (π - oppositeAngle θ j) y - sideValue R ρ θ h i (oppositeAngle θ i) x ≤
      P * dist (mark c ρ θ j y) (mark c ρ θ i x) := by
  have hm : s(r + 2, r + 3) = s(r + 2, r + 2 + 1) := by rw [add_assoc]; rfl
  have hm' := Sym2.eq_swap.trans hm
  obtain ⟨ho, ho'⟩ := fan_arcs r
  have hj := fan_sides r j
  rcases fan_sides r i with hi | hi | rfl
  · exact hθ.comparison_from_ear c hρ hh hr hc hm ho ho' h₂ h₃ hi hj hij hx hy
  · exact hθ.comparison_from_ear c hρ hh hr hc hm' ho' ho h₃ h₂ hi
      (or_left_comm.mp hj) hij hx hy
  · rcases hj with hj | hj | hj
    · exact hθ.comparison_from_middle c hρ hh hr hc hm ho h₂ h₃ hj hx hy
    · exact hθ.comparison_from_middle c hρ hh hr hc hm' ho' h₃ h₂ hj hx hy
    · exact (hij hj.symm).elim

end Ordered

def HasPentagonFans : Prop :=
  ∀ (c : ℂ) ⦃ρ : ℝ⦄, 0 < ρ → ∀ ⦃θ h : Fin 5 → ℝ⦄, Ordered θ → SideBounds ρ θ h →
    let p t := circleMap c ρ (θ t)
    ∃ r : Fin 5, |h (r + 2) - h r| ≤ dist (p r) (p (r + 2)) ∧
      |h (r + 3) - h r| ≤ dist (p r) (p (r + 3))

theorem TriangleComparison.pentagonComparison_of_fans (hc : TriangleComparison P R)
    (hr : OrientationIndependent R) (hf : HasPentagonFans) : PentagonComparison P R := by
  intro c ρ hρ θ h hθ hh
  obtain ⟨r, h₂, h₃⟩ := hf c hρ hθ hh
  intro i j hij x hx y hy
  exact hθ.comparison_pentagon_of_fan c hρ hh hr hc h₂ h₃ hij hx hy

end DelaunayDirect.TerminalRefinement
