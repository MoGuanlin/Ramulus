module

public import DelaunayChains.SaturatedGates.CircleChord

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates
open Filter Topology Side

structure DiskTendsto {α : Type*} (O : α → Disk) (l : Filter α) (O₀ : Disk) : Prop where
  center : Tendsto (fun t => (O t).center) l (𝓝 O₀.center)
  radius : Tendsto (fun t => (O t).radius) l (𝓝 O₀.radius)

section Continuity

variable {α : Type*} {l : Filter α}

theorem tendsto_realign_symm {a u v p : α → Pt} {a₀ u₀ v₀ p₀ : Pt}
    (ha : Tendsto a l (𝓝 a₀)) (hu : Tendsto u l (𝓝 u₀)) (hv : Tendsto v l (𝓝 v₀))
    (hp : Tendsto p l (𝓝 p₀)) (hne : u₀ ≠ v₀) :
    Tendsto (fun t => (realign (a t) (u t) (v t)).symm (p t)) l
      (𝓝 ((realign a₀ u₀ v₀).symm p₀)) := by
  have hq := tendsto_realign ha hu hv
    (tendsto_const_nhds (x := (realign a₀ u₀ v₀).symm p₀)) hne
  have hd := hp.dist hq
  rw [AffineIsometryEquiv.apply_symm_apply, dist_self] at hd
  refine tendsto_iff_dist_tendsto_zero.mpr (hd.congr' (Eventually.of_forall fun t => ?_))
  rw [← (realign (a t) (u t) (v t)).symm.dist_map, AffineIsometryEquiv.symm_apply_apply]

theorem tendsto_vec₂ {f g : α → ℝ} {a b : ℝ} (hf : Tendsto f l (𝓝 a))
    (hg : Tendsto g l (𝓝 b)) : Tendsto (fun t => (!₂[f t, g t] : Pt)) l (𝓝 !₂[a, b]) := by
  have hv : Tendsto (fun t => ![f t, g t]) l (𝓝 ![a, b]) :=
    tendsto_pi_nhds.mpr (Fin.forall_fin_two.mpr ⟨hf, hg⟩)
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).tendsto _).comp hv

variable {O Q : α → Disk} {O₀ Q₀ : Disk}

theorem Transverse.eventually (h : Transverse O₀ Q₀)
    (hO : DiskTendsto O l O₀) (hQ : DiskTendsto Q l Q₀) :
    ∀ᶠ t in l, Transverse (O t) (Q t) := by
  have hd := hO.center.dist hQ.center
  exact ((hO.radius.sub hQ.radius).abs.eventually_lt hd h.1).and
    (hd.eventually_lt (hO.radius.add hQ.radius) h.2)

theorem tendsto_circlePoint (hO : DiskTendsto O l O₀) (hQ : DiskTendsto Q l Q₀)
    (hne : O₀.center ≠ Q₀.center) (s : Side) :
    Tendsto (fun t => circlePoint (O t) (Q t) s) l (𝓝 (circlePoint O₀ Q₀ s)) := by
  have hd := hO.center.dist hQ.center
  have hx : Tendsto (fun t => chordOffset (O t) (Q t)) l (𝓝 (chordOffset O₀ Q₀)) :=
    (((hO.radius.pow 2).add (hd.pow 2)).sub (hQ.radius.pow 2)).div (hd.const_mul 2)
      (mul_pos zero_lt_two (dist_pos.mpr hne)).ne'
  have hy : Tendsto (fun t => halfChordLength (O t) (Q t)) l (𝓝 (halfChordLength O₀ Q₀)) :=
    ((hO.radius.pow 2).sub (hx.pow 2)).sqrt
  refine tendsto_realign_symm tendsto_const_nhds hO.center hQ.center ?_ hne
  cases s
  · exact tendsto_vec₂ hx hy
  · exact tendsto_vec₂ hx hy.neg

theorem Transverse.eventually_eq_circlePoint (h : Transverse O₀ Q₀)
    (hO : DiskTendsto O l O₀) (hQ : DiskTendsto Q l Q₀) (s : Side) {p : α → Pt}
    (hp : Tendsto p l (𝓝 (circlePoint O₀ Q₀ s)))
    (hm : ∀ᶠ t in l, p t ∈ (O t).circle ∩ (Q t).circle) :
    p =ᶠ[l] fun t => circlePoint (O t) (Q t) s := by
  have hp' : ∀ᶠ t in l, p t = circlePoint (O t) (Q t) upper ∨
      p t = circlePoint (O t) (Q t) lower := by
    filter_upwards [h.eventually hO hQ, hm] with t ht ht'
    rwa [ht.inter_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at ht'
  cases s
  · have hd := hp.dist (tendsto_circlePoint hO hQ h.centers_ne lower)
    filter_upwards [hp', hd.eventually_ne (dist_ne_zero.mpr h.circlePoint_ne)] with t ht hn
    exact ht.resolve_right (dist_ne_zero.mp hn)
  · have hd := hp.dist (tendsto_circlePoint hO hQ h.centers_ne upper)
    filter_upwards [hp', hd.eventually_ne (dist_ne_zero.mpr h.circlePoint_ne.symm)] with t ht hn
    exact ht.resolve_left (dist_ne_zero.mp hn)

theorem eventually_circle_inter_prescribed {a b : α → Pt} {u v a₀ b₀ : Pt}
    (hu : Tendsto (fun t => (O t).center) l (𝓝 u))
    (hv : Tendsto (fun t => (Q t).center) l (𝓝 v)) (hne : u ≠ v)
    (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀)) (hab : a₀ ≠ b₀)
    (hma : ∀ᶠ t in l, a t ∈ (O t).circle ∩ (Q t).circle)
    (hmb : ∀ᶠ t in l, b t ∈ (O t).circle ∩ (Q t).circle) :
    ∀ᶠ t in l, (O t).circle ∩ (Q t).circle = {a t, b t} := by
  filter_upwards [(hu.dist hv).eventually_ne (dist_ne_zero.mpr hne),
    (ha.dist hb).eventually_ne (dist_ne_zero.mpr hab), hma, hmb] with t hc hp h₁ h₂
  exact circle_inter_prescribed (dist_ne_zero.mp hc) (dist_ne_zero.mp hp) h₁ h₂

end Continuity

section InitialChain

variable {n : ℕ} (C : DiskChain n) (j : Fin n)

theorem gate_transverse : Transverse (C.disk j.castSucc) (C.disk j.succ) :=
  transverse_of_two (fun he => (C.centers j.castSucc_lt_succ).ne (congrArg x he))
    (fun he => ((C.straddle j).2.trans (C.straddle j).1).ne' (congrArg y he))
    (C.gate_on j upper) (C.gate_on j lower)

theorem circlePoint_initial (s : Side) :
    circlePoint (C.disk j.castSucc) (C.disk j.succ) s = C.pos (.gate j s) := by
  have ht := gate_transverse C j
  rcases Set.pair_eq_pair_iff.mp (ht.inter_eq.symm.trans (C.crossing j)) with h | h
  · cases s
    · exact h.1
    · exact h.2
  · have hy := ht.height_lt (C.centers j.castSucc_lt_succ)
    rw [h.1, h.2] at hy
    exact (hy.asymm ((C.straddle j).2.trans (C.straddle j).1)).elim

variable {α : Type*} {l : Filter α}

theorem tendsto_circlePoint_initial {O Q : α → Disk}
    (hO : DiskTendsto O l (C.disk j.castSucc)) (hQ : DiskTendsto Q l (C.disk j.succ)) (s : Side) :
    Tendsto (fun t => circlePoint (O t) (Q t) s) l (𝓝 (C.pos (.gate j s))) := by
  rw [← circlePoint_initial C j s]
  exact tendsto_circlePoint hO hQ (gate_transverse C j).centers_ne s

theorem eventually_gate_intersections {D : α → Fin (n + 1) → Disk}
    (hD : ∀ i, DiskTendsto (fun t => D t i) l (C.disk i)) :
    ∀ᶠ t in l, ∀ k : Fin n,
      let O := D t k.castSucc
      let Q := D t k.succ
      circlePoint O Q upper ≠ circlePoint O Q lower ∧
        O.circle ∩ Q.circle = {circlePoint O Q upper, circlePoint O Q lower} := by
  refine eventually_all.mpr fun k => ?_
  filter_upwards [(gate_transverse C k).eventually (hD k.castSucc) (hD k.succ)] with t ht
  exact ⟨ht.circlePoint_ne, ht.inter_eq⟩

end InitialChain

end DelaunayChains.SaturatedGates
