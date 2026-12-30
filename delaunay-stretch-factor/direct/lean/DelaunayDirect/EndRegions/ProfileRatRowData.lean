import DelaunayDirect.EndRegions.ProfileRatRowTest

noncomputable section
namespace DelaunayDirect.EndRegions

structure ProfileRatRowData where
  reference : Vector ProfileRatInterval 6
  splitValue : Vector ProfileRatInterval 10
  p : Vector ProfileRatInterval 7
  entryResidual : Vector ProfileRatInterval 6
  entryCurvature : Vector ProfileRatInterval 6
  cell : Vector ProfileRatInterval 13
  narrowState : ProfileRatInterval
  pt : Vector ProfileRatInterval 6
  residual : Vector ProfileRatInterval 6
  curvature : Vector ProfileRatInterval 6
  coeffs : Vector ProfileRatInterval 14
  statePoly : ProfileRatInterval
  slopePoly : ProfileRatInterval
  vm : ProfileRatInterval
  vp : ProfileRatInterval
  vpp : ProfileRatInterval
  nextV : ProfileRatInterval
  nextZ : ProfileRatInterval

namespace ProfileRatRowData

def read {n : ℕ} (xs : Vector ProfileRatInterval n) (i : ℕ) : ProfileRatInterval :=
  if h : i < n then xs[i] else 0

theorem read_lt {n i : ℕ} (xs : Vector ProfileRatInterval n) (h : i < n) :
    read xs i = xs[i] := dite_eq_left h

variable (D : ProfileRatRowData) (v z : ProfileRatInterval)

def entry : ProfileRatEntry where
  v := v
  cosine := D.reference[0]
  sine := D.reference[1]
  a := D.reference[2]
  b := D.reference[3]
  left := D.reference[4]
  right := D.reference[5]
  splitValue := read D.splitValue
  halvings := 10
  p := read D.p
  residual := read D.entryResidual
  curvature := read D.entryCurvature

def mesh : ProfileRatMesh where
  vt := D.cell[0]
  cosine := D.cell[1]
  sine := D.cell[2]
  a := D.cell[3]
  b := D.cell[4]
  pl := D.cell[5]
  ph := D.cell[6]
  fpLo := D.cell[7]
  fpHi := D.cell[8]
  pt := D.cell[9]
  ht := D.cell[10]
  z := z
  zz := D.cell[11]
  zp := D.cell[12]

def row : ProfileRatRow where
  entry := D.entry v
  mesh := D.mesh z
  narrowState := D.narrowState
  pt := fun
    | 0 => (D.mesh z).pt
    | i + 1 => read D.pt i
  residual := read D.residual
  curvature := read D.curvature
  vc := fun
    | 0 => v
    | i + 1 => read D.coeffs i
  statePoly := D.statePoly
  slopePoly := D.slopePoly
  vm := D.vm
  vp := D.vp
  vpp := D.vpp

theorem pt_zero : (D.row v z).pt 0 = (D.row v z).mesh.pt := rfl

theorem pt_succ {i : ℕ} (hi : i < 6) : (D.row v z).pt (i + 1) = D.pt[i] :=
  read_lt _ hi

theorem vc_zero : (D.row v z).vc 0 = v := rfl

theorem vc_succ {i : ℕ} (hi : i < 14) : (D.row v z).vc (i + 1) = D.coeffs[i] :=
  read_lt _ hi

end ProfileRatRowData

namespace ProfileRatRow

def Checks (rows : ℕ → ProfileRatRow) (l u bits : ℕ) : Prop :=
  ∀ i, l ≤ i → i < u → (rows i).Check i bits (rows (i + 1)).entry.v (rows (i + 1)).mesh.z

def single (R : ProfileRatRow) (i : ℕ) (v z : ProfileRatInterval) (j : ℕ) : ProfileRatRow :=
  if j = i then R else { R with entry := { R.entry with v }, mesh := { R.mesh with z } }

variable {R : ProfileRatRow} {v z : ProfileRatInterval} {l m u bits : ℕ}
    {A B : ℕ → ProfileRatRow}

theorem Check.width (h : R.Check l bits v z) : v.real.radius < 1 / 10 ^ 17 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hw⟩ := h
  exact ProfileRatInterval.radius_lt hw

theorem Check.single (h : R.Check l bits v z) : Checks (R.single l v z) l (l + 1) bits := by
  intro i hi hu
  obtain rfl := le_antisymm hi (Nat.le_of_lt_succ hu)
  simpa only [ProfileRatRow.single, ↓reduceIte, Nat.succ_ne_self] using h

def join (A B : ℕ → ProfileRatRow) (m i : ℕ) : ProfileRatRow :=
  if i < m then A i else B i

theorem Checks.join (ha : Checks A l m bits) (hb : Checks B m u bits)
    (hv : (A m).entry.v = (B m).entry.v) (hz : (A m).mesh.z = (B m).mesh.z) :
    Checks (ProfileRatRow.join A B m) l u bits := by
  intro i hi hu
  by_cases h : i < m
  · have hs := ha i hi h
    rcases (show i + 1 ≤ m from h).lt_or_eq with hl | he
    · simpa only [ProfileRatRow.join, ite_eq_left h, ite_eq_left hl] using hs
    · rw [he, hv, hz] at hs
      simpa only [ProfileRatRow.join, ite_eq_left h, he, lt_self_iff_false, ↓reduceIte] using hs
  · have hn : ¬ i + 1 < m := fun h' => h (Nat.lt_of_succ_lt h')
    simpa only [ProfileRatRow.join, ite_eq_right h, ite_eq_right hn] using hb i (le_of_not_gt h) hu

theorem Checks.table (h : Checks A 0 u bits) (hu : u ≤ 1238)
    (hv : ProfileRoot.v ≤ (A 0).entry.v) (hz : ProfileRoot.z ≤ (A 0).mesh.z) :
    TableCheck A u bits :=
  ⟨hu, hv, hz, fun i hi => h i (Nat.zero_le i) hi⟩

end ProfileRatRow
end DelaunayDirect.EndRegions
