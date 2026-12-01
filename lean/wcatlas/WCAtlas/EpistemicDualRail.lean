/-
  WCAtlas.EpistemicDualRail — Symbolic integer formalization of Epistemic
  Dual-Rail Operator Holography (EDROH), uniting the carrier's Fix(P) (+) Flip(P)
  decomposition, T_0 pointed-zero safety, zero-negation rail swap P,
  single-readout CON collision diagnostics, and idempotent-floor multi-write merging:

    1. Decoded dual-rail fiber encoding (w^+, w^-) = (s + p, s - p) recovers
       (2*s, 2*p) by (w^+ + w^-, w^+ - w^-), is nonnegative in fiber coordinates
       whenever |p| <= s, and reverses operator polarity p -> -p under the monotone
       coordinate swap P(w^+, w^-) = (w^-, w^+) with zero arithmetic negations.
    2. T_0 pointed-zero safety & floor separation: unallocated UNK = (0, 0)
       is strictly separated from an explicitly admitted zero rule 0_R = (f, 0)
       for every positive certificate floor f > 0, with zero single-rule defect.
    3. Exact multi-write CON collision law: for any finite list of writes xs in Z,
       listAbsSum xs - |listSignedSum xs| = 2 * min(M_+(xs), M_-(xs)) >= 0,
       vanishing iff all nonzero writes share a sign and strictly positive iff
       both a positive and a negative write occur (catching silent cancellation b = -a).
    4. Idempotent-floor multi-write monoid (s, p) * (t, u): recording the admission
       floor f > 0 once upon activation separates UNK, repeated zero admissions,
       concordant multi-writes, and opposite-sign collisions in a single readout.

  Core Lean 4 only (no mathlib, no sorry, no native_decide, no Classical.choice).
-/
import WCAtlas.GraecoLatinF4

namespace WCAtlas

/-- Constructive integer absolute value and minimum. -/
def iabs (x : Int) : Int := if x < 0 then -x else x
def imin (a b : Int) : Int := if a ≤ b then a else b

/-- Dual-rail fiber pair (w^+, w^-) from epistemic support s in Fix(P)
    and signed operator coordinate p in Flip(P). -/
def encodeDualRail (s p : Int) : Int × Int := (s + p, s - p)

/-- Monotone rail swap P(w^+, w^-) = (w^-, w^+): zero arithmetic operations. -/
def swapRails (w : Int × Int) : Int × Int := (w.2, w.1)

/-- Readout of scaled (support 2*s, operator 2*p) from rails (w^+, w^-). -/
def decodeDualRail2 (w : Int × Int) : Int × Int := (w.1 + w.2, w.1 - w.2)

/-- Epistemic collision defect Delta(a, b) = |a| + |b| - |a + b| for two writes. -/
def collisionDefect (a b : Int) : Int := iabs a + iabs b - iabs (a + b)

/-- Admitting an external rule `a` with certificate floor `f` into an EDROH fiber:
    epistemic support `s = |a| + f` in Fix(P), signed operator `p = a` in Flip(P). -/
def admitRule (f a : Int) : Int × Int := encodeDualRail (iabs a + f) a

/-- Scaled floor-adjusted defect of rails `w = (w^+, w^-)`:
    `2 * (Sigma_hat - (|P_hat| + f)) = (w^+ + w^-) - (|w^+ - w^-| + 2*f)`. -/
def floorDefect2 (f : Int) (w : Int × Int) : Int :=
  (decodeDualRail2 w).1 - (iabs (decodeDualRail2 w).2 + 2 * f)

/-- Multi-write totals and positive/negative mass accumulators for xs : List Int. -/
def listAbsSum : List Int → Int
  | []      => 0
  | x :: xs => iabs x + listAbsSum xs

def listSignedSum : List Int → Int
  | []      => 0
  | x :: xs => x + listSignedSum xs

def listPosSum : List Int → Int
  | []      => 0
  | x :: xs => (if 0 < x then x else 0) + listPosSum xs

def listNegSum : List Int → Int
  | []      => 0
  | x :: xs => (if x < 0 then -x else 0) + listNegSum xs

theorem iabs_nonneg (x : Int) : 0 ≤ iabs x := by
  unfold iabs
  by_cases h : x < 0 <;> simp only [h, ite_true, ite_false] <;> omega

theorem iabs_neg (x : Int) : iabs (-x) = iabs x := by
  unfold iabs
  by_cases h1 : -x < 0 <;> by_cases h2 : x < 0 <;>
    simp only [h1, h2, ite_true, ite_false] <;> omega

/-- Exact dual-rail roundtrip, monotone zero-negation polarity inversion under P,
    and fiber-coordinate nonnegativity when |p| <= s. -/
theorem edroh_rail_geometry (s p : Int) :
    decodeDualRail2 (encodeDualRail s p) = (2 * s, 2 * p) ∧
    decodeDualRail2 (swapRails (encodeDualRail s p)) = (2 * s, -(2 * p)) ∧
    (iabs p ≤ s → 0 ≤ (encodeDualRail s p).1 ∧ 0 ≤ (encodeDualRail s p).2) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [decodeDualRail2, encodeDualRail]
    apply Prod.ext <;> omega
  · simp only [decodeDualRail2, swapRails, encodeDualRail]
    apply Prod.ext <;> omega
  · intro hbound
    unfold iabs at hbound
    simp only [encodeDualRail]
    by_cases hp : p < 0 <;> simp only [hp, ite_true, ite_false] at hbound <;>
      (constructor <;> omega)

theorem iabs_two_mul (a : Int) : iabs (2 * a) = 2 * iabs a := by
  unfold iabs
  by_cases h1 : 2 * a < 0 <;> by_cases h2 : a < 0 <;>
    simp only [h1, h2, ite_true, ite_false] <;> omega

theorem edroh_t0_and_zero_rule_separation (a f : Int) (hf : 0 < f) :
    decodeDualRail2 (encodeDualRail 0 0) = (0, 0) ∧
    0 ≤ (admitRule f a).1 ∧ 0 ≤ (admitRule f a).2 ∧
    0 < (decodeDualRail2 (admitRule f a)).1 ∧
    floorDefect2 f (admitRule f a) = 0 ∧
    admitRule f 0 ≠ encodeDualRail 0 0 ∧
    decodeDualRail2 (admitRule f 0) = (2 * f, 0) ∧
    decodeDualRail2 (admitRule f 0) ≠ decodeDualRail2 (encodeDualRail 0 0) := by
  have ha := iabs_nonneg a
  have hgeom := edroh_rail_geometry (iabs a + f) a
  have hnonneg : 0 ≤ (admitRule f a).1 ∧ 0 ≤ (admitRule f a).2 := by
    apply hgeom.2.2
    omega
  refine ⟨rfl, hnonneg.1, hnonneg.2, ?_, ?_, ?_, ?_, ?_⟩
  · change 0 < (decodeDualRail2 (encodeDualRail (iabs a + f) a)).1
    rw [hgeom.1]
    omega
  · unfold floorDefect2 admitRule
    rw [hgeom.1, iabs_two_mul]
    omega
  · intro heq
    have h1 := congrArg Prod.fst heq
    simp [admitRule, encodeDualRail, iabs] at h1
    omega
  · have h0 : ¬ ((0 : Int) < 0) := by decide
    simp only [admitRule, iabs, h0, ite_false, encodeDualRail, decodeDualRail2]
    apply Prod.ext <;> omega
  · intro heq
    have h1 := congrArg Prod.fst heq
    simp [admitRule, encodeDualRail, decodeDualRail2, iabs] at h1
    omega

/-- Unconditional nonnegativity and single-write vanishing of the epistemic defect. -/
theorem collisionDefect_nonneg_and_single (a b : Int) :
    0 ≤ collisionDefect a b ∧ collisionDefect a 0 = 0 := by
  constructor
  · unfold collisionDefect iabs
    by_cases ha : a < 0 <;> by_cases hb : b < 0 <;> by_cases hab : a + b < 0 <;>
      simp only [ha, hb, hab, ite_true, ite_false] <;> omega
  · unfold collisionDefect iabs
    rw [Int.add_zero]
    have h0 : ¬ ((0 : Int) < 0) := by decide
    simp only [h0, ite_false]
    by_cases ha : a < 0 <;> simp only [ha, ite_true, ite_false] <;> omega

/-- Exact iff characterization of CON detection: Delta(a, b) > 0 if and only if
    writes a and b have strictly opposite signs (partial or total cancellation). -/
theorem collisionDefect_pos_iff_opposite_signs (a b : Int) :
    0 < collisionDefect a b ↔ ((0 < a ∧ b < 0) ∨ (a < 0 ∧ 0 < b)) := by
  by_cases ha : a < 0 <;> by_cases hb : b < 0 <;> by_cases hab : a + b < 0
  all_goals
    have hd : collisionDefect a b =
        (if a < 0 then -a else a) + (if b < 0 then -b else b) -
        (if a + b < 0 then -(a + b) else a + b) := rfl
    simp only [ha, hb, hab, ite_true, ite_false] at hd
    rw [hd]
    constructor
    · intro h
      by_cases hp : 0 < a
      · left; exact ⟨hp, by omega⟩
      · right; exact ⟨by omega, by omega⟩
    · intro h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- Silent destructive cancellation theorem: when b = -a with a != 0, a single-rail
    hologram reads a + (-a) = 0 (silent erasure/masquerading as UNK), whereas
    EDROH detects CON in one readout with collisionDefect(a, -a) = 2 * |a| >= 2. -/
theorem silent_cancellation_caught (a : Int) (ha : a ≠ 0) :
    a + (-a) = 0 ∧
    collisionDefect a (-a) = 2 * iabs a ∧
    2 ≤ collisionDefect a (-a) := by
  have hsum : a + (-a) = 0 := by omega
  have habs_neg : iabs (-a) = iabs a := iabs_neg a
  have habs0 : iabs 0 = 0 := rfl
  have hdef : collisionDefect a (-a) = 2 * iabs a := by
    unfold collisionDefect
    rw [hsum, habs_neg, habs0]
    omega
  refine ⟨hsum, hdef, ?_⟩
  rw [hdef]
  unfold iabs
  by_cases hlt : a < 0 <;> simp only [hlt, ite_true, ite_false] <;> omega

/-- Multi-write triangle inequality: for any finite list of superposed writes,
    listAbsSum xs - |listSignedSum xs| >= 0. -/
theorem list_collision_defect_nonneg : (xs : List Int) →
    0 ≤ listAbsSum xs - iabs (listSignedSum xs)
  | []      => by decide
  | x :: xs => by
      simp only [listAbsSum, listSignedSum]
      have ih := list_collision_defect_nonneg xs
      have h2 := (collisionDefect_nonneg_and_single x (listSignedSum xs)).1
      unfold collisionDefect at h2
      omega

private theorem list_pos_neg_decomp : (xs : List Int) →
    0 ≤ listPosSum xs ∧
    0 ≤ listNegSum xs ∧
    listAbsSum xs = listPosSum xs + listNegSum xs ∧
    listSignedSum xs = listPosSum xs - listNegSum xs
  | [] => ⟨by decide, by decide, rfl, rfl⟩
  | x :: xs => by
      obtain ⟨hp0, hn0, habs, hsig⟩ := list_pos_neg_decomp xs
      simp only [listPosSum, listNegSum, listAbsSum, listSignedSum, iabs]
      rw [habs, hsig]
      by_cases hpos : 0 < x <;> by_cases hneg : x < 0 <;>
        simp only [hpos, hneg, ite_true, ite_false] <;>
        refine ⟨by omega, by omega, by omega, by omega⟩

/-- Exact multi-write defect identity: for EVERY finite list of writes xs : List Int,
      sum_i |a_i| - |sum_i a_i| = 2 * min(M_+(xs), M_-(xs)),
    so the defect is strictly positive iff the history contains both a positive write
    (M_+ > 0) and a negative write (M_- > 0). -/
theorem list_defect_eq_two_min_pos_neg (xs : List Int) :
    listAbsSum xs - iabs (listSignedSum xs) =
      2 * imin (listPosSum xs) (listNegSum xs) ∧
    (0 < listAbsSum xs - iabs (listSignedSum xs) ↔
      (0 < listPosSum xs ∧ 0 < listNegSum xs)) := by
  obtain ⟨hp0, hn0, habs, hsig⟩ := list_pos_neg_decomp xs
  rw [habs, hsig]
  unfold iabs imin
  by_cases hlt : listPosSum xs - listNegSum xs < 0 <;>
    by_cases hle : listPosSum xs ≤ listNegSum xs <;>
    simp only [hlt, hle, ite_true, ite_false] <;>
    refine ⟨by omega, ⟨fun h => ⟨by omega, by omega⟩, fun ⟨h1, h2⟩ => by omega⟩⟩

/-- Idempotent-floor summary state (s, p) = (M_+ + M_- + f * 1_A, M_+ - M_-) and
    commutative associative merge (s1, p1) * (s2, p2) that subtracts duplicate floor f
    when merging two already-activated summaries (resolving multi-write floor accumulation). -/
def mergeIdemFloor (f : Int) (u v : Int × Int) : Int × Int :=
  (u.1 + v.1 - (if 0 < u.1 ∧ 0 < v.1 then f else 0), u.2 + v.2)

def idemFloorDefect (f : Int) (u : Int × Int) : Int :=
  u.1 - iabs u.2 - (if 0 < u.1 then f else 0)

/-- Exact commutative-monoid & single-readout conflict laws for idempotent-floor merging:
    - UNK = (0, 0) is the exact two-sided identity of mergeIdemFloor f;
    - Merging an admitted zero rule (f, 0) with itself yields (f, 0) (not (2f, 0)),
      keeping zero defect while remaining strictly separated from UNK = (0, 0);
    - For any f > 0 and any activated history (M_+ + M_- + f, M_+ - M_-) with M_+, M_- >= 0,
      idemFloorDefect recovers 2 * min(M_+, M_-) exactly in one readout. -/
theorem idemFloor_monoid_and_defect (f mPos mNeg : Int)
    (hf : 0 < f) (hp : 0 ≤ mPos) (hn : 0 ≤ mNeg)
    (u v : Int × Int) :
    mergeIdemFloor f (0, 0) u = u ∧
    mergeIdemFloor f u (0, 0) = u ∧
    mergeIdemFloor f u v = mergeIdemFloor f v u ∧
    mergeIdemFloor f (f, 0) (f, 0) = (f, 0) ∧
    idemFloorDefect f (0, 0) = 0 ∧
    idemFloorDefect f (f, 0) = 0 ∧
    idemFloorDefect f (mPos + mNeg + f, mPos - mNeg) = 2 * imin mPos mNeg := by
  have hz : ¬ ((0 : Int) < 0) := by decide
  have hpos_s : 0 < mPos + mNeg + f := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases u with ⟨u1, u2⟩
    simp only [mergeIdemFloor, hz, false_and, ite_false]
    apply Prod.ext <;> omega
  · rcases u with ⟨u1, u2⟩
    simp only [mergeIdemFloor, hz, and_false, ite_false]
    apply Prod.ext <;> omega
  · rcases u with ⟨u1, u2⟩
    rcases v with ⟨v1, v2⟩
    simp only [mergeIdemFloor]
    by_cases hu : 0 < u1
    · by_cases hv : 0 < v1
      · simp only [hu, hv, and_self, ite_true]; apply Prod.ext <;> omega
      · simp only [hu, hv, and_false, false_and, ite_false]; apply Prod.ext <;> omega
    · by_cases hv : 0 < v1
      · simp only [hu, hv, and_false, false_and, ite_false]; apply Prod.ext <;> omega
      · simp only [hu, false_and, ite_false]; apply Prod.ext <;> omega
  · simp only [mergeIdemFloor, hf, and_self, ite_true]
    apply Prod.ext <;> omega
  · simp [idemFloorDefect, hz, iabs]
  · simp only [idemFloorDefect, hf, ite_true, iabs, hz, ite_false]
    omega
  · simp only [idemFloorDefect, hpos_s, ite_true]
    unfold iabs imin
    by_cases hlt : mPos - mNeg < 0 <;> by_cases hle : mPos ≤ mNeg <;>
      simp only [hlt, hle, ite_true, ite_false] <;> omega

/-- Associativity of idempotent-floor merging on all valid EDROH summaries
    (where support is either 0 for UNK or >= f for any admitted slot). -/
theorem idemFloor_assoc (f : Int) (hf : 0 < f) (u v w : Int × Int)
    (hu : u.1 = 0 ∨ f ≤ u.1) (hv : v.1 = 0 ∨ f ≤ v.1) (hw : w.1 = 0 ∨ f ≤ w.1) :
    mergeIdemFloor f (mergeIdemFloor f u v) w =
    mergeIdemFloor f u (mergeIdemFloor f v w) := by
  rcases u with ⟨u1, u2⟩
  rcases v with ⟨v1, v2⟩
  rcases w with ⟨w1, w2⟩
  dsimp at hu hv hw
  have hz : ¬ ((0 : Int) < 0) := by decide
  simp only [mergeIdemFloor]
  rcases hu with rfl | hu' <;> rcases hv with rfl | hv' <;> rcases hw with rfl | hw'
  · simp only [hz, false_and, ite_false, Int.add_zero, Int.sub_zero]
    apply Prod.ext <;> omega
  · have hpw : 0 < w1 := by omega
    simp only [hz, hpw, false_and, and_false, ite_false, Int.add_zero, Int.zero_add, Int.sub_zero]
    apply Prod.ext <;> omega
  · have hpv : 0 < v1 := by omega
    simp only [hz, hpv, false_and, and_false, ite_false, Int.add_zero, Int.zero_add, Int.sub_zero]
    apply Prod.ext <;> omega
  · have hpv : 0 < v1 := by omega
    have hpw : 0 < w1 := by omega
    have hvw : 0 < v1 + w1 - f := by omega
    simp only [hz, hpv, hpw, hvw, and_self, false_and, ite_true, ite_false, Int.zero_add, Int.sub_zero]
    apply Prod.ext <;> omega
  · have hpu : 0 < u1 := by omega
    simp only [hz, hpu, and_false, ite_false, Int.add_zero, Int.sub_zero]
    apply Prod.ext <;> omega
  · have hpu : 0 < u1 := by omega
    have hpw : 0 < w1 := by omega
    simp only [hz, hpu, hpw, and_self, false_and, and_false, ite_true, ite_false,
               Int.add_zero, Int.zero_add, Int.sub_zero]
    apply Prod.ext <;> omega
  · have hpu : 0 < u1 := by omega
    have hpv : 0 < v1 := by omega
    have huv : 0 < u1 + v1 - f := by omega
    simp only [hz, hpu, hpv, huv, and_self, and_false, ite_true, ite_false, Int.add_zero, Int.sub_zero]
    apply Prod.ext <;> omega
  · have hpu : 0 < u1 := by omega
    have hpv : 0 < v1 := by omega
    have hpw : 0 < w1 := by omega
    have huv : 0 < u1 + v1 - f := by omega
    have hvw : 0 < v1 + w1 - f := by omega
    simp only [hpu, hpv, hpw, huv, hvw, and_self, ite_true]
    apply Prod.ext <;> omega

end WCAtlas
