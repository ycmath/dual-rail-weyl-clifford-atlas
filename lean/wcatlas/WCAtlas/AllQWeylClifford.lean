/-
  WCAtlas.AllQWeylClifford — Symbolic all-q formalization (for every natural
  number q >= 0, no finite cap) of:
    1. The symplectic 2-cocycle c_WC,q((alpha_1, beta_1), (alpha_2, beta_2))
       = <beta_1, alpha_2>_2 on V_4^q = (F_2^q)^2, the extraspecial Weyl-Clifford
       group 2_+^{1+2q} = D_8^{circ q}, non-degeneracy of the symplectic form
       Omega_q, and exact center {+-I}.
    2. Unscaled Weyl-Clifford MUOFI carrier matrices Gamma_{alpha, beta} over Z:
       Welch-optimal MUB flatness (+-1 entries), matrix orthogonality 2^q I_{2^q},
       and exact zero-crosstalk Frobenius biorthogonality 4^q delta_{(alpha,beta)}.
    3. Universal subgroup strip obstruction for all q: summing over the Z-phase
       subgroup {0} x F_2^q localizes strictly onto block-column b = 0, and
       summing over the X-shift subgroup F_2^q x {0} localizes strictly onto
       block-row a = 0.
    4. All-q (q >= 2) F_2-linear Graeco-Latin interleaver pi_{GL,q}(a, b) = (a + b, a + T_q(b)),
       affine-subspace erased Gram coset block-diagonalization, matrix-inversion-free O(s)
       scalar-corrected block recovery, and simultaneous all-q beta-first J-coset round-robin
       optimality across row strips, column strips, and MSB F_2-quadrants.

  Core Lean 4 only (no mathlib, no sorry, no native_decide, no Classical.choice).
-/
import WCAtlas.SubstrateBridge

namespace WCAtlas

/-! ### 1. Length-q bit vectors BV q (F_2^q) and bilinear dot product -/

def BV : Nat → Type
  | 0     => Unit
  | q + 1 => Bool × BV q

instance instDecEqBV : (q : Nat) → DecidableEq (BV q)
  | 0     => inferInstanceAs (DecidableEq Unit)
  | q + 1 => @instDecidableEqProd Bool (BV q) _ (instDecEqBV q)

def bzero : (q : Nat) → BV q
  | 0     => ()
  | q + 1 => (false, bzero q)

def bxor : {q : Nat} → BV q → BV q → BV q
  | 0,     (),       ()       => ()
  | _ + 1, (a, u),   (b, v)   => (xor a b, bxor u v)

def bdot : {q : Nat} → BV q → BV q → Bool
  | 0,     (),       ()       => false
  | _ + 1, (a, u),   (b, v)   => xor (a && b) (bdot u v)

theorem bxor_comm : {q : Nat} → (u v : BV q) → bxor u v = bxor v u
  | 0,     (),     ()     => rfl
  | q + 1, (a, u), (b, v) => by
      have head_eq : xor a b = xor b a := by cases a <;> cases b <;> rfl
      show (xor a b, bxor u v) = (xor b a, bxor v u)
      rw [head_eq, bxor_comm u v]

theorem bxor_assoc : {q : Nat} → (u v w : BV q) → bxor (bxor u v) w = bxor u (bxor v w)
  | 0,     (),     (),     ()     => rfl
  | q + 1, (a, u), (b, v), (c, w) => by
      have head_eq : xor (xor a b) c = xor a (xor b c) := by
        cases a <;> cases b <;> cases c <;> rfl
      show (xor (xor a b) c, bxor (bxor u v) w) = (xor a (xor b c), bxor u (bxor v w))
      rw [head_eq, bxor_assoc u v w]

theorem bxor_zero_left : {q : Nat} → (u : BV q) → bxor (bzero q) u = u
  | 0,     ()     => rfl
  | q + 1, (a, u) => by
      have head_eq : xor false a = a := by cases a <;> rfl
      show (xor false a, bxor (bzero q) u) = (a, u)
      rw [head_eq, bxor_zero_left u]

theorem bxor_zero_right {q : Nat} (u : BV q) : bxor u (bzero q) = u := by
  rw [bxor_comm, bxor_zero_left]

theorem bxor_self : {q : Nat} → (u : BV q) → bxor u u = bzero q
  | 0,     ()     => rfl
  | q + 1, (a, u) => by
      have head_eq : xor a a = false := by cases a <;> rfl
      show (xor a a, bxor u u) = (false, bzero q)
      rw [head_eq, bxor_self u]

theorem bxor_cancel_left {q : Nat} (u v : BV q) : bxor u (bxor u v) = v := by
  rw [← bxor_assoc, bxor_self, bxor_zero_left]

theorem bxor_eq_zero_iff : {q : Nat} → (u v : BV q) → (bxor u v = bzero q ↔ u = v)
  | 0,     (),     ()     => ⟨fun _ => rfl, fun _ => rfl⟩
  | q + 1, (a, u), (b, v) => by
      constructor
      · intro h
        have h1 : xor a b = false := congrArg Prod.fst h
        have h2 : bxor u v = bzero q := congrArg Prod.snd h
        have hab : a = b := by cases a <;> cases b <;> first | rfl | contradiction
        have huv : u = v := (bxor_eq_zero_iff u v).mp h2
        rw [hab, huv]
      · intro h
        rw [h]
        exact @bxor_self (q + 1) (b, v)

theorem bdot_symm : {q : Nat} → (u v : BV q) → bdot u v = bdot v u
  | 0,     (),     ()     => rfl
  | q + 1, (a, u), (b, v) => by
      have head_eq : (a && b) = (b && a) := by cases a <;> cases b <;> rfl
      show xor (a && b) (bdot u v) = xor (b && a) (bdot v u)
      rw [head_eq, bdot_symm u v]

theorem bdot_zero_left : {q : Nat} → (u : BV q) → bdot (bzero q) u = false
  | 0,     ()     => rfl
  | q + 1, (_, u) => by
      show xor (false && _) (bdot (bzero q) u) = false
      rw [bdot_zero_left u]
      rfl

theorem bdot_zero_right {q : Nat} (u : BV q) : bdot u (bzero q) = false := by
  rw [bdot_symm, bdot_zero_left]

theorem bdot_xor_left : {q : Nat} → (u1 u2 v : BV q) →
    bdot (bxor u1 u2) v = xor (bdot u1 v) (bdot u2 v)
  | 0,     (),       (),       ()     => rfl
  | q + 1, (a1, u1), (a2, u2), (b, v) => by
      show xor ((xor a1 a2) && b) (bdot (bxor u1 u2) v) =
           xor (xor (a1 && b) (bdot u1 v)) (xor (a2 && b) (bdot u2 v))
      rw [bdot_xor_left u1 u2 v]
      cases a1 <;> cases a2 <;> cases b <;> cases bdot u1 v <;> cases bdot u2 v <;> rfl

theorem bdot_xor_right {q : Nat} (u v1 v2 : BV q) :
    bdot u (bxor v1 v2) = xor (bdot u v1) (bdot u v2) := by
  rw [bdot_symm, bdot_xor_left, bdot_symm v1 u, bdot_symm v2 u]

theorem bdot_nondegenerate : {q : Nat} → (u : BV q) →
    (∀ v : BV q, bdot u v = false) → u = bzero q
  | 0,     (),     _ => rfl
  | q + 1, (a, u), h => by
      have ha : a = false := by
        have h1 := h (true, bzero q)
        change xor (a && true) (bdot u (bzero q)) = false at h1
        rw [bdot_zero_right] at h1
        cases a <;> first | rfl | contradiction
      have hu : u = bzero q := by
        apply bdot_nondegenerate u
        intro v
        have h2 := h (false, v)
        change xor (a && false) (bdot u v) = false at h2
        cases a <;> simp at h2 <;> exact h2
      rw [ha, hu]
      rfl

/-! ### 2. All-q symplectic cocycle and extraspecial group 2_+^{1+2q} = D_8^{circ q} -/

abbrev PV (q : Nat) := BV q × BV q

def pzero (q : Nat) : PV q := (bzero q, bzero q)

def pxor {q : Nat} (u v : PV q) : PV q := (bxor u.1 v.1, bxor u.2 v.2)

/-- All-q Weyl-Clifford factor set c_WC,q((alpha_1, beta_1), (alpha_2, beta_2))
    = <beta_1, alpha_2>_2, generalizing Release #10 Theorem 5.3's c_WC(g,h) = y(g)x(h). -/
def cWCq {q : Nat} (u v : PV q) : Bool := bdot u.2 v.1

/-- Canonical symplectic form Omega_q(u, v) = c_WC,q(u, v) + c_WC,q(v, u). -/
def sympForm {q : Nat} (u v : PV q) : Bool := xor (cWCq u v) (cWCq v u)

/-- Symbolic 2-cocycle identity for c_WC,q on V_4^q for all q >= 0. -/
theorem cWCq_is_2cocycle_all_q {q : Nat} (u v w : PV q) :
    xor (cWCq v w) (xor (cWCq (pxor u v) w) (xor (cWCq u (pxor v w)) (cWCq u v))) = false := by
  simp only [cWCq, pxor]
  rw [bdot_xor_left, bdot_xor_right]
  cases bdot v.2 w.1 <;> cases bdot u.2 w.1 <;> cases bdot u.2 v.1 <;> rfl

/-- Elements of the extraspecial real Weyl-Clifford group 2_+^{1+2q} = D_8^{circ q}:
    (sign, (alpha, beta)) representing (-1)^sign X_alpha Z_beta. -/
abbrev D8Pow (q : Nat) := Bool × PV q

def d8One (q : Nat) : D8Pow q := (false, pzero q)

def d8Mul {q : Nat} (x y : D8Pow q) : D8Pow q :=
  (xor x.1 (xor y.1 (cWCq x.2 y.2)), pxor x.2 y.2)

/-- Associativity, identity, and exact squaring law of D_8^{circ q} for all q >= 0. -/
theorem d8Pow_group_structure_all_q {q : Nat} (x y z : D8Pow q) :
    d8Mul (d8Mul x y) z = d8Mul x (d8Mul y z) ∧
    d8Mul (d8One q) x = x ∧
    d8Mul x (d8One q) = x ∧
    d8Mul x x = (bdot x.2.1 x.2.2, pzero q) := by
  rcases x with ⟨sx, ux1, ux2⟩
  rcases y with ⟨sy, uy1, uy2⟩
  rcases z with ⟨sz, uz1, uz2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [d8Mul, pxor, cWCq]
    rw [bdot_xor_left, bxor_assoc, bxor_assoc]
    have hsign :
        xor (xor sx (xor sy (bdot ux2 uy1))) (xor sz (xor (bdot ux2 uz1) (bdot uy2 uz1))) =
        xor sx (xor (xor sy (xor sz (bdot uy2 uz1))) (bdot ux2 (bxor uy1 uz1))) := by
      rw [bdot_xor_right]
      cases sx <;> cases sy <;> cases sz <;>
        cases bdot ux2 uy1 <;> cases bdot ux2 uz1 <;> cases bdot uy2 uz1 <;> rfl
    rw [hsign]
  · simp only [d8Mul, d8One, pxor, pzero, cWCq]
    rw [bdot_zero_left, bxor_zero_left, bxor_zero_left]
    cases sx <;> rfl
  · simp only [d8Mul, d8One, pxor, pzero, cWCq]
    rw [bdot_zero_right, bxor_zero_right, bxor_zero_right]
    have hs : xor sx (xor false false) = sx := by cases sx <;> rfl
    rw [hs]
  · simp only [d8Mul, pxor, pzero, cWCq]
    rw [bxor_self, bxor_self, bdot_symm ux2 ux1]
    have hs : xor sx (xor sx (bdot ux1 ux2)) = bdot ux1 ux2 := by
      cases sx <;> cases bdot ux1 ux2 <;> rfl
    rw [hs]

/-- Exact non-degeneracy of the symplectic commutator form Omega_q for all q >= 0. -/
theorem sympForm_nondegenerate_all_q {q : Nat} (u : PV q) :
    (∀ v : PV q, sympForm u v = false) ↔ u = pzero q := by
  rcases u with ⟨α, β⟩
  constructor
  · intro h
    have hβ : β = bzero q := by
      apply bdot_nondegenerate β
      intro v1
      have hv := h (v1, bzero q)
      simp only [sympForm, cWCq] at hv
      rw [bdot_zero_left] at hv
      cases hbv : bdot β v1 <;> simp [hbv] at hv ⊢
    have hα : α = bzero q := by
      apply bdot_nondegenerate α
      intro v2
      have hv := h (bzero q, v2)
      simp only [sympForm, cWCq] at hv
      rw [bdot_zero_right, bdot_symm v2 α] at hv
      cases hav : bdot α v2 <;> simp [hav] at hv ⊢
    rw [hα, hβ]
    rfl
  · intro h v
    rw [h]
    simp only [sympForm, cWCq, pzero, bdot_zero_left, bdot_zero_right]
    rfl

/-- Corollary: the center of 2_+^{1+2q} = D_8^{circ q} is strictly {+I, -I} for all q >= 0. -/
theorem d8Pow_center_exact_all_q {q : Nat} (x : D8Pow q) :
    (∀ y : D8Pow q, d8Mul x y = d8Mul y x) ↔ x.2 = pzero q := by
  rcases x with ⟨sx, u⟩
  constructor
  · intro hcenter
    apply (sympForm_nondegenerate_all_q u).mp
    intro v
    have hc := congrArg Prod.fst (hcenter (false, v))
    simp only [d8Mul] at hc
    cases sx <;> cases h1 : cWCq u v <;> cases h2 : cWCq v u <;>
      simp [sympForm, h1, h2] at hc ⊢
  · intro hu y
    rcases y with ⟨sy, v⟩
    change u = pzero q at hu
    rw [hu]
    simp only [d8Mul, pxor, pzero, cWCq, bdot_zero_left, bdot_zero_right]
    rw [bxor_zero_left, bxor_zero_right, bxor_zero_left, bxor_zero_right]
    have hs : xor sx (xor sy false) = xor sy (xor sx false) := by
      cases sx <;> cases sy <;> rfl
    rw [hs]

/-! ### 3. All-q Weyl-Clifford MUOFI carrier matrices, biorthogonality & strip obstruction -/

theorem pm1_xor (a b : Bool) : pm1 (xor a b) = pm1 a * pm1 b := by
  cases a <;> cases b <;> rfl

theorem pm1_sq (a : Bool) : pm1 a * pm1 a = 1 := by
  cases a <;> rfl

/-- Exact summation over all 2^q elements of BV q. -/
def sumBV : (q : Nat) → (BV q → Int) → Int
  | 0,     f => f ()
  | q + 1, f => sumBV q (fun v => f (false, v)) + sumBV q (fun v => f (true, v))

theorem sumBV_congr : {q : Nat} → {f g : BV q → Int} →
    (∀ x : BV q, f x = g x) → sumBV q f = sumBV q g
  | 0,     _, _, h => h ()
  | q + 1, _, _, h => by
      simp only [sumBV]
      rw [sumBV_congr (fun v => h (false, v)), sumBV_congr (fun v => h (true, v))]

theorem sumBV_const_zero : (q : Nat) → sumBV q (fun _ => 0) = 0
  | 0     => rfl
  | q + 1 => by
      simp only [sumBV, sumBV_const_zero q]
      rfl

theorem sumBV_scale : (q : Nat) → (c : Int) → (f : BV q → Int) →
    sumBV q (fun x => c * f x) = c * sumBV q f
  | 0,     _, _ => rfl
  | q + 1, c, f => by
      simp only [sumBV, sumBV_scale q c]
      exact (Int.mul_add c _ _).symm

theorem sumBV_xor_translate : {q : Nat} → (c : BV q) → (f : BV q → Int) →
    sumBV q (fun x => f (bxor x c)) = sumBV q f
  | 0,     (),      _ => rfl
  | q + 1, (bc, c), f => by
      cases bc
      · show sumBV q (fun v => f (false, bxor v c)) + sumBV q (fun v => f (true, bxor v c)) =
             sumBV q (fun v => f (false, v)) + sumBV q (fun v => f (true, v))
        rw [sumBV_xor_translate c (fun v => f (false, v)),
            sumBV_xor_translate c (fun v => f (true, v))]
      · show sumBV q (fun v => f (true, bxor v c)) + sumBV q (fun v => f (false, bxor v c)) =
             sumBV q (fun v => f (false, v)) + sumBV q (fun v => f (true, v))
        rw [sumBV_xor_translate c (fun v => f (true, v)),
            sumBV_xor_translate c (fun v => f (false, v)),
            Int.add_comm]

theorem sumBV_comm : {q1 q2 : Nat} → (f : BV q1 → BV q2 → Int) →
    sumBV q1 (fun x => sumBV q2 (fun y => f x y)) =
    sumBV q2 (fun y => sumBV q1 (fun x => f x y))
  | 0,      _,  _ => rfl
  | q1 + 1, q2, f => by
      simp only [sumBV]
      rw [sumBV_comm (fun x y => f (false, x) y),
          sumBV_comm (fun x y => f (true, x) y)]
      have hadd : ∀ (n : Nat) (g h : BV n → Int),
          sumBV n g + sumBV n h = sumBV n (fun y => g y + h y) := by
        intro n
        induction n with
        | zero => intro g h; rfl
        | succ m ih =>
            intro g h
            simp only [sumBV]
            have h1 := ih (fun v => g (false, v)) (fun v => h (false, v))
            have h2 := ih (fun v => g (true, v)) (fun v => h (true, v))
            omega
      exact hadd q2 _ _

/-- Character orthogonality over F_2^q for all q >= 0:
    sum_{x in F_2^q} (-1)^{<x, w>_2} = 2^q if w = 0, else 0. -/
theorem charSum_eq_all_q {q : Nat} (w : BV q) :
    sumBV q (fun x => pm1 (bdot x w)) = (if w = bzero q then (2 : Int) ^ q else 0) := by
  induction q with
  | zero =>
      cases w
      rfl
  | succ q ih =>
      by_cases hw0 : w = bzero (q + 1)
      · simp only [hw0, ite_true]
        show sumBV q (fun v => pm1 (xor (false && false) (bdot v (bzero q)))) +
             sumBV q (fun v => pm1 (xor (true && false) (bdot v (bzero q)))) =
             (2 : Int) ^ (q + 1)
        have h0 : ∀ v : BV q, pm1 (xor (false && false) (bdot v (bzero q))) = pm1 (bdot v (bzero q)) := by
          intro v; cases bdot v (bzero q) <;> rfl
        have h1 : ∀ v : BV q, pm1 (xor (true && false) (bdot v (bzero q))) = pm1 (bdot v (bzero q)) := by
          intro v; cases bdot v (bzero q) <;> rfl
        rw [sumBV_congr h0, sumBV_congr h1, ih (bzero q)]
        simp only [ite_true, Int.pow_succ]
        omega
      · simp only [hw0, ite_false]
        rcases w with ⟨bw, w'⟩
        cases bw
        · have hw' : w' ≠ bzero q := by
            intro hz
            apply hw0
            rw [hz]
            rfl
          show sumBV q (fun v => pm1 (xor (false && false) (bdot v w'))) +
               sumBV q (fun v => pm1 (xor (true && false) (bdot v w'))) = 0
          have h0 : ∀ v : BV q, pm1 (xor (false && false) (bdot v w')) = pm1 (bdot v w') := by
            intro v; cases bdot v w' <;> rfl
          have h1 : ∀ v : BV q, pm1 (xor (true && false) (bdot v w')) = pm1 (bdot v w') := by
            intro v; cases bdot v w' <;> rfl
          rw [sumBV_congr h0, sumBV_congr h1, ih w']
          simp only [hw', ite_false]
          rfl
        · show sumBV q (fun v => pm1 (xor (false && true) (bdot v w'))) +
               sumBV q (fun v => pm1 (xor (true && true) (bdot v w'))) = 0
          have h0 : ∀ v : BV q, pm1 (xor (false && true) (bdot v w')) = pm1 (bdot v w') := by
            intro v; cases bdot v w' <;> rfl
          have h1 : ∀ v : BV q, pm1 (xor (true && true) (bdot v w')) = (-1) * pm1 (bdot v w') := by
            intro v
            change pm1 (xor true (bdot v w')) = (-1) * pm1 (bdot v w')
            rw [pm1_xor]
            rfl
          rw [sumBV_congr h0, sumBV_congr h1, sumBV_scale]
          omega

/-- Unscaled (a, b)-entry of the q-rail Weyl-Clifford MUOFI carrier
    sqrt(2^q) * Gamma_{alpha, beta} = (sqrt(2^q) H_{2^q}) X_alpha Z_beta:
    (-1)^{<a, b + alpha>_2 + <b, beta>_2} in {-1, +1}. -/
def wcEntry {q : Nat} (α β a b : BV q) : Int :=
  pm1 (xor (bdot a (bxor b α)) (bdot b β))

/-- Welch MUB entrywise flatness for all q >= 0: every unscaled carrier entry squares to 1
    (so every normalized entry of E_k(e_u e_v^T) has squared modulus 1 / D^2). -/
theorem wcEntry_sq_one_all_q {q : Nat} (α β a b : BV q) :
    wcEntry α β a b * wcEntry α β a b = 1 :=
  pm1_sq _

/-- Matrix orthogonality (Gamma_{alpha,beta}^T * Gamma_{alpha,beta} = I_{2^q}) in exact
    unscaled integer form for all q >= 0. -/
theorem wc_matrix_orthog_all_q {q : Nat} (α β b1 b2 : BV q) :
    sumBV q (fun a => wcEntry α β a b1 * wcEntry α β a b2) =
      (if b1 = b2 then (2 : Int) ^ q else 0) := by
  have hprod : ∀ a : BV q,
      wcEntry α β a b1 * wcEntry α β a b2 =
        pm1 (xor (bdot b1 β) (bdot b2 β)) * pm1 (bdot a (bxor b1 b2)) := by
    intro a
    simp only [wcEntry, ← pm1_xor]
    have hlin :
        xor (xor (bdot a (bxor b1 α)) (bdot b1 β)) (xor (bdot a (bxor b2 α)) (bdot b2 β)) =
        xor (xor (bdot b1 β) (bdot b2 β)) (bdot a (bxor b1 b2)) := by
      have hdiff : bxor (bxor b1 α) (bxor b2 α) = bxor b1 b2 := by
        rw [bxor_comm b2 α, bxor_assoc, ← bxor_assoc α α b2, bxor_self, bxor_zero_left]
      rw [← hdiff, bdot_xor_right a (bxor b1 α) (bxor b2 α)]
      cases bdot a (bxor b1 α) <;> cases bdot a (bxor b2 α) <;>
        cases bdot b1 β <;> cases bdot b2 β <;> rfl
    rw [hlin, pm1_xor]
  rw [sumBV_congr hprod, sumBV_scale, charSum_eq_all_q (bxor b1 b2)]
  by_cases hb : b1 = b2
  · rw [hb, bxor_self]
    have hself : xor (bdot b2 β) (bdot b2 β) = false := by cases bdot b2 β <;> rfl
    rw [hself]
    simp [pm1]
  · have hne : bxor b1 b2 ≠ bzero q := by
      intro hz
      exact hb ((bxor_eq_zero_iff b1 b2).mp hz)
    simp [hb, hne]

private theorem pow2_mul_pow2 : (q : Nat) → (2 : Int) ^ q * (2 : Int) ^ q = (4 : Int) ^ q
  | 0     => rfl
  | q + 1 => by
      simp only [Int.pow_succ]
      have ih := pow2_mul_pow2 q
      calc ((2 : Int) ^ q * 2) * ((2 : Int) ^ q * 2)
          = ((2 : Int) ^ q * (2 : Int) ^ q) * 4 := by
              have h2 : (2 : Int) * 2 = 4 := rfl
              calc ((2 : Int) ^ q * 2) * ((2 : Int) ^ q * 2)
                  = (2 : Int) ^ q * (2 * ((2 : Int) ^ q * 2)) := Int.mul_assoc _ _ _
                _ = (2 : Int) ^ q * ((2 * (2 : Int) ^ q) * 2) := by rw [Int.mul_assoc 2]
                _ = (2 : Int) ^ q * (((2 : Int) ^ q * 2) * 2) := by rw [Int.mul_comm 2 ((2 : Int) ^ q)]
                _ = (2 : Int) ^ q * ((2 : Int) ^ q * (2 * 2)) := by rw [Int.mul_assoc ((2 : Int) ^ q) 2 2]
                _ = ((2 : Int) ^ q * (2 : Int) ^ q) * 4 := by rw [← Int.mul_assoc, h2]
        _ = (4 : Int) ^ q * 4 := by rw [ih]

/-- Exact zero-crosstalk Frobenius biorthogonality for all q >= 0:
    sum_{a, b in F_2^q} Gamma_{alpha_1, beta_1}(a, b) * Gamma_{alpha_2, beta_2}(a, b)
    = 4^q if (alpha_1, beta_1) = (alpha_2, beta_2), else 0. -/
theorem wc_frobenius_biorthog_all_q {q : Nat} (α1 β1 α2 β2 : BV q) :
    sumBV q (fun a => sumBV q (fun b => wcEntry α1 β1 a b * wcEntry α2 β2 a b)) =
      (if α1 = α2 ∧ β1 = β2 then (4 : Int) ^ q else 0) := by
  rw [sumBV_comm]
  have hinner : ∀ b : BV q,
      sumBV q (fun a => wcEntry α1 β1 a b * wcEntry α2 β2 a b) =
        pm1 (bdot b (bxor β1 β2)) * (if α1 = α2 then (2 : Int) ^ q else 0) := by
    intro b
    have hprod : ∀ a : BV q,
        wcEntry α1 β1 a b * wcEntry α2 β2 a b =
          pm1 (bdot b (bxor β1 β2)) * pm1 (bdot a (bxor α1 α2)) := by
      intro a
      simp only [wcEntry, ← pm1_xor]
      have hdiff : bxor (bxor b α1) (bxor b α2) = bxor α1 α2 := by
        rw [bxor_assoc, ← bxor_assoc α1 b α2, bxor_comm α1 b, bxor_assoc,
            ← bxor_assoc b b (bxor α1 α2), bxor_self, bxor_zero_left]
      have hlin :
          xor (xor (bdot a (bxor b α1)) (bdot b β1)) (xor (bdot a (bxor b α2)) (bdot b β2)) =
          xor (bdot b (bxor β1 β2)) (bdot a (bxor α1 α2)) := by
        rw [← hdiff, bdot_xor_right a (bxor b α1) (bxor b α2), bdot_xor_right b β1 β2]
        cases bdot a (bxor b α1) <;> cases bdot a (bxor b α2) <;>
          cases bdot b β1 <;> cases bdot b β2 <;> rfl
      rw [hlin, pm1_xor]
    rw [sumBV_congr hprod, sumBV_scale, charSum_eq_all_q (bxor α1 α2)]
    by_cases hα : α1 = α2
    · rw [hα, bxor_self]
      simp
    · have hne : bxor α1 α2 ≠ bzero q := fun hz => hα ((bxor_eq_zero_iff α1 α2).mp hz)
      simp [hα, hne]
  rw [sumBV_congr hinner]
  by_cases hα : α1 = α2
  · simp only [hα, ite_true]
    have hcomm : ∀ b : BV q,
        pm1 (bdot b (bxor β1 β2)) * (2 : Int) ^ q = (2 : Int) ^ q * pm1 (bdot b (bxor β1 β2)) :=
      fun _ => Int.mul_comm _ _
    rw [sumBV_congr hcomm, sumBV_scale, charSum_eq_all_q (bxor β1 β2)]
    by_cases hβ : β1 = β2
    · rw [hβ, bxor_self]
      simp [pow2_mul_pow2 q]
    · have hne : bxor β1 β2 ≠ bzero q := fun hz => hβ ((bxor_eq_zero_iff β1 β2).mp hz)
      simp [hβ, hne]
  · simp only [hα, ite_false, false_and, Int.mul_zero, sumBV_const_zero]

/-- Universal column-strip subgroup obstruction for all q >= 0:
    summing Gamma_{alpha, beta} over all beta in F_2^q vanishes identically on every
    block-column b != 0 (supported strictly inside block-column b = 0). -/
theorem wc_col_strip_localization_all_q {q : Nat} (α a b : BV q) :
    sumBV q (fun β => wcEntry α β a b) =
      (if b = bzero q then pm1 (bdot a α) * (2 : Int) ^ q else 0) := by
  have hsplit : ∀ β : BV q,
      wcEntry α β a b = pm1 (bdot a (bxor b α)) * pm1 (bdot β b) := by
    intro β
    simp only [wcEntry, pm1_xor]
    rw [bdot_symm b β]
  rw [sumBV_congr hsplit, sumBV_scale, charSum_eq_all_q b]
  by_cases hb : b = bzero q
  · rw [hb, bxor_zero_left]
    simp
  · simp [hb]

/-- Universal row-strip subgroup obstruction for all q >= 0:
    summing Gamma_{alpha, 0} over all alpha in F_2^q vanishes identically on every
    block-row a != 0 (supported strictly inside block-row a = 0). -/
theorem wc_row_strip_localization_all_q {q : Nat} (a b : BV q) :
    sumBV q (fun α => wcEntry α (bzero q) a b) =
      (if a = bzero q then (2 : Int) ^ q else 0) := by
  have hsimp : ∀ α : BV q,
      wcEntry α (bzero q) a b = pm1 (bdot (bxor α b) a) := by
    intro α
    simp only [wcEntry, bdot_zero_right]
    have hxor0 : ∀ x : Bool, xor x false = x := by intro x; cases x <;> rfl
    rw [hxor0, bxor_comm b α, bdot_symm a (bxor α b)]
  rw [sumBV_congr hsimp, sumBV_xor_translate b (fun z => pm1 (bdot z a)), charSum_eq_all_q a]

/-- Strict commutative-vs-twisted DoF deficit for all q >= 1:
    commutative R[V_4^q] spans at most 2^q diagonal modes in Mat_{2^q}(R), whereas
    the Omega_q-twisted Weyl-Clifford atlas spans all 4^q = (2^q)^2 matrix modes. -/
theorem commutative_vs_twisted_dof_gap_all_q :
    ∀ q : Nat, 1 ≤ q → 2 ^ q < 4 ^ q ∧ 2 ^ q * 2 ^ q = 4 ^ q := by
  intro q hq
  induction q with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero => decide
      | succ m =>
          obtain ⟨hlt, hmul⟩ := ih (by omega)
          constructor
          · simp only [Nat.pow_succ]
            omega
          · simp only [Nat.pow_succ]
            calc (2 ^ (m + 1) * 2) * (2 ^ (m + 1) * 2)
                = (2 ^ (m + 1) * 2 ^ (m + 1)) * 4 := by
                    calc (2 ^ (m + 1) * 2) * (2 ^ (m + 1) * 2)
                        = 2 ^ (m + 1) * (2 * (2 ^ (m + 1) * 2)) := Nat.mul_assoc _ _ _
                      _ = 2 ^ (m + 1) * ((2 * 2 ^ (m + 1)) * 2) := by rw [Nat.mul_assoc 2]
                      _ = 2 ^ (m + 1) * ((2 ^ (m + 1) * 2) * 2) := by rw [Nat.mul_comm 2 (2 ^ (m + 1))]
                      _ = 2 ^ (m + 1) * (2 ^ (m + 1) * 4) := by rw [Nat.mul_assoc (2 ^ (m + 1)) 2 2]
                      _ = (2 ^ (m + 1) * 2 ^ (m + 1)) * 4 := (Nat.mul_assoc _ _ _).symm
              _ = 4 ^ (m + 1) * 4 := by rw [hmul]

/-! ### 4. Symbolic all-q (q >= 2) F_2-linear Graeco-Latin interleaver & Tier-1 Parseval recovery

    Every integer q >= 2 decomposes into F_4 (2-bit) and F_8 (3-bit) blocks, yielding an
    explicit fixed-point-free F_2-linear automorphism T_q (`glOmega`) on BV q with closed-form
    inverses T_q^{-1} (`glOmegaInv`) and (I + T_q)^{-1} (`glShiftInv`). Defining
    pi_{GL,q}(a, b) = (a + b, a + T_q(b)) lifts the Graeco-Latin row/column transversal theorem
    and Tier-1 exact Parseval tight-frame isometry (kappa = 1) to ALL q >= 2 symbolically. -/

def glOmega : {q : Nat} → BV q → BV q
  | 0,     u                        => u
  | 1,     u                        => u
  | 2,     (b0, (b1, ()))           => (b1, (xor b0 b1, ()))
  | 3,     (b0, (b1, (b2, ())))     => (b2, (xor b0 b2, (b1, ())))
  | n + 4, (b0, (b1, tail))         => (b1, (xor b0 b1, @glOmega (n + 2) tail))

def glOmegaInv : {q : Nat} → BV q → BV q
  | 0,     u                        => u
  | 1,     u                        => u
  | 2,     (b0, (b1, ()))           => (xor b0 b1, (b0, ()))
  | 3,     (b0, (b1, (b2, ())))     => (xor b0 b1, (b2, (b0, ())))
  | n + 4, (b0, (b1, tail))         => (xor b0 b1, (b0, @glOmegaInv (n + 2) tail))

def glShiftInv : {q : Nat} → BV q → BV q
  | 0,     u                        => u
  | 1,     u                        => u
  | 2,     (b0, (b1, ()))           => (b1, (xor b0 b1, ()))
  | 3,     (b0, (b1, (b2, ())))     => (xor b1 b2, (xor b0 b1, (xor b0 (xor b1 b2), ())))
  | n + 4, (b0, (b1, tail))         => (b1, (xor b0 b1, @glShiftInv (n + 2) tail))

theorem glOmega_bij_all_q :
    ∀ (q : Nat), 2 ≤ q →
      (∀ u : BV q, glOmegaInv (glOmega u) = u) ∧
      (∀ v : BV q, glOmega (glOmegaInv v) = v) ∧
      (∀ u : BV q, glShiftInv (bxor u (glOmega u)) = u) ∧
      (∀ v : BV q, bxor (glShiftInv v) (glOmega (glShiftInv v)) = v)
  | 0,     hq => absurd hq (by decide)
  | 1,     hq => absurd hq (by decide)
  | 2,     _  => by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro ⟨b0, b1, ()⟩; cases b0 <;> cases b1 <;> rfl
      · intro ⟨b0, b1, ()⟩; cases b0 <;> cases b1 <;> rfl
      · intro ⟨b0, b1, ()⟩; cases b0 <;> cases b1 <;> rfl
      · intro ⟨b0, b1, ()⟩; cases b0 <;> cases b1 <;> rfl
  | 3,     _  => by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro ⟨b0, b1, b2, ()⟩; cases b0 <;> cases b1 <;> cases b2 <;> rfl
      · intro ⟨b0, b1, b2, ()⟩; cases b0 <;> cases b1 <;> cases b2 <;> rfl
      · intro ⟨b0, b1, b2, ()⟩; cases b0 <;> cases b1 <;> cases b2 <;> rfl
      · intro ⟨b0, b1, b2, ()⟩; cases b0 <;> cases b1 <;> cases b2 <;> rfl
  | n + 4, _  => by
      obtain ⟨ih1, ih2, ih3, ih4⟩ := glOmega_bij_all_q (n + 2) (by omega)
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro ⟨b0, b1, tail⟩
        show (xor b1 (xor b0 b1), (b1, glOmegaInv (glOmega tail))) = (b0, (b1, tail))
        rw [ih1 tail]
        cases b0 <;> cases b1 <;> rfl
      · intro ⟨b0, b1, tail⟩
        show (b0, (xor (xor b0 b1) b0, glOmega (glOmegaInv tail))) = (b0, (b1, tail))
        rw [ih2 tail]
        cases b0 <;> cases b1 <;> rfl
      · intro ⟨b0, b1, tail⟩
        show (xor b1 (xor b0 b1), (xor (xor b0 b1) (xor b1 (xor b0 b1)),
              glShiftInv (bxor tail (glOmega tail)))) = (b0, (b1, tail))
        rw [ih3 tail]
        cases b0 <;> cases b1 <;> rfl
      · intro ⟨b0, b1, tail⟩
        show (xor b1 (xor b0 b1), (xor (xor b0 b1) (xor b1 (xor b0 b1)),
              bxor (glShiftInv tail) (glOmega (glShiftInv tail)))) = (b0, (b1, tail))
        rw [ih4 tail]
        cases b0 <;> cases b1 <;> rfl

theorem sumBV_glOmega_all_q :
    ∀ (q : Nat), 2 ≤ q → ∀ (f : BV q → Int),
      sumBV q (fun b => f (glOmega b)) = sumBV q f
  | 0,     hq, _ => absurd hq (by decide)
  | 1,     hq, _ => absurd hq (by decide)
  | 2,     _,  f => by
      simp only [sumBV, glOmega]
      change (f (false, (false, ())) + f (true, (true, ()))) +
             (f (false, (true, ())) + f (true, (false, ()))) =
             (f (false, (false, ())) + f (false, (true, ()))) +
             (f (true, (false, ())) + f (true, (true, ())))
      omega
  | 3,     _,  f => by
      simp only [sumBV, glOmega]
      change ((f (false, (false, (false, ()))) + f (true, (true, (false, ())))) +
              (f (false, (false, (true, ()))) + f (true, (true, (true, ()))))) +
             ((f (false, (true, (false, ()))) + f (true, (false, (false, ())))) +
              (f (false, (true, (true, ()))) + f (true, (false, (true, ()))))) =
             ((f (false, (false, (false, ()))) + f (false, (false, (true, ())))) +
              (f (false, (true, (false, ()))) + f (false, (true, (true, ()))))) +
             ((f (true, (false, (false, ()))) + f (true, (false, (true, ())))) +
              (f (true, (true, (false, ()))) + f (true, (true, (true, ())))))
      omega
  | n + 4, _,  f => by
      have ih := sumBV_glOmega_all_q (n + 2) (by omega)
      simp only [sumBV, glOmega]
      change (sumBV (n + 2) (fun t => f (false, (false, glOmega t))) +
              sumBV (n + 2) (fun t => f (true, (true, glOmega t)))) +
             (sumBV (n + 2) (fun t => f (false, (true, glOmega t))) +
              sumBV (n + 2) (fun t => f (true, (false, glOmega t)))) =
             (sumBV (n + 2) (fun t => f (false, (false, t))) +
              sumBV (n + 2) (fun t => f (false, (true, t)))) +
             (sumBV (n + 2) (fun t => f (true, (false, t))) +
              sumBV (n + 2) (fun t => f (true, (true, t))))
      rw [ih (fun t => f (false, (false, t))),
          ih (fun t => f (true, (true, t))),
          ih (fun t => f (false, (true, t))),
          ih (fun t => f (true, (false, t)))]
      omega

/-- All-q (q >= 2) affine Graeco-Latin block interleaver pi_{GL,q}(a, b) = (a + b, a + T_q(b))
    and its closed-form inverse pi_{GL,q}^{-1}(p, r) = (p + (I + T_q)^{-1}(p + r), (I + T_q)^{-1}(p + r)). -/
def piGLq {q : Nat} (a b : BV q) : BV q × BV q :=
  (bxor a b, bxor a (glOmega b))

def piGLqInv {q : Nat} (p r : BV q) : BV q × BV q :=
  let b := glShiftInv (bxor p r)
  (bxor p b, b)

private theorem bxor_cancel_right {q : Nat} (u v : BV q) : bxor (bxor u v) v = u := by
  rw [bxor_assoc, bxor_self, bxor_zero_right]

/-- Symbolic all-q bijection theorem for pi_{GL,q} (q >= 2). -/
theorem piGLq_bijection_all_q {q : Nat} (hq : 2 ≤ q) :
    (∀ a b : BV q, piGLqInv (piGLq a b).1 (piGLq a b).2 = (a, b)) ∧
    (∀ p r : BV q, piGLq (piGLqInv p r).1 (piGLqInv p r).2 = (p, r)) := by
  obtain ⟨_, _, hS1, hS2⟩ := glOmega_bij_all_q q hq
  constructor
  · intro a b
    simp only [piGLq, piGLqInv]
    have hdiff : bxor (bxor a b) (bxor a (glOmega b)) = bxor b (glOmega b) := by
      rw [bxor_assoc, ← bxor_assoc b a (glOmega b), bxor_comm b a, bxor_assoc,
          ← bxor_assoc a a _, bxor_self, bxor_zero_left]
    rw [hdiff, hS1 b, bxor_cancel_right]
  · intro p r
    simp only [piGLq, piGLqInv]
    have hb : bxor (glShiftInv (bxor p r)) (glOmega (glShiftInv (bxor p r))) = bxor p r :=
      hS2 (bxor p r)
    have h1 : bxor (bxor p (glShiftInv (bxor p r))) (glShiftInv (bxor p r)) = p :=
      bxor_cancel_right p _
    have h2 : bxor (bxor p (glShiftInv (bxor p r))) (glOmega (glShiftInv (bxor p r))) = r := by
      rw [bxor_assoc, hb, bxor_cancel_left]
    rw [h1, h2]

/-- Symbolic all-q Graeco-Latin row and column transversal theorem (q >= 2):
    every physical row strip {p = c} and every physical column strip {r = c}
    intersects each logical row a in a unique b and each logical column b in a unique a. -/
theorem piGLq_transversal_all_q {q : Nat} (hq : 2 ≤ q) (c a b : BV q) :
    ((piGLq a b).1 = c ↔ a = bxor c b) ∧
    ((piGLq a b).1 = c ↔ b = bxor c a) ∧
    ((piGLq a b).2 = c ↔ a = bxor c (glOmega b)) ∧
    ((piGLq a b).2 = c ↔ b = glOmegaInv (bxor c a)) := by
  obtain ⟨hT1, hT2, _, _⟩ := glOmega_bij_all_q q hq
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [piGLq]
    constructor
    · intro h; rw [← h, bxor_cancel_right]
    · intro h; rw [h, bxor_cancel_right]
  · simp only [piGLq]
    constructor
    · intro h; rw [← h, bxor_comm (bxor a b) a, bxor_cancel_left]
    · intro h; rw [h, bxor_comm c a, bxor_cancel_left]
  · simp only [piGLq]
    constructor
    · intro h; rw [← h, bxor_cancel_right]
    · intro h; rw [h, bxor_cancel_right]
  · simp only [piGLq]
    constructor
    · intro h
      have hg : glOmega b = bxor c a := by
        rw [← h, bxor_comm (bxor a (glOmega b)) a, bxor_cancel_left]
      rw [← hg, hT1 b]
    · intro h
      rw [h, hT2 (bxor c a), bxor_comm c a, bxor_cancel_left]

/-- Symbolic all-q Tier-1 exact Parseval tight-frame recovery on S_{iso,q} = F_2^q x {0} (q >= 2):
    for EVERY physical row strip p = c and EVERY physical column strip r = c, the erased
    2^q tiles contribute inner product 2^q * delta_{alpha_1, alpha_2}, so the surviving
    (2^q - 1)*2^q tiles form an exact tight Parseval frame with Gram matrix
    (4^q - 2^q) * I_{2^q} (condition number kappa = 1 for all q >= 2, curing the
    rank collapse of Theorem 4.5 on S_{iso,q}). -/
theorem piGLq_tier1_strip_isometry_all_q {q : Nat} (hq : 2 ≤ q) (c α1 α2 : BV q) :
    sumBV q (fun b =>
      wcEntry α1 (bzero q) (bxor c b) b * wcEntry α2 (bzero q) (bxor c b) b) =
      (if α1 = α2 then (2 : Int) ^ q else 0) ∧
    sumBV q (fun b =>
      wcEntry α1 (bzero q) (bxor c (glOmega b)) b * wcEntry α2 (bzero q) (bxor c (glOmega b)) b) =
      (if α1 = α2 then (2 : Int) ^ q else 0) := by
  have hprod : ∀ a b : BV q,
      wcEntry α1 (bzero q) a b * wcEntry α2 (bzero q) a b = pm1 (bdot a (bxor α1 α2)) := by
    intro a b
    simp only [wcEntry, bdot_zero_right, ← pm1_xor]
    have hdiff : bxor (bxor b α1) (bxor b α2) = bxor α1 α2 := by
      rw [bxor_assoc, ← bxor_assoc α1 b α2, bxor_comm α1 b, bxor_assoc,
          ← bxor_assoc b b (bxor α1 α2), bxor_self, bxor_zero_left]
    have hxor0 : ∀ u v : Bool, xor (xor u false) (xor v false) = xor u v := by
      intro u v; cases u <;> cases v <;> rfl
    rw [hxor0, ← bdot_xor_right a (bxor b α1) (bxor b α2), hdiff]
  constructor
  · have h1 : ∀ b : BV q,
        wcEntry α1 (bzero q) (bxor c b) b * wcEntry α2 (bzero q) (bxor c b) b =
          pm1 (bdot (bxor b c) (bxor α1 α2)) := by
      intro b
      rw [hprod (bxor c b) b, bxor_comm c b]
    rw [sumBV_congr h1, sumBV_xor_translate c (fun a => pm1 (bdot a (bxor α1 α2))),
        charSum_eq_all_q (bxor α1 α2)]
    by_cases hα : α1 = α2
    · rw [hα, bxor_self]; simp
    · have hne : bxor α1 α2 ≠ bzero q := fun hz => hα ((bxor_eq_zero_iff α1 α2).mp hz)
      simp [hα, hne]
  · have h2 : ∀ b : BV q,
        wcEntry α1 (bzero q) (bxor c (glOmega b)) b * wcEntry α2 (bzero q) (bxor c (glOmega b)) b =
          pm1 (bdot (bxor (glOmega b) c) (bxor α1 α2)) := by
      intro b
      rw [hprod (bxor c (glOmega b)) b, bxor_comm c (glOmega b)]
    rw [sumBV_congr h2,
        sumBV_glOmega_all_q q hq (fun u => pm1 (bdot (bxor u c) (bxor α1 α2))),
        sumBV_xor_translate c (fun a => pm1 (bdot a (bxor α1 α2))),
        charSum_eq_all_q (bxor α1 α2)]
    by_cases hα : α1 = α2
    · rw [hα, bxor_self]; simp
    · have hne : bxor α1 α2 ≠ bzero q := fun hz => hα ((bxor_eq_zero_iff α1 α2).mp hz)
      simp [hα, hne]

/-! ### 5. Symbolic all-q affine-erasure coset Gram & scalar-corrected block recovery -/

/-- Phase-space binary inner product on PV q = BV q x BV q. -/
def pdot {q : Nat} (u v : PV q) : Bool := xor (bdot u.1 v.1) (bdot u.2 v.2)

/-- Chirp-modulated Walsh entry (-1)^{eps(z) + <z, k>_2} over BV n. -/
def chirpWalsh {n : Nat} (ε : BV n → Bool) (z k : BV n) : Int :=
  pm1 (xor (ε z) (bdot z k))

/-- Exact tile-chirp cancellation on PV q for all q >= 0: multiplying two carrier
    columns at the same tile (a, b) cancels the quadratic Weyl phase <a, b>_2
    and reduces to the pure Walsh character (-1)^{<a, alpha1+alpha2>_2 + <b, beta1+beta2>_2}. -/
theorem wcEntry_chirp_cancel_all_q {q : Nat} (α1 β1 α2 β2 a b : BV q) :
    wcEntry α1 β1 a b * wcEntry α2 β2 a b =
      pm1 (pdot (a, b) (bxor α1 α2, bxor β1 β2)) := by
  simp only [wcEntry, pdot, ← pm1_xor]
  have hdiff : bxor (bxor b α1) (bxor b α2) = bxor α1 α2 := by
    rw [bxor_assoc, ← bxor_assoc α1 b α2, bxor_comm α1 b, bxor_assoc,
        ← bxor_assoc b b (bxor α1 α2), bxor_self, bxor_zero_left]
  have hlin :
      xor (xor (bdot a (bxor b α1)) (bdot b β1)) (xor (bdot a (bxor b α2)) (bdot b β2)) =
      xor (bdot a (bxor α1 α2)) (bdot b (bxor β1 β2)) := by
    rw [← hdiff, bdot_xor_right a (bxor b α1) (bxor b α2), bdot_xor_right b β1 β2]
    cases bdot a (bxor b α1) <;> cases bdot a (bxor b α2) <;>
      cases bdot b β1 <;> cases bdot b β2 <;> rfl
  rw [hlin]

/-- Symbolic all-dimension affine-subspace erased Gram identity:
    for any ambient dimension n, subspace dimension d, tile chirp eps, shift t,
    linear parameterization phi : BV d -> BV n, and coset-syndrome map psi : BV n -> BV d
    satisfying <phi(u), w>_2 = <u, psi(w)>_2 and psi(j + k) = psi(j) + psi(k),
    the erased inner product of columns j, k over E = t + im(phi) vanishes across
    distinct H-cosets (psi(j) != psi(k)) and equals (-1)^{<t, j+k>_2} * 2^d within each coset. -/
theorem affineErasedGram_all_n {n d : Nat} (ε : BV n → Bool) (t : BV n)
    (φ : BV d → BV n) (ψ : BV n → BV d)
    (hadj : ∀ (u : BV d) (w : BV n), bdot (φ u) w = bdot u (ψ w))
    (hlin : ∀ j k : BV n, ψ (bxor j k) = bxor (ψ j) (ψ k))
    (j k : BV n) :
    sumBV d (fun u =>
      chirpWalsh ε (bxor t (φ u)) j * chirpWalsh ε (bxor t (φ u)) k) =
      (if ψ j = ψ k then pm1 (bdot t (bxor j k)) * (2 : Int) ^ d else 0) := by
  have hterm : ∀ u : BV d,
      chirpWalsh ε (bxor t (φ u)) j * chirpWalsh ε (bxor t (φ u)) k =
        pm1 (bdot t (bxor j k)) * pm1 (bdot u (bxor (ψ j) (ψ k))) := by
    intro u
    simp only [chirpWalsh, ← pm1_xor]
    have hcancel : ∀ e a b : Bool, xor (xor e a) (xor e b) = xor a b := by
      intro e a b; cases e <;> cases a <;> cases b <;> rfl
    rw [hcancel, ← bdot_xor_right (bxor t (φ u)) j k,
        bdot_xor_left t (φ u) (bxor j k), hadj u (bxor j k), hlin j k, pm1_xor]
  rw [sumBV_congr hterm, sumBV_scale, charSum_eq_all_q (bxor (ψ j) (ψ k))]
  by_cases heq : ψ j = ψ k
  · rw [heq, bxor_self]
    simp
  · have hne : bxor (ψ j) (ψ k) ≠ bzero d := fun hz => heq ((bxor_eq_zero_iff _ _).mp hz)
    simp [heq, hne]

/-- Direct phase-space affine-erasure Gram identity for wcEntry on PV q (all q >= 0, all d >= 0). -/
theorem wc_affine_erasure_gram_all_q {q d : Nat} (t : PV q)
    (φ : BV d → PV q) (ψ : PV q → BV d)
    (hadj : ∀ (u : BV d) (w : PV q), pdot (φ u) w = bdot u (ψ w))
    (hlin : ∀ j k : PV q, ψ (pxor j k) = bxor (ψ j) (ψ k))
    (j k : PV q) :
    sumBV d (fun u =>
      let ab := pxor t (φ u)
      wcEntry j.1 j.2 ab.1 ab.2 * wcEntry k.1 k.2 ab.1 ab.2) =
      (if ψ j = ψ k then pm1 (pdot t (pxor j k)) * (2 : Int) ^ d else 0) := by
  have hterm : ∀ u : BV d,
      wcEntry j.1 j.2 (pxor t (φ u)).1 (pxor t (φ u)).2 *
        wcEntry k.1 k.2 (pxor t (φ u)).1 (pxor t (φ u)).2 =
        pm1 (pdot t (pxor j k)) * pm1 (bdot u (bxor (ψ j) (ψ k))) := by
    intro u
    rw [wcEntry_chirp_cancel_all_q]
    have hp : pdot (pxor t (φ u)) (pxor j k) = xor (pdot t (pxor j k)) (pdot (φ u) (pxor j k)) := by
      simp only [pdot, pxor, bdot_xor_left]
      cases bdot t.1 (bxor j.1 k.1) <;> cases bdot (φ u).1 (bxor j.1 k.1) <;>
        cases bdot t.2 (bxor j.2 k.2) <;> cases bdot (φ u).2 (bxor j.2 k.2) <;> rfl
    change pm1 (pdot (pxor t (φ u)) (pxor j k)) = _
    rw [hp, hadj u (pxor j k), hlin j k, pm1_xor]
  rw [sumBV_congr hterm, sumBV_scale, charSum_eq_all_q (bxor (ψ j) (ψ k))]
  by_cases heq : ψ j = ψ k
  · rw [heq, bxor_self]
    simp
  · have hne : bxor (ψ j) (ψ k) ≠ bzero d := fun hz => heq ((bxor_eq_zero_iff _ _).mp hz)
    simp [heq, hne]

/-- Signed coset moment sum_{(s, x) in entries} (-1)^s * x. -/
def cosetMoment : List (Bool × Int) → Int
  | []            => 0
  | (s, x) :: xs  => pm1 s * x + cosetMoment xs

/-- Unscaled surviving-Gram readout on a coset block of modulus h:
    (h * G_C * x)_i = h * x_i - v_i * (v^T x), where v_i = (-1)^{s_i} and M = v^T x. -/
def cosetReadout (h M : Int) (s : Bool) (x : Int) : Int :=
  h * x - pm1 s * M

/-- Signed sum of coset readouts sum_i v_i * b_i across the active coset block. -/
def cosetSignedReadoutSum (h M : Int) : List (Bool × Int) → Int
  | []            => 0
  | (s, x) :: xs  => pm1 s * cosetReadout h M s x + cosetSignedReadoutSum h M xs

private theorem cosetSignedReadoutSum_aux (h M : Int) : (entries : List (Bool × Int)) →
    cosetSignedReadoutSum h M entries = h * cosetMoment entries - (entries.length : Int) * M
  | [] => by simp [cosetSignedReadoutSum, cosetMoment]
  | (s, x) :: xs => by
      simp only [cosetSignedReadoutSum, cosetMoment, cosetReadout, List.length_cons]
      rw [cosetSignedReadoutSum_aux h M xs]
      have hlen : ((xs.length + 1 : Nat) : Int) = (xs.length : Int) + 1 := by omega
      rw [hlen, Int.mul_add h, Int.add_mul (xs.length : Int) 1 M, Int.one_mul]
      cases s
      · change 1 * (h * x - 1 * M) + (h * cosetMoment xs - (xs.length : Int) * M) =
               (h * (1 * x) + h * cosetMoment xs) - ((xs.length : Int) * M + M)
        simp only [Int.one_mul]
        omega
      · change (-1) * (h * x - (-1) * M) + (h * cosetMoment xs - (xs.length : Int) * M) =
               (h * ((-1) * x) + h * cosetMoment xs) - ((xs.length : Int) * M + M)
        have hx : h * ((-1 : Int) * x) = -(h * x) := by
          calc h * ((-1 : Int) * x)
              = (h * (-1)) * x := (Int.mul_assoc h (-1) x).symm
            _ = (-h) * x := by simp
            _ = -(h * x) := Int.neg_mul h x
        rw [hx]
        omega

/-- Symbolic coset-moment law: summing v_i * b_i over an active coset block of size n
    scales the unknown moment M = v^T x by (h - n). -/
theorem blockSignedSum_law (h : Int) (entries : List (Bool × Int)) :
    let M := cosetMoment entries
    cosetSignedReadoutSum h M entries = (h - (entries.length : Int)) * M := by
  intro M
  rw [cosetSignedReadoutSum_aux h M entries, Int.sub_mul]

/-- Symbolic matrix-inversion-free block recovery theorem (Sherman-Morrison / FWHT scalar
    correction cleared of denominators): for any coset modulus h, active coset entries of
    size n, and slot (s, x),
      (h - n) * b + (-1)^s * (sum_r (-1)^{s_r} b_r) = h * (h - n) * x.
    Whenever 0 < h and n < h, h * (h - n) > 0, recovering x uniquely in O(1) per slot. -/
theorem blockExactRecover_law (h : Int) (entries : List (Bool × Int)) (s : Bool) (x : Int) :
    let M := cosetMoment entries
    let n := (entries.length : Int)
    (h - n) * cosetReadout h M s x + pm1 s * cosetSignedReadoutSum h M entries =
      h * (h - n) * x := by
  intro M n
  rw [blockSignedSum_law h entries]
  dsimp [cosetReadout]
  have hcomm : (h - n) * (h * x) = h * (h - n) * x := by
    rw [← Int.mul_assoc, Int.mul_comm (h - n) h]
  cases s
  · change (h - n) * (h * x - 1 * M) + 1 * ((h - n) * M) = h * (h - n) * x
    rw [Int.one_mul, Int.one_mul, Int.mul_sub, Int.sub_add_cancel, hcomm]
  · change (h - n) * (h * x - (-1) * M) + (-1) * ((h - n) * M) = h * (h - n) * x
    have h1 : h * x - (-1 : Int) * M = h * x + M := by omega
    have h2 : (-1 : Int) * ((h - n) * M) = -((h - n) * M) := by omega
    rw [h1, h2, Int.mul_add, ← hcomm]
    omega

/-- Converse full-coset nullspace witness: when an entire coset of size h = signs.length
    is active (`n = h`), the sign vector x_i = (-1)^{s_i} lies in the kernel of the
    surviving coset Gram block (`cosetReadout = 0` on every slot). -/
def signEntries (signs : List Bool) : List (Bool × Int) :=
  signs.map (fun s => (s, pm1 s))

theorem blockFullCoset_kernel (signs : List Bool) (s : Bool) :
    let entries := signEntries signs
    let h := (signs.length : Int)
    cosetMoment entries = h ∧
    cosetReadout h (cosetMoment entries) s (pm1 s) = 0 := by
  intro entries h
  have hmom : cosetMoment entries = h := by
    dsimp [entries, h, signEntries]
    induction signs with
    | nil => rfl
    | cons b bs ih =>
        simp only [List.map_cons, cosetMoment, pm1_sq, List.length_cons]
        rw [ih]
        omega
  refine ⟨hmom, ?_⟩
  rw [hmom]
  dsimp [cosetReadout]
  cases s <;> simp [pm1]

/-! ### 6. Symbolic all-q (q >= 2) beta-first J-coset round-robin simultaneous optimality -/

/-- Bit-dot adjoint T_q^T of glOmega on BV q (symmetric at q = 2, order-7 transpose at q = 3). -/
def glOmegaAdj : {q : Nat} → BV q → BV q
  | 0,     u                        => u
  | 1,     u                        => u
  | 2,     (v0, (v1, ()))           => (v1, (xor v0 v1, ()))
  | 3,     (v0, (v1, (v2, ())))     => (v1, (v2, (xor v0 v1, ())))
  | n + 4, (v0, (v1, tail))         => (v1, (xor v0 v1, @glOmegaAdj (n + 2) tail))

def glOmegaAdjInv : {q : Nat} → BV q → BV q
  | 0,     u                        => u
  | 1,     u                        => u
  | 2,     (u0, (u1, ()))           => (xor u0 u1, (u0, ()))
  | 3,     (u0, (u1, (u2, ())))     => (xor u2 u0, (u0, (u1, ())))
  | n + 4, (u0, (u1, tail))         => (xor u0 u1, (u0, @glOmegaAdjInv (n + 2) tail))

theorem bdot_glOmega_adj_all_q :
    ∀ (q : Nat), 2 ≤ q → ∀ (u v : BV q),
      bdot (glOmega u) v = bdot u (glOmegaAdj v)
  | 0,     hq => absurd hq (by decide)
  | 1,     hq => absurd hq (by decide)
  | 2,     _  => by
      intro ⟨b0, b1, ()⟩ ⟨v0, v1, ()⟩
      cases b0 <;> cases b1 <;> cases v0 <;> cases v1 <;> rfl
  | 3,     _  => by
      intro ⟨b0, b1, b2, ()⟩ ⟨v0, v1, v2, ()⟩
      cases b0 <;> cases b1 <;> cases b2 <;> cases v0 <;> cases v1 <;> cases v2 <;> rfl
  | n + 4, _  => by
      have ih := bdot_glOmega_adj_all_q (n + 2) (by omega)
      intro ⟨b0, b1, tu⟩ ⟨v0, v1, tv⟩
      show xor (b1 && v0) (xor ((xor b0 b1) && v1) (bdot (glOmega tu) tv)) =
           xor (b0 && v1) (xor (b1 && (xor v0 v1)) (bdot tu (glOmegaAdj tv)))
      rw [ih tu tv]
      cases b0 <;> cases b1 <;> cases v0 <;> cases v1 <;> cases bdot tu (glOmegaAdj tv) <;> rfl

theorem glOmegaAdj_bij_all_q :
    ∀ (q : Nat), 2 ≤ q →
      (∀ v : BV q, glOmegaAdjInv (glOmegaAdj v) = v) ∧
      (∀ u : BV q, glOmegaAdj (glOmegaAdjInv u) = u) ∧
      (∀ x y : BV q, glOmegaAdj (bxor x y) = bxor (glOmegaAdj x) (glOmegaAdj y))
  | 0,     hq => absurd hq (by decide)
  | 1,     hq => absurd hq (by decide)
  | 2,     _  => by
      refine ⟨?_, ?_, ?_⟩
      · intro ⟨v0, v1, ()⟩; cases v0 <;> cases v1 <;> rfl
      · intro ⟨u0, u1, ()⟩; cases u0 <;> cases u1 <;> rfl
      · intro ⟨x0, x1, ()⟩ ⟨y0, y1, ()⟩; cases x0 <;> cases x1 <;> cases y0 <;> cases y1 <;> rfl
  | 3,     _  => by
      refine ⟨?_, ?_, ?_⟩
      · intro ⟨v0, v1, v2, ()⟩; cases v0 <;> cases v1 <;> cases v2 <;> rfl
      · intro ⟨u0, u1, u2, ()⟩; cases u0 <;> cases u1 <;> cases u2 <;> rfl
      · intro ⟨x0, x1, x2, ()⟩ ⟨y0, y1, y2, ()⟩
        cases x0 <;> cases x1 <;> cases x2 <;> cases y0 <;> cases y1 <;> cases y2 <;> rfl
  | n + 4, _  => by
      obtain ⟨ih1, ih2, ih3⟩ := glOmegaAdj_bij_all_q (n + 2) (by omega)
      refine ⟨?_, ?_, ?_⟩
      · intro ⟨v0, v1, t⟩
        show (xor v1 (xor v0 v1), (v1, glOmegaAdjInv (glOmegaAdj t))) = (v0, (v1, t))
        rw [ih1 t]; cases v0 <;> cases v1 <;> rfl
      · intro ⟨u0, u1, t⟩
        show (u0, (xor (xor u0 u1) u0, glOmegaAdj (glOmegaAdjInv t))) = (u0, (u1, t))
        rw [ih2 t]; cases u0 <;> cases u1 <;> rfl
      · intro ⟨x0, x1, tx⟩ ⟨y0, y1, ty⟩
        show (xor x1 y1, (xor (xor x0 y0) (xor x1 y1), glOmegaAdj (bxor tx ty))) =
             (xor x1 y1, (xor (xor x0 x1) (xor y0 y1), bxor (glOmegaAdj tx) (glOmegaAdj ty)))
        rw [ih3 tx ty]; cases x0 <;> cases x1 <;> cases y0 <;> cases y1 <;> rfl

/-- Symbolic all-q (q >= 2) complete strip-erasure Gram matrix across ALL 4^q x 4^q slot pairs:
    - Physical row strip p = c has coset syndrome alpha + beta;
    - Physical column strip r = c has coset syndrome T_q^T(alpha) + beta. -/
theorem piGLq_all_slots_strip_gram_all_q {q : Nat} (hq : 2 ≤ q)
    (c : BV q) (j k : PV q) :
    sumBV q (fun b =>
      wcEntry j.1 j.2 (bxor c b) b * wcEntry k.1 k.2 (bxor c b) b) =
      (if bxor j.1 j.2 = bxor k.1 k.2 then
        pm1 (bdot c (bxor j.1 k.1)) * (2 : Int) ^ q else 0) ∧
    sumBV q (fun b =>
      wcEntry j.1 j.2 (bxor c (glOmega b)) b * wcEntry k.1 k.2 (bxor c (glOmega b)) b) =
      (if bxor (glOmegaAdj j.1) j.2 = bxor (glOmegaAdj k.1) k.2 then
        pm1 (bdot c (bxor j.1 k.1)) * (2 : Int) ^ q else 0) := by
  have hp0 : pm1 (pdot (c, bzero q) (bxor j.1 k.1, bxor j.2 k.2)) = pm1 (bdot c (bxor j.1 k.1)) := by
    simp only [pdot, bdot_zero_left]
    cases bdot c (bxor j.1 k.1) <;> rfl
  constructor
  · have hrow := wc_affine_erasure_gram_all_q (q := q) (d := q)
      (t := (c, bzero q))
      (φ := fun b => (b, b))
      (ψ := fun w => bxor w.1 w.2)
      (by intro u w; simp only [pdot, bdot_xor_right])
      (by intro u v; simp only [pxor]
          rw [bxor_assoc, ← bxor_assoc v.1 u.2 v.2, bxor_comm v.1 u.2, bxor_assoc, ← bxor_assoc])
      j k
    have h0 : ∀ b : BV q, bxor (bzero q) b = b := bxor_zero_left
    simp only [pxor, h0] at hrow
    rw [hp0] at hrow
    exact hrow
  · obtain ⟨_, _, hadj_lin⟩ := glOmegaAdj_bij_all_q q hq
    have hcol := wc_affine_erasure_gram_all_q (q := q) (d := q)
      (t := (c, bzero q))
      (φ := fun b => (glOmega b, b))
      (ψ := fun w => bxor (glOmegaAdj w.1) w.2)
      (by intro u w; simp only [pdot, bdot_glOmega_adj_all_q q hq, bdot_xor_right])
      (by intro u v; simp only [pxor, hadj_lin]
          rw [bxor_assoc, ← bxor_assoc (glOmegaAdj v.1) u.2 v.2,
              bxor_comm (glOmegaAdj v.1) u.2, bxor_assoc, ← bxor_assoc])
      j k
    have h0 : ∀ b : BV q, bxor (bzero q) b = b := bxor_zero_left
    simp only [pxor, h0] at hcol
    rw [hp0] at hcol
    exact hcol

/-- Most-significant-bit coordinate functional e_q in BV q. -/
def msbVec : (q : Nat) → BV q
  | 0     => ()
  | 1     => (true, ())
  | 2     => (false, (true, ()))
  | 3     => (false, (false, (true, ())))
  | n + 4 => (false, (false, msbVec (n + 2)))

/-- Elements of the 4-element subspace J_q = <e_q, T_q^T(e_q)> <= BV q. -/
def jSpanVec (q : Nat) (s : Bool × Bool) : BV q :=
  bxor (if s.1 then msbVec q else bzero q) (if s.2 then glOmegaAdj (msbVec q) else bzero q)

/-- All-q (q >= 2) beta-first J-coset round-robin schedule:
    pairs a 2-bit pass index s in Bool x Bool (4 passes) with a coset representative
    rep in BV (q - 2) (2^{q-2} cosets of BV q / J_q) to enumerate BV q bijectively. -/
def betaRoundRobin : (q : Nat) → (Bool × Bool) → BV (q - 2) → BV q
  | 0,     _,        _                   => ()
  | 1,     _,        _                   => (false, ())
  | 2,     (s0, s1), ()                  => (s1, (xor s0 s1, ()))
  | 3,     (s0, s1), (r0, ())            => (r0, (s1, (s0, ())))
  | n + 4, s,        (r0, (r1, tailRep)) => (r0, (r1, betaRoundRobin (n + 2) s tailRep))

def betaRoundRobinInv : (q : Nat) → BV q → (Bool × Bool) × BV (q - 2)
  | 0,     _                    => ((false, false), ())
  | 1,     _                    => ((false, false), ())
  | 2,     (b0, (b1, ()))       => ((xor b0 b1, b0), ())
  | 3,     (b0, (b1, (b2, ()))) => ((b2, b1), (b0, ()))
  | n + 4, (b0, (b1, tail))     =>
      let res := betaRoundRobinInv (n + 2) tail
      (res.1, (b0, (b1, res.2)))

theorem betaRoundRobin_bij_all_q :
    ∀ (q : Nat), 2 ≤ q →
      (∀ (s : Bool × Bool) (rep : BV (q - 2)),
        betaRoundRobinInv q (betaRoundRobin q s rep) = (s, rep)) ∧
      (∀ (β : BV q),
        let res := betaRoundRobinInv q β
        betaRoundRobin q res.1 res.2 = β) ∧
      (∀ (s1 s2 : Bool × Bool) (rep1 rep2 : BV (q - 2)) (u : Bool × Bool),
        bxor (betaRoundRobin q s1 rep1) (betaRoundRobin q s2 rep2) = jSpanVec q u ↔
          (rep1 = rep2 ∧ u = (xor s1.1 s2.1, xor s1.2 s2.2)))
  | 0,     hq => absurd hq (by decide)
  | 1,     hq => absurd hq (by decide)
  | 2,     _  => by
      refine ⟨?_, ?_, ?_⟩
      · intro ⟨s0, s1⟩ ()
        cases s0 <;> cases s1 <;> rfl
      · intro ⟨b0, b1, ()⟩
        cases b0 <;> cases b1 <;> rfl
      · intro ⟨a0, a1⟩ ⟨c0, c1⟩ () () ⟨u0, u1⟩
        cases a0 <;> cases a1 <;> cases c0 <;> cases c1 <;> cases u0 <;> cases u1 <;>
          (dsimp [betaRoundRobin, jSpanVec, msbVec, glOmegaAdj, bzero, bxor]
           constructor
           · intro h; cases h <;> exact ⟨rfl, rfl⟩
           · intro ⟨h1, h2⟩; cases h1 <;> cases h2 <;> rfl)
  | 3,     _  => by
      refine ⟨?_, ?_, ?_⟩
      · intro ⟨s0, s1⟩ ⟨r0, ()⟩
        cases s0 <;> cases s1 <;> cases r0 <;> rfl
      · intro ⟨b0, b1, b2, ()⟩
        cases b0 <;> cases b1 <;> cases b2 <;> rfl
      · intro ⟨a0, a1⟩ ⟨c0, c1⟩ ⟨r1, ()⟩ ⟨r2, ()⟩ ⟨u0, u1⟩
        cases a0 <;> cases a1 <;> cases c0 <;> cases c1 <;>
          cases r1 <;> cases r2 <;> cases u0 <;> cases u1 <;>
          (dsimp [betaRoundRobin, jSpanVec, msbVec, glOmegaAdj, bzero, bxor]
           constructor
           · intro h; cases h <;> exact ⟨rfl, rfl⟩
           · intro ⟨h1, h2⟩; cases h1 <;> cases h2 <;> rfl)
  | n + 4, _  => by
      obtain ⟨ih1, ih2, ih3⟩ := betaRoundRobin_bij_all_q (n + 2) (by omega)
      refine ⟨?_, ?_, ?_⟩
      · intro s ⟨r0, r1, trep⟩
        simp only [betaRoundRobin, betaRoundRobinInv]
        rw [ih1 s trep]
      · intro ⟨b0, b1, tail⟩
        simp only [betaRoundRobinInv, betaRoundRobin]
        rw [ih2 tail]
      · intro s1 s2 ⟨a1, b1, tr1⟩ ⟨a2, b2, tr2⟩ u
        have hj : jSpanVec (n + 4) u = (false, (false, jSpanVec (n + 2) u)) := by
          rcases u with ⟨u0, u1⟩
          cases u0 <;> cases u1 <;> rfl
        show (xor a1 a2, (xor b1 b2, bxor (betaRoundRobin (n + 2) s1 tr1) (betaRoundRobin (n + 2) s2 tr2))) =
             jSpanVec (n + 4) u ↔
             ((a1, (b1, tr1)) = (a2, (b2, tr2)) ∧ u = (xor s1.1 s2.1, xor s1.2 s2.2))
        rw [hj]
        constructor
        · intro h
          have ha : xor a1 a2 = false := congrArg Prod.fst h
          have htail := congrArg Prod.snd h
          have hb : xor b1 b2 = false := congrArg Prod.fst htail
          have htr : bxor (betaRoundRobin (n + 2) s1 tr1) (betaRoundRobin (n + 2) s2 tr2) =
                     jSpanVec (n + 2) u := congrArg Prod.snd htail
          have eq_a : a1 = a2 := by cases a1 <;> cases a2 <;> first | rfl | contradiction
          have eq_b : b1 = b2 := by cases b1 <;> cases b2 <;> first | rfl | contradiction
          obtain ⟨eq_tr, eq_u⟩ := (ih3 s1 s2 tr1 tr2 u).mp htr
          rw [eq_a, eq_b, eq_tr]
          exact ⟨rfl, eq_u⟩
        · intro ⟨hrep, hu⟩
          have eq_a : a1 = a2 := congrArg Prod.fst hrep
          have eq_b : b1 = b2 := congrArg Prod.fst (congrArg Prod.snd hrep)
          have eq_tr : tr1 = tr2 := congrArg Prod.snd (congrArg Prod.snd hrep)
          rw [eq_a, eq_b, (ih3 s1 s2 tr1 tr2 u).mpr ⟨eq_tr, hu⟩]
          cases a2 <;> cases b2 <;> rfl

/-- Symbolic all-q (q >= 2) row- and column-strip transversal optimality of every beta-fiber:
    fixing ANY beta in BV q and sweeping alpha over BV q hits each of the 2^q row-strip
    cosets and each of the 2^q column-strip cosets in a unique alpha. -/
theorem betaFiber_row_col_transversal_all_q {q : Nat} (hq : 2 ≤ q) (β w : BV q) (α : BV q) :
    (bxor α β = w ↔ α = bxor w β) ∧
    (bxor (glOmegaAdj α) β = w ↔ α = glOmegaAdjInv (bxor w β)) := by
  obtain ⟨hadj1, hadj2, _⟩ := glOmegaAdj_bij_all_q q hq
  constructor
  · constructor
    · intro h; rw [← h, bxor_cancel_right]
    · intro h; rw [h, bxor_cancel_right]
  · constructor
    · intro h
      have hg : glOmegaAdj α = bxor w β := by rw [← h, bxor_cancel_right]
      rw [← hg, hadj1 α]
    · intro h
      rw [h, hadj2 (bxor w β), bxor_cancel_right]

/-- Elements of the 4-element MSB-quadrant annihilator subgroup
    H_Q = < (e_q, e_q), (e_q, T_q^T(e_q)) > <= PV q. -/
def quadAnnihilator (q : Nat) (t : Bool × Bool) : PV q :=
  (if xor t.1 t.2 then msbVec q else bzero q, jSpanVec q t)

private theorem glOmega_xor_all_q :
    ∀ (n : Nat), 2 ≤ n → ∀ x y : BV n, bxor (glOmega x) (glOmega y) = glOmega (bxor x y)
  | 0, hn => absurd hn (by decide)
  | 1, hn => absurd hn (by decide)
  | 2, _ => by intro ⟨x0, x1, ()⟩ ⟨y0, y1, ()⟩; cases x0 <;> cases x1 <;> cases y0 <;> cases y1 <;> rfl
  | 3, _ => by
      intro ⟨x0, x1, x2, ()⟩ ⟨y0, y1, y2, ()⟩
      cases x0 <;> cases x1 <;> cases x2 <;> cases y0 <;> cases y1 <;> cases y2 <;> rfl
  | m + 4, _ => by
      have ih := glOmega_xor_all_q (m + 2) (by omega)
      intro ⟨x0, x1, tx⟩ ⟨y0, y1, ty⟩
      show (xor x1 y1, (xor (xor x0 x1) (xor y0 y1), bxor (glOmega tx) (glOmega ty))) =
           (xor x1 y1, (xor (xor x0 y0) (xor x1 y1), glOmega (bxor tx ty)))
      rw [ih tx ty]; cases x0 <;> cases x1 <;> cases y0 <;> cases y1 <;> rfl

/-- Exact orthogonality of H_Q to the MSB-quadrant tile subspace L_Q for all q >= 2. -/
theorem quadAnnihilator_orthog_all_q {q : Nat} (hq : 2 ≤ q)
    (a1 b1 a2 b2 : BV q)
    (hp : bdot (piGLq a1 b1).1 (msbVec q) = bdot (piGLq a2 b2).1 (msbVec q))
    (hr : bdot (piGLq a1 b1).2 (msbVec q) = bdot (piGLq a2 b2).2 (msbVec q))
    (t : Bool × Bool) :
    pdot (bxor a1 a2, bxor b1 b2) (quadAnnihilator q t) = false := by
  simp only [piGLq] at hp hr
  have hdp : bdot (bxor (bxor a1 a2) (bxor b1 b2)) (msbVec q) = false := by
    have hx : bxor (bxor a1 a2) (bxor b1 b2) = bxor (bxor a1 b1) (bxor a2 b2) := by
      rw [bxor_assoc, ← bxor_assoc a2 b1 b2, bxor_comm a2 b1, bxor_assoc, ← bxor_assoc]
    rw [hx, bdot_xor_left, hp]
    cases bdot (bxor a2 b2) (msbVec q) <;> rfl
  have hdr : bdot (bxor (bxor a1 a2) (bxor (glOmega b1) (glOmega b2))) (msbVec q) = false := by
    have hx : bxor (bxor a1 a2) (bxor (glOmega b1) (glOmega b2)) =
              bxor (bxor a1 (glOmega b1)) (bxor a2 (glOmega b2)) := by
      rw [bxor_assoc, ← bxor_assoc a2 (glOmega b1) (glOmega b2),
          bxor_comm a2 (glOmega b1), bxor_assoc, ← bxor_assoc]
    rw [hx, bdot_xor_left, hr]
    cases bdot (bxor a2 (glOmega b2)) (msbVec q) <;> rfl
  rw [glOmega_xor_all_q q hq b1 b2] at hdr
  rw [bdot_xor_left] at hdp hdr
  rw [bdot_glOmega_adj_all_q q hq (bxor b1 b2) (msbVec q)] at hdr
  rcases t with ⟨t0, t1⟩
  cases t0 <;> cases t1 <;>
    (dsimp [pdot, quadAnnihilator, jSpanVec]
     simp only [bdot_xor_right, bdot_zero_right]
     revert hdp hdr
     cases bdot (bxor a1 a2) (msbVec q) <;>
       cases bdot (bxor b1 b2) (msbVec q) <;>
       cases bdot (bxor b1 b2) (glOmegaAdj (msbVec q)) <;>
       decide)

/-- Symbolic all-q (q >= 2) MSB-quadrant coset transversal theorem for betaRoundRobin:
    on EVERY pass s in Bool x Bool (each of size 2^{q-2} * 2^q = 4^{q-1} slots),
    every H_Q-coset in PV q is hit by a UNIQUE pair (rep, alpha) in BV (q - 2) x BV q! -/
theorem betaPass_quadrant_transversal_all_q {q : Nat} (hq : 2 ≤ q)
    (s : Bool × Bool) (target : PV q)
    (rep : BV (q - 2)) (α : BV q) (t : Bool × Bool) :
    let inv := betaRoundRobinInv q target.2
    let uExp : Bool × Bool := (xor s.1 inv.1.1, xor s.2 inv.1.2)
    let αExp : BV q := bxor target.1 (if xor uExp.1 uExp.2 then msbVec q else bzero q)
    (pxor (α, betaRoundRobin q s rep) target = quadAnnihilator q t) ↔
      (rep = inv.2 ∧ α = αExp ∧ t = uExp) := by
  intro inv uExp αExp
  obtain ⟨_, hbij2, hbij3⟩ := betaRoundRobin_bij_all_q q hq
  have hβ0 : betaRoundRobin q inv.1 inv.2 = target.2 := hbij2 target.2
  constructor
  · intro h
    have h1 : bxor α target.1 = (if xor t.1 t.2 then msbVec q else bzero q) :=
      congrArg Prod.fst h
    have h2 : bxor (betaRoundRobin q s rep) target.2 = jSpanVec q t :=
      congrArg Prod.snd h
    rw [← hβ0] at h2
    obtain ⟨hrep, ht⟩ := (hbij3 s inv.1 rep inv.2 t).mp h2
    have hα : α = bxor target.1 (if xor t.1 t.2 then msbVec q else bzero q) := by
      have hx : bxor target.1 (bxor α target.1) =
                bxor target.1 (if xor t.1 t.2 then msbVec q else bzero q) :=
        congrArg (fun z => bxor target.1 z) h1
      rw [bxor_comm α target.1, bxor_cancel_left] at hx
      exact hx
    change t = uExp at ht
    rw [ht] at hα
    exact ⟨hrep, hα, ht⟩
  · intro ⟨hrep, hα, ht⟩
    rw [hrep, hα, ht]
    apply Prod.ext
    · change bxor (bxor target.1 (if xor uExp.1 uExp.2 then msbVec q else bzero q)) target.1 = _
      rw [bxor_comm target.1 _, bxor_cancel_right]
      rfl
    · change bxor (betaRoundRobin q s inv.2) target.2 = jSpanVec q uExp
      rw [← hβ0]
      exact (hbij3 s inv.1 inv.2 inv.2 uExp).mpr ⟨rfl, rfl⟩

end WCAtlas
