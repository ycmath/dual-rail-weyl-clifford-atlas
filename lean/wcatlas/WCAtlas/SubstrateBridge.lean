/-
  WCAtlas.SubstrateBridge — Positive substrate correspondence resolving the
  future-work question of Release #10 Section 9:
    1. Combinatorial projector lattice on R^2 realizing D4 = {UNK, TRU, FAL, CON}
       with matrix product = knowledge meet, I - P = De Morgan sigma, and
       X1-conjugation = monotone rail swap P.
    2. Walsh reflection R_u = I - 2 P_u mapping {UNK, CON} -> {+I, -I} and
       resolved face {FAL, TRU} -> {+Z1, -Z1} (detected by the carry rho),
       triviality of every multiplicative meet-homomorphism (D4, wedge_k) -> D8,
       exact chi_sigma-corrected Walsh equivariance R_{g.u} = (-1)^{y(g)} rho_WC(g) R_u rho_WC(g)^T,
       and H2 exchanging rail swap X1 and polarity reflection Z1.
    3. Projective Weyl-Clifford lift rho_WC : V4 -> D8 subset GL_2(Z) whose
       exact factor set is Release #10 Theorem 5.3's cocycle c_WC(g,h) = y(g)x(h),
       upgrading the 2-dimensional commutative linear span of V4 to complete
       4-dimensional MUB-flat reconstruction of Mat_2(Z).

  Core Lean 4 only (no mathlib, no sorry, no native_decide, no Classical.choice).
-/
import WCAtlas.CohomologyXY

namespace WCAtlas

/-! ### 1. Dual-rail carrier D4 (matching RFlip.Basic conventions) -/

abbrev L := Bool × Bool

def UNK : L := (false, false)
def TRU : L := (true,  false)
def FAL : L := (false, true)
def CON : L := (true,  true)

def meet   (u v : L) : L := (u.1 && v.1, u.2 && v.2)
def join   (u v : L) : L := (u.1 || v.1, u.2 || v.2)
def sigma  (u : L)   : L := (!u.1, !u.2)
def railP  (u : L)   : L := (u.2, u.1)
def sigmaP (u : L)   : L := (!u.2, !u.1)
def rho    (u : L)   : Bool := xor u.1 u.2

/-! ### 2. Exact 2x2 integer matrix ring Mat_2(Z) -/

structure Mat2 where
  a00 : Int
  a01 : Int
  a10 : Int
  a11 : Int
  deriving DecidableEq, Repr

theorem Mat2.ext {A B : Mat2}
    (h00 : A.a00 = B.a00) (h01 : A.a01 = B.a01)
    (h10 : A.a10 = B.a10) (h11 : A.a11 = B.a11) : A = B := by
  cases A
  cases B
  cases h00
  cases h01
  cases h10
  cases h11
  rfl

def mzero : Mat2 := ⟨0, 0, 0, 0⟩
def I2    : Mat2 := ⟨1, 0, 0, 1⟩
def X1    : Mat2 := ⟨0, 1, 1, 0⟩
def Z1    : Mat2 := ⟨1, 0, 0, -1⟩
def H2u   : Mat2 := ⟨1, 1, 1, -1⟩

def madd (A B : Mat2) : Mat2 :=
  ⟨A.a00 + B.a00, A.a01 + B.a01, A.a10 + B.a10, A.a11 + B.a11⟩

def mneg (A : Mat2) : Mat2 :=
  ⟨-A.a00, -A.a01, -A.a10, -A.a11⟩

def msub (A B : Mat2) : Mat2 :=
  ⟨A.a00 - B.a00, A.a01 - B.a01, A.a10 - B.a10, A.a11 - B.a11⟩

def mscale (s : Int) (A : Mat2) : Mat2 :=
  ⟨s * A.a00, s * A.a01, s * A.a10, s * A.a11⟩

def mtranspose (A : Mat2) : Mat2 :=
  ⟨A.a00, A.a10, A.a01, A.a11⟩

def mmul (A B : Mat2) : Mat2 :=
  ⟨A.a00 * B.a00 + A.a01 * B.a10,
   A.a00 * B.a01 + A.a01 * B.a11,
   A.a10 * B.a00 + A.a11 * B.a10,
   A.a10 * B.a01 + A.a11 * B.a11⟩

def mfrob (A B : Mat2) : Int :=
  A.a00 * B.a00 + A.a01 * B.a01 + A.a10 * B.a10 + A.a11 * B.a11

def pm1 (b : Bool) : Int := if b then -1 else 1

/-! ### 3. Combinatorial projector-lattice & Walsh-Pauli substrate dictionary -/

/-- Diagonal {0,1}-projector embedding of D4 into Mat_2(Z). -/
def projOf (u : L) : Mat2 :=
  ⟨if u.1 then 1 else 0, 0, 0, if u.2 then 1 else 0⟩

/-- Walsh reflection R_u = I_2 - 2 P_u in {+I_2, -I_2, +Z_1, -Z_1}. -/
def walshOf (u : L) : Mat2 := msub I2 (mscale 2 (projOf u))

theorem projOf_injective : ∀ u v : L, projOf u = projOf v → u = v := by
  decide

/-- Matrix multiplication on {projOf u} is identically the carrier meet wedge_k,
    inclusion-exclusion is join, I_2 - P_u is De Morgan sigma, and X_1-conjugation
    is monotone rail swap P. -/
theorem projector_substrate_dictionary :
    (∀ u : L, mmul (projOf u) (projOf u) = projOf u) ∧
    (∀ u v : L, mmul (projOf u) (projOf v) = projOf (meet u v)) ∧
    (∀ u v : L, msub (madd (projOf u) (projOf v)) (mmul (projOf u) (projOf v)) = projOf (join u v)) ∧
    (∀ u : L, msub I2 (projOf u) = projOf (sigma u)) ∧
    (∀ u : L, mmul X1 (mmul (projOf u) X1) = projOf (railP u)) := by
  decide

/-- Walsh phase dualization maps D4 bijectively onto {+I_2, -I_2, +Z_1, -Z_1},
    turns componentwise XOR into matrix multiplication, and identifies the
    resolved face R = {TRU, FAL} (rho = 1) with the projective Z-Pauli class
    [+-Z_1], while X_1-conjugation swaps +Z_1 <-> -Z_1 (FAL <-> TRU). -/
theorem walsh_pauli_dictionary :
    walshOf UNK = I2 ∧
    walshOf CON = mneg I2 ∧
    walshOf FAL = Z1 ∧
    walshOf TRU = mneg Z1 ∧
    (∀ u v : L, mmul (walshOf u) (walshOf v) = walshOf (xor u.1 v.1, xor u.2 v.2)) ∧
    (∀ u : L, (walshOf u = Z1 ∨ walshOf u = mneg Z1) ↔ rho u = true) ∧
    mmul X1 (mmul Z1 X1) = mneg Z1 := by
  decide

/-- Unscaled Hadamard H2u = [[1,1],[1,-1]] (strength-direction basis of Paper I)
    conjugates rail swap X1 into polarity reflection Z1 and vice versa. -/
theorem hadamard_strength_direction_duality :
    mmul H2u (mmul X1 H2u) = mscale 2 Z1 ∧
    mmul H2u (mmul Z1 H2u) = mscale 2 X1 ∧
    mmul (mtranspose H2u) H2u = mscale 2 I2 := by
  decide

/-! ### 4. Projective Weyl-Clifford lift D_8 and exact c_WC factor set -/

/-- Canonical section rho_WC : V_4 -> D_8 subset O(2) cap GL_2(Z):
    rho_WC(x, y) = X_1^x Z_1^y. -/
def rhoWC (g : G) : Mat2 :=
  match g with
  | (false, false) => I2
  | (true,  false) => X1
  | (false, true)  => Z1
  | (true,  true)  => mmul X1 Z1

/-- Elements of the 8-element dihedral Weyl-Clifford group D_8: (-1)^s rho_WC(g). -/
def d8Elem (s : Bool) (g : G) : Mat2 := mscale (pm1 s) (rhoWC g)

/-- Exact operator-level realization of Release #10 Theorem 5.3:
    rho_WC(g) * rho_WC(h) = (-1)^{c_WC(g, h)} rho_WC(gh) for all g, h in V_4,
    with cyclic-subgroup squares (+I_2, +I_2, -I_2) matching resSig(c_WC) = (0, 0, 1). -/
theorem rhoWC_exact_factor_set :
    (∀ g h : G, mmul (rhoWC g) (rhoWC h) = mscale (pm1 (cWC g h)) (rhoWC (gmul g h))) ∧
    mmul (rhoWC gP) (rhoWC gP) = I2 ∧
    mmul (rhoWC gS) (rhoWC gS) = I2 ∧
    mmul (rhoWC gSP) (rhoWC gSP) = mneg I2 := by
  decide

/-- Exact central-extension structure 1 -> {+-I_2} -> D_8 -> V_4 -> 1:
    the 8 matrices d8Elem(s, g) are pairwise distinct, multiply according to the
    2-cocycle c_WC, and have center strictly {+I_2, -I_2} (g = g1). -/
theorem d8_central_extension_structure :
    (∀ s1 s2 : Bool, ∀ g1' g2' : G,
      d8Elem s1 g1' = d8Elem s2 g2' → (s1 = s2 ∧ g1' = g2')) ∧
    (∀ s1 s2 : Bool, ∀ g1' g2' : G,
      mmul (d8Elem s1 g1') (d8Elem s2 g2') =
        d8Elem (xor s1 (xor s2 (cWC g1' g2'))) (gmul g1' g2')) ∧
    (∀ s : Bool, ∀ g : G,
      (∀ s' : Bool, ∀ h : G,
        mmul (d8Elem s g) (d8Elem s' h) = mmul (d8Elem s' h) (d8Elem s g)) ↔
      g = g1) := by
  decide

/-! ### 5. Commutative linear rank deficit vs. xy-twisted MUOFI completeness -/

/-- Centered linear V_4-action on R^2 sends P -> X_1 and sigma -> -I_2; every
    integer linear combination a*I_2 + b*X_1 has equal diagonal entries (a00 = a11)
    and symmetric off-diagonal entries (a01 = a10), so Z_1 and X_1*Z_1 lie
    strictly outside the commutative linear span. -/
theorem linear_v4_span_rank_deficient (a b : Int) :
    (madd (mscale a I2) (mscale b X1)).a00 = (madd (mscale a I2) (mscale b X1)).a11 ∧
    madd (mscale a I2) (mscale b X1) ≠ Z1 ∧
    madd (mscale a I2) (mscale b X1) ≠ mmul X1 Z1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [madd, mscale, I2, X1]
  · intro h
    have h00 := congrArg Mat2.a00 h
    have h11 := congrArg Mat2.a11 h
    simp [madd, mscale, I2, X1, Z1] at h00 h11
    omega
  · intro h
    have h01 := congrArg Mat2.a01 h
    have h10 := congrArg Mat2.a10 h
    simp [madd, mscale, mmul, I2, X1, Z1] at h01 h10
    omega

/-- Single-rail-pair unscaled MUOFI carrier basis Gamma_g = H_2u * rho_WC(g). -/
def gamma1 (g : G) : Mat2 := mmul H2u (rhoWC g)

/-- Exact Frobenius biorthogonality <Gamma_g, Gamma_h>_F = 4 * delta_{g,h} and
    MUB entrywise flatness (every entry of Gamma_g is +-1). -/
theorem gamma1_biorthog_and_flat :
    (∀ g h : G, mfrob (gamma1 g) (gamma1 h) = (if g = h then 4 else 0)) ∧
    (∀ g : G,
      (gamma1 g).a00 * (gamma1 g).a00 = 1 ∧
      (gamma1 g).a01 * (gamma1 g).a01 = 1 ∧
      (gamma1 g).a10 * (gamma1 g).a10 = 1 ∧
      (gamma1 g).a11 * (gamma1 g).a11 = 1) := by
  decide

/-- Symbolic 100%-DoF completeness on Mat_2(Z): every 2x2 integer matrix M is
    reconstructed without loss from its four Weyl-Clifford projections:
    sum_{g in V_4} <Gamma_g, M>_F * Gamma_g = 4 * M. -/
theorem gamma1_complete_on_mat2 (M : Mat2) :
    madd
      (madd (mscale (mfrob (gamma1 g1) M) (gamma1 g1))
            (mscale (mfrob (gamma1 gP) M) (gamma1 gP)))
      (madd (mscale (mfrob (gamma1 gS) M) (gamma1 gS))
            (mscale (mfrob (gamma1 gSP) M) (gamma1 gSP)))
      = mscale 4 M := by
  apply Mat2.ext <;>
    simp [gamma1, rhoWC, g1, gP, gS, gSP, H2u, I2, X1, Z1, mmul, mfrob, madd, mscale] <;>
    omega

/-! ### 6. chi_sigma-corrected Walsh equivariance & meet-monoid obstruction -/

/-- Natural V4 = <P, sigma> symmetry action on the dual-rail carrier D4:
    g = (x, y) acts by P^x sigma^y. -/
def actD4 (g : G) (u : L) : L :=
  match g with
  | (false, false) => u
  | (true,  false) => railP u
  | (false, true)  => sigma u
  | (true,  true)  => sigmaP u

/-- actD4 is a genuine left action of V4 on D4, with P preserving meet/join
    and sigma exchanging meet <-> join (De Morgan duality governed by y = chi_sigma). -/
theorem actD4_group_action :
    (∀ u : L, actD4 g1 u = u) ∧
    (∀ g h : G, ∀ u : L, actD4 g (actD4 h u) = actD4 (gmul g h) u) ∧
    (∀ g : G, ∀ u v : L,
      actD4 g (meet u v) =
        (if yChar g then join (actD4 g u) (actD4 g v) else meet (actD4 g u) (actD4 g v))) := by
  decide

/-- Every idempotent in the Pauli/dihedral group D8 = {+-rho_WC(g)} is +I_2; hence
    any multiplicative homomorphism from the idempotent meet semilattice (D4, wedge_k)
    into D8 collapses identically to +I_2 (ruling out naive faithful monoid bridges). -/
theorem d8_idempotent_unique_identity :
    ∀ s : Bool, ∀ g : G,
      mmul (d8Elem s g) (d8Elem s g) = d8Elem s g ↔ (s = false ∧ g = g1) := by
  decide

theorem meet_hom_to_d8_trivial (φ : L → Bool × G)
    (hhom : ∀ u v : L,
      mmul (d8Elem (φ u).1 (φ u).2) (d8Elem (φ v).1 (φ v).2) =
        d8Elem (φ (meet u v)).1 (φ (meet u v)).2)
    (u : L) : φ u = (false, g1) := by
  have hidem : meet u u = u := by
    rcases u with ⟨u1, u2⟩
    cases u1 <;> cases u2 <;> rfl
  have hsq := hhom u u
  rw [hidem] at hsq
  have h := (d8_idempotent_unique_identity (φ u).1 (φ u).2).mp hsq
  exact Prod.ext h.1 h.2

/-- Exact chi_sigma-corrected Walsh equivariance theorem (axiom-free):
    uniting the discrete V4 action on D4, the negation-pricing character y = chi_sigma,
    and the projective Weyl-Clifford lift rho_WC : V4 -> D8 (as well as every signed
    element +-rho_WC(g) in D8, since global signs cancel under conjugation):
      R_{g · u} = (-1)^{chi_sigma(g)} * rho_WC(g) * R_u * rho_WC(g)^T. -/
theorem signedEquivariance :
    (∀ g : G, ∀ u : L,
      walshOf (actD4 g u) =
        mscale (pm1 (yChar g)) (mmul (rhoWC g) (mmul (walshOf u) (mtranspose (rhoWC g))))) ∧
    (∀ s : Bool, ∀ g : G, ∀ u : L,
      walshOf (actD4 g u) =
        mscale (pm1 (yChar g)) (mmul (d8Elem s g) (mmul (walshOf u) (mtranspose (d8Elem s g))))) := by
  decide

end WCAtlas
