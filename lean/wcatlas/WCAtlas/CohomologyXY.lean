/-
  WCAtlas.CohomologyXY — Complete classification of H^2(V4; F2), separation of
  abelian Bockstein classes from non-abelian central extensions, and the
  symbolic all-m proof that the transient twisted-tower class d_m of
  Release #10 (Theorem 5.3) has connecting 2-cocycle identically equal to the
  Weyl-Clifford factor set c_WC(g, h) = y(g) x(h) ~ xy.

  Core Lean 4 only (no mathlib, no sorry, no native_decide, no Classical.choice).
-/

namespace WCAtlas

/-- Klein four-group V4 = {1, P, sigma, sigmaP}, encoded by (P-bit, sigma-bit):
    (false, false) = 1, (true, false) = P, (false, true) = sigma,
    (true, true) = sigmaP, with componentwise XOR multiplication. -/
abbrev G := Bool × Bool

def g1  : G := (false, false)
def gP  : G := (true,  false)
def gS  : G := (false, true)
def gSP : G := (true,  true)

def gmul (g h : G) : G := (xor g.1 h.1, xor g.2 h.2)

/-- Degree-1 coordinate characters x = chi_P, y = chi_sigma, and carry chi = x + y. -/
def xChar (g : G) : Bool := g.1
def yChar (g : G) : Bool := g.2
def chi   (g : G) : Bool := xor g.1 g.2

/-! Decidability of universal quantifiers over G and Bool. -/

instance decForallBool {p : Bool → Prop} [DecidablePred p] :
    Decidable (∀ b : Bool, p b) :=
  decidable_of_iff (p false ∧ p true)
    ⟨fun ⟨h0, h1⟩ b => by cases b <;> assumption,
     fun h => ⟨h false, h true⟩⟩

instance decForallG {p : G → Prop} [DecidablePred p] : Decidable (∀ g : G, p g) :=
  decidable_of_iff
      (p (false, false) ∧ p (false, true) ∧ p (true, false) ∧ p (true, true))
    ⟨fun ⟨h1, h2, h3, h4⟩ x =>
       match x with
       | (false, false) => h1
       | (false, true)  => h2
       | (true, false)  => h3
       | (true, true)   => h4,
     fun h => ⟨h _, h _, h _, h _⟩⟩

/-! ### 1. Bar complex over F2 (trivial action) and H^2(V4; F2) invariants -/

/-- A 1-cochain f : V4 -> F2 encoded by its four values (f1, fP, fS, fSP). -/
def eval1 (f1 fP fS fSP : Bool) (g : G) : Bool :=
  match g with
  | (false, false) => f1
  | (true,  false) => fP
  | (false, true)  => fS
  | (true,  true)  => fSP

/-- Inhomogeneous bar coboundary (delta^1 f)(g, h) = f(g) + f(h) + f(gh) over F2. -/
def coboundary2 (f1 fP fS fSP : Bool) (g h : G) : Bool :=
  let f := eval1 f1 fP fS fSP
  xor (f g) (xor (f h) (f (gmul g h)))

/-- 2-cocycle condition (delta^2 c)(g, h, k) = c(h,k) + c(gh,k) + c(g,hk) + c(g,h) = 0. -/
def isCocycle2 (c : G → G → Bool) : Bool :=
  decide (∀ g h k : G,
    xor (c h k) (xor (c (gmul g h) k) (xor (c g (gmul h k)) (c g h))) = false)

/-- Standard cup-product 2-cocycles representing x^2, xy, y^2, and the
    Weyl-Clifford factor set c_WC(g, h) = y(g) x(h). -/
def cupXX (g h : G) : Bool := xChar g && xChar h
def cupYY (g h : G) : Bool := yChar g && yChar h
def cupXY (g h : G) : Bool := xChar g && yChar h
def cWC   (g h : G) : Bool := yChar g && xChar h

/-- Linear combination a*x^2 + b*xy + d*y^2 in Z^2(V4; F2). -/
def h2Comb (a b d : Bool) (g h : G) : Bool :=
  xor (a && cupXX g h) (xor (b && cupXY g h) (d && cupYY g h))

/-- Native Bockstein of the carry chi = x + y: beta(chi) = x^2 + y^2. -/
def bocksteinChi (g h : G) : Bool := xor (cupXX g h) (cupYY g h)

/-- Gauge-invariant squaring functional sq_c(g) = c(g, g) + c(1, 1) and
    commutator functional comm_c(g, h) = c(g, h) + c(h, g). -/
def sqInv (c : G → G → Bool) (g : G) : Bool := xor (c g g) (c g1 g1)
def commInv (c : G → G → Bool) (g h : G) : Bool := xor (c g h) (c h g)

/-- Restriction signature (r_P, r_sigma, r_sigmaP) of a 2-cochain on the three
    cyclic subgroups of order 2. -/
def resSig (c : G → G → Bool) : Bool × Bool × Bool :=
  (sqInv c gP, sqInv c gS, sqInv c gSP)

theorem basis_are_2cocycles :
    isCocycle2 cupXX = true ∧ isCocycle2 cupYY = true ∧
    isCocycle2 cupXY = true ∧ isCocycle2 cWC = true := by
  decide

/-- Both sqInv and commInv vanish identically on all 16 unnormalized coboundaries
    delta^1 f, so both descend to genuine cohomology invariants on H^2(V4; F2). -/
theorem invariants_vanish_on_coboundaries :
    ∀ f1 fP fS fSP : Bool,
      (∀ g : G, sqInv (coboundary2 f1 fP fS fSP) g = false) ∧
      (∀ g h : G, commInv (coboundary2 f1 fP fS fSP) g h = false) := by
  decide

/-- Polarization law on Z^2(V4; F2): for every basis combination c = a x^2 + b xy + d y^2,
    sq_c(gh) = sq_c(g) + sq_c(h) + comm_c(g, h); in particular b = comm_c(P, sigma)
    equals r_P + r_sigma + r_sigmaP. -/
theorem h2_polarization_and_bijection :
    ∀ a b d : Bool,
      resSig (h2Comb a b d) = (a, d, xor a (xor b d)) ∧
      commInv (h2Comb a b d) gP gS = b := by
  decide

/-- Linear independence of {x^2, xy, y^2} modulo B^2(V4; F2): no nonzero
    combination a x^2 + b xy + d y^2 is cohomologous to zero over all 16 1-cochains. -/
theorem h2_basis_independent :
    ∀ a b d : Bool,
      (a = true ∨ b = true ∨ d = true) →
      ∀ f1 fP fS fSP : Bool,
        ¬ (∀ g h : G, h2Comb a b d g h = coboundary2 f1 fP fS fSP g h) := by
  decide

private theorem cocycle2_at {c : G → G → Bool} (hc : isCocycle2 c = true) (g h k : G) :
    xor (c h k) (xor (c (gmul g h) k) (xor (c g (gmul h k)) (c g h))) = false :=
  (of_decide_eq_true hc) g h k

private theorem cocycle2_unit_left {c : G → G → Bool} (hc : isCocycle2 c = true) (k : G) :
    c g1 k = c g1 g1 := by
  have h := cocycle2_at hc g1 g1 k
  have hg : gmul g1 g1 = g1 := rfl
  have hk : gmul g1 k = k := by cases k with | mk kx ky => cases kx <;> cases ky <;> rfl
  rw [hg, hk] at h
  revert h
  cases c g1 k <;> cases c g1 g1 <;> intro h <;> first | rfl | contradiction

private theorem cocycle2_unit_right {c : G → G → Bool} (hc : isCocycle2 c = true) (g : G) :
    c g g1 = c g1 g1 := by
  have h := cocycle2_at hc g g1 g1
  have hg : gmul g g1 = g := by cases g with | mk gx gy => cases gx <;> cases gy <;> rfl
  have h1 : gmul g1 g1 = g1 := rfl
  rw [hg, h1] at h
  revert h
  cases c g g1 <;> cases c g1 g1 <;> intro h <;> first | rfl | contradiction

/-- Universal 5-parameter cocycle structure theorem on Z^2(V4; F2) (without 2^16 enumeration):
    every 2-cocycle c on V4 is uniquely decomposed into the cohomology basis representative
    determined by resSig(c) plus the explicit 1-coboundary delta^1(c(1,1), 0, 0, c(sigma, P)). -/
theorem h2_complete_classification (c : G → G → Bool) (hc : isCocycle2 c = true) :
    let a := sqInv c gP
    let d := sqInv c gS
    let b := xor a (xor d (sqInv c gSP))
    let f1 := c g1 g1
    let fSP := c gS gP
    ∀ g h : G, c g h = xor (h2Comb a b d g h) (coboundary2 f1 false false fSP g h) := by
  intro a d b f1 fSP g h
  have u01 := cocycle2_unit_left hc gP
  have u02 := cocycle2_unit_left hc gS
  have u03 := cocycle2_unit_left hc gSP
  have u10 := cocycle2_unit_right hc gP
  have u20 := cocycle2_unit_right hc gS
  have u30 := cocycle2_unit_right hc gSP
  have ePSP := cocycle2_at hc gP gP gS
  have eSPP := cocycle2_at hc gS gP gP
  have eSSP := cocycle2_at hc gS gS gP
  have ePSS := cocycle2_at hc gP gS gS
  have eSPSP := cocycle2_at hc gP gS gSP
  change xor (c gP gS) (xor (c g1 gS) (xor (c gP gSP) (c gP gP))) = false at ePSP
  change xor (c gP gP) (xor (c gSP gP) (xor (c gS g1) (c gS gP))) = false at eSPP
  change xor (c gS gP) (xor (c g1 gP) (xor (c gS gSP) (c gS gS))) = false at eSSP
  change xor (c gS gS) (xor (c gSP gS) (xor (c gP g1) (c gP gS))) = false at ePSS
  change xor (c gS gSP) (xor (c gSP gSP) (xor (c gP gP) (c gP gS))) = false at eSPSP
  rw [u02] at ePSP
  rw [u20] at eSPP
  rw [u01] at eSSP
  rw [u10] at ePSS
  have hPSP : c gP gSP = xor (c gP gS) (xor (c g1 g1) (c gP gP)) := by
    revert ePSP
    cases c gP gSP <;> cases c gP gS <;> cases c g1 g1 <;> cases c gP gP <;>
      intro ePSP <;> first | rfl | contradiction
  have hSPP : c gSP gP = xor (c gS gP) (xor (c g1 g1) (c gP gP)) := by
    revert eSPP
    cases c gSP gP <;> cases c gS gP <;> cases c g1 g1 <;> cases c gP gP <;>
      intro eSPP <;> first | rfl | contradiction
  have hSSP : c gS gSP = xor (c gS gP) (xor (c g1 g1) (c gS gS)) := by
    revert eSSP
    cases c gS gSP <;> cases c gS gP <;> cases c g1 g1 <;> cases c gS gS <;>
      intro eSSP <;> first | rfl | contradiction
  have hSPS : c gSP gS = xor (c gP gS) (xor (c g1 g1) (c gS gS)) := by
    revert ePSS
    cases c gSP gS <;> cases c gP gS <;> cases c g1 g1 <;> cases c gS gS <;>
      intro ePSS <;> first | rfl | contradiction
  rw [hSSP] at eSPSP
  have hSPSP : c gSP gSP = xor (c g1 g1) (xor (c gP gP) (xor (c gS gS) (xor (c gP gS) (c gS gP)))) := by
    revert eSPSP
    cases c gSP gSP <;> cases c g1 g1 <;> cases c gP gP <;> cases c gS gS <;>
      cases c gP gS <;> cases c gS gP <;> intro eSPSP <;> first | rfl | contradiction
  have hcell : c g h = xor (h2Comb (sqInv c gP) (xor (sqInv c gP) (xor (sqInv c gS) (sqInv c gSP))) (sqInv c gS) g h)
                           (coboundary2 (c g1 g1) false false (c gS gP) g h) := by
    simp only [sqInv]
    rw [hSPSP]
    rcases g with ⟨gx, gy⟩
    rcases h with ⟨hx, hy⟩
    cases gx <;> cases gy <;> cases hx <;> cases hy
    · change c g1 g1 = _; cases c g1 g1 <;> cases c gP gP <;> cases c gS gS <;> cases c gP gS <;> cases c gS gP <;> rfl
    · change c g1 gS = _; rw [u02]; cases c g1 g1 <;> cases c gP gP <;> cases c gS gS <;> cases c gP gS <;> cases c gS gP <;> rfl
    · change c g1 gP = _; rw [u01]; cases c g1 g1 <;> cases c gP gP <;> cases c gS gS <;> cases c gP gS <;> cases c gS gP <;> rfl
    · change c g1 gSP = _; rw [u03]; cases c g1 g1 <;> cases c gP gP <;> cases c gS gS <;> cases c gP gS <;> cases c gS gP <;> rfl
    · change c gS g1 = _; rw [u20]; cases c g1 g1 <;> cases c gP gP <;> cases c gS gS <;> cases c gP gS <;> cases c gS gP <;> rfl
    · change c gS gS = _; cases c g1 g1 <;> cases c gP gP <;> cases c gS gS <;> cases c gP gS <;> cases c gS gP <;> rfl
    · change c gS gP = _; cases c g1 g1 <;> cases c gP gP <;> cases c gS gS <;> cases c gP gS <;> cases c gS gP <;> rfl
    · change c gS gSP = _; rw [hSSP]; cases c g1 g1 <;> cases c gP gP <;> cases c gS gS <;> cases c gP gS <;> cases c gS gP <;> rfl
    · change c gP g1 = _; rw [u10]; cases c g1 g1 <;> cases c gP gP <;> cases c gS gS <;> cases c gP gS <;> cases c gS gP <;> rfl
    · change c gP gS = _; cases c g1 g1 <;> cases c gP gP <;> cases c gS gS <;> cases c gP gS <;> cases c gS gP <;> rfl
    · change c gP gP = _; cases c g1 g1 <;> cases c gP gP <;> cases c gS gS <;> cases c gP gS <;> cases c gS gP <;> rfl
    · change c gP gSP = _; rw [hPSP]; cases c g1 g1 <;> cases c gP gP <;> cases c gS gS <;> cases c gP gS <;> cases c gS gP <;> rfl
    · change c gSP g1 = _; rw [u30]; cases c g1 g1 <;> cases c gP gP <;> cases c gS gS <;> cases c gP gS <;> cases c gS gP <;> rfl
    · change c gSP gS = _; rw [hSPS]; cases c g1 g1 <;> cases c gP gP <;> cases c gS gS <;> cases c gP gS <;> cases c gS gP <;> rfl
    · change c gSP gP = _; rw [hSPP]; cases c g1 g1 <;> cases c gP gP <;> cases c gS gS <;> cases c gP gS <;> cases c gS gP <;> rfl
    · change c gSP gSP = _; rw [hSPSP]; cases c g1 g1 <;> cases c gP gP <;> cases c gS gS <;> cases c gP gS <;> cases c gS gP <;> rfl
  exact hcell

/-- Universal polarization law on all 32 cocycles of Z^2(V4; F2):
    for every 2-cocycle c (normalized or unnormalized) and all g, h in V4,
    sq_c(gh) = sq_c(g) + sq_c(h) + comm_c(g, h). -/
theorem z2_universal_polarization (c : G → G → Bool) (hc : isCocycle2 c = true) (g h : G) :
    sqInv c (gmul g h) = xor (sqInv c g) (xor (sqInv c h) (commInv c g h)) := by
  have hdecomp := h2_complete_classification c hc
  let a := sqInv c gP
  let d := sqInv c gS
  let b := xor a (xor d (sqInv c gSP))
  let f1 := c g1 g1
  let fSP := c gS gP
  have hfun : ∀ x y : G, c x y = xor (h2Comb a b d x y) (coboundary2 f1 false false fSP x y) := hdecomp
  simp only [sqInv, commInv]
  rw [hfun (gmul g h) (gmul g h), hfun g1 g1, hfun g g, hfun h h, hfun g h, hfun h g]
  rcases g with ⟨gx, gy⟩
  rcases h with ⟨hx, hy⟩
  cases a <;> cases b <;> cases d <;> cases f1 <;> cases fSP <;>
    cases gx <;> cases gy <;> cases hx <;> cases hy <;> rfl

/-- Explicit coboundary equivalence c_WC = y ⌣ x ~ x ⌣ y: their difference is the
    coboundary of the quadratic 1-cochain f(g) = x(g) y(g) (supported on sigmaP). -/
theorem cWC_cohomologous_to_cupXY :
    ∀ g h : G, xor (cWC g h) (cupXY g h) = coboundary2 false false false true g h := by
  decide

/-- Support of c_WC on V4 x V4: nonzero on exactly the four pairs
    {(sigma, P), (sigma, sigmaP), (sigmaP, P), (sigmaP, sigmaP)}, matching
    Release #10 Theorem 5.3 verbatim. -/
theorem cWC_support_four_pairs :
    ∀ g h : G,
      cWC g h = true ↔
        ((g = gS ∨ g = gSP) ∧ (h = gP ∨ h = gSP)) := by
  decide

/-- Exact separation of the Weyl-Clifford class [c_WC] = xy from the native
    carry Bockstein beta(chi) = x^2 + y^2 and from the entire image of the
    abelian Bockstein beta : H^1(V4; F2) -> H^2(V4; F2) = <x^2, y^2>:
    resSig(c_WC) = (0, 0, 1) with comm(P, sigma) = 1 (non-abelian D8), whereas
    resSig(beta(chi)) = (1, 1, 0) and every abelian Bockstein a x^2 + d y^2 has
    comm(P, sigma) = 0. -/
theorem cWC_separated_from_abelian_bocksteins :
    resSig cWC = (false, false, true) ∧
    resSig bocksteinChi = (true, true, false) ∧
    commInv cWC gP gS = true ∧
    (∀ a d f1 fP fS fSP : Bool,
      ¬ (∀ g h : G,
          xor (cWC g h) (h2Comb a false d g h) = coboundary2 f1 fP fS fSP g h)) := by
  decide

/-- Group multiplication on the 8-element central extension E_c = F2 x_c V4. -/
def extMul (c : G → G → Bool) (u v : Bool × G) : Bool × G :=
  (xor u.1 (xor v.1 (c u.2 v.2)), gmul u.2 v.2)

/-- Number of order-4 elements in E_c (elements u with u^2 != e = (c(1,1), 1)). -/
def extOrder4Count (c : G → G → Bool) : Nat :=
  let elems : List (Bool × G) :=
    [(false, g1), (false, gP), (false, gS), (false, gSP),
     (true,  g1), (true,  gP), (true,  gS), (true,  gSP)]
  let e : Bool × G := (c g1 g1, g1)
  (elems.filter (fun u => extMul c u u != e)).length

def extIsAbelian (c : G → G → Bool) : Bool :=
  decide (∀ z1 z2 : Bool, ∀ g h : G,
    extMul c (z1, g) (z2, h) = extMul c (z2, h) (z1, g))

/-- Exact partition of the 8 cohomology classes of H^2(V4; F2) by group structure
    (Proposition 2.2(3) and Theorem 2.3(3)-(4)):
      - b = 0 (im(beta) = <x^2, y^2>): 4 abelian extensions — 1 C_2^3 (0 order-4 elements)
        and 3 C_4 x C_2 (4 order-4 elements each);
      - b = 1 (outside im(beta)): 4 non-abelian extensions — 3 dihedral D_8 (2 order-4
        elements each, including [xy] = [c_WC]) and 1 quaternion Q_8 (6 order-4 elements). -/
theorem central_ext_partition_8classes :
    extIsAbelian (h2Comb false false false) = true  ∧ extOrder4Count (h2Comb false false false) = 0 ∧
    extIsAbelian (h2Comb true  false false) = true  ∧ extOrder4Count (h2Comb true  false false) = 4 ∧
    extIsAbelian (h2Comb false false true)  = true  ∧ extOrder4Count (h2Comb false false true)  = 4 ∧
    extIsAbelian (h2Comb true  false true)  = true  ∧ extOrder4Count (h2Comb true  false true)  = 4 ∧
    extIsAbelian (h2Comb false true  false) = false ∧ extOrder4Count (h2Comb false true  false) = 2 ∧
    extIsAbelian (h2Comb true  true  false) = false ∧ extOrder4Count (h2Comb true  true  false) = 2 ∧
    extIsAbelian (h2Comb false true  true)  = false ∧ extOrder4Count (h2Comb false true  true)  = 2 ∧
    extIsAbelian (h2Comb true  true  true)  = false ∧ extOrder4Count (h2Comb true  true  true)  = 6 := by
  decide

/-! ### 2. Symbolic all-m proof of Release #10 Theorem 5.3 (connecting cocycle = c_WC)

    We work uniformly for all m >= 1 by writing p = 2^(m-1) > 0, so that the
    level-m modulus is 2*p = 2^m and the level-(m+1) modulus is 4*p = 2^(m+1).
    No finite cap on m is used anywhere below. -/

/-- Sign action g · a = (-1)^{chi(g)} a in Z/N, represented on Nat mod N. -/
def signAct (N : Nat) (g : G) (a : Nat) : Nat :=
  if chi g then (N - a % N) % N else a % N

/-- Twisted 1-coboundary (delta^0 c)(g) = g·c - c in Z/N. -/
def twistedCoboundary1 (N : Nat) (c : Nat) (g : G) : Nat :=
  (signAct N g c + N - c % N) % N

/-- Twisted 2-coboundary (delta^1 f)(g, h) = f(g) + g·f(h) - f(gh) in Z/N. -/
def twistedDelta2 (N : Nat) (f : G → Nat) (g h : G) : Nat :=
  (f g + signAct N g (f h) + N - f (gmul g h) % N) % N

/-- Canonical integer cochain lift of the persistent class e_m = [(1, 1)]:
    (0, 1, 1, 0) on (1, P, sigma, sigmaP). -/
def eRep (g : G) : Nat := if chi g then 1 else 0

/-- Canonical integer cochain lift of the transient class d_m = [(2^(m-1), 0)]
    with p = 2^(m-1): (0, p, 0, p) = p * x(g) on (1, P, sigma, sigmaP). -/
def dRep (p : Nat) (g : G) : Nat := if g.1 then p else 0

private theorem double_mod_even (p x : Nat) (_hp : 0 < p) (hx : x < 2 * p) :
    ((2 * x) % (2 * p)) % 2 = 0 := by
  by_cases hlt : x < p
  · have hm : (2 * x) % (2 * p) = 2 * x := Nat.mod_eq_of_lt (by omega)
    rw [hm]
    omega
  · have hdecomp : 2 * x = 2 * p + (2 * x - 2 * p) := by omega
    have hm : (2 * x - 2 * p) % (2 * p) = 2 * x - 2 * p := Nat.mod_eq_of_lt (by omega)
    rw [hdecomp, Nat.add_mod_left, hm]
    omega

private theorem e_cocycle_mod_2n (n : Nat) (hn : 2 ≤ n) (g h : G) :
    twistedDelta2 n eRep g h = 0 := by
  rcases g with ⟨gx, gy⟩
  rcases h with ⟨hx, hy⟩
  have h1 : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
  have hm1 : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
  have h0 : 0 % n = 0 := Nat.zero_mod n
  have ha : 1 + (n - 1) + n - 0 = n * 2 := by omega
  have hb : 1 + 0 + n - 1 = n := by omega
  have hc : 0 + 1 + n - 1 = n := by omega
  have hd : 0 + 0 + n - 0 = n := by omega
  cases gx <;> cases gy <;> cases hx <;> cases hy
  · change (0 + 0 % n + n - 0 % n) % n = 0
    rw [h0, hd, Nat.mod_self]
  · change (0 + 1 % n + n - 1 % n) % n = 0
    rw [h1, hc, Nat.mod_self]
  · change (0 + 1 % n + n - 1 % n) % n = 0
    rw [h1, hc, Nat.mod_self]
  · change (0 + 0 % n + n - 0 % n) % n = 0
    rw [h0, hd, Nat.mod_self]
  · change (1 + (n - 0 % n) % n + n - 1 % n) % n = 0
    rw [h0, Nat.sub_zero, Nat.mod_self, h1, hb, Nat.mod_self]
  · change (1 + (n - 1 % n) % n + n - 0 % n) % n = 0
    rw [h1, hm1, h0, ha, Nat.mul_mod_right]
  · change (1 + (n - 1 % n) % n + n - 0 % n) % n = 0
    rw [h1, hm1, h0, ha, Nat.mul_mod_right]
  · change (1 + (n - 0 % n) % n + n - 1 % n) % n = 0
    rw [h0, Nat.sub_zero, Nat.mod_self, h1, hb, Nat.mod_self]
  · change (1 + (n - 0 % n) % n + n - 1 % n) % n = 0
    rw [h0, Nat.sub_zero, Nat.mod_self, h1, hb, Nat.mod_self]
  · change (1 + (n - 1 % n) % n + n - 0 % n) % n = 0
    rw [h1, hm1, h0, ha, Nat.mul_mod_right]
  · change (1 + (n - 1 % n) % n + n - 0 % n) % n = 0
    rw [h1, hm1, h0, ha, Nat.mul_mod_right]
  · change (1 + (n - 0 % n) % n + n - 1 % n) % n = 0
    rw [h0, Nat.sub_zero, Nat.mod_self, h1, hb, Nat.mod_self]
  · change (0 + 0 % n + n - 0 % n) % n = 0
    rw [h0, hd, Nat.mod_self]
  · change (0 + 1 % n + n - 1 % n) % n = 0
    rw [h1, hc, Nat.mod_self]
  · change (0 + 1 % n + n - 1 % n) % n = 0
    rw [h1, hc, Nat.mod_self]
  · change (0 + 0 % n + n - 0 % n) % n = 0
    rw [h0, hd, Nat.mod_self]

/-- All-m persistent cocycle & zero-obstruction theorem (Release #10 Thms 5.1-5.3):
    for every p > 0, eRep is a twisted 1-cocycle mod 2p, is not a coboundary mod 2p,
    and its lifted twisted coboundary in Z/4p vanishes identically on all 16 pairs. -/
theorem e_persistent_zero_obstruction_all_m (p : Nat) (hp : 0 < p) :
    (∀ g h : G, twistedDelta2 (2 * p) eRep g h = 0) ∧
    (∀ c : Nat, twistedCoboundary1 (2 * p) c gP ≠ eRep gP % (2 * p)) ∧
    (∀ g h : G, twistedDelta2 (4 * p) eRep g h = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · exact e_cocycle_mod_2n (2 * p) (by omega)
  · intro c
    change ((2 * p - c % (2 * p)) % (2 * p) + 2 * p - c % (2 * p)) % (2 * p) ≠ 1 % (2 * p)
    rw [Nat.mod_eq_of_lt (by omega : 1 < 2 * p)]
    have hc : c % (2 * p) < 2 * p := Nat.mod_lt c (by omega)
    by_cases hcz : c % (2 * p) = 0
    · rw [hcz]
      simp only [Nat.sub_zero, Nat.mod_self, Nat.zero_add]
      omega
    · have hlt : 2 * p - c % (2 * p) < 2 * p := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have h2 : (2 * p - c % (2 * p) + 2 * p - c % (2 * p)) = 2 * (2 * p - c % (2 * p)) := by
        omega
      rw [h2]
      intro heq
      have hev := double_mod_even p (2 * p - c % (2 * p)) hp hlt
      rw [heq] at hev
      omega
  · exact e_cocycle_mod_2n (4 * p) (by omega)

/-- All-m transient cocycle theorem (Release #10 Thms 5.1-5.2):
    for every p > 0, dRep p is a twisted 1-cocycle mod 2p, is never a twisted
    1-coboundary mod 2p (since every coboundary agrees on P and sigma), and the
    level-(m+1) class dRep (2p) reduces to 0 mod 2p. -/
theorem d_transient_cocycle_all_m (p : Nat) (hp : 0 < p) :
    (∀ g h : G, twistedDelta2 (2 * p) (dRep p) g h = 0) ∧
    (∀ c : Nat,
      ¬ (twistedCoboundary1 (2 * p) c gP = dRep p gP % (2 * p) ∧
         twistedCoboundary1 (2 * p) c gS = dRep p gS % (2 * p))) ∧
    (∀ g : G, dRep (2 * p) g % (2 * p) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g h
    rcases g with ⟨gx, gy⟩
    rcases h with ⟨hx, hy⟩
    have hp_mod : p % (2 * p) = p := Nat.mod_eq_of_lt (by omega)
    have h0 : 0 % (2 * p) = 0 := Nat.zero_mod _
    have hsub : 2 * p - p = p := by omega
    have ha : p + p + 2 * p - 0 = (2 * p) * 2 := by omega
    have hb : p + 0 + 2 * p - p = 2 * p := by omega
    have hc : 0 + p + 2 * p - p = 2 * p := by omega
    have hd : 0 + 0 + 2 * p - 0 = 2 * p := by omega
    cases gx <;> cases gy <;> cases hx <;> cases hy
    · change (0 + 0 % (2 * p) + 2 * p - 0 % (2 * p)) % (2 * p) = 0
      rw [h0, hd, Nat.mod_self]
    · change (0 + 0 % (2 * p) + 2 * p - 0 % (2 * p)) % (2 * p) = 0
      rw [h0, hd, Nat.mod_self]
    · change (0 + p % (2 * p) + 2 * p - p % (2 * p)) % (2 * p) = 0
      rw [hp_mod, hc, Nat.mod_self]
    · change (0 + p % (2 * p) + 2 * p - p % (2 * p)) % (2 * p) = 0
      rw [hp_mod, hc, Nat.mod_self]
    · change (0 + (2 * p - 0 % (2 * p)) % (2 * p) + 2 * p - 0 % (2 * p)) % (2 * p) = 0
      rw [h0]
      simp only [Nat.sub_zero, Nat.mod_self, Nat.zero_add]
    · change (0 + (2 * p - 0 % (2 * p)) % (2 * p) + 2 * p - 0 % (2 * p)) % (2 * p) = 0
      rw [h0]
      simp only [Nat.sub_zero, Nat.mod_self, Nat.zero_add]
    · change (0 + (2 * p - p % (2 * p)) % (2 * p) + 2 * p - p % (2 * p)) % (2 * p) = 0
      rw [hp_mod, hsub, hp_mod, hc, Nat.mod_self]
    · change (0 + (2 * p - p % (2 * p)) % (2 * p) + 2 * p - p % (2 * p)) % (2 * p) = 0
      rw [hp_mod, hsub, hp_mod, hc, Nat.mod_self]
    · change (p + (2 * p - 0 % (2 * p)) % (2 * p) + 2 * p - p % (2 * p)) % (2 * p) = 0
      rw [h0, Nat.sub_zero, Nat.mod_self, hp_mod, hb, Nat.mod_self]
    · change (p + (2 * p - 0 % (2 * p)) % (2 * p) + 2 * p - p % (2 * p)) % (2 * p) = 0
      rw [h0, Nat.sub_zero, Nat.mod_self, hp_mod, hb, Nat.mod_self]
    · change (p + (2 * p - p % (2 * p)) % (2 * p) + 2 * p - 0 % (2 * p)) % (2 * p) = 0
      rw [hp_mod, hsub, hp_mod, h0, ha, Nat.mul_mod_right]
    · change (p + (2 * p - p % (2 * p)) % (2 * p) + 2 * p - 0 % (2 * p)) % (2 * p) = 0
      rw [hp_mod, hsub, hp_mod, h0, ha, Nat.mul_mod_right]
    · change (p + 0 % (2 * p) + 2 * p - p % (2 * p)) % (2 * p) = 0
      rw [h0, hp_mod, hb, Nat.mod_self]
    · change (p + 0 % (2 * p) + 2 * p - p % (2 * p)) % (2 * p) = 0
      rw [h0, hp_mod, hb, Nat.mod_self]
    · change (p + p % (2 * p) + 2 * p - 0 % (2 * p)) % (2 * p) = 0
      rw [hp_mod, h0, ha, Nat.mul_mod_right]
    · change (p + p % (2 * p) + 2 * p - 0 % (2 * p)) % (2 * p) = 0
      rw [hp_mod, h0, ha, Nat.mul_mod_right]
  · intro c ⟨hP, hS⟩
    have heq : twistedCoboundary1 (2 * p) c gP = twistedCoboundary1 (2 * p) c gS := rfl
    rw [hP, hS] at heq
    change p % (2 * p) = 0 % (2 * p) at heq
    rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at heq
    omega
  · intro g
    rcases g with ⟨gx, gy⟩
    cases gx
    · exact Nat.zero_mod _
    · exact Nat.mod_self _

/-- Linear independence of e_m and d_m in H^1(V4; A_m) for all m >= 1 (including m = 1):
    the sum eRep + dRep p is never a twisted 1-coboundary mod 2p, so {0, e_m, d_m, e_m + d_m}
    are four pairwise distinct cohomology classes at every rung m >= 1. -/
theorem e_and_d_independent_all_m (p : Nat) (hp : 0 < p) (c : Nat) :
    ¬ (twistedCoboundary1 (2 * p) c gP = (eRep gP + dRep p gP) % (2 * p) ∧
       twistedCoboundary1 (2 * p) c gS = (eRep gS + dRep p gS) % (2 * p)) := by
  intro ⟨hP, hS⟩
  have heq : twistedCoboundary1 (2 * p) c gP = twistedCoboundary1 (2 * p) c gS := rfl
  rw [hP, hS] at heq
  change (1 + p) % (2 * p) = (1 + 0) % (2 * p) at heq
  have hlt2 : 1 < 2 * p := by omega
  rw [Nat.add_zero, Nat.mod_eq_of_lt hlt2] at heq
  by_cases hp1 : p = 1
  · subst hp1
    contradiction
  · have hlt1 : 1 + p < 2 * p := by omega
    rw [Nat.mod_eq_of_lt hlt1] at heq
    omega

/-- All-m exact connecting-cocycle identity (Release #10 Thm 5.3 + exact pointwise
    identification with the Weyl-Clifford factor set):
    for every p = 2^(m-1) > 0 and all g, h in V4, the lifted twisted coboundary of
    d_m in Z/4p equals (2p) * c_WC(g, h) identically in Nat. Consequently it lies
    in the kernel 2p * Z/4p ~= F2 and divides cleanly by 2p to give c_WC(g, h) = y(g)x(h). -/
theorem connecting_d_eq_cWC_all_m (p : Nat) (hp : 0 < p) (g h : G) :
    twistedDelta2 (4 * p) (dRep p) g h = (2 * p) * (if cWC g h then 1 else 0) := by
  rcases g with ⟨gx, gy⟩
  rcases h with ⟨hx, hy⟩
  have hp_mod : p % (4 * p) = p := Nat.mod_eq_of_lt (by omega)
  have h0 : 0 % (4 * p) = 0 := Nat.zero_mod _
  have hsub : 4 * p - p = 3 * p := by omega
  have h3p_mod : (3 * p) % (4 * p) = 3 * p := Nat.mod_eq_of_lt (by omega)
  have h2p_mod : (2 * p) % (4 * p) = 2 * p := Nat.mod_eq_of_lt (by omega)
  have ha0 : 0 + 0 + 4 * p - 0 = 4 * p := by omega
  have hb0 : 0 + p + 4 * p - p = 4 * p := by omega
  have hc0 : p + 0 + 4 * p - p = 4 * p := by omega
  have hd0 : p + 3 * p + 4 * p - 0 = (4 * p) * 2 := by omega
  have he1 : 0 + 3 * p + 4 * p - p = 4 * p + 2 * p := by omega
  have hf1 : p + p + 4 * p - 0 = 4 * p + 2 * p := by omega
  cases gx <;> cases gy <;> cases hx <;> cases hy
  · change (0 + 0 % (4 * p) + 4 * p - 0 % (4 * p)) % (4 * p) = (2 * p) * 0
    rw [h0, ha0, Nat.mod_self, Nat.mul_zero]
  · change (0 + 0 % (4 * p) + 4 * p - 0 % (4 * p)) % (4 * p) = (2 * p) * 0
    rw [h0, ha0, Nat.mod_self, Nat.mul_zero]
  · change (0 + p % (4 * p) + 4 * p - p % (4 * p)) % (4 * p) = (2 * p) * 0
    rw [hp_mod, hb0, Nat.mod_self, Nat.mul_zero]
  · change (0 + p % (4 * p) + 4 * p - p % (4 * p)) % (4 * p) = (2 * p) * 0
    rw [hp_mod, hb0, Nat.mod_self, Nat.mul_zero]
  · change (0 + (4 * p - 0 % (4 * p)) % (4 * p) + 4 * p - 0 % (4 * p)) % (4 * p) = (2 * p) * 0
    rw [h0]
    simp only [Nat.sub_zero, Nat.mod_self, Nat.zero_add, Nat.mul_zero]
  · change (0 + (4 * p - 0 % (4 * p)) % (4 * p) + 4 * p - 0 % (4 * p)) % (4 * p) = (2 * p) * 0
    rw [h0]
    simp only [Nat.sub_zero, Nat.mod_self, Nat.zero_add, Nat.mul_zero]
  · change (0 + (4 * p - p % (4 * p)) % (4 * p) + 4 * p - p % (4 * p)) % (4 * p) = (2 * p) * 1
    rw [hp_mod, hsub, h3p_mod, he1, Nat.add_mod_left, h2p_mod, Nat.mul_one]
  · change (0 + (4 * p - p % (4 * p)) % (4 * p) + 4 * p - p % (4 * p)) % (4 * p) = (2 * p) * 1
    rw [hp_mod, hsub, h3p_mod, he1, Nat.add_mod_left, h2p_mod, Nat.mul_one]
  · change (p + (4 * p - 0 % (4 * p)) % (4 * p) + 4 * p - p % (4 * p)) % (4 * p) = (2 * p) * 0
    rw [h0, Nat.sub_zero, Nat.mod_self, hp_mod, hc0, Nat.mod_self, Nat.mul_zero]
  · change (p + (4 * p - 0 % (4 * p)) % (4 * p) + 4 * p - p % (4 * p)) % (4 * p) = (2 * p) * 0
    rw [h0, Nat.sub_zero, Nat.mod_self, hp_mod, hc0, Nat.mod_self, Nat.mul_zero]
  · change (p + (4 * p - p % (4 * p)) % (4 * p) + 4 * p - 0 % (4 * p)) % (4 * p) = (2 * p) * 0
    rw [hp_mod, hsub, h3p_mod, h0, hd0, Nat.mul_mod_right, Nat.mul_zero]
  · change (p + (4 * p - p % (4 * p)) % (4 * p) + 4 * p - 0 % (4 * p)) % (4 * p) = (2 * p) * 0
    rw [hp_mod, hsub, h3p_mod, h0, hd0, Nat.mul_mod_right, Nat.mul_zero]
  · change (p + 0 % (4 * p) + 4 * p - p % (4 * p)) % (4 * p) = (2 * p) * 0
    rw [h0, hp_mod, hc0, Nat.mod_self, Nat.mul_zero]
  · change (p + 0 % (4 * p) + 4 * p - p % (4 * p)) % (4 * p) = (2 * p) * 0
    rw [h0, hp_mod, hc0, Nat.mod_self, Nat.mul_zero]
  · change (p + p % (4 * p) + 4 * p - 0 % (4 * p)) % (4 * p) = (2 * p) * 1
    rw [hp_mod, h0, hf1, Nat.add_mod_left, h2p_mod, Nat.mul_one]
  · change (p + p % (4 * p) + 4 * p - 0 % (4 * p)) % (4 * p) = (2 * p) * 1
    rw [hp_mod, h0, hf1, Nat.add_mod_left, h2p_mod, Nat.mul_one]

/-- Corollary: dividing the lifted coboundary by 2^m = 2p yields c_WC(g, h)
    pointwise for all m >= 1. -/
theorem connecting_d_div_all_m (p : Nat) (hp : 0 < p) (g h : G) :
    twistedDelta2 (4 * p) (dRep p) g h % (2 * p) = 0 ∧
    twistedDelta2 (4 * p) (dRep p) g h / (2 * p) = (if cWC g h then 1 else 0) := by
  rw [connecting_d_eq_cWC_all_m p hp g h]
  constructor
  · exact Nat.mul_mod_right (2 * p) _
  · exact Nat.mul_div_right _ (by omega)

private theorem twistedCoboundary1_even_pair (p k : Nat) (hp : 0 < p) (hk : k < p) :
    let c := if k = 0 then 0 else p - k
    twistedCoboundary1 (2 * p) c g1 = 0 ∧
    twistedCoboundary1 (2 * p) c gP = 2 * k ∧
    twistedCoboundary1 (2 * p) c gS = 2 * k ∧
    twistedCoboundary1 (2 * p) c gSP = 0 := by
  intro c
  by_cases hk0 : k = 0
  · have hc0 : c = 0 := by simp [c, hk0]
    rw [hc0, hk0]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [twistedCoboundary1, signAct, chi, g1, gP, gS, gSP]
  · have hc : c = p - k := by simp [c, hk0]
    have hclt : c < 2 * p := by omega
    have hsublt : 2 * p - c < 2 * p := by omega
    have hcmod : c % (2 * p) = c := Nat.mod_eq_of_lt hclt
    have hsubmod : (2 * p - c) % (2 * p) = 2 * p - c := Nat.mod_eq_of_lt hsublt
    have hsum0 : c + 2 * p - c = 2 * p := by omega
    have hsum2k : 2 * p - c + 2 * p - c = 2 * p + 2 * k := by omega
    have h2kmod : (2 * k) % (2 * p) = 2 * k := Nat.mod_eq_of_lt (by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (c % (2 * p) + 2 * p - c % (2 * p)) % (2 * p) = 0
      rw [hcmod, hsum0, Nat.mod_self]
    · change ((2 * p - c % (2 * p)) % (2 * p) + 2 * p - c % (2 * p)) % (2 * p) = 2 * k
      rw [hcmod, hsubmod, hsum2k, Nat.add_mod_left, h2kmod]
    · change ((2 * p - c % (2 * p)) % (2 * p) + 2 * p - c % (2 * p)) % (2 * p) = 2 * k
      rw [hcmod, hsubmod, hsum2k, Nat.add_mod_left, h2kmod]
    · change (c % (2 * p) + 2 * p - c % (2 * p)) % (2 * p) = 0
      rw [hcmod, hsum0, Nat.mod_self]

private theorem mod_eq_zero_of_lt_three (n x : Nat) (_hn : 0 < n) (hx : x < 3 * n) :
    x % n = 0 → (x = 0 ∨ x = n ∨ x = 2 * n) := by
  intro hm
  by_cases h1 : x < n
  · left
    rw [Nat.mod_eq_of_lt h1] at hm
    exact hm
  · by_cases h2 : x < 2 * n
    · right; left
      have hd : x = n + (x - n) := by omega
      rw [hd, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : x - n < n)] at hm
      omega
    · right; right
      have hd : x = n * 2 + (x - 2 * n) := by omega
      rw [hd, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega : x - 2 * n < n)] at hm
      omega

/-- Symbolic all-m completeness of H^1(V4; Z/2^m_chi) = <e_m, d_m> ~= C_2 (+) C_2
    (upgrading Release #10 Theorem 5.1 from m <= 4 enumeration to all m >= 1):
    every normalized twisted 1-cocycle f : V4 -> {0, ..., 2p - 1} decomposes uniquely
    into (ce * e_m + cd * d_m + delta^0(c)) mod 2p with explicit closed-form coordinates
    ce = (f(sigma) % 2 == 1), cd = (f(sigmaP) == p), and c = (p - f(sigma)/2) mod p. -/
theorem twisted_h1_complete_all_m (p : Nat) (hp : 0 < p) (f : G → Nat)
    (hf1 : f g1 = 0)
    (hbound : ∀ g : G, f g < 2 * p)
    (hcoc : ∀ g h : G, twistedDelta2 (2 * p) f g h = 0) :
    let ce : Bool := decide (f gS % 2 = 1)
    let cd : Bool := decide (f gSP = p)
    let k  : Nat  := f gS / 2
    let c  : Nat  := if k = 0 then 0 else p - k
    ∀ g : G,
      f g = ((if ce then eRep g else 0) +
             (if cd then dRep p g else 0) +
             twistedCoboundary1 (2 * p) c g) % (2 * p) := by
  intro ce cd k c
  have hbP  := hbound gP
  have hbS  := hbound gS
  have hbSP := hbound gSP
  have hPS  := hcoc gP gS
  have hSP  := hcoc gS gP
  change (f gP + (2 * p - f gS % (2 * p)) % (2 * p) + 2 * p - f gSP % (2 * p)) % (2 * p) = 0 at hPS
  change (f gS + (2 * p - f gP % (2 * p)) % (2 * p) + 2 * p - f gSP % (2 * p)) % (2 * p) = 0 at hSP
  rw [Nat.mod_eq_of_lt hbS, Nat.mod_eq_of_lt hbSP] at hPS
  rw [Nat.mod_eq_of_lt hbP, Nat.mod_eq_of_lt hbSP] at hSP
  have hrel : (f gSP = 0 ∧ f gP = f gS) ∨ (f gSP = p ∧ f gP = (f gS + p) % (2 * p)) := by
    by_cases hzS : f gS = 0
    · rw [hzS, Nat.sub_zero, Nat.mod_self] at hPS
      by_cases hzP : f gP = 0
      · rw [hzP] at hPS
        have htri := mod_eq_zero_of_lt_three (2 * p) (0 + 0 + 2 * p - f gSP) (by omega) (by omega) hPS
        left
        rcases htri with h0 | h1 | h2
        · constructor <;> omega
        · constructor <;> omega
        · constructor <;> omega
      · rw [Nat.mod_eq_of_lt (by omega : 2 * p - f gP < 2 * p)] at hSP
        rw [hzS] at hSP
        have htri1 := mod_eq_zero_of_lt_three (2 * p) (f gP + 0 + 2 * p - f gSP) (by omega) (by omega) hPS
        have htri2 := mod_eq_zero_of_lt_three (2 * p) (0 + (2 * p - f gP) + 2 * p - f gSP) (by omega) (by omega) hSP
        have hsp1 : f gSP = p := by
          rcases htri1 with a1 | a2 | a3 <;> rcases htri2 with b1 | b2 | b3 <;> omega
        have hsp2 : f gP = p := by
          rcases htri1 with a1 | a2 | a3 <;> rcases htri2 with b1 | b2 | b3 <;> omega
        right
        refine ⟨hsp1, ?_⟩
        rw [hzS, Nat.zero_add, Nat.mod_eq_of_lt (by omega : p < 2 * p)]
        exact hsp2
    · rw [Nat.mod_eq_of_lt (by omega : 2 * p - f gS < 2 * p)] at hPS
      by_cases hzP : f gP = 0
      · rw [hzP, Nat.sub_zero, Nat.mod_self] at hSP
        rw [hzP] at hPS
        have htri1 := mod_eq_zero_of_lt_three (2 * p) (0 + (2 * p - f gS) + 2 * p - f gSP) (by omega) (by omega) hPS
        have htri2 := mod_eq_zero_of_lt_three (2 * p) (f gS + 0 + 2 * p - f gSP) (by omega) (by omega) hSP
        have hsp1 : f gSP = p := by
          rcases htri1 with a1 | a2 | a3 <;> rcases htri2 with b1 | b2 | b3 <;> omega
        have hsp2 : f gS = p := by
          rcases htri1 with a1 | a2 | a3 <;> rcases htri2 with b1 | b2 | b3 <;> omega
        right
        refine ⟨hsp1, ?_⟩
        rw [hzP, hsp2]
        have hpp : p + p = 2 * p := by omega
        rw [hpp, Nat.mod_self]
      · rw [Nat.mod_eq_of_lt (by omega : 2 * p - f gP < 2 * p)] at hSP
        have htri1 := mod_eq_zero_of_lt_three (2 * p) (f gP + (2 * p - f gS) + 2 * p - f gSP) (by omega) (by omega) hPS
        have htri2 := mod_eq_zero_of_lt_three (2 * p) (f gS + (2 * p - f gP) + 2 * p - f gSP) (by omega) (by omega) hSP
        by_cases heq : f gP = f gS
        · left
          refine ⟨?_, heq⟩
          rcases htri1 with a1 | a2 | a3 <;> omega
        · right
          have hsp1 : f gSP = p := by
            rcases htri1 with a1 | a2 | a3 <;> rcases htri2 with b1 | b2 | b3 <;> omega
          refine ⟨hsp1, ?_⟩
          by_cases hlt : f gS < p
          · have hsp2 : f gP = f gS + p := by
              rcases htri1 with a1 | a2 | a3 <;> rcases htri2 with b1 | b2 | b3 <;> omega
            rw [Nat.mod_eq_of_lt (by omega : f gS + p < 2 * p)]
            exact hsp2
          · have hsp2 : f gP + p = f gS := by
              rcases htri1 with a1 | a2 | a3 <;> rcases htri2 with b1 | b2 | b3 <;> omega
            have hdecomp : f gS + p = 2 * p + (f gS - p) := by omega
            rw [hdecomp, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : f gS - p < 2 * p)]
            omega
  have hklt : k < p := by dsimp [k]; omega
  obtain ⟨hc1, hcP, hcS, hcSP⟩ := twistedCoboundary1_even_pair p k hp hklt
  have hS_split : f gS = (if ce then 1 else 0) + 2 * k := by
    dsimp [ce, k]
    by_cases hodd : f gS % 2 = 1
    · simp [hodd]
      omega
    · simp [hodd]
      omega
  intro g
  rcases g with ⟨gx, gy⟩
  cases gx <;> cases gy
  · change f g1 = _
    rw [hf1]
    change 0 = ((if ce then 0 else 0) + (if cd then 0 else 0) + twistedCoboundary1 (2 * p) c g1) % (2 * p)
    rw [hc1]
    simp
  · change f gS = _
    change f gS = ((if ce then 1 else 0) + (if cd then 0 else 0) + twistedCoboundary1 (2 * p) c gS) % (2 * p)
    rw [hcS]
    have h0 : (if cd then 0 else 0) = 0 := by cases cd <;> rfl
    rw [h0, Nat.add_zero, ← hS_split, Nat.mod_eq_of_lt hbS]
  · change f gP = _
    change f gP = ((if ce then 1 else 0) + (if cd then p else 0) + twistedCoboundary1 (2 * p) c gP) % (2 * p)
    rw [hcP]
    rcases hrel with ⟨hsp0, hPS_eq⟩ | ⟨hspp, hPS_eq⟩
    · have hcd0 : (if cd then p else 0) = 0 := by
        dsimp [cd]
        have hne : f gSP ≠ p := by omega
        simp [hne]
      rw [hcd0, Nat.add_zero, ← hS_split, hPS_eq, Nat.mod_eq_of_lt hbS]
    · have hcd1 : (if cd then p else 0) = p := by
        dsimp [cd]
        simp [hspp]
      rw [hcd1, hPS_eq]
      have hcomm : (if ce then 1 else 0) + p + 2 * k = f gS + p := by omega
      rw [hcomm]
  · change f gSP = _
    change f gSP = ((if ce then 0 else 0) + (if cd then p else 0) + twistedCoboundary1 (2 * p) c gSP) % (2 * p)
    rw [hcSP]
    have h0 : (if ce then 0 else 0) = 0 := by cases ce <;> rfl
    rw [h0, Nat.zero_add, Nat.add_zero]
    rcases hrel with ⟨hsp0, _⟩ | ⟨hspp, _⟩
    · have hcd0 : (if cd then p else 0) = 0 := by
        dsimp [cd]
        have hne : f gSP ≠ p := by omega
        simp [hne]
      rw [hcd0, Nat.zero_mod, hsp0]
    · have hcd1 : (if cd then p else 0) = p := by
        dsimp [cd]
        simp [hspp]
      rw [hcd1, Nat.mod_eq_of_lt (by omega : p < 2 * p), hspp]

/-- Exact exponent-2 relations in H^1(V4; Z/2^m_chi) for all m >= 1 (p = 2^(m-1) > 0):
    twice the persistent representative eRep equals the explicit twisted 1-coboundary
    delta^0(p - 1) mod 2p, and twice the transient representative dRep p vanishes mod 2p. -/
theorem e_and_d_order_two_all_m (p : Nat) (hp : 0 < p) (g : G) :
    (2 * eRep g) % (2 * p) = twistedCoboundary1 (2 * p) (p - 1) g ∧
    (2 * dRep p g) % (2 * p) = 0 := by
  constructor
  · by_cases hp1 : p = 1
    · subst hp1
      rcases g with ⟨gx, gy⟩
      cases gx <;> cases gy <;> decide
    · have hklt : 1 < p := by omega
      obtain ⟨hc1, hcP, hcS, hcSP⟩ := twistedCoboundary1_even_pair p 1 hp hklt
      change twistedCoboundary1 (2 * p) (p - 1) g1 = 0 at hc1
      change twistedCoboundary1 (2 * p) (p - 1) gP = 2 * 1 at hcP
      change twistedCoboundary1 (2 * p) (p - 1) gS = 2 * 1 at hcS
      change twistedCoboundary1 (2 * p) (p - 1) gSP = 0 at hcSP
      have h2mod : 2 % (2 * p) = 2 := Nat.mod_eq_of_lt (by omega)
      rcases g with ⟨gx, gy⟩
      cases gx <;> cases gy
      · change (2 * 0) % (2 * p) = twistedCoboundary1 (2 * p) (p - 1) g1
        rw [hc1]; simp
      · change (2 * 1) % (2 * p) = twistedCoboundary1 (2 * p) (p - 1) gS
        rw [hcS, Nat.mul_one, h2mod]
      · change (2 * 1) % (2 * p) = twistedCoboundary1 (2 * p) (p - 1) gP
        rw [hcP, Nat.mul_one, h2mod]
      · change (2 * 0) % (2 * p) = twistedCoboundary1 (2 * p) (p - 1) gSP
        rw [hcSP]; simp
  · rcases g with ⟨gx, gy⟩
    cases gx
    · change (2 * 0) % (2 * p) = 0
      simp
    · change (2 * p) % (2 * p) = 0
      exact Nat.mod_self _

private theorem coboundary1_on_S_and_SP (p c : Nat) (hp : 0 < p) (hc : c < p) :
    twistedCoboundary1 (2 * p) c gSP = 0 ∧
    twistedCoboundary1 (2 * p) c gS = (if c = 0 then 0 else 2 * (p - c)) := by
  by_cases hc0 : c = 0
  · subst hc0
    constructor <;> simp [twistedCoboundary1, signAct, chi, gS, gSP]
  · have hklt : p - c < p := by omega
    have hkne : p - c ≠ 0 := by omega
    obtain ⟨_, _, hS, hSP⟩ := twistedCoboundary1_even_pair p (p - c) hp hklt
    change twistedCoboundary1 (2 * p) (if p - c = 0 then 0 else p - (p - c)) gS = 2 * (p - c) at hS
    change twistedCoboundary1 (2 * p) (if p - c = 0 then 0 else p - (p - c)) gSP = 0 at hSP
    simp only [hkne, ite_false] at hS hSP
    have hpc : p - (p - c) = c := by omega
    rw [hpc] at hS hSP
    simp only [hc0, ite_false]
    exact ⟨hSP, hS⟩

/-- Symbolic all-m coordinate uniqueness of the twisted H^1 decomposition:
    for all p > 0, if two decompositions (ce1, cd1, c1) and (ce2, cd2, c2) with
    c1, c2 < p agree mod 2p across V4, then ce1 = ce2, cd1 = cd2, and c1 = c2
    (establishing Z^1_norm(V4; Z/2p_chi) ~= C_2 x C_2 x Z/p and H^1 ~= C_2 x C_2). -/
theorem twisted_h1_coordinates_unique_all_m (p : Nat) (hp : 0 < p)
    (ce1 ce2 cd1 cd2 : Bool) (c1 c2 : Nat) (hc1 : c1 < p) (hc2 : c2 < p)
    (heq : ∀ g : G,
      ((if ce1 then eRep g else 0) + (if cd1 then dRep p g else 0) +
        twistedCoboundary1 (2 * p) c1 g) % (2 * p) =
      ((if ce2 then eRep g else 0) + (if cd2 then dRep p g else 0) +
        twistedCoboundary1 (2 * p) c2 g) % (2 * p)) :
    ce1 = ce2 ∧ cd1 = cd2 ∧ c1 = c2 := by
  obtain ⟨hsp1, hs1⟩ := coboundary1_on_S_and_SP p c1 hp hc1
  obtain ⟨hsp2, hs2⟩ := coboundary1_on_S_and_SP p c2 hp hc2
  have eqSP := heq gSP
  have eqS  := heq gS
  have heSP1 : (if ce1 then eRep gSP else 0) = 0 := by cases ce1 <;> rfl
  have heSP2 : (if ce2 then eRep gSP else 0) = 0 := by cases ce2 <;> rfl
  have hdS1  : (if cd1 then dRep p gS else 0) = 0 := by cases cd1 <;> rfl
  have hdS2  : (if cd2 then dRep p gS else 0) = 0 := by cases cd2 <;> rfl
  rw [heSP1, heSP2, hsp1, hsp2, Nat.zero_add, Nat.zero_add, Nat.add_zero, Nat.add_zero] at eqSP
  have hcd : cd1 = cd2 := by
    cases cd1 <;> cases cd2
    · rfl
    · change 0 % (2 * p) = p % (2 * p) at eqSP
      rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at eqSP
      omega
    · change p % (2 * p) = 0 % (2 * p) at eqSP
      rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at eqSP
      omega
    · rfl
  rw [hdS1, hdS2, hs1, hs2, Nat.add_zero, Nat.add_zero] at eqS
  have heS1 : (if ce1 then eRep gS else 0) = (if ce1 then 1 else 0) := by cases ce1 <;> rfl
  have heS2 : (if ce2 then eRep gS else 0) = (if ce2 then 1 else 0) := by cases ce2 <;> rfl
  rw [heS1, heS2] at eqS
  have hlt1 : (if ce1 then 1 else 0) + (if c1 = 0 then 0 else 2 * (p - c1)) < 2 * p := by
    cases ce1 <;> by_cases h1 : c1 = 0 <;>
      simp only [h1, Bool.false_eq_true, ite_true, ite_false] <;> omega
  have hlt2 : (if ce2 then 1 else 0) + (if c2 = 0 then 0 else 2 * (p - c2)) < 2 * p := by
    cases ce2 <;> by_cases h2 : c2 = 0 <;>
      simp only [h2, Bool.false_eq_true, ite_true, ite_false] <;> omega
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at eqS
  have hce : ce1 = ce2 := by
    cases ce1 <;> cases ce2
    · rfl
    · by_cases h1 : c1 = 0 <;> by_cases h2 : c2 = 0 <;>
        simp only [h1, h2, Bool.false_eq_true, ite_true, ite_false] at eqS <;> omega
    · by_cases h1 : c1 = 0 <;> by_cases h2 : c2 = 0 <;>
        simp only [h1, h2, Bool.false_eq_true, ite_true, ite_false] at eqS <;> omega
    · rfl
  have hc_eq : c1 = c2 := by
    subst hce
    cases ce1 <;> by_cases h1 : c1 = 0 <;> by_cases h2 : c2 = 0 <;>
      simp only [h1, h2, Bool.false_eq_true, ite_true, ite_false] at eqS <;> omega
  exact ⟨hce, hcd, hc_eq⟩

end WCAtlas
