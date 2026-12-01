/-
  WCAtlas.GraecoLatinF4 — Concrete m = 4 (q = 2) F_4-Affine Graeco-Latin
  Interleaved Weyl-Clifford Atlas (Phi_GL) and its exact four-tier lesion
  spectral phase diagram across all 12 contiguous 25% lesions (4 row strips,
  4 column strips, 4 F_2-quadrants):

    1. Finite field F_4 = (V_4, +, *) where addition is the carrier symmetry
       group V_4 and multiplication by omega (omega^2 = omega + 1, omega^3 = 1)
       has odd order 3, breaking exponent-2 subgroup strip alignment.
    2. Affine Graeco-Latin block bijection pi_GL(a, b) = (a + b, a + omega*b),
       its closed-form inverse, exact row/column transversal property, and
       <= 2 intersection bound on all F_2-quadrants.
    3. Explicit rank-collapse (nullspace) witnesses for uninterleaved MUOFI on
       both S_iso = {0, 4, 8, 12} (row lesion) and S_6 / S_8 (column lesion).
    4. Exact scaled integer lesion Gram matrix identities for Phi_GL across
       all 12 contiguous 25% lesions:
         - Intact K = 16 (100% DoF): M = 16 I_{16} (kappa = 1).
         - Tier 1, K = 4 (S_iso, 25% DoF): M_Omega = 12 I_4 on all 12 lesions
           (tight Parseval frame, kappa = 1).
         - Tier 2a, K = 8 (S_8, 50% DoF): (M_Omega - 8 I_8)(M_Omega - 16 I_8) = 0
           with Tr(M_Omega) = 96 on all 12 lesions (spectrum {8^4, 16^4},
           squared condition number lambda_max / lambda_min = 2, kappa = sqrt(2)).
         - Tier 2b, K = 6 (S_6, 37.5% DoF): exact 3-point spectrum {8^2, 12^2, 16^2}
           on all 8 row/col strips ((M-8I)(M-12I)(M-16I) = 0 and (M-8I)(M-16I) != 0)
           and {8^3, 16^3} on all 4 quadrants — both with kappa = sqrt(2).
         - Tier 3, K = 12 (S_{12}, 75% DoF = zero-slack MDS threshold):
           (M_Omega - 4 I_{12})(M_Omega - 16 I_{12}) = 0 with Tr = 144 on all 8
           row/col strips (kappa = 2), versus explicit 2D kernel on quadrants.
    5. Exact omega-self-adjointness (omega^T = omega), raw S_8 2D column-strip kernel,
       alpha/beta quadrant asymmetry, and simultaneous all-12-lesion kappa = 2 MDS
       recovery on beta-first S^*_{12} = F_4 x {0, 1, 2} (plus uniform 3-point S^*_6).

  Core Lean 4 only (no mathlib, no sorry, no native_decide, no Classical.choice).
-/
import WCAtlas.AllQWeylClifford

namespace WCAtlas

/-! ### 1. Finite field F_4 = {0, 1, omega = 2, omega^2 = 3} -/

abbrev F4 := Fin 4

instance decForallFin4 {p : Fin 4 → Prop} [DecidablePred p] :
    Decidable (∀ x : Fin 4, p x) :=
  decidable_of_iff (p 0 ∧ p 1 ∧ p 2 ∧ p 3)
    ⟨fun ⟨h0, h1, h2, h3⟩ x =>
       match x with
       | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3,
     fun h => ⟨h 0, h 1, h 2, h 3⟩⟩

instance decForallFin12 {p : Fin 12 → Prop} [DecidablePred p] :
    Decidable (∀ x : Fin 12, p x) :=
  decidable_of_iff
      (p 0 ∧ p 1 ∧ p 2 ∧ p 3 ∧ p 4 ∧ p 5 ∧ p 6 ∧ p 7 ∧ p 8 ∧ p 9 ∧ p 10 ∧ p 11)
    ⟨fun ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ x =>
       match x with
       | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3
       | ⟨4, _⟩ => h4 | ⟨5, _⟩ => h5 | ⟨6, _⟩ => h6 | ⟨7, _⟩ => h7
       | ⟨8, _⟩ => h8 | ⟨9, _⟩ => h9 | ⟨10, _⟩ => h10 | ⟨11, _⟩ => h11,
     fun h => ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7, h 8, h 9, h 10, h 11⟩⟩

instance decForallFin16 {p : Fin 16 → Prop} [DecidablePred p] :
    Decidable (∀ x : Fin 16, p x) :=
  decidable_of_iff
      (p 0 ∧ p 1 ∧ p 2 ∧ p 3 ∧ p 4 ∧ p 5 ∧ p 6 ∧ p 7 ∧
       p 8 ∧ p 9 ∧ p 10 ∧ p 11 ∧ p 12 ∧ p 13 ∧ p 14 ∧ p 15)
    ⟨fun ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ x =>
       match x with
       | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3
       | ⟨4, _⟩ => h4 | ⟨5, _⟩ => h5 | ⟨6, _⟩ => h6 | ⟨7, _⟩ => h7
       | ⟨8, _⟩ => h8 | ⟨9, _⟩ => h9 | ⟨10, _⟩ => h10 | ⟨11, _⟩ => h11
       | ⟨12, _⟩ => h12 | ⟨13, _⟩ => h13 | ⟨14, _⟩ => h14 | ⟨15, _⟩ => h15
       | ⟨_ + 16, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 16 _)),
     fun h => ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7,
               h 8, h 9, h 10, h 11, h 12, h 13, h 14, h 15⟩⟩

/-- Addition in F_4 (componentwise XOR, isomorphic to V_4). -/
def f4Add (a b : F4) : F4 :=
  match a.1, b.1 with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2
  | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1
  | 3, 0 => 3 | 3, 1 => 2 | 3, 2 => 1 | _, _ => 0

/-- Multiplication in F_4 = F_2[omega] / (omega^2 + omega + 1), with omega = 2. -/
def f4Mul (a b : F4) : F4 :=
  match a.1, b.1 with
  | 1, 1 => 1 | 1, 2 => 2 | 1, 3 => 3
  | 2, 1 => 2 | 2, 2 => 3 | 2, 3 => 1
  | 3, 1 => 3 | 3, 2 => 1 | 3, 3 => 2
  | _, _ => 0

/-- Binary inner product <a, b>_2 on F_4 ~= F_2^2. -/
def f4Dot (a b : F4) : Bool :=
  match a.1, b.1 with
  | 1, 1 => true | 1, 3 => true
  | 2, 2 => true | 2, 3 => true
  | 3, 1 => true | 3, 2 => true
  | _, _ => false

/-- Embedding of F4 into BV 2 (low bit first, high bit second) to connect with
    the all-q module WCAtlas.AllQWeylClifford. -/
def f4ToBV2 (a : F4) : BV 2 :=
  match a.1 with
  | 0 => (false, (false, ()))
  | 1 => (true,  (false, ()))
  | 2 => (false, (true,  ()))
  | _ => (true,  (true,  ()))

theorem f4_field_and_order3_omega :
    (∀ a b : F4, f4Add a b = f4Add b a) ∧
    (∀ a b c : F4, f4Add (f4Add a b) c = f4Add a (f4Add b c)) ∧
    (∀ a : F4, f4Add a a = 0) ∧
    (∀ a b : F4, f4Mul a b = f4Mul b a) ∧
    (∀ a b c : F4, f4Mul (f4Mul a b) c = f4Mul a (f4Mul b c)) ∧
    (∀ a b c : F4, f4Mul a (f4Add b c) = f4Add (f4Mul a b) (f4Mul a c)) ∧
    f4Mul 2 2 = 3 ∧ f4Add 2 1 = 3 ∧ f4Mul 2 (f4Mul 2 2) = 1 := by
  decide

/-! ### 2. F_4-Affine Graeco-Latin Interleaver pi_GL and transversal geometry -/

/-- Forward Graeco-Latin block map: (p, q) = (a + b, a + omega * b). -/
def piGL (a b : F4) : F4 × F4 :=
  (f4Add a b, f4Add a (f4Mul 2 b))

/-- Closed-form inverse: (a, b) = (omega^2 * p + omega * q, omega * (p + q)). -/
def piGLInv (p q : F4) : F4 × F4 :=
  (f4Add (f4Mul 3 p) (f4Mul 2 q), f4Mul 2 (f4Add p q))

theorem piGL_bijection :
    (∀ a b : F4, piGLInv (piGL a b).1 (piGL a b).2 = (a, b)) ∧
    (∀ p q : F4, piGL (piGLInv p q).1 (piGLInv p q).2 = (p, q)) := by
  decide

/-- Count how many logical pairs (a, b) satisfy pred(a, b). -/
def f4Eq (a b : F4) : Bool := Nat.beq a.1 b.1

def countPairs (pred : F4 → F4 → Bool) : Nat :=
  let vals : List F4 := [0, 1, 2, 3]
  (vals.map (fun a => (vals.filter (fun b => pred a b)).length)).foldl (· + ·) 0

/-- Exact Graeco-Latin transversal & quadrant-dispersion theorem:
    - Every physical row strip (p = c) hits each logical row a once and each
      logical column b once;
    - Every physical column strip (q = c) hits each logical row a once and each
      logical column b once;
    - Every physical F_2-quadrant ((p/2, q/2) = (u, v)) hits each logical row a
      EXACTLY once and each logical column b at most twice (0 or 2). -/
theorem piGL_transversal_and_quadrant_bounds :
    (∀ c target : F4,
      countPairs (fun a b => f4Eq (piGL a b).1 c && f4Eq a target) = 1 ∧
      countPairs (fun a b => f4Eq (piGL a b).1 c && f4Eq b target) = 1 ∧
      countPairs (fun a b => f4Eq (piGL a b).2 c && f4Eq a target) = 1 ∧
      countPairs (fun a b => f4Eq (piGL a b).2 c && f4Eq b target) = 1) ∧
    (∀ u v : Bool, ∀ target : F4,
      countPairs (fun a b =>
        Nat.beq ((piGL a b).1.1 / 2) (if u then 1 else 0) &&
        Nat.beq ((piGL a b).2.1 / 2) (if v then 1 else 0) &&
        f4Eq a target) = 1 ∧
      countPairs (fun a b =>
        Nat.beq ((piGL a b).1.1 / 2) (if u then 1 else 0) &&
        Nat.beq ((piGL a b).2.1 / 2) (if v then 1 else 0) &&
        f4Eq b target) ≤ 2) := by
  decide

/-! ### 3. Unscaled m = 4 carrier entries and 12-lesion Gram matrix machinery -/

def slotAlpha (k : Fin 16) : F4 :=
  match k.1 / 4 with
  | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3

def slotBeta (k : Fin 16) : F4 :=
  match k.1 % 4 with
  | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3

/-- Unscaled m = 4 Weyl-Clifford carrier entry for slot k = 4*alpha + beta in Fin 16. -/
def wc4 (k : Fin 16) (a b : F4) : Int :=
  pm1 (xor (f4Dot a (f4Add b (slotAlpha k))) (f4Dot b (slotBeta k)))

/-- Formal compatibility link: wc4 agrees identically with AllQWeylClifford.wcEntry
    at q = 2 across all 16 slots and all 16 tiles. -/
theorem wc4_eq_allq_wcEntry :
    ∀ k : Fin 16, ∀ a b : F4,
      wc4 k a b =
        wcEntry (f4ToBV2 (slotAlpha k)) (f4ToBV2 (slotBeta k)) (f4ToBV2 a) (f4ToBV2 b) := by
  decide

/-- Formal compatibility link: piGL agrees identically with AllQWeylClifford.piGLq at q = 2. -/
theorem piGL_eq_allq_piGLq :
    ∀ a b : F4,
      (f4ToBV2 (piGL a b).1, f4ToBV2 (piGL a b).2) =
        piGLq (f4ToBV2 a) (f4ToBV2 b) := by
  decide

/-- Enumeration of all 12 contiguous 25% tile lesions on F_4 x F_4:
      0..3  : physical row strip p = l erased
      4..7  : physical column strip q = l - 4 erased
      8..11 : physical F_2-quadrant (p/2, q/2) = ((l-8)/2, (l-8)%2) erased. -/
def survivesLesion (l : Fin 12) (p q : F4) : Bool :=
  if l.1 < 4 then
    p.1 != l.1
  else if l.1 < 8 then
    q.1 != (l.1 - 4)
  else
    let idx := l.1 - 8
    !((p.1 / 2 == idx / 2) && (q.1 / 2 == idx % 2))

theorem all_12_lesions_keep_12_of_16_tiles :
    ∀ l : Fin 12, countPairs (fun p q => survivesLesion l p q) = 12 := by
  decide

/-! Fast list-based exact integer matrix arithmetic for kernel decide. -/

def buildGramRaw (l : Fin 12) (slots : List (Fin 16)) : List (List Int) :=
  let tiles : List (F4 × F4) :=
    ([0, 1, 2, 3] : List F4).foldr
      (fun a acc => ([0, 1, 2, 3] : List F4).foldr
        (fun b acc2 => if survivesLesion l a b then (a, b) :: acc2 else acc2) acc) []
  slots.map (fun j =>
    slots.map (fun k =>
      tiles.foldl (fun s ab => s + wc4 j ab.1 ab.2 * wc4 k ab.1 ab.2) 0))

def buildGramGL (l : Fin 12) (slots : List (Fin 16)) : List (List Int) :=
  let tiles : List (F4 × F4) :=
    ([0, 1, 2, 3] : List F4).foldr
      (fun a acc => ([0, 1, 2, 3] : List F4).foldr
        (fun b acc2 =>
          let pq := piGL a b
          if survivesLesion l pq.1 pq.2 then (a, b) :: acc2 else acc2) acc) []
  slots.map (fun j =>
    slots.map (fun k =>
      tiles.foldl (fun s ab => s + wc4 j ab.1 ab.2 * wc4 k ab.1 ab.2) 0))

def buildGramAllGL (slots : List (Fin 16)) : List (List Int) :=
  let tiles : List (F4 × F4) :=
    ([0, 1, 2, 3] : List F4).foldr
      (fun a acc => ([0, 1, 2, 3] : List F4).foldr (fun b acc2 => (a, b) :: acc2) acc) []
  slots.map (fun j =>
    slots.map (fun k =>
      tiles.foldl (fun s ab => s + wc4 j ab.1 ab.2 * wc4 k ab.1 ab.2) 0))

/-- Axiom-free structural boolean equality on Int, List Int, and List (List Int). -/
def intEq (x y : Int) : Bool :=
  match x, y with
  | Int.ofNat a,   Int.ofNat b   => Nat.beq a b
  | Int.negSucc a, Int.negSucc b => Nat.beq a b
  | _,             _             => false

def listIntEq : List Int → List Int → Bool
  | [],      []      => true
  | x :: xs, y :: ys => intEq x y && listIntEq xs ys
  | _,       _       => false

def matIntEq : List (List Int) → List (List Int) → Bool
  | [],        []        => true
  | r1 :: rs1, r2 :: rs2 => listIntEq r1 r2 && matIntEq rs1 rs2
  | _,         _         => false

def dotIntAux : List Int → List Int → Int → Int
  | x :: xs, y :: ys, acc =>
      if intEq x 0 then dotIntAux xs ys acc
      else if intEq y 0 then dotIntAux xs ys acc
      else dotIntAux xs ys (acc + x * y)
  | _,       _,       acc => acc

def dotInt (xs ys : List Int) : Int := dotIntAux xs ys 0

def matVecMul (M : List (List Int)) (v : List Int) : List Int :=
  M.map (fun row => dotInt row v)

def matShiftDiag (c : Int) (M : List (List Int)) : List (List Int) :=
  let rec go (i : Nat) : List (List Int) → List (List Int)
    | []          => []
    | row :: rows =>
        let rec goRow (j : Nat) : List Int → List Int
          | []      => []
          | x :: xs => (if Nat.beq i j then x - c else x) :: goRow (j + 1) xs
        goRow 0 row :: go (i + 1) rows
  go 0 M

def matTranspose (n : Nat) (M : List (List Int)) : List (List Int) :=
  (List.range n).map (fun j => M.map (fun row => row.getD j 0))

def isSymMat (n : Nat) (M : List (List Int)) : Bool :=
  matIntEq M (matTranspose n M)

/-- Product A * B^T (equals A * B whenever B is symmetric, avoiding O(n^2) getD re-evaluation). -/
def matMulSym (A B : List (List Int)) : List (List Int) :=
  A.map (fun r1 => B.map (fun r2 => dotInt r1 r2))

def matMulInt (n : Nat) (A B : List (List Int)) : List (List Int) :=
  matMulSym A (matTranspose n B)

def isZeroMat (M : List (List Int)) : Bool :=
  M.all (fun row => row.all (fun x => intEq x 0))

def matTrace (M : List (List Int)) : Int :=
  let rec go (i : Nat) : List (List Int) → Int
    | []          => 0
    | row :: rows => row.getD i 0 + go (i + 1) rows
  go 0 M

/-- Squared Frobenius norm sum_{i, j} M_{i,j}^2 (= Tr(M^2) for symmetric M). -/
def matFrobSq (M : List (List Int)) : Int :=
  M.foldl (fun s row => row.foldl (fun s2 x => s2 + x * x) s) 0

/-- Add c * (v1 v1^T + v2 v2^T) to M (used to lift a 2D orthogonal kernel to eigenvalue 8). -/
def matAddRank2 (c : Int) (v1 v2 : List Int) (M : List (List Int)) : List (List Int) :=
  let rec goRows : List Int → List Int → List (List Int) → List (List Int)
    | a1 :: r1, a2 :: r2, row :: rows =>
        let rec goCols : List Int → List Int → List Int → List Int
          | b1 :: c1, b2 :: c2, x :: xs =>
              (x + c * (a1 * b1 + a2 * b2)) :: goCols c1 c2 xs
          | _, _, _ => []
        goCols v1 v2 row :: goRows r1 r2 rows
    | _, _, _ => []
  goRows v1 v2 M

/-- Explicit pair of orthogonal integer kernel basis vectors (norm^2 = 4 each)
    for S_{12} on each of the four F_2-quadrants l = 8, 9, 10, 11. -/
def quadKerPair (l : Fin 12) : List Int × List Int :=
  if l.1 == 8 then
    ([1,  1, 0, 0, 0, 0, 0, 0,  0,  0,  1,  1],
     [0,  0, 1, 1, 0, 0, 0, 0,  1,  1,  0,  0])
  else if l.1 == 9 then
    ([1, -1, 0, 0, 0, 0, 0, 0,  0,  0,  1, -1],
     [0,  0, 1,-1, 0, 0, 0, 0,  1, -1,  0,  0])
  else if l.1 == 10 then
    ([1, -1, 0, 0, 0, 0, 0, 0,  0,  0, -1,  1],
     [0,  0, 1,-1, 0, 0, 0, 0, -1,  1,  0,  0])
  else
    ([1,  1, 0, 0, 0, 0, 0, 0,  0,  0, -1, -1],
     [0,  0, 1, 1, 0, 0, 0, 0, -1, -1,  0,  0])

def slotsIso : List (Fin 16) := [0, 4, 8, 12]
def slots6   : List (Fin 16) := [0, 1, 2, 3, 4, 5]
def slots8   : List (Fin 16) := [0, 1, 2, 3, 4, 5, 6, 7]
def slots12  : List (Fin 16) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
def slots16  : List (Fin 16) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

/-! ### 4. Uninterleaved rank-collapse witnesses vs. 4-tier Phi_GL spectral laws -/

/-- Explicit nullspace witnesses proving rank collapse of uninterleaved MUOFI
    under 25% strip lesions:
      - Row-strip 0 (l = 0) annihilates (1, 1, 1, 1) on S_iso = {0, 4, 8, 12};
      - Col-strip 0 (l = 4) annihilates (1, 1, 1, 1, 0, 0) on S_6 and
        (1, 1, 1, 1, 0, 0, 0, 0) on S_8. -/
theorem uninterleaved_strip_rank_collapse :
    matVecMul (buildGramRaw 0 slotsIso) [1, 1, 1, 1] = [0, 0, 0, 0] ∧
    matVecMul (buildGramRaw 4 slots6) [1, 1, 1, 1, 0, 0] = [0, 0, 0, 0, 0, 0] ∧
    matVecMul (buildGramRaw 4 slots8) [1, 1, 1, 1, 0, 0, 0, 0] = [0, 0, 0, 0, 0, 0, 0, 0] := by
  decide

/-- Intact 100%-DoF orthogonality (K = 16): M_all = 16 * I_{16} (kappa = 1). -/
theorem gl_tier4_intact_16slots_isometry :
    isZeroMat (matShiftDiag 16 (buildGramAllGL slots16)) = true := by
  decide

/-- Tier 1 (K = 4, S_iso = {0, 4, 8, 12}, 25% DoF): across ALL 12 contiguous 25%
    lesions (rows, columns, and quadrants), M_Omega = 12 * I_4 identically
    (tight Parseval frame with kappa = 1). -/
theorem gl_tier1_iso4_exact_isometry_all12 :
    ∀ l : Fin 12, isZeroMat (matShiftDiag 12 (buildGramGL l slotsIso)) = true := by
  decide

/-- Tier 2a (K = 8, S_8 = {0..7}, 50% DoF): across ALL 12 contiguous 25% lesions,
    (M_Omega - 8 I_8)(M_Omega - 16 I_8) = 0 and Tr(M_Omega) = 96.
    Since M_Omega is symmetric of size 8 with eigenvalues in {8, 16} summing to
    96 = 4*8 + 4*16, its exact spectrum is {8^4, 16^4} and kappa^2 = 16/8 = 2. -/
theorem gl_tier2_8slots_kappa_sqrt2_all12 :
    ∀ l : Fin 12,
      let M := buildGramGL l slots8
      isSymMat 8 M = true ∧
      isZeroMat (matMulSym (matShiftDiag 8 M) (matShiftDiag 16 M)) = true ∧
      matTrace M = 96 := by
  decide

/-- Tier 2b (K = 6, S_6 = {0..5}, 37.5% DoF — spectral refinement):
    - On all 8 row/col strips (l < 8), symmetric M_Omega satisfies the cubic minimal
      polynomial (M - 8I)(M - 12I)(M - 16I) = 0, (M - 8I)(M - 16I) != 0, Tr(M) = 72,
      and ||M||_F^2 = Tr(M^2) = 928 — uniquely forcing the 3-point spectrum {8^2, 12^2, 16^2}
      (excluding {12^6} and {8^1, 12^4, 16^1}) with kappa^2 = 16/8 = 2;
    - On all 4 quadrants (l >= 8), (M - 8I)(M - 16I) = 0 with Tr = 72 ({8^3, 16^3},
      kappa^2 = 16/8 = 2). -/
theorem gl_tier2_6slots_refined_spectrum_all12 :
    ∀ l : Fin 12,
      let M := buildGramGL l slots6
      isSymMat 6 M = true ∧
      if l.1 < 8 then
        isZeroMat
          (matMulSym
            (matMulSym (matShiftDiag 8 M) (matShiftDiag 12 M))
            (matShiftDiag 16 M)) = true ∧
        isZeroMat (matMulSym (matShiftDiag 8 M) (matShiftDiag 16 M)) = false ∧
        matTrace M = 72 ∧
        matFrobSq M = 928
      else
        isZeroMat (matMulSym (matShiftDiag 8 M) (matShiftDiag 16 M)) = true ∧
        matTrace M = 72 := by
  decide

/-- Symbolic Vandermonde uniqueness on {8, 12, 16}: size 6, Tr(M) = 72, and
    Tr(M^2) = 928 uniquely force multiplicities (m_8, m_{12}, m_{16}) = (2, 2, 2). -/
theorem tier2_6slots_strip_multiplicities_unique (m8 m12 m16 : Nat)
    (hdim : m8 + m12 + m16 = 6)
    (htr1 : 8 * m8 + 12 * m12 + 16 * m16 = 72)
    (htr2 : 64 * m8 + 144 * m12 + 256 * m16 = 928) :
    m8 = 2 ∧ m12 = 2 ∧ m16 = 2 := by
  refine ⟨by omega, by omega, by omega⟩

/-- Tier 3 (K = 12, S_{12} = {0..11}, 75% DoF = zero-slack MDS threshold):
    - On all 8 row/col strips (l < 8), symmetric M_Omega satisfies
      (M_Omega - 4 I_{12})(M_Omega - 16 I_{12}) = 0 and Tr(M_Omega) = 144 = 4*4 + 8*16
      (full rank 12/12, spectrum {4^4, 16^8}, kappa = sqrt(16/4) = 2 — zero-slack recovery);
    - On ALL 4 F_2-quadrants (8 <= l < 12), quadKerPair l = (v1, v2) is an explicit
      orthogonal integer basis of a 2D kernel (||v1||^2 = ||v2||^2 = 4, v1 . v2 = 0,
      M v1 = 0, M v2 = 0), and lifting span{v1, v2} to eigenvalue 8 via
      Mt = M + 2(v1 v1^T + v2 v2^T) satisfies (Mt - 8 I_{12})(Mt - 16 I_{12}) = 0 with
      Tr(Mt) = 160 (Tr(M) = 144) — uniquely forcing spectrum {8^4, 16^8} for Mt and hence
      exact spectrum {0^2, 8^2, 16^8} for M across all four quadrants. -/
theorem gl_tier3_12slots_mds_strips_vs_quadrant :
    ∀ l : Fin 12,
      let M := buildGramGL l slots12
      if l.1 < 8 then
        isSymMat 12 M = true ∧
        isZeroMat (matMulSym (matShiftDiag 4 M) (matShiftDiag 16 M)) = true ∧
        matTrace M = 144
      else
        let kp := quadKerPair l
        let v1 := kp.1
        let v2 := kp.2
        let Mt := matAddRank2 2 v1 v2 M
        isSymMat 12 M = true ∧
        dotInt v1 v1 = 4 ∧
        dotInt v2 v2 = 4 ∧
        dotInt v1 v2 = 0 ∧
        matVecMul M v1 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ∧
        matVecMul M v2 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ∧
        isZeroMat (matMulSym (matShiftDiag 8 Mt) (matShiftDiag 16 Mt)) = true ∧
        matTrace M = 144 ∧
        matTrace Mt = 160 := by
  decide

/-- Symbolic multiplicity uniqueness for the lifted quadrant Gram matrix Mt:
    size 12 with eigenvalues in {8, 16} and Tr(Mt) = 160 uniquely forces
    (m'_8, m_{16}) = (4, 8), hence (m_0, m_8, m_{16}) = (2, 2, 8) for M. -/
theorem tier3_12slots_quad_multiplicities_unique (m8_lifted m16 : Nat)
    (hdim : m8_lifted + m16 = 12)
    (htr : 8 * m8_lifted + 16 * m16 = 160) :
    m8_lifted = 4 ∧ m16 = 8 := by
  refine ⟨by omega, by omega⟩

/-! ### 5. Exact dual-slope geometry, raw S_8 2D kernel, and optimal beta-first recovery -/

/-- Second independent nullspace fiber on uninterleaved S_8 under column-strip 0 (l = 4):
    both (1,1,1,1,0,0,0,0) and (0,0,0,0,1,1,1,1) are annihilated, dropping tile rank
    from 8 to 6 (8r^2 -> 6r^2 in R^{D x D}). -/
theorem uninterleaved_s8_second_kernel :
    matVecMul (buildGramRaw 4 slots8) [0, 0, 0, 0, 1, 1, 1, 1] = [0, 0, 0, 0, 0, 0, 0, 0] := by
  decide

/-- Exact bit-dot self-adjointness of multiplication by omega = 2 on F_4 (omega^* = omega != omega^2):
    consequently the column-strip singular 4-slot cosets have slope omega (e.g. [0, 6, 11, 13]),
    whereas the slope-omega^2 coset [0, 7, 9, 14] is an exact tight Parseval frame (M = 12 I_4). -/
theorem f4_omega_self_adjoint_and_slope :
    (∀ a b : F4, f4Dot (f4Mul 2 a) b = f4Dot a (f4Mul 2 b)) ∧
    matVecMul (buildGramGL 4 [0, 6, 11, 13]) [1, 1, 1, 1] = [0, 0, 0, 0] ∧
    isZeroMat (matShiftDiag 12 (buildGramGL 4 [0, 7, 9, 14])) = true := by
  decide

/-- Asymmetry between alpha-fibers and beta-fibers on F_2-quadrants:
    the 2-alpha-fiber union {0, 2} x F_4 = [0,1,2,3,8,9,10,11] (K = 8) already suffers
    a 2D nullspace on quadrant (0, 0) (l = 8), whereas beta-fibers disperse uniformly. -/
def slots8Alpha02 : List (Fin 16) := [0, 1, 2, 3, 8, 9, 10, 11]

theorem alpha_vs_beta_quadrant_asymmetry :
    matVecMul (buildGramGL 8 slots8Alpha02) [1, 1, 0, 0, 0, 0, 1, 1] = [0, 0, 0, 0, 0, 0, 0, 0] ∧
    matVecMul (buildGramGL 8 slots8Alpha02) [0, 0, 1, 1, 1, 1, 0, 0] = [0, 0, 0, 0, 0, 0, 0, 0] := by
  decide

/-- Optimal beta-first prefixes at q = 2 (`slotsBeta6`, `slotsBeta8`, `slotsBeta12` =
    F_4 x {0, 1, 2}, sorted as `slots12Star`). -/
def slotsBeta6   : List (Fin 16) := [0, 4, 8, 12, 1, 5]
def slotsBeta8   : List (Fin 16) := [0, 4, 8, 12, 1, 5, 9, 13]
def slotsBeta12  : List (Fin 16) := [0, 4, 8, 12, 1, 5, 9, 13, 2, 6, 10, 14]
def slots12Star  : List (Fin 16) := [0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 13, 14]

/-- Tier-3 simultaneous zero-slack MDS theorem on S^*_12 (`slots12Star` / `slotsBeta12`):
    without changing the interleaver pi_GL, switching from alpha-first S_12 to beta-first
    S^*_12 = F_4 x {0, 1, 2} eliminates the 2r^2-dimensional quadrant nullspace completely,
    achieving full rank 12/12, exact spectrum {4^4, 16^8} (G = {(1/4)^4, 1^8}), and optimal
    condition number kappa = 2 simultaneously across ALL 12 contiguous 25% lesions
    (all 4 row strips, all 4 column strips, AND all 4 F_2-quadrants)! -/
theorem gl_tier3_beta12_mds_all12 :
    ∀ l : Fin 12,
      let M1 := buildGramGL l slots12Star
      let M2 := buildGramGL l slotsBeta12
      isSymMat 12 M1 = true ∧
      isZeroMat (matMulSym (matShiftDiag 4 M1) (matShiftDiag 16 M1)) = true ∧
      matTrace M1 = 144 ∧
      isSymMat 12 M2 = true ∧
      isZeroMat (matMulSym (matShiftDiag 4 M2) (matShiftDiag 16 M2)) = true ∧
      matTrace M2 = 144 := by
  decide

/-- Simultaneous multi-tier optimality of the beta-first prefix order across ALL 12 lesions:
    - K = 6 (`slotsBeta6`): exact 3-point spectrum {8^2, 12^2, 16^2} (kappa = sqrt(2)) on
      ALL 12 lesions (both strips AND quadrants);
    - K = 8 (`slotsBeta8`): exact 2-point spectrum {8^4, 16^4} (kappa = sqrt(2)) on ALL 12 lesions. -/
theorem gl_tier2_beta_prefixes_optimal_all12 :
    ∀ l : Fin 12,
      let M6 := buildGramGL l slotsBeta6
      let M8 := buildGramGL l slotsBeta8
      isSymMat 6 M6 = true ∧
      isZeroMat
        (matMulSym
          (matMulSym (matShiftDiag 8 M6) (matShiftDiag 12 M6))
          (matShiftDiag 16 M6)) = true ∧
      isZeroMat (matMulSym (matShiftDiag 8 M6) (matShiftDiag 16 M6)) = false ∧
      matTrace M6 = 72 ∧
      matFrobSq M6 = 928 ∧
      isSymMat 8 M8 = true ∧
      isZeroMat (matMulSym (matShiftDiag 8 M8) (matShiftDiag 16 M8)) = true ∧
      matTrace M8 = 96 := by
  decide

end WCAtlas
