# From the Twisted Carry Defect to the Weyl–Clifford Operator Atlas: Central-Extension Realization, 𝔽₄ Graeco-Latin Interleaving, and Epistemic Dual-Rail Holography

**Won Chul Yang** (independent researcher) — wcy0969@gmail.com

**Public edition v1.0 (2026).** *(AI-collaborative release in the Dual-Rail Carrier Program.)*

---

## Abstract

In a companion release of this series [10], we proved a scoped no-go theorem separating the dual-rail carrier's degree-one carry obstruction χ ∈ H¹(V₄; 𝔽₂) from the Bockstein towers of transversal diagonal gates in CSS quantum codes [1]: the native tower H¹(V₄; ℤ/2^m) collapses above m = 1 despite a nonzero Bockstein β(χ) = x² + y², while the sign-twisted tower H¹(V₄; ℤ/2^m_χ) ≅ C₂ ⊕ C₂ carries a reduction-persistent class e_m whose connecting obstruction vanishes identically, δ_m(e_m) = 0. That same computation uncovered a second, transient basis class d_m = [(2^{m−1}, 0)] whose connecting obstruction is nonzero at every rung, δ_m(d_m) = xy ∈ H²(V₄; 𝔽₂), and §9 of [10] explicitly deferred positive substrate correspondences between carrier clone data and Pauli/Clifford operator data to future work.

This paper establishes that positive correspondence and develops the resulting operator-frame, erasure-coding, and dual-rail epistemic theory in full. First, we classify H²(V₄; 𝔽₂) ≅ 𝔽₂³ completely by two coboundary-invariant functionals — the cyclic squaring signature and the commutator invariant — proving universal polarization and cocycle completeness on Z²(V₄; 𝔽₂) and partitioning the eight central extensions of V₄ by C₂ into four abelian extensions spanning im(β) = ⟨x², y²⟩ (one C₂³ and three C₄ × C₂, containing β(χ) = x² + y²) and four non-abelian extensions outside im(β) (three dihedral D₈ and one quaternion Q₈). Symbolically for all m ≥ 1, we prove closed-form completeness, exponent-2 structure, and coordinate uniqueness of H¹(V₄; ℤ/2^m_χ) = ⟨e_m, d_m⟩ ≅ C₂ ⊕ C₂ and show that the lifted twisted coboundary of d_m divides cleanly by 2^m to equal the asymmetric bilinear cochain c_WC(g, h) = y(g)x(h) **pointwise on all sixteen pairs** of V₄ × V₄. Second, on the dual-rail plane ℝ² = Fix(P) ⊕ Flip(P) [3], we construct an explicit projector-lattice dictionary P_u ∈ Mat₂(ℤ) realizing knowledge meet as matrix multiplication, De Morgan negation σ as I₂ − P_u, and rail swap P as X₁-conjugation; prove that every multiplicative meet-homomorphism (D4, ∧_k) → D₈ is trivial whereas Walsh reflections R_u = I₂ − 2P_u satisfy exact **χ_σ-corrected Walsh equivariance** R_{g·u} = (−1)^{y(g)} ρ_WC(g) R_u ρ_WC(g)^⊤ across V₄ × D4; and show that the projective lift ρ_WC(x, y) = X₁^x Z₁^y : V₄ → D₈ realizes c_WC to upgrade commuting symmetric V₄-operators (dimension ≤ 2^q) to the twisted group algebra ℝ^{(−1)^{c_{WC,q}}}[V₄^q] ≅ Mat_{2^q}(ℝ), yielding a **Mutually Unbiased Operator-Fiber Isometry (MUOFI)** on ℝ^{D×D} (D = 2^q r) with κ = 1, zero crosstalk up to 100% Frobenius capacity (4^q r² = D²), and optimal mutual-unbiasedness flatness |(B_{k,u,v})_{I,J}|² = 1/D². Third, we prove for all q ≥ 1 that arbitrary affine subspace erasures E = t ⊕ L ⊆ (𝔽₂^q)² (|L| = 2^d, H = L^⊥, h = |H| = 2^{2q−d}) cancel quadratic carrier chirps and block-diagonalize the 4^q × 4^q surviving Gram matrix into decoupled H-cosets admitting **matrix-inversion-free O(s) scalar-corrected FWHT recovery** whenever s < h slots per coset are active, construct for all q ≥ 2 the 𝔽₂-linear Graeco-Latin block interleaver π_{GL,q}(a, b) = (a ⊕ b, a ⊕ T_q(b)) together with **β-first J_q-coset round-robin slot ordering** (4 passes of 4^{q−1} slots) achieving simultaneous prefix optimality across all 2^{q+1} row/column strips (up to K ≤ 4^q − 2^q) and all 4 MSB 𝔽₂-quadrants (up to K ≤ 3 · 4^{q−1}), and establish at m = 4 (q = 2, (𝔽₄, +) ≅ V₄, ω³ = 1, ω^⊤ = ω) an exact four-tier lesion spectral phase diagram culminating in **zero-slack MDS-sharp κ = 2 recovery across all twelve contiguous 25% lesions** (8 strips + 4 quadrants) on the β-first prefix S*_12 (contrasted with α-first S₁₂'s 2r² quadrant kernel). Finally, pairing Fix(P) support with Flip(P) polarity defines **Epistemic Dual-Rail Operator Holography (EDROH)**, achieving decoded fiber nonnegativity (and common-mode budget-biased physical synaptic nonnegativity W^±_phys = (2B/D)**1****1**^⊤ + W^± ≥ 0), T₀-safe separation of UNK from 0_R, zero-negation global polarity inversion via rail swap P (dec(P) = 0 [11]), exact multi-write conflict defect ∑|a_i| − |∑a_i| = 2 min(M_+, M_−), and an associative idempotent-floor summary monoid. All 112 theorems are machine-verified in core Lean 4 (`v4.35.0`; no mathlib, no `sorry`, no `native_decide`, no `Classical.choice`; kernel profile within `[propext, Quot.sound]`) and independently replayed in exact arithmetic.

---

## 1. Introduction

### 1.1 Background and the open thread of Release #10

The dual-rail carrier D4 = {UNK, FAL, TRU, CON} = (𝔽₂)² of Belnap's four-valued epistemic logic [13], acted upon by the Klein four-group V₄ = ⟨P, σ⟩ of dual-rail symmetries, is governed in cohomological degree one by a single essential 2-primary obstruction: the *carry* (or *R-flip*) character χ = x + y ∈ H¹(V₄; 𝔽₂) = 𝔽₂², realized intrinsically as the nonsplit socle differential of the resolved block W₂ = 𝔽₂{TRU, FAL} [9, 11]. Companion releases of the Dual-Rail Carrier Program establish the pointed-zero epistemic closure barrier T₀ = Pol({0}) and continuous strength–direction decomposition ℝ² = Fix(P) ⊕ Flip(P) [3, 5], the exact negation-complexity law ν(f) = dec(f) on the resolved face [2, 4] together with the one-constant completion of the self-dual crown [6], degree-three rigidity [8], the receptor trichotomy separating carry(P) = 1 from dec(P) = 0 [11], and the split-positive internal 2-adic module ladder K_m = (ℤ/2^m)² forced by the absence of length-three uniserial 𝔽₂[V₄]-modules [12].

In Release #10 [10], we examined the structural parallel between the carrier carry and Haruna's degree-one Bockstein obstructions for transversal diagonal gates in CSS quantum error-correcting codes [1]. Computing both natural ℤ/2^m coefficient towers on V₄ revealed a sharp dilemma:

- In the **native** tower H¹(V₄; ℤ/2^m), exponent 2 forces every generator image into {0, 2^{m−1}}, killing mod-2 reduction for all m ≥ 2, while the first Bockstein is nonzero:
  $$\beta(\chi) = \chi^2 = x^2 + y^2 \neq 0 \in H^2(V_4; \mathbb{F}_2).$$
- In the **sign-twisted** tower H¹(V₄; ℤ/2^m_χ) ≅ C₂ ⊕ C₂, the reduction-persistent generator e_m = [(1, 1)] lifts across every rung with **zero** connecting obstruction, δ_m(e_m) = 0, whereas the transient generator d_m = [(2^{m−1}, 0)] is annihilated by reduction (d_{m+1} ↦ 0) and carries a **nonzero** connecting obstruction at every rung ([10, Theorem 5.3]):
  $$\delta_m(d_m) = xy \neq 0 \in H^2(V_4; \mathbb{F}_2).$$

Under six explicit admissibility axioms (A–F) formalizing a degree-one homology bridge, [10, Theorem 7.1] proved that no functor identifies the carrier carry tower with a CSS Bockstein tower carrying nonzero persistent obstructions. At the same time, [10, §9] recorded an explicit scope boundary:

> *"Substrate correspondences are not treated. Identifications of combinatorial substrates (e.g. between meet-only clone data and Pauli-group data) are a separate, positive topic, not needed above and deferred to future work; nothing here depends on them."*

Two natural mathematical questions arise directly at this boundary:

1. **Cohomological realization:** Why does the native carry Bockstein land on x² + y² while the twisted transient defect δ_m(d_m) lands on xy, and what algebraic object on the dual-rail substrate does the class xy ∈ H²(V₄; 𝔽₂) classify?
2. **Operator-frame consequences:** When V₄^q is lifted to that non-abelian operator extension over q dual-rail pairs, what exact representation-theoretic and coding-theoretic laws govern continuous operator superposition, contiguous hardware/synaptic erasures, optimal slot scheduling, and dual-rail epistemic integrity?

### 1.2 Main results

This paper answers both questions completely, with full proofs and core-only Lean 4 (`v4.35.0`) mechanization across 112 theorems:

1. **(Complete invariant classification of H²(V₄; 𝔽₂) and symbolic all-m twisted H¹/δ_m mechanization; §2.)** Using two coboundary-invariant functionals on the unnormalized bar complex [17] — the cyclic squaring map sq_c(g) = c(g,g) ⊕ c(1,1) and the commutator map comm_c(g,h) = c(g,h) ⊕ c(h,g) — we prove universal polarization sq_c(gh) = sq_c(g) ⊕ sq_c(h) ⊕ comm_c(g,h) and closed-form cocycle decomposition across all Z²(V₄; 𝔽₂), establishing that cyclic-subgroup restriction H²(V₄; 𝔽₂) → 𝔽₂³ is a bijection partitioning the eight extension classes into four **abelian** extensions im(β) = ker(comm_{P,σ}) = ⟨x², y²⟩ (one C₂³ and three C₄ × C₂, including β(χ) = x² + y²) and four **non-abelian** extensions outside im(β) (three dihedral D₈ and one quaternion Q₈). Furthermore, we mechanize [10, Theorems 5.1 & 5.3] symbolically for all m ≥ 1 in core Lean with closed-form Z¹ coordinate uniqueness: every normalized twisted 1-cocycle over ℤ/2^m_χ decomposes uniquely onto ⟨e_m, d_m⟩ ≅ C₂ ⊕ C₂, and for every m ≥ 1 the lifted twisted coboundary of d_m in ℤ/2^{m+1}_χ equals 2^m · y(g)x(h) = 2^m c_WC(g, h) identically on all sixteen pairs (g, h) ∈ V₄ × V₄.
2. **(Positive combinatorial substrate dictionary & χ_σ-corrected Walsh equivariance; §3.)** Resolving [10, §9], we embed D4 into Mat₂(ℤ) as diagonal rail projectors P_u (realizing ∧_k, ∨_k, σ, and P), prove that any multiplicative meet-homomorphism (D4, ∧_k) → D₈ collapses to +I₂ (forcing phase dualization R_u = I₂ − 2P_u), and prove the exact **χ_σ-corrected Walsh equivariance** law R_{g·u} = (−1)^{y(g)} ρ_WC(g) R_u ρ_WC(g)^⊤ across V₄ × D4. Adjoining X₁ to Z₁ yields ρ_WC(x, y) = X₁^x Z₁^y : V₄ → D₈ with exact factor set c_WC(g, h) = y(g)x(h), upgrading commuting symmetric V₄-operators (dimension ≤ 2) to full 4D MUB-flat completeness on Mat₂(ℝ).
3. **(All-q extraspecial MUOFI, affine coset FWHT block recovery, and simultaneous all-q β-first optimality; §4.)** Over q rail pairs (m = 2^q, D = mr), the twisted group algebra ℝ^{(−1)^{c_{WC,q}}}[V₄^q] ≅ Mat_{2^q}(ℝ) defines an orthonormal Weyl–Clifford atlas {ℰ_k, 𝒟_k}_{k=0}^{4^q−1} achieving κ(Φ) = 1, zero crosstalk up to 100% DoF (4^q r² = D²), and optimal mutual-unbiasedness entrywise flatness |(B_{k,u,v})_{I,J}|² = 1/D² (cf. [14]). We prove symbolically for all q ≥ 1 that any affine erasure E = t + L (H = L^⊥, h = |H|) cancels quadratic carrier chirps and decomposes the 4^q × 4^q surviving Gram matrix into decoupled H-coset blocks admitting **O(s) matrix-inversion-free scalar-corrected FWHT recovery** whenever s < h slots per coset are active; and we prove symbolically for all q ≥ 2 that combining π_{GL,q}(a, b) = (a ⊕ b, a ⊕ T_q(b)) with **β-first J_q-coset round-robin ordering** (`betaRoundRobin`, 4 passes of 4^{q−1} slots over J_q = ⟨e_q, T_q^⊤ e_q⟩) simultaneously achieves minimal coset occupancy and optimal condition number across all 2^{q+1} row/column strips (1 ≤ K ≤ 4^q − 2^q) and all 4 MSB 𝔽₂-quadrants (1 ≤ K ≤ 3 · 4^{q−1}).
4. **(𝔽₄-affine Graeco-Latin interleaving, α/β quadrant asymmetry, and all-12-lesion κ = 2 MDS recovery; §5.)** At m = 4 (q = 2, (𝔽₄, +) ≅ V₄, ω³ = 1, ω^⊤ = ω [16]), π_GL(a, b) = (a + b, a + ωb) yields across all 12 contiguous 25% lesions: κ = 1 at K = 4 (S_iso), κ = √2 at K = 8 (S₈) and K = 6 (with uniform 3-point spectrum {1/2², 3/4², 1²} across **all 12 lesions** on β-first S*_6 vs strip/quadrant split on α-first S₆), and at the zero-slack MDS threshold K = 12: α-first S₁₂ achieves κ = 2 on all 8 strips vs a 2r²-dimensional kernel on quadrants, whereas the **β-first J-coset prefix S*_12** achieves **exact κ = 2 ({1/4⁴, 1⁸}) and zero nullspace across all 12 lesions simultaneously** (realizing the exact 16/1820 simultaneous MDS family).
5. **(Epistemic Dual-Rail Operator Holography & idempotent-floor monoid; §6.)** Pairing W^{(s)} ∈ Fix(P) with W^{(d)} ∈ Flip(P) strictly conserves 2D² scalars to provide decoded fiber rail nonnegativity (and common-mode budget-biased physical synaptic nonnegativity W^±_phys ≥ 0), T₀-safe separation of UNK from 0_R, zero-negation global polarity inversion via rail swap P (dec(P) = 0 [11]), the exact multi-write conflict identity ∑|a_i| − |∑a_i| = 2 min(M_+, M_−), and a commutative associative idempotent-floor summary monoid preventing floor inflation under repeated writes.

---

## 2. Complete Invariant Classification of H²(V₄; 𝔽₂) and the All-m Connecting Identity

### 2.1 Conventions on V₄ and the inhomogeneous bar complex

As in [10, §2], write V₄ = {1, P, σ, σP} ≅ 𝔽₂² in generator coordinates g = (x(g), y(g)) ∈ 𝔽₂², where P = (1, 0), σ = (0, 1), σP = (1, 1), and 1 = (0, 0), with group multiplication given by componentwise addition mod 2 (XOR, written ⊕). The three nonzero characters in H¹(V₄; 𝔽₂) = Hom(V₄, 𝔽₂) are x = χ_P, y = χ_σ, and the carry χ = x ⊕ y [11].

Working on the **full unnormalized inhomogeneous bar complex** C^\bullet(V₄; 𝔽₂) with trivial V₄-action [17, Ch. IV] (cf. [10, §10] and [12, §5]):

- C¹ = {f : V₄ → 𝔽₂} (dim = 4), with coboundary (δ¹f)(g, h) = f(g) ⊕ f(h) ⊕ f(gh);
- C² = {c : V₄ × V₄ → 𝔽₂} (dim = 16), with coboundary
  $$(\delta^2 c)(g, h, k) = c(h, k) \oplus c(gh, k) \oplus c(g, hk) \oplus c(g, h).$$

Since ker(δ¹) = Hom(V₄, 𝔽₂) has dimension 2, im(δ¹) = B²(V₄; 𝔽₂) has dimension 4 − 2 = 2 (|B²| = 4, realized equally across all 16 unnormalized 1-cochains; in the normalized subcomplex where f(1) = 0, dim C¹_norm = 3 and dim B²_norm = 1, |B²_norm| = 2). Since H\*(V₄; 𝔽₂) = 𝔽₂[x, y] [7, Ch. II–III], dim H²(V₄; 𝔽₂) = 3 with basis {[x²], [xy], [y²]} represented by the bilinear cup-product cocycles (x ⌣ x)(g, h) = x(g)x(h), (x ⌣ y)(g, h) = x(g)y(h), (y ⌣ y)(g, h) = y(g)y(h), so dim Z²(V₄; 𝔽₂) = 3 + 2 = 5 (|Z²| = 32). Define also the transposed bilinear cochain
$$c_{\mathrm{WC}}(g, h) := (y \smile x)(g, h) = y(g)x(h).$$

### 2.2 Gauge-invariant squaring and commutator functionals

**Definition 2.1.** For any 2-cochain c ∈ C²(V₄; 𝔽₂), define the *squaring functional* sq_c : V₄ → 𝔽₂, the *commutator functional* comm_c : V₄ × V₄ → 𝔽₂, and the *cyclic restriction signature* resSig(c) ∈ 𝔽₂³ by
$$\mathrm{sq}_c(g) := c(g, g) \oplus c(1, 1), \qquad \mathrm{comm}_c(g, h) := c(g, h) \oplus c(h, g),$$
$$\mathrm{resSig}(c) := \big(\mathrm{sq}_c(P),\; \mathrm{sq}_c(\sigma),\; \mathrm{sq}_c(\sigma P)\big) \in \mathbb{F}_2^3.$$

**Proposition 2.2 (Coboundary invariance and polarization).**
1. *For every (possibly unnormalized) 1-cochain f ∈ C¹(V₄; 𝔽₂) and all g, h ∈ V₄, sq_{δ¹f}(g) = 0 and comm_{δ¹f}(g, h) = 0. Hence sq, comm, and resSig descend to well-defined homomorphisms on H²(V₄; 𝔽₂).*
2. *For every 2-cocycle c ∈ Z²(V₄; 𝔽₂) and all g, h ∈ V₄, the polarization identity holds:*
   $$\mathrm{sq}_c(gh) = \mathrm{sq}_c(g) \oplus \mathrm{sq}_c(h) \oplus \mathrm{comm}_c(g, h).$$
3. *Given c ∈ Z²(V₄; 𝔽₂), let E_c = 𝔽₂ × V₄ with multiplication (z₁, g₁)·(z₂, g₂) = (z₁ ⊕ z₂ ⊕ c(g₁, g₂), g₁g₂). Then E_c is a central extension 1 → 𝔽₂ → E_c → V₄ → 1 with identity e = (c(1, 1), 1); for any lift u = (z, g) ∈ E_c, u² = (c(1, 1) ⊕ sq_c(g), 1) (so u has order 4 iff sq_c(g) = 1), and for lifts u = (z₁, g), v = (z₂, h), uv = vu iff comm_c(g, h) = 0.*

*Proof.*
(1) Since g² = 1 in V₄, (δ¹f)(g, g) = f(g) ⊕ f(g) ⊕ f(1) = f(1) and (δ¹f)(1, 1) = f(1), so sq_{δ¹f}(g) = f(1) ⊕ f(1) = 0 even when f(1) ≠ 0. Since V₄ is abelian (gh = hg), (δ¹f)(g, h) = (δ¹f)(h, g), so comm_{δ¹f}(g, h) = 0.

(2)–(3) Setting g = h = 1 and h = k = 1 in δ²c = 0 gives c(1, k) = c(1, 1) = c(g, 1). In E_c, associativity follows from δ²c = 0, and (c(1, 1), 1)·(z, g) = (z ⊕ c(1, 1) ⊕ c(1, g), g) = (z, g), so e := (c(1, 1), 1) is the identity. For u = (0, g) and v = (0, h), u² = (c(g, g), 1) = (c(1, 1) ⊕ sq_c(g), 1), uv = (c(g, h), gh), and vu = (c(h, g), gh) = (c(1, 1) ⊕ comm_c(g, h), 1)·uv. Squaring uv in E_c gives
$$(uv)^2 = u v u v = \big(c(1, 1) \oplus \mathrm{comm}_c(g, h),\; 1\big) \cdot u^2 v^2.$$
Comparing first coordinates relative to e = (c(1, 1), 1) yields sq_c(gh) = comm_c(g, h) ⊕ sq_c(g) ⊕ sq_c(h). ∎

### 2.3 Partition of H²(V₄; 𝔽₂) into abelian Bocksteins vs. D₈ / Q₈ extensions

**Theorem 2.3 (Classification of central extensions of V₄ by 𝔽₂; `h2_complete_classification`, `central_ext_partition_8classes`, `cWC_separated_from_abelian_bocksteins`).**
1. *The restriction map resSig : H²(V₄; 𝔽₂) → 𝔽₂³ is an 𝔽₂-linear isomorphism, sending [a x² + b xy + d y²] ↦ (a, d, a ⊕ b ⊕ d) with inverse (r_P, r_σ, r_{σP}) ↦ [r_P x² + (r_P ⊕ r_σ ⊕ r_{σP}) xy + r_σ y²].*
2. *The cochains c_WC = y ⌣ x and x ⌣ y represent the same cohomology class [c_WC] = xy: explicitly, c_WC ⊕ (x ⌣ y) = δ¹f_{σP}, where f_{σP}(g) = x(g)y(g) is the indicator of σP.*
3. *The native Bockstein β : H¹(V₄; 𝔽₂) → H²(V₄; 𝔽₂), ψ ↦ ψ², has image im(β) = ⟨x², y²⟩ = ker(comm_{P,σ}), comprising the four **abelian** central extensions: [0] ↔ C₂³ ((a, b, d) = (0, 0, 0), resSig = (0,0,0)) and the three C₄ × C₂ classes [x²] ((1,0,0)), [y²] ((0,0,1)), and β(χ) = [x² + y²] ((1,0,1)), with resSig = (1,0,1), (0,1,1), (1,1,0).*
4. *The complement H²(V₄; 𝔽₂) \ im(β) = {c : comm_c(P, σ) = 1} comprises the four **non-abelian** central extensions (b = 1): three dihedral D₈ classes — [c_WC] = [xy] ((a, b, d) = (0,1,0), resSig = (0,0,1)), [x² + xy] ((1,1,0), resSig = (1,0,0)), [xy + y²] ((0,1,1), resSig = (0,1,0)) — each having two order-4 elements, and one quaternion Q₈ class [x² + xy + y²] ((1,1,1), resSig = (1,1,1)) having six order-4 elements. In particular, [c_WC] ∉ im(β) (and unlike the split-positive abelian module ladder K_m = (ℤ/2^m)² of [12]—whose base K₁ carries extension character x, pulled back to W₂'s carry χ = x ⊕ y of [9] via φ(P) = P, φ(σ) = Pσ with φ*(xy) = xy ⊕ y²—the group extension E_{c_WC} ≅ D₈ is non-abelian).*

*Proof.*
(1)–(2) On (P, σ, σP), sq_{x²} = (1,0,1), sq_{y²} = (0,1,1), and sq_{xy} = (0,0,1), inverted by (r_P, r_P ⊕ r_σ ⊕ r_{σP}, r_σ); Proposition 2.2(1) shows no nonzero combination lies in B². Expanding f_{σP}(gh) = (x₁ ⊕ x₂)(y₁ ⊕ y₂) gives (δ¹f_{σP})(g, h) = c_WC(g, h) ⊕ (x ⌣ y)(g, h).

(3)–(4) On c = a x² + b xy + d y², comm_c(P, σ) = b, and β(α₁ x + α₂ y) = α₁ x² + α₂ y², so im(β) = {b = 0}. Each g ∈ {P, σ, σP} with sq_c(g) = 1 contributes two lifts (z, g) ∈ E_c of order 4: for b = 0, (a, 0, d) = (0, 0, 0) gives 0 order-4 elements (C₂³) while the three nonzero (a, 0, d) triples give weight-2 signatures (4 order-4 elements in an abelian group of order 8, hence C₄ × C₂). For b = 1, E_c is non-abelian of order 8: (a, 1, d) ∈ {(0,1,0), (1,1,0), (0,1,1)} give weight-1 signatures (2 order-4 elements, hence D₈), while (1, 1, 1) gives weight 3 (6 order-4 elements, hence Q₈). ∎

### 2.4 Symbolic all-m pointwise identity for the twisted connecting map

Recall from [10, §5] that A_m = ℤ/2^m_χ denotes ℤ/2^m with sign action g · a = (−1)^{χ(g)} a, persistent cocycle e_m(g) = χ(g) ∈ {0, 1}, and transient cocycle d_m(g) = 2^{m−1} x(g) ∈ {0, 2^{m−1}}.

**Theorem 2.4 (All-m twisted H¹ completeness, uniqueness & pointwise connecting identity; `twisted_h1_complete_all_m`, `e_and_d_order_two_all_m`, `twisted_h1_coordinates_unique_all_m`, `connecting_d_eq_cWC_all_m`).** *For every integer m ≥ 1, let p = 2^{m−1}, so A_m = ℤ/2p and A_{m+1} = ℤ/4p with kernel 2p·A_{m+1} ≅ 𝔽₂.*
1. *(Exact C₂ ⊕ C₂ structure and parameter uniqueness.) In Z¹(V₄; A_m), 2e_m ≡ δ^0(p − 1) (mod 2p) and 2d_m ≡ 0 (mod 2p), so [e_m] and [d_m] have exact order 2. Every normalized twisted 1-cocycle f : V₄ → {0, …, 2p − 1} decomposes uniquely on {0, 1}² × ℤ/pℤ (producing 4p distinct cocycles) with closed-form coordinates c_e = (f(σ) mod 2) ∈ {0, 1}, c_d = **1**_{f(σP)=p} ∈ {0, 1}, and c = (p − ⌊f(σ)/2⌋) mod p:*
   $$f(g) \equiv c_e e_m(g) + c_d d_m(g) + (\delta^0 c)(g) \pmod{2p} \qquad \forall g \in V_4.$$
2. *(Pointwise connecting identity.) Lift d_m to d̃_m : V₄ → A_{m+1} by d̃_m(g) = p · x(g) ∈ {0, p}. Then for **all** sixteen pairs (g, h) ∈ V₄ × V₄,*
   $$\big(\delta_\chi \tilde{d}_m\big)(g, h) := \big(\tilde{d}_m(g) + (-1)^{\chi(g)} \tilde{d}_m(h) - \tilde{d}_m(gh)\big) \bmod 4p \;=\; 2p \cdot y(g)x(h) \;=\; 2^m \, c_{\mathrm{WC}}(g, h),$$
   *supported on {(σ, P), (σ, σP), (σP, P), (σP, σP)}, whereas (δ_χ ẽ_m)(g, h) = 0 identically on V₄ × V₄ for ẽ_m(g) = χ(g).*

*Proof.* (1) Since (δ^0 a)(g) = (1 − (−1)^{χ(g)})a = 2χ(g)a, setting a = p − 1 gives 2(p − 1)χ(g) ≡ −2χ(g) (mod 2p), so 2e_m + δ^0(p − 1) ≡ 0 (mod 2p), while 2d_m(g) = 2p x(g) ≡ 0 (mod 2p). From (δ_χ f)(P, σ) = (δ_χ f)(σ, P) = 0 (mod 2p), either (f(σP), f(P)) = (0, f(σ)) or (p, (f(σ) + p) mod 2p). Writing f(σ) = 2k + c_e (0 ≤ k < p) and c = (p − k) mod p yields f ≡ c_e e_m + c_d d_m + δ^0 c (mod 2p). Evaluating on σP isolates c_d (since e_m(σP) = (δ^0 c)(σP) = 0), and evaluating mod 2 and div 2 on σ isolates c_e ∈ {0, 1} and c ∈ ℤ/pℤ uniquely.

(2) Over ℤ, x(gh) = x(g) + x(h) − 2x(g)x(h) and (−1)^{χ(g)} − 1 = −2χ(g), so d̃_m(g) + (−1)^{χ(g)}d̃_m(h) − d̃_m(gh) = 2p(x(g) − χ(g))x(h). Checking y(g) = 0 (χ(g) = x(g)), g = σ (x − χ = −1, −2p ≡ 2p mod 4p), and g = σP (x − χ = 1) gives canonical residue 2p · y(g)x(h) in all cases; for ẽ_m, case analysis on χ(g), χ(h) ∈ {0, 1} gives 0 identically. ∎

---

## 3. Positive Combinatorial and Weyl–Clifford Substrate Correspondence

We now discharge [10, §9] on the continuous dual-rail plane ℝ² = ℝ{e_+, e_−} of [3, §2.5]. Set
$$I_2 = \begin{pmatrix}1 & 0\\ 0 & 1\end{pmatrix}, \quad X_1 = \begin{pmatrix}0 & 1\\ 1 & 0\end{pmatrix}, \quad Z_1 = \begin{pmatrix}1 & 0\\ 0 & -1\end{pmatrix}, \quad \tilde{H}_2 = \begin{pmatrix}1 & 1\\ 1 & -1\end{pmatrix} = \sqrt{2}\,H_2.$$
For each u = (u_+, u_−) ∈ D4 = {0, 1}², define P_u := diag(u_+, u_−), R_u := I₂ − 2P_u = diag((−1)^{u_+}, (−1)^{u_−}), the standard V₄-action `actD4` on D4 generated by P(u_+, u_−) = (u_−, u_+) and σ(u_+, u_−) = (1 − u_+, 1 − u_−), and the projective section ρ_WC(x, y) := X₁^x Z₁^y : V₄ → D₈.

**Theorem 3.1 (Projector lattice, multiplicative D₈ barrier, & χ_σ-corrected Walsh equivariance; `projector_substrate_dictionary`, `meet_hom_to_d8_trivial`, `walsh_pauli_dictionary`, `signedEquivariance`, `hadamard_strength_direction_duality`).**
1. *(Meet-lattice realization & multiplicative barrier.) The map u ↦ P_u embeds D4 injectively onto the Boolean algebra of diagonal projectors (P_u² = P_u, P_u P_v = P_{u ∧_k v}, P_u + P_v − P_u P_v = P_{u ∨_k v}, I₂ − P_u = P_{σ(u)}, X₁ P_u X₁^⊤ = P_{P(u)}). By contrast, +I₂ is the unique idempotent in D₈ (`d8_idempotent_unique_identity`), so every meet-semilattice homomorphism φ : (D4, ∧_k) → D₈ satisfies φ(u) = +I₂ for all u ∈ D4 — making the affine reflection pass R_u = I₂ − 2P_u mandatory to enter D₈.*
2. *(Walsh–Pauli dualization & exact χ_σ-corrected Walsh equivariance.) The map u ↦ R_u is an isomorphism (D4, ⊕) → {±I₂, ±Z₁} mapping {UNK, CON} ↦ {+I₂, −I₂} and the carry-detected resolved face {FAL, TRU} (ρ(u) = 1) ↦ {+Z₁, −Z₁}. Moreover, for **all** g ∈ V₄ and **all** u ∈ D4, conjugation by ρ_WC(g) obeys the exact χ_σ-signed equivariance law:*
   $$R_{g \cdot u} = (-1)^{y(g)} \rho_{\mathrm{WC}}(g)\, R_u\, \rho_{\mathrm{WC}}(g)^\top \qquad \big(y(g) = \chi_\sigma(g)\big).$$
3. *(Strength–direction Hadamard duality.) Conjugation by H₂ = 2^{−1/2} H̃₂ exchanges rail swap and polarity reflection: H₂ X₁ H₂^⊤ = Z₁ and H₂ Z₁ H₂^⊤ = X₁.*

*Proof.*
(1) Diagonal multiplication verifies the projector identities. In the finite group D₈, any idempotent M² = M multiplies by M^{−1} to give M = +I₂; since every u ∈ D4 satisfies u ∧_k u = u, φ(u)² = φ(u ∧_k u) = φ(u) forces φ(u) = +I₂.

(2)–(3) Since 1 − 2(a ⊕ b) = (1 − 2a)(1 − 2b), R_u R_v = R_{u⊕v}. For equivariance, check the generators of V₄: for g = P = (1, 0) (y(P) = 0), ρ_WC(P) R_u ρ_WC(P)^⊤ = X₁ diag((−1)^{u_+}, (−1)^{u_−}) X₁^⊤ = diag((−1)^{u_−}, (−1)^{u_+}) = R_{P(u)}; for g = σ = (0, 1) (y(σ) = 1), Z₁ commutes with diagonal R_u while R_{σ(u)} = diag((−1)^{1−u_+}, (−1)^{1−u_−}) = −R_u = (−1)^{y(σ)} Z₁ R_u Z₁^⊤; hence g = σP (y(σP) = 1) composes both to give −R_{P(u)} = R_{σP(u)}. Hadamard conjugation follows from H̃₂ X₁ H̃₂ = 2Z₁ and H̃₂ Z₁ H̃₂ = 2X₁. ∎

**Theorem 3.2 (Exact factor-set realization & Mat₂ completeness; `rhoWC_exact_factor_set`, `d8_central_extension_structure`, `linear_v4_span_rank_deficient`, `gamma1_complete_on_mat2`).**
1. *For all g, h ∈ V₄, ρ_WC(g) ρ_WC(h) = (−1)^{c_WC(g, h)} ρ_WC(gh), so D₈ = {±ρ_WC(g) : g ∈ V₄} realizes the exact factor set c_WC(g, h) = y(g)x(h) of Theorem 2.4 with center strictly {±I₂} and cyclic squares (+I₂, +I₂, −I₂).*
2. *Any linear representation of V₄ by commuting symmetric 2 × 2 matrices (such as centered (P, σ) ↦ (X₁, −I₂)) spans at most a 2-dimensional commutative subspace (e.g. {aI₂ + bX₁}, missing Z₁ and X₁Z₁). By contrast, the four unscaled Weyl–Clifford carriers Γ_g := H̃₂ ρ_WC(g) (g ∈ V₄) have entries in {±1}, satisfy ⟨Γ_g, Γ_h⟩_F = 4 δ_{g,h}, and reconstruct every M ∈ Mat₂(ℤ) without loss: ∑_{g ∈ V₄} ⟨Γ_g, M⟩_F Γ_g = 4M.*

*Proof.*
(1) Commuting Z₁^{y₁} past X₁^{x₂} produces (−1)^{y₁ x₂} = (−1)^{c_WC(g,h)}.
(2) Every M = aI₂ + bX₁ has M_{00} = M_{11} and M_{01} = M_{10}. Explicitly computing Γ_g = H̃₂ ρ_WC(g) yields
$$\Gamma_1 = \begin{pmatrix}1 & 1\\ 1 & -1\end{pmatrix}, \quad \Gamma_P = \begin{pmatrix}1 & 1\\ -1 & 1\end{pmatrix}, \quad \Gamma_\sigma = \begin{pmatrix}1 & -1\\ 1 & 1\end{pmatrix}, \quad \Gamma_{\sigma P} = \begin{pmatrix}1 & -1\\ -1 & -1\end{pmatrix},$$
whose pairwise inner products equal 4 δ_{g,h} and satisfy ∑_{g∈V₄} ⟨Γ_g, M⟩_F Γ_g = 4M. ∎

**Remark 3.3 (Exact relation to [10, Theorem 7.1]).** [10, Theorem 7.1] prohibits a functor under Axioms A–F mapping the persistent **degree-one** class e_m (δ_m(e_m) = 0) to a persistent degree-one CSS homology Bockstein tower. Theorems 2.4 and 3.2 instead send the transient class d_m via δ_m into **degree-two group cohomology** δ_m(d_m) = [c_WC] ∈ H²(V₄; 𝔽₂) to classify the non-abelian operator extension D₈ on the substrate.

---

## 4. The All-q Extraspecial Atlas, Affine Coset FWHT Recovery, and Simultaneous All-q β-First Optimality

### 4.1 Extraspecial 2₊^{1+2q} = D₈^{∘q} and MUOFI biorthogonality

For any integer q ≥ 0, write V₄^q ≅ (𝔽₂^q)² with phase-space pairs u = (α, β), binary inner product ⟨α, β⟩₂ = ⨁_{j=1}^q α_j β_j, factor set c_{WC,q}((α₁, β₁), (α₂, β₂)) := ⟨β₁, α₂⟩₂, and symplectic form Ω_q((α₁, β₁), (α₂, β₂)) := ⟨β₁, α₂⟩₂ ⊕ ⟨β₂, α₁⟩₂.

**Theorem 4.1 (All-q extraspecial group structure; `cWCq_is_2cocycle_all_q`, `d8Pow_group_structure_all_q`, `sympForm_nondegenerate_all_q`, `d8Pow_center_exact_all_q`).** *For every q ≥ 0, c_{WC,q} ∈ Z²(V₄^q; 𝔽₂) defines an associative group D₈^{∘q} = 𝔽₂ ×_{c_{WC,q}} (𝔽₂^q)² of order 2^{1+2q} with identity (0, 0, 0), squaring law (s, α, β)² = (⟨α, β⟩₂, 0, 0), non-degenerate commutator form Ω_q, and center strictly {(0, 0, 0), (1, 0, 0)} ≅ {±I}.*

*Proof.* Bilinearity of ⟨·, ·⟩₂ gives δ² c_{WC,q} = 0 and (s, α, β)² = (⟨α, β⟩₂, 0, 0); testing v = (e_j, 0) and (0, e_j) in Ω_q(u, v) = 0 forces β = α = 0. ∎

Let m = 2^q, r = 2^p, and D = mr. With normalized Hadamard matrices (H_n)_{i,j} = n^{−1/2}(−1)^{⟨i,j⟩₂}, define Γ_{α,β} := H_m X_α Z_β ∈ O(m), its unscaled sign matrix Γ̃_{α,β}(a, b) := (−1)^{⟨a, b ⊕ α⟩₂ ⊕ ⟨b, β⟩₂} ∈ {±1}, and the MUOFI pair ℰ_k(P_k) := m^{−1/2} Γ_k ⊗ (H_r P_k H_r^⊤), 𝒟_k(W) := H_r^⊤ (m^{−1/2} ∑_{a,b} (Γ_k)_{a,b} W_{[a,b]}) H_r.

**Lemma 4.2 (Character orthogonality; `charSum_eq_all_q`).** *For every q ≥ 0 and w ∈ 𝔽₂^q, ∑_{x ∈ 𝔽₂^q} (−1)^{⟨x, w⟩₂} = 2^q δ_{w,0}.*

*Proof.* Induction on q via ∑_{(x₀,x')} (−1)^{x₀ w₀ ⊕ ⟨x', w'⟩₂} = (1 + (−1)^{w₀}) ∑_{x'} (−1)^{⟨x', w'⟩₂}. ∎

**Theorem 4.3 (All-q MUOFI biorthogonality, entrywise flatness, & DoF conservation; `wcEntry_sq_one_all_q`, `wc_matrix_orthog_all_q`, `wc_frobenius_biorthog_all_q`, `commutative_vs_twisted_dof_gap_all_q`).** *For all q, p ≥ 0 (m = 2^q, r = 2^p, D = mr):*
1. *Γ̃_{α,β}^⊤ Γ̃_{α,β} = 2^q I_{2^q} and ∑_{a,b ∈ 𝔽₂^q} Γ̃_{α₁,β₁}(a,b) Γ̃_{α₂,β₂}(a,b) = 4^q δ_{α₁,α₂} δ_{β₁,β₂}. Thus 𝒟_j(ℰ_k(P_k)) = δ_{jk} P_k and κ(Φ) = 1 up to K = 4^q (4^q r² = D²). Whereas the abstract commutative group algebra ℝ[V₄^q] ≅ ℝ^{4^q} is abelian so any representation of V₄^q on ℝ^{2^q} by commuting symmetric matrices diagonalizes simultaneously into at most 2^q < 4^q dimensions (q ≥ 1), the twisted group algebra ℝ^{(−1)^{c_{WC,q}}}[V₄^q] ≅ Mat_{2^q}(ℝ) saturates all 4^q operator modes.*
2. *Every canonical basis matrix B_{k,u,v} = ℰ_k(e_u e_v^⊤) (and any entry-permuted image Π(B_{k,u,v})) satisfies |(B_{k,u,v})_{I,J}|² = 1/D², attaining optimal mutual-unbiasedness entrywise flatness relative to the synaptic coordinate basis (cf. [14]).*
3. *Any linear encoding Ψ : ℝ^M → ℝ^{D×D} with M > D² has dim ker(Ψ) ≥ M − D² ≥ 1.*

*Proof.* (1) Summing Γ̃_{α₁,β₁}(a,b) Γ̃_{α₂,β₂}(a,b) = (−1)^{⟨a, α₁⊕α₂⟩₂ ⊕ ⟨b, β₁⊕β₂⟩₂} over a then b via Lemma 4.2 gives 4^q δ_{α₁,α₂} δ_{β₁,β₂}; commuting symmetric matrices on ℝ^{2^q} share an eigenbasis of size 2^q, bounding their linear span by 2^q < 4^q. Clauses (2)–(3) follow from |(B_{k,u,v})_{I,J}| = (mr)^{−1} = D^{−1} and rank-nullity. ∎

**Remark 4.4 (Contrast with random/Fourier holographic memories).** Classical HRR and FHRR [15] incur expected L₂ crosstalk 𝔼‖p̂₁ − p₁‖₂² = K − 1 ≥ 1 for K ≥ 2, whereas Theorem 4.3 achieves exact zero crosstalk up to K = 4^q.

### 4.2 Subgroup strip obstruction, Graeco-Latin interleaver, and all-q affine coset FWHT recovery

**Theorem 4.5 (Universal all-q subgroup strip localization; `wc_col_strip_localization_all_q`, `wc_row_strip_localization_all_q`).** *For every q ≥ 1 and all α, a, b ∈ 𝔽₂^q, ∑_{β ∈ 𝔽₂^q} Γ̃_{α,β}(a, b) = (−1)^{⟨a, α⟩₂} 2^q δ_{b,0} and ∑_{α ∈ 𝔽₂^q} Γ̃_{α,0}(a, b) = 2^q δ_{a,0}, causing rank collapse under 1/2^q strip erasures on uninterleaved cosets.*

*Proof.* Direct application of Lemma 4.2 in β and in c = b ⊕ α. ∎

Decomposing any q ≥ 2 into 2-bit and 3-bit blocks defines the fixed-point-free automorphism T_q ∈ GL_q(𝔽₂) (from order-3 T₂ on 𝔽₄ and order-7 T₃ on 𝔽₈) with S_q = (I ⊕ T_q)^{−1}, and the **all-q Graeco-Latin interleaver** π_{GL,q}(a, b) := (a ⊕ b, a ⊕ T_q(b)) with inverse π_{GL,q}^{−1}(p, r) = (p ⊕ S_q(p ⊕ r), S_q(p ⊕ r)).

**Theorem 4.6 (All-q Graeco-Latin transversals & Tier-1 Parseval strip recovery; `piGLq_bijection_all_q`, `piGLq_transversal_all_q`, `piGLq_tier1_strip_isometry_all_q`).** *For every q ≥ 2, π_{GL,q} and π_{GL,q}^{−1} are mutual inverses on (𝔽₂^q)², every physical row strip {p = c} and column strip {r = c} is an exact Graeco-Latin transversal, and on S_{iso,q} = 𝔽₂^q × {0} the surviving (2^q − 1)2^q tiles satisfy G_{Ω, S_{iso,q}} = ((2^q − 1)/2^q) I_{2^q} (κ = 1), with exact zero-inversion reconstruction P̂_k = (2^q / (2^q − 1)) 𝒟_k(Π_{GL,q}^{−1}(W_{surv})).*

*Proof.* Both b ↦ c ⊕ b and b ↦ c ⊕ T_q(b) are bijections of 𝔽₂^q, so erased inner products equal ∑_{a ∈ 𝔽₂^q} (−1)^{⟨a, α₁⊕α₂⟩₂} = 2^q δ_{α₁,α₂}; subtracting from 4^q I_{2^q} yields (4^q − 2^q) I_{2^q}. ∎

We now establish two major all-q upgrades: (i) **exact block-diagonalization and O(s) inversion-free recovery** under arbitrary d-dimensional affine erasures E = t ⊕ im(φ) ⊆ (𝔽₂^q)² (unifying strips and quadrants), and (ii) **simultaneous all-q prefix optimality** of β-first J_q-coset round-robin ordering across all strips and quadrants.

**Theorem 4.7 (All-q affine erasure coset block-diagonalization & inversion-free FWHT recovery; `wcEntry_chirp_cancel_all_q`, `affineErasedGram_all_n`, `wc_affine_erasure_gram_all_q`, `blockSignedSum_law`, `blockExactRecover_law`, `blockFullCoset_kernel`).**
1. *(Chirp cancellation & general affine coset Gram formula.) For every q ≥ 0, the quadratic chirp (−1)^{⟨a, b⟩₂} in Γ̃_{α,β}(a, b) cancels identically in pairwise products: Γ̃_{α₁,β₁}(a, b) Γ̃_{α₂,β₂}(a, b) = (−1)^{⟨(a,b), (α₁⊕α₂, β₁⊕β₂)⟩₂}. Consequently, for any d-dimensional affine erasure E = {t ⊕ φ(u) : u ∈ 𝔽₂^d} ⊆ (𝔽₂^q)² (injective linear φ : 𝔽₂^d → (𝔽₂^q)² with adjoint syndrome map ψ : (𝔽₂^q)² → 𝔽₂^d satisfying ⟨φ(u), w⟩₂ = ⟨u, ψ(w)⟩₂ and H = ker(ψ) = im(φ)^⊥ of size h = 2^{2q−d}), the erased Gram matrix is*
   $$E_{t \oplus \mathrm{im}(\varphi)}(j, k) = \begin{cases} (-1)^{\langle t, j \oplus k \rangle_2} \, 2^d & \text{if } \psi(j) = \psi(k), \\ 0 & \text{otherwise,} \end{cases}$$
   *partitioning all 4^q slots into 2^d orthogonal H-cosets C_γ = ψ^{−1}(γ) of size h = 2^{2q−d} (in particular, 2^q-tile affine row-graphs {(L(b) ⊕ c, b)} have d = q, h = 2^q, and ψ(α, β) = L^⊤(α) ⊕ β; 4^{q−1}-tile MSB quadrants have d = 2q − 2 and h = 4).*
2. *(Inversion-free O(s) scalar-corrected block recovery.) On each H-coset C_γ of modulus h = 2^{2q−d} after absorbing gauge signs v_i = (−1)^{⟨t, j_i⟩₂}, restricting the normalized block h G_C = h I − J (unscaled 4^q I − 2^d J) to s active slots has action b_i = h x_i − v_i M where M = ∑_{r=1}^s v_r x_r (`blockSignedSum_law`: ∑_{r=1}^s v_r b_r = (h − s) M). Whenever 1 ≤ s ≤ h − 1, every active slot is recovered in O(s) additions without matrix inversion (`blockExactRecover_law`):*
   $$x_i = \frac{1}{h}\left(b_i + \frac{v_i \sum_{r=1}^s v_r b_r}{h - s}\right) \qquad \left(\text{equivalently } x_i = \frac{1}{4^q}\left(y_i + \frac{v_i \sum_{r=1}^s v_r y_r}{h - s}\right) \text{ for } y_i = 2^d b_i\right),$$
   *with block condition number √(h / (h − s)), whereas a full coset s = h has exact 1-dimensional kernel x_i = v_i (`blockFullCoset_kernel`).*

*Proof.* (1) Expanding ⟨t ⊕ φ(u), j ⊕ k⟩₂ = ⟨t, j ⊕ k⟩₂ ⊕ ⟨u, ψ(j) ⊕ ψ(k)⟩₂ and summing over u ∈ 𝔽₂^d via Lemma 4.2 gives (−1)^{⟨t, j⊕k⟩₂} 2^d iff ψ(j) = ψ(k). (2) Summing v_i b_i = h v_i x_i − v_i² M over i = 1, …, s gives ∑_{r=1}^s v_r b_r = (h − s) M; substituting M = (∑ v_r b_r)/(h − s) into h x_i = b_i + v_i M yields (h − s) b_i + v_i ∑ v_r b_r = h(h − s) x_i, while at s = h and x_i = v_i, M = h and b_i = h v_i − v_i h = 0. ∎

**Theorem 4.8 (Simultaneous all-q β-first J-coset round-robin optimality; `bdot_glOmega_adj_all_q`, `piGLq_all_slots_strip_gram_all_q`, `betaRoundRobin_bij_all_q`, `betaFiber_row_col_transversal_all_q`, `quadAnnihilator_orthog_all_q`, `betaPass_quadrant_transversal_all_q`).** *For every q ≥ 2:*
1. *Under π_{GL,q}, physical row strips {p = c} = {(b ⊕ c, b)} have row-graph slope L = I (singular cosets α ⊕ β = γ) and physical column strips {r = c} = {(T_q(b) ⊕ c, b)} have row-graph slope L = T_q, whose 𝔽₂-adjoint satisfies T_q^⊤ ∈ GL_q(𝔽₂) (`bdot_glOmega_adj_all_q`, `glOmegaAdj_bij_all_q`, singular cosets T_q^⊤(α) ⊕ β = γ).*
2. *Every β-fiber F_β := 𝔽₂^q × {β} hits each of the 2^q row-strip cosets in **exactly one** slot (α = γ ⊕ β) and each of the 2^q column-strip cosets in **exactly one** slot (α = (T_q^⊤)^{−1}(γ ⊕ β)).*
3. *Let e_q ∈ 𝔽₂^q (`msbVec q`) be the most-significant-bit functional, J_q := ⟨e_q, T_q^⊤(e_q)⟩ ≤ 𝔽₂^q (`jSpanVec q`, |J_q| = 4), and H_Q := ⟨(e_q, e_q), (e_q, T_q^⊤(e_q))⟩ ≤ (𝔽₂^q)² (`quadAnnihilator q`, |H_Q| = 4). Then H_Q is orthogonal to the 4^{q−1}-tile MSB-quadrant subspace L_Q = {(a, b) : ⟨p, e_q⟩₂ = ⟨r, e_q⟩₂ = 0} (`quadAnnihilator_orthog_all_q`), partitioning (𝔽₂^q)² into 4^{q−1} quadrant cosets of size 4. The **β-first J_q-coset round-robin bijection** `betaRoundRobin q : 𝔽₂² × 𝔽₂^{q−2} → 𝔽₂^q` visits β ∈ 𝔽₂^q in **4 passes** s ∈ 𝔽₂² of 2^{q−2} coset representatives rep ∈ 𝔽₂^{q−2} of 𝔽₂^q / J_q (sweeping all α ∈ 𝔽₂^q per β, so 4^{q−1} slots per pass), and each 4^{q−1}-slot pass hits every one of the 4^{q−1} H_Q-cosets in a **unique** pair (rep, α) (`betaPass_quadrant_transversal_all_q`). Consequently, a single fixed β-first prefix order simultaneously achieves:*
   - *on all 2^{q+1} physical row and column strips: minimal max-coset occupancy ⌈K / 2^q⌉ and optimal condition number κ_{strip}(K) = √(2^q / (2^q − ⌈K / 2^q⌉)) for all 1 ≤ K ≤ 4^q − 2^q;*
   - *on all 4 physical MSB 𝔽₂-quadrants: minimal max-coset occupancy ⌈K / 4^{q−1}⌉ and optimal condition number κ_{quad}(K) = √(4 / (4 − ⌈K / 4^{q−1}⌉)) for all 1 ≤ K ≤ 3 · 4^{q−1} = (3/4)4^q.*

*Proof.* (1)–(2) Along p = a ⊕ b = c, a = b ⊕ c (L = I); along r = a ⊕ T_q(b) = c, a = T_q(b) ⊕ c (L = T_q); since I and T_q^⊤ are bijections of 𝔽₂^q, fixing β determines α uniquely in both α ⊕ β = γ and T_q^⊤(α) ⊕ β = γ, so sweeping β-fibers one β at a time keeps strip coset occupancies balanced within 1 at every K (`betaFiber_row_col_transversal_all_q`). (3) If (a₁, b₁), (a₂, b₂) lie in the same MSB quadrant, ⟨(a₁⊕a₂) ⊕ (b₁⊕b₂), e_q⟩₂ = 0 and ⟨(a₁⊕a₂) ⊕ T_q(b₁⊕b₂), e_q⟩₂ = 0, so ⟨a₁⊕a₂, e_q⟩₂ = ⟨b₁⊕b₂, e_q⟩₂ = ⟨b₁⊕b₂, T_q^⊤(e_q)⟩₂, whence (a₁⊕a₂, b₁⊕b₂) is orthogonal to both (e_q, e_q) and (e_q, T_q^⊤(e_q)). Since `betaRoundRobin q` satisfies `betaRoundRobin q s₁ rep₁ ⊕ betaRoundRobin q s₂ rep₂ ∈ J_q ↔ rep₁ = rep₂` (`betaRoundRobin_bij_all_q`), within any pass s ∈ 𝔽₂² the projection H_Q → J_q is bijective and uniquely pins rep, t ∈ 𝔽₂², and α (`betaPass_quadrant_transversal_all_q`), keeping all 4^{q−1} quadrant coset occupancies balanced within 1 at every prefix K (with block spectrum 1 − n_C / h from Theorem 4.7 / `affineErasedGram_all_n`). ∎

---

## 5. 𝔽₄-Affine Graeco-Latin Interleaving, α/β Quadrant Asymmetry, and All-12-Lesion MDS Recovery

### 5.1 Order-3 multiplication in 𝔽₄, exact quadrant bounds, and self-adjointness of ω

At m = 4 (q = 2), identify {0, 1, 2, 3} with 𝔽₄ = 𝔽₂[ω]/(ω² + ω + 1) = {0, 1, ω, ω²} ((𝔽₄, +) ≅ V₄, ω³ = 1, cf. [16]).

**Definition 5.1 (𝔽₄-affine Graeco-Latin block interleaver).** For m = 4 and tile size r ≥ 1 (D = 4r, using any orthogonal internal transform U_r ∈ O(r) on ℝ^{r×r}, with U_r = H_r when r = 2^p for 1/D² entrywise flatness), set
$$(p, q) = \pi_{\mathrm{GL}}(a, b) := (a + b,\; a + \omega b), \qquad \pi_{\mathrm{GL}}^{-1}(p, q) = \big(\omega^2 p + \omega q,\; \omega(p + q)\big), \qquad \Phi_{\mathrm{GL}} := \Pi_{\mathrm{GL}} \circ \Phi.$$

**Proposition 5.2 (Bijection, transversals, ω-self-adjointness, & Kronecker Gram factorization; `piGL_bijection`, `piGL_transversal_and_quadrant_bounds`, `f4_omega_self_adjoint_and_slope`).**
1. *π_GL and π_GL^{−1} are mutual inverses on 𝔽₄².*
2. *Every physical row strip {p = c} and column strip {q = c} hits each logical row a ∈ 𝔽₄ **exactly once** and each logical column b ∈ 𝔽₄ **exactly once**. Every physical 𝔽₂-quadrant {(p_hi, q_hi) = (u, v)} hits each logical row a **exactly once** (`= 1`) and each logical column b either 0 or 2 times (`≤ 2`).*
3. *With standard dot product ⟨(x₀, x₁), (y₀, y₁)⟩₂ = x₀ y₀ ⊕ x₁ y₁ on 𝔽₄ ≅ 𝔽₂², multiplication by ω(b₀, b₁) = (b₁, b₀ ⊕ b₁) has symmetric matrix $\bigl(\begin{smallmatrix}0&1\\1&1\end{smallmatrix}\bigr)$ and is **self-adjoint** (`⟨ωx, y⟩₂ = ⟨x, ωy⟩₂`, i.e. ω^⊤ = ω ≠ ω², while (ω²)^⊤ = ω²). Consequently, physical column strips {a = ωb + c} localize onto the 4-slot cosets {(α, ωα + γ)} (giving `{0, 6, 11, 13}` at γ = 0, whereas `{0, 7, 9, 14}` has M = 12 I₄).*
4. *For any surviving tile set Ω ⊆ 𝔽₄² and active slot list S ⊆ {0, …, 15}, (ℛ_Ω Φ_{GL,S})^⊤ (ℛ_Ω Φ_{GL,S}) = G_{Ω,S} ⊗ I_{r²} with G_{Ω,S} = (1/16) M_{Ω,S}.*

*Proof.* (1)–(2) Proven by ω²(a+b) + ω(a+ωb) = a and (p₁, q₁) = (a₁ ⊕ b₁, a₁ ⊕ b₀ ⊕ b₁), which for fixed a is an 𝔽₂-bijection in (b₀, b₁) (giving exact count 1) and for fixed b fixes a₁ = u ⊕ b₁ and requires b₀ = u ⊕ v (0 or 2 hits). (3) Directly ⟨(x₁, x₀⊕x₁), (y₀, y₁)⟩₂ = x₁ y₀ ⊕ x₀ y₁ ⊕ x₁ y₁ = ⟨(x₀, x₁), (y₁, y₀⊕y₁)⟩₂; at γ = 0, {(α, ωα) : α ∈ {0,1,2,3}} = {(0,0), (1,2), (2,3), (3,1)} = {0, 6, 11, 13}. Clause (4) follows from tile-level orthogonality of U_r ⊗ U_r. ∎

### 5.2 Exact four-tier lesion phase diagram and all-12-lesion κ = 2 recovery via S*_{12}

Let ℒ₁₂ denote the 12 contiguous 25% lesions on 𝔽₄² (4 row strips, 4 column strips, 4 𝔽₂-quadrants). Alongside the α-first prefixes S_iso = {0, 4, 8, 12}, S₆ = {0, …, 5}, S₈ = {0, …, 7}, S₁₂ = {0, …, 11}, S₁₆ = {0, …, 15}, at q = 2 we have e₂ = ω = 2 and ω^⊤ e₂ = ω² = 3, so J₂ = ⟨2, 3⟩ = 𝔽₄ (`𝔽₄ / J₂` has size 1) and H_Q = {(0,0), (0,1), (2,2), (2,3)} = {0, 1, 10, 11}. Visiting β = 0, 1, 2, 3 in natural β-first J₂-coset round-robin order (`slotsBeta6`, `slotsBeta8`, `slotsBeta12`, and sorted `slots12Star` in `GraecoLatinF4.lean`):
$$\big[0, 4, 8, 12,\;\; 1, 5, 9, 13,\;\; 2, 6, 10, 14,\;\; 3, 7, 11, 15\big],$$
defines the prefixes S*_4 = S_iso, S*_6 = {0, 4, 8, 12, 1, 5}, S*_8 = {0, 4, 8, 12, 1, 5, 9, 13}, and **S*_{12} = 𝔽₄ × {0, 1, 2} = {0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 13, 14}**.

**Theorem 5.3 (Four-tier lesion spectral phase diagram & simultaneous all-12 MDS recovery; `uninterleaved_strip_rank_collapse`, `uninterleaved_s8_second_kernel`, `alpha_vs_beta_quadrant_asymmetry`, `gl_tier1_iso4_exact_isometry_all12`, `gl_tier2_8slots_kappa_sqrt2_all12`, `gl_tier2_6slots_refined_spectrum_all12`, `gl_tier2_beta_prefixes_optimal_all12`, `gl_tier3_12slots_mds_strips_vs_quadrant`, `gl_tier3_beta12_mds_all12`, `gl_tier4_intact_16slots_isometry`).**
1. *(Uninterleaved failure.) Under raw Φ, row-strip p = 0 kills (1,1,1,1)^⊤ on S_iso (rank 4r² → 3r²), and column-strip q = 0 kills (1,1,1,1,0,0)^⊤ on S₆ (rank 6r² → 5r²) and **both** (1,1,1,1,0,0,0,0)^⊤ and (0,0,0,0,1,1,1,1)^⊤ on S₈ (rank **8r² → 6r²**, 2D slot kernel).*
2. *(Tier 1 — K = 4, S_iso = S*_4, 25% DoF: κ = 1 across all 12 lesions.) M_{Ω,S_iso} = 12 I₄ (G = (3/4)I₄, κ = 1) for all Ω ∈ ℒ₁₂.*
3. *(Tier 2a — K = 8, S₈ and S*_8, 50% DoF: κ = √2 across all 12 lesions.) Both S₈ and S*_8 satisfy (M − 8I₈)(M − 16I₈) = 0 and Tr(M) = 96 across all Ω ∈ ℒ₁₂, giving spec(G) = {(1/2)⁴, 1⁴} and κ = √2.*
4. *(Tier 2b — K = 6, 37.5% DoF: S₆ vs. S*_6.) On α-first S₆, spec(G) = {(1/2)², (3/4)², 1²} on all 8 strips and {(1/2)³, 1³} on all 4 quadrants (both κ = √2); on **β-first S*_6**, M satisfies (M − 8I₆)(M − 12I₆)(M − 16I₆) = 0, Tr = 72, and ‖M‖_F² = 928 across **all 12 lesions**, achieving the sharper three-point spectrum {(1/2)², (3/4)², 1²} (κ = √2) uniformly on strips and quadrants alike.*
5. *(Tier 3 — K = 12, 75% DoF = zero-slack MDS threshold: α-first S₁₂ vs. β-first S*_{12}.)*
   - *Why α-first S₁₂ fails on quadrants (`alpha_vs_beta_quadrant_asymmetry`): because each quadrant hits every logical row a exactly once (4 distinct rows) but concentrates onto only two logical columns b ∈ {b^{(0)}, b^{(1)}} with multiplicity 2 each (Proposition 5.2(2)), S₁₂ = {0, 1, 2} × 𝔽₄ contains both full 4-slot H_Q-cosets {0, 1, 10, 11} and {2, 3, 8, 9} (`quadKerPair`), yielding spec(M_{Ω,S₁₂}) = {0², 8², 16⁸} with 2r²-dimensional nullspace on all 4 quadrants despite spec = {4⁴, 16⁸} and κ = 2 on all 8 strips.*
   - *Optimal all-12 MDS recovery on **S*_{12}** (`gl_tier3_beta12_mds_all12`): for **every one of the 12 lesions** Ω ∈ ℒ₁₂ (all 8 row/column strips **and** all 4 𝔽₂-quadrants),*
     $$(M_{\Omega, S^\star_{12}} - 4 I_{12})(M_{\Omega, S^\star_{12}} - 16 I_{12}) = 0 \quad \text{and} \quad \mathrm{Tr}(M_{\Omega, S^\star_{12}}) = 144,$$
     *forcing spec(G_{Ω,S*_{12}}) = {(1/4)⁴, 1⁸}, **ker = {0}**, and **κ = 2** across all 12 lesions simultaneously — recovering all 12r² active parameters from 12r² surviving synapses in O(12) arithmetic without matrix inversion via Theorem 4.7(2)!*
6. *(Tier 4 — K = 16, S₁₆, 100% DoF.) Intact M_{𝔽₄²,S₁₆} = 16 I₁₆ (κ = 1); any e ≥ 1 erased synapses force dim ker ≥ e.*

*Proof.* Clauses (1)–(4), the S₁₂ strip/quadrant split, and (6) follow from Proposition 5.2 and Theorem 4.7: at q = 0 on S₈, Theorem 4.5 applies independently to {0} × 𝔽₄ and {1} × 𝔽₄, giving two orthogonal 4-slot kernel vectors (`uninterleaved_s8_second_kernel`). For S*_6, S*_8, and S*_{12}, each lesion Ω ∈ ℒ₁₂ partitions 𝔽₄² into four orthogonal 4-slot cosets with erased Gram 4J₄: row strips have cosets α ⊕ β = γ, column strips have cosets ωα ⊕ β = γ (Proposition 5.2(3)), and quadrants have the four H_Q-cosets {0,1,10,11}, {4,5,14,15}, {8,9,2,3}, {12,13,6,7}. Since S*_{12} = 𝔽₄ × {0, 1, 2} is the complement of the fourth β-fiber 𝔽₄ × {3} = {3, 7, 11, 15}, which hits each row-strip coset, each column-strip coset, and each H_Q-coset in **exactly one** slot (Theorem 4.8(2)–(3)), S*_{12} intersects **every** 4-slot coset of **every** lesion Ω ∈ ℒ₁₂ in exactly s = 3 slots! By Theorem 4.7(2), each 3-slot block has eigenvalues {16 − 3·4 = 4^{(1)}, 16^{(2)}}, yielding spec(M_{Ω,S*_{12}}) = {4⁴, 16⁸} and κ = √(16/4) = 2 across all 12 lesions (certified directly over ℤ in `GraecoLatinF4.lean`). ∎

**Remark 5.4 (Exact combinatorial subset counts across (16 choose K)).** By Cosine–Sine unitary complementation, a 12-slot subset S achieves κ = 2 (no full 4-slot lesion coset inside S) iff its 4-slot complement S^c is a transversal of the lesion's 4-slot coset partition:
- Across all $\binom{16}{4} = 1820$ four-slot subsets: **1812/1820** have full rank 4 on all 8 strips (all except the 8 affine-line cosets α ⊕ β = γ and ωα ⊕ β = γ), **1816/1820** on all 4 quadrants (all except the 4 quadrant cosets), and **1808/1820** simultaneously across all 12 lesions (since the 8 + 4 = 12 bad cosets are pairwise distinct).
- Across all $\binom{16}{12} = 1820$ twelve-slot subsets: **24/1820** achieve MDS κ = 2 across all 8 strips (complements are the 4! = 24 Latin transversals of the 4 × 4 grid indexed by (α ⊕ β, ωα ⊕ β)), **256/1820** = 4⁴ achieve full rank (κ = 2) across all 4 quadrants (choosing 3 of 4 slots in each of the 4 quadrant cosets; for general 4-coset partitions of size t = 2^{q-1}·2, $\binom{4}{3}^4 = 256$), and **exact 16/1820** subsets achieve simultaneous κ = 2 MDS recovery across **all 12 lesions** (verified exhaustively in `replay_allq_muofi_gl.py`, with S*_{12} as canonical constructive representative).

---

## 6. Epistemic Dual-Rail Operator Holography (EDROH) and the Idempotent-Floor Monoid

**Definition 6.1 (Epistemic Dual-Rail Hologram & budget-biased physical rails).** An *Epistemic Dual-Rail Hologram* is a pair **W** = (W^+, W^−) ∈ (ℝ^{D×D})² related to its epistemic support rail W^{(s)} ∈ Fix(P) and signed operator rail W^{(d)} ∈ Flip(P) by W^± = W^{(s)} ± W^{(d)} (2W^{(s)} = W^+ + W^−, 2W^{(d)} = W^+ − W^−), with monotone swap P(W^+, W^−) := (W^−, W^+). Admitting P_k ∈ ℝ^{r×r} with certificate floor f ≥ 0 updates W^{(d)} ← W^{(d)} + ℰ_k(P_k) and W^{(s)} ← W^{(s)} + ℰ_k(|P_k| + f **1**_r **1**_r^⊤). Because bipolar ±1 carriers Γ̃_{α,β} oscillate in sign (with entry sum ∑_{a,b} Γ̃_{α,β}(a, b) = 2^q (−1)^{⟨α,β⟩₂}), nonnegativity holds directly on **decoded fiber rails** w^±_k := Σ̂_k ± P̂_k = 𝒟_k(W^±) ≥ 0, and on **physical synaptic rails** via the common-mode budget baseline (since |Σ_k ± P_k| ≤ 2Σ_k and |(ℰ_k(e_u e_v^⊤))_{I,J}| = 1/D):
$$W^\pm_{\mathrm{phys}} := \frac{2B}{D}\mathbf{1}_D \mathbf{1}_D^\top + W^\pm \ge 0 \qquad \left(\forall \sum_{k} \|\Sigma_k\|_1 \le B\right),$$
whose uniform baseline cancels automatically in the differential operator readout W^+_phys − W^−_phys = 2W^{(d)} and is subtracted entrywise from surviving synapses prior to individual rail or lesion decoding.

**Theorem 6.2 (Exact EDROH epistemic & multi-write collision laws; `edroh_rail_geometry`, `edroh_t0_and_zero_rule_separation`, `collisionDefect_nonneg_and_single`, `collisionDefect_pos_iff_opposite_signs`, `silent_cancellation_caught`, `list_defect_eq_two_min_pos_neg`).**
1. *(Decoded fiber nonnegativity & zero-negation swap.) For all s, p ∈ ℤ, decode(encode(s, p)) = (2s, 2p), |p| ≤ s implies w^+ = s + p ≥ 0 and w^− = s − p ≥ 0, and P(w^+, w^−) = (w^−, w^+) maps (2s, 2p) ↦ (2s, −2p) with zero arithmetic negations (dec(P) = 0 [11]).*
2. *(T₀ pointed safety & resolved-zero separation.) UNK = (0, 0) decodes to (0, 0), whereas for any f > 0, admitting a ∈ ℤ via (|a| + f, a) gives nonnegative fiber rails, zero floor-adjusted defect, and 0_R = (f, f) ≠ (0, 0).*
3. *(Exact multi-write `CON` defect formula.) For **every** finite write sequence **a** = [a₁, …, a_m] ∈ ℤ^m, let M_+(**a**) = ∑_{a_i > 0} a_i and M_−(**a**) = ∑_{a_i < 0} (−a_i). Then*
   $$\sum_{i=1}^m |a_i| - \left|\sum_{i=1}^m a_i\right| = 2 \min\!\big(M_+(\mathbf{a}),\, M_-(\mathbf{a})\big) \ge 0,$$
   *which is strictly positive if and only if M_+(**a**) > 0 and M_−(**a**) > 0 (catching silent cancellation b = −a ≠ 0 with defect 2|a| ≥ 2).*

*Proof.* (1)–(2) Immediate from (s+p) ± (s−p) ∈ {2s, 2p} and |p| ≤ s. (3) Inductively ∑|a_i| = M_+ + M_− and ∑a_i = M_+ − M_− with M_+, M_− ≥ 0 (`list_pos_neg_decomp`). If M_+ ≥ M_−, |M_+ − M_−| = M_+ − M_− so (M_+ + M_−) − (M_+ − M_−) = 2M_− = 2 min(M_+, M_−); if M_+ < M_−, |M_+ − M_−| = M_− − M_+ so the difference is 2M_+ = 2 min(M_+, M_−). Positivity holds iff min(M_+, M_−) > 0 iff both M_+ > 0 and M_− > 0. ∎

Finally, if two already-activated summaries (s₁, p₁) and (s₂, p₂) each carry floor f > 0, naive addition accumulates 2f on the support rail. Subtracting the duplicate floor upon merging active states yields an exact commutative monoid:

**Theorem 6.3 (Idempotent-floor multi-write summary monoid; `idemFloor_monoid_and_defect`, `idemFloor_assoc`).** *For any floor f > 0, define on ℤ × ℤ:*
$$(s_1, p_1) \star_f (s_2, p_2) := \big(s_1 + s_2 - f \cdot \mathbf{1}_{s_1 > 0 \,\wedge\, s_2 > 0},\; p_1 + p_2\big), \qquad \Delta_f(s, p) := s - |p| - f \cdot \mathbf{1}_{s > 0}.$$
*Then (0, 0) (`UNK`) is the two-sided identity, ⋆_f is commutative on ℤ² and associative on all valid summaries {u : u₁ = 0 ∨ u₁ ≥ f}, repeated zero admissions satisfy (f, 0) ⋆_f (f, 0) = (f, 0) ≠ (0, 0) with Δ_f(f, 0) = 0, and every activated state (M_+ + M_− + f, M_+ − M_−) (M_+, M_− ≥ 0) satisfies Δ_f = 2 min(M_+, M_−) in a single readout.*

*Proof.* If u₁ = 0, 1_{0>0 ∧ v₁>0} = 0 gives (0,0) ⋆_f v = v; symmetry of s₁ + s₂ and s₁ > 0 ∧ s₂ > 0 gives commutativity; for u₁, v₁ ≥ f > 0, u₁ + v₁ − f ≥ f > 0, so both associations of three active states subtract 2f and equal (u₁ + v₁ + w₁ − 2f, u₂ + v₂ + w₂), while cases with one or more (0,0) reduce to two-element merges. Since M_+ + M_− + f ≥ f > 0, Δ_f(M_+ + M_− + f, M_+ − M_−) = (M_+ + M_−) − |M_+ − M_−| = 2 min(M_+, M_−). ∎

---

## 7. Scope, and Companion Dynamic Sequel

- **No violation of the #10 scoped no-go.** Theorem 7.1 of [10] remains intact (Remark 3.3).
- **Strict DoF conservation.** Lossless superposition respects M ≤ D² (Theorem 4.3(3)); 25%-lesion recovery requires K ≤ 12 slots (attained across **all 12 lesions** on S*_{12}, Theorem 5.3(5)), and EDROH uses 2D² scalars.
- **Static atlas vs. dynamic execution & non-backpropagative circuit learning.** This paper establishes the static algebraic, erasure-coding, and epistemic foundation. Unpacking-free native execution of Clifford and non-Clifford phase-polynomial words, optimal Q = m(q + D_t) deep boundary identification via Reed–Muller degree peeling, and the single-Hadamard mixing dichotomy are proved and mechanized in companion sequel #16 (`weyl-chart-boundary-identification` [18]).

---

## 8. Mechanization and Verification

### 8.1 Core-only Lean 4 mechanization (`lean/wcatlas/`)

The Lean 4 library `WCAtlas` is pinned to toolchain `leanprover/lean4:v4.35.0` with **zero external dependencies** (core Lean 4 only; no mathlib, no `sorry`, no `native_decide`, no custom `axiom` declarations, and **no `Classical.choice`**). Across five modules, `WCAtlas` comprises **112 public theorems**: **43 completely axiom-free**, **21 using only `[propext]`**, and **48 within `[propext, Quot.sound]`** (`lean/wcatlas/axcheck.log`):

1. `WCAtlas.CohomologyXY` (18 theorems) — bar-complex polarization & completeness, 8-class central-extension partition, separation from im(β), and symbolic all-m proofs of H¹(V₄; ℤ/2^m_χ) completeness, exponent-2 relations (`e_and_d_order_two_all_m`), coordinate uniqueness (`twisted_h1_coordinates_unique_all_m`), and pointwise `connecting_d_eq_cWC_all_m`;
2. `WCAtlas.SubstrateBridge` (14 theorems) — projector lattice, `actD4_group_action`, `d8_idempotent_unique_identity`, `meet_hom_to_d8_trivial`, `walsh_pauli_dictionary`, axiom-free `signedEquivariance`, `rhoWC_exact_factor_set`, and `gamma1_complete_on_mat2`;
3. `WCAtlas.AllQWeylClifford` (49 theorems) — all-q D₈^{∘q}, MUOFI biorthogonality, strip localization, **all-q affine erasure coset Gram & inversion-free block recovery** (`wcEntry_chirp_cancel_all_q`, `wc_affine_erasure_gram_all_q`, `blockExactRecover_law`), and **simultaneous all-q β-first J-coset round-robin optimality** (`bdot_glOmega_adj_all_q`, `betaRoundRobin_bij_all_q`, `betaFiber_row_col_transversal_all_q`, `betaPass_quadrant_transversal_all_q`);
4. `WCAtlas.GraecoLatinF4` (19 theorems) — 𝔽₄ field, exact quadrant row hit `= 1`, `f4_omega_self_adjoint_and_slope`, `uninterleaved_s8_second_kernel`, `alpha_vs_beta_quadrant_asymmetry`, and all-12 lesion spectral theorems culminating in **`gl_tier3_beta12_mds_all12`** and **`gl_tier2_beta_prefixes_optimal_all12`**;
5. `WCAtlas.EpistemicDualRail` (12 theorems) — symbolic `Int` proofs of EDROH geometry, T₀ floor separation, `list_defect_eq_two_min_pos_neg`, `idemFloor_monoid_and_defect`, and `idemFloor_assoc`.

### 8.2 Independent exact-arithmetic replays (`verification/`)

Three standalone stdlib-only scripts (`int` and `fractions.Fraction`, frozen `*_RESULTS.out`, ALL PASS): `replay_cohomology_substrate.py` (2¹⁶ bar complex, all-m Z¹ uniqueness, `signedEquivariance`, Mat₂ bridge), `replay_allq_muofi_gl.py` (q = 1..6 MUOFI/GL_q, 60 affine FWHT erasures, Faddeev–LeVerrier polynomials including S*_{12} all-12 κ = 2, and exhaustive 1808/1820 & 16/1820 subset counts), and `replay_edroh_dual_rail.py` (3,906 multi-write histories, idempotent-floor monoid, W^±_phys ≥ 0, and 0-bit erasure recovery).

---

## 9. Authorship and Provenance

This release is an AI-collaborative sequel to [10] within Won Chul Yang's Dual-Rail Carrier Program. The foundational dual-rail carrier definitions, T₀ epistemic closure framework, negation-complexity filtration, socle-differential carry theory, receptor trichotomy, and twisted-tower cohomology class δ_m(d_m) = xy are the author's published work [2–6, 8–12]; the Weyl–Clifford central-extension bridge, χ_σ-corrected Walsh equivariance, all-q affine coset FWHT recovery, β-first J-coset Graeco-Latin lesion theory, EDROH synthesis, core-only Lean 4 library `WCAtlas`, exact-arithmetic replay suite, and manuscript were developed collaboratively with AI assistance, with the Lean 4 kernel (`v4.35.0`, `[propext, Quot.sound]`) serving as the acceptance gate for all mechanized claims. Corrections are invited.

---

## References

[1] J. Haruna, *Homological origin of transversal implementability of logical diagonal gates in quantum CSS codes*, arXiv:2602.14499 (v2, 2026). https://arxiv.org/abs/2602.14499

[2] W. C. Yang, *The Cohomological Price of NOT*, 2026. GitHub: https://github.com/ycmath/cohomological-price-of-not, doi:10.5281/zenodo.21774597

[3] W. C. Yang, *Finite-Energy Epistemic Logic with Conservative Pointed Extension and Negation Geometry*, 2026. GitHub: https://github.com/ycmath/finite-energy-epistemic-logic, doi:10.5281/zenodo.21800031

[4] W. C. Yang, *The Price of NOT on D4*, 2026. GitHub: https://github.com/ycmath/price-of-not-on-d4, doi:10.5281/zenodo.21800033

[5] W. C. Yang, *T₀ Is a Maximal Clone on the Three-Element Domain: A Self-Contained, Machine-Verified Słupecki-Style Argument*, 2026. GitHub: https://github.com/ycmath/t0-coatom-ternary, doi:10.5281/zenodo.21866478

[6] W. C. Yang, *The Resolved-Face Crown of the Dual-Rail Carrier: Self-Dual Completeness, the Exact Count, and One-Constant Completion*, 2026. GitHub: https://github.com/ycmath/dual-rail-crown, doi:10.5281/zenodo.21866741

[7] A. Adem, R. J. Milgram, *Cohomology of Finite Groups*, 2nd ed., Grundlehren Math. Wiss. 309, Springer, 2004. doi:10.1007/978-3-662-06280-7

[8] W. C. Yang, *No Genuine Degree-Three De Morgan Cohomology of the Dual-Rail Carrier, in Either Characteristic*, 2026. GitHub: https://github.com/ycmath/demorgan-degree-three-no-go, doi:10.5281/zenodo.21868927

[9] W. C. Yang, *Carry and Associator Decouple by Bidegree: the Socle Differential of the Dual-Rail Carrier*, 2026. GitHub: https://github.com/ycmath/carry-bidegree-decoupling, doi:10.5281/zenodo.21869439

[10] W. C. Yang, *The Dual-Rail Carry and the Bockstein Obstructions of CSS Codes Are Distinct Siblings: a Scoped No-Go*, 2026. GitHub: https://github.com/ycmath/carry-qec-distinct-siblings, doi:10.5281/zenodo.21869871

[11] W. C. Yang, *The Carrier R-Flip: One Degree-One, 2-Primary Obstruction with Three Faces*, 2026. GitHub: https://github.com/ycmath/carrier-r-flip, doi:10.5281/zenodo.21870654

[12] W. C. Yang, *The Carrier's Internal 2-Adic Tower Is Split-Positive: Levelwise Obstruction Values Without a Persistent Class*, 2026. GitHub: https://github.com/ycmath/gamma-tower-split-positive, doi:10.5281/zenodo.21871946

[13] N. D. Belnap, *A useful four-valued logic*, in: J. M. Dunn, G. Epstein (eds.), Modern Uses of Multiple-Valued Logic, Reidel, 1977, pp. 5–37. doi:10.1007/978-94-010-1161-7_2

[14] L. R. Welch, *Lower bounds on the maximum cross correlation of signals*, IEEE Trans. Inform. Theory 20 (1974), 397–399. doi:10.1109/TIT.1974.1055219

[15] T. A. Plate, *Holographic reduced representations*, IEEE Trans. Neural Networks 6 (1995), 623–641. doi:10.1109/72.377968

[16] A. R. Calderbank, E. M. Rains, P. W. Shor, N. J. A. Sloane, *Quantum error correction via codes over GF(4)*, IEEE Trans. Inform. Theory 44 (1998), 1369–1387. doi:10.1109/18.681315

[17] K. S. Brown, *Cohomology of Groups*, Grad. Texts in Math. 87, Springer, 1982. doi:10.1007/978-1-4684-9327-6

[18] W. C. Yang, *Native Phase-Polynomial Execution, Optimal Deep Boundary Identification, and the Single-Hadamard Mixing Dichotomy on the Flat Weyl Operator Chart*, Dual-Rail Carrier Program Companion #16 (2026). GitHub: https://github.com/ycmath/weyl-chart-boundary-identification, doi:10.5281/zenodo.24722581

Series hub: https://github.com/ycmath/dual-rail-carrier-program
