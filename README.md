# From the Twisted Carry Defect to the Weyl–Clifford Operator Atlas: Central-Extension Realization, 𝔽₄ Graeco-Latin Interleaving, and Epistemic Dual-Rail Holography

**Won Chul Yang** — public edition v1.0 (2026) *(AI-collaborative release)*

DOI: [10.5281/zenodo.24722511](https://doi.org/10.5281/zenodo.24722511)

Part of the [Dual-Rail Carrier Program](https://github.com/ycmath/dual-rail-carrier-program) — the series hub (map, citation DAG, DOIs, release standards). Companion #15, direct sequel to [#10 (`carry-qec-distinct-siblings`, DOI: `10.5281/zenodo.21869871`)](https://doi.org/10.5281/zenodo.21869871) and paired with dynamic sequel [#16 (`weyl-chart-boundary-identification`, DOI: `10.5281/zenodo.24722581`)](https://doi.org/10.5281/zenodo.24722581).

Release #10 proved a scoped no-go separating the carrier's degree-one carry tower from CSS-code Bockstein towers, uncovered the transient sign-twisted connecting class **δ_m(d_m) = xy ∈ H²(V₄; 𝔽₂)** (Theorem 5.3), and explicitly deferred positive combinatorial/Pauli-Clifford substrate correspondences to future work (§9). This release establishes that positive substrate correspondence and its static operator-frame, erasure-coding, and dual-rail epistemic consequences in full:

- **Complete H²(V₄; 𝔽₂) classification & symbolic all-m twisted H¹/δ_m laws**: coboundary-invariant squaring and commutator functionals prove universal polarization and cocycle completeness across Z²(V₄; 𝔽₂), partitioning the 8 central extensions of V₄ by C₂ into the 4 abelian Bocksteins im(β) = ⟨x², y²⟩ (one C₂³ and three C₄ × C₂, containing β(χ) = x² + y²) and 4 non-abelian extensions outside im(β) (three D₈ and one Q₈). Symbolically for **all m ≥ 1**, every normalized twisted 1-cocycle over ℤ/2^m_χ decomposes uniquely onto ⟨e_m, d_m⟩ ≅ C₂ ⊕ C₂ (with exact exponent-2 and parameter-uniqueness laws), and the lifted twisted coboundary of d_m divides by 2^m to equal **c_WC(g, h) = y(g)x(h)** pointwise on all 16 pairs of V₄ × V₄.
- **Combinatorial projector, χ_σ-corrected Walsh equivariance & Weyl–Clifford D₈ substrate bridge**: diagonal projectors P_u ∈ Mat₂(ℤ) realize D4's meet ∧_k as matrix multiplication, σ as I₂ − P_u, and rail swap P as X₁-conjugation; whereas every multiplicative meet-homomorphism (D4, ∧_k) → D₈ collapses to +I₂, Walsh reflections R_u = I₂ − 2P_u map {UNK, CON} → {±I₂} and {FAL, TRU} → {±Z₁}, satisfy exact **χ_σ-corrected Walsh equivariance** **R_{g·u} = (−1)^{y(g)} ρ_WC(g) R_u ρ_WC(g)^⊤** across V₄ × D4, and lift via ρ_WC(x, y) = X₁^x Z₁^y : V₄ → D₈ with factor set c_WC to upgrade 2D commuting symmetric operators to full 4D MUB-flat completeness on Mat₂(ℝ).
- **All-q extraspecial 2₊^{1+2q} = D₈^{∘q} MUOFI, affine coset FWHT block recovery & simultaneous all-q β-first optimality**: symbolically for **all q ≥ 0** (m = 2^q, D = mr), symplectic twisting Ω_q yields center {±I}, κ(Φ) = 1 zero-crosstalk operator superposition up to 100% DoF (4^q r² = D²) via the twisted algebra ℝ^{(−1)^{c_{WC,q}}}[V₄^q] ≅ Mat_{2^q}(ℝ), optimal mutual-unbiasedness entrywise flatness 1/D², and universal subgroup strip localization onto b = 0 and a = 0. Symbolically for **all q ≥ 1**, any affine erasure E = t + L (H = L^⊥, h = |H|) cancels quadratic carrier chirps and block-diagonalizes the 4^q × 4^q surviving Gram matrix into decoupled H-cosets admitting **matrix-inversion-free O(s) scalar-corrected FWHT recovery** whenever s < h slots per coset are active; symbolically for **all q ≥ 2**, the Graeco-Latin interleaver π_{GL,q}(a, b) = (a ⊕ b, a ⊕ T_q(b)) paired with **β-first J_q-coset round-robin slot ordering** (`betaRoundRobin`, 4 passes of 4^{q−1} slots over J_q = ⟨e_q, T_q^⊤ e_q⟩) achieves simultaneous prefix optimality across all 2^{q+1} row/column strips (up to K ≤ 4^q − 2^q) and all 4 MSB 𝔽₂-quadrants (up to K ≤ 3 · 4^{q−1}).
- **𝔽₄-affine Graeco-Latin interleaver, α/β quadrant asymmetry & all-12-lesion κ = 2 MDS recovery**: at m = 4 (q = 2, (𝔽₄, +) ≅ V₄, ω³ = 1, ω^⊤ = ω), π_GL(a, b) = (a + b, a + ωb) achieves across all 12 contiguous 25% tile lesions (4 row strips, 4 column strips, 4 𝔽₂-quadrants): **κ = 1** at K = 4 (S_iso; 1808/1820 subsets full-rank on all 12 lesions), **κ = √2** at K = 8 (uniform {1/2⁴, 1⁴}) and K = 6 (S*_6 uniform 3-point {1/2², 3/4², 1²} across all 12 lesions; α-first S₆ {1/2², 3/4², 1²} on strips vs {1/2³, 1³} on quadrants), and at the zero-slack MDS threshold **K = 12**: α-first S₁₂ achieves **κ = 2** on all 8 strips vs a 2r²-dimensional kernel on quadrants, whereas the **β-first J-coset prefix S*_12** achieves **zero-nullspace MDS recovery with κ = 2 ({1/4⁴, 1⁸}) simultaneously across all 12 lesions** (one of the exact **16/1820** subsets achieving simultaneous all-12 κ = 2 recovery).
- **Epistemic Dual-Rail Operator Holography (EDROH) & idempotent-floor multi-write monoid**: pairing W^{(s)} ∈ Fix(P) with W^{(d)} ∈ Flip(P) yields decoded fiber rail nonnegativity (plus common-mode budget-biased physical synaptic nonnegativity W^±_phys ≥ 0), T₀-safe separation of UNK from resolved zero 0_R via positive certificate floor, zero-negation global polarity inversion via rail swap P (dec(P) = 0), exact multi-write CON collision defect **∑|a_i| − |∑a_i| = 2 min(M_+, M_−)**, and an associative commutative **idempotent-floor summary monoid** preventing floor accumulation across repeated admissions.

## Contents

```
paper/            the paper (md + ASCII LaTeX + 3-pass PDF, complete proofs)
lean/wcatlas/     Lean 4 development (core only; no mathlib):
    WCAtlas/CohomologyXY.lean       H²(V₄;𝔽₂) completeness + symbolic all-m H¹ & c_WC (18 thms)
    WCAtlas/SubstrateBridge.lean    projector lattice, signedEquivariance, D₈, Mat₂ (14 thms)
    WCAtlas/AllQWeylClifford.lean   all-q MUOFI, affine coset FWHT & β-first GL_q (49 thms)
    WCAtlas/GraecoLatinF4.lean      𝔽₄ interleaver, α/β asymmetry & S*_12 all-12 MDS (19 thms)
    WCAtlas/EpistemicDualRail.lean  EDROH, 2 min(M_+,M_-) & idempotent-floor monoid (12 thms)
    axcheck.lean / axcheck.log      frozen per-theorem #print axioms audit (112 thms)
verification/     independent replays (Python, stdlib only) + frozen outputs:
    replay_cohomology_substrate.py  H² table, all-m Z¹/c_WC, signedEquivariance, Mat₂
    replay_allq_muofi_gl.py         q=1..6 MUOFI/GL_q, FWHT recovery, S*_12 & (16 choose K)
    replay_edroh_dual_rail.py       EDROH laws, 3,906 multi-writes, W^+-_phys & 25% erasure
```

## Verification status

- **Lean**: core Lean 4 only (toolchain pinned `leanprover/lean4:v4.35.0`), no `mathlib`, no `native_decide`, no `sorry`, no `axiom` declarations, **no `Classical.choice`**. **112 theorems**: **43 axiom-free**, **21 within `[propext]`**, **48 within `[propext, Quot.sound]`**. See `lean/wcatlas/axcheck.log`.
- **Replays**: three standalone stdlib-only scripts (`int` and `fractions.Fraction`), ALL PASS (frozen `*_RESULTS.out`).
- **PDF**: compiled with three `pdflatex` passes from ASCII-clean `paper/paper.tex`; zero undefined references, zero overfull boxes, zero `??` tokens.

To rebuild the Lean layer:

```
cd lean/wcatlas
lake build
lake env lean axcheck.lean
```

## Scope

Resolves the positive substrate correspondence deferred in Release #10 §9 via degree-two central extensions δ_m(d_m) = [c_WC] ∈ H²(V₄; 𝔽₂) without altering Release #10 Theorem 7.1's degree-one scoped no-go. Dimension conservation (M ≤ D²; 2D² scalars in EDROH) is strictly respected. Dynamic unpacking-free phase-polynomial execution, optimal m(q + D_t) deep boundary identification, and the single-Hadamard mixing dichotomy are developed in companion sequel #16 (`weyl-chart-boundary-identification`).

## Companion releases

- *Native Phase-Polynomial Execution, Optimal Deep Boundary Identification, and the Single-Hadamard Mixing Dichotomy on the Flat Weyl Operator Chart*:
  https://github.com/ycmath/weyl-chart-boundary-identification (DOI: 10.5281/zenodo.24722581) — dynamic execution & learning sequel (#16).
- *The Dual-Rail Carry and the Bockstein Obstructions of CSS Codes Are Distinct Siblings: a Scoped No-Go*:
  https://github.com/ycmath/carry-qec-distinct-siblings (DOI: 10.5281/zenodo.21869871) — direct parent release (#10).
- *The Carrier R-Flip: One Degree-One, 2-Primary Obstruction with Three Faces* (series capstone):
  https://github.com/ycmath/carrier-r-flip (DOI: 10.5281/zenodo.21870654) (#11).
- *The Carrier's Internal 2-Adic Tower Is Split-Positive: Levelwise Obstruction Values Without a Persistent Class*:
  https://github.com/ycmath/gamma-tower-split-positive (DOI: 10.5281/zenodo.21871946) (#12).
- *Carry and Associator Decouple by Bidegree: the Socle Differential of the Dual-Rail Carrier*:
  https://github.com/ycmath/carry-bidegree-decoupling (DOI: 10.5281/zenodo.21869439) (#9).
- *No Genuine Degree-Three De Morgan Cohomology of the Dual-Rail Carrier, in Either Characteristic*:
  https://github.com/ycmath/demorgan-degree-three-no-go (DOI: 10.5281/zenodo.21868927) (#8).
- *The Resolved-Face Crown of the Dual-Rail Carrier: Self-Dual Completeness, the Exact Count, and One-Constant Completion*:
  https://github.com/ycmath/dual-rail-crown (DOI: 10.5281/zenodo.21866741) (#6).
- *The Price of NOT on D4* (Paper II):
  https://github.com/ycmath/price-of-not-on-d4 (DOI: 10.5281/zenodo.21800033) (#4).
- *Finite-Energy Epistemic Logic with Conservative Pointed Extension and Negation Geometry* (Paper I):
  https://github.com/ycmath/finite-energy-epistemic-logic (DOI: 10.5281/zenodo.21800031) (#3).
- *The Cohomological Price of NOT*:
  https://github.com/ycmath/cohomological-price-of-not (DOI: 10.5281/zenodo.21774597) (#2).

## Authorship & provenance

Won Chul Yang (`wcy0969@gmail.com`), independent researcher (AI-collaborative release). The carrier foundations, T₀ pointed-zero framework, negation-complexity laws, socle-differential carry, receptor trichotomy, and twisted-tower class δ_m(d_m) = xy are the author's published programme; the Weyl–Clifford central-extension bridge, χ_σ-corrected Walsh equivariance, all-q affine coset FWHT recovery, β-first J-coset Graeco-Latin lesion theory, EDROH synthesis, Lean 4 library `WCAtlas`, exact replay suite, and manuscript were developed collaboratively with AI assistance, with the Lean 4 kernel (`v4.35.0`, `[propext, Quot.sound]`) as the acceptance gate. Corrections are invited.

## License

- Lean artifacts and scripts: Apache-2.0 (`LICENSE`)
- Text (paper, README): CC BY 4.0 (`LICENSE-text`)
