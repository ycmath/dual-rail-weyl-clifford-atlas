# From the Twisted Carry Defect to the Weyl–Clifford Operator Atlas: Central-Extension Realization, $\mathbb F_4$ Graeco-Latin Interleaving, and Epistemic Dual-Rail Holography

Won Chul Yang<br>
Independent Researcher, Republic of Korea<br>
[wcy0969@gmail.com](mailto:wcy0969@gmail.com)

Public edition v1.0 (2026)<br>
Companion Release 15 of the Dual-Rail Carrier Program<br>
Concept DOI [10.5281/zenodo.24722511](https://doi.org/10.5281/zenodo.24722511)

## Abstract

The sign action of the Klein four-group on cyclic groups of order $2^m$ gives two generators of degree-one cohomology with different lifting behavior. One lifts at every level. For the other, we identify the connecting cocycle $c_{\mathrm{WC}}(g,h)=y(g)x(h)$, in dual coordinates $x,y$, with the factor set of the real Weyl operators. The squaring signatures of the three cyclic subgroups distinguish all eight central extension classes and locate this dihedral extension outside the image of the ordinary Bockstein. On the dual-rail carrier, diagonal projectors realize the knowledge lattice, and their Walsh reflections transform under the projective Weyl action with an explicit sign character.

Tensor powers of this representation give an orthonormal basis of the real matrix algebra and an isometric encoding of matrix-valued coefficients. For an affine erasure, the surviving Gram matrix splits into blocks indexed by cosets of the annihilator of the erased directions. Each block admits recovery by one signed sum whenever the active slots form a proper subset of the coset. A Graeco-Latin interleaver and a common ordering balance these occupancies simultaneously for row strips, column strips, and binary quadrants. On the four-by-four array, twelve active slots can be recovered from the twelve surviving tiles with condition number two for every such erasure. Finally, pairing a support coefficient with a signed coefficient separates an unoccupied slot from an admitted zero and measures sign cancellation exactly. The accompanying formalization contains 112 core Lean 4 theorems.

**Keywords:** group cohomology, Weyl operators, affine erasures, Graeco-Latin interleaving, dual-rail logic, formal verification.

**MSC 2020:** 20J06 (Primary); 81P15, 94B60, 03B53, 68V20 (Secondary).

<a id="sec-intro"></a>

## 1. Introduction

The four elements of Belnap's logic record the presence or absence of two independent pieces of evidence [\[13\]](#ref-belnap). In the carrier $\mathrm{D4}=\{\mathrm{UNK},\mathrm{FAL},\mathrm{TRU},\mathrm{CON}\}=\mathbb{F}_2^2$, exchange of the rails $P$ and simultaneous complementation $\sigma$ generate $V_4$. Write $x,y$ for the dual coordinates. The character $\chi=x+y$ is the socle differential of the resolved block $W_2=\mathbb{F}_2\{\mathrm{TRU},\mathrm{FAL}\}$ \[[9](#ref-socle), [11](#ref-rflip)\]. It detects an obstruction even for a wire exchange of negation cost zero, since $\mathrm{carry}(P)=1$ and $\mathrm{dec}(P)=0$ [\[11\]](#ref-rflip).

This distinction arises in the pointed clone $T_0=\operatorname{Pol}(\{0\})$ and the real decomposition $\mathbb{R}^2=\operatorname{Fix}(P)\oplus\operatorname{Flip}(P)$ \[[3](#ref-paper1), [5](#ref-coatom)\]. Other results on the same carrier include the resolved-face law $\nu(f)=\mathrm{dec}(f)$ \[[2](#ref-cohprice), [4](#ref-paper2)\], one-constant completion of the self-dual crown [\[6\]](#ref-crown), and rigidity in degree three [\[8\]](#ref-degthree). The absence of length-three uniserial $\mathbb{F}_2[V_4]$-modules leads to the split-positive internal tower $K_m=(\mathbb{Z}/2^m)^2$ [\[12\]](#ref-gammatower).

Haruna's lifting problem for transversal diagonal gates in CSS codes is governed by Bockstein obstructions [\[1\]](#ref-haruna). Yang compared that problem with the carrier under six axioms (A–F) for a degree-one homology correspondence [\[10, Theorem 7.1\]](#ref-sibling). With trivial coefficients, the image of either generator of $V_4$ in $\mathbb{Z}/2^m$ lies in $\{0,2^{m-1}\}$. Thus reduction to $\mathbb{F}_2$ is zero for $m\ge2$, although $\beta(\chi)=\chi^2=x^2+y^2\ne0$. With the sign action of $\chi$, the persistent class $e_m=[(1,1)]$ has $\delta_m(e_m)=0$, and the class $d_m=[(2^{m-1},0)]$ satisfies $d_{m+1}\mapsto0$ and $\delta_m(d_m)=xy$ [\[10, Theorems 5.1 and 5.3\]](#ref-sibling). The six axioms exclude a degree-one identification with a persistent nonzero CSS obstruction.

The question left in [\[10, §9\]](#ref-sibling) is which operators realize the transient obstruction. Sections [2](#sec-cohom) and [3](#sec-substrate) identify a representative of $xy$ with the sign in the Weyl multiplication law. The resulting matrix basis raises the question of which coordinates can be recovered after a specified set of entries is erased. Section [4](#sec-allq) answers this for affine erasures in terms of coset occupancy. Section [5](#sec-f4) computes the exact spectra for twelve erasures of a four-by-four array. Section [6](#sec-edroh) applies the same decoder to the support and signed components of the dual rail.

<a id="sec-cohom"></a>

## 2. Central extensions and the twisted connecting map

### 2.1 Squaring on the cyclic subgroups

Write $V_4=\{1,P,\sigma,\sigma P\}$ with coordinates $g=(x(g),y(g))$, so $P=(1,0)$, $\sigma=(0,1)$ and multiplication is componentwise addition $\oplus$ in $\mathbb{F}_2$. The nonzero characters are $x=\chi_P$, $y=\chi_\sigma$ and $\chi=x\oplus y$. With trivial coefficients the inhomogeneous bar differentials are [\[17, Ch. IV\]](#ref-brown)

$$
\begin{aligned}
 (\delta^1 f)(g,h)&=f(g)\oplus f(h)\oplus f(gh),\\
 (\delta^2 c)(g,h,k)&=c(h,k)\oplus c(gh,k)\oplus c(g,hk)\oplus c(g,h).
\end{aligned}
$$

We use unnormalized cochains. Since $\dim C^1=4$ and $\ker\delta^1=\operatorname{Hom}(V_4,\mathbb{F}_2)$ has dimension two, $|B^2|=4$. Imposing $f(1)=0$ gives $\dim C^1_{\mathrm{norm}}=3$ and $|B^2_{\mathrm{norm}}|=2$. The ring $H^*(V_4;\mathbb{F}_2)=\mathbb{F}_2[x,y]$ gives $\dim H^2=3$ [\[7, Chs. II–III\]](#ref-adem). Thus $\dim C^2=16$, $\dim Z^2=5$, and $|Z^2|=32$. Representatives of $x^2,xy,y^2$ are $x(g)x(h),x(g)y(h),y(g)y(h)$, respectively. The order of the arguments in the cochain $c_{\mathrm{WC}}(g,h)=y(g)x(h)$ will matter.

<a id="def-sqcomm"></a>

**Definition 2.1 (Cyclic restriction signature).**

For $c\in C^2(V_4;\mathbb{F}_2)$ put

$$
\operatorname{sq}_c(g)=c(g,g)\oplus c(1,1),\qquad
 \operatorname{comm}_c(g,h)=c(g,h)\oplus c(h,g).
$$

The *cyclic restriction signature* is $\operatorname{resSig}(c)=(\operatorname{sq}_c(P),\operatorname{sq}_c(\sigma),\operatorname{sq}_c(\sigma P))$.

<a id="prop-polar"></a>

**Proposition 2.2 (Coboundary invariance and polarization).**

Let $g,h\in V_4$.

(i) For every $f\in C^1(V_4;\mathbb{F}_2)$, $\operatorname{sq}_{\delta^1 f}(g)=0$ and $\operatorname{comm}_{\delta^1 f}(g,h)=0$. Thus $\operatorname{sq}$, $\operatorname{comm}$ and $\operatorname{resSig}$ induce linear maps on $H^2(V_4;\mathbb{F}_2)$.

(ii) Every $c\in Z^2(V_4;\mathbb{F}_2)$ satisfies $\operatorname{sq}_c(gh)=\operatorname{sq}_c(g)\oplus\operatorname{sq}_c(h)\oplus\operatorname{comm}_c(g,h)$.

(iii) The product $(z,g)(z',h)=(z\oplus z'\oplus c(g,h),gh)$ makes $E_c=\mathbb{F}_2\times V_4$ a central extension of $V_4$ by $\mathbb{F}_2$, with identity $(c(1,1),1)$. A lift of $g$ squares to $(c(1,1)\oplus\operatorname{sq}_c(g),1)$. Lifts of $g,h$ commute if and only if $\operatorname{comm}_c(g,h)=0$.

*Proof.*

Since $g^2=1$, $(\delta^1 f)(g,g)=f(1)=(\delta^1 f)(1,1)$. Since $gh=hg$, $\delta^1 f$ is symmetric. Linearity in $c$ proves (i). For (ii) and (iii), write $\epsilon=c(1,1)$. Substitution of $(1,1,h)$ and $(g,1,1)$ in the cocycle equation gives $c(1,h)=c(g,1)=\epsilon$. The same equation is associativity of the displayed product. The kernel elements $z_t=(\epsilon\oplus t,1)$ are central, with $z_0$ the identity. For $u=(z,g)$ we have $u^2=z_{\operatorname{sq}_c(g)}$, so $u^4=z_0$ and every element is invertible. The projection onto $V_4$ has kernel $\{z_0,z_1\}$. Comparing $uv$ and $vu$ gives $vu=z_{\operatorname{comm}_c(g,h)}uv$. Consequently $(uv)^2=z_{\operatorname{comm}_c(g,h)}u^2v^2$. Taking the kernel coordinate proves the polarization formula. ∎

Table [1](#tab-extensions) lists the invariants by extension class. Writing each triple as a binary word makes the commutator coordinate and the three restrictions directly comparable.

<a id="tab-extensions"></a>

**Table 1.** Central extension classes in the basis $x^2,xy,y^2$. The signatures are ordered by $P,\sigma,\sigma P$. The last column counts elements of order four.

| Class | $(a,b,d)$ | $\operatorname{resSig}$ | $\operatorname{comm}_c(P,\sigma)$ | Group | Count |
| --- | --- | --- | --- | --- | --- |
| $0$ | $000$ | $000$ | $0$ | $C_2^3$ | $0$ |
| $x^2$ | $100$ | $101$ | $0$ | $C_4\times C_2$ | $4$ |
| $y^2$ | $001$ | $011$ | $0$ | $C_4\times C_2$ | $4$ |
| $x^2+y^2$ | $101$ | $110$ | $0$ | $C_4\times C_2$ | $4$ |
| $xy$ | $010$ | $001$ | $1$ | $D_8$ | $2$ |
| $x^2+xy$ | $110$ | $100$ | $1$ | $D_8$ | $2$ |
| $xy+y^2$ | $011$ | $010$ | $1$ | $D_8$ | $2$ |
| $x^2+xy+y^2$ | $111$ | $111$ | $1$ | $Q_8$ | $6$ |

<a id="thm-h2class"></a>

**Theorem 2.3 (Central extensions of the Klein four-group).**

The cyclic restrictions classify extensions with fixed kernel and quotient.

(i) The map $\operatorname{resSig}:H^2(V_4;\mathbb{F}_2)\to\mathbb{F}_2^3$ is a linear isomorphism. It takes $[a x^2+bxy+d y^2]$ to $(a,d,a\oplus b\oplus d)$. Its inverse takes $(r_P,r_\sigma,r_{\sigma P})$ to $[r_Px^2+(r_P\oplus r_\sigma\oplus r_{\sigma P})xy+r_\sigma y^2]$.

(ii) $c_{\mathrm{WC}}=y\smile x$ satisfies $c_{\mathrm{WC}}\oplus(x\smile y)=\delta^1 f_{\sigma P}$, where $f_{\sigma P}(g)=x(g)y(g)$.

(iii) The image of the ordinary Bockstein is the hyperplane $\langle x^2,y^2\rangle=\ker(\operatorname{comm}_{P,\sigma})$ given by $b=0$. It consists of the split class and three classes with group $C_4\times C_2$, including $\beta(\chi)=[x^2+y^2]$.

(iv) The complementary coset $b=1$ consists of three dihedral classes and one quaternion class. In particular $[c_{\mathrm{WC}}]=[xy]\notin\operatorname{im}(\beta)$. The coordinates and signatures are given in Table [1](#tab-extensions).

*Proof.*

The signatures of $x^2,y^2,xy$ are $(1,0,1),(0,1,1),(0,0,1)$. Solving for their coefficients gives (i). Completeness also follows directly on cocycles. If the signature is zero, polarization makes lifts of $P,\sigma$ commute and their squares are the identity. These lifts extend to a group section $g\mapsto(f(g),g)$. Its multiplication law gives $c(g,h)=f(g)\oplus f(h)\oplus f(gh)$, so the kernel consists exactly of coboundaries. Expanding $(x(g)\oplus x(h))(y(g)\oplus y(h))$ proves (ii). For a character $\lambda$ take its lift with values $0,1$ in $\mathbb{Z}/4$. Its ordinary coboundary is $2\lambda(g)\lambda(h)$, so $\beta(\lambda)=\lambda^2$ and $\beta(ax+dy)=ax^2+dy^2$. Evaluation of the commutator on $(P,\sigma)$ gives $b$. Abelianity can therefore be tested on these two generators and the central kernel.

Each nonzero signature entry contributes two elements of order four, by Proposition [2.2](#prop-polar). In the abelian case exponent two gives $C_2^3$, and exponent four gives $C_4\times C_2$ by the classification of finite abelian groups. In the nonabelian case of weight one, choose lifts of the two independent quotient involutions with square one. They generate the group since their commutator is $z_1$, and their product has order four. These are the dihedral relations. For weight three, two independent lifts satisfy $u^2=v^2=z_1$ and $vuv^{-1}=u^{-1}$. These are the quaternion relations, and the group has order eight. This proves (iii) and (iv). ∎

The module ladder $K_2=(\mathbb{Z}/4)^2$ provides a different use of degree-one data [\[12\]](#ref-gammatower). Under $\varphi(P)=P$ and $\varphi(\sigma)=P\sigma$, the character $x$ of $K_1$ pulls back to the carry $\chi$ on $W_2$ [\[9\]](#ref-socle). Indeed $\varphi^*x=x\oplus y$, $\varphi^*y=y$ and $\varphi^*(xy)=xy\oplus y^2$. The group of the extension selected by $c_{\mathrm{WC}}$ is nonabelian.

### 2.2 The connecting cocycle at each level

Put $A_m=(\mathbb{Z}/2^m)_\chi$, with $g\cdot a=(-1)^{\chi(g)}a$, and use $\delta^0 c(g)=g\cdot c-c$. The reduction $A_{m+1}\to A_m$ has kernel $2^m A_{m+1}\cong\mathbb{F}_2$ with trivial action. Let $\delta_m$ be the resulting connecting map. We use the same symbols for cocycles and their classes when the distinction is clear [\[10, §5\]](#ref-sibling).

<a id="thm-allm"></a>

**Theorem 2.4 (Coordinates and pointwise lifting obstruction).**

Let $m\ge1$, $p=2^{m-1}$, $A_m=\mathbb{Z}/(2p)$ and $A_{m+1}=\mathbb{Z}/(4p)$ with the indicated actions. Set $e_m(g)=\chi(g)$ and $d_m(g)=p\,x(g)$.

(i) Every normalized twisted cocycle $f$, written with values in $\{0,\ldots,2p-1\}$, has the unique decomposition

$$
f(g)\equiv c_e e_m(g)+c_d d_m(g)+(\delta^0c)(g)\pmod{2p},
 \qquad (c_e,c_d,c)\in\{0,1\}^2\times\mathbb{Z}/p\mathbb{Z} .
$$

Here $c_e=f(\sigma)\bmod2$, $c_d=\mathbf{1}_{f(\sigma P)=p}$ and $c=(p-\lfloor f(\sigma)/2\rfloor)\bmod p$. There are $4p$ cocycles. The identities $2e_m=\delta^0(p-1)$ and $2d_m=0$ hold modulo $2p$, and $H^1(V_4;A_m)=\langle[e_m],[d_m]\rangle\cong C_2\oplus C_2$.

(ii) Lift $d_m,e_m$ by the same integer formulas to $A_{m+1}$. For all sixteen ordered pairs $(g,h)$ one has

$$
(\delta_\chi\widetilde{d}_m)(g,h)=2p\,y(g)x(h)=2^m c_{\mathrm{WC}}(g,h)
 \quad\text{in }A_{m+1},\qquad \delta_\chi\widetilde{e}_m=0.
$$

Thus $\delta_m(d_m)=[xy]$ and $\delta_m(e_m)=0$.

*Proof.*

The equality $\chi(gh)=\chi(g)+(-1)^{\chi(g)}\chi(h)$ in integers proves the assertion for $\widetilde{e}_m$ and shows $e_m$ is a cocycle. For $d_m$, the integer expression for its twisted coboundary is

$$
p x(g)+(-1)^{\chi(g)}p x(h)-p x(gh)
       =2p\bigl(x(g)-\chi(g)\bigr)x(h).
$$

It vanishes modulo $2p$. Modulo $4p$ its residue is $2p\,y(g)x(h)$, since $x(g)-\chi(g)\equiv y(g)\pmod2$. Its support consists of $\{\sigma,\sigma P\}\times\{P,\sigma P\}$. Division in the kernel by $2p$ and Theorem [2.3](#thm-h2class)(ii) give (ii).

For (i), the two generator orders in the cocycle law yield $f(\sigma P)=f(P)-f(\sigma)=f(\sigma)-f(P)$ in $A_m$. Thus $f(\sigma P)\in\{0,p\}$ and $f(P)=f(\sigma)+f(\sigma P)$. If $f(\sigma)=2k+c_e$, then $-2c\equiv2k\pmod{2p}$ has exactly one solution modulo $p$, namely $c=-k\bmod p$. Since $(\delta^0 c)(g)=-2c\,\chi(g)$, the displayed decomposition now agrees at $\sigma,\sigma P,P$ and at the identity. Conversely each parameter triple gives a cocycle. Its values at $\sigma P$ and $\sigma$ recover $c_d,c_e,c$ in that order. Finally $-2(p-1)\chi(g)\equiv2e_m(g)$ and $2p\,x(g)\equiv0$ modulo $2p$. Uniqueness makes the two nonzero classes independent, so each has order two. Reduction sends $e_{m+1}$ to $e_m$ and $d_{m+1}$ to zero. ∎

**Correction (Coboundary sign).**

In the proof of the coordinate formula the degree-zero differential is $\delta^0 c(g)=g\cdot c-c=-2c\,\chi(g)$. With this convention, used in `WCAtlas`, the exponent relation is $2e_m=\delta^0(p-1)$ and the coordinate is $c=-k\bmod p$. The opposite sign in the earlier proof was inconsistent with these two formulas.

<a id="sec-substrate"></a>

## 3. Walsh reflections and the dihedral realization

On the real rail plane $\mathbb{R}^2=\mathbb{R}\{e_+,e_-\}$ [\[3, §2.5\]](#ref-paper1), set

$$
I_2=\begin{pmatrix}1&0\\0&1\end{pmatrix},\quad
 X_1=\begin{pmatrix}0&1\\1&0\end{pmatrix},\quad
 Z_1=\begin{pmatrix}1&0\\0&-1\end{pmatrix},\quad
 \widetilde{H}_2=\begin{pmatrix}1&1\\1&-1\end{pmatrix}=\sqrt{2}\,H_2 .
$$

For $u=(u_+,u_-)\in\mathrm{D4}$ define $P_u=\operatorname{diag}(u_+,u_-)$ and $R_u=I_2-2P_u$. Rail exchange is $P(u_+,u_-)=(u_-,u_+)$ and complementation is $\sigma(u_+,u_-)=(1-u_+,1-u_-)$. Write $\rho_{\mathrm{WC}}(g)=X_1^{x(g)}Z_1^{y(g)}$. Figure [1](#fig-cohom-bridge) locates this section of the dihedral extension in the cohomology calculation.

<a id="fig-cohom-bridge"></a>

**Figure 1.** The cohomological bifurcation and its realization on two rails. The ordinary Bockstein and the transient twisted class lie on opposite sides of the commutator partition. The section $g\mapsto X_1^{x(g)}Z_1^{y(g)}$ has factor set $c_{\mathrm{WC}}$. Multiplication of its four representatives by $\widetilde{H}_2$ gives the indicated basis. [Vector figure in the PDF](paper.pdf#page=5)

| Coefficient tower | Connecting class | Position in $H^2(V_4;\mathbb F_2)$ |
|---|---|---|
| Trivial action on $\mathbb Z/2^m$, reduction zero for $m\ge2$ | $\beta(\chi)=x^2+y^2$ | $\operatorname{comm}_c(P,\sigma)=0$ gives $C_2^3$ and three $C_4\times C_2$ classes. |
| Sign action, $H^1=\langle e_m,d_m\rangle\cong C_2\oplus C_2$ | $\delta_m(e_m)=0$, $\delta_m(d_m)=[c_{\mathrm{WC}}]=[xy]$ | $\operatorname{comm}_c(P,\sigma)=1$ gives three $D_8$ classes and one $Q_8$ class. |

On the operator side, $u\mapsto R_u=I_2-2P_u$ sends $\mathrm{D4}$ onto $\{\pm I_2,\pm Z_1\}$. Adjoining $\rho_{\mathrm{WC}}(P)=X_1$ gives $D_8=\{\pm\rho_{\mathrm{WC}}(g)\}$. Its four section representatives give $\Gamma_g=\widetilde H_2\rho_{\mathrm{WC}}(g)$ spanning $\operatorname{Mat}_2(\mathbb R)$.

<a id="thm-projdict"></a>

**Theorem 3.1 (Projector lattice and signed Walsh equivariance).**

The projector and reflection representations have the following properties.

(i) The assignment $u\mapsto P_u$ is a bijection onto the diagonal projectors in $\operatorname{Mat}_2(\mathbb{Z})$ and satisfies

$$
\begin{aligned}
 P_u^2&=P_u, & P_uP_v&=P_{u\wedge_k v}, &
 P_u+P_v-P_uP_v&=P_{u\vee_k v},\\
 I_2-P_u&=P_{\sigma(u)}, & X_1P_u X_1^\top&=P_{P(u)} .
\end{aligned}
$$

Every multiplicative meet-homomorphism $(\mathrm{D4},\wedge_k)\to D_8$ is constant with value $+I_2$.

(ii) The map $u\mapsto R_u$ identifies $(\mathrm{D4},\oplus)$ with $\{\pm I_2,\pm Z_1\}$. It sends $\mathrm{UNK},\mathrm{CON}$ to $+I_2,-I_2$ and $\mathrm{FAL},\mathrm{TRU}$ to $+Z_1,-Z_1$, respectively. For $g\in V_4$ and $u\in\mathrm{D4}$,

$$
R_{g\cdot u}=(-1)^{y(g)}\rho_{\mathrm{WC}}(g)R_u\rho_{\mathrm{WC}}(g)^\top,
 \qquad y(g)=\chi_\sigma(g).
$$

(iii) $H_2X_1H_2^\top=Z_1$ and $H_2Z_1H_2^\top=X_1$.

*Proof.*

A diagonal entry of an idempotent is zero or one. Bitwise multiplication, inclusion–exclusion, complementation and exchange of entries give the five projector identities. In a group $M^2=M$ implies $M=I_2$ after multiplication by $M^{-1}$. Each image of a meet-homomorphism is idempotent.

The diagonal entries of $R_u$ are $(-1)^{u_+},(-1)^{u_-}$. This gives the four stated images and changes bitwise addition into multiplication. Conjugation by $X_1$ exchanges the signs. Conjugation by $Z_1$ fixes both signs, while complementing $u$ reverses both. Hence the formula holds for $P,\sigma$ and their product, as conjugations are insensitive to scalar signs. Finally $\widetilde{H}_2 X_1\widetilde{H}_2=2Z_1$ and $\widetilde{H}_2 Z_1\widetilde{H}_2=2X_1$ by matrix multiplication. ∎

<a id="thm-d8bridge"></a>

**Theorem 3.2 (Factor set and completeness on the matrix plane).**

The projective section gives a full matrix basis.

(i) For $g,h\in V_4$, $\rho_{\mathrm{WC}}(g)\rho_{\mathrm{WC}}(h)=(-1)^{c_{\mathrm{WC}}(g,h)}\rho_{\mathrm{WC}}(gh)$. The signed matrices form $D_8$, with center $\{\pm I_2\}$ and squares $(+I_2,+I_2,-I_2)$ over $(P,\sigma,\sigma P)$.

(ii) A linear representation of $V_4$ by commuting real symmetric two-by-two matrices has span of dimension at most two. The four matrices $\Gamma_g=\widetilde{H}_2\rho_{\mathrm{WC}}(g)$ have entries in $\{\pm1\}$ and satisfy

$$
\langle\Gamma_g,\Gamma_h\rangle_F=4\delta_{gh},\qquad
 \sum_{g\in V_4}\langle\Gamma_g,M\rangle_F\Gamma_g=4M
 \quad(M\in\operatorname{Mat}_2(\mathbb{Z})).
$$

In particular they span $\operatorname{Mat}_2(\mathbb{R})$.

*Proof.*

Commuting $Z_1^{y(g)}$ past $X_1^{x(h)}$ contributes $(-1)^{y(g)x(h)}$. The signed representatives are eight distinct matrices. $X_1Z_1$ has order four, and conjugation by $X_1$ inverts it. A signed representative commutes with both $X_1$ and $Z_1$ precisely when $x=y=0$. This proves (i), including the squares. For (ii), commuting real symmetric matrices have a common orthonormal eigenbasis. In the example $(P,\sigma)\mapsto(X_1,-I_2)$ their span consists of the matrices $aI_2+bX_1$ and excludes $Z_1,X_1Z_1$. In the order $1,P,\sigma,\sigma P$ the four unscaled carriers are

$$
\begin{pmatrix}1&1\\1&-1\end{pmatrix},\quad
 \begin{pmatrix}1&1\\-1&1\end{pmatrix},\quad
 \begin{pmatrix}1&-1\\1&1\end{pmatrix},\quad
 \begin{pmatrix}1&-1\\-1&-1\end{pmatrix}.
$$

Their entrywise inner products give the asserted Gram matrix. Division by two gives an orthonormal basis of the four-dimensional real matrix space. Expansion in this basis proves the reconstruction identity, including its integral specialization. ∎

<a id="rem-compat"></a>

**Remark 3.3 (Degree of the correspondence).**

The obstruction in Yang's degree-one comparison concerns a persistent class under axioms A–F [\[10, Theorem 7.1\]](#ref-sibling). Here the transient $d_m$ enters the operator construction only through its image $\delta_m(d_m)\in H^2(V_4;\mathbb{F}_2)$. This degree shift accounts for the compatibility of Theorems [2.4](#thm-allm) and [3.2](#thm-d8bridge) with that obstruction.

<a id="sec-allq"></a>

## 4. Operator coordinates and affine erasures

### 4.1 The tensor-power basis

Let $q\ge0$, $V=\mathbb{F}_2^q$ and $m=2^q$. We identify $V_4^q$ with $V^2$ and use the binary dot product $\langle \alpha,\beta\rangle_2=\bigoplus_j\alpha_j\beta_j$. For $u_i=(\alpha_i,\beta_i)$ put

$$
c_{\mathrm{WC},q}(u_1,u_2)=\langle \beta_1,\alpha_2\rangle_2,\qquad
 \Omega_q(u_1,u_2)=\langle \beta_1,\alpha_2\rangle_2\oplus\langle \beta_2,\alpha_1\rangle_2.
$$

<a id="thm-extra"></a>

**Theorem 4.1 (The signed Weyl group).**

For every $q\ge0$, $c_{\mathrm{WC},q}$ is a cocycle. The group $\mathbb{F}_2\times_{c_{\mathrm{WC},q}}V^2$ has order $2^{1+2q}$, identity $(0,0,0)$, square $(s,\alpha,\beta)^2=(\langle \alpha,\beta\rangle_2,0,0)$ and nondegenerate commutator form $\Omega_q$. Its center is $\{(0,0,0),(1,0,0)\}\cong\{\pm I\}$. For $q\ge1$ it is the extraspecial central product $D_8^{\circ q}$ of plus type $2_+^{1+2q}$. At $q=0$ the group is $C_2$.

*Proof.*

Bilinearity gives $c(u,v)+c(u+v,w)=c(v,w)+c(u,v+w)$, where $c=c_{\mathrm{WC},q}$. Hence $(s,u)(t,v)=(s+t+c(u,v),u+v)$ is associative, with the stated identity and square. The fourth power is the identity, so inverses exist. Reversing the factors gives commutator $\Omega_q(u,v)$. Pairing $u$ with $(e_j,0)$ and $(0,e_j)$ detects $\beta_j$ and $\alpha_j$, respectively, so the radical is zero. This proves the center formula, also for $q=0$. Within each nonempty coordinate pair the two standard lifts are involutions whose product squares to the central sign. They generate a copy of $D_8$. Distinct coordinate copies commute, share precisely that sign, and generate the whole group. Their central product has order $8^q/2^{q-1}=2^{1+2q}$, proving the plus-type description. ∎

Let $p\ge0$, $r=2^p$ and $D=mr$. For a power of two $n$ write $H_n$ for the normalized Walsh matrix, $(H_n)_{ij}=n^{-1/2}(-1)^{\langle i,j\rangle_2}$. On the coordinate basis of $\mathbb{R}^m$ define $X_\alpha e_b=e_{b\oplus\alpha}$ and $Z_\beta e_b=(-1)^{\langle b,\beta\rangle_2}e_b$. For $k=(\alpha,\beta)$ set

$$
\Gamma_k=H_m X_\alpha Z_\beta,\qquad
 \widetilde{\Gamma}_k(a,b)=\sqrt m\,\Gamma_k(a,b)
     =(-1)^{\langle a,b\oplus\alpha\rangle_2\oplus\langle b,\beta\rangle_2}.
$$

These are the normalized and sign-valued carriers, respectively. The sign-valued convention was used for $\Gamma_g$ in Section [3](#sec-substrate). Partition a $D\times D$ matrix $W$ into $m^2$ tiles $W_{[a,b]}$ of size $r$. The synthesis and analysis maps for slot $k$ are

$$
\mathcal{E}_k(P)=m^{-1/2}\Gamma_k\otimes(H_r P H_r^\top),\qquad
 \mathcal{D}_k(W)=H_r^\top\left(m^{-1/2}\sum_{a,b}\Gamma_k(a,b)W_{[a,b]}\right)H_r .
$$

Write $\Phi((P_k)_k)=\sum_k\mathcal{E}_k(P_k)$ and $\Phi_S$ for its restriction to an active slot set $S$. All inner products on matrix spaces are Frobenius.

<a id="lem-charsum"></a>

**Lemma 4.2 (Character orthogonality).**

For $q\ge0$ and $w\in\mathbb{F}_2^q$, $\sum_{x\in\mathbb{F}_2^q}(-1)^{\langle x,w\rangle_2}=2^q\delta_{w,0}$.

*Proof.*

The sum factors as $\prod_{j=1}^q(1+(-1)^{w_j})$. The product is $2^q$ if every coordinate vanishes and is zero otherwise. The empty product is one. ∎

<a id="thm-muofi"></a>

**Theorem 4.3 (Operator-fiber isometry and entrywise flatness).**

For $q,p\ge0$, the preceding maps have the following properties.

(i) $\widetilde{\Gamma}_k^\top\widetilde{\Gamma}_k=2^q I_m$ and $\sum_{a,b}\widetilde{\Gamma}_j(a,b)\widetilde{\Gamma}_k(a,b)=4^q\delta_{jk}$, where $\delta_{jk}=\delta_{\alpha_j,\alpha_k}\delta_{\beta_j,\beta_k}$. Thus $\mathcal{D}_j\mathcal{E}_k(P)=\delta_{jk}P$, $\kappa(\Phi_S)=1$ for $1\le |S|\le4^q$, and $4^q r^2=D^2$. The signed group algebra satisfies

$$
\mathbb{R}^{(-1)^{c_{\mathrm{WC},q}}}[V_4^q]\cong\operatorname{Mat}_m(\mathbb{R}).
$$

For $q\ge1$, a representation on $\mathbb{R}^m$ by commuting symmetric matrices has span of dimension at most $2^q<4^q$.

(ii) Every canonical carrier $B_{k,u,v}=\mathcal{E}_k(e_u e_v^\top)$ has $|(B_{k,u,v})_{I,J}|^2=1/D^2$, also after any permutation of entries. This is the smallest possible maximum squared entry of a unit Frobenius-norm matrix [\[14\]](#ref-welch).

(iii) If $\Psi:\mathbb{R}^M\to\mathbb{R}^{D\times D}$ is linear and $M>D^2$, then $\dim\ker\Psi\ge M-D^2\ge1$.

*Proof.*

The matrices $H_m,X_\alpha,Z_\beta$ are orthogonal by Lemma [4.2](#lem-charsum) and the definitions. This gives the column Gram of $\widetilde{\Gamma}_k$. In the product of two sign entries the two copies of $\langle a,b\rangle_2$ cancel. Summing the remaining character over $a,b$ gives $4^q\delta_{jk}$ by the same lemma. The factors $m^{-1/2}$ and the orthogonality of $H_r$ now give $\mathcal{D}_j\mathcal{E}_k=\delta_{jk}I$. The map $\mathcal{D}_j$ is the Frobenius adjoint of $\mathcal{E}_j$. Thus $\Phi_S$ is an isometry. The assignment $[u]\mapsto X_\alpha Z_\beta$ respects twisted multiplication, since commuting $Z_\beta$ past $X_{\alpha'}$ contributes $(-1)^{\langle \beta,\alpha'\rangle_2}$. Left multiplication by $H_m$ preserves linear independence, so these $m^2$ images form a basis of $\operatorname{Mat}_m(\mathbb{R})$. The ordinary group algebra $\mathbb{R}[V_4^q]\cong\mathbb{R}^{4^q}$ diagonalizes by characters. A commuting symmetric representation on $\mathbb{R}^m$ has a common eigenbasis and hence span of dimension at most $m$.

Each entry of $m^{-1/2}\Gamma_k$ has modulus $1/m$, and each entry of $H_r e_u e_v^\top H_r^\top$ has modulus $1/r$. Their product is $1/D$. The squared entries of a unit vector in this matrix space sum to one, so their maximum is at least $1/D^2$. This proves (ii), and rank–nullity proves (iii). ∎

The bases $\{B_{k,u,v}\}$ and $\{e_I e_J^\top\}$ are therefore mutually unbiased in the real Frobenius space. We call the synthesis and analysis pair the *mutually unbiased operator-fiber isometry* (MUOFI).

<a id="rem-hrr"></a>

**Remark 4.4 (Comparison with holographic reduced representations).**

In holographic reduced representations and their Fourier variants [\[15\]](#ref-plate), the conventional $K-1$ interference estimate concerns mean squared readout error. If unbinding recovers the target exactly in isolation and the other $K-1$ contributions are centered, pairwise uncorrelated and of unit mean squared norm, expanding the squared norm gives $\mathbb E\|\hat p_1-p_1\|_2^2=K-1\ge1$ for $K\ge2$. Theorem [4.3](#thm-muofi) establishes vanishing inter-channel inner products for every payload up to $K=4^q$.

### 4.2 Strip localization and Graeco-Latin interleaving

<a id="thm-stripobs"></a>

**Theorem 4.5 (Subgroup strip obstruction).**

For $q\ge1$ and $\alpha,a,b\in V$,

$$
\sum_{\beta\in V}\widetilde{\Gamma}_{\alpha,\beta}(a,b)
     =(-1)^{\langle a,\alpha\rangle_2}2^q\delta_{b,0},\qquad
 \sum_{\alpha\in V}\widetilde{\Gamma}_{\alpha,0}(a,b)=2^q\delta_{a,0}.
$$

Thus a strip of relative size $2^{-q}$ can support a nonzero combination of uninterleaved carriers.

*Proof.*

In the first sum the $\beta$-character vanishes upon summation unless $b=0$, in which case the common factor is $(-1)^{\langle a,\alpha\rangle_2}$. In the second let $c=b\oplus\alpha$ and apply Lemma [4.2](#lem-charsum) to $\sum_c(-1)^{\langle a,c\rangle_2}$. Erasing the indicated strip annihilates the corresponding sum of distinct basis elements. ∎

For $q\ge2$, decompose $V$ into two-bit blocks, with one final three-bit block if $q$ is odd. Define $T_q$ blockwise by

$$
(b_0,b_1)\longmapsto(b_1,b_0\oplus b_1),\qquad
 (b_0,b_1,b_2)\longmapsto(b_2,b_0\oplus b_2,b_1).
$$

These are multiplications by primitive elements in $\mathbb{F}_4$ and $\mathbb F_8$, of orders three and seven, respectively (their polynomials are $z^2+z+1$ and $z^3+z+1$). Both $T_q$ and $I+T_q$ are invertible. With $S_q=(I+T_q)^{-1}$ define

$$
\begin{aligned}
 \pi_{\mathrm{GL},q}(a,b)&=(a\oplus b,a\oplus T_q b)=(p_0,r_0),\\
 \pi_{\mathrm{GL},q}^{-1}(p_0,r_0)&=(p_0\oplus S_q(p_0\oplus r_0),S_q(p_0\oplus r_0)).
\end{aligned}
$$

Write $\Pi_{\mathrm{GL},q}$ for this permutation of whole tiles, and $\mathcal R_\Omega$ for restriction to surviving positions $\Omega$. A readout from an erased array extends the observations by zero on the erased coordinates before applying the adjoint decoder.

<a id="thm-allqgl"></a>

**Theorem 4.6 (Graeco-Latin transversals and strip recovery).**

For $q\ge2$ the two maps above are mutual inverses. Each physical row $\{p_0=c\}$ and column $\{r_0=c\}$ meets each logical row and each logical column once. For $S_{\mathrm{iso},q}=V\times\{0\}$, erasing any one such strip leaves $(2^q-1)2^q$ tiles. The normalized slot Gram and exact recovery formula are

$$
G_{\Omega,S_{\mathrm{iso},q}}=\frac{2^q-1}{2^q}I_{2^q},\qquad
 \hat P_k=\frac{2^q}{2^q-1}\mathcal{D}_k(\Pi_{\mathrm{GL},q}^{-1}W_{\mathrm{surv}}).
$$

In particular $\kappa=1$.

*Proof.*

Adding the output coordinates gives $(I+T_q)b$ and then $a=p_0\oplus b$. This gives a unique preimage for each output. On either strip, $b$ is free and $a$ runs through $V$ as $b\oplus c$ or $T_q b\oplus c$. For $j=(\alpha,0),k=(\alpha',0)$ the entry product on the strip is $(-1)^{\langle a,\alpha\oplus\alpha'\rangle_2}$. Its sum is $m\delta_{jk}$. Subtracting from the intact sign Gram $m^2 I$ and dividing by $m^2$ gives the displayed Gram. The internal tile transform is orthogonal, so applying the adjoint and dividing by the scalar recovers each tile. ∎

### 4.3 Affine erasures and the order of activation

On $V^2$ we use the sum of the two coordinate dot products. Unless specified otherwise, $G$ denotes the normalized Gram matrix of the surviving slot columns. We take $\kappa$ to be the ratio of the largest to the smallest singular value of the restricted synthesis map, with value $\infty$ for a noninjective restriction.

<a id="thm-affinefwht"></a>

**Theorem 4.7 (Affine coset Gram matrix and scalar recovery).**

Let $q\ge0$ and let $E=t\oplus L\subseteq V^2$ be an affine erasure.

(i) For any two slots $j,k$,

$$
\widetilde{\Gamma}_j(a,b)\widetilde{\Gamma}_k(a,b)=(-1)^{\langle (a,b),j\oplus k\rangle_2}.
$$

Write $L=\operatorname{im}\varphi$ for an injective linear map $\varphi:\mathbb{F}_2^d\to V^2$. Its adjoint $\psi$ satisfies $\langle \varphi(u),w\rangle_2=\langle u,\psi(w)\rangle_2$. Then $H=L^\perp=\ker\psi$, $h=|H|=2^{2q-d}$, and the unnormalized erased Gram is

$$
E_{t\oplus L}(j,k)=
 \begin{cases}
  2^d(-1)^{\langle t,j\oplus k\rangle_2},&\psi(j)=\psi(k),\\
  0,&\psi(j)\ne\psi(k).
 \end{cases}
$$

The $4^q$ slots thus split into $2^d$ mutually orthogonal blocks $C_\gamma=\psi^{-1}(\gamma)$, each of size $h$. For a row graph $a=L_0 b\oplus c$, $d=q$, $h=2^q$, and $\psi(\alpha,\beta)=L_0^\top\alpha\oplus\beta$. For a most-significant-bit (MSB) quadrant, $d=2q-2$ and $h=4$.

(ii) In a nonempty block with $s$ active slots put $v_i=(-1)^{\langle t,j_i\rangle_2}$ and $J=vv^\top$. Then $hG_C=hI_s-J$, or $4^q I_s-2^dJ$ in the unnormalized Gram. For coefficients $x_i$ let $b_i=h x_i-v_i M$ with $M=\sum_{i=1}^s v_i x_i$. If $s<h$,

$$
\begin{aligned}
 \sum_{r=1}^s v_r b_r&=(h-s)M,\\
 x_i&=\frac{1}h\left(b_i+\frac{v_i\sum_r v_r b_r}{h-s}\right)
     =\frac{1}{4^q}\left(y_i+\frac{v_i\sum_r v_r y_r}{h-s}\right),
 \qquad y_i=2^d b_i .
\end{aligned}
$$

The correction costs $O(s)$ arithmetic operations per scalar fiber. The reciprocal smallest singular value is $\sqrt{h/(h-s)}$. The block condition number equals this quantity for $s\ge2$ and equals one for $s=1<h$. At $s=h$ the kernel is the line spanned by $v$.

*Proof.*

The sign in each carrier is the product of the common factor $(-1)^{\langle a,b\rangle_2}$ and the character with frequency $j$. The common factor squares to one. Summing the product on $t\oplus L$ leaves the factor $(-1)^{\langle t,j\oplus k\rangle_2}$ times the sum over $u\in\mathbb{F}_2^d$ of $(-1)^{\langle u,\psi(j)\oplus\psi(k)\rangle_2}$. Lemma [4.2](#lem-charsum) gives (i). The rank of $\psi$ is $d$, since $\varphi$ has rank $d$. For the graph use $\varphi(b)=(L_0b,b)$. An MSB quadrant fixes two independent bits of the physical coordinates, so its direction has codimension two under an invertible interleaver.

Subtracting the erased Gram from the intact Gram $4^q I$ gives the stated block after division by $2^d$. Multiplying each equation $b_i=h x_i-v_iM$ by $v_i$ and summing proves the recovery identity, since $v_i^2=1$. Equivalently, $(h-s)b_i+v_i\sum_r v_r b_r=h(h-s)x_i$. One signed sum and one update per index suffice. After removal of the common chirp, the adjoint readouts are Walsh coefficients of the zero-extended array. A fast Walsh–Hadamard transform (FWHT) computes them before the block corrections. On $\langle v\rangle$, $G_C$ has eigenvalue $1-s/h$. On $v^\perp$, of dimension $s-1$, it has eigenvalue one. These multiplicities give the singular-value claims and the full-coset kernel. ∎

<a id="thm-betarr"></a>

**Theorem 4.8 (Simultaneously optimal prefixes).**

Let $q\ge2$. The following ordering works for every translated strip and every MSB quadrant of $\pi_{\mathrm{GL},q}$.

(i) The row-strip graph $a=b\oplus c$ has syndrome $\alpha\oplus\beta=\gamma$. The column-strip graph $a=T_q b\oplus c$ has syndrome $T_q^\top\alpha\oplus\beta=\gamma$.

(ii) Each $\beta$-fiber $F_\beta=V\times\{\beta\}$ meets each coset of either strip partition once. Its unique $\alpha$ is $\gamma\oplus\beta$ or $(T_q^\top)^{-1}(\gamma\oplus\beta)$, respectively.

(iii) Let $e_q$ represent the MSB functional and set

$$
J_q=\langle e_q,T_q^\top e_q\rangle,\qquad
 H_Q=\langle(e_q,e_q),(e_q,T_q^\top e_q)\rangle .
$$

Both spaces have order four. The subgroup $H_Q$ is the annihilator of $L_Q=\{(a,b):\langle a\oplus b,e_q\rangle_2=\langle a\oplus T_q b,e_q\rangle_2=0\}$. The ordering visits one $\beta$ from each coset of $J_q$ per pass and sweeps every $\alpha$ for that $\beta$. The bijection $\mathrm{betaRoundRobin}_q:\mathbb{F}_2^2\times\mathbb{F}_2^{q-2}\to V$ indexes the four passes. Each contains $2^{q-2}$ fibers or $4^{q-1}$ slots and meets each quadrant coset once.

For every prefix of length $K$, the maximum occupancy is the minimum possible in both partitions. Write $t=\lceil K/N\rceil$, where $(N,h)=(2^q,2^q)$ for the $2^{q+1}$ strips and $(N,h)=(4^{q-1},4)$ for the four quadrants. Recovery is injective through $K=N(h-1)$, namely $4^q-2^q$ and $3\cdot4^{q-1}=(3/4)4^q$ respectively. For $1\le K\le N(h-1)$ the optimal condition number and inverse norm are

$$
\kappa(K)=
 \begin{cases}1,&t=1,\\ \sqrt{h/(h-t)},&2\le t<h,\end{cases}
 \qquad
 \|(\mathcal R_\Omega\Pi_{\mathrm{GL},q}\Phi_S)^\dagger\|_2
   =\sqrt{h/(h-t)} .
$$

Here $\dagger$ denotes the Moore–Penrose inverse.

*Proof.*

Solving the physical row and column equations gives the two graphs. The graph computation of Theorem [4.7](#thm-affinefwht) gives their syndromes. Since $I$ and $T_q^\top$ are invertible, a choice of $\beta$ and $\gamma$ gives exactly the $\alpha$ in (ii). During any complete fiber each strip coset receives one slot. A partial fiber visits distinct cosets.

The vectors $e_q,T_q^\top e_q$ are independent over $\mathbb{F}_2$, since $T_q^\top$ and $I+T_q^\top$ are invertible. The two generators of $H_Q$ represent the two defining functionals of $L_Q$ and are independent. This gives $H_Q=L_Q^\perp$. Projection onto $\beta$ is an isomorphism $H_Q\to J_q$. Choose representatives $r$ of $V/J_q$ and enumerate the four elements $j_s$ of $J_q$. The map $(s,r)\mapsto r\oplus j_s$ is a bijection. On a fixed quadrant coset the four $\beta$-values run once through one coset of $J_q$. The choice of $s$ singles out one of them and its unique $\alpha$. Each pass therefore visits every quadrant coset once.

In each partition the occupancies differ by at most one at every prefix. The pigeonhole principle gives $\max_C |C\cap S|\ge\lceil K/N\rceil$ for every $K$-slot set. If $t=1$, every occupied block is the same scalar $1-1/h$. For $2\le t<h$, a block of occupancy at least two supplies a unit eigenvalue and the smallest eigenvalue for the balanced prefix is $1-t/h$. Any less balanced choice can only decrease that minimum. For $K>N(h-1)$ some block is full. The spectral and threshold claims now follow from Theorem [4.7](#thm-affinefwht). ∎

**Correction (Singleton blocks).**

The earlier condition-number formulas $\sqrt{2^q/(2^q-\lceil K/2^q\rceil)}$ for strips and $\sqrt{4/(4-\lceil K/4^{q-1}\rceil)}$ for quadrants give the inverse norm throughout the stated ranges. They give the singular-value ratio once a block has at least two active slots. On a prefix with at most one slot per coset the surviving map is a scaled isometry, as in Theorem [4.6](#thm-allqgl).

<a id="sec-f4"></a>

## 5. The four-by-four Graeco-Latin array

### 5.1 Tile coordinates and the quadrant cosets

Set $m=4$ and identify $0,1,2,3$ with $0,1,\omega,\omega^2$ in $\mathbb{F}_4=\mathbb{F}_2[\omega]/(\omega^2+\omega+1)$. Thus $\omega^3=1$ and $(\mathbb{F}_4,+)\cong V_4$ [\[16\]](#ref-crss). A slot $(\alpha,\beta)$ has integer label $4\alpha+\beta$ in this enumeration. In this section $(p,q)$ denotes the physical tile address.

<a id="def-pigl"></a>

**Definition 5.1 (Graeco-Latin tile interleaver).**

For tile size $r\ge1$ and $D=4r$, use any internal transform $U_r\in O(r)$ in place of $H_r$. For $r=2^p$, choosing $U_r=H_r$ gives the squared entry modulus $1/D^2$. Define

$$
\pi_{\mathrm{GL}}(a,b)=(a+b,a+\omega b),\qquad
 \pi_{\mathrm{GL}}^{-1}(p,q)=(\omega^2 p+\omega q,\omega(p+q)),\qquad
 \Phi_{\mathrm{GL}}=\Pi_{\mathrm{GL}}\circ\Phi .
$$

Figure [2](#fig-f4-gl-lesions) shows the two coordinate systems. The entries of the first grid are the inverse addresses $\pi_{\mathrm{GL}}^{-1}(p,q)$. The letters in the second mark cosets of the quadrant annihilator derived below.

<a id="fig-f4-gl-lesions"></a>

**Figure 2.** Graeco-Latin tile geometry and the two twelve-slot prefixes. The marked physical row and column are transversals. The quadrant covers four logical rows and two logical columns. In the slot grid $S_{12}$ contains cosets A and C in full. Omitting the dashed $\beta=3$ fiber leaves three slots in each coset and likewise in each strip coset. [Vector figure in the PDF](paper.pdf#page=11)

Physical cells contain logical addresses $(a,b)$. The marked strips are $p=2$ and $q=3$. The upper-left four cells form the indicated quadrant.

| $p$ / $q$ | 0 | 1 | 2 | 3 |
|---|---|---|---|---|
| 0 | $(0,0)$ | $(2,2)$ | $(3,3)$ | $(1,1)$ |
| 1 | $(3,2)$ | $(1,0)$ | $(0,1)$ | $(2,3)$ |
| 2 | $(1,3)$ | $(3,1)$ | $(2,0)$ | $(0,2)$ |
| 3 | $(2,1)$ | $(0,3)$ | $(1,2)$ | $(3,0)$ |

Slot superscripts identify quadrant cosets. The first three rows constitute $S_{12}$. The last column is the omitted fiber of $S^\star_{12}$.

| $\alpha$ / $\beta$ | 0 | 1 | 2 | 3 |
|---|---|---|---|---|
| 0 | $0^{A}$ | $1^{A}$ | $2^{C}$ | $3^{C}$ |
| 1 | $4^{B}$ | $5^{B}$ | $6^{D}$ | $7^{D}$ |
| 2 | $8^{C}$ | $9^{C}$ | $10^{A}$ | $11^{A}$ |
| 3 | $12^{D}$ | $13^{D}$ | $14^{B}$ | $15^{B}$ |

<a id="prop-gltrans"></a>

**Proposition 5.2 (Transversals, adjoint slope and tile Gram matrix).**

For every $r\ge1$ the interleaver has the following properties.

(i) The maps $\pi_{\mathrm{GL}}$ and $\pi_{\mathrm{GL}}^{-1}$ are mutual inverses.

(ii) Each physical row or column meets each logical row $a$ and each logical column $b$ once. A physical quadrant fixing the two high bits of $(p,q)$ meets each logical row once and each logical column zero or two times.

(iii) Multiplication by $\omega$ is self-adjoint in the binary dot product. Thus $\omega^\top=\omega\ne\omega^2$ and $(\omega^2)^\top=\omega^2$. The column-strip cosets are $\{(\alpha,\omega\alpha+\gamma)\}$, with labels $\{0,6,11,13\}$ for $\gamma=0$. The alternative slope $\omega^2$ gives $\{0,7,9,14\}$, on which a column-strip erasure has $M=12I_4$.

(iv) For any surviving $\Omega\subseteq\mathbb{F}_4^2$ and slots $S\subseteq\{0,\ldots,15\}$,

$$
(\mathcal R_\Omega\Phi_{\mathrm{GL},S})^\top(\mathcal R_\Omega\Phi_{\mathrm{GL},S})
   =G_{\Omega,S}\otimes I_{r^2},\qquad G_{\Omega,S}=\tfrac{1}{16}M_{\Omega,S},
$$

where $M$ is the surviving Gram of the sign-valued carriers.

*Proof.*

Adding $p,q$ gives $\omega^2 b$, whence $b=\omega(p+q)$ and $a=p+b=\omega^2p+\omega q$. For a fixed $p$ or $q$, $b$ is free and $a$ is an affine bijection of $b$. In the basis $(1,\omega)$ the two high bits of the output are $(a_1+b_1,a_1+b_0+b_1)$. For fixed $a$ this pair determines $b$. For fixed $b$ and high bits $(u,v)$ it requires $b_0=u+v$ and $a_1=u+b_1$, leaving $a_0$ free. This proves the exact counts in (ii).

Multiplication by $\omega$ sends $(b_0,b_1)$ to $(b_1,b_0+b_1)$, so its matrix is symmetric, as is its square. Theorem [4.7](#thm-affinefwht) gives the asserted column syndrome. On the alternative slope it is $\omega\alpha+\omega^2\alpha=\alpha$, so the four active slots are singletons and $16G=12I_4$. Finally the restriction acts on whole tiles. Within every surviving tile the change of basis has matrix $U_r\otimes U_r$, whose Gram is the identity. The scalar factors of the remaining slot columns are $1/4$ times the signs, proving (iv). ∎

Write $S_K=\{0,\ldots,K-1\}$ for the $\alpha$-first prefix (fixed $\alpha$, varying $\beta$). The $\beta$-first order gives the prefixes $S^\star_K$ in the order

$$
0,4,8,12,\quad 1,5,9,13,\quad 2,6,10,14,\quad 3,7,11,15 .
$$

In particular $S^\star_4=S_{\mathrm{iso}}=\{0,4,8,12\}$, $S^\star_6=\{0,4,8,12,1,5\}$ and $S^\star_8=\{0,4,8,12,1,5,9,13\}$. The twelve-slot prefix is

$$
S^\star_{12}=\mathbb{F}_4\times\{0,1,2\}=\{0,1,2,4,5,6,8,9,10,12,13,14\}.
$$

Here $e_2=2=\omega$ and $\omega^\top e_2=3=\omega^2$, so $J_2=\langle2,3\rangle=\mathbb{F}_4$. The quadrant annihilator is $H_Q=\{(0,0),(0,1),(2,2),(2,3)\}=\{0,1,10,11\}$.

### 5.2 Spectra of the twelve erasures

Let $\mathcal L_{12}$ consist of four whole rows, four whole columns and four aligned MSB quadrants. Each erasure $E$ removes four of the sixteen tiles. In Table [2](#tab-phase) the surviving set is $\Omega=\mathbb{F}_4^2\setminus E$. A code at $K=12$ attains the maximum-distance-separable (MDS) dimension bound for a specified four-tile loss when its surviving map is injective.

<a id="tab-phase"></a>

**Table 2.** Four tiers of the interleaved atlas. Spectra are those of $M=16G$. A bracketed superscript denotes multiplicity. The two entries in the last column, when different, are for strips and quadrants, respectively.

| Tier | Slots | Load | Eight strips | Four quadrants | $\kappa$ |
| --- | --- | --- | --- | --- | --- |
| 1 | $S_{\mathrm{iso}}=S^\star_4$ | $25\%$ | $12^{[4]}$ | $12^{[4]}$ | $1$ |
| 2b | $S_6$ | $37.5\%$ | $8^{[2]},12^{[2]},16^{[2]}$ | $8^{[3]},16^{[3]}$ | $\sqrt{2}$ |
| 2b | $S^\star_6$ | $37.5\%$ | $8^{[2]},12^{[2]},16^{[2]}$ | $8^{[2]},12^{[2]},16^{[2]}$ | $\sqrt{2}$ |
| 2a | $S_8,\ S^\star_8$ | $50\%$ | $8^{[4]},16^{[4]}$ | $8^{[4]},16^{[4]}$ | $\sqrt{2}$ |
| 3 | $S_{12}$ | $75\%$ | $4^{[4]},16^{[8]}$ | $0^{[2]},8^{[2]},16^{[8]}$ | $2,\ \infty$ |
| 3 | $S^\star_{12}$ | $75\%$ | $4^{[4]},16^{[8]}$ | $4^{[4]},16^{[8]}$ | $2$ |
| 4 | $S_{16}$ | $100\%$ | Intact array: $16^{[16]}$ | — | $1$ |

<a id="thm-f4phase"></a>

**Theorem 5.3 (Four-tier erasure spectra).**

Let $r\ge1$ and let $\Omega$ be the complement of a lesion in $\mathcal L_{12}$, except where the intact array is specified.

(i) For the uninterleaved $\Phi$, erasing row zero annihilates $(1,1,1,1)^\top$ on $S_{\mathrm{iso}}$ and reduces the rank from $4r^2$ to $3r^2$. Erasing column zero annihilates $(1,1,1,1,0,0)^\top$ on $S_6$, reducing the rank from $6r^2$ to $5r^2$. On $S_8$ it annihilates $\mathbf{1}_4\oplus0_4$ and $0_4\oplus\mathbf{1}_4$, reducing $8r^2$ to $6r^2$.

(ii) On $S_{\mathrm{iso}}$, interleaving gives $M=12I_4$ and $\kappa=1$ for every lesion in $\mathcal L_{12}$.

(iii) On $S_8$ and $S^\star_8$, $(M-8I_8)(M-16I_8)=0$ and $\operatorname{Tr} M=96$. Thus $\operatorname{spec} G=\{(1/2)^{[4]},1^{[4]}\}$ and $\kappa=\sqrt{2}$.

(iv) On $S_6$ the strip spectrum of $G$ is $\{(1/2)^{[2]},(3/4)^{[2]},1^{[2]}\}$ and the quadrant spectrum is $\{(1/2)^{[3]},1^{[3]}\}$. On $S^\star_6$ the three-point spectrum holds for all twelve lesions. In that case $(M-8I_6)(M-12I_6)(M-16I_6)=0$, $\operatorname{Tr} M=72$ and $\|M\|_F^2=928$. Both six-slot sets have worst-case condition number $\sqrt{2}$.

(v) On $S_{12}$ every strip gives $\operatorname{spec} G=\{(1/4)^{[4]},1^{[8]}\}$, with $\kappa=2$. Each quadrant gives $\operatorname{spec} M=\{0^{[2]},8^{[2]},16^{[8]}\}$, with nullity $2r^2$. On $S^\star_{12}=\mathbb{F}_4\times\{0,1,2\}$ every lesion gives

$$
(M-4I_{12})(M-16I_{12})=0,\qquad \operatorname{Tr} M=144,\qquad
 \operatorname{spec} G=\{(1/4)^{[4]},1^{[8]}\}.
$$

The nullspace is zero and $\kappa=2$ at the MDS dimension bound.

(vi) The intact array on $S_{16}$ has $M=16I_{16}$ and $\kappa=1$. Erasure of $e\ge1$ scalar entries forces nullity at least $e$.

*Proof.*

Each lesion partitions the slots into four cosets of size four. By Theorem [4.7](#thm-affinefwht), a coset of occupancy $s>0$ contributes one eigenvalue $16-4s$ of $M$ and $s-1$ copies of $16$. A translated lesion changes only the signs of the eigenvectors. Each full coset contributes one kernel dimension per tile coordinate.

(1) The uninterleaved row partition fixes $\beta$ and the column partition fixes $\alpha$. The row partition has one full coset on $S_{\mathrm{iso}}$. The column partition has one on $S_6$ and two on $S_8$. At address zero the gauge signs are positive, giving the stated vectors by Theorem [4.5](#thm-stripobs). The Kronecker factor $I_{r^2}$ gives the three exact ranks.

(2) For the interleaved strips the syndromes are $\alpha+\beta$ and $\omega\alpha+\beta$. Each fixed $\alpha$ or fixed $\beta$ visits the four values once. For the quadrants the slot cosets A, B, C, D of Figure [2](#fig-f4-gl-lesions) are, in that order,

$$
\{0,1,10,11\},\quad \{4,5,14,15\},\quad
 \{8,9,2,3\},\quad \{12,13,6,7\}.
$$

Consequently $S_{\mathrm{iso}}$ has occupancies $(1,1,1,1)$ in all three partitions, giving $M=12I_4$.

(3) At $K=8$ both orders have occupancies $(2,2,2,2)$ in each partition. Each block contributes $8,16$. The resulting spectrum gives the quadratic identity and trace $4(8+16)=96$.

(4) At $K=6$ both orders have strip occupancies $(2,2,1,1)$ up to permutation. In the quadrant partition $S_6$ has $(2,2,2,0)$ and $S^\star_6$ has $(2,2,1,1)$ up to permutation. Inserting these occupancies into the block formula gives the spectra in (iii) and (iv). The polynomial identities follow by diagonalization, and summing eigenvalues or their squares gives the stated traces and $2(8^2+12^2+16^2)=928$.

(5) At $K=12$ the strip occupancies are $(3,3,3,3)$ for both orders. The full cosets A and C give $S_{12}$ quadrant occupancies $(4,2,4,2)$. The complement of $S^\star_{12}$ is the fiber $\{3,7,11,15\}$, a transversal in each of the three partitions. Thus $s=3$ everywhere on $S^\star_{12}$. Substitution gives (v), and the $12r^2$ surviving observations equal the number of unknowns.

(6) Apply Theorem [4.3](#thm-muofi) to the intact square map. After $e$ scalar erasures its range has dimension at most $D^2-e$. ∎

<a id="rem-subsets"></a>

**Remark 5.4 (Counts of admissible subsets).**

Among the $\binom{16}{4}=1820$ four-slot sets, 1812 have full rank for all strips, 1816 for all quadrants, and 1808 for all twelve lesions. Indeed, a set of size four fails exactly when it is one of the eight strip cosets or four quadrant cosets, all distinct.

For a twelve-slot set to have full rank its four-slot complement must meet every coset in the relevant partition once. This is the transversal form of cosine–sine complementation. There are $4!=24$ choices for the strips, $4^4=256$ for the quadrants, and $16$ for both, out of $\binom{16}{12}=1820$. To see the joint count, write the two strip syndromes as $(u,v)=(\alpha+\beta,\omega\alpha+\beta)$. These coordinates are bijective since $1+\omega\ne0$. A common strip transversal is a permutation between the four $u$ and four $v$ values. In these coordinates $H_Q$ is generated by $(0,1)$ and $(1,0)$, so the quadrant cosets fix the high bits of $u,v$. Each pair of $u$ values with a common high bit must go to different $v$ bands. There are two assignments per source band and two bijections within each target band, giving $2^4=16$. Every admissible twelve-slot set has $\kappa=2$ for the corresponding lesions.

<a id="sec-edroh"></a>

## 6. Epistemic dual-rail holography

The restricted decoder recovers a signed coefficient. To distinguish an admitted coefficient of value zero from a slot that has never been written, we retain a second coefficient for support. Figure [3](#fig-edroh-phase) pairs the condition numbers of the readout with the geometry of these two coefficients. For the literal $\alpha$-first prefix $S_4=\{0,1,2,3\}$ the interleaved strip cosets are singletons and the quadrant occupancies are $(2,0,2,0)$. Hence the worst condition number is $\sqrt{2}$. Before interleaving this same set already contains a full column-strip coset, which stays full on every larger $S_K$.

<a id="def-edroh"></a>

**Definition 6.1 (Epistemic dual-rail operator hologram).**

An *epistemic dual-rail operator hologram* (EDROH) is a pair $(W^+,W^-)$ of real $D\times D$ matrices, with $W^\pm=W^{(s)}\pm W^{(d)}$. The swap $P(W^+,W^-)=(W^-,W^+)$ is monotone for the entrywise order. The pairs $(W^{(s)},W^{(s)})$ and $(W^{(d)},-W^{(d)})$ belong to $\operatorname{Fix}(P)$ and $\operatorname{Flip}(P)$, respectively. Their coordinates satisfy $2W^{(s)}=W^++W^-$ and $2W^{(d)}=W^+-W^-$.

Admission of $P_k\in\mathbb{R}^{r\times r}$ with floor $f\ge0$ adds $\mathcal{E}_k(P_k)$ to $W^{(d)}$ and $\mathcal{E}_k(|P_k|+f\mathbf{1}_r\mathbf{1}_r^\top)$ to $W^{(s)}$. Absolute values are entrywise. If the decoded support is $\hat\Sigma_k$ and the signed payload is $\hat P_k$, the decoded rails are $w_k^\pm=\mathcal{D}_k(W^\pm)=\hat\Sigma_k\pm\hat P_k\ge0$ on the intact array. The same inequality holds after exact erasure recovery.

The bipolar carriers have entry sum $\sum_{a,b}\widetilde{\Gamma}_{\alpha,\beta}(a,b)=2^q(-1)^{\langle \alpha,\beta\rangle_2}$ by summing in $a$ first. Physical entries can therefore have either sign. For the flat internal transform let $\sum_k\|\Sigma_k\|_1\le B$, with the entrywise $\ell^1$ norm. Since $|\Sigma_k\pm P_k|\le2\Sigma_k$ and each basis entry has modulus $1/D$, $|(W^\pm)_{IJ}|\le2B/D$ by the triangle inequality. Hence

$$
W^\pm_{\mathrm{phys}}=\frac{2B}{D}\mathbf{1}_D\mathbf{1}_D^\top+W^\pm\ge0,\qquad
 W^+_{\mathrm{phys}}-W^-_{\mathrm{phys}}=2W^{(d)} .
$$

Subtracting the known baseline on the surviving entries before decoding either individual rail gives the same observations as the unbiased encoding.

<a id="fig-edroh-phase"></a>

**Figure 3.** Condition numbers and dual-rail geometry. The upper strip of panel (a) records rank deficiency separately from finite values. The three curves use the literal prefixes, with $\Phi$ in $\alpha$-first order. At $K=4$, $S_{\mathrm{iso}}$ is the $\beta$-first prefix. Panel (b) uses the horizontal signed coordinate $p$ and vertical support $s$. The point labels give rail coordinates. Swap reflects the cone across $p=0$. [Vector figure in the PDF](paper.pdf#page=15)

| Active slots $K$ | 4 | 6 | 8 | 12 |
|---|---|---|---|---|
| Uninterleaved $\Phi$, $\alpha$-first | $\infty$ | $\infty$ | $\infty$ | $\infty$ |
| $\alpha$-first $\Phi_{\mathrm{GL}}$ | $\sqrt{2}$ | $\sqrt{2}$ | $\sqrt{2}$ | $\infty$ |
| $\beta$-first $\Phi_{\mathrm{GL}}$ | $1$ | $\sqrt{2}$ | $\sqrt{2}$ | $2$ |

In $(p,s)$ coordinates the activated cone has boundary $s=\lvert p\rvert+f$ and interior $\Delta_f=2\min(M_+,M_-)>0$. In rail coordinates $(w^+,w^-)=(s+p,s-p)$ its vertex is $0_R=(f,f)$ and the separate inactive point is $\mathrm{UNK}=(0,0)$. Exchanging the rails reflects $p$ about zero.

<a id="thm-edroh"></a>

**Theorem 6.2 (Epistemic readout and sign cancellation).**

The two scalar coefficients obey the following laws.

(i) For $s,p\in\mathbb{Z}$, the sum and difference of $s+p,s-p$ are $2s,2p$. If $|p|\le s$ then $s\pm p\ge0$. Exchanging the wires takes $(2s,2p)$ to $(2s,-2p)$ without arithmetic negation ($\mathrm{dec}(P)=0$ [\[11\]](#ref-rflip)).

(ii) $\mathrm{UNK}=(0,0)$ decodes to $(0,0)$. For $f>0$, admission of $a\in\mathbb{Z}$ with $(s,p)=(|a|+f,a)$ gives nonnegative rails and zero floor-adjusted defect. In particular the admitted zero has rail coordinates $0_R=(f,f)\ne(0,0)$, respecting the pointed-zero condition $T_0$.

(iii) For any finite sequence $a_1,\ldots,a_m\in\mathbb{Z}$, let $M_+=\sum_{a_i>0} a_i$ and $M_-=\sum_{a_i<0}(-a_i)$. Its conflict defect is

$$
\sum_{i=1}^m|a_i|-\left|\sum_{i=1}^m a_i\right|
    =2\min(M_+,M_-)\ge0 .
$$

It is positive exactly when both signs occur. In particular $\Delta(a,-a)=2|a|\ge2$ for $a\ne0$, detecting exact sign cancellation.

*Proof.*

Addition and subtraction of the two rail coordinates give the first two readouts. Swapping the coordinates preserves their sum and reverses their difference. Since $s\pm p\ge s-|p|$, the cone condition gives both inequalities in (i). At a single admission, $s-|p|-f=0$ and the smallest rail is $f$. For $a=0$ both rails are $f>0$, whereas the unoccupied pair has both rails zero. This proves (ii). For (iii) separate positive and negative summands. Then $\sum|a_i|=M_++M_-$ and $\sum a_i=M_+-M_-$. If $M_+\ge M_-$ the difference is $2M_-$, and otherwise it is $2M_+$. This also covers the empty sequence and gives the asserted positivity and cancellation laws. ∎

Adding the supports of two independently admitted states counts their common floor twice. The following operation retains it once while adding the signed coordinates.

<a id="thm-idemfloor"></a>

**Theorem 6.3 (Idempotent-floor summary monoid).**

Fix a positive integer floor $f$. For pairs in $\mathbb{Z}^2$ define

$$
\begin{aligned}
 (s_1,p_1)\star_f(s_2,p_2)&=(s_1+s_2-f\mathbf{1}_{s_1>0\,\wedge\,s_2>0},p_1+p_2),\\
 \Delta_f(s,p)&=s-|p|-f\mathbf{1}_{s>0}.
\end{aligned}
$$

The operation is commutative with two-sided identity $(0,0)$ and is associative on the set $s=0$ or $s\ge f$. The admitted zero satisfies $(f,0)\star_f(f,0)=(f,0)\ne(0,0)$ and $\Delta_f(f,0)=0$. For $M_+,M_-\ge0$ the activated support and polarity give

$$
\Delta_f(M_++M_-+f,M_+-M_-)=2\min(M_+,M_-).
$$

*Proof.*

Symmetry of the formula gives commutativity. With a zero pair its subtraction term vanishes, giving the identity law. On admissible supports write $s=u+f\epsilon$, $\epsilon=\mathbf{1}_{s>0}$. Here $u\ge0$, and $\epsilon=0$ implies $u=0$. The product sends $(u_1,\epsilon_1),(u_2,\epsilon_2)$ to $(u_1+u_2,\max(\epsilon_1,\epsilon_2))$, since $\epsilon_1+\epsilon_2-\epsilon_1\epsilon_2=\max(\epsilon_1,\epsilon_2)$. Closure and associativity follow from those of addition and maximum, with the signed coordinates added independently. Substitution of $(f,0)$ gives idempotence and zero defect. The active support carries exactly one floor, and its removal reduces the final identity to Theorem [6.2](#thm-edroh)(iii). ∎

For an activated summary with a single retained floor, the admissible cone is $s\ge |p|+f$. Its boundary has $\Delta_f=0$ and its interior has $\Delta_f>0$. The inactive state is the separate point $(0,0)$. Reflection $p\mapsto-p$ preserves both the floor and the defect. The same algebraic proof applies to real summaries and real $f>0$.

<a id="sec-scope"></a>

## 7. Scope and the dynamic sequel

The operator construction resolves the degree-two question posed by the sign-twisted tower. Its input is a factor set for a central extension of $V_4$. The degree-one comparison in Yang's scoped no-go theorem has different input data and still obeys its six axioms [\[10, Theorem 7.1\]](#ref-sibling). In particular a nonzero obstruction on $d_m$ can coexist with a zero obstruction on every persistent $e_m$.

The intact atlas uses $4^q r^2=D^2$ scalar coordinates. A pair of dual-rail matrices uses $2D^2$ physical scalars and records support as well as signed payload. After an erasure the number of surviving observations bounds the recoverable dimension. For the four-by-four array this count changes from $16r^2$ to $12r^2$ under a four-tile loss. The prefix $S^\star_{12}$ attains the bound for the twelve specified shapes. For other affine erasures Theorem [4.7](#thm-affinefwht) gives the test on their own annihilator cosets. Arbitrary nonaffine erasures and perturbations outside this observation model require separate analysis.

A static decoder assumes that both the synthesis basis and the active slots are known. Companion Release 16 [\[18\]](#ref-weylchart) studies chart-native execution of Clifford and non-Clifford phase-polynomial words and the identification of unknown gates from terminal observations. For a library of $m$ gates on $q$ bits, full rank of the word-incidence matrix permits Reed–Muller degree peeling with optimal binary query count $Q=m(q+D_t)$, where $D_t=\sum_{\ell=0}^{\min(t,q)}\binom q\ell$. Here $m$ counts library elements. The sequel also treats the single-Hadamard mixing dichotomy. These results use the Weyl chart for time-ordered products, extending the static basis studied here.

<a id="sec-mech"></a>

## 8. Mechanization and verification

### 8.1 The Lean development

The five modules of `WCAtlas` use core Lean 4 with toolchain `leanprover/lean4:v4.35.0`. Table [3](#tab-lean) records the kernel audit of all 112 public theorem declarations. Of these, 43 are axiom-free, 21 use only `[propext]`, and 48 use exactly `[propext, Quot.sound]`. The project imports no mathlib and uses no `sorry`, `native_decide`, custom `axiom` declarations or `Classical.choice`. The per-declaration output of `#print axioms` is recorded in `lean/wcatlas/axcheck.log`.

<a id="tab-lean"></a>

**Table 3.** Kernel audit by module in the `WCAtlas` namespace. P denotes `propext`, and Q denotes `Quot.sound`. The three dependency columns are disjoint.

| Module | Total | None | P | P, Q | Formalized identities |
| --- | --- | --- | --- | --- | --- |
| [`WCAtlas.CohomologyXY`](../lean/wcatlas/WCAtlas/CohomologyXY.lean) | 18 | 10 | 0 | 8 | Bar invariants, extension classes, twisted coordinates |
| [`WCAtlas.SubstrateBridge`](../lean/wcatlas/WCAtlas/SubstrateBridge.lean) | 14 | 12 | 0 | 2 | Projectors, signed equivariance, matrix reconstruction |
| [`WCAtlas.AllQWeylClifford`](../lean/wcatlas/WCAtlas/AllQWeylClifford.lean) | 49 | 21 | 4 | 24 | Tensor powers, affine Gram blocks, prefix transversals |
| [`WCAtlas.GraecoLatinF4`](../lean/wcatlas/WCAtlas/GraecoLatinF4.lean) | 19 | 0 | 17 | 2 | Quadrant incidence, adjoint slope, integer spectra |
| [`WCAtlas.EpistemicDualRail`](../lean/wcatlas/WCAtlas/EpistemicDualRail.lean) | 12 | 0 | 0 | 12 | Integer rails, conflict defect, floor operation |
| Total | 112 | 43 | 21 | 48 |  |

For example, `signedEquivariance` proves the character correction without axioms. The affine development proves the signed block identity, the exact recovery equation and the full-coset kernel vector. The real singular-value ratios in Section [4](#sec-allq) follow from the block eigenvalues in the manuscript. In the four-by-four case the field module checks integer Gram identities for the specified masks.

### 8.2 Independent exact-arithmetic replays

Three standalone Python scripts use standard-library integers and `fractions.Fraction`. Each has a corresponding frozen `*_RESULTS.out` file in `verification/`. Table [4](#tab-replay) reports the parameter ranges for the separate calculations. The second suite spans $q\in\{1,\dots,6\}$.

<a id="tab-replay"></a>

**Table 4.** Independent replay suites. The finite parameter ranges below are the domains of the computations. The general proofs appear in Sections [2](#sec-cohom)–[6](#sec-edroh).

| Script | Exact computations |
| --- | --- |
| [`replay_cohomology_substrate.py`](../verification/replay_cohomology_substrate.py) | All $2^{16}$ bar cochains, connecting residues for $1\le m\le8$, cocycle coordinates for $1\le m\le5$, signed equivariance and reconstruction on all 81 ternary $2\times2$ matrices. |
| [`replay_allq_muofi_gl.py`](../verification/replay_allq_muofi_gl.py) | Group and frame tests for $1\le q\le4$, strip interleaving for $2\le q\le4$, 60 affine erasures for $2\le q\le5$, and prefix balance for $2\le q\le6$. At $q=2$, exact characteristic polynomials and exhaustive subset counts. |
| [`replay_edroh_dual_rail.py`](../verification/replay_edroh_dual_rail.py) | Scalar laws on $[-15,15]^2$, 3,906 write histories, and rational recovery of eight $2\times2$ payloads on a pair of $8\times8$ arrays, including a resolved zero, eight unoccupied slots, a column-strip erasure and all 64 biased entries per rail. |

**Computational fact (Finite replay outputs).**

The three scripts reproduce their frozen outputs, each ending in `VERDICT: ALL PASS`. The second uses the Faddeev–LeVerrier recurrence for characteristic polynomials and obtains 1808 simultaneous full-rank four-slot subsets and 16 simultaneous MDS twelve-slot subsets. The third recovers the rational payloads with zero arithmetic error.

<a id="sec-prov"></a>

## 9. Authorship and provenance

Won Chul Yang developed the carrier lattice, pointed-zero framework, negation-cost filtration, socle differential, receptor trichotomy and the twisted-tower class used as the starting point of this paper \[[2](#ref-cohprice), [3](#ref-paper1), [4](#ref-paper2), [5](#ref-coatom), [6](#ref-crown), [8](#ref-degthree), [9](#ref-socle), [10](#ref-sibling), [11](#ref-rflip), [12](#ref-gammatower)\]. The Weyl–Clifford realization, signed Walsh equivariance, affine erasure decoder, Graeco-Latin prefix theory and dual-rail synthesis were developed with AI assistance, as were the manuscript, the `WCAtlas` library and the exact-arithmetic replays. The Lean kernel checks the formal declarations in Table [3](#tab-lean). Correspondence concerning the mathematics and artifacts may be addressed to the author at [`wcy0969@gmail.com`](mailto:wcy0969@gmail.com).

## References

<a id="ref-haruna"></a>

[1] J. Haruna, *Homological origin of the transversal implementability of logical diagonal gates in quantum CSS codes*, Prog. Theor. Exp. Phys. (2026), 083A03. [arXiv:2602.14499 (v2)](https://arxiv.org/abs/2602.14499v2). [10.1093/ptep/ptag133](https://doi.org/10.1093/ptep/ptag133).

<a id="ref-cohprice"></a>

[2] W. C. Yang, *The Cohomological Price of NOT*, 2026. [10.5281/zenodo.21774597](https://doi.org/10.5281/zenodo.21774597). <https://github.com/ycmath/cohomological-price-of-not>.

<a id="ref-paper1"></a>

[3] W. C. Yang, *Finite-Energy Epistemic Logic with Conservative Pointed Extension and Negation Geometry*, 2026. [10.5281/zenodo.21800031](https://doi.org/10.5281/zenodo.21800031). <https://github.com/ycmath/finite-energy-epistemic-logic>.

<a id="ref-paper2"></a>

[4] W. C. Yang, *The Price of NOT on D4*, 2026. [10.5281/zenodo.21800033](https://doi.org/10.5281/zenodo.21800033). <https://github.com/ycmath/price-of-not-on-d4>.

<a id="ref-coatom"></a>

[5] W. C. Yang, *$T_0$ Is a Maximal Clone on the Three-Element Domain: A Self-Contained, Machine-Verified Słupecki-Style Argument*, 2026. [10.5281/zenodo.21866478](https://doi.org/10.5281/zenodo.21866478). <https://github.com/ycmath/t0-coatom-ternary>.

<a id="ref-crown"></a>

[6] W. C. Yang, *The Resolved-Face Crown of the Dual-Rail Carrier: Self-Dual Completeness, the Exact Count, and One-Constant Completion*, 2026. [10.5281/zenodo.21866741](https://doi.org/10.5281/zenodo.21866741). <https://github.com/ycmath/dual-rail-crown>.

<a id="ref-adem"></a>

[7] A. Adem and R. J. Milgram, *Cohomology of Finite Groups*, 2nd ed., Grundlehren Math. Wiss. 309, Springer, 2004. [10.1007/978-3-662-06280-7](https://doi.org/10.1007/978-3-662-06280-7).

<a id="ref-degthree"></a>

[8] W. C. Yang, *No Genuine Degree-Three De Morgan Cohomology of the Dual-Rail Carrier, in Either Characteristic*, 2026. [10.5281/zenodo.21868927](https://doi.org/10.5281/zenodo.21868927). <https://github.com/ycmath/demorgan-degree-three-no-go>.

<a id="ref-socle"></a>

[9] W. C. Yang, *Carry and Associator Decouple by Bidegree: the Socle Differential of the Dual-Rail Carrier*, 2026. [10.5281/zenodo.21869439](https://doi.org/10.5281/zenodo.21869439). <https://github.com/ycmath/carry-bidegree-decoupling>.

<a id="ref-sibling"></a>

[10] W. C. Yang, *The Dual-Rail Carry and the Bockstein Obstructions of CSS Codes Are Distinct Siblings: a Scoped No-Go*, 2026. [10.5281/zenodo.21869871](https://doi.org/10.5281/zenodo.21869871). <https://github.com/ycmath/carry-qec-distinct-siblings>.

<a id="ref-rflip"></a>

[11] W. C. Yang, *The Carrier R-Flip: One Degree-One, 2-Primary Obstruction with Three Faces*, 2026. [10.5281/zenodo.21870654](https://doi.org/10.5281/zenodo.21870654). <https://github.com/ycmath/carrier-r-flip>.

<a id="ref-gammatower"></a>

[12] W. C. Yang, *The Carrier's Internal 2-Adic Tower Is Split-Positive: Levelwise Obstruction Values Without a Persistent Class*, 2026. [10.5281/zenodo.21871946](https://doi.org/10.5281/zenodo.21871946). <https://github.com/ycmath/gamma-tower-split-positive>.

<a id="ref-belnap"></a>

[13] N. D. Belnap, *A useful four-valued logic*, in J. M. Dunn and G. Epstein (eds.), *Modern Uses of Multiple-Valued Logic*, Reidel, 1977, pp. 5–37. [10.1007/978-94-010-1161-7_2](https://doi.org/10.1007/978-94-010-1161-7_2).

<a id="ref-welch"></a>

[14] L. R. Welch, *Lower bounds on the maximum cross correlation of signals*, IEEE Trans. Inform. Theory 20 (1974), 397–399. [10.1109/TIT.1974.1055219](https://doi.org/10.1109/TIT.1974.1055219).

<a id="ref-plate"></a>

[15] T. A. Plate, *Holographic reduced representations*, IEEE Trans. Neural Networks 6 (1995), 623–641. [10.1109/72.377968](https://doi.org/10.1109/72.377968).

<a id="ref-crss"></a>

[16] A. R. Calderbank, E. M. Rains, P. W. Shor, and N. J. A. Sloane, *Quantum error correction via codes over $\mathrm{GF}(4)$*, IEEE Trans. Inform. Theory 44 (1998), 1369–1387. [10.1109/18.681315](https://doi.org/10.1109/18.681315).

<a id="ref-brown"></a>

[17] K. S. Brown, *Cohomology of Groups*, Grad. Texts in Math. 87, Springer, 1982. [10.1007/978-1-4684-9327-6](https://doi.org/10.1007/978-1-4684-9327-6).

<a id="ref-weylchart"></a>

[18] W. C. Yang, *Native Phase-Polynomial Execution, Optimal Deep Boundary Identification, and the Single-Hadamard Mixing Dichotomy on the Flat Weyl Operator Chart*, Dual-Rail Carrier Program Companion Release 16, 2026. [10.5281/zenodo.24722581](https://doi.org/10.5281/zenodo.24722581). <https://github.com/ycmath/weyl-chart-boundary-identification>.

Series hub. [Dual-Rail Carrier Program](https://github.com/ycmath/dual-rail-carrier-program)
