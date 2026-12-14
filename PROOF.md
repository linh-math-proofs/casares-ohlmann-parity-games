# The Asymmetric Lift for Chromatic Memory of ω-Regular Objectives

- **Author:** Linh V. H. Le (`Unaffiliated, USA`, ORCID `0009-0009-4743-5806`)
- **Repository:** <https://github.com/linh-math-proofs/casares-ohlmann-parity-games>
- **Source problem:** arXiv:2502.05840
- **Zenodo DOI:** <https://doi.org/10.5281/zenodo.24630173>
- **Canonical files:** [`NOTE.pdf`](NOTE.pdf) · [`NOTE.md`](NOTE.md) · [`CITATION.cff`](CITATION.cff)

---
## Abstract

Let $W \subseteq \Sigma^\omega$ be an $\omega$-regular objective over a finite alphabet $\Sigma$ and let $\mathcal{M} = (M, m_0, \chi)$ be a finite chromatic memory structure. We prove that if $\mathcal{M}$ suffices to play uniformly optimally for Eve over all finite $\varepsilon$-free one-player (Eve) arenas, then $\mathcal{M}$ suffices uniformly for Eve over all two-player arenas of arbitrary cardinality, with $\varepsilon$-edges allowed (Theorem A). This settles Conjecture 9.1.2(1) and the fixed-$\mathcal{M}$ finite-to-infinite Conjecture 9.1.2(2) of Vandenhove [Van23] in the affirmative, and answers Question 2 of Casares and Ohlmann [CO25] (`arXiv:2502.05840v4`; Question 3 in *ICALP* 2025) in the negative under uniform chromatic memory: every $\omega$-regular objective has the same chromatic memory over one-player Eve-arenas as over arbitrary two-player arenas. Rather than encoding all memory states simultaneously into $M \times \Sigma$—which fails because general test arenas need not respect $\mathcal{M}$-typing—we adjoin a priority-$0$ reset colour $\#$ to $m_0$ and contract excursions from a single memory fiber $\tau^{-1}(m)$ into a two-player macro-game over finite transition-priority cycle profiles and infinite-tail acceptance sets, reducing the $k$-state lift to the $k = 1$ positional lift of Casares and Ohlmann [CO24] one memory state at a time.

---

## 1. Introduction and Main Results

In his doctoral thesis [Van23, Conjecture 9.1.2, p. 236], Vandenhove conjectured an asymmetric one-to-two-player lift (part 1) and a finite-to-infinite lift (part 2) for chromatic memory of $\omega$-regular objectives (see also [Fij+25, Chapter 4]):

> **Conjecture 9.1.2(1) ([Van23, p. 236]).** *Let $W \subseteq C^\omega$ be an $\omega$-regular objective and $\mathcal{M}$ be a chromatic memory structure. If $\mathcal{M}$ suffices to play optimally for Eve in finite one-player arenas, then $\mathcal{M}$ suffices to play optimally for Eve in finite two-player arenas.*

The memoryless case $\mathcal{M} = \mathcal{M}_{\mathrm{triv}}$ was settled affirmatively by Casares and Ohlmann [CO24, Theorem 3.3]. For general $k \ge 1$, Casares and Ohlmann [CO25, Section 5, p. 30] (`arXiv:2502.05840v4`; numbered Question 3 in *ICALP* 2025, p. 149:16) posed the quantitative counterpart:

> **Question 2 ([CO25, Section 5]).** *Is there an $\omega$-regular objective with chromatic memory $k$ over games where Eve controls all vertices and chromatic memory $k' > k$ over arbitrary games?*

**Uniform optimality versus pointed per-game shorthand.** In the standard arena-independent framework of [Van23, Definitions 2.5.1, 2.6.7, 2.6.11], [CO24, Section 2.1, pp. 7–8], and [Fij+25, Chapter 4], a chromatic memory structure $\mathcal{M} = (M, m_0, \chi)$ *suffices uniformly* on an arena $\mathcal{G}$ if a single next-move function $\mathsf{nxt} : V_{\mathrm{Eve}} \times M \to E$ wins from $(v_0, m_0)$ for every $v_0 \in \mathcal{W}_{\mathrm{Eve}}(\mathcal{G})$. Since a finite alphabet $\Sigma$ admits only $k \cdot k^{k|\Sigma|}$ chromatic memory structures of size $k$, taking finite disjoint unions of arenas equates per-arena chromatic memory $\le k$ with arena-independent chromatic memory $\le k$ over both finite one-player and finite two-player arenas. Theorem A below establishes Conjecture 9.1.2(1) (together with the fixed-$\mathcal{M}$ finite-to-infinite Conjecture 9.1.2(2); cf. [CO25, footnote 2 and Corollary 8]) under this standard uniform definition, answering Question 2 in the negative. By contrast, in [CO25, Section 2.1, p. 5] Casares and Ohlmann use *pointed* $(\Sigma \cup \{\varepsilon\})$-graphs $(G, v_0)$ as a shorthand for two-player games (where an Adam root $r \xrightarrow{\varepsilon} V$ reduces uniform optimality across $V$ to winning from $r$; cf. [CO25, p. 30]). If one literally restricts to pointed one-player Eve-games $(G, v_0)$ ($V_{\mathrm{Adam}} = \emptyset$) and allows the update $\chi_{(G, v_0)}$ to depend on $(G, v_0)$, then $W_3 = \{w \in \{0, 1, 2\}^\omega : |\mathrm{Inf}(w)| \ge 2\}$ ([CO25, Proposition 42]) trivially has pointed per-game one-player chromatic memory $2 < 3$: from any winning $v_0$, Eve fixes a winning path $\rho$, picks two distinct colours $a \neq b$ in $\mathrm{Inf}(\rho)$, and alternates shortest-path attractors along $\rho$ to $a$- and $b$-edges via $\chi(0, a) = 1$, $\chi(1, b) = 0$. Under uniform one-player chromatic memory, however, $W_3$ already requires $k = 3$ on finite Eve-arenas with at most two vertices (every two-state memory fails on a $1$-vertex bouquet or a $2$-vertex petal arena such as $v_0 \xrightarrow{0} v_1 \xrightarrow{0} v_0$, $v_1 \xrightarrow{2} v_1$).

---

## 2. Complete Self-Contained Proof of Theorem A

### 2.1 Preliminaries and Typed Arenas
Let $\Sigma$ be a finite nonempty alphabet and $W \subseteq \Sigma^\omega$ an $\omega$-regular objective recognized by a complete deterministic transition-based min-parity automaton $\mathcal{A} = (Q, q_0, \delta : Q \times \Sigma \to Q, \pi : Q \times \Sigma \to \{0, \dots, d-1\})$ ($|Q| < \infty$, $d \ge 1$), where a stream $w = c_0 c_1 \dots \in \Sigma^\omega$ with run $q_{t+1} = \delta(q_t, c_t)$ is accepted iff $\liminf_{t \to \infty} \pi(q_t, c_t)$ is even. For $q \in Q$, write $L(q) \subseteq \Sigma^\omega$ for the language accepted by $\mathcal{A}$ starting from state $q$ (so $W = L(q_0)$).

Let $\mathcal{M} = (M, m_0, \chi : M \times \Sigma \to M)$ be a finite chromatic memory structure ($|M| = k \ge 1$), extended to finite words by $\chi^*(m, \epsilon) = m$ and $\chi^*(m, u c) = \chi(\chi^*(m, u), c)$, and to $\Sigma \cup \{\varepsilon\}$ by $\chi(m, \varepsilon) = m$. Let
$$\mathrm{Reach} := \{ (\delta^*(q_0, u), \chi^*(m_0, u)) : u \in \Sigma^* \} \subseteq Q \times M.$$
An **arena** over $\Sigma$ is a tuple $\mathcal{G} = (V, V_E, V_A, E)$ where $V = V_E \sqcup V_A$, $E \subseteq V \times (\Sigma \cup \{\varepsilon\}) \times V$ has **no dead-ends** ($\forall v \in V, \exists (v, c, v') \in E$) and **no infinite $\varepsilon$-path** ($\neg \exists v_0 \xrightarrow{\varepsilon} v_1 \xrightarrow{\varepsilon} \cdots$). Every infinite play $\rho = (v_t \xrightarrow{c_t} v_{t+1})_{t \ge 0}$ emits $\Sigma$-colours infinitely often; its **colour projection** $\mathrm{word}(\rho) \in \Sigma^\omega$ is obtained by deleting all $\varepsilon$'s. An arena is **$\varepsilon$-free** if $E \subseteq V \times \Sigma \times V$, **finite** if $|V| < \infty$ (hence $|E| < \infty$), and an **Eve-arena** (one-player arena) if $V = V_E$.

An **$\mathcal{M}$-typed arena** is a pair $(\mathbb{A}, \tau)$ consisting of an arena $\mathbb{A}$ and a map $\tau : V(\mathbb{A}) \to M$ such that every edge $(x, c, x') \in E(\mathbb{A})$ satisfies $\tau(x') = \chi(\tau(x), c)$ (so $\tau(x') = \tau(x)$ when $c = \varepsilon$). In particular, the product $\mathcal{G} \times \mathcal{M}$ (with vertices $V \times M$, Eve vertices $V_E \times M$, edges $((u, m), c, (v, \chi(m, c)))$ for $(u, c, v) \in E$, and $\tau(u, m) = m$) is an $\mathcal{M}$-typed arena, and **Fact 1:** *$\mathcal{M}$ suffices uniformly for Eve on $\mathcal{G}$ for $W$ if and only if in $\mathcal{G} \times \mathcal{M}$ there is a positional choice $e : V_E \times M \to E(\mathcal{G} \times \mathcal{M})$ winning $W$ from $(v_0, m_0)$ for every $v_0 \in \mathcal{W}_{\mathrm{Eve}}(\mathcal{G}, W)$.*

> **Theorem A.** *Let $W \subseteq \Sigma^\omega$ be $\omega$-regular ($|\Sigma| < \infty$) and $\mathcal{M} = (M, m_0, \chi)$ a finite chromatic memory structure. If $\mathcal{M}$ suffices uniformly for Eve for $W$ over all finite $\varepsilon$-free Eve-arenas, then $\mathcal{M}$ suffices uniformly for Eve for $W$ over **all** two-player arenas (of any cardinality, with $\varepsilon$-edges allowed).*

*(Remark on infinite colour sets: Vandenhove allows a colour set $C$ of any non-zero cardinality, cf. [Van23, Remark 2.7.7, p. 37]. That case reduces immediately to finite $\Sigma$: identify two colours $c_1 \sim c_2$ when they induce the same transitions and priorities of $\mathcal{A}$ and the same update of $\mathcal{M}$; there are finitely many equivalence classes because $Q$, $d$, and $M$ are finite, and quotienting colours preserves plays, winning regions, and $\mathcal{M}$-based strategies.)*

We invoke a single published theorem as a black box:

> **Theorem [CO24] (Casares & Ohlmann, *TheoretiCS* Vol. 5, Art. 5, 2026, Theorem 3.3, p. 21 / Theorem 3.1 (1) $\Rightarrow$ (5), p. 19; `arXiv:2401.15384`).** *If an $\omega$-regular objective over a finite alphabet is uniformly positional over finite $\varepsilon$-free Eve-arenas, then it is uniformly positional over all two-player arenas (potentially infinite and containing $\varepsilon$-edges).*

---

### 2.2 Step 1: Adjoining a Reset Colour $\#$

Let $\Sigma_\# := \Sigma \sqcup \{\#\}$. Define $\mathcal{M}_\# := (M, m_0, \chi_\#)$ by $\chi_\#(m, c) = \chi(m, c)$ for $c \in \Sigma$ and $\chi_\#(m, \#) = m_0$, and define $\mathcal{A}_\# := (Q, q_0, \delta_\#, \pi_\#)$ with priorities in $\{0, \dots, d+1\}$ by:
$$\delta_\#(q, c) = \delta(q, c), \quad \pi_\#(q, c) = \pi(q, c) + 2 \quad (c \in \Sigma); \qquad \delta_\#(q, \#) = q_0, \quad \pi_\#(q, \#) = 0.$$
Let $L_\#(q) \subseteq \Sigma_\#^\omega$ be the language accepted by $\mathcal{A}_\#$ from $q$, and set $W_\# := L_\#(q_0)$.
- Any word $x \in \Sigma_\#^\omega$ containing infinitely many $\#$-letters hits priority $0$ infinitely often, so $\liminf \pi_\# = 0$ (even) and $x \in L_\#(q)$ for every $q \in Q$.
- Any word $x \in \Sigma_\#^\omega$ containing at least one $\#$ and finitely many $\#$-letters enters $q_0$ immediately after its last $\#$ and thereafter runs in $\mathcal{A}$ with all priorities shifted by $+2$; since shifting by $+2$ preserves parity, $x \in L_\#(q)$ iff the $\Sigma^\omega$-suffix after the last $\#$ belongs to $L(q_0) = W$.
- On $\Sigma^\omega$ (zero $\#$-letters), shifting all priorities by $+2$ gives $L_\#(q) \cap \Sigma^\omega = L(q)$ for every $q \in Q$.

**Lemma 2 (One-player sufficiency lifts to $W_\#$).** *If $\mathcal{M}$ suffices uniformly for $W$ on all finite $\varepsilon$-free Eve-arenas over $\Sigma$, then $\mathcal{M}_\#$ suffices uniformly for $W_\#$ on all finite $\varepsilon$-free Eve-arenas over $\Sigma_\#$.*

*Proof.* Let $B = (V, V, \emptyset, E)$ be a finite $\varepsilon$-free Eve-arena over $\Sigma_\#$, and let $Z := \mathcal{W}_{\mathrm{Eve}}(B, W_\#)$. Call a $\#$-edge $e = (x, \#, x') \in E$ **good** if $x' \in Z$, and let $\mathrm{Attr} \subseteq V$ be the set of vertices $v \in V$ from which the source $x$ of some good $\#$-edge is reachable by a finite directed path in $B$.
1. **$\mathrm{Attr} \subseteq Z$:** From any $v \in \mathrm{Attr}$, following a shortest path to a good $\#$-edge $(x, \#, x')$, traversing $(x, \#, x')$ into $x' \in Z$, and then following a winning path from $x'$ produces a play whose suffix after that $\#$ (either containing infinitely many $\#$, a later last $\#$, or no further $\#$) belongs to $W_\#$.
2. **Every $v \in Z \setminus \mathrm{Attr}$ wins inside the $\#$-free complement of $\mathrm{Attr}$:** Let $v \in Z \setminus \mathrm{Attr}$ and let $\rho$ be a $W_\#$-winning infinite path in $B$ starting at $v$. Clearly $\rho$ never visits $\mathrm{Attr}$ (otherwise $v \in \mathrm{Attr}$). Suppose $\rho$ traversed some $\#$-edge $(x, \#, x')$. Then the suffix $\rho'$ of $\rho$ starting at $x'$ would also belong to $W_\#$ (whether $\rho'$ has infinitely many $\#$, finitely many $\ge 1$ $\#$, or zero $\#$, since in the last case $\rho'$ is the suffix of $\rho$ after its final $\#$, hence in $W \subseteq W_\#$). Thus $x' \in Z$, making $(x, \#, x')$ good and $v \in \mathrm{Attr}$, a contradiction! Hence $\rho$ uses only $\Sigma$-edges, stays entirely in $V \setminus \mathrm{Attr}$, and satisfies $\mathrm{word}(\rho) \in W_\# \cap \Sigma^\omega = W$.
3. **Trimmed $\Sigma$-subarena $B_0$:** Let $V_0 \subseteq V \setminus \mathrm{Attr}$ be the set of vertices from which there exists an infinite $\Sigma$-path inside $V \setminus \mathrm{Attr}$, and let $B_0$ be the restriction of $B$ to $V_0$ and $\Sigma$-edges. For every $u \in V_0$, its first edge $(u, c, u')$ on such an infinite path has $c \in \Sigma$ and $u' \in V_0$, so $B_0$ is a finite sinkless $\varepsilon$-free Eve-arena over $\Sigma$ (possibly $V_0 = \emptyset$, in which case $Z \setminus \mathrm{Attr} = \emptyset$). Step 2 shows $Z \setminus \mathrm{Attr} \subseteq V_0$ and $Z \setminus \mathrm{Attr} \subseteq \mathcal{W}_{\mathrm{Eve}}(B_0, W)$. By hypothesis, let $\sigma_0 : V_0 \times M \to E(B_0)$ witness $\mathcal{M}$-sufficiency on $B_0$ for $W$.
4. **Combined $\mathcal{M}_\#$-strategy $\mathsf{nxt} : V \times M \to E$:**
   - For $v \in \mathrm{Attr}$, let $\mathrm{dist}(v) \ge 0$ be the minimum path length from $v$ to the source of a good $\#$-edge. If $\mathrm{dist}(v) = 0$, fix a good $\#$-edge $e_{\mathrm{attr}}(v) = (v, \#, x')$ with $x' \in Z$; if $\mathrm{dist}(v) > 0$, fix an edge $e_{\mathrm{attr}}(v) = (v, c, w)$ with $w \in \mathrm{Attr}$ and $\mathrm{dist}(w) = \mathrm{dist}(v) - 1$. Set $\mathsf{nxt}(v, m) := e_{\mathrm{attr}}(v)$ (independent of $m$).
   - For $v \in V_0$, set $\mathsf{nxt}(v, m) := \sigma_0(v, m) \in E(B_0)$.
   - For $v \in V \setminus (\mathrm{Attr} \cup V_0)$, pick any outgoing edge $\mathsf{nxt}(v, m) \in E$ using sinklessness of $B$.

   Now consider the unique play $\xi$ of $\mathsf{nxt}$ starting at any $v_0 \in Z$ in initial memory $m_0$. Whenever $\xi$ is at $v \in \mathrm{Attr}$, $\mathrm{dist}$ decreases strictly for $\mathrm{dist}(v)$ steps and then traverses a good $\#$-edge into $Z$, resetting the memory to $\chi_\#(m, \#) = m_0$. Whenever $\xi$ enters $Z \setminus \mathrm{Attr} \subseteq V_0$ — either at $t = 0$ (where memory is $m_0$) or immediately after traversing a good $\#$-edge (where memory was just reset to $m_0$!) — it follows $\sigma_0$ inside $B_0 \subseteq V_0$ forever thereafter, emitting a $\#$-free suffix in $W$. Thus either $\xi$ stays in $\mathrm{Attr}$ and traverses good $\#$-edges infinitely often ($\mathrm{word}(\xi) \in W_\#$), or $\xi$ enters $Z \setminus \mathrm{Attr}$ at $t = 0$ or right after its last $\#$ and emits a $\Sigma^\omega$-suffix in $W$ ($\mathrm{word}(\xi) \in W_\#$). $\blacksquare$

For every $(q, m) \in \mathrm{Reach}$, fix a finite word $u_{q, m} \in \Sigma^*$ with $\delta^*(q_0, u_{q, m}) = q$ and $\chi^*(m_0, u_{q, m}) = m$.

---

### 2.3 Step 2: The Finite Cycle-Profile & Terminal Alphabet $\Lambda_m$ of One Memory State

Fix a memory state $m \in M$ for which there exists $q^* \in Q$ with $(q^*, m) \in \mathrm{Reach}$. Let
$$C_m := \{ \gamma \in \Sigma_\#^+ : \chi_\#^*(m, \gamma) = m \}$$
be the set of nonempty $m$-cycles over $\Sigma_\#$; note $C_m$ is closed under concatenation ($\gamma_1, \gamma_2 \in C_m \implies \gamma_1 \gamma_2 \in C_m$). For any nonempty word $\gamma = a_0 \dots a_{\ell-1} \in \Sigma_\#^+$ ($\ell \ge 1$), define its **transition-priority profile** $\mathrm{pf}(\gamma) : Q \to Q \times \{0, \dots, d+1\}$ by mapping each $q \in Q$ to
$$\mathrm{pf}(\gamma)(q) := \bigl( q_\ell,\; \min_{0 \le j < \ell} \pi_\#(q_j, a_j) \bigr), \qquad \text{where } q_0' = q,\; q_{j+1}' = \delta_\#(q_j', a_j).$$
Let $\Delta_m := \{ \mathrm{pf}(\gamma) : \gamma \in C_m \} \subseteq (Q \to Q \times \{0, \dots, d+1\})$. Because $Q$ and $d$ are finite, $\Delta_m$ is **finite**. Moreover, for every $(q, m) \in \mathrm{Reach}$, the word $\# u_{q, m} \in \Sigma_\#^+$ has length $1 + |u_{q, m}| \ge 1$ and satisfies $\chi_\#^*(m, \# u_{q, m}) = \chi^*(m_0, u_{q, m}) = m$, so its **reset profile** $r_{q, m} := \mathrm{pf}(\# u_{q, m})$ belongs to $\Delta_m$. Because $\#$ transitions every $q' \in Q$ to $q_0$ with priority $0$ while $u_{q, m} \in \Sigma^*$ emits only priorities $\ge 2$, we have
$$r_{q, m}(q') = (q, 0) \qquad \text{for every } q' \in Q.$$

Next, for any infinite stream $\lambda \in \Sigma_\#^\omega$, let $\mathrm{Acc}(\lambda) := \{ q \in Q : \lambda \in L_\#(q) \} \subseteq Q$, and let
$$T := \{ \mathrm{Acc}(\lambda) : \lambda \in \Sigma_\#^\omega \} \subseteq \mathcal{P}(Q),$$
which is also **finite** ($1 \le |T| \le 2^{|Q|}$). Write $t_S$ for the letter corresponding to $S \in T$, and form the finite disjoint-union alphabet $\Lambda_m := \Delta_m \sqcup T$ ($|\Lambda_m| \ge |\Delta_m| + |T| \ge 2$).

**Ultimately periodic witnesses for $T$ (Ramsey-free pigeonhole).** Every $S = \mathrm{Acc}(\lambda) \in T$ equals $\mathrm{Acc}(u_S v_S^\omega)$ for some $u_S \in \Sigma_\#^*$, $v_S \in \Sigma_\#^+$: for each $q \in Q$, let $x_q := \liminf_{t \to \infty} \pi_\#(q_t, \lambda_t)$ along the run $(q_t)_{t \ge 0}$ of $\mathcal{A}_\#$ from $q$ on $\lambda$. Choose $T_0 \ge 0$ so that $\pi_\#(q_t, \lambda_t) \ge x_q$ for all $q \in Q$ and $t \ge T_0$, and choose $T_0 = t_0 < t_1 < t_2 < \dots < t_{|Q|^{|Q|}}$ so that on every interval $[t_r, t_{r+1})$ and for every $q \in Q$, priority $x_q$ occurs at least once along the run from $q$. By pigeonhole on the $|Q|^{|Q|} + 1$ state tuples $r \mapsto (q_{t_r})_{q \in Q} \in Q^Q$, pick $0 \le r_1 < r_2 \le |Q|^{|Q|}$ with $q_{t_{r_1}} = q_{t_{r_2}}$ for every $q \in Q$. Setting $u_S := \lambda[0 .. t_{r_1})$ and $v_S := \lambda[t_{r_1} .. t_{r_2}) \in \Sigma_\#^+$ (and replacing $u_S$ by $v_S$ if $u_S = \epsilon$ so that $u_S \in \Sigma_\#^+$ is always nonempty), for every $q \in Q$ the run of $\mathcal{A}_\#$ from $q$ on $u_S v_S^\omega$ repeats the cycle $\lambda[t_{r_1} .. t_{r_2})$ forever with minimum priority $x_q$, giving $\mathrm{Acc}(u_S v_S^\omega) = \{q \in Q : x_q \text{ even}\} = \mathrm{Acc}(\lambda) = S$.

**The objective $V_m^q \subseteq \Lambda_m^\omega$.** Define a complete deterministic parity automaton $\mathcal{A}_m^q$ on state set $Q \sqcup \{\top, \bot\}$ from initial state $q \in Q$ with priorities in $\{0, \dots, d+1\}$:
- From $s \in Q$ on $p \in \Delta_m$: transition to $s'$ with priority $c$, where $(s', c) = p(s)$.
- From $s \in Q$ on $t_S \in T$: transition to $\top$ with priority $0$ if $s \in S$, and to $\bot$ with priority $1$ if $s \notin S$.
- From $\top$ (resp. $\bot$) on any $\ell \in \Lambda_m$: self-loop on $\top$ with priority $0$ (resp. on $\bot$ with priority $1$).

Let $V_m^q := L(\mathcal{A}_m^q) \subseteq \Lambda_m^\omega$ (an $\omega$-regular objective). By block-minimum associativity of $\liminf$ over nonempty blocks $\gamma_i \in C_m$ and absorption at $\top, \bot$:
1. For any $\gamma_0, \gamma_1, \dots \in C_m$: $\mathrm{pf}(\gamma_0)\,\mathrm{pf}(\gamma_1)\cdots \in V_m^q \iff \gamma_0 \gamma_1 \cdots \in L_\#(q)$.
2. For any $\gamma_0, \dots, \gamma_{n-1} \in C_m$, $\lambda \in \Sigma_\#^\omega$, and $z \in \Lambda_m^\omega$: $\mathrm{pf}(\gamma_0)\cdots\mathrm{pf}(\gamma_{n-1})\,t_{\mathrm{Acc}(\lambda)}\,z \in V_m^q \iff \gamma_0\cdots\gamma_{n-1}\lambda \in L_\#(q)$.
3. For any $(q, m) \in \mathrm{Reach}$ and $z \in \Lambda_m^\omega$: because $r_{q, m}(q^*) = (q, 0)$ transitions $q^*$ to $q$ at step $0$ and a single priority at $t = 0$ does not affect $\liminf_{t \to \infty}$, we have **$r_{q, m} \cdot z \in V_m^{q^*} \iff z \in V_m^q$**.

**Lemma 3 ($V_m^{q^*}$ is positional on finite $\varepsilon$-free Eve-arenas).** *Assume $\mathcal{M}_\#$ suffices uniformly for $W_\#$ on finite $\varepsilon$-free Eve-arenas over $\Sigma_\#$, and let $(q^*, m) \in \mathrm{Reach}$. Then $V_m^{q^*}$ is uniformly positional on finite $\varepsilon$-free Eve-arenas over $\Lambda_m$.*

*Proof.* For each $p \in \Delta_m$, fix a representative $\mathrm{rep}(p) \in C_m \subseteq \Sigma_\#^+$ with $\mathrm{pf}(\mathrm{rep}(p)) = p$; for each $S \in T$, fix nonempty words $u_S, v_S \in \Sigma_\#^+$ with $\mathrm{Acc}(u_S v_S^\omega) = S$. Let $B = (V_B, V_B, \emptyset, E_B)$ be any finite sinkless $\varepsilon$-free Eve-arena over $\Lambda_m$ (if $V_B = \emptyset$, positionality holds vacuously; assume $V_B \neq \emptyset$). Construct a finite sinkless $\varepsilon$-free Eve-arena $B^{\mathrm{exp}}$ over $\Sigma_\#$ as follows:
- Keep all vertices $b \in V_B$.
- For each edge $e = (b, p, b') \in E_B$ with $p \in \Delta_m$ and $\mathrm{rep}(p) = a_0 \dots a_{\ell-1}$ ($\ell \ge 1$): subdivide $e$ into a fresh directed path $b \xrightarrow{a_0} z_{e,1} \xrightarrow{a_1} \cdots \xrightarrow{a_{\ell-1}} b'$ (if $\ell = 1$, add the direct edge $(b, a_0, b')$; note that for distinct $p_1 \neq p_2$ in $\Delta_m$ with $|\mathrm{rep}(p_1)| = |\mathrm{rep}(p_2)| = 1$, $\mathrm{pf}([a_1]) = p_1 \neq p_2 = \mathrm{pf}([a_2])$ forces $a_1 \neq a_2$, so all initial edges out of $b$ corresponding to distinct $E_B$-edges are pairwise distinct!).
- For each edge $e = (b, t_S, b') \in E_B$ with $S \in T$: attach a fresh lasso starting at $b$ with nonempty stem $u_S$ into fresh vertices followed by the cycle $v_S$ (never returning to $V_B$).
- For each $b \in V_B$: if $u_{q^*, m} = \epsilon$ (so $(q^*, m) = (q_0, m_0)$), set $i_b := b$; otherwise add a fresh start vertex $i_b$ with a fresh directed path $i_b \leadsto b$ spelling $u_{q^*, m}$.

Every infinite path in $B^{\mathrm{exp}}$ starting at $i_b$ begins with $u_{q^*, m}$ (reaching $b$ in state $q^*$ and memory $\chi_\#^*(m_0, u_{q^*, m}) = m$) and then either traverses infinitely many $\mathrm{rep}(p_r)$-paths between $V_B$-vertices (returning to $V_B$ in memory $\chi_\#^*(m, \mathrm{rep}(p_r)) = m$ every time!) or traverses finitely many $\mathrm{rep}(p_r)$-paths followed by an absorbing $u_S v_S^\omega$ lasso. By equivalences (1)–(2) and $\delta^*(q_0, u_{q^*, m}) = q^*$, a path in $B$ from $b$ wins $V_m^{q^*}$ iff its expansion in $B^{\mathrm{exp}}$ from $i_b$ wins $W_\#$; hence $b \in \mathcal{W}_{\mathrm{Eve}}(B, V_m^{q^*}) \iff i_b \in \mathcal{W}_{\mathrm{Eve}}(B^{\mathrm{exp}}, W_\#)$.

By hypothesis on $W_\#$, let $\mathsf{nxt}^{\mathrm{exp}} : V(B^{\mathrm{exp}}) \times M \to E(B^{\mathrm{exp}})$ be uniformly optimal for $W_\#$ on $B^{\mathrm{exp}}$. Every internal path/lasso vertex has out-degree $1$, and every visit to $b' \in V_B$ along any play from any $i_b$ ($b \in V_B$) occurs in memory state **$m$**! Defining $\sigma(b) \in E_B$ to be the unique $E_B$-edge out of $b$ whose expansion begins with $\mathsf{nxt}^{\mathrm{exp}}(b, m)$ yields a **positional** strategy $\sigma : V_B \to E_B$ on $B$ whose play from any $b \in \mathcal{W}_{\mathrm{Eve}}(B, V_m^{q^*})$ expands verbatim to the $\mathsf{nxt}^{\mathrm{exp}}$-play from $i_b$ in initial memory $m_0$, hence wins $V_m^{q^*}$. $\blacksquare$

**Corollary 4.** *Under the hypothesis of Theorem A, for every $(q^*, m) \in \mathrm{Reach}$, $V_m^{q^*}$ is uniformly positional over all two-player $(\Lambda_m \cup \{\varepsilon\})$-arenas.* *(Immediate from Lemma 2, Lemma 3, and [CO24].)*

---

### 2.4 Step 3: Fixing Eve's Choices at One Memory State via Excursion Contraction

**Lemma 5 (Single-state pruning in typed arenas).** *Assume the hypothesis of Theorem A. Let $(\mathbb{A}, \tau)$ be an $\mathcal{M}$-typed arena over $\Sigma$, let $m \in M$ and $X := \tau^{-1}(m) \subseteq V(\mathbb{A})$, and let $J \subseteq X \times Q$ satisfy $(q, m) \in \mathrm{Reach}$ and $x \in \mathcal{W}_{\mathrm{Eve}}(\mathbb{A}, L(q))$ for every $(x, q) \in J$. Then there exist a choice of outgoing edge $e(x) \in E(\mathbb{A})$ for each $x \in X \cap V_E$ and a strategy $\sigma$ in $\mathbb{A}$ such that:*
1. *whenever a finite play starting in $X$ is currently at $x \in X \cap V_E$, $\sigma$ plays $e(x)$ (independent of prior history); and*
2. *for every $(x, q) \in J$, $\sigma$ wins $L(q)$ from $x$ in $\mathbb{A}$.*

*Proof.* If $J = \emptyset$, choose any outgoing edge $e(x) \in E(\mathbb{A})$ at each $x \in X \cap V_E$ by sinklessness of $\mathbb{A}$ (and extend arbitrarily to a strategy $\sigma$); condition (2) is vacuous. Suppose $J \neq \emptyset$, and fix $(x^*, q^*) \in J$, so $(q^*, m) \in \mathrm{Reach}$.

An **excursion** from $x \in X$ in $\mathbb{A}$ is a nonempty path $\pi$ starting at $x$ whose vertices after step $0$ meet $X$ at most at the final vertex of $\pi$:
- $\pi$ is **complete** if $\pi$ is finite of length $\ge 1$ and ends at some $\mathrm{end}(\pi) \in X$. By $\mathcal{M}$-typedness of $\mathbb{A}$ and $x, \mathrm{end}(\pi) \in \tau^{-1}(m)$, its $\Sigma$-projection $\mathrm{word}(\pi) \in \Sigma^*$ satisfies $\chi^*(m, \mathrm{word}(\pi)) = m$, so either $\mathrm{word}(\pi) \in C_m \cap \Sigma^+$ or $\mathrm{word}(\pi) = \epsilon$ (the latter occurs only if $\pi$ consists solely of $\varepsilon$-edges, which never happens when $\mathbb{A}$ is $\varepsilon$-free).
- $\pi$ is **infinite** if $\pi$ is an infinite path starting at $x$ that never visits $X$ at steps $\ge 1$; since $\mathbb{A}$ has no infinite $\varepsilon$-path, $\mathrm{word}(\pi) \in \Sigma^\omega$.

An **incomplete excursion prefix** from $x$ is a finite path $\pi'$ starting at $x$ (including the trivial $0$-step path $[x]$) that has no vertex of $X$ after step $0$. An **excursion plan** at $x \in X$ is a function $s$ assigning an outgoing $\mathbb{A}$-edge $s(\pi') \in E(\mathbb{A})$ from $\mathrm{end}(\pi')$ to every incomplete excursion prefix $\pi'$ from $x$ with $\mathrm{end}(\pi') \in V_E$. (Notice that when $x \in X \cap V_A$, the trivial prefix $[x]$ ends in $V_A$, so $s$ places zero constraint on Adam's opening move out of $x$ while specifying Eve's responses along $V_E \setminus X$ until the next visit to $X$.)

Construct the two-player **macro-game** $\mathfrak{M}$ over $\Lambda_m \cup \{\varepsilon\}$:
- **Start vertices** $s_{x, q}$ for $(x, q) \in J$ (out-degree $1$): single edge $s_{x, q} \xrightarrow{r_{q, m}} x$.
- **Hub vertices** $x \in X$ (**Eve-owned** in $\mathfrak{M}$, regardless of whether $x \in V_E$ or $x \in V_A$ in $\mathbb{A}$): edges $x \xrightarrow{\varepsilon} (x, s)$ for every excursion plan $s$ at $x$.
- **Plan vertices** $(x, s)$ (**Adam-owned** in $\mathfrak{M}$): edges $(x, s) \xrightarrow{\varepsilon} [x, s, \pi]$ for every maximal $s$-consistent excursion $\pi$ from $x$ in $\mathbb{A}$ (either complete or infinite).
- **Excursion vertices** $[x, s, \pi]$ (out-degree $1$):
  - if $\pi$ is complete with $\mathrm{word}(\pi) \neq \epsilon$, single edge $[x, s, \pi] \xrightarrow{\mathrm{pf}(\mathrm{word}(\pi))} \mathrm{end}(\pi)$;
  - if $\pi$ is complete with $\mathrm{word}(\pi) = \epsilon$, single edge $[x, s, \pi] \xrightarrow{\varepsilon} \mathrm{end}(\pi)$;
  - if $\pi$ is infinite with $\lambda = \mathrm{word}(\pi) \in \Sigma^\omega$, single edge $[x, s, \pi] \xrightarrow{t_{\mathrm{Acc}(\lambda)}} \bot$, where $\bot$ is an absorbing sink with self-loop $\bot \xrightarrow{\ell_\bot} \bot$ for a fixed letter $\ell_\bot \in \Lambda_m$.

**Legality of $\mathfrak{M}$:** Sinklessness of $\mathbb{A}$ ensures every $x \in X$ has at least one plan $s$, and stepwise extension (following $s$ at $V_E$ and any outgoing edge at $V_A$, stopping at the first step $\ge 1$ hitting $X$ if any) ensures every $(x, s)$ has at least one maximal $s$-consistent excursion $\pi$, so $\mathfrak{M}$ has no dead-ends. Nor can $\mathfrak{M}$ have an infinite $\varepsilon$-path: any infinite $\varepsilon$-path in $\mathfrak{M}$ must eventually cycle through $x_0 \xrightarrow{\varepsilon} (x_0, s_0) \xrightarrow{\varepsilon} [x_0, s_0, \pi_0] \xrightarrow{\varepsilon} x_1 \xrightarrow{\varepsilon} \cdots$ where each $\pi_r$ is a complete excursion of length $\ge 1$ with $\mathrm{word}(\pi_r) = \epsilon$, whose concatenation $\pi_0 \pi_1 \cdots$ would be an infinite $\varepsilon$-path in $\mathbb{A}$, impossible!

1. **Claim (a): Eve wins $V_m^{q^*}$ from $s_{x_0, q}$ in $\mathfrak{M}$ for every $(x_0, q) \in J$.**
   Fix a strategy $\rho$ winning $L(q)$ from $x_0$ in $\mathbb{A}$. Along any finite $\mathfrak{M}$-play from $s_{x_0, q}$ reaching $x \in X$ via complete excursions $\pi_0, \dots, \pi_{r-1}$ (concatenating to the finite $\mathbb{A}$-play $h = \pi_0 \cdots \pi_{r-1}$ from $x_0$ to $x$), let Eve choose at $x$ the residual excursion plan $s_h(\pi') := \rho(h \cdot \pi')$. Every infinite $\mathfrak{M}$-play consistent with this strategy starts with $r_{q, m}$ followed either by $\mathrm{pf}(\mathrm{word}(\pi_0))\,\mathrm{pf}(\mathrm{word}(\pi_1))\cdots$ (discarding $\epsilon$-word excursions, where $\xi := \pi_0 \pi_1 \cdots$ is a $\rho$-consistent infinite play of $\mathbb{A}$ from $x_0$, hence $\mathrm{word}(\xi) \in L(q) = L_\#(q) \cap \Sigma^\omega$) or by $\mathrm{pf}(\mathrm{word}(\pi_0))\cdots t_{\mathrm{Acc}(\mathrm{word}(\pi_n))} \ell_\bot^\omega$ (where $\xi := \pi_0 \cdots \pi_n$ is $\rho$-consistent from $x_0$, hence $\mathrm{word}(\xi) \in L(q) \subseteq L_\#(q)$). By equivalences (1)–(3) of Section 2.3, the projected $\Lambda_m^\omega$-stream belongs to $V_m^{q^*}$!

2. **Claim (b): Extracting $e$ and $\sigma$ via Corollary 4.**
   By Corollary 4, $\mathfrak{M}$ admits a uniformly positional strategy $\theta$ for $V_m^{q^*}$ winning from every winning vertex, hence from every $s_{x_0, q}$ ($(x_0, q) \in J$). At each hub $x \in X$, $\theta(x)$ selects an edge $x \xrightarrow{\varepsilon} (x, s_x)$ for a fixed excursion plan $s_x$ at $x$. Set $e(x) := s_x([x]) \in E(\mathbb{A})$ for each $x \in X \cap V_E$, and define $\sigma$ on finite plays $h$ starting in $X$ by letting $x'$ be the **last** vertex of $X$ visited along $h$, $\pi'$ the suffix of $h$ from that last visit to $x'$ (an incomplete excursion prefix from $x'$), and $\sigma(h) := s_{x'}(\pi')$ whenever $\mathrm{end}(h) \in V_E$. Clearly when $\mathrm{end}(h) = x \in X \cap V_E$, the last visit to $X$ is $x$ itself with $\pi' = [x]$, so $\sigma(h) = s_x([x]) = e(x)$.

3. **Claim (c): $\sigma$ wins $L(q)$ from $x_0$ for every $(x_0, q) \in J$.**
   Any $\sigma$-consistent infinite play $\xi$ in $\mathbb{A}$ starting at $x_0 \in X$ decomposes uniquely at its visits to $X$ either into infinitely many complete excursions $\pi_0 \pi_1 \cdots$ (each $\pi_i$ maximal $s_{x_i}$-consistent from $x_i$) or into $n \ge 0$ complete excursions $\pi_0 \cdots \pi_{n-1}$ followed by an infinite maximal $s_{x_n}$-consistent excursion $\pi_n$. Prepending $s_{x_0, q} \xrightarrow{r_{q, m}} x_0$ yields a $\theta$-consistent infinite play of $\mathfrak{M}$ from $s_{x_0, q}$, whose $\Lambda_m^\omega$-projection therefore lies in $V_m^{q^*}$. By equivalences (1)–(3) of Section 2.3 and $\mathrm{word}(\xi) \in \Sigma^\omega$, we conclude $\mathrm{word}(\xi) \in L_\#(q) \cap \Sigma^\omega = L(q)$. $\blacksquare$

---

### 2.5 Step 4: Memory-State-by-Memory-State Induction (Proof of Theorem A)

Let $\mathcal{G} = (V, V_E, V_A, E)$ be any two-player arena over $\Sigma$, let $\mathbb{A}_0 := \mathcal{G} \times \mathcal{M}$ (with typing $\tau(u, m) = m$), and let
$$I := \{ ((v_0, m_0), q_0) : v_0 \in \mathcal{W}_{\mathrm{Eve}}(\mathcal{G}, W) \}.$$
For each $v_0 \in \mathcal{W}_{\mathrm{Eve}}(\mathcal{G}, W)$, lifting a winning strategy from $v_0$ in $\mathcal{G}$ to $\mathcal{G} \times \mathcal{M}$ and dispatching on the initial vertex $(v_0, m_0)$ of a finite play yields a single strategy $\sigma_0$ of $\mathbb{A}_0$ winning $L(q_0) = W$ from $x_0$ for every $(x_0, q_0) \in I$.

Enumerate $M = \{m_1, \dots, m_k\}$. By induction on $j \in \{0, \dots, k\}$, we construct a sinkless $\mathcal{M}$-typed subarena $\mathbb{A}_j \subseteq \mathbb{A}_0$ on the same vertex set $V \times M$ and a strategy $\sigma_j$ of $\mathbb{A}_j$ such that:
- every Eve vertex $(u, m_r)$ of type $m_r \in \{m_1, \dots, m_j\}$ has **exactly one** outgoing edge in $\mathbb{A}_j$ (and all other vertices keep their $\mathbb{A}_0$-edges); and
- $\sigma_j$ wins $L(q_0) = W$ in $\mathbb{A}_j$ from $x_0$ for every $(x_0, q_0) \in I$.

**Inductive step ($j \to j+1$):** Let $m := m_{j+1}$ and $X := \tau^{-1}(m) = V \times \{m\}$. Define the arrival set $J_j \subseteq X \times Q$ to consist of all pairs $(x, q)$ for which there exists a $\sigma_j$-consistent finite play $h$ in $\mathbb{A}_j$ starting at some $(x_0, q_0) \in I$ and ending at $x \in X$ with $\delta^*(q_0, \mathrm{word}(h)) = q$.
- Because $\mathbb{A}_j$ is $\mathcal{M}$-typed and $x_0 = (v_0, m_0)$ has $\tau(x_0) = m_0$, $\chi^*(m_0, \mathrm{word}(h)) = \tau(x) = m$, so $(q, m) \in \mathrm{Reach}$.
- Because $\sigma_j$ wins $L(q_0)$ from $x_0$, the residual strategy $\rho_h(h') := \sigma_j(h \cdot h')$ wins $L(\delta^*(q_0, \mathrm{word}(h))) = L(q)$ from $x$ in $\mathbb{A}_j$.

Applying Lemma 5 to $(\mathbb{A}_j, \tau)$, $m$, and $J_j$ produces an outgoing edge $e(x) \in E(\mathbb{A}_j)$ for each $x \in X \cap (V_E \times M)$ and a strategy $\sigma$ for plays starting in $X$ that always plays $e(x)$ at $x \in X \cap (V_E \times M)$ and wins $L(q)$ from $x$ for every $(x, q) \in J_j$.

Let $\mathbb{A}_{j+1}$ be obtained from $\mathbb{A}_j$ by deleting all outgoing edges from each $x \in X \cap (V_E \times M)$ except $e(x)$ ($\mathbb{A}_{j+1}$ remains sinkless and $\mathcal{M}$-typed, and preserves single outgoing edges at $m_1, \dots, m_j$). Define $\sigma_{j+1}$ on finite plays $h$ starting at $(x_0, q_0) \in I$ by:
- if $h$ has not yet visited $X$, play $\sigma_j(h)$ (valid in $\mathbb{A}_{j+1}$ since $\mathrm{end}(h) \notin X$);
- once $h$ has visited $X$ for the first time at index $t^* = \min \{ t : v_t \in X \}$ (including $t^* = 0$ when $m = m_0$), play $\sigma(h[t^* ..])$ on the suffix from $v_{t^*} \in X$ (valid in $\mathbb{A}_{j+1}$ since $\sigma$ always plays $e(x)$ at $X \cap (V_E \times M)$).

Any $\sigma_{j+1}$-consistent infinite play $\xi$ in $\mathbb{A}_{j+1}$ from $(x_0, q_0) \in I$ either never visits $X$ — in which case $\xi$ is $\sigma_j$-consistent from $x_0$, so $\mathrm{word}(\xi) \in W$ — or first visits $X$ at step $t^*$ after finite prefix $h = \xi[0 .. t^*]$, which is $\sigma_j$-consistent so $(v_{t^*}, q) \in J_j$ for $q := \delta^*(q_0, \mathrm{word}(h))$, while the suffix $\xi[t^* .. \infty)$ is $\sigma$-consistent from $v_{t^*}$ (because $\min \{ i \le t : v_i \in X \} = t^*$ is invariant for all $t \ge t^*$), whence $\mathrm{word}(\xi[t^* .. \infty)) \in L(q)$ and $\mathrm{word}(\xi) = \mathrm{word}(h)\,\mathrm{word}(\xi[t^* .. \infty)) \in L(q_0) = W$.

At $j = k$, every Eve vertex $(u, m) \in V_E \times M$ has a unique outgoing edge $e(u, m)$ in $\mathbb{A}_k$, defining a positional winning strategy on $\mathcal{G} \times \mathcal{M}$ from $(v_0, m_0)$ for every $v_0 \in \mathcal{W}_{\mathrm{Eve}}(\mathcal{G}, W)$. By Fact 1, $\mathcal{M}$ suffices uniformly for Eve on $\mathcal{G}$. $\blacksquare$

> **Remark 2.6 (Purely Finitary $\varepsilon$-Free Macro-Game $\mathfrak{M}_{\mathrm{fin}}$ When $\mathcal{G}$ Is Finite and $\varepsilon$-Free).**
> When $\mathcal{G}$ is finite and $\varepsilon$-free (the exact setting of Vandenhove's Conjecture 9.1.2(1)), one does not even need infinite ($2^{\aleph_0}$) arenas or $\varepsilon$-edges in [CO24] — only the finite $\varepsilon$-free $k = 1$ lift (the memoryless case $\mathcal{M} = \mathcal{M}_{\mathrm{triv}}$ of Vandenhove's Conjecture 9.1.2, thesis p. 237; cited as "Conjecture 9.1.1" in [CO24]):
> 1. Every excursion $\pi$ in $\mathbb{A}_j \subseteq \mathcal{G} \times \mathcal{M}$ has nonempty word $\mathrm{word}(\pi) \in C_m \cap \Sigma^+$, and the macro-outcome of $\pi$ belongs to the **finite** set $\mathrm{Out}_m := (X \times \Delta_m) \sqcup T$. Two excursion plans $s_1, s_2$ at $x$ realizing the same feasible outcome subset $O(x, s) \subseteq \mathrm{Out}_m$ are strategically identical in $\mathfrak{M}$, so quotienting plans by $O(x, s) \in \mathcal{P}(\mathrm{Out}_m)$ reduces $\mathfrak{M}$ to at most $|J| + |X| + |X| \cdot 2^{|X||\Delta_m| + |T|} + |\mathrm{Out}_m| + 1 < \infty$ vertices.
> 2. Replacing the single $\varepsilon$-step $x \to (x, O)$ by a fresh neutral colour $\mathsf{step}$ (leaving $Q \sqcup \{\top, \bot\}$ fixed with even priority $2\lceil(d+2)/2\rceil$ on $Q \sqcup \{\top\}$ and priority $1$ on $\bot$) preserves macro-game acceptance (since $\mathsf{step}$ alternates strictly with $\Lambda_m$-letters of smaller priority) and preserves one-player positionality: let $S_\infty$ be the vertices with an infinite pure-$\mathsf{step}$ path; idling inside $S_\infty$ is optimal after any history because it wins unless the automaton is already in $\bot$ (which is lost anyway), so each $S_\infty$-vertex can be replaced by a $t_Q$-loop ($Q \in T$ since $\mathrm{Acc}(\#^\omega) = Q$); outside $S_\infty$ the $\mathsf{step}$-edges form a DAG and are eliminated one vertex at a time (take $u$ whose $\mathsf{step}$-successors have no $\mathsf{step}$-edges, let $u$ inherit their outgoing edges, take an optimal positional strategy there, and if it picks an inherited edge from $v$, restrict $u$ to its $\mathsf{step}$-edge to $v$ and contract $u$ into $v$).

---

## 3. Corollaries: Unification of Characterizations & $\varepsilon$-Invariance of Chromatic Memory

Combining Theorem A with Vandenhove [Van23, Theorem 4.4.3, p. 77] and Casares–Ohlmann [CO25, Theorem 7, p. 9] (read for a fixed update function $\chi$, which is obtained by keeping $\chi$ fixed through the proofs of Theorems 4, 5, and 7) yields a complete five-way equivalence for any $\omega$-regular objective $W \subseteq \Sigma^\omega$ and finite chromatic memory structure $\mathcal{M}$:

1. $\mathcal{M}$ suffices uniformly for Eve on all **finite $\varepsilon$-free one-player (Eve)** arenas over $\Sigma$;
2. $\mathcal{M}$ suffices uniformly for Eve on all **finite $\varepsilon$-free two-player** arenas over $\Sigma$ *(Vandenhove Conjecture 9.1.2(1))*;
3. $\mathcal{M}$ suffices uniformly for Eve on **all two-player arenas** (arbitrary cardinality, $\varepsilon$-edges allowed);
4. $W$ is **$\mathcal{M}$-monotone and $\mathcal{M}$-selective** *([Van23, Theorem 4.4.3])*;
5. Some deterministic parity automaton recognizing $W$ admits an **$\mathcal{M}$-chromatic $|\mathcal{M}|$-wise $\varepsilon$-completable blowup** *(fixed-$\chi$ refinement of [CO25, Theorem 7])*.

In particular:
- **Question 2 ([CO25, Section 5, p. 30]; Question 3 in *ICALP* 2025) has a negative answer in the uniform sense of Section 1:** for every $\omega$-regular objective $W$, its uniform chromatic memory over one-player Eve-arenas equals its chromatic memory over arbitrary two-player arenas (in sharp contrast to general/chaotic memory, where $W_n = \{w \in \{1, \dots, n\}^\omega : |\mathrm{Inf}(w)| \ge 2\}$ has $1$-player memory $2$ and $2$-player memory $n$ by [CO25, Proposition 42], because without chromaticity the set of cycles returning to a memory state is not arena-independent).
- **$\varepsilon$-edges do not change the chromatic memory of $\omega$-regular objectives** ((1) $\Leftrightarrow$ (3)), in sharp contrast to general/chaotic memory where $W_n$ has general memory $2$ on $\varepsilon$-free two-player arenas and general memory $n$ on $\varepsilon$-enabled two-player arenas ([Fij+25, Chapter 4]).

---

## Verification Note

The finite $\varepsilon$-free reduction of Vandenhove's Conjecture 9.1.2(1) and Question 2 to Theorem [CO24] (via Remark 2.6) is formally verified in Lean 4 (`v4.33.1`), and the intermediate constructions are checked computationally across small parity and Muller objectives.

---

## References

* **[CO24]** A. Casares and P. Ohlmann, *Positional $\omega$-regular languages*, TheoretiCS **5**, Art. 5 (2026) (`arXiv:2401.15384`; preliminary version in *LICS* 2024, Art. 21, `doi:10.1145/3661814.3662087`).
* **[CO25]** A. Casares and P. Ohlmann, *The memory of $\omega$-regular and $\mathrm{BC}(\Sigma_2^0)$ objectives*, in *ICALP* 2025, LIPIcs **334**, Art. 149 (2025) (updated preprint `arXiv:2502.05840v4`, 2026).
* **[Fij+25]** N. Fijalkow (ed.) et al., *Games on Graphs*, book draft, `arXiv:2305.10546v2` (2025).
* **[Van23]** P. Vandenhove, *Strategy complexity of zero-sum games on graphs*, PhD Thesis, University of Mons and Université Paris-Saclay (2023).
