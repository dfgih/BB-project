# Notation for the results

A machine starts in A at cell 0 on a two-way infinite tape of zeros. The score $\sigma$ counts **all** nonzero cells when it halts. The runtime $t$ counts transitions. A write and move into Z cost one step. A missing entry `---` stops the machine immediately. Thus $\sigma\le t$. The Busy Beaver functions $\Sigma$ and $S$ maximize score and runtime respectively.

In a size $a\times b$, $a$ counts working states and $b$ counts symbols including zero. A BBi budget counts nonhalting instructions in the table. The same instruction can run any number of times.

For functions, $h^{[k]}(x)$ applies $h$ to $x$ exactly $k$ times, with $h^{[0]}(x)=x$. In $a\uparrow^k b$, $k$ counts Knuth up-arrows.

## Lowercase $f$

$$
f_0(x)=x+1,\qquad
f_{\alpha+1}(x)=f_\alpha^{[x]}(x),\qquad
f_{\omega\cdot(r+1)}(x)=f_{\omega\cdot r+x}(x).
$$

In particular, $f_\omega(x)=f_x(x)$. Here $r$ is a nonnegative integer.

## Uppercase $F$

$$
F_0(x)=x+1,\qquad
F_{\alpha+1}(x)=F_\alpha^{[x+1]}(x),\qquad
F_\lambda(x)=F_{\lambda[x]}(x).
$$

The input $x$ is positive and $\lambda$ is a limit. Put $T_0=1$, $T_{j+1}=\omega^{T_j}$. In particular $\varepsilon_0[x]=T_x$, so $F_{\varepsilon_0}(x)=F_{T_x}(x)$.

Use the Veblen functions with $\varphi_0(\beta)=\omega^\beta$ and $\varphi_{i+1}$ enumerating the fixed points of $\varphi_i$ starting at index zero. Thus $\varphi_1(0)=\varepsilon_0$. Take the fundamental sequence in the last term of a normal sum, expanding coefficients into repeated terms. The rules for principal terms are

$$
\begin{aligned}
(\omega^{\beta+1})[x]&=\omega^\beta\cdot(x+1),\\
\varphi_i(\lambda)[x]&=\varphi_i(\lambda[x]),\\
\varphi_1(0)[x]&=\varphi_0^{[x]}(1),\\
\varphi_i(0)[x]&=\varphi_{i-1}^{[x]}(0) &&(i\ge2),\\
\varphi_i(\beta+1)[x]&=\varphi_{i-1}^{[x]}(\varphi_i(\beta)+1) &&(i\ge1).
\end{aligned}
$$

## Reading the largest indices

The least common fixed point of all finite-index Veblen functions is $\varphi_\omega(0)$. Use

$$
\varphi_\omega(0)[x]=\varphi_x(0),\qquad
(\varphi_\omega(0)+\omega)[x]=\varphi_\omega(0)+x+1.
$$

The [weighted forests](families/weighted/proof.md) and [higher iterations](families/higher/proof.md) use the following local names.

$$
G_0(x)=F_{\varphi_x(0)}(x),\qquad
G_{j+1}(x)=G_j^{[x+1]}(x),\qquad
H(x)=G_{x+1}(x),\qquad I(x)=H^{[x+1]}(x).
$$

The first sequence gives $G_0=F_{\varphi_\omega(0)}$. For each finite $j$, the successor rule then gives $G_j=F_{\varphi_\omega(0)+j}$. The second sequence gives $H=F_{\varphi_\omega(0)+\omega}$, so $I=F_{\varphi_\omega(0)+\omega+1}$. This explains the expanded indices in [Results](RESULTS.md). [Sources](SOURCES.md) preserves earlier bounds in the notation of their authors.
