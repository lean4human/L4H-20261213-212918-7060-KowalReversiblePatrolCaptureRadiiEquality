# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Equality of sure and almost-sure capture radii on trees with equal rounded triod parameters

## Original statement

    In Kowal’s reversible-patrol game, write $\tilde{\rho}(G)$ for the minimum capture radius at which the cop can guarantee eventual capture, and $\tilde{\rho}_1(G)$ for the minimum radius at which the cop can achieve eventual capture with probability $1$ for each legal robber strategy. Is it true that every finite tree $G$ satisfies
    
    $$\left\lfloor\frac{t_G}{2}\right\rfloor=\left\lfloor\frac{\mathcal{L}_G}{2}\right\rfloor\quad\Longrightarrow\quad\tilde{\rho}_1(G)=\tilde{\rho}(G)?$$

## Source or original work

    Wit Kowal, Cops and Robbers with Reversible Patrol: Minimum Capture Radius on Trees, arXiv preprint, version three, 2026. Section Four, opening paragraph, question on equality of the two minimum capture radii.

## Definitions and assumptions

    An induced triod $T$ of $G$ is an induced subtree with three leaves and a unique vertex of degree three. Its size $\ell_3(T)$ is the length in edges of its shortest branch from that vertex to a leaf. Let $\mathcal{L}_G$ be the largest size of an induced triod, and let $t_G$ be the minimum of $\operatorname{ecc}_G(T)=\max_{u\in V(G)}\min_{v\in V(T)} d_G(u,v)$ over induced triods of size $\mathcal{L}_G$. Set both parameters to zero when $G$ is a path.
    
    The cop announces a fixed finite walk and starts at its first index. The robber then chooses a starting vertex. In every round the robber moves first, either staying or moving to a neighbor. The cop can stay or move one index forward or backward within the walk. The cop receives no information about the robber. The robber can use the announced walk, the history of observed cop vertices, and the robber’s own history. The cop’s private walk index and random choices are hidden. Capture occurs if the graph distance is at most the chosen nonnegative integer radius at placement or after either player’s move.
