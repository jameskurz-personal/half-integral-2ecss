"""Shared exact graph tests. Standard library only.

A graph is a vertex count n and a list of edges (u, v); an edge is named by its
position, so parallel edges are allowed.  `omit` is a set of edge positions.
"""


def two_edge_connected(n, edges, omit=()):
    """Connected, spanning and bridgeless, by cotree parities on a search tree."""
    adj = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        if i not in omit:
            adj[u].append((v, i))
            adj[v].append((u, i))
    order, parent = [0], {0: (0, -1)}
    for v in order:
        for u, i in adj[v]:
            if u not in parent:
                parent[u] = (v, i)
                order.append(u)
    if len(order) != n:
        return False
    tree = {parent[v][1] for v in order[1:]}
    mark, bit = [0] * n, 1
    for i, (u, v) in enumerate(edges):
        if i not in omit and i not in tree and u != v:
            mark[u] ^= bit
            mark[v] ^= bit
            bit <<= 1
    # mark, summed over the subtree of v, is the set of cotree edges leaving it
    for v in reversed(order[1:]):
        if not mark[v]:
            return False
        mark[parent[v][0]] ^= mark[v]
    return True


def two_vertex_connected(n, edges, omit=()):
    """Connected after the removal of any single vertex, for n >= 3."""
    kept = [e for i, e in enumerate(edges) if i not in omit]
    for x in range(n):
        adj = {v: [] for v in range(n) if v != x}
        for u, v in kept:
            if x not in (u, v):
                adj[u].append(v)
                adj[v].append(u)
        start = next(iter(adj))
        seen, queue = {start}, [start]
        while queue:
            for u in adj[queue.pop()]:
                if u not in seen:
                    seen.add(u)
                    queue.append(u)
        if len(seen) != n - 1:
            return False
    return True


def min_cut_value(n, edges, weight):
    """Smallest weighted cut, by enumeration of all shores avoiding vertex n-1."""
    best = None
    for s in range(1, 1 << (n - 1)):
        c = sum(w for (u, v), w in zip(edges, weight) if (s >> u ^ s >> v) & 1)
        if best is None or c < best:
            best = c
    return best


def edge_connectivity_at_least_three(n, edges):
    return two_edge_connected(n, edges) and all(
        two_edge_connected(n, edges, {i}) for i in range(len(edges)))
