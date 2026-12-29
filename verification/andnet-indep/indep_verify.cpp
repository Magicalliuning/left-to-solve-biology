// Independent first-principles conflict-graph generator and orientation solver
// for and-net-no-local-negative-cycle-no-fixed-point-min-dimension (n = 9..11, m = 3..n-6).
// Written independently from the mathematical specification (no code copied from MoistGavin-1).
//
// Build: clang++ -O3 -std=c++20 -pthread indep_verify.cpp -o indep_verify
// Run:   ./indep_verify [n] [m] [threads<=2]

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <iostream>
#include <mutex>
#include <numeric>
#include <thread>
#include <vector>

static inline int pcnt(uint32_t x) { return __builtin_popcount(x); }
static inline int ctz(uint32_t x) { return __builtin_ctz(x); }

// Check if graph on `n` vertices with adjacency masks `adj[0..n-1]`, restricted to `vmask`, is bipartite.
static bool is_bipartite_mask(int n, const uint16_t* adj, uint16_t vmask) {
    uint16_t seen = 0;
    uint16_t col = 0;
    while (vmask & ~seen) {
        int s = ctz(vmask & ~seen);
        seen |= uint16_t(1u << s);
        uint16_t q[16];
        int qh = 0, qt = 0;
        q[qt++] = uint16_t(s);
        while (qh < qt) {
            int u = q[qh++];
            uint16_t cu = uint16_t((col >> u) & 1u);
            uint16_t nb = adj[u] & vmask;
            while (nb) {
                int v = ctz(nb);
                nb &= uint16_t(nb - 1);
                if (seen & (1u << v)) {
                    if (((col >> v) & 1u) == cu) return false;
                } else {
                    seen |= uint16_t(1u << v);
                    if (!cu) col |= uint16_t(1u << v);
                    q[qt++] = uint16_t(v);
                }
            }
        }
    }
    return true;
}

// ---------- Sink graph enumeration up to isomorphism ----------
struct SinkGraph {
    int m = 0;
    uint8_t adj[6] = {};
    std::vector<std::array<uint8_t, 6>> auts;
    bool nonbip = false;
};

static uint32_t sink_code_upper(int m, const uint8_t adj[6], const std::array<uint8_t, 6>& perm) {
    // perm maps old vertex -> new vertex
    uint8_t nadj[6] = {};
    for (int i = 0; i < m; ++i) {
        uint8_t ni = perm[i];
        uint8_t mask = adj[i];
        while (mask) {
            int j = ctz(mask);
            mask &= uint8_t(mask - 1);
            nadj[ni] |= uint8_t(1u << perm[j]);
        }
    }
    uint32_t code = 0;
    int bit = 0;
    for (int i = 0; i < m; ++i) {
        for (int j = i + 1; j < m; ++j) {
            if (nadj[i] & (1u << j)) code |= (1u << bit);
            ++bit;
        }
    }
    return code;
}

static std::vector<SinkGraph> enumerate_sink_graphs(int m) {
    std::vector<SinkGraph> out;
    int pairs = m * (m - 1) / 2;
    std::vector<std::array<uint8_t, 6>> perms;
    std::array<uint8_t, 6> id = {0, 1, 2, 3, 4, 5};
    do {
        perms.push_back(id);
    } while (std::next_permutation(id.begin(), id.begin() + m));

    std::array<uint8_t, 6> ident = {0, 1, 2, 3, 4, 5};
    for (uint32_t e = 0; e < (1u << pairs); ++e) {
        uint8_t adj[6] = {};
        int bit = 0;
        for (int i = 0; i < m; ++i) {
            for (int j = i + 1; j < m; ++j) {
                if (e & (1u << bit)) {
                    adj[i] |= uint8_t(1u << j);
                    adj[j] |= uint8_t(1u << i);
                }
                ++bit;
            }
        }
        bool iso = false;
        for (int i = 0; i < m; ++i) if (adj[i] == 0) { iso = true; break; }
        if (iso) continue;
        uint32_t best = e;
        bool canon = true;
        std::vector<std::array<uint8_t, 6>> auts;
        for (const auto& p : perms) {
            uint32_t c = sink_code_upper(m, adj, p);
            if (c < best) { canon = false; break; }
            if (c == best) auts.push_back(p);
        }
        if (!canon) continue;
        SinkGraph sg;
        sg.m = m;
        for (int i = 0; i < m; ++i) sg.adj[i] = adj[i];
        sg.auts = std::move(auts);
        uint16_t a16[16] = {};
        for (int i = 0; i < m; ++i) a16[i] = adj[i];
        sg.nonbip = !is_bipartite_mask(m, a16, uint16_t((1u << m) - 1));
        out.push_back(std::move(sg));
    }
    return out;
}

// ---------- Independent orientation solver ----------
// Implements exact backtracking over the required-direction relation D (subset of Delta),
// with:
//   - strict ancestry upper bound A(x)
//   - unique-sink descendant forced rules
//   - degree-3 nonsink-neighbor rule (forbid outgoing Delta)
//   - primitive-pair forced orientation when at least one endpoint is a sink
//   - two-step rule (strengthened)
//   - MIS witness propagation and branching (MRV)
//   - incoming Delta existence for every vertex
//   - Tarjan-free exact backward negative-cycle search on (P_D, G\D) with side-literal consistency
//   - PLUS an optional exact deletion-nonbipartite sanity check (never relied on unless enabled).

struct Stats {
    uint64_t generated_all = 0;       // all surviving graphs (incl. bipartite G) for count comparison
    uint64_t generated_nonbip = 0;    // nonbipartite G only
    uint64_t generated_del = 0;       // also passes G - v nonbipartite for all v
    uint64_t tested = 0;
    uint64_t solved_by_del = 0;
    uint64_t rec_nodes = 0;
    uint64_t cycle_calls = 0;
    uint64_t survivors = 0;
};

struct Solver {
    int n, k, m;
    uint16_t V, Xmask, Zmask;
    uint16_t G[12];
    uint16_t A0[12];
    uint16_t forbid0;
    uint16_t req0[12];
    uint16_t mis_sets[512];
    int n_mis;
    struct Opt {
        uint16_t x;
        uint16_t g; // G[x] & s
    };
    struct MisInfo {
        uint16_t s;
        int start, len;
    };
    MisInfo mis_info[512];
    Opt opts_pool[512 * 12];
    int pool_sz;
    Stats* st;
    bool print_survivor;

    // Enumerate all maximal independent sets using Bron-Kerbosch with pivot
    void gen_mis(uint16_t s, uint16_t p, uint16_t e) {
        if (!p) {
            if (!e) {
                mis_sets[n_mis++] = s;
            }
            return;
        }
        uint16_t pe = p | e;
        // pick pivot maximizing degree in p
        int q = ctz(pe);
        int bestd = -1;
        uint16_t t = pe;
        while (t) {
            int u = ctz(t);
            t &= uint16_t(t - 1);
            int d = pcnt(G[u] & p);
            if (d > bestd) { bestd = d; q = u; }
        }
        uint16_t cand = p & uint16_t(G[q] | (1u << q));
        while (cand) {
            int v = ctz(cand);
            cand &= uint16_t(cand - 1);
            uint16_t fv = uint16_t(1u << v);
            p ^= fv;
            gen_mis(uint16_t(s | fv), uint16_t(p & ~G[v]), uint16_t(e & ~G[v]));
            e |= fv;
        }
    }

    // Find a local negative cycle in the and-net (pos = P_D, neg = B_D = G \ D).
    // Returns number of arcs in cycle (0 if none), writing (head, tail) pairs into cyc.
    // Exact check: walks from start forward or backward keeping positive & negative side literal masks disjoint.
    struct Arc { uint8_t x, y; }; // x -> y in Delta would kill the arc (y is source into row x)
    int cyc_len;
    Arc cyc[16];
    uint16_t PD[12], BD[12];
    uint16_t cyc_start;
    int cyc_start_i;

    bool dfs_cycle(int cur, uint16_t forbidden, uint16_t pos_req, uint16_t neg_req, int parity, int depth) {
        uint16_t preds = uint16_t((PD[cur] | BD[cur]) & ~forbidden);
        while (preds) {
            int j = ctz(preds);
            preds &= uint16_t(preds - 1);
            uint16_t fj = uint16_t(1u << j);
            uint16_t np = uint16_t(pos_req | (PD[cur] & ~fj));
            uint16_t nb = uint16_t(neg_req | (BD[cur] & ~fj));
            if (np & nb) continue;
            int npar = parity ^ ((BD[cur] & fj) ? 1 : 0);
            cyc[depth] = {uint8_t(cur), uint8_t(j)};
            if (j == cyc_start_i) {
                if (npar) { cyc_len = depth + 1; return true; }
            } else {
                if (dfs_cycle(j, uint16_t(forbidden | fj), np, nb, npar, depth + 1)) return true;
            }
        }
        return false;
    }

    bool verify_reported_cycle(int len) const {
        if (len <= 0 || len > n) return false;
        uint16_t seen = 0, pos = 0, neg = 0;
        int par = 0;
        for (int i = 0; i < len; ++i) {
            int x = cyc[i].x, y = cyc[i].y;
            int next_x = cyc[(i + 1) % len].x;
            if (y != next_x) return false;
            if (seen & (1u << y)) return false;
            seen |= uint16_t(1u << y);
            uint16_t fy = uint16_t(1u << y);
            bool is_neg = (BD[x] & fy) != 0;
            bool is_pos = (PD[x] & fy) != 0;
            if (is_neg == is_pos) return false; // must be exactly one (disjoint)
            pos |= uint16_t(PD[x] & ~fy);
            neg |= uint16_t(BD[x] & ~fy);
            if (is_neg) par ^= 1;
        }
        return (par == 1) && ((pos & neg) == 0);
    }

    bool find_neg_cycle() {
        for (int s = 0; s < n; ++s) {
            cyc_start_i = s;
            uint16_t forb = uint16_t((1u << s) - 1);
            if (dfs_cycle(s, forb, 0, 0, 0, 0)) {
                if (!verify_reported_cycle(cyc_len)) {
                    std::cerr << "INTERNAL ERROR: invalid cycle reported!\n";
                    std::exit(2);
                }
                return true;
            }
        }
        return false;
    }

    bool rec(const uint16_t Din[12]) {
        st->rec_nodes++;
        uint16_t D[12];
        uint16_t I[12] = {};
        for (int x = 0; x < n; ++x) {
            D[x] = Din[x];
        }
        for (int x = 0; x < n; ++x) {
            uint16_t dx = D[x];
            while (dx) {
                int y = ctz(dx);
                dx &= uint16_t(dx - 1);
                I[y] |= uint16_t(1u << x);
            }
        }

        // Propagation loop (sound fixed point on D, A, can, banned, primitive pairs, two-step rule)
        bool changed = true;
        uint16_t A[12];
        uint16_t can[12];
        uint16_t reach[12];
        uint16_t banned[12];
        uint16_t exact;
        while (changed) {
            changed = false;
            uint16_t allp = 0, multi = 0;
            for (int x = 0; x < n; ++x) {
                uint16_t dx = D[x];
                if (dx) {
                    if ((dx & I[x]) || pcnt(uint16_t(G[x] ^ dx)) < 2) return false;
                }
                uint16_t h = 0;
                uint16_t t = dx;
                while (t) {
                    int y = ctz(t);
                    t &= uint16_t(t - 1);
                    h |= D[y];
                }
                if (h & I[x]) return false; // directed triangle in D
                reach[x] = h;
                uint16_t ax = 0;
                uint16_t a0 = A0[x];
                while (a0) {
                    int p = ctz(a0);
                    a0 &= uint16_t(a0 - 1);
                    if (!((G[p] & dx) || (D[p] & I[x]))) ax |= uint16_t(1u << p);
                }
                A[x] = ax;
                if (x >= k) {
                    multi |= uint16_t(allp & ax);
                    allp |= ax;
                }
            }
            if (allp != Xmask) return false;
            exact = uint16_t(Xmask ^ multi);
            for (int x = 0; x < n; ++x) banned[x] = 0;
            for (int s = k; s < n; ++s) {
                uint16_t ex = uint16_t(exact & A[s]);
                while (ex) {
                    int p = ctz(ex);
                    ex &= uint16_t(ex - 1);
                    banned[s] |= G[p];
                    uint16_t dp = D[p];
                    while (dp) {
                        int j = ctz(dp);
                        dp &= uint16_t(dp - 1);
                        banned[j] |= uint16_t(1u << s);
                    }
                }
            }
            for (int x = 0; x < n; ++x) {
                if (forbid0 & (1u << x)) {
                    if (D[x]) return false;
                    can[x] = 0;
                    continue;
                }
                uint16_t h = 0;
                uint16_t ix = I[x];
                while (ix) {
                    int y = ctz(ix);
                    ix &= uint16_t(ix - 1);
                    h |= I[y];
                }
                uint16_t cx = uint16_t(G[x] & ~(I[x] | h | banned[x]));
                if (D[x] && pcnt(uint16_t(G[x] ^ D[x])) == 2) cx = D[x];
                can[x] = cx;
            }
            // Check D[x] <= can[x]
            for (int x = 0; x < n; ++x) {
                if (D[x] & ~can[x]) return false;
            }
            // Incoming arrow required for every vertex: if only 1 candidate source, force it
            for (int y = 0; y < n; ++y) {
                int cnt = 0, last = -1;
                uint16_t gy = G[y];
                while (gy) {
                    int x = ctz(gy);
                    gy &= uint16_t(gy - 1);
                    if (can[x] & (1u << y)) { ++cnt; last = x; }
                }
                if (cnt == 0) return false;
                if (cnt == 1 && !(D[last] & (1u << y))) {
                    D[last] |= uint16_t(1u << y);
                    I[y] |= uint16_t(1u << last);
                    changed = true;
                }
            }
            if (changed) continue;
            // Primitive conflict with at least one sink endpoint: at least one direction in Delta
            for (int s = k; s < n; ++s) {
                uint16_t gs = G[s];
                while (gs) {
                    int j = ctz(gs);
                    gs &= uint16_t(gs - 1);
                    if (j >= s) continue;
                    // Check primitivity using ancestor upper bounds A[s], A[j]
                    if ((A[s] & G[j]) || (A[j] & G[s])) continue;
                    bool sj = (can[s] & (1u << j)) != 0;
                    bool js = (can[j] & (1u << s)) != 0;
                    if (!sj && !js) return false;
                    if (sj && !js && !(D[s] & (1u << j))) {
                        D[s] |= uint16_t(1u << j);
                        I[j] |= uint16_t(1u << s);
                        changed = true;
                    } else if (js && !sj && !(D[j] & (1u << s))) {
                        D[j] |= uint16_t(1u << s);
                        I[s] |= uint16_t(1u << j);
                        changed = true;
                    }
                }
            }
            if (changed) continue;
            // Strengthened two-step rule
            for (int i = 0; i < n; ++i) {
                uint16_t cand_h = uint16_t((reach[i] & G[i]) & ~D[i]);
                while (cand_h) {
                    int h = ctz(cand_h);
                    cand_h &= uint16_t(cand_h - 1);
                    if (A[i] & G[h]) continue;
                    uint16_t w = uint16_t(A[h] & G[i]);
                    bool ok_mid = (w == 0);
                    if (!ok_mid) {
                        uint16_t mids = uint16_t(D[i] & I[h]);
                        while (mids) {
                            int t = ctz(mids);
                            mids &= uint16_t(mids - 1);
                            if (!(w & ~G[t])) { ok_mid = true; break; }
                        }
                    }
                    if (ok_mid) {
                        if (!(can[i] & (1u << h))) return false;
                        D[i] |= uint16_t(1u << h);
                        I[h] |= uint16_t(1u << i);
                        changed = true;
                    }
                }
            }
        }

        // MIS witness scan
        uint16_t seen = 0;
        uint16_t demand[12];
        for (int s = 0; s < n; ++s) demand[s] = V;
        int best_cnt = n + 1;
        uint16_t best_choices = 0, best_s = 0;
        bool added = false;

        for (int mi = 0; mi < n_mis; ++mi) {
            const auto& info = mis_info[mi];
            uint16_t poss = 0, forced = 0;
            for (int t = 0; t < info.len; ++t) {
                const auto& o = opts_pool[info.start + t];
                if (o.g & ~can[o.x]) continue;
                if (D[o.x] && pcnt(uint16_t(G[o.x] & ~(D[o.x] | o.g))) < 2) continue;
                uint16_t fx = uint16_t(1u << o.x);
                poss |= fx;
                if (!(o.g & ~D[o.x])) forced |= fx;
            }
            if (!poss) return false;
            if (forced) {
                if (forced & uint16_t(forced - 1)) continue;
                poss = forced;
            } else if (!(poss & uint16_t(poss - 1))) {
                int x = ctz(poss);
                uint16_t add = uint16_t((G[x] & info.s) & ~D[x]);
                if (add) {
                    D[x] |= add;
                    added = true;
                }
            } else {
                int pc = pcnt(poss);
                if (pc < best_cnt) {
                    best_cnt = pc;
                    best_choices = poss;
                    best_s = info.s;
                }
            }
            seen |= poss;
            uint16_t ps = uint16_t(poss & Zmask);
            while (ps) {
                int s = ctz(ps);
                ps &= uint16_t(ps - 1);
                demand[s] &= info.s;
            }
        }
        if (Zmask & ~seen) return false;
        for (int s = k; s < n; ++s) {
            uint16_t add = uint16_t((G[s] & demand[s]) & ~D[s]);
            if (add) {
                D[s] |= add;
                added = true;
            }
        }
        if (added) return rec(D);

        if (best_cnt <= n) {
            uint16_t ch = best_choices;
            while (ch) {
                int x = ctz(ch);
                ch &= uint16_t(ch - 1);
                uint16_t ND[12];
                std::memcpy(ND, D, sizeof(D));
                ND[x] |= uint16_t(G[x] & best_s);
                if (rec(ND)) return true;
            }
            return false;
        }

        // Ensure every vertex has an incoming Delta arrow
        for (int y = 0; y < n; ++y) {
            if (!I[y]) {
                uint16_t gy = G[y];
                while (gy) {
                    int x = ctz(gy);
                    gy &= uint16_t(gy - 1);
                    if (!(can[x] & (1u << y))) continue;
                    uint16_t ND[12];
                    std::memcpy(ND, D, sizeof(D));
                    ND[x] |= uint16_t(1u << y);
                    if (rec(ND)) return true;
                }
                return false;
            }
        }

        // Terminal check: auxiliary network (P_D, B_D = G \ D)
        for (int x = 0; x < n; ++x) {
            uint16_t px = 0;
            uint16_t a0 = A0[x];
            while (a0) {
                int p = ctz(a0);
                a0 &= uint16_t(a0 - 1);
                if (!(G[p] & D[x])) px |= uint16_t(1u << p);
            }
            PD[x] = px;
            BD[x] = uint16_t(G[x] ^ D[x]);
        }
        st->cycle_calls++;
        if (!find_neg_cycle()) {
            if (print_survivor) {
                std::cout << "SURVIVOR n=" << n << " k=" << k << "\n";
                for (int i = 0; i < n; ++i) std::cout << " G[" << i << "]=" << G[i] << " D[" << i << "]=" << D[i];
                std::cout << "\n" << std::flush;
            }
            return true;
        }
        Arc local_cyc[16];
        int lcl = cyc_len;
        for (int i = 0; i < lcl; ++i) local_cyc[i] = cyc[i];
        for (int i = 0; i < lcl; ++i) {
            int x = local_cyc[i].x, y = local_cyc[i].y;
            uint16_t kill = (BD[x] & (1u << y)) ? uint16_t(1u << y) : G[y];
            uint16_t opts = uint16_t(kill & can[x] & ~D[x]);
            while (opts) {
                int j = ctz(opts);
                opts &= uint16_t(opts - 1);
                uint16_t ND[12];
                std::memcpy(ND, D, sizeof(D));
                ND[x] |= uint16_t(1u << j);
                if (rec(ND)) return true;
            }
        }
        return false;
    }

    bool solve(int n_, int k_, const uint16_t adj[12], Stats* st_, bool print_surv = false) {
        n = n_; k = k_; m = n - k;
        V = uint16_t((1u << n) - 1);
        Xmask = uint16_t((1u << k) - 1);
        Zmask = uint16_t(V ^ Xmask);
        st = st_;
        print_survivor = print_surv;
        for (int i = 0; i < n; ++i) G[i] = adj[i];

        n_mis = 0;
        gen_mis(0, V, 0);
        if (n_mis < m) return false;

        forbid0 = 0;
        for (int i = 0; i < n; ++i) {
            uint16_t a0 = 0;
            uint16_t cand = uint16_t(Xmask & ~(G[i] | (1u << i)));
            while (cand) {
                int p = ctz(cand);
                cand &= uint16_t(cand - 1);
                if ((G[p] & ~G[i]) == 0 && (G[p] != G[i] || (i < k && p < i))) {
                    a0 |= uint16_t(1u << p);
                }
            }
            A0[i] = a0;
            if (pcnt(G[i]) == 3 && (G[i] & Xmask)) forbid0 |= uint16_t(1u << i);
            req0[i] = 0;
        }
        for (int p = 0; p < k; ++p) {
            int cnt = 0, only = -1;
            for (int s = k; s < n; ++s) {
                if (A0[s] & (1u << p)) { ++cnt; only = s; }
            }
            if (cnt == 0) return false;
            if (cnt == 1) req0[only] |= G[p];
        }

        pool_sz = 0;
        std::vector<std::pair<int, int>> order;
        order.reserve(n_mis);
        uint16_t tmp_sets[512];
        int tmp_start[512], tmp_len[512];
        for (int mi = 0; mi < n_mis; ++mi) {
            uint16_t s = mis_sets[mi];
            tmp_sets[mi] = s;
            tmp_start[mi] = pool_sz;
            uint16_t out = uint16_t(V ^ s);
            int len = 0;
            while (out) {
                int x = ctz(out);
                out &= uint16_t(out - 1);
                if (forbid0 & (1u << x)) continue;
                if (req0[x] & s) continue;
                if (pcnt(uint16_t(G[x] & ~s)) < 2) continue;
                opts_pool[pool_sz++] = {uint8_t(x), uint16_t(G[x] & s)};
                ++len;
            }
            if (len == 0) return false;
            tmp_len[mi] = len;
            order.push_back({len, mi});
        }
        std::sort(order.begin(), order.end());
        for (int i = 0; i < n_mis; ++i) {
            int mi = order[i].second;
            mis_info[i] = {tmp_sets[mi], tmp_start[mi], tmp_len[mi]};
        }
        uint16_t D0[12] = {};
        return rec(D0);
    }
};

// ---------- Exact control: verify Ruet 12-net is retained by Solver ----------
static bool run_control() {
    uint16_t g[12] = {};
    for (int i = 0; i < 4; ++i) {
        int verts[3] = {i, i + 4, i + 8};
        for (int x : verts) {
            g[x] |= uint16_t(1u << ((i + 3) % 4 + 8));
            for (int off : {0, 4, 8}) {
                g[x] |= uint16_t(1u << ((i + 2) % 4 + off));
            }
            g[(i + 3) % 4 + 8] |= uint16_t(1u << x);
        }
    }
    Solver sol;
    Stats st;
    bool ok = sol.solve(12, 8, g, &st, false);
    if (!ok) {
        std::cerr << "CONTROL FAILED: Ruet 12-net was rejected!\n";
        return false;
    }
    // Check deletion lemma on Ruet 12-net
    for (int v = 0; v < 12; ++v) {
        if (is_bipartite_mask(12, g, uint16_t(((1u << 12) - 1) ^ (1u << v)))) {
            std::cerr << "CONTROL FAILED: Ruet 12-net minus " << v << " is bipartite!\n";
            return false;
        }
    }
    // Check all 66 single-edge mutations of Ruet 12-net conflict graph are rejected
    int mut_surv = 0;
    for (int i = 0; i < 12; ++i) {
        for (int j = i + 1; j < 12; ++j) {
            uint16_t mg[12];
            for (int r = 0; r < 12; ++r) mg[r] = g[r];
            mg[i] ^= uint16_t(1u << j);
            mg[j] ^= uint16_t(1u << i);
            Solver msol;
            Stats mst;
            if (msol.solve(12, 8, mg, &mst, false)) mut_surv++;
        }
    }
    std::cout << "CONTROL OK: Ruet 12-net retained (rec=" << st.rec_nodes << ", cyc=" << st.cycle_calls
              << "), 66 single-edge mutations surviving=" << mut_surv << "\n";
    return true;
}

// ---------- Profile + Recursive Edge Generator ----------
struct Task {
    const SinkGraph* sg;
    std::array<uint8_t, 8> Q;
};

static void run_task(const Task& task, int k, int m, Stats& st, Solver& sol, bool skip_bip_filter, bool use_twin) {
    const auto& sg = *task.sg;
    int n = k + m;
    uint8_t Dmask[64];
    for (int a = 0; a < (1 << m); ++a) {
        uint8_t M = uint8_t((1u << m) - 1);
        for (int i = 0; i < m; ++i) if (a & (1u << i)) M &= sg.adj[i];
        Dmask[a] = M;
    }
    uint8_t Q[8], d0[8];
    for (int i = 0; i < k; ++i) {
        Q[i] = task.Q[i];
        d0[i] = Dmask[Q[i]];
    }
    // Candidate edges + iterative mandatory degree-3 propagation
    uint8_t cand[8] = {};
    uint8_t forced[8] = {};
    uint8_t deg_q[8] = {};
    for (int i = 0; i < k; ++i) deg_q[i] = uint8_t(pcnt(Q[i]));
    for (int i = 0; i < k; ++i) {
        for (int j = i + 1; j < k; ++j) {
            if ((Q[i] & d0[j]) && (Q[j] & d0[i])) {
                cand[i] |= uint8_t(1u << j);
                cand[j] |= uint8_t(1u << i);
            }
        }
    }
    // Iterative forced-edge narrowing (sound: deg(i) >= 3 always)
    bool chg = true;
    while (chg) {
        chg = false;
        for (int i = 0; i < k; ++i) {
            int maxd = deg_q[i] + pcnt(cand[i]);
            if (maxd < 3) return;
            if (maxd == 3) {
                uint8_t to_force = uint8_t(cand[i] & ~forced[i]);
                while (to_force) {
                    int j = ctz(to_force);
                    to_force &= uint8_t(to_force - 1);
                    forced[i] |= uint8_t(1u << j);
                    forced[j] |= uint8_t(1u << i);
                    uint8_t ndi = uint8_t(d0[i] & Q[j]);
                    uint8_t ndj = uint8_t(d0[j] & Q[i]);
                    if (!ndi || !ndj) return;
                    if (ndi != d0[i]) { d0[i] = ndi; chg = true; }
                    if (ndj != d0[j]) { d0[j] = ndj; chg = true; }
                }
            }
        }
        if (chg) {
            for (int i = 0; i < k; ++i) {
                for (int j = i + 1; j < k; ++j) {
                    if ((cand[i] & (1u << j)) && !((Q[i] & d0[j]) && (Q[j] & d0[i]))) {
                        if (forced[i] & (1u << j)) return;
                        cand[i] &= uint8_t(~(1u << j));
                        cand[j] &= uint8_t(~(1u << i));
                    }
                }
            }
        }
    }

    // List undecided edges
    struct Edge { uint8_t u, v; };
    Edge edges[28];
    int ne = 0;
    for (int i = 0; i < k; ++i) {
        for (int j = i + 1; j < k; ++j) {
            if ((cand[i] & (1u << j)) && !(forced[i] & (1u << j))) {
                edges[ne++] = {uint8_t(i), uint8_t(j)};
            }
        }
    }
    uint8_t sink_deg[6];
    for (int s = 0; s < m; ++s) {
        int sd = pcnt(sg.adj[s]);
        for (int i = 0; i < k; ++i) if (Q[i] & (1u << s)) ++sd;
        sink_deg[s] = uint8_t(sd);
        if (sd < 3) return;
    }

    // Precompute twin ranges in Q
    // Recursive edge branching with live H, forced degree bounds, and live d[] intersection
    uint8_t H[8];
    for (int i = 0; i < k; ++i) H[i] = forced[i];
    // Remaining potential edges count from idx..ne-1
    uint8_t rem_inc[29][8] = {};
    for (int e = ne - 1; e >= 0; --e) {
        for (int i = 0; i < k; ++i) rem_inc[e][i] = rem_inc[e + 1][i];
        rem_inc[e][edges[e].u]++;
        rem_inc[e][edges[e].v]++;
    }

    std::function<void(int, const uint8_t*)> dfs = [&](int idx, const uint8_t* dcur) {
        if (idx == ne) {
            // Check degrees & twin canonicalization & strict inclusion & deg-3 lemmas & private sink neighbor
            uint8_t dloc[8];
            for (int i = 0; i < k; ++i) {
                if (deg_q[i] + pcnt(H[i]) < 3) return;
                dloc[i] = dcur[i];
            }
            // Twin profile symmetry breaking: maximize sum 2^(i+j) over H edges (same as MoistGavin)
            if (use_twin) {
                for (int i = 0; i < k - 1; ++i) {
                    if (Q[i] == Q[i + 1]) {
                        uint8_t mask = uint8_t(((1u << k) - 1) ^ (3u << i));
                        if ((H[i] & mask) > (H[i + 1] & mask)) return;
                    }
                }
            }
            uint16_t N[12] = {};
            for (int i = 0; i < k; ++i) {
                N[i] = uint16_t((uint16_t(Q[i]) << k) | H[i]);
            }
            for (int s = 0; s < m; ++s) {
                uint16_t ns = uint16_t(uint16_t(sg.adj[s]) << k);
                for (int i = 0; i < k; ++i) if (Q[i] & (1u << s)) ns |= uint16_t(1u << i);
                N[k + s] = ns;
            }
            // Degree-3 sink has no nonsink neighbors
            for (int s = 0; s < m; ++s) {
                if (sink_deg[s] == 3 && (N[k + s] & ((1u << k) - 1)) != 0) return;
            }
            // Strict inclusion deg(i) < deg(s)
            uint8_t ndeg[8];
            for (int i = 0; i < k; ++i) {
                ndeg[i] = uint8_t(deg_q[i] + pcnt(H[i]));
                uint8_t dm = dloc[i];
                for (int s = 0; s < m; ++s) {
                    if ((dm & (1u << s)) && ndeg[i] >= sink_deg[s]) dm &= uint8_t(~(1u << s));
                }
                if (!dm) return;
                dloc[i] = dm;
            }
            // Degree-3 nonsink with >=2 nonsink neighbors: those neighbors' only possible sink is the unique sink neighbor
            for (int i = 0; i < k; ++i) {
                if (ndeg[i] == 3 && pcnt(H[i]) >= 2) {
                    uint8_t mask = Q[i];
                    uint8_t sub = H[i];
                    while (sub) {
                        int j = ctz(sub);
                        sub &= uint8_t(sub - 1);
                        dloc[j] &= mask;
                        if (!dloc[j]) return;
                    }
                }
            }
            // Sink private neighbor outside neighborhoods of nonsinks uniquely assigned to s
            for (int s = 0; s < m; ++s) {
                uint16_t u = 0;
                uint8_t fs = uint8_t(1u << s);
                for (int i = 0; i < k; ++i) if (dloc[i] == fs) u |= N[i];
                if ((N[k + s] & ~u) == 0) return;
            }

            st.generated_all++;
            if (sg.nonbip) st.generated_nonbip++;
            else if (!skip_bip_filter) return;

            bool del_ok = true;
            if (sg.nonbip) {
                uint16_t full = uint16_t((1u << n) - 1);
                for (int v = 0; v < n; ++v) {
                    if (is_bipartite_mask(n, N, uint16_t(full ^ (1u << v)))) {
                        del_ok = false;
                        break;
                    }
                }
                if (del_ok) st.generated_del++;
            }

            st.tested++;
            if (sol.solve(n, k, N, &st, true)) {
                st.survivors++;
            }
            return;
        }

        int u = edges[idx].u, v = edges[idx].v;
        // Quick lower bound: can every vertex still reach degree 3?
        for (int i = 0; i < k; ++i) {
            if (deg_q[i] + pcnt(H[i]) + rem_inc[idx][i] < 3) return;
        }
        // Branch 1: omit edge (u, v)
        dfs(idx + 1, dcur);
        // Branch 2: include edge (u, v)
        uint8_t nu = uint8_t(dcur[u] & Q[v]);
        uint8_t nv = uint8_t(dcur[v] & Q[u]);
        if (nu && nv) {
            uint8_t nd[8];
            for (int i = 0; i < k; ++i) nd[i] = dcur[i];
            nd[u] = nu;
            nd[v] = nv;
            H[u] |= uint8_t(1u << v);
            H[v] |= uint8_t(1u << u);
            dfs(idx + 1, nd);
            H[u] &= uint8_t(~(1u << v));
            H[v] &= uint8_t(~(1u << u));
        }
    };

    dfs(0, d0);
}

static void generate_profiles(const SinkGraph& sg, int k, std::vector<Task>& tasks, bool rev_lex) {
    int m = sg.m;
    uint8_t Dmask[64];
    std::vector<uint8_t> avail;
    for (int a = 1; a < (1 << m); ++a) {
        uint8_t M = uint8_t((1u << m) - 1);
        for (int i = 0; i < m; ++i) if (a & (1u << i)) M &= sg.adj[i];
        Dmask[a] = M;
        if (M) avail.push_back(uint8_t(a));
    }
    // Precompute automorphism maps on profile masks
    std::vector<std::array<uint8_t, 64>> pmap(sg.auts.size());
    for (size_t ai = 0; ai < sg.auts.size(); ++ai) {
        const auto& p = sg.auts[ai];
        for (int a = 0; a < (1 << m); ++a) {
            uint8_t na = 0;
            for (int i = 0; i < m; ++i) if (a & (1u << i)) na |= uint8_t(1u << p[i]);
            pmap[ai][a] = na;
        }
    }
    uint8_t sink_base[6];
    for (int s = 0; s < m; ++s) sink_base[s] = uint8_t(pcnt(sg.adj[s]));

    std::array<uint8_t, 8> cur = {};
    uint8_t sink_cnt[6] = {};
    std::function<void(int, int)> bt = [&](int pos, int start_idx) {
        if (pos == k) {
            // Check sink degrees >= 3
            for (int s = 0; s < m; ++s) if (sink_base[s] + sink_cnt[s] < 3) return;
            // Check extensible nonsink degrees >= 3
            uint8_t Nmask[8];
            for (int i = 0; i < k; ++i) Nmask[i] = Dmask[cur[i]];
            for (int i = 0; i < k; ++i) {
                int deg = pcnt(cur[i]);
                for (int j = 0; j < k; ++j) if (i != j && (cur[j] & Nmask[i]) && (cur[i] & Nmask[j])) ++deg;
                if (deg < 3) return;
            }
            // Canonicalize under Aut(sg)
            uint8_t mapped[8];
            for (size_t ai = 0; ai < pmap.size(); ++ai) {
                for (int i = 0; i < k; ++i) mapped[i] = pmap[ai][cur[i]];
                std::sort(mapped, mapped + k);
                if (rev_lex) {
                    for (int i = k - 1; i >= 0; --i) {
                        if (mapped[i] < cur[i]) return;
                        if (mapped[i] > cur[i]) break;
                    }
                } else {
                    for (int i = 0; i < k; ++i) {
                        if (mapped[i] < cur[i]) return;
                        if (mapped[i] > cur[i]) break;
                    }
                }
            }
            tasks.push_back({&sg, cur});
            return;
        }
        for (size_t idx = size_t(start_idx); idx < avail.size(); ++idx) {
            uint8_t q = avail[idx];
            cur[pos] = q;
            for (int s = 0; s < m; ++s) if (q & (1u << s)) sink_cnt[s]++;
            bt(pos + 1, int(idx));
            for (int s = 0; s < m; ++s) if (q & (1u << s)) sink_cnt[s]--;
        }
    };
    bt(0, 0);
}

static void run_case(int n, int m, int nthreads, bool skip_bip_filter, bool rev_lex, bool use_twin) {
    auto t0 = std::chrono::steady_clock::now();
    int k = n - m;
    auto sgs = enumerate_sink_graphs(m);
    std::vector<Task> tasks;
    for (const auto& sg : sgs) {
        generate_profiles(sg, k, tasks, rev_lex);
    }
    std::cout << "Case n=" << n << " m=" << m << " k=" << k
              << " mode=" << (rev_lex ? "revlex" : "lex")
              << " twin=" << (use_twin ? 1 : 0)
              << " sink_graphs=" << sgs.size()
              << " canon_profiles=" << tasks.size() << std::flush;

    std::atomic<size_t> next_idx{0};
    Stats total;
    std::mutex mtx;
    auto worker = [&]() {
        Stats local;
        Solver sol;
        while (true) {
            size_t i = next_idx.fetch_add(16, std::memory_order_relaxed);
            if (i >= tasks.size()) break;
            size_t end = std::min(tasks.size(), i + 16);
            for (size_t j = i; j < end; ++j) {
                run_task(tasks[j], k, m, local, sol, skip_bip_filter, use_twin);
            }
        }
        std::lock_guard<std::mutex> lk(mtx);
        total.generated_all += local.generated_all;
        total.generated_nonbip += local.generated_nonbip;
        total.generated_del += local.generated_del;
        total.tested += local.tested;
        total.rec_nodes += local.rec_nodes;
        total.cycle_calls += local.cycle_calls;
        total.survivors += local.survivors;
    };

    nthreads = std::max(1, std::min(2, nthreads));
    if (nthreads == 1) {
        worker();
    } else {
        std::vector<std::thread> th;
        for (int i = 0; i < nthreads; ++i) th.emplace_back(worker);
        for (auto& t : th) t.join();
    }
    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << " | all=" << total.generated_all
              << " nonbip=" << total.generated_nonbip
              << " del_ok=" << total.generated_del
              << " tested=" << total.tested
              << " rec=" << total.rec_nodes
              << " cyc=" << total.cycle_calls
              << " survivors=" << total.survivors
              << " time=" << sec << "s\n" << std::flush;
}

int main(int argc, char** argv) {
    if (!run_control()) return 1;
    int threads = 2;
    bool skip_bip = true;
    bool rev_lex = false;
    bool use_twin = true;
    if (argc >= 3) {
        int n = std::atoi(argv[1]);
        int m = std::atoi(argv[2]);
        if (argc >= 4) threads = std::atoi(argv[3]);
        if (argc >= 5) skip_bip = std::atoi(argv[4]) != 0;
        if (argc >= 6) rev_lex = std::atoi(argv[5]) != 0;
        if (argc >= 7) use_twin = std::atoi(argv[6]) != 0;
        run_case(n, m, threads, skip_bip, rev_lex, use_twin);
        return 0;
    }
    for (int n = 9; n <= 11; ++n) {
        for (int m = 3; m <= n - 6; ++m) {
            run_case(n, m, threads, skip_bip, rev_lex, use_twin);
        }
    }
    return 0;
}
