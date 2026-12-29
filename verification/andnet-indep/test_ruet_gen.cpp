#define main indep_verify_orig_main
#include "indep_verify.cpp"
#undef main

int main() {
    uint16_t rg[12] = {};
    for (int i = 0; i < 4; ++i) {
        int verts[3] = {i, i + 4, i + 8};
        for (int x : verts) {
            rg[x] |= uint16_t(1u << ((i + 3) % 4 + 8));
            for (int off : {0, 4, 8}) rg[x] |= uint16_t(1u << ((i + 2) % 4 + off));
            rg[(i + 3) % 4 + 8] |= uint16_t(1u << x);
        }
    }
    SinkGraph sg;
    sg.m = 4;
    for (int s = 0; s < 4; ++s) {
        uint8_t adj = 0;
        for (int t = 0; t < 4; ++t) if (rg[8 + s] & (1u << (8 + t))) adj |= uint8_t(1u << t);
        sg.adj[s] = adj;
    }
    Task task;
    task.sg = &sg;
    for (int i = 0; i < 8; ++i) task.Q[i] = uint8_t(rg[i] >> 8);
    std::sort(task.Q.begin(), task.Q.end());
    Stats st;
    Solver sol;
    run_task(task, 8, 4, st, sol, true, true);
    std::cout << "Ruet (12,4) profile test (twin=1): all=" << st.generated_all
              << " nonbip=" << st.generated_nonbip
              << " del_ok=" << st.generated_del
              << " tested=" << st.tested
              << " survivors=" << st.survivors << "\n";
    Stats st2;
    Solver sol2;
    run_task(task, 8, 4, st2, sol2, true, false);
    std::cout << "Ruet (12,4) profile test (twin=0): all=" << st2.generated_all
              << " survivors=" << st2.survivors << "\n";
    return (st.survivors >= 1 && st2.survivors >= 1) ? 0 : 1;
}
