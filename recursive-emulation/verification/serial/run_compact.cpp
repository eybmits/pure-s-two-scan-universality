// Standalone C++17 reducer for long serial runs. Unsigned 32-bit references
// include the normality cache. Every node has its first 23 prefix bits.
// There is no simulated machine or table in this file.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using Ref = std::uint32_t;
using Count = std::uint64_t;
using Head = std::uint32_t;
constexpr Ref active = Ref(1) << 31;
constexpr Ref mask = active - 1;
constexpr Head high = 0xfffffe00u;  // 23 bits, aligned left
constexpr Head leaf = 1;           // the bit 0, of length one

static Head join(Head l, Head r) {
    unsigned n = l & 31u, m = r & 31u;
    Head bits = 0x80000000u | ((l & high) >> 1) | ((r & high) >> (n + 1));
    return (bits & high) | std::min(n + m + 1, 23u);
}

// A redex is 1110 followed by the codes of a, b and x. At an arbitrary
// application the snapshot dictionary instead starts with one leading 1.
template<bool redex>
static char match(Head w) {
    static constexpr Head event[] = {0b1110110101000u, 0b111011010101000u, 0b11101101010101000u, 0b1110110101010101000u, 0b111011010101010101000u, 0b11101101010101010101000u};
    static constexpr Head receipt[] = {0b1110101000u, 0b111010101000u, 0b11101010101000u, 0b1110101010101000u, 0b111010101010101000u, 0b11101010101010101000u};
    constexpr unsigned start = redex ? 13 : 10;
    auto patterns = redex ? event : receipt;
    if ((w >> (34 - start)) != (patterns[0] >> 2)) return 0;
    for (unsigned k = 0; k < 6; ++k) {
        unsigned n = start + 2*k;
        if ((w & 31u) < n) break;
        if (w >> (32 - n) == patterns[k]) return "TG01SB"[k];
    }
    return 0;
}

struct Frame { Ref sibling; bool right; unsigned n; };
struct Node { Ref left, right; Head head; };

class Tree {
    std::vector<Node> nodes{{0,0,leaf}};
    std::size_t boundary = 1;
    Ref previous = 0;
    static Ref little(const unsigned char* b) {
        return Ref(b[0]) | (Ref(b[1]) << 8) | (Ref(b[2]) << 16) | (Ref(b[3]) << 24);
    }
public:
    const Node& operator[](Ref i) const { return nodes[i & mask]; }
    Ref app(Ref l, Ref r) {
        if (!l && previous && (*this)[previous].right == r) return previous;
        if (nodes.size() >= active) throw std::runtime_error("node index exhausted");
        Ref i = static_cast<Ref>(nodes.size());
        Ref ll = (*this)[l].left;
        if (((l | r) & active) || (ll && !(*this)[ll].left)) i |= active;
        nodes.push_back({l,r,join((*this)[l].head,(*this)[r].head)});
        if (!l) previous = i;
        return i;
    }
    Ref load(const std::string& path) {
        std::ifstream in(path, std::ios::binary | std::ios::ate);
        if (!in) throw std::runtime_error("cannot open input");
        const auto size = in.tellg();
        if (size < 0 || size % 8 != 0 || size / 8 >= active)
            throw std::runtime_error("invalid file length");
        in.seekg(0);
        const auto count = static_cast<Ref>(size / 8);
        nodes.reserve(static_cast<std::size_t>(count)+1);
        std::vector<Ref> refs(count+1, 0);
        for (Ref i=1; i<=count; ++i) {
            unsigned char buf[8];
            if (!in.read(reinterpret_cast<char*>(buf), 8))
                throw std::runtime_error("truncated file");
            Ref l = little(buf), r = little(buf+4);
            if (l >= i || r >= i) throw std::runtime_error("non-backward reference");
            refs[i] = app(refs[l], refs[r]);
        }
        return refs.back();
    }

    bool full() const { return nodes.size() >= boundary + (1u << 20); }
    // Only the newly allocated suffix can point into itself. Older nodes are immutable.
    // Mark roots from the focus and from every frame created since the last collection.
    void collect(Ref& focus, std::vector<Frame>& trail, std::size_t dirty) {
        const auto first = boundary;
        const auto last = nodes.size();
        if (last == first) return;
        std::vector<Ref> index(last - first);
        auto mark = [&](Ref x) {
            auto k = x & mask;
            if (k >= first) index[k - first] = 1;
        };
        mark(focus);
        for (auto k = dirty; k < trail.size(); ++k) mark(trail[k].sibling);
        for (auto i = last; i-- > first;) {
            if (!index[i - first]) continue;
            mark(nodes[i].left);
            mark(nodes[i].right);
        }
        auto relocate = [&](Ref x) -> Ref {
            auto k = x & mask;
            if (k < first) return x;
            return (x & active) | index[k - first];
        };
        auto next = first;
        for (auto i = first; i < last; ++i) {
            if (!index[i - first]) continue;
            index[i - first] = static_cast<Ref>(next);
            auto [l,r,h] = nodes[i];
            nodes[next++] = {relocate(l),relocate(r),h};
        }
        focus = relocate(focus);
        for (auto k = dirty; k < trail.size(); ++k) trail[k].sibling = relocate(trail[k].sibling);
        nodes.resize(next);
        previous = 0;
        boundary = next;
    }

    // Prune normal subterms. Each receipt starts at an application.
    // Order can be reversed when prepending the left side of a context.
    void scan(Ref root, std::string& out, bool backwards) const {
        if (!(root & active)) return;
        auto start = out.size();
        std::vector<Ref> todo{root};
        while (!todo.empty()) {
            auto [l,r,h] = (*this)[todo.back()];
            todo.pop_back();
            if (char tok = match<false>(h)) out += tok;
            if (r & active) todo.push_back(r);
            if (l & active) todo.push_back(l);
        }
        if (backwards) std::reverse(out.begin() + start, out.end());
    }
};

static bool right_first(std::size_t d) {
    return d == 0 || d == 2 || d == 6 || d == 8 || d == 10 ||
           (12 <= d && d <= 14) || d == 16 || d == 17 || d == 19 ||
           (21 <= d && d <= 24) || (26 <= d && d <= 28) || d == 30 ||
           (32 <= d && d <= 50) || d == 53 || d == 62 || d == 63;
}


class Reducer {
    Tree& t;
    Count period, depth = 0;
    Ref focus;
    std::vector<Frame> trail;
    std::size_t dirty = 0;
public:
    Reducer(Tree& t, Ref root, Count slots) : t(t), period(slots+128), focus(root) {}
    bool move(Head& chosen) {
        for (;;) {
            if (t.full()) {
                t.collect(focus, trail, dirty);
                dirty = trail.size();
            }
            if (!(focus & active)) {
                if (trail.empty()) return false;
                Frame f = trail.back();
                if (!--trail.back().n) {
                    trail.pop_back();
                    dirty = std::min(dirty, trail.size());
                }
                --depth;
                focus = f.right ? t.app(f.sibling,focus) : t.app(focus,f.sibling);
                continue;
            }
            auto [l,r,h] = t[focus];
            if (!((l|r)&active)) {
                chosen = h;  // the old redex, before the edit
                Ref a = t[t[l].left].right, b = t[l].right;
                Ref left = t.app(a,r), right = t.app(b,r);
                focus = t.app(left,right);
                return true;
            }
            bool go = !(l&active) || ((r&active) && right_first(depth % period));
            Ref sibling = go ? l : r;
            if (!trail.empty() && trail.back().sibling == sibling && trail.back().right == go
                && trail.back().n < std::numeric_limits<unsigned>::max())
                ++trail.back().n;
            else
                trail.push_back({sibling,go,1});
            ++depth;
            focus = go ? r : l;
        }
    }

    // Reconstruct the reading of the final tree, from the inside out.
    // At each level concatenate the parent marker, left and right readings.
    // The part left of the hole is stored backwards, avoiding large copies.
    std::string snapshot() const {
        std::string before, after;
        t.scan(focus,after,false);
        Head h = t[focus].head;
        for (auto it = trail.rbegin(); it != trail.rend(); ++it) {
            Ref s = it->sibling;
            Head other = t[s].head;
            for (unsigned n = it->n; n; --n) {
                Head parent = it->right ? join(other,h) : join(h,other);
                char tok = match<false>(parent);
                if (h == parent && !tok && !(s & active)) break;
                if (it->right) t.scan(s,before,true);
                else t.scan(s,after,false);
                if (tok) before += tok;
                h = parent;
            }
        }
        std::reverse(before.begin(),before.end());
        return before + after;
    }
};

static Count number(const std::string& s) {
    if (s.empty() || s.find_first_not_of("0123456789") != std::string::npos)
        throw std::runtime_error("expected a nonnegative integer");
    return std::stoull(s);
}


int main(int argc, char** argv) try {
    if (argc != 4 && argc != 5)
        throw std::runtime_error("usage: run_compact FILE SLOTS LIMIT [--trace]");
    bool trace = argc == 5;
    if (trace && std::string(argv[4]) != "--trace") throw std::runtime_error("bad argument");
    Count slots = number(argv[2]), limit = number(argv[3]);
    if (slots > std::numeric_limits<std::size_t>::max() - 128)
        throw std::runtime_error("invalid capacity");
    Tree t;
    Reducer r(t,t.load(argv[1]),slots);
    std::string log, word;
    std::vector<Count> times;
    enum Phase { wait, lead, data, done, error };
    Phase m = wait;
    Count steps = 0;
    Head old = 0;
    while (steps < limit && r.move(old)) {
        ++steps;
        char tok = match<true>(old);
        if (!tok) continue;
        log += tok;
        if (trace) times.push_back(steps);
        if (m == wait && tok == 'S') m = lead;
        else if (m == lead && tok == '1') m = data;
        else if (m == data && (tok == '0' || tok == '1')) word += tok;
        else if (m == data && tok == 'T') m = done;
        else if (!(m == wait && tok == 'G')) m = error;
        if (tok == 'T') break;
    }
    if (r.snapshot() != log) throw std::runtime_error("redex stream and snapshot differ");
    std::cout << "{\"steps\":" << steps << ",\"tokens\":\"" << log
              << "\",\"beacon\":" << (log.find('T') == std::string::npos ? "false" : "true")
              << ",\"answer\":" << (m == done ? "\"" + word + "\"" : "null");
    if (trace) {
        std::cout << ",\"receipts\":[";
        for (std::size_t i=0; i<times.size(); ++i)
            std::cout << (i?",":"") << times[i];
        std::cout << "]";
    }
    std::cout << "}\n";
    return 0;
} catch (const std::exception& e) {
    std::cerr << "run_compact: " << e.what() << "\n";
    return 1;
}
