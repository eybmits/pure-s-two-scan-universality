// Standalone C++17 reducer for the binary application-pair format.
// There is no machine description, tag list or instruction table here.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Ref = std::uint32_t;
using Count = std::uint64_t;
constexpr Ref active = Ref(1) << 31;
constexpr Ref mask = active - 1;
struct Pair { Ref left, right; };

class Tree {
    std::vector<Pair> nodes{{0,0}}; // the only leaf is S
    static Ref little(const unsigned char* b) {
        return Ref(b[0]) | (Ref(b[1]) << 8) | (Ref(b[2]) << 16) | (Ref(b[3]) << 24);
    }
public:
    Pair operator[](Ref i) const { return nodes[i & mask]; }
    bool saturated(Ref l) const {
        return l && (*this)[l].left && (*this)[(*this)[l].left].left == 0;
    }
    Ref app(Ref l, Ref r) {
        if (nodes.size() >= active) throw std::runtime_error("node index exhausted");
        Ref i = static_cast<Ref>(nodes.size());
        if (((l | r) & active) || saturated(l)) i |= active;
        nodes.push_back({l,r});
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
    // Save the complete prefix of the arena through the requested root.
    // Strip every cached normality bit. The last index again denotes the root.
    void save(const std::string& path, Ref root) const {
        std::ofstream out(path, std::ios::binary);
        if (!out) throw std::runtime_error("cannot open snapshot");
        for (Ref i=1; i<=(root & mask); ++i) {
            for (Ref child : {nodes[i].left, nodes[i].right}) {
                child &= mask;
                for (int j=0; j<4; ++j) out.put(static_cast<char>((child >> (8*j)) & 255));
            }
        }
        out.close();
        if (!out) throw std::runtime_error("snapshot write failed");
    }
    std::size_t length() const { return nodes.size(); }
    void truncate(std::size_t n) { nodes.resize(n); }
};

static bool right_first(std::size_t d) {
    return d == 0 || d == 2 || d == 6 || d == 8 || d == 10 ||
           (12 <= d && d <= 14) || d == 16 || d == 17 || d == 19 ||
           (21 <= d && d <= 24) || (26 <= d && d <= 28) || d == 30 ||
           (32 <= d && d <= 50) || d == 53 || d == 62 || d == 63;
}

struct Frame { Ref sibling; bool right; };

class Reducer {
    Tree& t;
    std::size_t period;
    Ref focus;
    std::vector<Frame> trail;
public:
    Reducer(Tree& t, Ref root, std::size_t slots) : t(t), period(slots+128), focus(root) {}
    // One ordinary contraction. A normal operand remains unchanged wherever
    // it is shared. Only the selected occurrence is replaced.
    bool move() {
        for (;;) {
            if (!(focus & active)) {
                if (trail.empty()) return false;
                Frame f = trail.back();
                trail.pop_back();
                focus = f.right ? t.app(f.sibling,focus) : t.app(focus,f.sibling);
                continue;
            }
            auto [l,r] = t[focus];
            if (!((l|r)&active)) {
                if (!t.saturated(l)) throw std::logic_error("inconsistent normality");
                Ref a = t[t[l].left].right, b = t[l].right;
                Ref left = t.app(a,r), right = t.app(b,r);
                focus = t.app(left,right);
                return true;
            }
            bool go = !(l&active) || ((r&active) && right_first(trail.size() % period));
            trail.push_back({go ? l : r,go});
            focus = go ? r : l;
        }
    }
    Ref changed() const { return focus; }
    Ref snapshot() const {
        Ref x = focus;
        for (auto it=trail.rbegin(); it!=trail.rend(); ++it)
            x = it->right ? t.app(it->sibling,x) : t.app(x,it->sibling);
        return x;
    }
    std::size_t depth() const { return trail.size(); }
};

// Reader only. No routine above calls these functions.
static char pick(const Tree& t, Ref b) {
    if (!b || t[b].right != 0) return 0;
    Ref u = t[b].left;
    if (!u || t[u].left != 0) return 0;
    Ref v = t[u].right;
    if (!v || t[v].left != 0) return 0;
    Ref w = t[v].right;
    if (!w || t[w].left != 0) return 0;
    unsigned k = 0;
    for (Ref z=t[w].right; z; z=t[z].right) {
        if (t[z].left != 0 || ++k > 5) return 0;
    }
    return "TG01SB"[k];
}

// Test the general badge shape with any normal payload, even one that
// is not an output glyph. Shared occurrences are deliberately counted twice.
static bool badge(const Tree& t, Ref b) {
    if (!b || t[b].right != 0) return false;
    Ref p = t[b].left;
    for (unsigned j = 0; j < 3; ++j) {
        if (!p || t[p].left != 0) return false;
        p = t[p].right;
    }
    return !(p & active);
}

struct Reading {
    std::string tokens;
    Count visits = 0;
    Ref pending = 0, argument = 0;
};

static Reading read_tree(const Tree& t, Ref root) {
    Reading out;
    std::vector<Ref> stack{root};
    while (!stack.empty()) {
        Ref v = stack.back();
        stack.pop_back();
        ++out.visits;
        if (!(v & active)) continue;
        auto [l,r] = t[v];
        if (char tok = pick(t,l)) out.tokens += tok;
        if (!(l & active) && t.saturated(l) && badge(t,t[t[l].left].right)) {
            if (out.pending || (r & active))
                throw std::runtime_error("competing or non-innermost instruction");
            out.pending = l;
            out.argument = r;
        }
        stack.push_back(r);
        stack.push_back(l);
    }
    return out;
}

// A second detector. Summarize the raw prefix word of each DAG node by
// its first and last nine bits, its length capped at nine, and one hit bit.
// This never reads normality or uses the glyph matcher.
struct Summary {
    unsigned short prefix, suffix;
    unsigned char length;
    bool found;
};

static Summary concat(Summary a, Summary b) {
    unsigned len = a.length+b.length, n = std::min(len,9u);
    unsigned seam = (unsigned(a.suffix) << b.length) | unsigned(b.prefix);
    bool hit = a.found || b.found;
    for (unsigned i=10; i<=len; ++i) {
        hit = hit || (seam & 1023u) == 0b1110101000u;
        seam >>= 1;
    }
    unsigned first = ((unsigned(a.prefix) << b.length) | b.prefix) >> (len-n);
    unsigned last = ((unsigned(a.suffix) << b.length) | b.suffix) & 511u;
    return {static_cast<unsigned short>(first),static_cast<unsigned short>(last),
            static_cast<unsigned char>(n),hit};
}

static bool literal(const Tree& t, Ref root) {
    std::vector<Summary> summaries;
    auto end = root & mask;
    summaries.reserve(static_cast<std::size_t>(end)+1);
    summaries.push_back({0,0,1,false});
    for (Ref i=1; i<=end; ++i) {
        auto [l,r] = t[i];
        summaries.push_back(concat({1,1,1,false},concat(summaries[l&mask],summaries[r&mask])));
    }
    return summaries.back().found;
}

static std::string decode(const std::string& w, bool forward) {
    auto i = w.find_first_not_of('G');
    if (i == std::string::npos || w.compare(i,2,"S1")) return "null";
    i += 2;
    auto stop = w.find_first_not_of("01",i);
    if (stop == std::string::npos || w[stop] != 'T') return "null";
    std::string answer = w.substr(i,stop-i);
    if (!forward) std::reverse(answer.begin(),answer.end());
    return "\"" + answer + "\"";
}

static Count number(const std::string& s) {
    if (s.empty() || s.find_first_not_of("0123456789") != std::string::npos)
        throw std::runtime_error("expected a nonnegative integer");
    return std::stoull(s);
}

int main(int argc, char** argv) try {
    if (argc < 2) throw std::runtime_error(
        "usage: run_s FILE --slots N [--limit N] [--exact] [--check-each] [--literal] [--trace] [--forward] [--snapshot FILE]");
    Count slots = 0, limit = 2000000;
    std::string snapshot;
    bool exact = false, each = false, bits = false, trace = false, forward = false, supplied = false;
    for (int i=2; i<argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--slots" && i+1 < argc) { slots = number(argv[++i]); supplied = true; }
        else if (arg == "--limit" && i+1 < argc) limit = number(argv[++i]);
        else if (arg == "--snapshot" && i+1 < argc) snapshot = argv[++i];
        else if (arg == "--exact") exact = true;
        else if (arg == "--check-each") each = true;
        else if (arg == "--literal") bits = true;
        else if (arg == "--trace") trace = true;
        else if (arg == "--forward") forward = true;
        else throw std::runtime_error("unknown or incomplete argument: " + arg);
    }
    if (!supplied || slots > std::numeric_limits<std::size_t>::max() - 128)
        throw std::runtime_error("supply a valid slot count");
    Tree t;
    Ref seed = t.load(argv[1]);
    Reducer r(t,seed,slots);
    Count steps = 0;
    std::string log;
    std::vector<Count> times;
    auto observe = [&]() {
        auto n = t.length();
        auto result = read_tree(t,r.snapshot());
        t.truncate(n);
        return result;
    };
    // Compiled seeds start with no receipts. Only a command contraction
    // adds a token. The full pruned scan below verifies the recorded stream.
    auto check = [&]() {
        auto reading = observe();
        if (reading.tokens != log)
            throw std::runtime_error("whole-tree and incremental readouts disagree");
        if (reading.visits > 4*steps+3)
            throw std::runtime_error("visit bound exceeded on this input");
        return reading;
    };
    Reading prior;
    if (each) prior = check();
    while (steps < limit && r.move()) {
        ++steps;
        Ref u = r.changed();
        char tok = pick(t,t[t[u].left].left);
        if (tok) { log += tok; times.push_back(steps); }
        if (each) {
            if (bool(prior.pending) != bool(tok))
                throw std::runtime_error("pending instruction and next contraction disagree");
            if (prior.pending) {
                auto [left,right] = t[u];
                auto [a,x] = t[left];
                auto [b,y] = t[right];
                auto [partial,body] = t[prior.pending];
                if (a != t[partial].right || b != body || x != prior.argument || y != x)
                    throw std::runtime_error("the pending body or argument changed");
            }
            prior = check();
        }
        if (!exact && tok == 'T') break;
    }
    auto out = check();
    if (bits && literal(t,r.snapshot()) != (out.tokens.find('T') != std::string::npos))
        throw std::runtime_error("ten-bit substring and tree detector disagree");
    std::cout << "{\"steps\":" << steps << ",\"tokens\":\"" << out.tokens
              << "\",\"beacon\":" << (out.tokens.find('T') == std::string::npos ? "false" : "true")
              << ",\"answer\":" << decode(out.tokens,forward) << ",\"visits\":" << out.visits
              << ",\"pending\":" << (out.pending ? 1 : 0)
              << ",\"depth\":" << r.depth() << ",\"allocated\":" << t.length();
    if (trace) {
        std::cout << ",\"receipts\":[";
        for (std::size_t i=0; i<times.size(); ++i)
            std::cout << (i?",":"") << times[i];
        std::cout << "]";
    }
    if (!snapshot.empty()) t.save(snapshot,r.snapshot());
    std::cout << "}\n";
    return 0;
} catch (const std::exception& e) {
    std::cerr << "run_s: " << e.what() << "\n";
    return 1;
}
