// Exact formula search on the graph in L-meta-34876. Compile with C++20.
// Modes extend the ordinary search to given raw pairs, one NOT, or a shared raw inverter.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <string_view>
#include <utility>
#include <vector>

using Mask = std::uint32_t;
constexpr std::pair<int, int> edges[] = {
    {0,3}, {0,4}, {1,4}, {0,5}, {2,5}, {3,5}, {1,6}, {2,6},
    {4,6}, {0,7}, {1,7}, {2,7}, {4,7}, {5,7}, {6,7}
};

bool contains_edge(int input) {
    for (auto [a, b] : edges) {
        const int endpoints = (1 << a) | (1 << b);
        if ((input & endpoints) == endpoints) return true;
    }
    return false;
}

struct Boundary {
    std::vector<int> rows;
    Mask positive;
    Mask negative;
    std::array<Mask, 8> inputs{};

    explicit Boundary(bool signed_sample) {
        for (auto [a, b] : edges) rows.push_back((1 << a) | (1 << b));
        positive = (Mask{1} << rows.size()) - 1;
        for (int input = 0; input < 256; ++input) {
            if (contains_edge(input)) continue;
            bool maximal = true;
            for (int v = 0; v < 8; ++v) {
                const int larger = input | (1 << v);
                if (larger != input && !contains_edge(larger)) maximal = false;
            }
            if (maximal) rows.push_back(input);
        }
        if (signed_sample) {
            // Each is a negative input (an empty set or a singleton). A signed
            // formula could match every boundary row while missing one of these.
            for (int extra : {0, 1, 16, 2, 128}) rows.push_back(extra);
        }
        negative = ((Mask{1} << rows.size()) - 1) ^ positive;
        for (int v = 0; v < 8; ++v) {
            Mask ones = 0;
            for (unsigned r = 0; r < rows.size(); ++r) {
                if ((rows[r] >> v) & 1) ones |= Mask{1} << r;
            }
            inputs[v] = ones ^ negative;
        }
    }

    // A set bit denotes a correct output. On negative rows, an AND is correct
    // when either operand is correct. On positive rows it requires both.
    Mask combine(bool is_or, Mask a, Mask b) const {
        Mask both = a & b;
        Mask either = a | b;
        if (is_or) return (either & positive) | (both & negative);
        return (both & positive) | (either & negative);
    }
};

// Store the downward closure of accepted correctness masks. A 64-bit block
// covers six coordinates at once. Each recursive descent removes a set bit in
// the remaining coordinates, so it visits only subsets of the supplied mask.
class Frontier {
    std::vector<std::uint64_t> dominated;
    std::vector<std::uint64_t> queued;
    std::array<std::uint64_t, 64> low_subsets{};
    std::vector<Mask> pending;

    static bool contains(const std::vector<std::uint64_t>& set, Mask v) {
        return (set[v >> 6] >> (v & 63)) & 1;
    }

    void mark_subsets(Mask v) {
        const Mask high = v >> 6;
        const auto mask = low_subsets[v & 63];
        if ((dominated[high] & mask) == mask) return;
        dominated[high] |= mask;
        for (Mask bits = high; bits; bits &= bits - 1) {
            mark_subsets(v ^ ((bits & -bits) << 6));
        }
    }

public:
    std::vector<std::vector<Mask>> layers;

    Frontier(const Boundary& data, int cap) :
        dominated((std::size_t{1} << data.rows.size()) / 64),
        queued(dominated.size()), layers(cap + 1) {
        for (Mask v = 0; v < 64; ++v) for (Mask subset = 0; subset < 64; ++subset) {
            if ((subset & v) == subset) low_subsets[v] |= std::uint64_t{1} << subset;
        }
    }

    void offer(Mask v) {
        if (contains(dominated, v) || contains(queued, v)) return;
        queued[v >> 6] |= std::uint64_t{1} << (v & 63);
        pending.push_back(v);
    }

    bool has_candidate(Mask v) const { return contains(queued, v); }

    void finish(int size) {
        // Any proper superset is considered first at a fixed cost.
        std::sort(pending.begin(), pending.end(), [](Mask a, Mask b) {
            return std::popcount(a) > std::popcount(b);
        });
        for (Mask v : pending) {
            queued[v >> 6] &= ~(std::uint64_t{1} << (v & 63));
            if (contains(dominated, v)) continue;
            layers[size].push_back(v);
            mark_subsets(v);
        }
        pending.clear();
    }
};

void combine_layers(const Boundary& data, Frontier& dest, const std::vector<Mask>& left,
                    const std::vector<Mask>& right, bool same_layer) {
    for (Mask a : left) for (Mask b : right) {
        if (same_layer && a >= b) continue;
        dest.offer(data.combine(false, a, b));
        dest.offer(data.combine(true, a, b));
    }
}

void form_positive_root(const Boundary& data, Frontier& terms, int size) {
    for (int left = 0; left <= (size - 1) / 2; ++left) {
        const int right = size - 1 - left;
        combine_layers(data, terms, terms.layers[left], terms.layers[right], left == right);
    }
}

int ordinary_minimum(const Boundary& data, const std::vector<Mask>& atoms, int cap) {
    Frontier terms(data, cap);
    const Mask target = data.positive | data.negative;
    for (Mask atom : atoms) terms.offer(atom);
    if (terms.has_candidate(target)) return 0;
    terms.finish(0);
    for (int size = 1; size <= cap; ++size) {
        form_positive_root(data, terms, size);
        if (terms.has_candidate(target)) return size;
        terms.finish(size);
    }
    return -1;
}

int one_not_minimum(const Boundary& data, int cap) {
    const Mask target = data.positive | data.negative;
    Frontier positive(data, cap), dual(data, cap), one_not(data, cap);
    for (Mask atom : data.inputs) {
        positive.offer(atom);
        dual.offer(atom ^ target);
    }
    positive.finish(0);
    dual.finish(0);
    for (int size = 1; size <= cap; ++size) {
        // De Morgan duality makes a positive tree on complemented literals
        // exactly the complement of some ordinary tree of the same binary size.
        // Put the sole physical NOT right above that tree, spending one gate.
        for (Mask inverted : dual.layers[size - 1]) one_not.offer(inverted);
        // Otherwise the root is positive and exactly one child contains a NOT.
        for (int left = 0; left < size; ++left) {
            combine_layers(data, one_not, one_not.layers[left], positive.layers[size - 1 - left], false);
        }
        if (one_not.has_candidate(target)) return size;
        one_not.finish(size);
        if (size == cap) break;
        for (Frontier* family : {&positive, &dual}) {
            form_positive_root(data, *family, size);
            family->finish(size);
        }
    }
    return -1;
}

int main(int argc, char** argv) {
    const std::string_view mode = argc > 1 ? argv[1] : "";
    if (argc > 2 || (mode != "" && mode != "--all-single" && mode != "--one-not" && mode != "--shared-inverter")) return 2;
    Boundary data(mode == "--one-not" || mode == "--shared-inverter");
    if (mode == "--shared-inverter") {
        for (int vertex = 0; vertex < 8; ++vertex) {
            std::vector<Mask> inputs(data.inputs.begin(), data.inputs.end());
            inputs.push_back(data.inputs[vertex] ^ (data.positive | data.negative));
            const int size = ordinary_minimum(data, inputs, 14);
            std::cout << "With vertex " << vertex << " complemented for free, ";
            if (size < 0) std::cout << "no AND/OR formula fits in 14 gates.\n";
            else std::cout << "a formula matches all rows with " << size << " gates.\n";
        }
        return 0;
    }
    if (mode == "--one-not") {
        const int size = one_not_minimum(data, 15);
        std::cout << "Rows: " << data.rows.size() << ". ";
        if (size < 0) std::cout << "No formula with one NOT and at most 15 physical gates.\n";
        else std::cout << "Smallest formula matching the rows with one NOT has " << size << " gates.\n";
        return 0;
    }
    std::vector<Mask> raw(data.inputs.begin(), data.inputs.end());
    std::cout << "Minimal positive inputs: " << std::popcount(data.positive)
              << ", maximal negative inputs: " << std::popcount(data.negative) << '\n';
    int ordinary = ordinary_minimum(data, raw, 16);
    std::cout << "Ordinary formula minimum up to 16 gates: " << ordinary << '\n';
    if (mode.empty()) return 0;
    int total = 0, solutions = 0;
    for (int a = 0; a < 8; ++a) for (int b = a + 1; b < 8; ++b) {
        for (bool is_or : {false, true}) {
            auto augmented = raw;
            augmented.push_back(data.combine(is_or, raw[a], raw[b]));
            int remaining = ordinary_minimum(data, augmented, 14);
            ++total;
            if (remaining >= 0) {
                ++solutions;
                std::cout << "Fit with the extra " << (is_or ? "OR" : "AND")
                          << " of " << a << " and " << b << ": " << remaining << '\n';
            }
        }
    }
    std::cout << "Raw-pair choices admitting a formula with at most 14 further gates: "
              << solutions << '/' << total << '\n';
}
