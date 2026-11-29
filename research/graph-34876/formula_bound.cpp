// Exact AND/OR formula minimization on all minimal true and maximal false inputs.
// Build with a C++20 compiler. Pass --all-single to examine every additional raw-input gate.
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

    Boundary() {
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

class FormulaSearch {
    const Boundary& boundary;
    std::vector<unsigned char> dominated;
    std::vector<unsigned char> queued;
    std::vector<std::vector<Mask>> layers;

    // Once a formula is kept, all subsets of its correct rows are dominated
    // at this or a greater cost. Each mask is visited just once per search.
    void mark_subsets(Mask value) {
        if (dominated[value]) return;
        dominated[value] = 1;
        for (Mask bits = value; bits; bits &= bits - 1) {
            mark_subsets(value ^ (bits & -bits));
        }
    }

public:
    explicit FormulaSearch(const Boundary& data) : boundary(data),
        dominated(std::size_t{1} << data.rows.size()), queued(dominated.size()) {}

    // Returns the least number of binary formula gates up to cap, or -1.
    int minimum(std::vector<Mask> atoms, int cap) {
        layers.resize(cap + 1);
        layers[0] = std::move(atoms);
        const Mask target = boundary.positive | boundary.negative;
        for (Mask atom : layers[0]) {
            if (atom == target) return 0;
            mark_subsets(atom);
        }
        for (int size = 1; size <= cap; ++size) {
            std::vector<Mask> candidates;
            for (int left = 0; left <= (size - 1) / 2; ++left) {
                int right = size - 1 - left;
                for (Mask a : layers[left]) for (Mask b : layers[right]) {
                    if (left == right && a >= b) continue;
                    for (bool is_or : {false, true}) {
                        Mask v = boundary.combine(is_or, a, b);
                        if (v == target) return size;
                        if (dominated[v] || queued[v]) continue;
                        queued[v] = 1;
                        candidates.push_back(v);
                    }
                }
            }
            // Proper supersets must be considered first within the same cost.
            std::sort(candidates.begin(), candidates.end(), [](Mask a, Mask b) {
                return std::popcount(a) > std::popcount(b);
            });
            for (Mask v : candidates) {
                queued[v] = 0;
                if (dominated[v]) continue;
                layers[size].push_back(v);
                mark_subsets(v);
            }
        }
        return -1;
    }
};

int main(int argc, char** argv) {
    if (argc > 2 || (argc == 2 && std::string_view(argv[1]) != "--all-single")) return 2;
    Boundary boundary;
    std::vector<Mask> raw(boundary.inputs.begin(), boundary.inputs.end());
    std::cout << "Minimal positive inputs: " << std::popcount(boundary.positive)
              << ", maximal negative inputs: " << std::popcount(boundary.negative) << '\n';
    int ordinary = FormulaSearch(boundary).minimum(raw, 16);
    std::cout << "Ordinary formula minimum up to 16 gates: " << ordinary << '\n';
    if (argc == 1) return 0;
    int total = 0, solutions = 0;
    for (int a = 0; a < 8; ++a) for (int b = a + 1; b < 8; ++b) {
        for (bool is_or : {false, true}) {
            auto augmented = raw;
            augmented.push_back(boundary.combine(is_or, raw[a], raw[b]));
            int remaining = FormulaSearch(boundary).minimum(std::move(augmented), 14);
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
