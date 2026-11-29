// Explore one or two bypasses of a fan-in-two order-three plane construction.
// Input is gate count, two output indices, then triples (1=AND, 0=OR, left, right).
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <tuple>
#include <vector>

using Word = std::uint64_t;
using Free = std::array<Word, 5>;
struct Gate { int op, left, right; };
constexpr int inputs = 26, limit = 128;
constexpr Word allEdges = (Word{1} << 52) - 1;
std::vector<Gate> gates;
std::array<int, 2> outputs;
std::array<Word, limit> initialEdges{}, edgeValues{};
std::array<Free, limit> initialFree{}, freeValues{};
std::array<Free, 300> allowedWith{};
std::array<unsigned, 13> lineMask{};
int bestSize;
Word attempts = 0, positives = 0, feasible = 0;

bool good(unsigned set) {
    const unsigned points = set & 8191, lines = set >> 13;
    if (std::popcount(lines) > 3) return false;
    unsigned once = 0, twice = 0;
    for (int l = 0; l < 13; ++l) {
        if (std::popcount(points & lineMask[l]) > 2) return false;
        if (!(lines >> l & 1)) continue;
        if ((points | twice) & lineMask[l]) return false;
        twice |= once & lineMask[l];
        once |= lineMask[l];
    }
    return true;
}

void geometry() {
    std::vector<unsigned> negative{0}, edges;
    for (int l = 0; l < 13; ++l)
        for (int offset : {0, 1, 3, 9}) lineMask[l] |= 1u << ((l + offset) % 13);
    for (int i = 0; i < inputs; ++i) {
        negative.push_back(1u << i);
        for (int j = i + 1; j < inputs; ++j) {
            unsigned pair = (1u << i) | (1u << j);
            (good(pair) ? negative : edges).push_back(pair);
        }
    }
    for (int i = 0; i < inputs; ++i) {
        for (int j = 0; j < int(edges.size()); ++j)
            if (edges[j] >> i & 1) initialEdges[i] |= Word{1} << j;
        for (int j = 0; j < int(negative.size()); ++j)
            if (negative[j] >> i & 1) initialFree[i][j / 64] |= Word{1} << (j % 64);
    }
    for (int i = 0; i < int(negative.size()); ++i)
        for (int j = 0; j < int(negative.size()); ++j)
            if (good(negative[i] | negative[j])) allowedWith[i][j / 64] |= Word{1} << (j % 64);
}

bool separates(const Free& a, const Free& b) {
    if (a == Free{} || b == Free{}) return false;
    for (int i = 0; i < 5; ++i) {
        for (Word pending = a[i]; pending; pending &= pending - 1) {
            const auto& compatible = allowedWith[64 * i + std::countr_zero(pending)];
            for (int j = 0; j < 5; ++j) if (compatible[j] & b[j]) return false;
        }
    }
    return true;
}

void compact(int first, int a, int second, int b) {
    std::array<int, limit> ids{}, depth{};
    std::vector<Gate> compacted;
    for (int j = 0; j < inputs; ++j) ids[j] = j;
    for (int i = 0; i < int(gates.size()); ++i) {
        if (i == first || i == second) { ids[inputs + i] = ids[i == first ? a : b]; continue; }
        auto [op, left, right] = gates[i];
        left = ids[left]; right = ids[right];
        if (left == right) { ids[inputs + i] = left; continue; }
        if (left > right) std::swap(left, right);
        auto same = std::find_if(compacted.begin(), compacted.end(), [&](Gate g) {
            return g.op == op && g.left == left && g.right == right;
        });
        int wire = inputs + int(same - compacted.begin());
        if (same == compacted.end()) {
            compacted.push_back({op, left, right});
            depth[wire] = std::max(depth[left], depth[right]) + op;
        }
        ids[inputs + i] = wire;
    }
    std::array<bool, limit> used{};
    for (int w : outputs) {
        if (depth[ids[w]] > 1) return;
        used[ids[w]] = true;
    }
    for (int j = int(compacted.size()) - 1; j >= 0; --j) if (used[inputs + j]) {
        used[compacted[j].left] = true; used[compacted[j].right] = true;
    }
    int size = std::count(used.begin() + inputs, used.end(), true);
    if (size >= bestSize) return;
    bestSize = size;
    std::array<int, limit> number{};
    for (int j = 0; j < inputs; ++j) number[j] = j;
    int next = inputs;
    std::cout << "{\"gate_count\":" << size << ",\"gates\":[";
    for (int j = 0; j < int(compacted.size()); ++j) if (used[inputs + j]) {
        auto g = compacted[j];
        if (next > inputs) std::cout << ',';
        number[inputs + j] = next++;
        std::cout << '[' << g.op << ',' << number[g.left] << ',' << number[g.right] << ']';
    }
    std::cout << "],\"outputs\":[" << number[ids[outputs[0]]] << ',' << number[ids[outputs[1]]] << "]}" << std::endl;
}

void attempt(int first, int a, int second, int b) {
    ++attempts;
    for (int i = 0; i < int(gates.size()); ++i) {
        if (i == first || i == second) { edgeValues[inputs + i] = edgeValues[i == first ? a : b]; continue; }
        auto g = gates[i];
        edgeValues[inputs + i] = g.op ? edgeValues[g.left] & edgeValues[g.right] : edgeValues[g.left] | edgeValues[g.right];
    }
    if ((edgeValues[outputs[0]] & edgeValues[outputs[1]]) != allEdges) return;
    ++positives;
    for (int i = 0; i < int(gates.size()); ++i) {
        if (i == first || i == second) { freeValues[inputs + i] = freeValues[i == first ? a : b]; continue; }
        auto g = gates[i];
        for (int j = 0; j < 5; ++j)
            freeValues[inputs + i][j] = g.op ? freeValues[g.left][j] & freeValues[g.right][j]
                                             : freeValues[g.left][j] | freeValues[g.right][j];
    }
    if (!separates(freeValues[outputs[0]], freeValues[outputs[1]])) return;
    ++feasible;
    compact(first, a, second, b);
}

int main() {
    int n;
    if (!(std::cin >> n >> outputs[0] >> outputs[1]) || n < 1 || n + inputs > limit) return 2;
    if (std::min(outputs[0], outputs[1]) < 0 || std::max(outputs[0], outputs[1]) >= n + inputs) return 2;
    for (int i = 0; i < n; ++i) {
        Gate g;
        if (!(std::cin >> g.op >> g.left >> g.right) || g.op < 0 || g.op > 1 ||
            std::min(g.left, g.right) < 0 || std::max(g.left, g.right) >= inputs + i) return 2;
        gates.push_back(g);
    }
    geometry(); edgeValues = initialEdges; freeValues = initialFree; bestSize = n;
    for (int i = 0; i < n; ++i) for (int a = 0; a < inputs + i; ++a) {
        attempt(i, a, -1, 0);
        for (int j = i + 1; j < n; ++j)
            for (int b = 0; b < inputs + j; ++b) if (b != inputs + i) attempt(i, a, j, b);
        if (bestSize <= 62) break;
    }
    std::cout << "{\"attempts\":" << attempts << ",\"covered_incidences\":" << positives
              << ",\"met_support_conditions\":" << feasible << ",\"smallest\":" << bestSize << "}" << std::endl;
}
