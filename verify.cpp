#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <functional>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <string_view>
#include <unordered_map>
#include <utility>
#include <vector>

namespace {
constexpr int n = 11;
constexpr int subset_count = 1 << n;
constexpr int max_m = 61;
constexpr int max_signatures = 32;
constexpr int no_seven = 4246;
constexpr int no_eight = 7018;
constexpr int infeasible = -1;
constexpr int absent = 1000000;
using Counts = std::array<int, max_signatures>;
using Caps = std::array<int, 5>;
using Types = std::array<int, n>;
using Gains = std::array<std::array<int, 31>, max_signatures>;

int size(int mask) { return std::popcount(static_cast<unsigned>(mask)); }
bool has(int label, int i) { return (label & (1 << i)) != 0; }
int failure_score(int m) { return (m - 1) / 2; }

void require(bool check, std::string_view message) {
    if (!check) throw std::runtime_error(std::string(message));
}

struct Profile {
    int q;
    int full;
    int base_score;
    int baseline = 0;
    Counts universe{};
    Counts counts{};
    Counts single{};
    std::array<int, subset_count> signature{};
    Gains gain{};
    std::vector<std::pair<int, int>> marginals;

    explicit Profile(const Types& types, int labels, bool direct)
        : q(labels), full((1 << q) - 1), base_score(1 << (q - 1)) {
        std::array<std::array<int, n + 1>, max_signatures> hist{};
        Counts cost{};
        for (int label = 1; label <= full; ++label) {
            for (int x = 0; x < n; ++x) {
                if ((types[x] & label) == types[x]) universe[label] |= 1 << x;
            }
        }
        for (int set = 1; set < subset_count; ++set) {
            int x = std::countr_zero(static_cast<unsigned>(set));
            signature[set] = signature[set & (set - 1)] | types[x];
        }
        for (int set = 1; set < subset_count; ++set) {
            int label = signature[set];
            int deficit = size(universe[label]) - size(set);
            ++counts[label];
            ++hist[label][deficit];
            cost[label] += deficit;
            if (deficit > 0) {
                int supported = direct ? direct_count(set, label) : count(set, label);
                single[label] = std::max(single[label], deficit * supported);
            }
        }
        baseline = std::accumulate(cost.begin(), cost.end(), 0);
        for (int label = 1; label <= full; ++label) {
            require(hist[label][0] == 1, "missing maximal set of a signature");
            int cap = std::min(counts[label] - 1, failure_score(max_m) - base_score);
            for (int e = 1; e <= cap; ++e) {
                int lower = 0;
                int cumulative = 0;
                for (int d = 0; d < n; ++d) {
                    cumulative += hist[label][d];
                    lower += std::max(0, counts[label] - (e + 1) * cumulative);
                }
                gain[label][e] = std::min(e * single[label], cost[label] - lower);
                int extra_saving = gain[label][e] - gain[label][e - 1];
                if (e > 1) {
                    require(extra_saving <= gain[label][e - 1] - gain[label][e - 2],
                            "marginal gains are not decreasing");
                }
                marginals.emplace_back(extra_saving, size(label) - 1);
            }
        }
    }

    int direct_count(int set, int label) const {
        int total = 0;
        for (int sub = set; sub > 0; sub = (sub - 1) & set) {
            total += (signature[sub] == label);
        }
        return total;
    }

    int count(int set, int label) const {
        int total = 0;
        for (int sub = label;; sub = (sub - 1) & label) {
            int term = 1 << size(set & universe[sub]);
            total += size(label ^ sub) % 2 == 0 ? term : -term;
            if (sub == 0) return total;
        }
    }

    int slack(int m) const {
        return q * failure_score(m) - m - (q - 2) * base_score - 1;
    }

    // A cheap necessary test before optimizing all simultaneous caps.
    bool capacity_possible(int remaining, const Caps& caps, const Counts& forced) const {
        if (remaining < 0) return false;
        for (int i = 0; i < q; ++i) if (caps[i] < 0) return false;
        Counts available{};
        for (int label = 1; label <= full; ++label) {
            int cap = counts[label] - 1 - forced[label];
            if (cap < 0) return false;
            for (int i = 0; i < q; ++i) if (has(label, i)) cap = std::min(cap, caps[i]);
            available[label] = cap;
        }
        if (std::accumulate(available.begin(), available.end(), 0) < remaining) return false;
        for (int i = 0; i < q; ++i) {
            int outside = 0;
            for (int label = 1; label <= full; ++label) {
                if (!has(label, i)) outside += available[label];
            }
            if (caps[i] + outside < remaining) return false;
        }
        return true;
    }

    std::array<int, max_m + 1> savings_bound() const {
        std::array<int, max_m + 1> bound;
        bound.fill(absent);
        for (int price : {0, 20, 40, 80, 120, 160, 200, 280, 360, 480, 640, 800, 1050}) {
            std::vector<int> adjusted;
            adjusted.reserve(marginals.size());
            for (auto [value, weight] : marginals) adjusted.push_back(value - price * weight);
            std::sort(adjusted.begin(), adjusted.end(), std::greater<int>());
            std::array<int, max_m + 1> prefix{};
            int limit = std::min(max_m, static_cast<int>(adjusted.size()));
            for (int e = 1; e <= limit; ++e) prefix[e] = prefix[e - 1] + adjusted[e - 1];
            for (int m = std::max(25, full); m <= max_m; ++m) {
                int extra = m - full;
                int room = slack(m);
                if (extra <= limit && room >= 0) {
                    bound[m] = std::min(bound[m], prefix[extra] + price * room);
                }
            }
        }
        return bound;
    }

    Gains paired_gains() const {
        Gains improved = gain;
        for (int label = 1; label <= full; ++label) {
            struct Candidate { int score, set, deficit; };
            std::vector<Candidate> candidates;
            for (int set = universe[label]; set > 0; set = (set - 1) & universe[label]) {
                if (set == universe[label] || signature[set] != label) continue;
                int deficit = size(universe[label]) - size(set);
                candidates.push_back({deficit * count(set, label), set, deficit});
            }
            std::sort(candidates.begin(), candidates.end(),
                      [](const auto& a, const auto& b) { return a.score > b.score; });
            int best = single[label];
            for (std::size_t i = 0; i < candidates.size(); ++i) {
                auto a = candidates[i];
                if (2 * a.score <= best) break;
                for (std::size_t j = i + 1; j < candidates.size(); ++j) {
                    auto b = candidates[j];
                    if (a.score + b.score <= best) break;
                    int overlap = std::min(a.deficit, b.deficit) * count(a.set & b.set, label);
                    best = std::max(best, a.score + b.score - overlap);
                }
            }
            int cap = std::min(counts[label] - 1, failure_score(max_m) - base_score);
            for (int e = 1; e <= cap; ++e) {
                improved[label][e] = std::min(improved[label][e],
                                             (e / 2) * best + (e % 2) * single[label]);
            }
        }
        return improved;
    }
};

class Allocation {
    const Profile& profile;
    const Gains& gain;
    const Counts& forced;
    bool feasibility_only;
    std::vector<int> labels;
    std::unordered_map<std::uint64_t, int> memo;

    int visit(int step, int remaining, const Caps& caps) {
        if (remaining == 0) return 0;
        if (step == static_cast<int>(labels.size()) ||
            std::accumulate(caps.begin(), caps.begin() + profile.q, 0) < remaining) {
            return infeasible;
        }
        std::uint64_t key = static_cast<std::uint64_t>(64 * step + remaining);
        for (int i = 0; i < profile.q; ++i) key = (key << 5) | caps[i];
        if (auto found = memo.find(key); found != memo.end()) return found->second;
        int label = labels[step];
        int limit = std::min(remaining, profile.counts[label] - 1 - forced[label]);
        for (int i = 0; i < profile.q; ++i) {
            if (has(label, i)) limit = std::min(limit, caps[i]);
        }
        int best = infeasible;
        for (int extra = limit; extra >= 0; --extra) {
            Caps after = caps;
            for (int i = 0; i < profile.q; ++i) if (has(label, i)) after[i] -= extra;
            int tail = visit(step + 1, remaining - extra, after);
            if (tail == infeasible) continue;
            if (feasibility_only) return 0;
            best = std::max(best, tail + gain[label][extra]);
        }
        memo.emplace(key, best);
        return best;
    }

public:
    Allocation(const Profile& profile_, const Gains& gain_, const Counts& forced_, bool only)
        : profile(profile_), gain(gain_), forced(forced_), feasibility_only(only) {
        for (int label = 1; label <= profile.full; ++label) {
            if (profile.counts[label] > 1 + forced[label]) labels.push_back(label);
        }
        std::sort(labels.begin(), labels.end(), [&](int a, int b) {
            return gain[a][1] > gain[b][1];
        });
    }

    int solve(int remaining, const Caps& caps) {
        if (!profile.capacity_possible(remaining, caps, forced)) return infeasible;
        return visit(0, remaining, caps);
    }
};

bool forced_singletons_impossible(const Profile& profile, int extra, const Caps& caps) {
    for (int reserve = 1; reserve < subset_count; ++reserve) {
        if (size(reserve) != 4) continue;
        Counts forced{};
        Caps remaining = caps;
        int count = 0;
        for (int set = reserve; set > 0; set = (set - 1) & reserve) {
            int label = profile.signature[set];
            if (set == profile.universe[label]) continue; // This is the baseline block.
            ++forced[label];
            ++count;
            for (int i = 0; i < profile.q; ++i) if (has(label, i)) --remaining[i];
        }
        auto solver = Allocation(profile, profile.gain, forced, true);
        if (solver.solve(extra - count, remaining) != infeasible) return false;
    }
    return true;
}

struct Totals {
    int profiles = 0;
    int checked = 0;
    int allocations = 0;
    int overlaps = 0;
    int singleton_tests = 0;
    int capacity_rejections = 0;
    int smallest_margin = absent;
};

void check_profile(const Types& types, int q, bool direct, Totals& totals) {
    ++totals.profiles;
    Profile profile(types, q, direct);
    auto bound = profile.savings_bound();
    const Counts no_forced{};
    for (int m = std::max(25, profile.full); m <= max_m; ++m) {
        if (profile.slack(m) < 0 || bound[m] == absent) continue;
        int extra = m - profile.full;
        Caps caps{};
        std::fill_n(caps.begin(), q, failure_score(m) - profile.base_score);
        ++totals.checked;
        int limit = m >= 30 ? no_seven : no_eight;
        int lower = profile.baseline - bound[m];
        if (lower <= limit) {
            if (!profile.capacity_possible(extra, caps, no_forced)) {
                ++totals.capacity_rejections;
                continue;
            }
            ++totals.allocations;
            auto exact = Allocation(profile, profile.gain, no_forced, false);
            int saving = exact.solve(extra, caps);
            if (saving == infeasible) continue;
            lower = std::max(lower, profile.baseline - saving);
        }
        if (lower <= limit && m == 29) {
            require(lower > no_seven, "seven-point prefix has not been forced");
            ++totals.singleton_tests;
            require(forced_singletons_impossible(profile, extra, caps),
                    "unresolved profile with fifteen singleton blocks");
            continue;
        }
        if (lower <= limit) {
            ++totals.overlaps;
            Gains gain = profile.paired_gains();
            auto exact = Allocation(profile, gain, no_forced, false);
            int saving = exact.solve(extra, caps);
            if (saving == infeasible) continue;
            lower = std::max(lower, profile.baseline - saving);
        }
        require(lower > limit, "uncertified terminal profile");
        totals.smallest_margin = std::min(totals.smallest_margin, lower - limit);
    }
}

int burnside(int q, int free, const std::vector<Counts>& permutations) {
    int fixed_sum = 0;
    for (const auto& perm : permutations) {
        Counts visited{};
        std::array<int, n + 1> ways{};
        ways[0] = 1;
        for (int label = 1; label < (1 << q); ++label) {
            if (visited[label]) continue;
            int j = label;
            int length = 0;
            do {
                visited[j] = 1;
                ++length;
                j = perm[j];
            } while (j != label);
            for (int degree = length; degree <= free; ++degree) {
                ways[degree] += ways[degree - length];
            }
        }
        fixed_sum += ways[free];
    }
    int divisor = static_cast<int>(permutations.size());
    require(fixed_sum % divisor == 0, "nonintegral orbit count");
    return fixed_sum / divisor;
}

void visit_profiles(int q, int fixed, int position, int least, Types& types,
                    const std::vector<Counts>& permutations, bool direct, Totals& totals) {
    int full = (1 << q) - 1;
    if (position < n) {
        for (int label = least; label <= full; ++label) {
            types[position] = label;
            visit_profiles(q, fixed, position + 1, label, types, permutations, direct, totals);
        }
        return;
    }
    for (const auto& perm : permutations) {
        Types shuffled{};
        for (int j = fixed; j < n; ++j) shuffled[j] = perm[types[j]];
        for (int i = fixed + 1; i < n; ++i) {
            for (int j = i; j > fixed && shuffled[j] < shuffled[j - 1]; --j) {
                std::swap(shuffled[j], shuffled[j - 1]);
            }
        }
        if (std::lexicographical_compare(shuffled.begin() + fixed, shuffled.end(),
                                         types.begin() + fixed, types.end())) return;
    }
    check_profile(types, q, direct, totals);
}
} // namespace

int main(int argc, char** argv) {
    try {
        const bool direct = argc == 2 && std::string_view(argv[1]) == "--direct";
        require(argc == 1 || direct, "usage: ./verify [--direct]");
        require(n * (1 + 10 + 45 + 120 + 210) == no_seven, "incorrect seven-step bound");
        require(no_seven + n * 252 == no_eight, "incorrect eight-step bound");
        for (int q : {3, 4, 5}) {
            Types types{};
            Caps order{};
            int fixed = 0;
            for (int i = 0; i < q; ++i) {
                order[i] = i;
                types[fixed++] = 1 << i;
                if (q == 3) types[fixed++] = 1 << i;
            }
            std::vector<Counts> permutations;
            do {
                Counts perm{};
                for (int label = 1; label < (1 << q); ++label) {
                    for (int i = 0; i < q; ++i) if (has(label, i)) perm[label] |= 1 << order[i];
                }
                permutations.push_back(perm);
            } while (std::next_permutation(order.begin(), order.begin() + q));
            Totals totals;
            visit_profiles(q, fixed, fixed, 1, types, permutations, direct, totals);
            require(totals.profiles == burnside(q, n - fixed, permutations), "incomplete profiles");
            std::cout << "q=" << q << ": " << totals.profiles << " profiles, "
                      << totals.checked << " profile/block-count pairs, "
                      << totals.capacity_rejections << " capacity rejections, "
                      << totals.allocations << " exact allocations, "
                      << totals.overlaps << " overlap refinements, "
                      << totals.singleton_tests << " singleton refinements, "
                      << "minimum numeric margin " << totals.smallest_margin << '\n';
        }
        std::cout << "PASS: all eleven-point cases with 25 through 61 blocks\n";
    } catch (const std::exception& error) {
        std::cerr << "FAIL: " << error.what() << '\n';
        return 1;
    }
}
