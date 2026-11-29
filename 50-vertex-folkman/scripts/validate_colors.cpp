// Independent check of output records for cyclic graphs below order 61.
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <sstream>
#include <string>
using Mask = uint64_t;
int main(int argc, char **argv) {
    if (argc != 2)
        return 2;
    int n = std::atoi(argv[1]);
    if (n < 4 || n > 60)
        return 2;
    Mask full = (Mask{1} << n) - 1;
    std::string line;
    bool ended = false;
    unsigned long long count = 0;
    while (std::getline(std::cin, line)) {
        std::istringstream in(line);
        char tag;
        if (!(in >> tag) || ended)
            return 1;
        if (tag != 'C') {
            std::istringstream summary(line);
            int order;
            unsigned long long tested, ok, wins;
            std::string m, t, c, w;
            if (!(summary >> order >> m >> t >> tested >> c >> ok >> w >> wins) || order != n ||
                m != "maximal" || t != "tested" || c != "colorable" || w != "witnesses" ||
                tested != count || ok != count || wins != 0)
                return 1;
            ended = true;
            continue;
        }
        Mask row, red, green;
        if (!(in >> row >> red >> green) || (row & 1) || ((red | green | row) & ~full) ||
            (red & green))
            return 1;
        for (int d = 1; d < n; d++)
            if (((row >> d) ^ (row >> (n - d))) & 1)
                return 1;
        Mask adj[60];
        for (int v = 0; v < n; v++)
            adj[v] = ((row << v) | (row >> (n - v))) & full;
        for (Mask cls : {red, green, full ^ (red | green)}) {
            // For an edge of this color, neither endpoint can have a common
            // neighbor of that same color.
            for (Mask x = cls; x; x &= x - 1) {
                Mask a = adj[std::countr_zero(x)] & cls;
                for (Mask y = a; y; y &= y - 1)
                    if (a & adj[std::countr_zero(y)])
                        return 1;
            }
        }
        std::cout << row << "\n";
        count++;
    }
    return ended ? 0 : 1;
}
