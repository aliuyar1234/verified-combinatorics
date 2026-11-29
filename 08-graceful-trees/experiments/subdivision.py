"""Check the parity obstruction with old endpoints fixed, through 16 old edges."""
from itertools import product


def main():
    cases = 0
    for q in range(1, 17):
        for a, b in product(range(q+1), repeat=2):
            if a >= b:
                continue
            required = [b-a, q+1, q+2]
            for x, y in product(range(q+3), repeat=2):
                cases += 1
                assert sorted((abs(a-x), abs(x-y), abs(y-b))) != required
    print(f'{cases} attempts, zero weight-preserving two-vertex subdivisions')


if __name__ == '__main__':
    main()
