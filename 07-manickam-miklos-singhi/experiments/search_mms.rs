// Exact counts for p exceptional entries and two constant background groups.
// Centering applies x -> n*x - sum(x) to preserve ordering and give total zero.
type Count = u128;
type Table = [[Count; 83]; 83];
fn table() -> Table {
    let mut c = [[0; 83]; 83];
    for n in 0..83 {
        c[n][0] = 1;
        for k in 1..=n {
            c[n][k] = c[n - 1][k - 1] + c[n - 1][k];
        }
    }
    c
}
struct Rng(u64);
impl Rng {
    fn draw(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % n as u64) as usize
    }
}
#[derive(Clone, Debug)]
struct Shape {
    entries: Vec<i64>,
    b_count: usize,
    b: i64,
}
impl Shape {
    fn count(&self, n: usize, k: usize, c: &Table) -> Count {
        let a_count = n - self.entries.len() - self.b_count;
        let total = self.entries.iter().sum::<i64>() + self.b * self.b_count as i64;
        let mut ans = 0;
        for mask in 0..1usize << self.entries.len() {
            let size = mask.count_ones() as usize;
            if size > k {
                continue;
            }
            let sum = self
                .entries
                .iter()
                .enumerate()
                .filter(|(i, _)| mask & (1 << i) != 0)
                .map(|(_, v)| v)
                .sum::<i64>();
            for j in (k - size).saturating_sub(a_count)..=self.b_count.min(k - size) {
                if n as i64 * (sum + self.b * j as i64) >= k as i64 * total {
                    ans += c[self.b_count][j] * c[a_count][k - size - j];
                }
            }
        }
        ans
    }
}
fn main() {
    let c = table();
    if std::env::args().nth(1).as_deref() == Some("--support") {
        support_search(&c);
        return;
    }
    let mut rng = Rng(0x73b7ac98);
    println!("k n target best evaluations raw_shape (remaining entries 0; center by n*x-sum)");
    for k in [8, 9, 10, 12, 15, 20] {
        for n in 3 * k - 1..=4 * k + 2 {
            let target = c[n - 1][k - 1];
            let mut best = (
                Count::MAX,
                Shape {
                    entries: vec![],
                    b_count: 0,
                    b: 0,
                },
            );
            let mut evals = 0;
            for p in 1..n {
                let v = Shape {
                    entries: vec![],
                    b_count: p,
                    b: 1,
                };
                let s = v.count(n, k, &c);
                evals += 1;
                if s < best.0 {
                    best = (s, v);
                }
            }
            for p in 2..=6 {
                for sign in [1, -1] {
                    let mut v = Shape {
                        entries: vec![sign * 32; p],
                        b_count: rng.draw(n - p + 1),
                        b: 0,
                    };
                    let mut score = v.count(n, k, &c);
                    evals += 1;
                    for step in 0..400 {
                        let mut w = v.clone();
                        match rng.draw(p + 2) {
                            i if i < p => w.entries[i] += rng.draw(17) as i64 - 8,
                            i if i == p => w.b += rng.draw(5) as i64 - 2,
                            _ => w.b_count = rng.draw(n - p + 1),
                        }
                        let s = w.count(n, k, &c);
                        evals += 1;
                        if s < best.0 {
                            best = (s, w.clone());
                        }
                        if s <= score || (step % 100 < 25 && rng.draw(8) == 0) {
                            v = w;
                            score = s;
                        }
                    }
                }
            }
            if n == 4 * k {
                assert_eq!(best.0, target);
            }
            if n == 3 * k + 1 {
                assert!(best.0 < target);
            }
            println!("{k} {n} {target} {} {evals} {:?}", best.0, best.1);
        }
    }
}

fn heterogeneous_count(positive: &[usize], costs: &[usize], k: usize) -> Count {
    let budget: usize = costs.iter().sum();
    let mut hist = vec![vec![0u128; budget + 1]; k + 1];
    hist[0][0] = 1;
    let mut seen = 0;
    for (i, &cost) in costs.iter().enumerate() {
        for j in (1..=(i + 1).min(k)).rev() {
            let (lower, upper) = hist.split_at_mut(j);
            for s in 0..=seen {
                upper[0][s + cost] += lower[j - 1][s];
            }
        }
        seen += cost;
    }
    for row in &mut hist {
        for i in 1..row.len() {
            row[i] += row[i - 1];
        }
    }
    let mut count = 0;
    for mask in 0..1usize << positive.len() {
        let selected = mask.count_ones() as usize;
        if selected <= k {
            let credit: usize = positive
                .iter()
                .enumerate()
                .filter(|(i, _)| mask & (1 << i) != 0)
                .map(|(_, v)| v)
                .sum();
            count += hist[k - selected][credit.min(budget)];
        }
    }
    count
}
fn support_search(c: &Table) {
    let mut rng = Rng(0x12e86a07);
    // Independent brute-force validation for ties and nonuniform weights.
    for n in 4..=12 {
        let pos: Vec<_> = (0..2).map(|_| 1 + rng.draw(8)).collect();
        let costs: Vec<_> = (2..n).map(|_| rng.draw(6)).collect();
        let v: Vec<_> = pos
            .iter()
            .map(|&a| a as i64)
            .chain(costs.iter().map(|&a| -(a as i64)))
            .collect();
        for k in 0..=n {
            let brute = (0..1usize << n)
                .filter(|mask| {
                    mask.count_ones() as usize == k
                        && v.iter()
                            .enumerate()
                            .filter(|(i, _)| mask & (1 << i) != 0)
                            .map(|(_, a)| a)
                            .sum::<i64>()
                            >= 0
                })
                .count();
            assert_eq!(heterogeneous_count(&pos, &costs, k), brute as u128);
        }
    }
    println!("k n p target best evaluations positive_weights negative_magnitudes");
    for k in [8, 9, 10, 12, 15, 20] {
        for n in [3 * k - 1, 4 * k, 4 * k + 1, 4 * k + 2] {
            for p in 2..=6 {
                let q = n - p;
                let budget = 3 * q;
                let mut best = Count::MAX;
                let mut witness = (vec![], vec![]);
                let mut evals = 0;
                for start in 0..3 {
                    let mut pos = vec![budget / p; p];
                    pos[0] += budget % p;
                    if start == 1 {
                        pos.fill(1);
                        pos[0] = budget - p + 1;
                    }
                    let mut neg = vec![3; q];
                    if start == 2 {
                        neg.fill(1);
                        for _ in 0..budget - q {
                            neg[rng.draw(q)] += 1;
                        }
                    }
                    let mut score = Count::MAX;
                    for step in 0..100 {
                        let mut next = (pos.clone(), neg.clone());
                        if step > 0 {
                            let pool = if rng.draw(2) == 0 {
                                &mut next.0
                            } else {
                                &mut next.1
                            };
                            let from = rng.draw(pool.len());
                            let to = rng.draw(pool.len());
                            let change = (1 + rng.draw(9)).min(pool[from] - 1);
                            pool[from] -= change;
                            pool[to] += change;
                        }
                        let s = heterogeneous_count(&next.0, &next.1, k);
                        evals += 1;
                        if s < best {
                            best = s;
                            witness = next.clone();
                        }
                        if s <= score || (step % 30 < 4 && rng.draw(5) == 0) {
                            score = s;
                            (pos, neg) = next;
                        }
                    }
                }
                println!(
                    "{k} {n} {p} {} {best} {evals} {:?} {:?}",
                    c[n - 1][k - 1],
                    witness.0,
                    witness.1
                );
            }
        }
    }
}
