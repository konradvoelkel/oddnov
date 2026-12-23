//! A resolution of BP_* over BP_*BP, one internal degree after the other.
//!
//! W_s = L⊗X_s has the basis l^E x. A map of cofree comodules is given by its values delta_y(t^E x), y a
//! generator of the target, x one of the source, and on primitives by the additive map
//!     d(l^E x) = sum_y delta_y(eta_R(l)^E x) y,   W_{s-1} -> W_s,
//! and dd = 0 for one if and only if for the other (README, section 2). In degree t the terms with F = 1 in
//! eta_R(l)^E = t^E + sum c l^F t^G contribute delta_y(t^E x); all others are values from lower degrees.
//! So for each y one linear equation is solved, over the integers modulo p^R:
//!     d_{s-1} (N_y + delta_y) = 0,  N_y known, delta_y with values in A.
use crate::{
    mono::{Monos, add, length},
    ring::{Int, Poly, Ring, Sum, Unit, zero},
};

/// A dense matrix, by rows.
#[derive(Clone)]
pub struct Matrix<const N: usize> {
    pub rows: usize,
    pub cols: usize,
    pub a: Vec<Int<N>>,
}

impl<const N: usize> Matrix<N> {
    pub fn new(rows: usize, cols: usize) -> Self {
        Self { rows, cols, a: vec![[0; N]; rows * cols] }
    }
    pub fn row(&self, i: usize) -> &[Int<N>] {
        &self.a[i * self.cols..(i + 1) * self.cols]
    }
    pub fn times_sparse(&self, ring: Ring<N>, b: &Sparse<N>) -> Matrix<N> {
        Sparse::new(self).times(ring, b, 0, b.cols)
    }
    pub fn times(&self, ring: Ring<N>, b: &Matrix<N>) -> Matrix<N> {
        assert_eq!(self.cols, b.rows);
        let mut c = Matrix::new(self.rows, b.cols);
        let mut sum = vec![Sum::ZERO; b.cols];
        for i in 0..self.rows {
            for (j, x) in self.row(i).iter().enumerate() {
                if !zero(x) {
                    for (z, y) in sum.iter_mut().zip(b.row(j)) {
                        if !zero(y) {
                            z.add(x, y);
                        }
                    }
                }
            }
            ring.reduce(&mut sum, &mut c.a[i * b.cols..(i + 1) * b.cols]);
        }
        c
    }
}

/// The rows of a matrix without the zeros.
pub struct Sparse<const N: usize> {
    pub cols: usize,
    start: Vec<u32>,
    entries: Vec<(u32, Int<N>)>,
}

impl<const N: usize> Sparse<N> {
    fn empty() -> Self {
        Self { cols: 0, start: Vec::new(), entries: Vec::new() }
    }
    fn new(m: &Matrix<N>) -> Self {
        let mut out = Self { cols: m.cols, start: vec![0], entries: Vec::new() };
        for i in 0..m.rows {
            out.entries
                .extend(m.row(i).iter().enumerate().filter(|(_, x)| !zero(x)).map(|(j, &x)| (j as u32, x)));
            out.start.push(out.entries.len() as u32);
        }
        out.entries.shrink_to_fit();
        out
    }
    pub fn bytes(&self) -> usize {
        self.start.capacity() * 4 + self.entries.capacity() * size_of::<(u32, Int<N>)>()
    }
    pub fn row(&self, i: usize) -> &[(u32, Int<N>)] {
        &self.entries[self.start[i] as usize..self.start[i + 1] as usize]
    }
    pub fn rows(&self) -> usize {
        self.start.len().saturating_sub(1)
    }
    /// The product with the columns from..to of b.
    fn times(&self, ring: Ring<N>, b: &Sparse<N>, from: usize, to: usize) -> Matrix<N> {
        assert_eq!(self.cols, b.rows());
        let mut c = Matrix::new(self.rows(), to - from);
        let mut sum = vec![Sum::ZERO; to - from];
        for i in 0..self.rows() {
            for (j, x) in self.row(i) {
                for (k, y) in b.row(*j as usize) {
                    if (from..to).contains(&(*k as usize)) {
                        sum[*k as usize - from].add(x, y);
                    }
                }
            }
            ring.reduce(&mut sum, &mut c.a[i * (to - from)..(i + 1) * (to - from)]);
        }
        c
    }
}

/// The same in less space, for the values that are kept to the end; at most 2^16 columns. An entry p^v w,
/// w < p^(R - v), is stored as v and the bytes of w (`Ring::split`): mostly v is large. There are many of these
/// tables and most of their rows are empty, so each is one block of bytes (nothing if it has no entry):
///   rows, entries, wide (u32 each); the first entry of each row i, as base[i / 32] (u32) + offset[i] (u16), or as
///   u32 if `wide`; the columns (u16) and the valuations (u8) of the entries; the position of the bytes of every
///   8th entry (u32); the bytes.
struct Packed<const N: usize>(Box<[u8]>);

fn read_u32(data: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(data[at..at + 4].try_into().unwrap())
}

fn read_u16(data: &[u8], at: usize) -> u16 {
    u16::from_le_bytes(data[at..at + 2].try_into().unwrap())
}

impl<const N: usize> Packed<N> {
    fn new(ring: Ring<N>, m: &Matrix<N>) -> Self {
        assert!(m.cols <= 1 << 16 && N <= 8);
        let mut starts = Vec::with_capacity(m.rows + 1);
        let (mut index, mut valuation, mut at, mut bytes) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        for i in 0..=m.rows {
            starts.push(index.len() as u32);
            if i == m.rows {
                break;
            }
            for (j, x) in m.row(i).iter().enumerate().filter(|(_, x)| !zero(x)) {
                let (v, w) = ring.split(x);
                let length = ring.bytes_below[v] as usize;
                let all: Vec<u8> = w.iter().flat_map(|x| x.to_le_bytes()).collect();
                assert!(all[length..].iter().all(|&b| b == 0), "a number is too long");
                if index.len() % 8 == 0 {
                    at.push(bytes.len() as u32);
                }
                index.push(j as u16);
                valuation.push(v as u8);
                bytes.extend_from_slice(&all[..length]);
            }
        }
        if index.is_empty() {
            return Self(Box::new([]));
        }
        let base: Vec<u32> = starts.iter().step_by(32).copied().collect();
        let wide = starts.iter().enumerate().any(|(i, &s)| s - base[i / 32] > u16::MAX as u32);
        let mut out = Vec::new();
        for x in [m.rows as u32, index.len() as u32, wide as u32] {
            out.extend_from_slice(&x.to_le_bytes());
        }
        if wide {
            starts.iter().for_each(|s| out.extend_from_slice(&s.to_le_bytes()));
        } else {
            base.iter().for_each(|s| out.extend_from_slice(&s.to_le_bytes()));
            for (i, s) in starts.iter().enumerate() {
                out.extend_from_slice(&((s - base[i / 32]) as u16).to_le_bytes());
            }
        }
        index.iter().for_each(|j| out.extend_from_slice(&j.to_le_bytes()));
        out.extend_from_slice(&valuation);
        at.iter().for_each(|s| out.extend_from_slice(&s.to_le_bytes()));
        out.extend_from_slice(&bytes);
        Self(out.into_boxed_slice())
    }
    fn bytes(&self) -> usize {
        self.0.len() + size_of::<Self>()
    }
    /// The positions of the parts: row starts, columns, valuations, positions of the bytes, bytes.
    #[inline(always)]
    fn layout(&self) -> (usize, usize, usize, usize, usize, usize, bool) {
        let d = &self.0;
        let (rows, n, wide) = (read_u32(d, 0) as usize, read_u32(d, 4) as usize, read_u32(d, 8) == 1);
        let starts = 12;
        let index =
            starts + if wide { 4 * (rows + 1) } else { 4 * rows.div_ceil(32).max(1) + 2 * (rows + 1) };
        let base_len = if rows % 32 == 0 { rows / 32 + 1 } else { rows.div_ceil(32) };
        let index = if wide { index } else { starts + 4 * base_len + 2 * (rows + 1) };
        let valuation = index + 2 * n;
        let at = valuation + n;
        let bytes = at + 4 * n.div_ceil(8);
        (starts, index, valuation, at, bytes, base_len, wide)
    }
    #[inline(always)]
    fn start(&self, i: usize, starts: usize, base_len: usize, wide: bool) -> usize {
        let d = &self.0;
        if wide {
            read_u32(d, starts + 4 * i) as usize
        } else {
            (read_u32(d, starts + 4 * (i / 32)) + read_u16(d, starts + 4 * base_len + 2 * i) as u32) as usize
        }
    }
    fn row(&self, ring: Ring<N>, i: usize) -> impl Iterator<Item = (usize, Int<N>)> {
        let d = &self.0;
        let (mut first, mut last, mut pos) = (0, 0, 0);
        let (mut index, mut valuation) = (0, 0);
        if !d.is_empty() {
            let (starts, ix, val, at, bytes, base_len, wide) = self.layout();
            (index, valuation) = (ix, val);
            first = self.start(i, starts, base_len, wide);
            last = self.start(i + 1, starts, base_len, wide);
            if first < last {
                pos = bytes + read_u32(d, at + 4 * (first / 8)) as usize;
                for e in first / 8 * 8..first {
                    pos += ring.bytes_below[d[valuation + e] as usize] as usize;
                }
            }
        }
        (first..last).map(move |e| {
            let v = d[valuation + e] as usize;
            let length = ring.bytes_below[v] as usize;
            let mut buffer = [0u8; 64];
            buffer[..length].copy_from_slice(&d[pos..pos + length]);
            pos += length;
            let words = length.div_ceil(8);
            let mut w = [0u64; N];
            for (k, x) in w.iter_mut().enumerate().take(words) {
                *x = u64::from_le_bytes(buffer[8 * k..8 * k + 8].try_into().unwrap());
            }
            (read_u16(d, index + 2 * e) as usize, ring.join(v, &w, words))
        })
    }
}

/// f(0), .., f(n - 1), computed by several threads, the last ones first.
pub fn parallel<T: Send>(threads: usize, n: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
    if threads < 2 || n < 2 {
        return (0..n).map(f).collect();
    }
    let next = std::sync::atomic::AtomicUsize::new(0);
    let mut all: Vec<(usize, T)> = std::thread::scope(|scope| {
        let work = || {
            let mut out = Vec::new();
            loop {
                let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                if i >= n {
                    return out;
                }
                out.push((n - 1 - i, f(n - 1 - i)));
            }
        };
        let list: Vec<_> = (0..threads.min(n)).map(|_| scope.spawn(work)).collect();
        list.into_iter().flat_map(|h| h.join().expect("a thread failed")).collect()
    });
    all.sort_by_key(|x| x.0);
    all.into_iter().map(|x| x.1).collect()
}

/// The number of threads for a step: 1 if the matrices are small.
fn few<const N: usize>(threads: usize, work: &[(Matrix<N>, Matrix<N>)]) -> usize {
    if work.iter().map(|x| x.0.a.len()).sum::<usize>() < 100_000 { 1 } else { threads }
}

/// a - c b
pub fn subtract<const N: usize>(ring: Ring<N>, a: &mut [Int<N>], c: &Int<N>, b: &[Int<N>]) {
    if zero(c) {
        return;
    }
    let c = ring.neg(c);
    for (x, y) in a.iter_mut().zip(b) {
        if !zero(y) {
            *x = ring.add(*x, ring.mul(&c, y));
        }
    }
}

/// The image of d_s in degree t, a direct summand: a basis with 1 in the column pivots[i] and 0 in the others.
pub struct Image<const N: usize> {
    pub pivots: Vec<usize>,
    /// The columns that are no pivots.
    pub free: Vec<usize>,
    /// Row i: the entries in the columns `free`.
    rest: Sparse<N>,
    /// Row i as a combination of the rows `from` of d_s.
    combination: Sparse<N>,
    from: Vec<usize>,
}

impl<const N: usize> Image<N> {
    fn bytes(&self) -> usize {
        (self.pivots.capacity() + self.free.capacity() + self.from.capacity()) * 8
            + self.rest.bytes()
            + self.combination.bytes()
    }
    /// The image of 0, in a module with a basis of n elements.
    fn zero(n: usize) -> Self {
        Self {
            pivots: Vec::new(),
            free: (0..n).collect(),
            rest: Sparse::empty(),
            combination: Sparse::empty(),
            from: Vec::new(),
        }
    }
}

pub struct Resolution<const N: usize> {
    /// By s: the degrees of the generators, ascending.
    pub gens: Vec<Vec<usize>>,
    /// By s and t: d: W_{s-1} -> W_s, in the bases l^E x (s = 0: empty).
    pub d: Vec<Vec<Sparse<N>>>,
    /// By s and t.
    images: Vec<Vec<Image<N>>>,
    /// By s, generator and degree t (from that of the generator on): delta_y on W_{s-1}, and the sums of
    /// `lower_terms`. This is all that later degrees need; d and the images can be dropped (`forget`).
    delta: Vec<Vec<Vec<Value<N>>>>,
}

impl<const N: usize> Resolution<N> {
    /// The position in W_s, degree t, at which each generator starts, and the dimension.
    pub fn offsets(&self, monos: &Monos, s: usize, t: usize) -> (Vec<usize>, usize) {
        offsets(monos, &self.gens[s], t)
    }

    /// The degree 0.
    pub fn new(ring: Ring<N>, top: usize) -> Self {
        // Ext^s starts in degree about sp/2; an assertion in `step` checks that this is enough.
        let last = 2 * top / ring.p as usize + 3;
        let mut gens = vec![Vec::new(); last + 1];
        gens[0].push(0);
        let d = (0..=last).map(|_| vec![Sparse::empty()]).collect();
        let delta = (0..=last).map(|_| Vec::new()).collect();
        let mut images: Vec<Vec<Image<N>>> = (0..=last).map(|_| vec![Image::zero(0)]).collect();
        images[0][0].free = vec![0];
        Self { gens, d, images, delta }
    }

    /// Bytes of d, of the images, and of the values that are kept (delta, phi).
    pub fn bytes(&self) -> [usize; 4] {
        let d = self.d.iter().flatten().map(Sparse::bytes).sum();
        let images = self.images.iter().flatten().map(Image::bytes).sum();
        let values = self.delta.iter().flatten().flatten();
        let delta = values.clone().map(|v| v.delta.bytes()).sum();
        [d, images, delta, values.map(|v| v.phi.bytes()).sum()]
    }

    /// Drops d and the images in degree t.
    pub fn forget(&mut self, t: usize) {
        self.d.iter_mut().for_each(|x| x[t] = Sparse::empty());
        self.images.iter_mut().filter_map(|x| x.get_mut(t)).for_each(|x| *x = Image::zero(0));
    }

    /// The degree t, after all lower ones.
    pub fn step(
        &mut self,
        ring: Ring<N>,
        monos: &Monos,
        unit: &Unit<N>,
        to_q: &[Vec<Poly<N>>],
        t: usize,
        threads: usize,
    ) {
        let Self { gens, d, images, delta } = self;
        let last = gens.len() - 1;
        {
            let mut image = Image::zero(monos.count(t));
            d[0].push(Sparse::empty());
            // Only values from lower degrees are needed for this, so all s can be treated at once.
            let work: Vec<(usize, usize)> =
                (1..=last).flat_map(|s| (0..gens[s].len()).map(move |y| (s, y))).collect();
            let known = parallel(threads, work.len(), |i| {
                let (s, y) = work[i];
                let (source, height) = offsets(monos, &gens[s - 1], t);
                lower_terms(ring, monos, unit, &gens[s - 1], &delta[s][y], gens[s][y], 0, t, &source, height)
            });
            let mut known = known.into_iter();
            for s in 1..=last {
                let height = offsets(monos, &gens[s - 1], t).1;
                let mut columns = Vec::new();
                let known: Vec<(Matrix<N>, Matrix<N>)> = known.by_ref().take(gens[s].len()).collect();
                let solved = parallel(few(threads, &known), known.len(), |y| {
                    let (mut known, mut part) = known[y].clone();
                    // The generators of X_{s-1} found in degree t: there are no lower terms on them.
                    for m in [&mut known, &mut part] {
                        m.a.resize(height * m.cols, [0; N]);
                        m.rows = height;
                    }
                    let (full, new) = correct(ring, monos, to_q, &image, known, None, t - gens[s][y]);
                    (full, Value::new(ring, part, &new))
                });
                for (y, (full, value)) in solved.into_iter().enumerate() {
                    delta[s][y].push(value);
                    columns.push(full);
                }
                // The rows `free` are a basis of W_{s-1} modulo the image of d_{s-1}, on which d_s is injective.
                let width: usize = columns.iter().map(|c| c.cols).sum();
                let mut rows: Vec<Vec<Int<N>>> = image
                    .free
                    .iter()
                    .map(|&n| columns.iter().flat_map(|c| c.row(n).iter().copied()).collect())
                    .collect();
                let mut pivots: Vec<usize> = Vec::new();
                let mut new = 0;
                let mut u = Matrix::new(rows.len(), rows.len());
                for i in 0..rows.len() {
                    u.a[i * u.cols + i] = ring.one;
                    let (done, rest) = rows.split_at_mut(i);
                    let row = &mut rest[0];
                    row.resize(width + new, [0; N]);
                    for (j, (b, &c)) in done.iter().zip(&pivots).enumerate() {
                        let x = row[c];
                        subtract(ring, row, &x, b);
                        let (above, own) = u.a.split_at_mut(i * u.cols);
                        subtract(ring, &mut own[..u.cols], &x, &above[j * u.cols..][..u.cols]);
                    }
                    let c = match row.iter().position(|x| ring.unit(x)) {
                        Some(c) => c,
                        None => {
                            // A new generator: the functional 1 on this row, 0 on the others of `free`.
                            let mut f = Matrix::new(height, 1);
                            f.a[image.free[i]] = ring.one;
                            for (j, &c) in image.pivots.iter().enumerate() {
                                let row = image.rest.row(j);
                                if let Ok(k) = row.binary_search_by_key(&(i as u32), |x| x.0) {
                                    f.a[c] = ring.neg(&row[k].1);
                                }
                            }
                            gens[s].push(t);
                            columns.push(f.clone());
                            delta[s].push(vec![Value::new(ring, Matrix::new(height, 1), &f)]);
                            new += 1;
                            row.push(ring.one);
                            width + new - 1
                        }
                    };
                    let inverse = ring.inv(&row[c]);
                    for x in row.iter_mut() {
                        *x = ring.mul(x, &inverse);
                    }
                    for x in &mut u.a[i * u.cols..(i + 1) * u.cols] {
                        *x = ring.mul(x, &inverse);
                    }
                    pivots.push(c);
                }
                for row in &mut rows {
                    row.resize(width + new, [0; N]);
                }
                for i in (0..rows.len()).rev() {
                    let (above, rest) = rows.split_at_mut(i);
                    for (j, a) in above.iter_mut().enumerate() {
                        let x = a[pivots[i]];
                        subtract(ring, a, &x, &rest[0]);
                        let (first, own) = u.a.split_at_mut(i * u.cols);
                        subtract(ring, &mut first[j * u.cols..][..u.cols], &x, &own[..u.cols]);
                    }
                }
                let mut full = Matrix::new(height, width + new);
                let mut at = 0;
                for c in &columns {
                    for i in 0..height {
                        full.a[i * full.cols + at..][..c.cols].copy_from_slice(c.row(i));
                    }
                    at += c.cols;
                }
                let sparse = Sparse::new(&full);
                if s > 1 {
                    let square = d[s - 1][t].times(ring, &sparse, 0, sparse.cols);
                    assert!(square.a.iter().all(zero), "dd is not 0 for s = {s}, t = {t}");
                }
                let mut is_pivot = vec![false; width + new];
                pivots.iter().for_each(|&c| is_pivot[c] = true);
                let free: Vec<usize> = (0..width + new).filter(|&c| !is_pivot[c]).collect();
                let mut rest = Matrix::new(rows.len(), free.len());
                for (i, r) in rows.iter().enumerate() {
                    for (j, &c) in free.iter().enumerate() {
                        rest.a[i * free.len() + j] = r[c];
                    }
                }
                let next = Image {
                    pivots,
                    free,
                    rest: Sparse::new(&rest),
                    combination: Sparse::new(&u),
                    from: image.free.clone(),
                };
                images[s - 1].push(std::mem::replace(&mut image, next));
                d[s].push(sparse);
            }
            assert!(gens[last].is_empty() && image.free.is_empty(), "the resolution is longer than {last}");
        }
    }
}

/// The chain map W_s -> W_{s+a}, degree u -> u + b, that sends 1 to a cocycle of A⊗X_a of degree b (in the basis l^E x).
pub struct ChainMap<const N: usize> {
    pub a: usize,
    pub b: usize,
    cocycle: Vec<Int<N>>,
    /// By s and u.
    pub out: Vec<Vec<Sparse<N>>>,
    /// By s, generator of X_{s+a} and degree of the source, from degree g - b on.
    values: Vec<Vec<Vec<Value<N>>>>,
}

impl<const N: usize> ChainMap<N> {
    pub fn new(res: &Resolution<N>, a: usize, b: usize, cocycle: Vec<Int<N>>) -> Self {
        let last = res.gens.len() - a - 1;
        Self {
            a,
            b,
            cocycle,
            out: (0..last).map(|_| Vec::new()).collect(),
            values: (0..last).map(|_| Vec::new()).collect(),
        }
    }

    /// Bytes of the matrices `out`, of delta and of phi.
    pub fn bytes(&self) -> [usize; 3] {
        let values = self.values.iter().flatten().flatten();
        [
            self.out.iter().flatten().map(Sparse::bytes).sum(),
            values.clone().map(|v| v.delta.bytes()).sum(),
            values.map(|v| v.phi.bytes()).sum(),
        ]
    }

    pub fn forget(&mut self, u: usize) {
        self.out.iter_mut().for_each(|x| x[u] = Sparse::empty());
    }

    /// The degree u of the source, after all lower ones; the resolution has to be there in the degrees u and u + b.
    pub fn step(
        &mut self,
        res: &Resolution<N>,
        ring: Ring<N>,
        monos: &Monos,
        unit: &Unit<N>,
        to_q: &[Vec<Poly<N>>],
        u: usize,
        threads: usize,
    ) {
        let Self { a, b, cocycle, out, values } = self;
        let (a, b) = (*a, *b);
        let last = out.len();
        for (s, v) in values.iter_mut().enumerate() {
            v.resize_with(res.gens[s + a].len(), Vec::new);
        }
        {
            let work: Vec<(usize, usize, usize)> = (0..last)
                .flat_map(|s| {
                    res.gens[s + a]
                        .iter()
                        .enumerate()
                        .take_while(|x| *x.1 <= u + b)
                        .map(move |(y, &g)| (s, y, g))
                })
                .collect();
            // The source begins in degree 0; degrees below g - b have no values.
            let known = parallel(threads, work.len(), |i| {
                let (s, y, g) = work[i];
                let (start, height) = res.offsets(monos, s, u);

                lower_terms(
                    ring,
                    monos,
                    unit,
                    &res.gens[s],
                    &values[s][y],
                    g.saturating_sub(b),
                    b.saturating_sub(g),
                    u,
                    &start,
                    height,
                )
            });
            let mut known = known.into_iter();
            for s in 0..last {
                let height = res.offsets(monos, s, u).1;
                let starts = res.offsets(monos, s + a, u + b).0;
                let mut columns = Vec::new();
                let known: Vec<(Matrix<N>, Matrix<N>)> = known.by_ref().take(starts.len()).collect();
                let solved = parallel(few(threads, &known), known.len(), |y| {
                    let (known, part) = known[y].clone();
                    let degree = u + b - res.gens[s + a][y];
                    let right = (s > 0 && u > 0).then(|| {
                        out[s - 1][u].times(
                            ring,
                            &res.d[s + a][u + b],
                            starts[y],
                            starts[y] + monos.count(degree),
                        )
                    });
                    let (mut full, mut new) =
                        correct(ring, monos, to_q, &res.images[s][u], known, right.as_ref(), degree);
                    if s == 0 && u == 0 {
                        full.a.copy_from_slice(&cocycle[starts[y]..starts[y] + full.cols]);
                        new.a.copy_from_slice(&full.a);
                    }
                    (full, Value::new(ring, part, &new))
                });
                for (y, (full, value)) in solved.into_iter().enumerate() {
                    values[s][y].push(value);
                    columns.push(full);
                }
                let width = columns.iter().map(|c| c.cols).sum();
                let mut full = Matrix::new(height, width);
                let mut at = 0;
                for c in &columns {
                    for i in 0..height {
                        full.a[i * width + at..][..c.cols].copy_from_slice(c.row(i));
                    }
                    at += c.cols;
                }
                let full = Sparse::new(&full);
                if s > 0 && u > 0 {
                    let one = res.d[s][u].times(ring, &full, 0, full.cols);
                    let two = out[s - 1][u].times(ring, &res.d[s + a][u + b], 0, full.cols);
                    assert!(one.a == two.a, "not a chain map for s = {s}, u = {u}");
                }
                out[s].push(full);
            }
        }
    }
}

fn offsets(monos: &Monos, gens: &[usize], t: usize) -> (Vec<usize>, usize) {
    let mut n = 0;
    let list = gens
        .iter()
        .take_while(|&&g| g <= t)
        .map(|&g| {
            n += monos.count(t - g);
            n - monos.count(t - g)
        })
        .collect();
    (list, n)
}

/// delta_y in one degree, and the sums phi of `lower_terms`.
struct Value<const N: usize> {
    delta: Packed<N>,
    phi: Packed<N>,
}

impl<const N: usize> Value<N> {
    fn new(ring: Ring<N>, mut part: Matrix<N>, delta: &Matrix<N>) -> Self {
        for (x, &y) in part.a.iter_mut().zip(&delta.a) {
            *x = ring.add(*x, y);
        }
        Self { delta: Packed::new(ring, delta), phi: Packed::new(ring, &part) }
    }
}

/// The part of d_y that comes from the values of delta_y in degrees below t. delta: the values from degree g
/// on, those in degree u being of degree u - g + excess.
/// For E without l_1 let phi_a(E) be the sum of the c l^F delta_y(t_1^a t^G), over the terms c l^F t^G of
/// eta_R(l)^E. Then d_y(l_1^a l^E) = sum_i binomial(a, i) l_1^i phi_{a-i}(E), and phi_{a-i} was found in degree t - i.
/// The second result is the part of phi_a(E) without the term t^E, on which delta_y is not known yet.
#[allow(clippy::too_many_arguments)]
fn lower_terms<const N: usize>(
    ring: Ring<N>,
    monos: &Monos,
    unit: &Unit<N>,
    source: &[usize],
    delta: &[Value<N>],
    g: usize,
    excess: usize,
    t: usize,
    start: &[usize],
    height: usize,
) -> (Matrix<N>, Matrix<N>) {
    let width = monos.count(t - g + excess);
    let mut out = Matrix::new(height, width);
    let mut part = Matrix::new(height, width);
    let mut sum = vec![Sum::ZERO; width];
    let starts: Vec<Vec<usize>> = (g..t).map(|u| offsets(monos, source, u).0).collect();
    for (x, &at) in start.iter().enumerate() {
        let e_degree = t - source[x];
        for (position, e) in monos.list[e_degree].iter().enumerate() {
            let a = e[0] as usize;
            let mut rest = *e;
            rest[0] = 0;
            let below = e_degree - a;
            for term in &unit.terms[below][monos.find(below, &rest)][1..] {
                let f_degree = term.f_degree as usize;
                if t - f_degree < g {
                    break; // sorted by the degree of F
                }
                let u = t - f_degree;
                let mut power = monos.list[below - f_degree][term.g as usize];
                power[0] += a as u16;
                let row =
                    delta[u - g].delta.row(ring, starts[u - g][x] + monos.find(e_degree - f_degree, &power));
                let f = &monos.list[f_degree][term.f as usize];
                let list = &monos.list[u - g + excess];
                for (h, v) in row {
                    sum[monos.find(t - g + excess, &add(f, &list[h]))].add(&term.c, &v);
                }
            }
            let place = (at + position) * width..(at + position + 1) * width;
            ring.reduce(&mut sum, &mut part.a[place.clone()]);
            for i in 1..=a.min(t - g) {
                let u = t - i;
                rest[0] = (a - i) as u16;
                let c = &unit.binomial[a][i];
                let list = &monos.list[u - g + excess];
                for (h, v) in delta[u - g].phi.row(ring, starts[u - g][x] + monos.find(e_degree - i, &rest)) {
                    let mut f = list[h];
                    f[0] += i as u16;
                    sum[monos.find(t - g + excess, &f)].add(c, &v);
                }
            }
            ring.reduce(&mut sum, &mut out.a[place.clone()]);
            for (z, y) in out.a[place.clone()].iter_mut().zip(&part.a[place]) {
                *z = ring.add(*z, *y);
            }
        }
    }
    (out, part)
}

/// Solves d(N + delta) = right (0 if not given) with delta = 0 on the rows `free` of the image of d.
/// Returns N + delta and delta.
fn correct<const N: usize>(
    ring: Ring<N>,
    monos: &Monos,
    to_q: &[Vec<Poly<N>>],
    image: &Image<N>,
    known: Matrix<N>,
    right: Option<&Matrix<N>>,
    degree: usize,
) -> (Matrix<N>, Matrix<N>) {
    let width = known.cols;
    let mut full = known;
    let mut delta = Matrix::new(full.rows, width);
    let mut sum = vec![Sum::ZERO; width];
    for (i, &c) in image.pivots.iter().enumerate() {
        for (n, a) in image.rest.row(i) {
            for (z, x) in sum.iter_mut().zip(full.row(image.free[*n as usize])) {
                if !zero(x) {
                    z.add(a, x);
                }
            }
        }
        let mut value = vec![[0; N]; width];
        ring.reduce(&mut sum, &mut value);
        for x in &mut value {
            *x = ring.neg(x);
        }
        if let Some(r) = right {
            for (n, a) in image.combination.row(i) {
                subtract(ring, &mut value, &ring.neg(a), r.row(image.from[*n as usize]));
            }
        }
        for (j, x) in value.into_iter().enumerate() {
            delta.a[c * width + j] = ring.add(x, ring.neg(&full.a[c * width + j]));
            full.a[c * width + j] = x;
        }
        // The correction has values in A: the coefficient of q^J is divisible by p^|J|.
        for (j, x) in delta.row(c).iter().enumerate() {
            if !zero(x) {
                for (e, y) in &to_q[degree][j] {
                    sum[monos.find(degree, e)].add(x, y);
                }
            }
        }
        let mut q = vec![[0; N]; width];
        ring.reduce(&mut sum, &mut q);
        for (k, x) in q.iter().enumerate() {
            let l = length(&monos.list[degree][k]).min(ring.r as usize);
            assert!(ring.val(x) >= l, "a correction is not in A");
        }
    }
    (full, delta)
}
