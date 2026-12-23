//! Monomials in x_1, .., x_5 with |x_i| = (p^i - 1)/(p - 1): degrees are divided by 2(p-1).
pub const VARS: usize = 5;
pub type Exp = [u16; VARS];

pub struct Monos {
    pub deg: [usize; VARS],
    pub list: Vec<Vec<Exp>>,
    /// By degree and by the exponents of x_5, x_4 and x_3: the position of the first monomial with these. The
    /// next ones have the exponents 1, 2, .. of x_2.
    start: Vec<Vec<u32>>,
    width: usize,
    fourth: usize,
}

impl Monos {
    pub fn new(p: u64, top: usize) -> Self {
        let mut deg = [0; VARS];
        let mut d = 0;
        for x in deg.iter_mut() {
            d = d * p as usize + 1;
            *x = d;
        }
        // x_5 occurs only in its first power.
        assert!(2 * deg[VARS - 1] > top, "more variables needed");
        let mut list = vec![Vec::new(); top + 1];
        let high = |d4: usize, d5: usize| d4 * deg[3] + d5 * deg[4];
        let pairs =
            (0..=top / deg[4]).flat_map(|d5| (0..=(top - d5 * deg[4]) / deg[3]).map(move |d4| (d4, d5)));
        for (d4, d5) in pairs {
            for d3 in 0..=(top - high(d4, d5)) / deg[2] {
                let r = top - high(d4, d5) - d3 * deg[2];
                for d2 in 0..=r / deg[1] {
                    for d1 in 0..=r - d2 * deg[1] {
                        let e = [d1 as u16, d2 as u16, d3 as u16, d4 as u16, d5 as u16];
                        list[d1 + d2 * deg[1] + d3 * deg[2] + high(d4, d5)].push(e);
                    }
                }
            }
        }
        let width = top / deg[2] + 1;
        let fourth = top / deg[3] + 1;
        let start = list
            .iter()
            .map(|l: &Vec<Exp>| {
                let mut row = vec![u32::MAX; (top / deg[4] + 1) * fourth * width];
                for (i, e) in l.iter().enumerate() {
                    let at = &mut row[(e[4] as usize * fourth + e[3] as usize) * width + e[2] as usize];
                    if *at == u32::MAX {
                        *at = i as u32;
                    }
                    assert!(*at + e[1] as u32 == i as u32);
                }
                row
            })
            .collect();
        Self { deg, list, start, width, fourth }
    }
    pub fn degree(&self, e: &Exp) -> usize {
        (0..VARS).map(|i| e[i] as usize * self.deg[i]).sum()
    }
    pub fn find(&self, d: usize, e: &Exp) -> usize {
        (self.start[d][(e[4] as usize * self.fourth + e[3] as usize) * self.width + e[2] as usize]
            + e[1] as u32) as usize
    }
    pub fn count(&self, d: usize) -> usize {
        self.list[d].len()
    }
}

pub fn add(a: &Exp, b: &Exp) -> Exp {
    std::array::from_fn(|i| a[i] + b[i])
}
/// The number of factors.
pub fn length(a: &Exp) -> usize {
    a.iter().map(|&x| x as usize).sum()
}
