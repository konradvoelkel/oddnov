//! Monomials in x_1, x_2, x_3, x_4 with |x_i| = (p^i - 1)/(p - 1): degrees are divided by 2(p-1).
use std::collections::HashMap;

pub const VARS: usize = 4;
pub type Exp = [u16; VARS];

pub struct Monos {
    pub deg: [usize; VARS],
    pub list: Vec<Vec<Exp>>,
    index: Vec<HashMap<Exp, u32>>,
}

impl Monos {
    pub fn new(p: u64, top: usize) -> Self {
        let mut deg = [0; VARS];
        let mut d = 0;
        for x in deg.iter_mut() {
            d = d * p as usize + 1;
            *x = d;
        }
        assert!(d * p as usize + 1 > top, "more variables needed");
        let mut list = vec![Vec::new(); top + 1];
        for d4 in 0..=top / deg[3] {
            for d3 in 0..=(top - d4 * deg[3]) / deg[2] {
                let r = top - d4 * deg[3] - d3 * deg[2];
                for d2 in 0..=r / deg[1] {
                    for d1 in 0..=r - d2 * deg[1] {
                        let e = [d1 as u16, d2 as u16, d3 as u16, d4 as u16];
                        list[d1 + d2 * deg[1] + d3 * deg[2] + d4 * deg[3]].push(e);
                    }
                }
            }
        }
        let index = list
            .iter()
            .map(|l| l.iter().enumerate().map(|(i, e)| (*e, i as u32)).collect())
            .collect();
        Self { deg, list, index }
    }
    pub fn degree(&self, e: &Exp) -> usize {
        (0..VARS).map(|i| e[i] as usize * self.deg[i]).sum()
    }
    pub fn find(&self, d: usize, e: &Exp) -> usize {
        self.index[d][e] as usize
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
