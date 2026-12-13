use burhan::kernel::Expr;
fn main() {
    let v = |n: &str| Expr::var(n);
    let (x, y, m, z, w) = (v("x"), v("y"), v("m"), v("z"), v("w"));
    match burhan::z::tmp_move_a(&x, &y, &z, &w, &m) {
        Ok(t) => println!("move_a\tsteps={}\tconcl={:?}", t.steps(), t.concl()),
        Err(e) => println!("move_a\tERROR {e:?}"),
    }
}
