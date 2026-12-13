//! A finite list of natural summands, tagged by which half of a partition they enter.
//!
//! The three folds share the same constructor structure. The partition theorem
//! is proved at `nil`, `left` and `right`, not rebuilt at every list length.

use crate::data::{Case, Ctor, Env, Fn, Signature, Ty};
use crate::kernel::{add_congr, all_elim, assume, convert, induction_on, refl, sym, zero_add_ax};
use crate::peano::{add_assoc_at, add_comm_at, chain};
use crate::{Error, Expr, Prop, Thm};

const LIST: &str = "SumPartition";
const NIL: &str = "sum_nil";
const LEFT: &str = "sum_left";
const RIGHT: &str = "sum_right";
const TOTAL: &str = "sum_total";
const LEFT_SUM: &str = "sum_left_total";
const RIGHT_SUM: &str = "sum_right_total";
const HEAD: &str = "head";
const TAIL: &str = "tail";

fn symbol(name: &str, args: Vec<Expr>) -> Expr {
    Expr::Sym(name.into(), args)
}

fn fold(name: &str, list: &Expr) -> Expr {
    symbol(name, vec![list.clone()])
}

fn claim(list: &Expr) -> Prop {
    Prop::Eq(
        fold(TOTAL, list),
        fold(LEFT_SUM, list) + fold(RIGHT_SUM, list),
    )
}

fn environment() -> Result<Env, Error> {
    let mut env = Env::new();
    env.declare(Signature {
        name: LIST.into(),
        params: vec![],
        ctors: [NIL, LEFT, RIGHT]
            .into_iter()
            .map(|ctor| Ctor {
                name: ctor.into(),
                args: if ctor == NIL {
                    vec![]
                } else {
                    vec![Ty::Nat, Ty::SelfType]
                },
            })
            .collect(),
    })
    .map_err(|_| Error::Shape("finite_sum: invalid list declaration"))?;
    for (name, take_left, take_right) in [
        (TOTAL, true, true),
        (LEFT_SUM, true, false),
        (RIGHT_SUM, false, true),
    ] {
        let case = |ctor: &str, take: bool| {
            let tail = fold(name, &Expr::var(TAIL));
            Case {
                ctor: ctor.into(),
                binders: vec![HEAD.into(), TAIL.into()],
                body: if take { Expr::var(HEAD) + tail } else { tail },
            }
        };
        env.define(Fn {
            name: name.into(),
            ind: LIST.into(),
            params: vec![],
            cases: vec![
                Case {
                    ctor: NIL.into(),
                    binders: vec![],
                    body: Expr::lit(0),
                },
                case(LEFT, take_left),
                case(RIGHT, take_right),
            ],
        })
        .map_err(|_| Error::Shape("finite_sum: invalid fold definition"))?;
    }
    Ok(env)
}

pub fn prove_sum_partition(env: &Env) -> Result<Thm, Error> {
    let zero = Expr::lit(0);
    let head = Expr::var(HEAD);
    let tail = Expr::var(TAIL);
    let nil = symbol(NIL, vec![]);
    let left = symbol(LEFT, vec![head.clone(), tail.clone()]);
    let right = symbol(RIGHT, vec![head.clone(), tail.clone()]);
    let (a, b) = (fold(LEFT_SUM, &tail), fold(RIGHT_SUM, &tail));
    let total = head.clone() + fold(TOTAL, &tail);
    let ih = assume(claim(&tail))?;
    let carry = add_congr(&refl(&head)?, &ih)?;
    let base = chain(&[
        convert(env, &fold(TOTAL, &nil), &zero)?,
        sym(&zero_add_ax(&zero)?)?,
        convert(
            env,
            &(zero.clone() + zero),
            &(fold(LEFT_SUM, &nil) + fold(RIGHT_SUM, &nil)),
        )?,
    ])?;
    let at_left = chain(&[
        convert(env, &fold(TOTAL, &left), &total)?,
        carry.clone(),
        sym(&add_assoc_at(&head, &a, &b)?)?,
        convert(
            env,
            &((head.clone() + a.clone()) + b.clone()),
            &(fold(LEFT_SUM, &left) + fold(RIGHT_SUM, &left)),
        )?,
    ])?;
    let at_right = chain(&[
        convert(env, &fold(TOTAL, &right), &total)?,
        carry,
        sym(&add_assoc_at(&head, &a, &b)?)?,
        add_congr(&add_comm_at(&head, &a)?, &refl(&b)?)?,
        add_assoc_at(&a, &head, &b)?,
        convert(
            env,
            &(a + (head + b)),
            &(fold(LEFT_SUM, &right) + fold(RIGHT_SUM, &right)),
        )?,
    ])?;
    induction_on(
        env,
        LIST,
        TAIL,
        &claim(&tail),
        &[
            (&[], &base),
            (&[HEAD, TAIL], &at_left),
            (&[HEAD, TAIL], &at_right),
        ],
    )
}

pub(crate) struct Partition {
    env: Env,
    theorem: Thm,
}

impl Partition {
    pub(crate) fn checked() -> Result<Self, Error> {
        let env = environment()?;
        let theorem = prove_sum_partition(&env)?;
        Ok(Self { env, theorem })
    }

    /// A concrete instance: the terms on each side retain their input order.
    /// Both `false` and `true` are ordinary data: `false` selects the left sum.
    pub fn split_sum(&self, tagged: &[(bool, Expr)]) -> Result<Thm, Error> {
        let list = tagged
            .iter()
            .rev()
            .fold(symbol(NIL, vec![]), |tail, (right, head)| {
                symbol(if *right { RIGHT } else { LEFT }, vec![head.clone(), tail])
            });
        let instance = all_elim(&self.theorem, &list)?;
        let Prop::Eq(from, to) = instance.concl() else {
            return Err(Error::Shape(
                "finite_sum: partition does not conclude an equality",
            ));
        };
        let (from_normal, to_normal) = (self.env.normalize(from)?, self.env.normalize(to)?);
        chain(&[
            convert(&self.env, &from_normal, from)?,
            instance.clone(),
            convert(&self.env, to, &to_normal)?,
        ])
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_induction_partitions_a_term_list() {
        let partition = Partition::checked().unwrap();
        assert_eq!(
            partition.theorem.concl(),
            &Prop::All(TAIL.into(), Box::new(claim(&Expr::var(TAIL))))
        );
        assert!(partition.theorem.hyps().is_empty());
        let (a, b, c, z) = (Expr::var("a"), Expr::var("b"), Expr::var("c"), Expr::lit(0));
        let t = partition
            .split_sum(&[(false, a.clone()), (true, b.clone()), (false, c.clone())])
            .unwrap();
        assert_eq!(
            t.concl(),
            &Prop::Eq(
                a.clone() + (b.clone() + (c.clone() + z.clone())),
                (a + (c + z.clone())) + (b + z)
            )
        );
        assert!(t.hyps().is_empty());
        println!(
            "finite_sum induction_steps={} concrete_steps={}",
            partition.theorem.steps(),
            t.steps()
        );
    }
}
