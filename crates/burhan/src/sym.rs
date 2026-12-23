//! Names as symbols: one `u32` instead of a `String` on every node.
//!
//! A `Term` carries its variable names as `String`, so a node that says `a` is a
//! pointer, a length and a capacity - 24 bytes on the stack plus an allocation -
//! and every rebuild of a term copies them. The names themselves are a small,
//! closed set: the library's constants and the variables its scripts write. This
//! module gives each one a number once and hands the number out afterwards.
//!
//! The number is not an index into a table the caller has to keep alive: the
//! interner leaks each name once (`Box::leak`) and keeps the `&'static str`, so a
//! `Sym` is meaningful for the life of the process without a lifetime parameter on
//! `Term`, without `Rc`, and without a `RefCell`. The process is a proof run or a
//! test binary; the names it interns are the names it printed.
//!
//! What this buys, measured on the tree before it: 536 sites build a name inside a
//! node, and 469 `.to_string()` calls exist beside them. Both become one `intern`
//! of a `&str` that is already in memory.

use std::collections::HashMap;
use std::fmt;
use std::sync::{Mutex, OnceLock};

/// A name, as a number.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Sym(u32);

struct Interner {
    map: HashMap<&'static str, Sym>,
    names: Vec<&'static str>,
}

fn interner() -> &'static Mutex<Interner> {
    static INTERNER: OnceLock<Mutex<Interner>> = OnceLock::new();
    INTERNER.get_or_init(|| {
        Mutex::new(Interner {
            map: HashMap::new(),
            names: Vec::new(),
        })
    })
}

/// The symbol for `name`, interning it the first time it is asked for.
pub fn intern(name: &str) -> Sym {
    let mut i = interner().lock().unwrap_or_else(|e| e.into_inner());
    if let Some(sym) = i.map.get(name) {
        return *sym;
    }
    let leaked: &'static str = Box::leak(name.to_string().into_boxed_str());
    let sym = Sym(i.names.len() as u32);
    i.names.push(leaked);
    i.map.insert(leaked, sym);
    sym
}

/// The name a symbol stands for.
pub fn name(sym: Sym) -> &'static str {
    let i = interner().lock().unwrap_or_else(|e| e.into_inner());
    i.names[sym.0 as usize]
}

/// How many names the process has interned. A measurement, not a knob.
pub fn interned() -> usize {
    let i = interner().lock().unwrap_or_else(|e| e.into_inner());
    i.names.len()
}

impl Sym {
    pub fn as_str(self) -> &'static str {
        name(self)
    }
}

/// A name prints as the name it was interned from, quoted, so that a `Debug` of a
/// term reads as it did when the field was a `String`: `Var("a")` and not
/// `Var(Sym(0))`. The number is the interner's business and not the reader's, and
/// two spellings that print the same are the same name.
impl fmt::Debug for Sym {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_str(), f)
    }
}

impl fmt::Display for Sym {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(name(*self))
    }
}

impl PartialEq<str> for Sym {
    fn eq(&self, other: &str) -> bool {
        name(*self) == other
    }
}

impl PartialEq<&str> for Sym {
    fn eq(&self, other: &&str) -> bool {
        name(*self) == *other
    }
}

impl PartialEq<Sym> for str {
    fn eq(&self, other: &Sym) -> bool {
        self == name(*other)
    }
}
