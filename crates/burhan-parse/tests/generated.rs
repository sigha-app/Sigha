//! The two generated artifacts, held to what the description says.
//!
//! Three checks, and each one fails for a different mistake: the artifacts must be what
//! the generator emits now (an edited artifact or an edited description that nobody
//! regenerated), the reader must read what `sigha-formats` writes (a reader that agrees
//! with itself and not with the format), and the theorems must be theorems (a proof
//! that stopped being one).

#[path = "../generated/axml_element_reader.rs"]
mod reader;
#[path = "../generated/axml_element_proof.rs"]
mod proof;

use burhan::kernel::Prop;
use burhan_parse::AXML_ELEMENT;
use sigha_formats::axml::{Node, Value, encode};

#[test]
fn the_artifacts_are_what_the_generator_emits() {
    let want = AXML_ELEMENT.reader();
    let have = std::fs::read_to_string(format!(
        "{}/generated/axml_element_reader.rs",
        env!("CARGO_MANIFEST_DIR")
    ))
        .expect("the reader artifact is in the tree");
    assert_eq!(have, want, "the reader artifact is stale: run generate --write");

    let want = AXML_ELEMENT.proof();
    let have = std::fs::read_to_string(format!(
        "{}/generated/axml_element_proof.rs",
        env!("CARGO_MANIFEST_DIR")
    ))
        .expect("the proof artifact is in the tree");
    assert_eq!(have, want, "the proof artifact is stale: run generate --write");
}

/// The chunk the writer writes, as the bytes of one element with two attributes.
fn written_chunk() -> Vec<u8> {
    let node = Node::new("activity")
        .attr("name", 0x0101_0003, Value::Text(".Main".to_string()))
        .attr("exported", 0x0101_0010, Value::Bool(true));
    // `encode` refuses a document it cannot write whole, so a node this small is
    // the case it writes: the `expect` is the statement that the fixture is inside
    // every ceiling the writer has.
    let document = encode(&node).expect("a two-attribute element is written whole");
    // The element chunk is the one whose type is 0x0102; the reader checks the rest.
    for at in 0..document.len().saturating_sub(1) {
        let start = document[at] == 0x02 && document[at + 1] == 0x01;
        if let (true, Some((element, _))) = (start, reader::read(&document[at..])) {
            let end = at + usize::try_from(element.size).expect("a chunk size fits a usize");
            return document[at..end].to_vec();
        }
    }
    panic!("the writer wrote no element chunk");
}

#[test]
fn the_reader_reads_the_chunk_the_writer_writes() {
    let chunk = written_chunk();
    let (element, rest) = reader::read(&chunk).expect("the writer's chunk reads");
    assert_eq!(element.ty, 0x0102, "START_ELEMENT");
    assert_eq!(element.header_size, 0x10);
    assert_eq!(element.attribute_start, 0x14);
    assert_eq!(element.attribute_size, 0x14);
    assert_eq!(element.attribute_count, 2);
    let fixed = u32::try_from(reader::HEADER).expect("36 fits");
    assert_eq!(
        u32::from(element.attribute_count) * reader::STRIDE,
        element.size - fixed,
        "the size relation holds for the chunk the writer wrote"
    );
    assert_eq!(
        usize::try_from(element.size).expect("a chunk size fits a usize"),
        chunk.len(),
        "size is the whole chunk"
    );
    assert!(rest.is_empty(), "the chunk ends where the size says it does");
}

#[test]
fn a_chunk_that_breaks_the_size_relation_is_refused() {
    let mut chunk = written_chunk();
    // One more byte of `size` than the records account for.
    let size = u32::from_le_bytes([chunk[4], chunk[5], chunk[6], chunk[7]]);
    chunk[4..8].copy_from_slice(&(size + 1).to_le_bytes());
    assert!(reader::read(&chunk).is_none(), "the size relation is checked, not assumed");
}

#[test]
fn a_short_chunk_is_refused() {
    let chunk = written_chunk();
    assert!(reader::read(&chunk[..chunk.len() - 1]).is_none(), "the records must be there");
    assert!(reader::read(&chunk[..reader::HEADER - 1]).is_none(), "the header must be there");
}

#[test]
fn the_reader_consumes_the_input() {
    let theorem = proof::reader_consumes_the_input().expect("the length law is a theorem");
    assert!(
        theorem.hyps().is_empty(),
        "the induction hypothesis is discharged by the rule, not carried: {:?}",
        theorem.hyps()
    );
    let Prop::All(name, body) = theorem.concl() else {
        panic!("the theorem is a universal statement, got {:?}", theorem.concl());
    };
    assert_eq!(name, "xs");
    let Prop::Eq(_, right) = &**body else {
        panic!("the body is an equation, got {body:?}");
    };
    assert_eq!(*right, burhan::kernel::Expr::Lit(0), "nothing is left after the last byte");
    assert!(theorem.steps() > 0, "the kernel counted the rule applications");
}

#[test]
fn the_size_relation_holds() {
    let theorem = proof::size_relation().expect("the size relation is a theorem");
    assert_eq!(theorem.concl(), &proof::size_statement());
    assert!(theorem.hyps().is_empty());
}
