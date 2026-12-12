//! The bounds the tree's writers refuse past, held beside the proofs that make
//! them exact.
//!
//! A theorem and the constant it is about are two numbers in two files, and the
//! failure this file is for is the pair drifting apart: the proof stays true
//! about 0x7fff while the writer starts refusing at 0xffff. Each test reads the
//! constant the code uses and the bound the kernel proved, and fails when they
//! are not the same number.

use burhan::kernel::{Expr, Prop};
use burhan::machine::*;

/// The bound a theorem is about, read off its hypothesis: `w <= n`.
fn bound_of(prop: &Prop) -> u128 {
    match prop {
        Prop::Le(_, Expr::Lit(n), _) => *n,
        other => panic!("expected a bound `w <= n`, got {other:?}"),
    }
}

#[test]
fn the_zip_length_bound_is_the_one_the_writer_refuses_past() {
    let (prop, thm) = prove_zip_length_is_exact().expect("the kernel accepts the bound");
    println!("{}", thm.measure_line());
    assert_eq!(bound_of(&prop), sigha_formats::zip_write::MAX_BYTES as u128);
    assert_eq!(ZIP_MAX_BYTES, sigha_formats::zip_write::MAX_BYTES);
    assert_eq!(thm.hyps().len(), 1, "one hypothesis: the bound the guard states");
}

#[test]
fn the_binary_xml_string_bound_is_the_one_the_writer_refuses_past() {
    let (prop, thm) = prove_binary_xml_length_is_exact().expect("the kernel accepts the bound");
    println!("{}", thm.measure_line());
    assert_eq!(bound_of(&prop), sigha_formats::axml::MAX_STRING as u128);
    assert_eq!(AXML_MAX_STRING, sigha_formats::axml::MAX_STRING as u64);
    assert_eq!(thm.hyps().len(), 1);
}

#[test]
fn the_binary_xml_attribute_bound_is_the_one_the_writer_refuses_past() {
    let (prop, thm) = prove_binary_xml_attribute_count_is_exact().expect("the kernel accepts the bound");
    println!("{}", thm.measure_line());
    assert_eq!(bound_of(&prop), sigha_formats::axml::MAX_ATTRIBUTES as u128);
    assert_eq!(AXML_MAX_ATTRIBUTES, sigha_formats::axml::MAX_ATTRIBUTES as u64);
    assert_eq!(thm.hyps().len(), 1);
}

#[test]
fn the_pdf_revision_bound_is_the_one_the_reader_refuses_past() {
    let (prop, thm) = prove_pdf_revision_is_exact().expect("the kernel accepts the bound");
    println!("{}", thm.measure_line());
    assert_eq!(bound_of(&prop), sigha_formats::pdf::MAX_REVISION as u128);
    assert_eq!(PDF_MAX_REVISION, sigha_formats::pdf::MAX_REVISION as u64);
    assert_eq!(thm.hyps().len(), 1);
}

#[test]
fn the_codepage_index_bound_is_the_one_the_table_is_filled_to() {
    let (prop, thm) = prove_codepage_index_is_exact().expect("the kernel accepts the bound");
    println!("{}", thm.measure_line());
    assert_eq!(bound_of(&prop), sigha_formats::rtf::MAX_CODEPAGE_INDEX as u128);
    assert_eq!(RTF_CODEPAGE_LAST, sigha_formats::rtf::MAX_CODEPAGE_INDEX as u64);
    assert_eq!(thm.hyps().len(), 1);
}

#[test]
fn the_zip_entry_count_bound_is_the_one_the_writer_refuses_past() {
    let (prop, thm) = prove_zip_entry_count_is_exact().expect("the kernel accepts the bound");
    println!("{}", thm.measure_line());
    assert_eq!(bound_of(&prop), sigha_formats::zip_write::MAX_ENTRIES as u128);
    assert_eq!(ZIP_MAX_ENTRIES, sigha_formats::zip_write::MAX_ENTRIES as u64);
    assert_eq!(thm.hyps().len(), 1);
}

#[test]
fn the_binary_xml_document_bound_is_the_one_the_writer_refuses_past() {
    let (prop, thm) = prove_binary_xml_document_is_exact().expect("the kernel accepts the bound");
    println!("{}", thm.measure_line());
    assert_eq!(bound_of(&prop), sigha_formats::axml::MAX_DOCUMENT as u128);
    assert_eq!(AXML_MAX_DOCUMENT, sigha_formats::axml::MAX_DOCUMENT as u64);
    assert_eq!(thm.hyps().len(), 1);
}
