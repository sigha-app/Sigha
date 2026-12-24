# The measurements behind `qwen-abl`

Every number the ablation reports comes out of a file here, and every file here comes out
of a run of this crate. `res_*.tsv` are results, `specs*.tsv` are the inputs the runs were
given, and `mask_*.txt` are the head and row masks a run was told to keep. `make_*.py` build
the specs and masks, and `summarize.py` reads the results back.

A number in a document that is not in one of these files is a number without a run behind
it, which is why they are committed instead of kept beside the crate.
