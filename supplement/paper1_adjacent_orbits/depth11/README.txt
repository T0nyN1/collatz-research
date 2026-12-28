Depth-11 weight-table certificate (Appendix A of the report, Section A.3)

weight_table_mod177147.txt   the table w(y), 0 <= y < 3^11, one line "y w(y)" per entry
SPEC.md                      self-contained specification (format, constants, conditions C1-C5)
build_table.py / .out        program that produced the table (provenance only; not part of the proof)
verify_table.py / .out       exact-integer checker written from SPEC.md (with negative controls and
                             a positive control on the depth-8 table weight_table_mod6561.txt)
qa_checker.py                second exact-integer checker, written by an independent checker from
                             SPEC.md and Appendix A only, without access to the programs above
qa_check_depth11.out         its output on the depth-11 table
qa_negative_controls.py/.out its negative and boundary controls
SHA256SUMS.txt               SHA-256 checksums of the files in this directory

Commands (from this directory; Python 3, single thread):
  python3 -I verify_table.py weight_table_mod177147.txt ../weight_table_mod6561.txt > verify_table.out
  python3 -I qa_checker.py weight_table_mod177147.txt --k 11 --s0 21/25 --sstar 4203/5000 \
     --A 558643 --B 1405777 --R 1000484 --Wbits 32 \
     --sha256 bc36367e33047a10f9c32bdc3de4d1df1c4753ecbdc2f5ef55eebcedccf3ca7e > qa_check_depth11.out

The outputs were produced in the original audit directory, where the table was one level up for the
second checker; the file name in the first line of qa_check_depth11.out reflects that location,
and qa_negative_controls.py still expects the table in the parent directory (TABLE = ../weight_table_
mod177147.txt): place a copy there, or edit that line, before running it.
Internal task identifiers were removed from the comment headers of the programs and of SPEC.md; the
programs are otherwise unchanged. Neither computation has been peer reviewed or checked in Lean.
