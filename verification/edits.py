# Individual (non-mechanical) edits applied by port.py after the mechanical rules, variant `public`.
# IMPORT_ALL: module -> package modules imported with `import all` (private scope), so that the
#   file's proofs can unfold definitions of that module that are not exposed to other modules.
# REPLACE: module -> list of (old text, new text, reason); `old` must occur exactly once.
IMPORT_ALL = {
    'Kerr.PNT.PerronFormula': ['Mathlib.Analysis.Complex.Norm'],
}
REPLACE = {
    'Kerr.PNT.MediumPNT': [(
        "        convert this using 3\n        apply uIoc_of_le\n        exact interval_length_nonneg\n",
        "        rw [uIoc_of_le interval_length_nonneg]\n        exact this\n",
        "`convert … using 3` stops at a different goal in a module"),
    ],
}
