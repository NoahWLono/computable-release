# Fix the paper date in the PDF metadata. Override when issuing a revision.
SOURCE_DATE_EPOCH ?= 1796299200

.PHONY: proofs demo paper check

proofs:
	lake build
	lake env lean Audit.lean

demo:
	lake env lean --run Demo.lean 3 65
	lake env lean --run Demo.lean 4 65
	lake env lean --run Demo.lean lottery 1 1

paper:
	SOURCE_DATE_EPOCH=$(SOURCE_DATE_EPOCH) tectonic -X compile --outdir paper "paper/Noah Weinberger + GPT 6.2 Astra.tex"

check: proofs demo
