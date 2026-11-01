# SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
# SPDX-License-Identifier: MIT
# umst-formal-double-slit — local verification
.PHONY: lean lean-clean lean-catalog-export lean-stats lean-stats-md sim sim-test sim-gifs sim-gifs-validate telemetry-sample haskell-test coq-check agda-check formal-check ci-local ci-full

lean:
	cd Lean && lake build

# Emit `artifacts/catalog.json` + `artifacts/catalog.lock.json` (see `artifacts/README.md`).
lean-catalog-export:
	APPROVE_CROSS_REPO_MERGE=1 python3 tools/lean_export/export_catalog.py \
		--lean-root Lean \
		--also-lean-root ../umst-formal/Lean \
		--also-lean-repo-tag umst-formal \
		--out artifacts/catalog.json

lean-clean:
	cd Lean && lake clean

# Heuristic declaration counts for docs (excludes Lean/.lake).
lean-stats:
	python3 scripts/lean_decl_stats.py

lean-stats-md:
	python3 scripts/lean_decl_stats.py --markdown

sim:
	python3 sim/toy_double_slit_mi_gate.py --validate
	python3 sim/plot_toy_complementarity_svg.py --validate
	python3 sim/qubit_kraus_sweep.py --validate
	python3 sim/plot_complementarity_svg.py --validate

sim-test:
	python3 -m unittest discover -s sim/tests -p "test_*.py"

# Optional: wave simulation GIFs (matplotlib + imageio; see scripts/generate_sim_gifs.py).
sim-gifs:
	python3 scripts/generate_sim_gifs.py

sim-gifs-validate:
	python3 scripts/generate_sim_gifs.py --validate

# Gap 14: golden Lean-aligned telemetry JSON + run consumer (requires NumPy).
telemetry-sample:
	python3 sim/export_sample_telemetry_trace.py --validate

# Optional: QuickCheck mirror (requires GHC/cabal). See Haskell/README.md.
haskell-test:
	cd Haskell && cabal test

# Optional: integrated Coq/Agda (requires `coqc` / `agda` on PATH).
.PHONY: coq-check agda-check formal-check

# umst-formal beside this repository: the knowing fibre imports SecondLaw from its Process module (Coq/_CoqProject maps
# ../../umst-formal/Coq; Agda/umst-formal-double-slit.agda-lib depends on the umst-formal library).
UMST_FORMAL := ../umst-formal
AGDA_LIBRARIES := $(CURDIR)/Agda/_build/libraries

# Coq: umst-formal's Process and the modules it needs are built in umst-formal's tree first; the build outputs of
# the superseded copy of Constants/SI.v, which no project compiles any more, are cleared so only umst-formal's
# Constants.SI answers to that name.
coq-check:
	cd $(UMST_FORMAL)/Coq && rocq makefile -f _CoqProject -o Makefile.coq && $(MAKE) -f Makefile.coq Process.vo
	cd Coq && rm -f Constants/SI.vo Constants/SI.vok Constants/SI.vos Constants/SI.glob
	cd Coq && rocq makefile -f _CoqProject -o Makefile.coq
	$(MAKE) -C Coq -f Makefile.coq clean
	$(MAKE) -C Coq -f Makefile.coq all

# Agda: every tracked module, as in .github/workflows/formal.yml (a hand-picked list leaves files unchecked), against
# the libraries file of this host with umst-formal's library added.
agda-check:
	@set -e; mkdir -p Agda/_build; \
	{ cat "$$(agda --print-agda-app-dir)/libraries" 2>/dev/null || true; echo "$(abspath $(UMST_FORMAL))/Agda/umst-formal.agda-lib"; } > $(AGDA_LIBRARIES); \
	cd Agda; for f in $$(git ls-files '*.agda' '**/*.agda' | sort -u); do agda --library-file=$(AGDA_LIBRARIES) --warning=error "$$f"; done

# Single entry point for formal verification tracks (Coq + Agda).
formal-check: coq-check agda-check

# CI: after `lake build`, `.github/workflows/lean.yml` runs `pip install -r sim/requirements-optional.txt`
# (includes `sim/requirements.txt`: numpy + pydantic), then the same commands as `make sim` plus unittest.
# Local `make ci-local` does not pip-install: run `pip install -r sim/requirements.txt` for telemetry + NumPy
# tests, or `pip install -r sim/requirements-optional.txt` for QuTiP / matplotlib / SciPy as well.
# `.github/workflows/haskell.yml` runs `cabal test` separately (not part of ci-local).
# Optional: Lean + Python + Haskell in one go (requires cabal/GHC).
ci-local: lean sim sim-test

ci-full: ci-local haskell-test
