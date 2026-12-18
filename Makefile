PYTHON ?= python3
.PHONY: check papers pdf-check replay

# Offline validation of the delivered files and recorded evidence.
check:
	$(PYTHON) -B checks/check_release.py

# Run in a disposable checkout. The outputs replace the checked-in PDFs.
papers:
	bash sources/build.sh
	$(PYTHON) -B guide/collect.py
	$(MAKE) pdf-check

pdf-check:
	$(PYTHON) -B checks/pdfcheck.py
	$(PYTHON) -B checks/publication.py

# Requires elan. The build is isolated from any saved project objects.
replay:
	bash checks/replay.sh
