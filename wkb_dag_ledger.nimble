# The DAG engine as a Nim library (src/): the ledger (wkbdag), the BibTeX
# bridge (wkbbib), identities (wkbidentity), ring signatures (wkbring),
# records and replay (wkbrecords), the archive client (wkbarchiveclient)
# and the libsodium binding (wkbsodium); plus the archive peer server
# (wkbarchive). The wkbenchless package itself is described by
# package.json; this file lets other programs (Cartouche) depend on the
# engine.

version       = "0.1.0"
author        = "Luis F. Araujo"
description   = "Citation-graph DAG ledger: engine, BibTeX bridge, ORCID-declared identities"
license       = "MIT"
srcDir        = "src"
installExt    = @["nim"]
bin           = @["wkbarchive"]

requires "nim >= 2.0.0"
requires "checksums"
