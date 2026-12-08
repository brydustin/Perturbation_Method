#!/bin/bash
# Build an ITree/UTP session of the method (Hoare/GUTP) under Isabelle2026, e.g.
#   tools/build_gutp.sh -n GDouble_Cross_UTP      (dry run: lists what would be built)
#   tools/build_gutp.sh -b -v GPerturbative_UTP
cd "$(dirname "$0")/.."
U=/home/dusty/Desktop/Academic/Isabelle_Stuff/IsabelleUTP_2026/src
D="-d . -d Pieces -d Pieces_Oct -d Guarantee -d GChecker -d Pieces_G -d Pieces_GOct -d Hoare"
for e in Optics-main Z_Toolkit-main Shallow-Expressions-main Shallow_Expressions_Z Abstract_Prog_Syntax-main \
         Circus_Toolkit interaction-trees explore-subgoal; do D="$D -d $U/$e"; done
exec /home/dusty/Desktop/Isabelle/Isabelle2026/bin/isabelle build -j 1 -o threads=8 $D "$@"
