#!/bin/bash

# This script is for processing the extracted Rocq definitions
# before they could be used by the Interpreter or TreeMaker.
# The script performs 4 operations:
#
# 1) It puts in the missing import at the top of the file, and
#    removes the old preamble which is not needed
# 2) It puts in Show and Eq derivings at the bottom of the file
# 3) It replaces the extracted map and set types (Gmap, Gset) with
#    Haskell's HashMap and HashSet, and removes the type definitions
#    that are no longer needed (Decision, RelDecision, MRet, MBind)
# 4) It puts in NFData* and Hashable** derivings at the bottom
#    of the file
#
#  * NFData is needed for the deepseq library, which is in turn
#    needed for strict substitutions. These derivings were made
#    manually, and they were put in a file called "extra_derivings"
# ** Hashable is needed for the TreeMaker component. All of these
#    derivings are also in the "extra_derivings" file.

file=$1

# The script is not idempotent: it must be run on the freshly extracted file only
if grep -q "^import Control.DeepSeq" "$file"; then
	echo "$file has already been preprocessed, extract again first (make extract)" >&2
	exit 1
fi

temp=$(mktemp)

cat preamble >> "$temp"

tail -n +40 "$file" >> "$temp"

grep "^data" "$file" | \
awk '{for (i=2; i<NF; i++) printf "%s ", $i; print ""}' | \
awk '
{	
	if (NF == 1) {
		print "deriving instance Prelude.Show " $0
		print "deriving instance GHC.Base.Eq " $0
	} else {
		printf "deriving instance ("
		for (i=2; i<=NF; i++) {
			printf "Prelude.Show %s", $i
			if (i<NF) {
				printf ", "
			}
		}
		print ") => Prelude.Show (" $0 ")"

		printf "deriving instance ("
		for (i=2; i<=NF; i++) {
			printf "GHC.Base.Eq %s", $i
			if (i<NF) {
				printf ", "
			}
		}
		print ") => GHC.Base.Eq (" $0 ")"
	}
}' >> "$temp"

sed -i -e 's/^type Gmap k a.*/type Gmap k a = Data.HashMap.Strict.HashMap k a/' \
       -e 's/^type Gset k.*/type Gset k = Data.HashSet.HashSet k/' \
       -e 's/^type Decision.*//' \
       -e 's/^type RelDecision a b.*//' \
       -e 's/^type MRet m.*//' \
       -e 's/^type MBind m.*//' $temp

cat extra_derivings >> "$temp"

mv "$temp" "$file"
