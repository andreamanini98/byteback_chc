#!/bin/bash

EXAMPLE_NAME="$1"

CLASS_ARGS=()
for CLASS_NAME in "$@"; do
    CLASS_ARGS+=(-c "$CLASS_NAME")
done

cd example || exit

javac "${EXAMPLE_NAME}.java" -cp ../byteback-specification/build/libs/byteback-specification.jar

export PATH="$PATH:../byteback-tool/build/install/byteback-tool/bin/"

byteback-tool -cp ../byteback-specification/build/libs/byteback-specification.jar -cp . "${CLASS_ARGS[@]}" --no-bpl --chc --chc-int-semantics unbounded -o "${EXAMPLE_NAME}.smt2"

cd ..