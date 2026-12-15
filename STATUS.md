# Reproduction and scope

The [paper](paper/main.pdf) proves the qualitative lower bound via finite Ramsey thinning and Higman’s lemma. An independent Lean 4.33.1 argument uses iterated ultrafilter limits and Higman’s lemma to obtain the strict inclusion on stars. All eight [axiom probes](lean/axioms.log) use only standard axioms. The quantitative refinements and the construction for arbitrary languages are proved in the paper, not in Lean. The standard-library Python replay checks the small extremal values, exhaustive star colorings in small cases, counter encodings and 1,569,750 nested pairs for the upper construction. Finite checks do not establish unboundedness.

From the repository root:

```sh
python3 -I -B verification/verify.py
(cd lean && lake exe cache get)
bash lean/verify.sh
(cd paper && pdflatex -halt-on-error main.tex && pdflatex -halt-on-error main.tex)
```

The manuscript is not externally peer reviewed.
