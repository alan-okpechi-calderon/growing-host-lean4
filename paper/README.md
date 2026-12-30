# Paper

**Title:** Tumour invasion fronts in a growing host: spreading, front coherence, pushed–pulled transitions, and radial geometry

**Author:** Alan Okpechi Calderón, Independent Researcher

Preprint, not peer reviewed

## Versions in this directory

### rev 3 (published, release v1.0.0)

- [`Okpechi_Calderon_growing_host_final.pdf`](Okpechi_Calderon_growing_host_final.pdf): the published paper, rev 3 (49 pages).
- [`growing_host_rev3_source_with_statements.zip`](growing_host_rev3_source_with_statements.zip): the rev 3 LaTeX source (`growing_host_rev3.tex`), bibliography (`refs.bib`, `.bbl`), figures and compiled PDF. Despite the "with_statements" in its name, the archive contains no separate statements file; the theorem statements are in the `.tex` itself.

### rev 4

- [`Okpechi_Calderon_growing_host_rev4.pdf`](Okpechi_Calderon_growing_host_rev4.pdf): rev 4 (50 pages).
- [`growing_host_rev4_source.zip`](growing_host_rev4_source.zip): rev 4 LaTeX source (`growing_host_rev4.tex`), `refs.bib`, `.bbl`, figures (unchanged from rev 3) and compiled PDF.
- [`rev3-to-rev4.diff`](rev3-to-rev4.diff): unified diff of the LaTeX source, rev 3 to rev 4.
- [`CHANGELOG-paper.md`](CHANGELOG-paper.md): every change, tagged with the referee finding it answers, and the findings not acted on, with reasons.

rev 4 corrects interpretive statements, wording and one fourth decimal found in a hostile-referee review of rev 3. No theorem, proof or numbered result is removed, and theorem, equation, table and figure numbers are the same as in rev 3. rev 4 has no DOI of its own yet; the DOIs below are the published record of rev 3.

## Links

- Simulation code and data: [10.5281/zenodo.25549521](https://doi.org/10.5281/zenodo.25549521)
- Companion c* paper: release v1.1.2 (git tag `v1.1.2`) of [linear-determinacy-cstar-lean4](https://github.com/alan-okpechi-calderon/linear-determinacy-cstar-lean4/releases/tag/v1.1.2); Zenodo concept DOI [10.5281/zenodo.25143698](https://doi.org/10.5281/zenodo.25143698), which resolves to the latest archived version. (rev 3 cited release v1.1.1, [10.5281/zenodo.25143699](https://doi.org/10.5281/zenodo.25143699).)
- Paper DOI (rev 3): [10.5281/zenodo.25552097](https://doi.org/10.5281/zenodo.25552097) (all versions: [10.5281/zenodo.25552096](https://doi.org/10.5281/zenodo.25552096))

## Note on the Lean companion

The Lean companion published with release v1.0.0 had a transcription defect (its solution structures did not tie the initial data to the solution, so that release could derive `False`). The corrected companion is release v1.1.0. It contains no `sorry` and no custom `axiom`: every Lean statement of the paper's results that it formalizes is proved and checked by the Lean kernel. The repository README's "Correction to v1.0.0" section explains what was wrong, why the fix removes it, and what is not claimed (for example, which results are not formalized and which existence facts are assumed). The paper (rev 4) makes no claim about the Lean code, does not rely on it, and is unchanged by these Lean changes.
