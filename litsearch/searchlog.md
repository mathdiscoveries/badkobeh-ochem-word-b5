# Prior-work reading log

Reads behind the relationships in `formalization.yaml`. Each copy was fetched through the
literature-search helper after checking the host's robots.txt (copies reused from earlier
downloads of cs.uwaterloo.ca and numdam.org were not re-checked this round). No copy was taken
from hosts that refuse automated clients, from academia.edu, ResearchGate or HAL, or from archive
copies of such sites. Of the copies read on 2026-11-28, three were supplied to the project (two
publisher PDFs and one author deposit), not fetched by an agent; the arXiv copy was fetched directly (not through the helper) after
checking arxiv.org/robots.txt.

## 2026-11-28

The two publisher copies are scans; for the three supplied copies the text layer was read and the passages that
carry mathematics were checked against rendered page images.

| Work | Copy read | Read | Finding |
|---|---|---|---|
| Santini-Bouchard, Theoret. Comput. Sci. 174 (1997) | publisher's scanned PDF, journal pagination 171 to 191 | in full (substitution diagrams and tables not checked entry by entry); pages 172 and 173 against the page images | Section 1, unnumbered property (page 172) with proof (pages 172 and 173): a minimal sequence coding a three-interval exchange has complexity 2n + 1 (induction from p(1) = 3); minimality is equivalent to regularity, cited from Keane (1975). With the library's distinct backward cut orbits and orbit coding it gives the 2n + 1 count of pi_3(b5). independently-proves, limited to that count. |
| Ferenczi, Holton, Zamboni, J. Anal. Math. 89 (2003), Part II | publisher's scanned PDF, journal pagination 239 to 276 | Sections 1, 2.1 and 3.1, Definition 5 with its note, statements of Lemma 3.4 and Proposition 3.5, Sections 4.1 and 4.2; pages 245, 258, 260 and 268 to 270 against the page images | 2n + 1 is stated for symmetric 3-hat languages (page 245) and, in the proof of Lemma 3.3 (page 260), for i.d.o.c. symmetric exchanges with 2 alpha < 1 and 2 alpha + beta > 1. The exchange of pi_3(b5) has alpha = beta = phi^-3, so 2 alpha + beta < 1: outside those hypotheses (and its mirror image too); Section 4.2 states no complexity there. background. |
| Berthe, Acta Univ. Upsaliensis 86 (2009) | author's HAL deposit lirmm-00106878v1, submitted 16 October 2006, own pagination (correspondence with the published 2009 text not checked) | Sections 1 and 2, Section 4.2 with Lemma 2 and Theorem 2; pages 2 to 4 against the page images | Section 2: Definition 2 (Sturmian words as rotation codings), Lemma 1 with proof, then "Sturmian words have exactly n + 1 factors of length n" (page 3) and "two Sturmian words coding the same rotation have the same set of factors" (page 4). g_fib(b5) and the Fibonacci word code the same rotation (alpha = phi^-2, from the library's rotR), so these give both conclusions of b5_sturmian_projection. Theorem 2 (page 11, m-cubes of discrete planes), the census seat's locator, is unrelated. independently-proves, limited. |
| Ferenczi, Hubert, Zamboni, arXiv:2212.01024 (2022) | arXiv v1 PDF, arxiv.org/pdf/2212.01024v1 (SHA-256 34ad5be6...87369ff4) | pages 1 to 16 (introduction, Sections 1 to 3 through Theorem 15) | Proposition 8: natural codings of interval exchanges satisfy an order condition; Corollary 4: then p(n) = kn + l for n large enough, with k = #A - 1 and l = 1 exactly when there is no connection (proof cites Cassaigne and Nicolas, Theorem 4.5.4, not read); Theorem 15 restates Ferenczi and Zamboni (2008), cited as "[17], Theorem 2". Gives the count only eventually and does not treat b5's codings. background. |

Not obtainable on 2026-11-28, so not read and not credited: Ferenczi and Zamboni, Bull. London Math.
Soc. 40 (2008) (no Wiley access, no arXiv, HAL or open journal copy found), and Coven and Hedlund,
Math. Systems Theory 7 (1973) (no Springer access, no open copy). Each stays background with a note
that names the read sources covering what the package uses, if any.

Reads recorded before this log, not repeated here (named portions only, as the notes in
`formalization.yaml` say): Arnoux, Berthe, Masakova and Pelantova, Integers 8 (2008), Lemma 4.3,
Theorem A and Section 4.3 in the authors' revised copy (irif.fr/~berthe/Articles/BlueTheorem-Revised.pdf),
recorded since commit d7282e5; Doucet, DAIMI PB 15 (1973), section 2, Lemma 1 and the note after
it (page 86) on tidsskrift.dk, the rest not read, recorded since commit 8f41719.

## 2026-11-27

| Work | Copy read | Read | Finding |
|---|---|---|---|
| Rote, J. Number Theory 46 (1994) | author's report version (TU Graz Report 204, version 2a, 10 February 1995), page.mi.fu-berlin.de/rote/Papers/pdf/Sequences+with+subword+complexity+2n.pdf | in full | Theorem 3 (report page 12): complementation-symmetric complexity 2n iff the difference sequence mod 2 is irrational Sturmian. With Du et al. Part II Corollary 2 it gives the Rote-Fibonacci 2n count. independently-proves, limited to that count. |
| Adamczewski, Theoret. Comput. Sci. 307 (2003) | published PDF on the author's page, adamczewski.perso.math.cnrs.fr/article_tcs.pdf | in full | Corollary 15 with Appendix B applies to f5; the coefficient A is nonzero (one elementary loop of f5^6 of nonzero weight, checked by hand and numerically), so the balance of b5 is unbounded. independently-proves; Theorem 5, imported from an unread preprint, not checked. |
| Berstel and Seebold, chapter 2 of Lothaire, Algebraic Combinatorics on Words (2002) | pre-publication manuscript of 30 May 2001, ii.uni.wroc.pl/~aje/WordEq2017/papers/Lothaire_Algebraic.pdf | Section 2.1 | Proposition 2.1.18(1) (same slope, same factors) and Example 2.1.1 (the Fibonacci word has n + 1 factors of length n). independently-proves, limited. |
| Morse and Hedlund, Amer. J. Math. 62 (1940) | OCR of the public archive.org scan of volume 62, item sim_american-journal-of-mathematics_1940_62 | Sections 1, 2, 7, 8; Theorems 3.5 to 3.7; search of the whole article | Theorem 3.7 (page 12): same-frequency irrational Sturmian trajectories share their n + 1 n-chains, hence their blocks (page 24). The n + 1 counts chains, not blocks of n letters. independently-proves, limited to the shared language. |
| Du, Mousavi, Rowland, Schaeffer, Shallit, Part II, Theoret. Comput. Sci. 657 (2017) (`Zbl 1366.68223`, 5-author byline with Eric Rowland) | authors' copy of 10 February 2016, cs.uwaterloo.ca/~shallit/Papers/part2e.pdf | in full | Corollary 2 and Theorem 7 (copy pages 7 and 12). Correspondence with the published text not checked. |
| Du, Mousavi, Schaeffer, Shallit, Part III, Int. J. Found. Comput. Sci. 27 (2016) (`Zbl 1366.68224`, 4-author byline without Rowland, matching `arXiv:1406.0670v4`) | authors' copy of 19 February 2016, cs.uwaterloo.ca/~shallit/Papers/part3b.pdf | in full (listings not checked entry by entry) | Theorem 2 (copy pages 5 and 6): the Fibonacci word has complexity n + 1. |
| Adamczewski, J. Theor. Nombres Bordeaux 14 (2002) | Numdam scan, numdam.org JTNB_2002__14_2_351_0 | in full | Lemme 4.9 (pages 364 and 365), stated for the orbit of 0. |
| Guimond, Masakova, Pelantova, J. Theor. Nombres Bordeaux 15 (2003) | Numdam scan, numdam.org JTNB_2003__15_3_697_0 | in full | Theorem 5.3 (page 710), for bidirectional words. |
| Ruohonen, Ann. Acad. Sci. Fenn. Ser. A I Math. 1 (1975) | journal archive scan, acadsci.fi/mathematica/Vol01/vol01pp143-154.pdf | in full | Theorem 1(iii) (page 144) for every axiom. |

Searched on archive.org (advanced search, public files only) without finding a readable copy:
Coven and Hedlund, Math. Systems Theory 7 (1973); Santini-Bouchard, Theoret. Comput. Sci. 174 (1997);
Ferenczi, Holton and Zamboni, J. Anal. Math. 89 (2003); Ferenczi and Zamboni, Bull. London Math. Soc. 40
(2008); Berthe, LMS Lecture Note Series 279 (2000) (lending-only copy); Berthe, Acta Univ. Upsaliensis 86
(2009).

## Zenodo follow-up search (2026-12-10 UTC, required-term queries)

Run 2026-12-10 (UTC). Earlier automated Zenodo queries sent bare free text,
which Zenodo parses with implicit OR rather than as required terms, so
they did not check Zenodo. This section re-runs only the Zenodo search,
directly against the open Zenodo REST API
(`https://zenodo.org/api/records?q=Q&size=10`; `size=25` with a page
number where a row says so), using Lucene required terms (`+term`) and
quoted phrases, with robots.txt compliance and rate limiting. The top
records of each query were read (title and description) unless a note
below says more was read.

| time_utc | engine | query | total | top records read (Zenodo id) |
|---|---|---|---|---|
| 2026-12-10T04:26:42Z | zenodo | `+Badkobeh +Ochem` | 1 | 24490747 |
| 2026-12-10T04:26:47Z | zenodo | `+Badkobeh` | 4 | 1492391, 4716148, 24681181, 24490747 |
| 2026-12-10T04:26:57Z | zenodo | `+"critical exponent" +"interval exchange"` | 2 | 24681181, 24490747 |
| 2026-12-10T04:27:10Z | zenodo | `+"critical exponent" +"complexity 4n+1"` | 2 | 24681181, 24490747 |

Our own deposits are excluded from classification: doi:10.5281/zenodo.24490747 (concept 24490746) and doi:10.5281/zenodo.24681181 (concept 24673278), both ours, were the only critical-exponent records returned (q01, q03, q04).

Relevant records read: q02 (`+Badkobeh`) also returned 1492391 (Crawford, Badkobeh and Lewis, 2018: music page-image search with minimal absent words) and 4716148 (DigiSpec case reports, 2022). Neither is about the word b5 or critical exponents. Irrelevant.

Result: CLEAN across the four logged Zenodo queries. Among the records returned by those four queries, none other than our own deposits states the critical exponent of the Badkobeh-Ochem word b5.
