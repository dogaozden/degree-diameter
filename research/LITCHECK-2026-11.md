# Literature check of every record cell, 1 November 2026

> **Status on 10 December 2026.** This is the report of the 1 November check, kept as it was written; the numbers
> below are as of that day. The current count is in the [README](../README.md#caveats-what-has-been-checked-against-the-literature)
> and on the [live tracker](https://dogaozden.com/live/degree-diameter/): **119 bipartite records hold** against the
> published literature (75 table cells and 44 beyond), out of 171 cells listed. Changes since this report:
> - **(15, 5) was won back** on 21 November: a route-chart lift gives **28,512**, above the 27,216 of [Y26].
> - **(3, 14) stays withdrawn:** 6,272 is published there [CP26].
> - **(19, 8) and (20, 8) stay contested.** Ours are now 92,599,320 and 131,610,120, still below the disputed ΩH_q
>   values; our note on ΩH_q is [papers/Ozden_OmegaH_D8_note.pdf](../papers/Ozden_OmegaH_D8_note.pdf).
> - (3, 9) 520 was checked when it was found (29 November) and holds.
> - **50 cells are not yet checked:** (6, 5), (10, 8) (compared with the table only) and 48 cells beyond the table that were
>   found after this check or missed by it. They are listed on the tracker and in `records/RECORDS.csv` but not counted.
> - The corrections suggested at the end of this report were applied to the README and the tracker on 5 December 2026.

**Question.** The lab counts a "record" when its graph is larger than the Combinatorics Wiki bipartite table. That
table is "as of January 2012" (last edited 18 February 2022). Has anything published since then, or anything else an
expert could point to, matched or beaten our graphs?

**Answer.** Of the **121** cells the live tracker counted on 1 Nov 2026 (10:30 PT; the website snapshot of 08:31
had 120, without (15, 11)):

- **117 hold.** Our graph is larger than every published bipartite graph we found for that cell: 73 of the 74
  table cells and 44 of the 47 cells beyond the table.
- **2 are lost.** Published bipartite graphs are larger than ours:
  - **(15, 5):** ours 20,736. **27,216** is published by D. Yugeswardeenoo on Zenodo, 24 Oct 2026 [Y26].
  - **(3, 14):** ours 5,706. **6,272** is in the Foster census of cubic edge-transitive graphs: CSS(6272,3) and
    CSS(6272,7) [CP26].
  We rebuilt both graphs and checked them independently (below).
- **2 are contested: (19, 8) and (20, 8).** No published graph beats ours. But J. Gómez's 1986 construction
  ΩH_q [G86], the source of the table's D = 8 entries, would claim 111,848,100 at q = 16 and 165,945,780 at q = 17,
  above our 86,317,296 and 122,739,120. The lab's own analysis (research/synthetic/SYNTHETIC.md §6, Lean-formalised)
  shows that ΩH_q as defined has diameter at least 9, so these are not valid lower bounds. An expert who takes [G86]
  at face value would still dispute these two cells until that note is published.

No published upper bound falls below any of our values.

## The two losses

### (15, 5): 27,216 [Y26]

D. Yugeswardeenoo, *Large graphs of given maximum degree and diameter (Degree-Diameter Problem): 32/34/37
constructions*, Zenodo, v1 24 Oct 2026 (doi:10.5281/zenodo.23624118), v2 26 Oct (10.5281/zenodo.23653049),
v3 27 Oct (10.5281/zenodo.23691325); concept DOI 10.5281/zenodo.23624117. The record is about general graphs, but
its (15, 4) entry is built as follows (quoted from the record description, all three versions):

> (15,4), 13,608. A polarity quotient of a bipartite route-chart lift. The group is G = SmallGroup(336,20) ≅ C7 ⋊
> (C3 × QD16). [...] **B is a 15-regular bipartite graph on 336 × 81 = 27,216 vertices with diameter 5.** The map
> ρ(h, x) = (c₀h, x), with c₀ an odd involution, is a fixed-point-free automorphism that exchanges the two sides.
> The quotient B/ρ has vertices {u, ρu} [...]. It has 13,608 vertices and diameter 4; 54 absolute vertices have
> degree 14 and the rest degree 15.

**Check.** B is the bipartite double cover of the published quotient (file `deg15_diam4_n13608.txt`), with one
extra edge (0,v)–(1,v) at each of the 54 degree-14 (absolute) vertices. We rebuilt B from that file and ran BFS
from every vertex (our own C checker, which shares no code with theirs): **27,216 vertices, 204,120 edges, maximum
degree 15, bipartite, diameter 5.** The claim holds, so (15, 5) is not a record. Ours is 20,736, the wiki's
20,496. (Version 1 went up on 24 Oct, 18:40 UTC. The lab's 20,736 was logged on 24 Oct, 12:15 PT, the same
day.)

### (3, 14): 6,272 [CP26]

M. Conder, P. Potočnik, *Edge-transitive cubic graphs: analysis, cataloguing and enumeration*, J. Algebra 685
(2026) 703–737, doi:10.1016/j.jalgebra.2025.07.035. Its census (all cubic edge-transitive graphs on up to 10,000
vertices) is published with a table that lists, for each graph, girth and diameter:
https://fostercensus.graphsym.net (TableCSS.html; graphs in CubicETsparse6.zip). Cubic semisymmetric graphs are
bipartite. The table gives CSS(6272,3) (girth 14) and CSS(6272,7) (girth 18) diameter 14.

**Check.** We decoded the published sparse6 file with networkx and ran BFS from every vertex: CSS(6272,3) has 6,272
vertices, 9,408 edges, is cubic and bipartite, and has diameter 14. The lab had noticed this itself:
research/squads/own-small/newcells/README.md names CSS(6272,7) at diameter 14. (3, 14) was still added as a record
on 1 Nov (commit 8967011).

The same census also bounds the other cubic cells beyond the table. Ours still win, some narrowly:
(3,11) 1,344 vs 1,200 (CAT(1200,1)); (3,12) 2,368 vs 2,304 (CSS(2304,2)); **(3,13) 3,400 vs 3,360 (CAT(3360,4),
diameter 13, checked)**. The cubic vertex-transitive census [PSV13] (all 111,360 graphs, up to 1,280 vertices)
gives at most 234 (D ≤ 8), 768 (D ≤ 10) and 1,250 (D ≤ 11, CVT(1250,153)), all below ours.

## The contested pair (19, 8) and (20, 8)

The table's D = 8 values for Δ = 10..16 are the orders 5(α+1)·|H(q)| of Gómez's ΩH_q (α = ⌊(q+3)/2⌋, degree q+3)
[G86; lab reading in SYNTHETIC.md §6.1]. Extended to q = 16 and q = 17, the same formula gives 111,848,100 at
Δ = 19 and 165,945,780 at Δ = 20, both above ours. The construction is defined for every prime power q, but no paper
states these two numbers. The lab proves (SYNTHETIC.md Theorem 6.2, formalised in Lean; Theorem 6.3 for the other
reading of the figures) that ΩH_q as defined has diameter ≥ 9. We checked the core argument of Theorem 6.2 and it
is sound: a new element meets copies of a single element of the hexagon, so a passage between copies costs two
steps and does not move the projection. The doubt therefore falls on [G86], not on our graphs. Every other published
value at these cells is far below ours. Even the wiki's (16, 8) = 36,201,060, itself an ΩH_q value, is below.
**Recommendation:** do not count these two as records until the ΩH note is public. Then cite it next to them.

## Close calls (ours ahead by less than 1%)

(19,3) 624 vs 622 [AL22, q = 17]; (16,3) 396 vs 394; (15,3) 376 vs 374; (13,3) 276 vs 274; (11,3) 192 vs 190;
(5,7) 3,120 vs 3,110; (10,7) 225,152 vs 224,694; (9,7) 118,238 vs 117,648; (13,7) 1,064,472 vs 1,062,936;
(7,7) 23,598 vs 23,436; (11,8) 2,258,520 vs 2,246,940; (19,5) 52,428 vs 52,360. The (19,5) comparison value comes
from the copies-of-W(q) construction that reproduces the table's D = 5 cells, not from a published number. These
are all real wins. They are also the cells where any newly found paper would most likely matter.

## Published values that are new since 2012 but below ours

- **(16, 5) 31,460**: the bipartite compatibility (halved-flag) graph C(2,3) of Cames van Batenburg–Korsky
  [CK26]. Its exact parameters (order 2[5]_q!/(q+1)², degree (q+1)², diameter 5) are stated in Isham–Lakhotia–
  Monroe–Petrini [ILMP26, Prop. 6.8, Thm 6.11]. It beats the wiki's 27,300 but not our 33,792. Two sweeps rebuilt it
  independently: 16-regular, bipartite, diameter 5. C(2,2) gives (9, 5) 2,170, below the table.
- **(11,3) 190, (13,3) 274, (15,3) 374**: Feria-Purón–Miller–Pineda-Villavicencio [FMP13] and Araujo-Pardo–López
  [AL22]. These are already in the wiki: the 2021 edit raised (13,3) and (15,3) from 270 and 370. Our +2 graphs beat
  them. The same family gives 622 at (19, 3).
- **Vetrík 2018** [V18]: bipartite Cayley graphs with BC(d,4) ≥ 3d³/8, BC(d,5) ≥ d⁴/8 and BC(d,6) ≥ 25d⁵/512 for
  d ≡ 0 (mod 4). These are far below the table in every cell.
- **Upper bounds:** N^b ≤ M^b − 6 for 5 ≤ D ≤ 187, D ≠ 6 ([FP12], [FP15]), and the defect-2 non-existence results.
  All are above ours. Every one of our values is also below the wiki's upper-bound table (unchanged since 2012).

## Not counted (general graphs, mixed graphs, other problems)

A record for general graphs does not bound N^b. We read and set aside: Comellas's table (arXiv:2406.18994; EJGTA
13 (2025) 211–215; Mendeley Data v11, Jan 2026); Mizuno arXiv:2606.15860; Rajiv's six Zenodo preprints (Jul–Sep
2026: 21180071, 22073603, 22907863, 22928337, 23052995, 23056128, 23057003); de Messieres (Zenodo 23221239,
23510655, 23511264); Yugeswardeenoo's three deposits (23691325, 23749115, 23837962), apart from B above;
Özdemir (23685374); GitHub repos rmizuno42/ddp, f4t4nt/degree-diameter-graphs, infinityscroll/degree-diameter-n46.
These general-graph records are the likeliest place for a bipartite graph to hide, so we also tested every graph
in the three Yugeswardeenoo deposits. That is 33 adjacency lists (by 2-colouring) and 23 Cayley/lift
specifications (by checking for a homomorphism to Z₂ that is odd on every generator). None is bipartite. Also set
aside: biregular bipartite graphs ([ADFL21]; arXiv:2404.04680), bipartite mixed graphs (arXiv:2403.18943),
maximal planar bipartite graphs (EJC 23 (2016) P1.60), and edge-count versions of the problem.

## How the check was done

1. **The baseline.** We fetched the live wiki page and all four of its revisions (17 Jan 2012, 3 Jan 2019,
   30 Mar 2021, 18 Feb 2022) and parsed every cell with its colour code (holder). The lab's "table" values equal the
   live wiki in all 112 cells. The only changes since 2012 are (13,3) 270 → 274 and (15,3) 370 → 374 (2021,
   Araujo-Pardo–López). The README used to call these values "the 2013 survey table (DS14v2)", but DS14v2 has
   270 and 370. The lab compares against the newer, stronger values, which is right; the README now says so.
2. **Literature sweeps** (seven Claude agents working in parallel; their raw reports are not published):
   - **arXiv:** 28 query variants, 343 records (296 since 2012), 39 full texts.
   - **Journals:** Crossref/OpenAlex/web, across Discrete Math, EJC (incl. DS14), AJC, AMC, ADAM, JGT, DAM, Graphs
     Combin, EJC (European), Networks, JIN, DMGT, Ars Combin, J. Algebraic Combin, MDPI and Indonesian journals.
   - **Forward citations** (Semantic Scholar, OpenAlex) of 11 key papers: Delorme 1985 JGT, FMP13, AL22, DS14,
     Loz–Pineda-Villavicencio 2010, Pineda-Villavicencio 2011, both Delorme–Jørgensen–Miller–Pineda-Villavicencio
     2009 papers, FP12, Bond–Delorme, Delorme–Gómez 2002.
   - **Authors:** Exoo, Jajcay, Loz, Pineda-Villavicencio, Pérez-Rosés, Feria-Purón, Miller (and students), Širáň,
     Vetrík, Abas, Araujo-Pardo, Balbuena, N. López, Dalfó, Fiol, Tuite, Erskine, J. Gómez, Comellas, Conder,
     Potočnik, Bevan, Lewis, Dougherty, Faber, Jørgensen, Bermond, Mačaj, Verret. Exoo's and Loz's pages were read
     through the Wayback Machine; 13 of Loz's bipartite graphs were recomputed.
   - **Theses:** Feria-Purón (Newcastle PhD 2015, posted 2025: its only bipartite lower bound is (11,3) 190; its
     upper bounds are above ours) and Pérez-Rosés (Newcastle PhD 2012, Table 5.1, all 74 cells: nothing above ours).
   - **2023–2026, machine-assisted work and preprints:** arXiv, GitHub, and a Zenodo search over title and
     description. Zenodo is where the 2026 wave of AI-assisted degree–diameter preprints sits.
3. **Graph censuses.** These hold explicit bipartite graphs that nobody tabulated as degree–diameter records:
   - the Foster census [CP26], 4,858 graphs, using the published diameter column, with our own BFS on the decisive
     graphs;
   - the cubic vertex-transitive census [PSV13], all 111,360 graphs, with the diameter computed;
   - Potočnik's tetravalent censuses, with the diameter computed. Arc-transitive graphs up to 640 vertices (4,820
     graphs): largest bipartite of diameter ≤ 5 is 110, of diameter ≤ 7 is 630 (AT4val[630,18]). 2-arc-transitive
     graphs up to 2,000 vertices (165 graphs): 110 at D ≤ 5, 440 at D ≤ 7. Semisymmetric graphs (2,956): 128 at
     D ≤ 5, 506 at D ≤ 7. All are below ours at (4,5) 162 and (4,7) 864.
   - The pentavalent arc-transitive census (95 graphs, AT5): 202 at D ≤ 5, 486 at D ≤ 7, below (5,5) and (5,7).
   - Not covered: the Potočnik–Wilson census of tetravalent edge-transitive graphs (only its summary table is
     online; the graph files are gone), and House of Graphs. Both stop far below every Δ ≥ 4 value of ours except
     possibly (4,5) 162 and (4,7) 864.
4. **Beyond-table cells.** No table covers them, so we computed what the published constructions give there:
   - generalized-polygon Moore graphs;
   - the Araujo-Pardo–López family;
   - the D = 4 duplication pattern;
   - the odd-copies-of-W(q) (D = 5) and odd-copies-of-H(q) (D = 7) constructions that reproduce the table;
   - C(k,q);
   - Gómez's ΩH_q;
   - monotonicity: a graph with smaller Δ or D also counts for the cell.
   Script: `research/litcheck-2026-11/families.py`. For D = 11–14 the only published comparison values are
   monotonicity from D = 10 and, for Δ = 3, the censuses. General compound-graph families (Gómez–Fiol, Delorme)
   were not evaluated cell by cell at D ≥ 11, where our margins over the D = 10 values are large.

**Gaps (could not read):**
- Delorme–Gómez–Quisquater, "On large bipartite graphs" (cited as "submitted" by the wiki; apparently never
  published).
- Gómez's 1986 thesis (read only through the lab's notes).
- Loz's 2009 PhD thesis (ResearchSpace 401).
- Erskine's thesis (Cloudflare).
- Araujo-Pardo's 2025–26 book chapter on biregular graphs (paywalled).
- Google Scholar (blocked).

Springer, Elsevier and Wiley full texts were often unavailable to the agents; abstracts and arXiv versions were used
instead.

## What this report recommended (applied 5 December 2026)

- Count as records only the cells that hold against the literature; show contested and not-yet-checked cells
  separately, with their sources.
- Withdraw (3, 14) and, at the time, (15, 5) (since won back, see the status note at the top).
- Mark (19, 8) and (20, 8) contested until the ΩH_q note is public.
- Replace the placeholder "Table value (DS14v2 2013); holder not yet checked" on beyond-table cells with the best
  published value from the table below.
- Attribute the (13, 3) and (15, 3) table values 274 and 374 to the 2021 Araujo-Pardo–López edit, not to DS14v2.

## References

- [W] E. Loz, H. Pérez-Rosés, G. Pineda-Villavicencio, "The Degree Diameter Problem for Bipartite Graphs",
  Combinatorics Wiki, revision 649 (18 Feb 2022); revision history 296/297/524/649.
- [MS13] M. Miller, J. Širáň, Moore graphs and beyond: a survey of the degree/diameter problem, Electron. J.
  Combin. DS14v2 (2013), doi:10.37236/35.
- [FMP13] R. Feria-Purón, M. Miller, G. Pineda-Villavicencio, On large bipartite graphs of diameter 3, Discrete
  Math. 313(4) (2013) 381–390, doi:10.1016/j.disc.2012.11.013, arXiv:1203.3588.
- [FP12] R. Feria-Purón, G. Pineda-Villavicencio, On bipartite graphs of defect at most 4, Discrete Appl. Math.
  160(1–2) (2012) 140–154, doi:10.1016/j.dam.2011.09.002.
- [FP15] R. Feria-Purón, Large interconnection networks with given degree and diameter, PhD thesis, Univ.
  Newcastle (2015; deposited 2025), openresearch.newcastle.edu.au item 28960712.
- [AL22] G. Araujo-Pardo, N. López, On new record graphs close to bipartite Moore graphs, Graphs Combin. 38(4)
  (2022) 110, doi:10.1007/s00373-022-02500-3, arXiv:2005.02427.
- [ADFL21] G. Araujo-Pardo, C. Dalfó, M. A. Fiol, N. López, Bipartite biregular Moore graphs, arXiv:2103.11443
  (Discrete Math. 2021).
- [V18] T. Vetrík, On bipartite Cayley graphs of small diameter, Math. Reports 20(70) no. 2 (2018).
- [CK26] W. Cames van Batenburg, S. Korsky, Asymptotically attaining the Moore bound, arXiv:2608.03965 (Aug 2026).
- [ILMP26] K. Isham, K. Lakhotia, L. Monroe, F. Petrini, Kronecker products, polarity quotients and large graph
  constructions, arXiv:2608.27253v2 (22 Oct 2026).
- [Y26] D. Yugeswardeenoo, Large graphs of given maximum degree and diameter (Degree-Diameter Problem), Zenodo,
  doi:10.5281/zenodo.23624118 (v1, 24 Oct 2026), 10.5281/zenodo.23653049 (v2), 10.5281/zenodo.23691325 (v3).
- [CP26] M. Conder, P. Potočnik, Edge-transitive cubic graphs: analysis, cataloguing and enumeration, J. Algebra
  685 (2026) 703–737, doi:10.1016/j.jalgebra.2025.07.035; data at fostercensus.graphsym.net.
- [PSV13] P. Potočnik, P. Spiga, G. Verret, Cubic vertex-transitive graphs on up to 1280 vertices, J. Symbolic
  Comput. 50 (2013) 465–477, doi:10.1016/j.jsc.2012.09.002.
- [G86] J. Gómez Martí, Diámetro y vulnerabilidad en redes de interconexión, PhD thesis, UPC (1986), §2.9.3.
- [DGQ] C. Delorme, J. Gómez, J.-J. Quisquater, On large bipartite graphs, cited by [W] as submitted; not found.

## All 121 cells

"Best published value" is the largest bipartite graph we found published for that cell: in the wiki table, a paper
or preprint, a census, or a published construction evaluated at that cell. A graph with smaller Δ or smaller D also
counts for the cell.

| (Δ, D) | wiki table | best published value found (source) | ours | margin | status |
|---|---:|---|---:|---:|---|
| (11, 3) | 190 | 190 (wiki table, Feria-Purón–Miller–Pineda-Villavicencio [FMP13]; Araujo-Pardo–López [AL22]) | 192 | +1.05% | holds |
| (13, 3) | 274 | 274 (wiki table, Araujo-Pardo–López [AL22]) | 276 | +0.73% | holds |
| (15, 3) | 374 | 374 (wiki table, Araujo-Pardo–López [AL22]) | 376 | +0.53% | holds |
| (16, 3) | 394 | 394 (wiki table, Delorme–Farhi) | 396 | +0.51% | holds |
| (19, 3) | — | 622 (Araujo-Pardo–López family 2(q²+q+5), q = 17 [AL22]) | 624 | +0.32% | holds |
| (7, 4) | 346 | 346 (wiki table, Delorme–Farhi) | 359 | +3.76% | holds |
| (11, 4) | 1,734 | 1,734 (wiki table, Delorme–Farhi) | 1,782 | +2.77% | holds |
| (13, 4) | 3,064 | 3,064 (wiki table, Delorme–Farhi) | 3,146 | +2.68% | holds |
| (15, 4) | 4,946 | 4,946 (wiki table, Delorme–Farhi) | 5,070 | +2.51% | holds |
| (16, 4) | 5,134 | 5,134 (wiki table, Delorme–Farhi) | 5,440 | +5.96% | holds |
| (19, 4) | — | 10,750 (Delorme–Farhi-type duplication of W(17), extrapolated from the table's (7,4)–(15,4) values) | 10,982 | +2.16% | holds |
| (4, 5) | 160 | 160 (wiki table, Hafner; Loz) | 162 | +1.25% | holds |
| (5, 5) | 336 | 336 (wiki table, Loz) | 360 | +7.14% | holds |
| (7, 5) | 1,134 | 1,134 (wiki table, Loz) | 1,312 | +15.70% | holds |
| (8, 5) | 1,710 | 1,710 (wiki table, Loz) | 2,048 | +19.77% | holds |
| (9, 5) | 2,496 | 2,496 (wiki table, Loz) | 3,036 | +21.63% | holds |
| (10, 5) | 4,000 | 4,000 (wiki table, Delorme–Gómez–Quisquater) | 4,800 | +20.00% | holds |
| (11, 5) | 5,850 | 5,850 (wiki table, Delorme–Gómez–Quisquater) | 7,020 | +20.00% | holds |
| (12, 5) | 8,200 | 8,200 (wiki table, Delorme–Gómez–Quisquater) | 9,840 | +20.00% | holds |
| (13, 5) | 11,480 | 11,480 (wiki table, Delorme–Gómez–Quisquater) | 11,700 | +1.92% | holds |
| (14, 5) | 14,760 | 14,760 (wiki table, Delorme–Gómez–Quisquater) | 17,568 | +19.02% | holds |
| (15, 5) | 20,496 | 27,216 (bipartite route-chart lift B over SmallGroup(336,20) [Y26]) | 20,736 | -23.81% | **LOST** |
| (16, 5) | 27,300 | 31,460 (C(2,3) halved-flag compatibility graph [CK26, ILMP26]) | 33,792 | +7.41% | holds |
| (17, 5) | — | 33,320 (7 copies of W(13), the [DGQ]-type level construction behind the table's (10..15,5) cells (as reconstructed in SYNTHETIC.md §5)) | 35,618 | +6.90% | holds |
| (18, 5) | — | 42,840 (9 copies of W(13), the [DGQ]-type level construction behind the table's (10..15,5) cells (as reconstructed in SYNTHETIC.md §5)) | 47,600 | +11.11% | holds |
| (19, 5) | — | 52,360 (11 copies of W(13), the [DGQ]-type level construction behind the table's (10..15,5) cells (as reconstructed in SYNTHETIC.md §5)) | 52,428 | +0.13% | holds |
| (20, 5) | — | 61,880 (13 copies of W(13), the [DGQ]-type level construction behind the table's (10..15,5) cells (as reconstructed in SYNTHETIC.md §5)) | 75,000 | +21.20% | holds |
| (7, 6) | 8,992 | 8,992 (wiki table, Delorme–Farhi) | 9,592 | +6.67% | holds |
| (11, 6) | 142,464 | 142,464 (wiki table, Delorme–Farhi) | 148,944 | +4.55% | holds |
| (13, 6) | 374,452 | 374,452 (wiki table, Delorme–Farhi) | 388,972 | +3.88% | holds |
| (15, 6) | 842,048 | 842,048 (wiki table, Delorme–Farhi) | 870,440 | +3.37% | holds |
| (16, 6) | 884,062 | 884,062 (wiki table, Delorme–Farhi) | 940,846 | +6.42% | holds |
| (4, 7) | 840 | 840 (wiki table, Hafner; Loz) | 864 | +2.86% | holds |
| (5, 7) | 3,110 | 3,110 (wiki table, Loz) | 3,120 | +0.32% | holds |
| (6, 7) | 8,310 | 8,310 (wiki table, Delorme–Gómez–Quisquater) | 8,880 | +6.86% | holds |
| (7, 7) | 23,436 | 23,436 (wiki table, Delorme–Gómez–Quisquater) | 23,598 | +0.69% | holds |
| (8, 7) | 40,586 | 40,586 (wiki table, Delorme–Gómez–Quisquater) | 43,344 | +6.80% | holds |
| (9, 7) | 117,648 | 117,648 (wiki table, Delorme–Gómez–Quisquater) | 118,238 | +0.50% | holds |
| (10, 7) | 224,694 | 224,694 (wiki table, Delorme–Gómez–Quisquater) | 225,152 | +0.20% | holds |
| (11, 7) | 398,580 | 398,580 (wiki table, Delorme–Gómez–Quisquater) | 413,180 | +3.66% | holds |
| (12, 7) | 664,300 | 664,300 (wiki table, Delorme–Gómez–Quisquater) | 693,500 | +4.40% | holds |
| (13, 7) | 1,062,936 | 1,062,936 (wiki table, Delorme–Gómez–Quisquater) | 1,064,472 | +0.14% | holds |
| (14, 7) | 1,771,560 | 1,771,560 (wiki table, Delorme–Gómez–Quisquater) | 1,802,642 | +1.75% | holds |
| (15, 7) | 2,480,184 | 2,480,184 (wiki table, Delorme–Gómez–Quisquater) | 2,512,488 | +1.30% | holds |
| (16, 7) | 4,022,340 | 4,022,340 (wiki table, Delorme–Gómez–Quisquater) | 4,081,410 | +1.47% | holds |
| (17, 7) | — | 5,631,276 (7 copies of H(13), the [DGQ] construction behind the table's D = 7 cells) | 5,693,959 | +1.11% | holds |
| (3, 8) | 256 | 256 (wiki table, Delorme–Gómez–Quisquater) | 288 | +12.50% | holds |
| (5, 8) | 9,234 | 9,234 (wiki table, Loz) | 9,760 | +5.70% | holds |
| (6, 8) | 29,790 | 29,790 (wiki table, Loz) | 31,680 | +6.34% | holds |
| (7, 8) | 80,940 | 80,940 (wiki table, Loz) | 95,760 | +18.31% | holds |
| (8, 8) | 201,480 | 201,480 (wiki table, Loz) | 239,904 | +19.07% | holds |
| (9, 8) | 449,480 | 449,480 (wiki table, Loz) | 546,720 | +21.63% | holds |
| (11, 8) | 2,246,940 | 2,246,940 (wiki table, Delorme–Gómez–Quisquater) | 2,258,520 | +0.52% | holds |
| (13, 8) | 5,314,680 | 5,314,680 (wiki table, Delorme–Gómez–Quisquater) | 6,999,552 | +31.70% | holds |
| (15, 8) | 14,172,480 | 14,172,480 (wiki table, Delorme–Gómez–Quisquater) | 18,666,480 | +31.71% | holds |
| (17, 8) | — | 36,201,060 (wiki cell (16,8) (a graph with smaller Δ or D also counts)) | 41,373,072 | +14.29% | holds |
| (18, 8) | — | 36,201,060 (wiki cell (16,8) (a graph with smaller Δ or D also counts)) | 57,637,680 | +59.22% | holds |
| (19, 8) | — | 111,848,100 (Gómez ΩH₁₆ (claimed diameter 8 [G86]; diameter ≥ 9 as defined, lab SYNTHETIC.md §6); best valid published value: 36,201,060 (wiki cell (16,8) (monotonicity))) | 86,317,296 | -22.83% | **contested** |
| (20, 8) | — | 165,945,780 (Gómez ΩH₁₇ (claimed diameter 8 [G86]; diameter ≥ 9 as defined, lab SYNTHETIC.md §6); best valid published value: 36,201,060 (wiki cell (16,8) (monotonicity))) | 122,739,120 | -26.04% | **contested** |
| (5, 9) | 27,936 | 27,936 (wiki table, Loz) | 29,756 | +6.51% | holds |
| (6, 9) | 117,360 | 117,360 (wiki table, Loz) | 127,296 | +8.47% | holds |
| (7, 9) | 400,160 | 400,160 (wiki table, Loz) | 462,840 | +15.66% | holds |
| (8, 9) | 1,091,232 | 1,091,232 (wiki table, Loz) | 1,341,600 | +22.94% | holds |
| (9, 9) | 2,961,536 | 2,961,536 (wiki table, Loz) | 3,499,776 | +18.17% | holds |
| (10, 9) | 7,057,400 | 7,057,400 (wiki table, Loz) | 8,418,120 | +19.28% | holds |
| (11, 9) | 15,200,448 | 15,200,448 (wiki table, Loz) | 17,323,152 | +13.96% | holds |
| (12, 9) | 30,001,152 | 30,001,152 (wiki table, Loz) | 35,445,648 | +18.15% | holds |
| (13, 9) | 50,990,610 | 50,990,610 (wiki table, Loz) | 67,742,688 | +32.85% | holds |
| (14, 9) | 95,087,738 | 95,087,738 (wiki table, Loz) | 120,043,728 | +26.25% | holds |
| (15, 9) | 168,016,334 | 168,016,334 (wiki table, Loz) | 208,483,200 | +24.09% | holds |
| (16, 9) | 288,939,118 | 288,939,118 (wiki table, Loz) | 348,207,600 | +20.51% | holds |
| (17, 9) | — | 288,939,118 (wiki cell (16,9) (a graph with smaller Δ or D also counts)) | 501,707,400 | +73.64% | holds |
| (18, 9) | — | 288,939,118 (wiki cell (16,9) (a graph with smaller Δ or D also counts)) | 790,626,816 | +173.63% | holds |
| (19, 9) | — | 288,939,118 (wiki cell (16,9) (a graph with smaller Δ or D also counts)) | 1,218,394,320 | +321.68% | holds |
| (20, 9) | — | 288,939,118 (wiki cell (16,9) (a graph with smaller Δ or D also counts)) | 1,823,175,864 | +530.99% | holds |
| (3, 10) | 800 | 800 (wiki table, Delorme–Gómez–Quisquater) | 810 | +1.25% | holds |
| (4, 10) | 11,748 | 11,748 (wiki table, Loz) | 12,416 | +5.69% | holds |
| (5, 10) | 90,068 | 90,068 (wiki table, Loz) | 95,472 | +6.00% | holds |
| (6, 10) | 452,032 | 452,032 (wiki table, Loz) | 524,160 | +15.96% | holds |
| (7, 10) | 1,987,380 | 1,987,380 (wiki table, Loz) | 2,298,240 | +15.64% | holds |
| (8, 10) | 6,927,210 | 6,927,210 (wiki table, Loz) | 8,043,840 | +16.12% | holds |
| (9, 10) | 20,017,260 | 20,017,260 (wiki table, Loz) | 24,099,600 | +20.39% | holds |
| (10, 10) | 50,331,156 | 50,331,156 (wiki table, Loz) | 64,294,560 | +27.74% | holds |
| (11, 10) | 130,592,354 | 130,592,354 (wiki table, Loz) | 157,835,304 | +20.86% | holds |
| (12, 10) | 300,383,050 | 300,383,050 (wiki table, Loz) | 332,797,296 | +10.79% | holds |
| (13, 10) | 617,330,936 | 617,330,936 (wiki table, Loz) | 683,943,456 | +10.79% | holds |
| (14, 10) | 1,213,477,190 | 1,213,477,190 (wiki table, Loz) | 1,350,537,864 | +11.29% | holds |
| (15, 10) | 2,300,326,510 | 2,300,326,510 (wiki table, Loz) | 2,566,531,440 | +11.57% | holds |
| (16, 10) | 4,119,507,330 | 4,119,507,330 (wiki table, Loz) | 4,708,566,360 | +14.30% | holds |
| (17, 10) | — | 4,119,507,330 (wiki cell (16,10) (a graph with smaller Δ or D also counts)) | 7,022,052,336 | +70.46% | holds |
| (18, 10) | — | 4,119,507,330 (wiki cell (16,10) (a graph with smaller Δ or D also counts)) | 11,787,972,672 | +186.15% | holds |
| (19, 10) | — | 4,119,507,330 (wiki cell (16,10) (a graph with smaller Δ or D also counts)) | 19,233,722,496 | +366.89% | holds |
| (20, 10) | — | 4,119,507,330 (wiki cell (16,10) (a graph with smaller Δ or D also counts)) | 30,518,778,360 | +640.84% | holds |
| (3, 11) | — | 1,250 (CVT(1250,153), cubic VT census [PSV13]) | 1,344 | +7.52% | holds |
| (4, 11) | — | 11,748 (wiki cell (4,10) (a graph with smaller Δ or D also counts)) | 30,334 | +158.21% | holds |
| (5, 11) | — | 90,068 (wiki cell (5,10) (a graph with smaller Δ or D also counts)) | 311,426 | +245.77% | holds |
| (6, 11) | — | 452,032 (wiki cell (6,10) (a graph with smaller Δ or D also counts)) | 2,122,518 | +369.55% | holds |
| (7, 11) | — | 1,987,380 (wiki cell (7,10) (a graph with smaller Δ or D also counts)) | 11,012,976 | +454.15% | holds |
| (8, 11) | — | 6,927,210 (wiki cell (8,10) (a graph with smaller Δ or D also counts)) | 45,329,808 | +554.37% | holds |
| (9, 11) | — | 20,017,260 (wiki cell (9,10) (a graph with smaller Δ or D also counts)) | 155,250,816 | +675.58% | holds |
| (10, 11) | — | 50,331,156 (wiki cell (10,10) (a graph with smaller Δ or D also counts)) | 460,691,568 | +815.32% | holds |
| (11, 11) | — | 130,592,354 (wiki cell (11,10) (a graph with smaller Δ or D also counts)) | 1,241,299,248 | +850.51% | holds |
| (12, 11) | — | 300,383,050 (wiki cell (12,10) (a graph with smaller Δ or D also counts)) | 2,976,066,240 | +890.76% | holds |
| (13, 11) | — | 617,330,936 (wiki cell (13,10) (a graph with smaller Δ or D also counts)) | 6,781,213,392 | +998.47% | holds |
| (14, 11) | — | 1,213,477,190 (wiki cell (14,10) (a graph with smaller Δ or D also counts)) | 14,381,398,080 | +1085.14% | holds |
| (15, 11) | — | 2,300,326,510 (wiki cell (15,10) (a graph with smaller Δ or D also counts)) | 28,655,908,512 | +1145.73% | holds |
| (3, 12) | — | 2,304 (CSS(2304,2), Foster census [CP26]) | 2,368 | +2.78% | holds |
| (4, 12) | — | 11,748 (wiki cell (4,10) (a graph with smaller Δ or D also counts)) | 74,066 | +530.46% | holds |
| (5, 12) | — | 90,068 (wiki cell (5,10) (a graph with smaller Δ or D also counts)) | 1,058,342 | +1075.05% | holds |
| (6, 12) | — | 452,032 (wiki cell (6,10) (a graph with smaller Δ or D also counts)) | 9,366,240 | +1972.03% | holds |
| (7, 12) | — | 1,987,380 (wiki cell (7,10) (a graph with smaller Δ or D also counts)) | 59,838,504 | +2910.92% | holds |
| (8, 12) | — | 6,927,210 (wiki cell (8,10) (a graph with smaller Δ or D also counts)) | 284,095,056 | +4001.15% | holds |
| (9, 12) | — | 20,017,260 (wiki cell (9,10) (a graph with smaller Δ or D also counts)) | 1,105,785,120 | +5424.16% | holds |
| (10, 12) | — | 50,331,156 (wiki cell (10,10) (a graph with smaller Δ or D also counts)) | 3,712,424,352 | +7276.00% | holds |
| (11, 12) | — | 130,592,354 (wiki cell (11,10) (a graph with smaller Δ or D also counts)) | 11,189,148,096 | +8468.00% | holds |
| (12, 12) | — | 300,383,050 (wiki cell (12,10) (a graph with smaller Δ or D also counts)) | 19,980,294,768 | +6551.61% | holds |
| (13, 12) | — | 617,330,936 (wiki cell (13,10) (a graph with smaller Δ or D also counts)) | 19,993,487,976 | +3138.70% | holds |
| (3, 13) | — | 3,360 (CAT(3360,4), Foster census [CP26]) | 3,400 | +1.19% | holds |
| (4, 13) | — | 11,748 (wiki cell (4,10) (a graph with smaller Δ or D also counts)) | 192,382 | +1537.57% | holds |
| (3, 14) | — | 6,272 (CSS(6272,3) and CSS(6272,7), Foster census [CP26]) | 5,706 | -9.02% | **LOST** |
| (4, 14) | — | 11,748 (wiki cell (4,10) (a graph with smaller Δ or D also counts)) | 497,042 | +4130.86% | holds |
