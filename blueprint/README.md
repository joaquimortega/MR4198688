# Blueprint: A converse to the Schwarz lemma for planar harmonic maps (MR4198688)

Source: `literature/2021JMAA.pdf` (authoritative). The TeX (arXiv 2011.10967v2) has the same text and the same formulas, misprints included (compared word by word, and the displays by eye); only the front matter differs.

| Document | Lean modules (`SchwarzConverse/`) | Part of the paper |
|---|---|---|
| `A_torus_duality.md` | `Defs`, `Basic`, `Torus`, `Fejer`, `Vanishing`, `Duality`, `Linear` | Section 1 (notation), Section 2 up to (7), (23) |
| `B_lemmas.md` | `Binomial`, `Flip` | Lemmas 4, 5, 6, (8)–(10), (19) |
| `C_fractions.md` | `FirstFraction`, `SecondFraction` | Lemmas 7, 8, (12)–(17), (20), the remark on `F` |
| `D_main.md` | `Main`, `TestFunction`, `Sharpness` | Theorem 3, (21), (22), (25), the end of Section 3 |
| `E_harmonic.md` | `HarmonicExtension`, `Harmonic` | Theorems 1 and 2, (1), (2), the remark on `Arg` |

```
Defs → Basic → Torus → Fejer, Vanishing → Duality → Linear → Flip
       Torus → Binomial → FirstFraction
Defs → SecondFraction
Flip, FirstFraction, SecondFraction → Main → Sharpness
Duality → TestFunction → Sharpness
Basic → HarmonicExtension → Harmonic
Main → Harmonic
```

Quoted results that are proved here: Theorem 1 (Kovalev–Yang), the inequality of Kovalev and Yang for `‖φ_y‖₁`, the integral of the beta function in Lemma 6, `‖z₁+z₂‖_{(H^q)*} = 2/‖z₁+z₂‖_{H^q}` (Brevig).
No result of the literature is a hypothesis.

Not formalized:
* the question at the end (open in the paper): it is the definition `QuestionAt q`; the cases `q = 1, 2` are proved;
* that the supremum (5) is attained for `p = 1` and an arbitrary polynomial `φ` (the paper only uses linear `φ`, which is proved);
* the theorem of Marzo and Seip (24) and its failure on `𝕋²`, which the paper recalls and does not use;
* the remark that `H¹(𝕋²)` is not reflexive (p. 4), which is not used;
* the constant `5/(3+2√6)` that follows from the weaker theorem of Kovalev and Yang.

Guides: `GUIDE_impl.md`, `GUIDE_review.md`, `GUIDE_quality.md`. Quality pass: `QUALITY_PASS.md`. The statements are those of the tag `scaffold-reviewed`.
