# MathOverflow 414012: When Is a Grothendieck Construction a Presheaf Category?

Universe-polymorphic Lean 4 and Mathlib formalization resolving
[MathOverflow question 414012](https://mathoverflow.net/questions/414012)
(*"When is a Grothendieck construction a presheaf category?"*, posed by Mike Shulman on
January 17, 2022), giving exact necessary and sufficient characterizations for presheaf and
indexed Grothendieck constructions over presheaf categories (and arbitrary bases), a left-adjoint
counterexample refuting cocontinuity sufficiency, and five sharp independence witnesses,
accompanied by a self-contained 31-page AMS paper
([`paper/mathoverflow_414012.pdf`](paper/mathoverflow_414012.pdf)).

## Mathematical Summary

For a `u`-small category `C` and a diagram `D : (C^op => Type u) => Cat_u` (or a cloven indexed
category `F : (C^op => Type u)^op => CAT`), MathOverflow 414012 asks when the total category of
the Grothendieck construction is again equivalent to a `u`-small presheaf category `K^op => Type u`.
All proofs compile with zero `sorry` declarations and depend only on the standard Lean axioms
`propext`, `Classical.choice`, and `Quot.sound`:

1. **Tiny-generator recognition, Karoubi invariance, and collage equivalence (Theorem 1.1(1),
   Section 2).** A locally `u`-small category is a `u`-small presheaf category iff it is
   `u`-cocomplete and admits a `u`-small tiny generating family; `u`-tiny presheaves are precisely
   retracts of representables and admit a `u`-small essential skeleton; presheaf equivalence
   coincides with Karoubi equivalence; and the Carboni--Johnstone / Henry collage presheaf category
   `P(Coll(C, pi))` is fibred-equivalent to `PresheafGrothendieck (displayedFamilial pi)`.
2. **Structural properties and tiny-object classification (Theorem 1.1(2)--(3), Section 3).**
   `PresheafGrothendieck D` is `u`-cocomplete, sits in the canonical triple adjunction around its
   projection functor, is Karoubi-invariant under postcomposition with `karoubiCatFunctor`, and has
   its `u`-tiny objects classified via `D`-generic elements (`IsGenericElement`).
3. **Main five-way characterization, strict Weber criterion, and familial representability
   (Theorem 1.2 and Corollary 1.3, Section 4).** `mathoverflow_414012` and
   `mathoverflow_414012_idempotentComplete` establish the five-way equivalence linking
   presheafness of `PresheafGrothendieck D`, Karoubi `DisplayedFamilialPresentation`,
   `IsPraStreetFibration` (parametric-right-adjoint Street fibration), `IsStreetDiscreteFibration`
   with connected-limit preservation and `HasSmallGenericGenerator`, and fibred equivalence with a
   `u`-small collage presheaf category, plus the strict Weber criterion and discrete
   `IsFamiliallyRepresentable` characterization.
4. **Arbitrary bases, essential strict-initial bifibrations, and contravariant elements (Theorem
   1.4, Section 5).** Extension to arbitrary bases; for `IsEssentialStrictInitialBifibration F`
   over `P(C)`, `IndexedGrothendieck F` is a `u`-small presheaf category iff every representable
   fiber is, with strict initiality proved necessary via `retractiveIndexedCategory`, plus the
   exact characterization for discrete contravariant categories of elements.
5. **Direct collages, derivative decomposition, refutation of cocontinuity, and sharp
   independence (Theorems 1.5--1.7, Section 6).** One-way direct (`IsDirectOfHeight`) and finite
   collage criteria and direct derivative collage equivalence; presheafness of
   `elementExtension D_0` and refutation of the naive Yoneda--Grothendieck formula; refutation of
   cocontinuity sufficiency via the left-adjoint functor `cospanPi0Cat` on `WalkingCospan`
   presheaves (all representable fibers terminal); and five counterexamples
   (`codiscreteCatFunctor`, `homBipartiteCat`, `sym2DiscreteCat`, `finsetDiscreteCat`,
   `z2ActionGroupoidCat`) separating all hypotheses.

## Selected Public Definitions (`Mathoverflow414012.lean`)

| Declaration | Line | Role |
| --- | --- | --- |
| `Mathoverflow414012.IsPresheafCategory` | [`Mathoverflow414012.lean#L157`](Mathoverflow414012.lean#L157) | Predicate expressing equivalence to K^op => Type u for some u-small category K |
| `Mathoverflow414012.IsTiny` | [`Mathoverflow414012.lean#L162`](Mathoverflow414012.lean#L162) | u-tininess: the covariant hom-functor Hom(T, -) preserves all u-small colimits |
| `Mathoverflow414012.IsSmallTinyGenerator` | [`Mathoverflow414012.lean#L166`](Mathoverflow414012.lean#L166) | u-indexed conservative generating family of u-tiny objects |
| `Mathoverflow414012.PresheafGrothendieck` | [`Mathoverflow414012.lean#L603`](Mathoverflow414012.lean#L603) | Contravariant presheaf Grothendieck construction G(D) of D : B => Cat_u |
| `Mathoverflow414012.IsFibredEquivalence` | [`Mathoverflow414012.lean#L709`](Mathoverflow414012.lean#L709) | Equivalence of total categories compatible with base projections up to natural isomorphism |
| `Mathoverflow414012.Collage` | [`Mathoverflow414012.lean#L810`](Mathoverflow414012.lean#L810) | Carboni-Johnstone and Henry collage (cograph) Coll(C, pi) for pi : I => P(C) |
| `Mathoverflow414012.displayedFamilial` | [`Mathoverflow414012.lean#L872`](Mathoverflow414012.lean#L872) | Displayed-familial comma diagram Fam_pi(X) = (pi downarrow X) over P(C) |
| `Mathoverflow414012.karoubiCatFunctor` | [`Mathoverflow414012.lean#L906`](Mathoverflow414012.lean#L906) | Karoubi idempotent-completion endofunctor Kar : Cat_u => Cat_u |
| `Mathoverflow414012.IsGenericElement` | [`Mathoverflow414012.lean#L949`](Mathoverflow414012.lean#L949) | D-generic element predicate characterized by bijectivity of genericComparison |
| `Mathoverflow414012.DisplayedFamilialPresentation` | [`Mathoverflow414012.lean#L2309`](Mathoverflow414012.lean#L2309) | Coherent pseudonatural equivalence (pi downarrow X) ~ D(X) from a u-small diagram pi : I => B |
| `Mathoverflow414012.IsStreetDiscreteFibration` | [`Mathoverflow414012.lean#L2338`](Mathoverflow414012.lean#L2338) | Street (essential) discrete fibration condition on the induced terminal-slice projection |
| `Mathoverflow414012.IsPraStreetFibration` | [`Mathoverflow414012.lean#L2436`](Mathoverflow414012.lean#L2436) | Parametric-right-adjoint Street-fibration condition on D |
| `Mathoverflow414012.HasSmallGenericGenerator` | [`Mathoverflow414012.lean#L2444`](Mathoverflow414012.lean#L2444) | u-small generating family of D-generic elements |
| `Mathoverflow414012.IsStrictDiscreteFibration` | [`Mathoverflow414012.lean#L2451`](Mathoverflow414012.lean#L2451) | Strict unique-lifting discrete fibration condition |
| `Mathoverflow414012.IsStrictlyDisplayedFamilial` | [`Mathoverflow414012.lean#L2478`](Mathoverflow414012.lean#L2478) | Strict natural isomorphism D ~ Fam_pi for a u-small diagram pi |
| `Mathoverflow414012.IsFamiliallyRepresentable` | [`Mathoverflow414012.lean#L2502`](Mathoverflow414012.lean#L2502) | Familial representability of a set-valued functor G : B => Type u as a coproduct of representables |
| `Mathoverflow414012.ClovenIndexedCategory` | [`Mathoverflow414012.lean#L4602`](Mathoverflow414012.lean#L4602) | Coherent cloven indexed category F : B^op => CAT |
| `Mathoverflow414012.IndexedGrothendieck` | [`Mathoverflow414012.lean#L4629`](Mathoverflow414012.lean#L4629) | Contravariant indexed Grothendieck construction over B |
| `Mathoverflow414012.IsEssentialStrictInitialBifibration` | [`Mathoverflow414012.lean#L4742`](Mathoverflow414012.lean#L4742) | Cocomplete strict-initial fibers with cocontinuous reindexing right adjoints f_! -| f^* |
| `Mathoverflow414012.retractiveIndexedCategory` | [`Mathoverflow414012.lean#L5718`](Mathoverflow414012.lean#L5718) | Cloven indexed category of retractive objects proving sharpness of strict initiality |
| `Mathoverflow414012.IsDirectOfHeight` | [`Mathoverflow414012.lean#L6318`](Mathoverflow414012.lean#L6318) | Existence of a strict degree-raising direct grading of finite height |
| `Mathoverflow414012.elementExtension` | [`Mathoverflow414012.lean#L6932`](Mathoverflow414012.lean#L6932) | Category-of-elements extension ElExt(D_0) : P(C) => Cat_u |
| `Mathoverflow414012.cospanPi0Cat` | [`Mathoverflow414012.lean#L7334`](Mathoverflow414012.lean#L7334) | Left-adjoint connected-component functor on WalkingCospan presheaves refuting cocontinuity sufficiency |
| `Mathoverflow414012.sym2DiscreteCat` | [`Mathoverflow414012.lean#L7645`](Mathoverflow414012.lean#L7645) | Discrete unordered-pair functor X |-> Discrete(Sym2 X) failing connected-limit preservation |
| `Mathoverflow414012.z2ActionGroupoidCat` | [`Mathoverflow414012.lean#L7688`](Mathoverflow414012.lean#L7688) | Z_2-action groupoid functor X^2 // Z_2 separating groupoid fibers from strict discrete fibrations |

## Exported Theorems (`Mathoverflow414012.lean`)

| Declaration | Line | Paper | Summary |
| --- | --- | --- | --- |
| `Mathoverflow414012.isPresheafCategory_iff_cocomplete_and_tinyGenerator` | [`Mathoverflow414012.lean#L373`](Mathoverflow414012.lean#L373) | Theorem 1.1(1), Section 2.1 | Bunge recognition of u-small presheaf categories via u-cocompleteness and a u-small tiny generating family |
| `Mathoverflow414012.presheaf_isTiny_iff_retract_yoneda` | [`Mathoverflow414012.lean#L403`](Mathoverflow414012.lean#L403) | Theorem 1.1(1), Section 2.1 | Characterization of u-tiny objects in P(C) as exact retracts of representable Yoneda presheaves |
| `Mathoverflow414012.isPresheafCategory_tiny_small_skeleton` | [`Mathoverflow414012.lean#L494`](Mathoverflow414012.lean#L494) | Theorem 1.1(1), Section 2.2 | Every u-small presheaf category is idempotent-complete and its u-tiny objects admit a u-small essential skeleton |
| `Mathoverflow414012.presheaf_equivalence_iff_karoubi_equivalence` | [`Mathoverflow414012.lean#L570`](Mathoverflow414012.lean#L570) | Theorem 1.1(1), Section 2.2 | Morita criterion: two u-small categories have equivalent presheaf categories iff their Karoubi completions are equivalent |
| `Mathoverflow414012.collage_presheaf_fibredEquivalence` | [`Mathoverflow414012.lean#L1125`](Mathoverflow414012.lean#L1125) | Theorem 1.1(1), Section 2.3 | Carboni-Johnstone and Henry fibred equivalence between P(Coll(C, pi)) and PresheafGrothendieck (displayedFamilial pi) over P(C) |
| `Mathoverflow414012.presheafGrothendieck_cocomplete_and_tripleAdjunction` | [`Mathoverflow414012.lean#L1583`](Mathoverflow414012.lean#L1583) | Theorem 1.1(2), Section 3.1 | Small cocompleteness of PresheafGrothendieck D and the triple adjunction around its projection functor |
| `Mathoverflow414012.presheafGrothendieck_karoubi_fibredEquivalence` | [`Mathoverflow414012.lean#L1649`](Mathoverflow414012.lean#L1649) | Theorem 1.1(2), Section 3.1 | Fibred equivalence between Karoubi (PresheafGrothendieck D) and PresheafGrothendieck (D >>> karoubiCatFunctor) |
| `Mathoverflow414012.presheafGrothendieck_isTiny_classification` | [`Mathoverflow414012.lean#L2282`](Mathoverflow414012.lean#L2282) | Theorem 1.1(3), Section 3.2 | Exact classification of u-tiny objects in PresheafGrothendieck D via D-generic elements and tiny fiber presheaves |
| `Mathoverflow414012.mathoverflow_414012` | [`Mathoverflow414012.lean#L3664`](Mathoverflow414012.lean#L3664) | Theorem 1.2, Section 4.2 | Main five-way universe-polymorphic characterization of when PresheafGrothendieck D over P(C) is a u-small presheaf category |
| `Mathoverflow414012.mathoverflow_414012_idempotentComplete` | [`Mathoverflow414012.lean#L3867`](Mathoverflow414012.lean#L3867) | Theorem 1.2, Section 4.2 | Idempotent-complete specialization linking presheafness of G(D), displayed-familial presentation, p.r.a. Street fibration, connected-limit Street fibration with small generic generator, and collage equivalence |
| `Mathoverflow414012.strictly_displayedFamilial_iff_pra_and_strictDiscreteFibration` | [`Mathoverflow414012.lean#L4070`](Mathoverflow414012.lean#L4070) | Corollary 1.3(1), Section 4.3 | Strict Weber characterization: IsStrictlyDisplayedFamilial D iff terminalSliceFunctor D has a left adjoint and D is a strict discrete fibration |
| `Mathoverflow414012.discrete_presheafGrothendieck_iff_familiallyRepresentable` | [`Mathoverflow414012.lean#L4440`](Mathoverflow414012.lean#L4440) | Corollary 1.3(2), Section 4.3 | Discrete-fiber characterization: PresheafGrothendieck (G >>> discreteCatFunctor) is a u-small presheaf category iff IsFamiliallyRepresentable G |
| `Mathoverflow414012.presheafGrothendieck_arbitrary_base_iff` | [`Mathoverflow414012.lean#L4541`](Mathoverflow414012.lean#L4541) | Theorem 1.4(1), Section 5.1 | Characterization of presheafness of PresheafGrothendieck D over an arbitrary base category B |
| `Mathoverflow414012.essentialStrictInitialBifibration_isPresheafCategory_iff` | [`Mathoverflow414012.lean#L5455`](Mathoverflow414012.lean#L5455) | Theorem 1.4(2), Section 5.2 | Essential strict-initial bifibration theorem: IndexedGrothendieck F over P(C) is a u-small presheaf category iff every representable fiber is |
| `Mathoverflow414012.retractiveIndexedCategory_strictInitial_sharp` | [`Mathoverflow414012.lean#L5805`](Mathoverflow414012.lean#L5805) | Theorem 1.4(3), Section 5.3 | Retractive-over-category counterexample proving strict necessity of strict initial objects in the bifibration theorem |
| `Mathoverflow414012.discrete_contravariant_elements_isPresheafCategory_iff` | [`Mathoverflow414012.lean#L6179`](Mathoverflow414012.lean#L6179) | Theorem 1.4(4), Section 5.3 | Exact characterization of when the contravariant category of elements over P(C) is a u-small presheaf category |
| `Mathoverflow414012.collage_direct_and_finite_iff` | [`Mathoverflow414012.lean#L6697`](Mathoverflow414012.lean#L6697) | Theorem 1.5(1), Section 6.1 | Characterization of one-way direct and finite collage categories Coll(C, pi) for presheaf Grothendieck constructions |
| `Mathoverflow414012.direct_derivative_collage_equivalence` | [`Mathoverflow414012.lean#L6862`](Mathoverflow414012.lean#L6862) | Theorem 1.5(2), Section 6.1 | Exact direct-category slice decomposition equivalence for displayed-familial presheaf Grothendieck constructions |
| `Mathoverflow414012.elementExtension_presheaf_and_naive_conjecture_false` | [`Mathoverflow414012.lean#L7176`](Mathoverflow414012.lean#L7176) | Theorem 1.6(1), Section 6.2 | Every elementExtension D_0 yields a presheaf Grothendieck construction, while a bicontinuous discrete functor refutes the naive P(Grothendieck (yoneda >>> D)) formula |
| `Mathoverflow414012.cospanPi0Cat_preservesColimits_not_presheafCategory` | [`Mathoverflow414012.lean#L7368`](Mathoverflow414012.lean#L7368) | Theorem 1.6(2), Section 6.2 | Left-adjoint functor cospanPi0Cat on WalkingCospan presheaves preserving all small colimits with terminal representable fibers whose Grothendieck construction is not a presheaf category |
| `Mathoverflow414012.not_cocontinuous_implies_isPresheafCategory` | [`Mathoverflow414012.lean#L7538`](Mathoverflow414012.lean#L7538) | Theorem 1.6(2), Section 6.2 | Negative resolution of cocontinuity sufficiency: preserving all small colimits with presheaf representable fibers does not imply a presheaf Grothendieck construction |
| `Mathoverflow414012.sharp_independence_counterexamples` | [`Mathoverflow414012.lean#L8598`](Mathoverflow414012.lean#L8598) | Theorem 1.7, Section 6.3 | Five explicit counterexamples (codiscreteCatFunctor, homBipartiteCat, sym2DiscreteCat, finsetDiscreteCat, and z2ActionGroupoidCat) proving sharp independence of all hypotheses |

## Repository Layout

- `Mathoverflow414012.lean` -- standalone universe-polymorphic Lean 4 entry point (71 public
  definitions, structures, inductive types, and instances, and 22 exported theorems).
- `Challenge.lean`, `Solution.lean`, `comparator.json` -- standalone specification and official
  Lean `comparator` configuration (`enable_nanoda: true`) across all 22 exported theorems.
- `paper/mathoverflow_414012.tex`, `paper/mathoverflow_414012.pdf` -- self-contained 31-page AMS
  paper aligned 1-to-1 with all 93 public declarations of `Mathoverflow414012.lean`.
- `formalization.yaml` -- Palomar Registry (`v0.4`) metadata manifest
  (<https://submit.palomar-registry.org/>).
- `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `docbuild/` -- pinned
  `leanprover/lean4:v4.35.0-rc2` and Mathlib `v4.35.0-rc2` build and documentation configuration.
- `scripts/`, `test/`, `.github/` -- source hygiene, manifest validator, and CI workflows.

## Building and Verification

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
ruby test/validate_formalization_test.rb
```

To verify kernel-level conformance with [`comparator`](https://github.com/leanprover/comparator):

```bash
lake env comparator comparator.json
```

## Authors and License

Authored by Shubham Milind Phal and Gemini (Google DeepMind), and released under the Apache
License, Version 2.0 (`LICENSE`).
