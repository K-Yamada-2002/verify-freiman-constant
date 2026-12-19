# Markov interior data format (V2)

This guide describes the files in [certificates/](certificates/README.md).
It follows the current [prepare.py](prepare.py); the final section compares V1.

| File | Contents | Produced by |
|---|---|---|
| `NAME.dat` | Numeric bounds, endpoint IDs, and candidate transitions | `prepare.py` |
| `NAME.meta.json` | Generator settings and labels for the numeric IDs | `prepare.py` |
| `NAME.alive.bin` | Which candidate rows are adopted | Ordinary search or refined grid with five added rows |
| `roots.json` | Concrete starting words and bands for the interval proof | Separate certificate |

`NAME` is `original`, `table` or `endpoint`. Generating the first two files does not establish
table closure or an interval inclusion. The V2 `kernel.cpp` currently reads
all numeric sections, checks record shapes and ID ranges, reads the adoption
array, and verifies every adopted row against the same fixed family. It
certifies closure by uniform overlap of child intervals. Search is separate from replay of the saved adoption arrays.

## 1. Numbers and IDs

The `.dat` file is ASCII text: a format tag followed by space-separated integers,
with one record per line. It contains no comments or blank separator lines.
All IDs start at zero.

In C++, [interval.hpp](interval.hpp) owns arithmetic, rounding, and overflow
checks. `Interval::from_numerators(lo,hi)` imports the numeric bounds described
below. `lower_numerator()` and `upper_numerator()` export outward bounds;
mathematical code uses the interval operators and `is_nonnegative()`.
The denominator is part of the file interface, independent of the internal
arithmetic implementation.

The default common denominator is:

```text
D = 2^48 = 281474976710656
```

`prepare.py --bits 56` selects `D=2^56=72057594037927936` and header tag
`FREIMAN_DYADIC_GRAPH_V2_D56`. Compile the kernel with
`-DMARKOV_INTERIOR_DYADIC_BITS=56` to read it. An unflagged build uses 48 bits;
each build rejects the other tag. All records have the same layout, and every
bound numerator uses the selected denominator. The numeric examples below use
the default 48 bits. Metadata omits `dyadic_bits` at 48 bits and records 56
otherwise; `verify.py` uses that value for regeneration and compilation.

A bound record `lo hi` means the closed interval `[lo/D, hi/D]`.
For a single exact number `x`, the generator writes
`floor(D*x) ceil(D*x)`. For a range, it rounds its lower end down and upper
end up. Thus the two integers may enclose one number or an entire range:

```text
281474976710656 281474976710656   represents exactly 1
187649984473770 187649984473771   encloses the single number 2/3
```

These explanatory annotations do not appear in the actual file.
Counts, IDs, exponents, flags, and constant tags are ordinary integers: do not
divide them by `D`. In a transition, only the two scale fields are divided by `D`.

## 2. Whole-file layout

The header is

```text
FREIMAN_DYADIC_GRAPH_V2 S E L H T P
```

| Field | Meaning |
|---|---|
| `S` | Number of one-sided states; the same state list serves left and right |
| `E` | Number of transition candidates, including the empty word at ID 0; words may repeat for different destinations |
| `L`, `H` | First and last derivative-ratio bin labels, both inclusive; exponents for the ordinary grid |
| `T` | Number of relative interval types, including any added row bands |
| `P` | Number of candidate pairs of extension words |

Let `B = H-L+1`. Read the remaining records in this exact order:

| Section | Number of lines | Fields on each line |
|---|---:|---|
| Relative intervals | `T` | `relative_lower relative_upper` |
| Extension pairs | `P` | `left_extension_id right_extension_id flag` |
| Ratio cuts | `B+1` | `cut_lower cut_upper` |
| State blocks | `S` blocks | Described in section 4 |

The header and record counts locate every section. There are no section markers
or explicit state IDs in `.dat`. Word labels and the ratio-grid base are in
`.meta.json`.

The saved headers are:

```text
original.dat: FREIMAN_DYADIC_GRAPH_V2 22 40 -155 154 32 141
table.dat:    FREIMAN_DYADIC_GRAPH_V2 26 40 -140 140 32 141
endpoint.dat: FREIMAN_DYADIC_GRAPH_V2_D56 32 452 -155 160 34 360
```

For `table.dat`, lines 2–33 are relative intervals, 34–174 are extension
pairs, and 175–456 are ratio cuts. State 0 starts on line 457.

## 3. Small example: the sections before the states

Generate a small example at a fresh output prefix:

```sh
sage -python -B prepare.py --output /tmp/markov-format-demo \
  --grid 4 --length 1 --lower-tail-depth 0 --base 3/2 --low -1 --high 0
```

It uses the default forbidden words `31313` and `13131`. Its extension list is
`['', '1', '2', '3']`. Here are its first 14 lines, without omissions:

```text
FREIMAN_DYADIC_GRAPH_V2 26 4 -1 0 4 6
0 281474976710656
0 140737488355328
70368744177664 211106232532992
140737488355328 281474976710656
0 1 0
0 2 0
0 3 0
1 0 0
2 0 0
3 0 0
187649984473770 187649984473771
281474976710656 281474976710656
422212465065984 422212465065984
```

### Relative intervals: lines 2–5

Type 0 is `[0,1]`. Type `i+1` is `[i/T,(i+2)/T]`, for `i=0,...,T-2`.
With `T=4`, these are:

| Type ID | Relative interval |
|---:|---|
| 0 | `[0,1]` |
| 1 | `[0,1/2]` |
| 2 | `[1/4,3/4]` |
| 3 | `[1/2,1]` |

For a parent interval `[A,B]`, a relative interval `[alpha,beta]` selects
`[A+alpha*(B-A), A+beta*(B-A)]`. For example, type 2 selects `[12,16]`
inside `[10,18]`. Here `A,B` are endpoints, unrelated to the bin count above.

### Extension pairs: lines 6–11

`0 1 0` means append the empty word on the left and `1` on the right.
`2 0 0` means append `2` on the left and nothing on the right.
All six pairs in this example append exactly one digit in total.

The final field controls eligibility:

| Flag | Condition |
|---:|---|
| 0 | Both one-sided extensions must be legal |
| 1 | Both must be legal and both transitions must have `tail_flag=1` |

For the ordinary candidates, `--length` bounds the **sum** of the two appended
lengths. Additional pairs can come from `--macro` or `--lower-tail-depth`.
The latter pairs use words of equal positive length, with flag 1 unless that
pair is already unrestricted. These are candidate lists, not an enumeration
of all possible extensions. No pair appends the empty word on both sides.

### Ratio cuts: lines 12–14

The parameter being divided into bins is

```text
S_ratio = |F_b'(xi_b)| / |F_a'(xi_a)|.
```

Here `F_w` is the continued-fraction map defined below, and `xi_w` is the tail
giving the lower endpoint for word `w`. `S_ratio` is not the state count `S`.
On the ordinary grid, bin exponent `k` denotes `[base^k, base^(k+1)]`;
boundaries are included. Added row cuts use the explicit boundary list below.

The example has two bins, exponents `-1` and `0`, and three cuts:
`2/3`, `1`, `3/2`. Each line encloses **one cut**, rather than storing both
ends of a bin. There are always `H-L+2` cut records.

## 4. One state block

For each state, in state-ID order, read:

```text
width_lower width_upper
parity r_lower r_upper anchor_id M
M endpoint records, each: endpoint_lower endpoint_upper
E transition records, each: -1 OR seven integers
```

`M` is this state's endpoint count. The block has exactly `2+M+E` lines,
even when some transitions are illegal. The next line is the next state's
width record. For example, state 0 in the saved `table.dat` has `M=54`
and `E=40`, so its block has `96` lines.

### The mathematical coordinates

For `w=d1...dn`, let `F_w(t)=[0;d1,...,dn+t]`, equivalently the composition
of the maps `t -> 1/(digit+t)`. The empty word gives the identity map.
With the usual convergents,

```text
F_w(t) = (p_n + p_(n-1)*t) / (q_n + q_(n-1)*t)
r = q_(n-1)/q_n = [0; reversed(w)].
```

For example, `F_12(t)=(2+t)/(3+t)`.
Let `xi` and `omega` be the tails whose images under `F_w` give the lower
and upper endpoints of the parent interval, and `z_ref` the state's derivative
reference (by default `xi`). The first record encloses
the **normalized width**

```text
(F_w(omega)-F_w(xi)) / |F_w'(z_ref)|
    = (-1)^parity * (omega-xi) * (1+r*z_ref)^2 / ((1+r*xi)*(1+r*omega))
```

over the whole state's allowed `r` interval. It is not the width of one
particular concrete prefix interval.

The second record stores `parity=len(w)%2`, the `r` enclosure, the endpoint
ID of `z_ref`, and the endpoint count. To obtain the default exact `r` range,
retain the last `max(memory, matched_prefix_length)` digits of its representative
and apply the reversed retained word's map to `z in [1/4,4/5]`.
For retained suffix `12`, this gives
`r=(1+z)/(3+2*z) in [5/14,9/23]`. Concrete starting words are checked
against this range separately; a representative labels the state.

The Python generation functions also accept explicit state parameters. For example:

```python
state_data = compute_state_data(key, '33', extensions, ('31313',),
                                r_bounds=('3/10', '31/100'),
                                anchor=periodic_tail_value('', '3'))
```

This uses a closed rational `r` interval and the derivative at `[0;overline(3)]`.
Point intervals are allowed; both `r` and the reference must lie in `[0,1]`.
The cylinder endpoints stay the same. `normalized_width_bounds` checks both
ends and any interior extremum; checking only the ends is insufficient for
a general reference. `derivative_scale_bounds` accepts `parent_anchor` and
`child_anchor` to handle changes of reference along a transition.

`write_state_data(..., state_options={key: {'r_bounds': (lo, hi), 'anchor': z}})`
applies these choices by state key, including the destination's reference and
`r` range in transition calculations. A transition whose whole `r` image does
not fit its destination writes `-1`. These are generation-function
arguments for overriding ordinary states in memory. To save and regenerate
explicit state definitions, use the named JSON states below.

### Named additional states

`prepare.py --states FILE` reads the file's `states` object. See the complete
[example](doc/examples/states.json), which registers two states for the same word:

```json
{
  "states": {
    "periodic": {"word": "33", "r": ["13/43", "19/62"],
                 "anchor": {"preperiod": "", "period": "3"}},
    "lower": {"word": "33", "r": ["13/43", "19/62"], "anchor": null}
  }
}
```

Ordinary IDs stay in their previous order. Named states follow in JSON order:
with the 22 ordinary `31313` states, `periodic` gets ID 22 and `lower` gets ID 23.
Their suffix keys agree, but their derivative references differ. Identical
definitions with different names also get separate IDs.

Each state must specify a legal `word` in digits 1–4 with a suffix key present
in the ordinary table, two exact rational `r` endpoints, and an `anchor`.
The `r` endpoints are strings or integers; floating-point numbers are rejected.
Point intervals are allowed. `anchor` is null for the lower tail, a rational
string such as `"1/2"`, or a periodic continued fraction as above. Its
`preperiod` may be empty; `period` is nonempty; both use digits 1–4.
The `r` interval and the reference must lie in `[0,1]`. Duplicate JSON keys,
unknown state fields, illegal words, and invalid numerical ranges are errors.

`read_states` returns an ID-ordered list of `State` records, with `id`, `name`,
`key`, `word`, exact `r_bounds`, exact `anchor`, and its JSON `anchor_record`.
Ordinary states have `name=None`. Pass this list as `states=` to
`write_state_data` and `write_metadata`; the header uses the list's full length.

`expand_transition_candidates` keeps the original word IDs and pairs first.
For these IDs, the empty extension stays in the same state; a nonempty extension
enters the ordinary suffix state. It then appends candidates selecting other
registered destinations. A destination is eligible only if its suffix key
(including parity and forbidden-prefix match) agrees and its `r` interval
contains the **whole** image under the appended word. Appending digit `d`
sends `[lo,hi]` to `[1/(d+hi),1/(d+lo)]`. A mere intersection is insufficient.

For example, if `'33'` has original ID 12, additional IDs can append the same
`'33'` and select state 22 (`periodic`) or 23 (`lower`). These have the same
physical child endpoints, but their derivative scales use different references.
An empty-word candidate can also change reference when the destination's `r`
interval contains the parent's interval. Each original pair expands into all
combinations of its two words' variants, retaining its branch flag. No new
word pairs, and no empty/empty pairs, are introduced.

Each state block has `E` transition rows, including the extra candidates.
A fixed-destination candidate writes `-1` for a parent with a different resulting
key, an illegal append, or an `r` image outside that destination. Without named
states, generated input and metadata stay byte-for-byte unchanged.

The optional `rows` section also supplies ratio cuts, relative bands, and explicit
successor choices, as below. Loading a research fixture does not establish its
closure or the Freiman ray.

### Additional row intervals

`prepare.py --states FILE` also reads each row's `states`, `ratio`, and `band`.
Each entry in `rows` has this form; see [doc/examples/rows.json](doc/examples/rows.json)
for a complete file including the named state definitions:

```json
{"states": ["periodic", "lower"],
 "ratio": ["3/4", "5/4"], "band": ["21/128", "23/128"]}
```

Both names must be registered states. Endpoints are exact rational strings or
integers, never JSON floats. Require a positive ratio interval inside the base
grid's outer cuts, and `0 <= band[0] < band[1] <= 1`. Band endpoints must be
exact multiples of `1/D` at the selected precision; they are written without rounding. Optional
`successors` are read as described below.

Insert each ratio endpoint into the sorted, deduplicated cut list. For seed
`base=3/2`, `low=-1`, `high=0`, cuts `[2/3,1,3/2]` become
`[2/3,3/4,1,5/4,3/2]`. Keep the first bin label `L=-1`; with four bins the
last label is `H=2`. Refined labels are consecutive indices starting at `L`,
not exponents: label 1 now denotes `[1,5/4]`. The interval verifier uses the
explicit `ratio_cuts` rather than powers of `base` for these tables.

Keep existing type IDs, then append each distinct row band in first-appearance
order. With `grid=4`, `[21/128,23/128]` gets type ID 4, so `T=5`. The `.dat`
layout is unchanged: it contains `H-L+2` cut records and `T` relative intervals.
Metadata saves the exact row intervals and the seed exponents for regeneration.
This creates numeric input and metadata only; adoption-array transfer and
adoption of the named rows are separate steps.

### Explicit successor choices

Each row can add a `successors` list; see
[doc/examples/successors.json](doc/examples/successors.json):

```json
"successors": [
  {"append": ["31", "321"]},
  {"append": ["33", "33"], "states": ["periodic", "lower"]}
]
```

Each `append` contains two digit strings in 1–3. Either may be empty, but
not both: a step must extend at least one side. Optional `states` contains
two registered names, nulls, or `{"ordinary": true}` objects.
Omission/null selects the usual destination:
the current state for an empty word, otherwise the ordinary resulting suffix
state. A name selects that exact state, including its `r` range and reference.

Use `{"ordinary": true}` to select the ordinary resulting suffix state even
when no digit is appended. For example:

```json
{"append": ["1", ""], "states": [null, {"ordinary": true}]}
```

The left side appends `1` and takes its usual destination. The right side
keeps its prefix word but enters the ordinary state with the same key,
using that state's `r` range and reference. The whole parent's `r` interval
must fit. With a periodic parent this can change the derivative reference;
the physical cylinder endpoints stay unchanged. The resolved ordinary ID
is stored in `extension_targets`, and any matching candidate ID is reused.
The object form does not reserve a state name: the string `"ordinary"` can
still name an explicitly registered state. See the complete
[example](doc/examples/ordinary_successor.json).

`read_successors` checks the record structure and retains the digit strings
and optional names. After automatic candidate expansion, `register_successors`
checks each append against the source state named by its row: no forbidden word,
the correct destination key, and the whole `r` image inside the destination.
An invalid explicit choice raises an error rather than silently omitting it.

Reuse IDs by `(appended word, target ID or null)`; append missing candidates in
first-appearance order. For example, starting with four default candidates
`['','1','2','3']`, `31/321` adds IDs 4 and 5, then writes pair `4 5 0`.
Existing automatic candidate and pair IDs remain in place. Both automatic
destination expansion and explicit successor registration use
`make_candidate_register`: it reuses `(word,target)` IDs and appends missing
candidates to both label lists. Explicit pairs use flag 0 regardless of their
lengths or the minimizing tail. If flag 1 already
exists for the same two IDs, keep it and add flag 0; repeated flag-0 pairs
are written only once.

Without `--local-successors`, the candidate pairs are shared. The kernel can try them at any parent where
both transition records are usable. Each state writes one record per candidate,
using the selected child's reference for the scale and writing `-1` when the
candidate cannot be used there. Metadata retains successor choices inside
`additional_rows`, so regeneration requires no original JSON file. Registration
does not adopt the source rows or prove their coverage.

The saved Freiman table uses `--local-successors`. In this mode no automatic
destination variants are added. The first 40 slots describe the empty word
and the words of length 1–3. Slot 0 supplies the parent endpoints in all
states. The other 39 slots are available only to ordinary states. Explicit
successors use separate slots keyed by source ID, word and target. A slot
writes `-1` outside its source, so each of the five named pairs can use
only its own extension list. The input has 141 ordinary and 219 named pairs.
The same state pair may have only one list in this mode.

### Endpoint records

These are tails in the **parent's coordinate**. For extension `u`, find the
two extremal tails `eta0,eta1` after `w+u` and store the values
`F_u(eta0),F_u(eta1)`. Applying `F_w` then gives the child's actual lower
and upper endpoints. They are not the full values `F_(w+u)(eta)`.

Visit legal extensions in ID order, lower endpoint first, assigning each
distinct exact tail its first-appearance ID. Equal endpoints share an ID
before rounding. Each ID is the zero-based position in this state's endpoint
list; it is local to this state. Conversely, equal rounded bounds alone do
not establish that two exact endpoints are equal.

The empty extension first contributes IDs 0 and 1; the default anchor is ID 0.
An explicit reference reuses an equal exact value's ID or is added after the
interval endpoints. This additional record represents a reference point and
does not add an endpoint to any cylinder interval.
For odd parity the raw tail values appear in reverse numerical order,
because `F_w` reverses order. Endpoint 0 still means the lower **image**.

### Transition records

An illegal extension writes only `-1`. A legal extension writes:

```text
child_id tail_flag constant_tag scale_lower scale_upper endpoint0 endpoint1
```

| Field | Meaning |
|---|---|
| `child_id` | State ID after appending this extension |
| `tail_flag` | 1 if the nonempty extension has length at most `lower_tail_depth` and matches the minimizing continuation through its next-to-last digit; otherwise 0 |
| `constant_tag` | Positive ID for an exactly constant derivative scale; 0 if the scale depends on `r` |
| `scale_lower`, `scale_upper` | Enclosure of the child/parent derivative ratio at their respective references, over the parent's whole `r` interval |
| `endpoint0`, `endpoint1` | IDs in the parent's endpoint list for the child's lower and upper images |

For a minimizing continuation beginning `31312...`, extension `312` passes
the tail test: its first two digits are `31`; its last digit may differ.
The flag does not say that the whole extension follows the minimizing tail.
For a one-digit extension this matching condition is vacuous; the depth and
legality conditions still apply. Empty extensions always have flag 0.

Constant tags are shared across **all** states in this file. Equal positive
tags mean exactly equal scales, even if their dyadic bounds are not a single
point. Tag 0 carries no equality information. The empty extension has scale
1 and tag 1. This allows exact cancellation when updating the two-sided ratio:
`S_ratio_child = S_ratio_parent * scale_right / scale_left`.
Equal positive tags on the two sides preserve the ratio exactly.

### Complete small state block

Lines 15–26 of the small example are the entire state-0 block:

```text
124905066861958 126493390753360
0 100526777396662 110142382191127 0 6
74290155475950 74290155475951
222525627220369 222525627220370
157198546780128 157198546780129
100866487089948 100866487089949
124330156573740 124330156573741
86238011931456 86238011931457
0 0 1 281474976710656 281474976710656 0 1
11 0 0 71969748764786 73068384612800 2 1
4 0 0 33841015631187 34016662693599 3 4
12 0 2 19607523429388 19607523429389 0 5
```

State 0 has key `[0,0,[1,2]]` and representative `12` in this example.
The block's first line encloses the normalized width (about `0.444`–`0.449`).
The second line says even parity, `r in [5/14,9/23]` rounded outward,
anchor ID 0, and six endpoints. The next six lines define IDs 0–5.

The final four lines correspond to `''`, `1`, `2`, `3`, respectively:

| Extension | Child ID | Tail flag | Constant tag | Endpoint IDs |
|---|---:|---:|---:|---|
| `''` | 0 | 0 | 1 | `(0,1)` |
| `1` | 11 | 0 | 0 | `(2,1)` |
| `2` | 4 | 0 | 0 | `(3,4)` |
| `3` | 12 | 0 | 2 | `(0,5)` |

For example, extension `1` reuses the parent's upper endpoint, ID 1.
Its derivative scale lies approximately between `0.255688` and `0.259591`.
All tail flags here are zero because `--lower-tail-depth 0` was used.
Do not copy these flags into the full saved table, whose depth is 10.

## 5. Metadata: `NAME.meta.json`

This file records the settings needed to regenerate `.dat` and the labels
needed to interpret its IDs. Words are digit arrays, including `[]` for the
empty word. Exact rational values are strings, not JSON decimal numbers.

| Field | Meaning |
|---|---|
| `format` | `"FREIMAN_DYADIC_GRAPH_V2"` at 48 bits, or `"FREIMAN_DYADIC_GRAPH_V2_D56"` at 56 bits |
| `dyadic_bits` | Optional precision: absent means 48; value 56 selects denominator `2^56` and the D56 format tag |
| `language` | Comma-separated forbidden words |
| `forbidden` | The same words as digit arrays |
| `memory` | Number of trailing digits in a state key |
| `length` | Maximum total appended length for ordinary pairs |
| `lower_tail_depth` | Maximum length of the extra minimizing-tail branch candidates |
| `macro` | Boolean; adds pairs of rotations of `131213` when true; only supported for `31313` |
| `grid` | Subdivision count for the original relative intervals; added bands increase `T` |
| `base` | Exact ratio-grid base, e.g. `"51/50"` |
| `low`, `high` | Inclusive bin labels `L,H`; exponents when no cuts are inserted |
| `base_exponents` | With additional rows: original CLI exponent range `[low,high]`, before inserting cuts |
| `ratio_cuts` | With additional rows: exact sorted boundaries; bin label `k` uses entries `k-L` and `k-L+1` |
| `keys` | State keys `[matched_prefix_length, parity, suffix_digits]`, in state-ID order |
| `prototypes` | Representative words, in the same state-ID order |
| `extensions` | Appended words, in candidate-ID order; repeated words can select different destinations |
| `extension_sources` | Present in local mode. Each slot has a named source ID or null for the default slots. |
| `extension_targets` | With named states: one entry per candidate; null selects the original default, an integer fixes the destination state ID |
| `pairs` | The same triples as the `.dat` pair section, in the same order |
| `bands` | Exact relative endpoint pairs, in type-ID order |
| `radicand` | Quadratic-field radicand: 5 for `313`, 462 for `31313`, 41667 for `31313,13131` |
| `prehistory_interval` | `['1/4','4/5']`, the `z` range used to bound `r` |
| `named_state_ids` | Optional map from each added state's name to its independent ID |
| `additional_states` | Optional exact JSON state definitions, sufficient to recreate `--states` input |
| `additional_rows` | Optional named state pairs with exact ratio/band intervals and successor choices, sufficient for regeneration |

`matched_prefix_length` is the length of the longest suffix matching a
**proper prefix** of a forbidden word. Thus `3131` in the default language
has key `[4,0,[3,1]]`: retaining two digits in the key does not limit the
forbidden-word check to two digits. Ordinary states are sorted by their keys.
Extension IDs instead follow registration order; consult `extensions` rather
than assuming all words are ordered lexicographically.
With named states, `keys` and `prototypes` cover every ID, including repeated
suffix keys. A suffix key alone selects the ordinary state; use
`named_state_ids` to distinguish the added definitions. Exact extra `r` bounds
and reference definitions are in `additional_states`. The verification driver
recreates the state JSON from this metadata instead of requiring its original path.

For the small example, these selected entries are:

```json
{
  "format": "FREIMAN_DYADIC_GRAPH_V2",
  "language": "31313,13131",
  "lower_tail_depth": 0,
  "macro": false,
  "base": "3/2",
  "extensions": [[], [1], [2], [3]],
  "bands": [["0", "1"], ["0", "1/2"], ["1/4", "3/4"], ["1/2", "1"]]
}
```

`keys[0]=[0,0,[1,2]]` and `prototypes[0]=[1,2]` in that example.
`length` does not bound every extension: branch candidates and macros may
be longer. A listed extension can still be illegal for a particular state.
`verify.py` regenerates both files, compares `.dat` byte for byte, and
requires exact equality of the decoded metadata objects.

## 6. Adoption array: `NAME.alive.bin`

This is raw binary, with **one byte per row**, not one bit and not text.
Each byte must be 0 (excluded) or 1 (adopted). A row is the tuple

```text
(left_state_id, right_state_id, ratio_bin_label, relative_type_id).
```

The type ID varies fastest, then the bin, right state, and left state.
For state count `S`, bin count `B`, type count `T`, and first bin label `L`:

```python
state_pair_id = left_state_id * S + right_state_id
offset = ((state_pair_id * B + (bin_label - L)) * T + type_id)
adopted = alive[offset] == 1
```

| Family | `S` | `B` | `T` | Bytes (`S*S*B*T`) | Adopted bytes |
|---|---:|---:|---:|---:|---:|
| `original` | 22 | 310 | 32 | 4,801,280 | 3,437,696 |
| `table` | 26 | 281 | 32 | 6,078,592 | 4,247,932 |
| `endpoint` | 32 | 316 | 34 | 11,001,856 | 3,503,563 |

For original words `a='322'`, `b='431'`, the state IDs are 8 and 17,
so `state_pair_id=193`. At bin `-20`, type 3 has byte offset
`((193*310+135)*32+3)=1918883`. Its saved byte is 1.

The array stores membership only, with no chosen successor list per row.
Closure checking must reconstruct covers from `.dat` and adopted destinations.
In search mode, the V2 kernel writes an array in this same layout to
`OUTPUT.json.alive.bin`, where `OUTPUT.json` is the requested report path.

`kernel.cpp: active_children` returns one entry per eligible extension pair and
child type. It computes the child ratio enclosure as
`S_parent * right_scale / left_scale`, rounds outward, and requires adoption
throughout the resulting bin range. Equal positive constant tags cancel
exactly and retain the parent bin. Images not certified inside the grid are
discarded. Each entry stores both extension IDs, both child state IDs, the
inclusive first/last bin labels, and the type ID. This function keeps each
type separate.
For parent `(8,17,-20,3)` in `original`, one returned entry is
`(0,1,8,0,-44,-43,3)`: append nothing on the left and `1` on the right, reach
states `(8,0)`, and use type 3, adopted at both bins `-44` and `-43`.

`merge_child_bands(children, data.bands)` then groups the entries by extension
pair and joins overlapping or touching relative intervals. For example,
types 3 `[2/32,4/32]` and 4 `[3/32,5/32]` become `[2/32,5/32]`.
A positive gap, even `1/2^48`, remains a gap. Different extension pairs stay
separate. Each returned `ChildInterval` stores only the two extension IDs and
the joined relative bounds over `2^48`; adoption has already been checked.
These bounds are still relative to the child's full interval.

For endpoint comparisons, `Endpoint{u,v,position}` means the point at fraction
`t=position/2^48` of the full child interval for extensions `(u,v)`.
The parent is represented by `(u,v)=(0,0)`. For example, `{0,0,D/4}` is the
parent's quarter point and `{0,0,0}` its left end.
`endpoint_difference(first,second,row,data)` encloses
`(E_first-E_second)/|F_a'(xi_a)|` over the whole parent parameter box:
the normalized left-side difference plus `S` times the normalized right-side
difference. One-sided comparisons use
`(-1)^parity*(x-y)*(1+r*xi)^2/((1+r*x)*(1+r*y))`.
Equal endpoint IDs cancel exactly before evaluation; an ID compared with
itself gives exactly `[0,0]`, even if its stored bounds differ by one unit.
`endpoint_geq` returns true when the resulting lower bound is nonnegative.
A false result does not certify the reverse order. `check_cell` uses these
comparisons to connect overlapping child intervals. A connected component
must reach both target endpoints, uniformly over the parent parameter box.
Shared parent knots provide additional certified intersections. If needed,
every disconnected child pair is checked directly, without vertex truncation.
All adopted types in the same state pair/bin are checked together.

`scan_rows` is the shared one-round traversal: it reads an unchanged adoption
array and returns checked counts and failed byte offsets. For example, failed
offsets `[0,3]` tell search to change `[1,1,1,1]` to `[0,1,1,0]` after the scan.
`verify_rows` calls it once with stop-on-failure enabled; `search_rows` collects
all failures and repeats after deleting them.

In fixed-family mode, the report's `closed_family_found` becomes true only
after every adopted row passes. `checked_rows` must then equal `adopted_rows`.
An uncovered row gives exit code 1 and its four fields in `failed_row`.
Malformed input or an I/O error gives exit code 2. No adopted byte is changed
during verification.

Omitting the adoption-array argument selects deletion search, starting with
every candidate adopted. Each round builds its index from the current family,
checks all remaining rows, and applies deletions together after the scan.
For example, if a child is deleted in round 1, a parent using it is reconsidered
with that child absent in round 2. The endpoint and coverage tests are the same
as in verification mode. A failed test means coverage was not certified, not
that coverage is mathematically impossible.

Search reports add `round_counts`: the initial number of rows followed by
the number after each complete round. For example, `[9,4,1,1]` records three
rounds and a nonempty stable family. `adopted_rows` is the final count;
`checked_rows` and `checked_cells` count all checks across all rounds.
`failed_row` is reserved for fixed-family failures and is null in search mode.

| Search `status` | `closed_family_found` | Exit code |
|---|---|---:|
| `passed`: nonempty, no deletions in the last round | true | 0 |
| `empty`: all candidates deleted | false | 1 |
| `round_limit`: stopped at `--round-limit N` before certifying closure | false | 3 |

Without `--round-limit`, search runs until stability or an empty family.
Every complete round either deletes a row or establishes stability, so the
finite search terminates. All three outcomes save the final adoption array;
an array from an interrupted search is not certified unless separately replayed.
Search neither generates `roots.json` nor checks the final interval claims.

## 7. Starting intervals: `roots.json`

This separate certificate has schema `markov_interior_roots_v2` and two
families, each with a `language` and a `rows` list. For example, one original
row is:

```json
{
  "a": "322",
  "b": "431",
  "center": 4,
  "band": ["1/16", "7/8"],
  "state_pair_id": 193,
  "bin": -20,
  "types": [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]
}
```

`a,b` are prefixes read **outward from the center**. Fixed prefixes may
contain 4; the generated continuations use 1,2,3. `state_pair_id` identifies
their combined state, while `bin` is a label starting at `L`, not a zero-based
bin ID. It is an exponent on ordinary grids; refined grids use `ratio_cuts`.
`types` lists the adopted relative intervals used to cover the requested `band`.
For this row, types 3–27 cover `[1/16,7/8]` exactly.

`state_pair_id` can also select named states. With 24 one-sided states,
551 selects `(22,23)`. Both prefixes may be `'3333'` and have the same suffix
key, while state 22 uses a periodic reference and state 23 uses the lower tail.
The verifier decodes the selected IDs and checks each prefix's key against
that exact state. It then checks `r=q_previous/q` against the state's exact
interval from `additional_states` (ordinary states use their default suffix box).

The bin check evaluates `S=|F_b'(xi_b)|/|F_a'(xi_a)|` at those selected
references, using rational or periodic `anchor` records; null selects the
lower tail. Equal prefixes can give `S != 1` when the references differ.
Changing references does not change the physical prefix hulls or `row_interval`.
The adoption byte must belong to the selected pair, bin, and type; adoption
of another state with the same key is insufficient. Metadata definitions are
bound to the numeric table by `verify.py`'s regeneration check.

If the prefix hulls are `[a_min,a_max]` and `[b_min,b_max]`, put
`A=center+a_min+b_min` and `B=center+a_max+b_max`.
The band's real interval is `[A+alpha*(B-A), A+beta*(B-A)]`.
Here the parent is approximately `[4.525641147,4.527819253]`, and the band
is approximately `[4.525777278,4.527546990]`.
Hull endpoints alone do not show every intermediate value is realized.

`verify_intervals.py` checks the states, actual `r` values, derivative bin,
adopted types, and band coverage, then the noncentral bounds and final interval
claims. Its conclusions assume the adopted table is closed; `verify.py` is
intended to check closure before running this stage.

### Finite ray chain and entrance rows

[certificates/ray.json](certificates/ray.json) uses the same roots schema, an
`endpoint` group, and `"target": ["c_F", "6"]`. The group contains all 85
`rows` and 30 shared `entrances`. The first row explicitly touches c_F:

```json
{"a":"32113", "b":"4322", "center":4, "band":["0","1/8"],
 "state_pair_id":727, "bin":-8, "types":[32]}
```

It uses exactly the same direct-row fields and checks as the other rows.
An indirect row instead has, for example:

```json
{"a":"313", "b":"313", "center":4, "band":["3/32","7/8"], "entrance":0}
```

Entrance 0 repeats that parent's `a`, `b`, and `band`, and stores a `children`
list. Each child has the direct-row fields except `center`, plus an `append`
pair. For example, `["11","12"]` gives child prefixes `31311` and `31312`.
The child inherits its parent's center; rows with centers 4 and 5 may reuse
the same entrance. Both appends use digits 1-3 and cannot both be empty.
The verifier checks the prefix extensions, adopted child bands and exact
coverage of the parent. Noncentral bounds are then computed for the parent.

The default `verify.py` run replays `original.*`, `table.*` and the saved
56-bit `endpoint.*` family before checking both roots.json and ray.json.
`--endpoint PREFIX --alive PATH` selects Freiman-only verification;
`--ray CERTIFICATE` overrides its ray certificate. The loader takes the rows as written,
without adding a row from metadata. The common `check_lagrange_inclusion()`
keeps each exact M interval and checks `min(lower-B)>=0` for block gluing.
For example, `B=4*sqrt(462)/19` gives `c_F-B` about `0.002737932`;
the resulting L interval still starts exactly at c_F. Target coverage is
checked using these L intervals. It does not use the old saved interval
values, local conditions, or translation chain. The Freiman claim is
$[c_F,6]\subseteq M\cap L$, with both `in_M` and `in_L` true.

## 8. Differences from V1

The archived [V1 format guide](old/V1/FORMAT.md) remains unchanged. V1 uses the
same section order and denominator, with these differences:

| Item | V1 | V2 |
|---|---|---|
| Header | `FREIMAN_DYADIC_GRAPH_V1 S E L H T P root` | `FREIMAN_DYADIC_GRAPH_V2 S E L H T P` |
| Legal transition | 11 integers | 7 integers |
| Branch-depth setting | `spine` | `lower_tail_depth` |
| Return-word setting | `return_length` | Removed |
| Metadata version field | No `format` field in the saved files | Required `format` |
| Metadata macro setting | Optional, absent when disabled | Explicit Boolean |
| Generator root metadata | `root_words`, `root`, `root_bin`, `root_scale` | Removed; concrete starts are in `roots.json` |
| Generation bookkeeping | `transition_checks`, `scope` | Removed |
| Roots schema | `markov_interior_roots_v1` | `markov_interior_roots_v2` |
| Roots combined-state field | `geometry` | `state_pair_id` |
| Separate paper rows | `paper_rows` in the original family | Removed; main rows cover the target |

The V1 legal transition record is:

```text
child_id tail_flag constant_tag scale_lower scale_upper eta0_lower eta0_upper eta1_lower eta1_upper endpoint0 endpoint1
```

The four eta fields are the fixed values `0 D 0 D` in the archived generator.
V2 removes these fields; its endpoint IDs immediately follow the scale bounds.
The V1 header's `root` is an initial state-pair/bin index, without a type ID:
`(left*S+right)*B+(root_bin-L)`.

The ordinary V2 tables use only the 141 short extension pairs.
Their adoption arrays were computed for these candidates. Always pair a
numeric input with its matching adoption array. V1 and V2 numeric files
have different layouts.

## 9. Implementation map

| Section | Writer or reader |
|---|---|
| Header | `prepare.py: write_header` |
| Relative intervals | `prepare.py: write_relative_intervals` |
| Extension pairs | `prepare.py: candidate_extensions`, `expand_transition_candidates`, `register_successors`, `write_extension_pairs` |
| Ratio cuts | `prepare.py: write_ratio_cuts` |
| State bounds, endpoints, transitions | `prepare.py: compute_state_data`, `derivative_scale_bounds`, `write_state_data` |
| Metadata | `prepare.py: write_metadata` |
| Regeneration and adoption-array shape | `verify.py: verify_table` |
| Interval arithmetic and numeric-format adapters | `interval.hpp: Interval`, `WeightedIntervalSum` |
| Header reading and row-index decoding | `kernel.cpp: read_header`, `decode_row`, `verify_rows` |
| Full numeric input reading | `kernel.cpp: read_input`, `read_state`, `read_interval` |
| Active child enumeration | `kernel.cpp: active_children` |
| Joining relative child bands | `kernel.cpp: merge_child_bands` |
| Uniform endpoint comparisons | `kernel.cpp: side_endpoint_difference`, `endpoint_difference`, `endpoint_geq` |
| Uniform child coverage, replay, and search | `kernel.cpp: check_cell`, `scan_rows`, `verify_rows`, `search_rows` |
| Roots and adopted-type lookup | `verify_intervals.py: read_inputs`, `check_adopted_types` |

The calls at the end of `prepare.py` show the complete write order.
