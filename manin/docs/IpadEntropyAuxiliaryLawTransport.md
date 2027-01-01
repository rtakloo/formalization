# Transport of the §30 auxiliary product law

[Issue 37](https://github.com/rtakloo/formalization/issues/37) · [v1 pp. 115–117](https://arxiv.org/pdf/2612.37749v1#page=115) · [Lean module](../Manin/EntropyAuxiliaryLawTransport.lean) · [flattening a922662](https://github.com/rtakloo/formalization/blob/a922662566e0a3b4602876b279519d9b23da91e9/manin/Manin/EntropyAuxiliaryFlattening.lean) · [bootstrap sample d6289bec](https://github.com/rtakloo/formalization/blob/d6289bec479d63883b93dcbd774038e1c8236f33/manin/Manin/EntropyAuxiliarySample.lean).

## Coordinates

A list starts at stage $i$ with $n$ later stages. Put $L=\mathrm{length}(\mathrm{entropyLeaves}\ T\ n)$. The function from $\mathrm{Fin}(L)$ to paths reads the enumeration in its actual order. The count-one lemma from #35 gives injectivity and surjectivity independently of the raw values. Slot $k$ has raw type $W_d$ for the target $d$ of that path. A distinct path with the same target and identical value still contributes a separate factor.

The output type `EntropyIndexedTail W T i n` unfolds to exactly the dependent function in `EntropyTail (EntropySlot W T i n)` at the pin. Here the length of the tail is $L$, **not** the number $n$ of later integers. The independent earlier coordinate $E$ can include the actual blocks through $i$, strictly earlier lists and strictly earlier integers. Copy zero is the packed actual later tail. Its $T$ siblings are the auxiliary lists. The sample equivalence acts on each of these $T+1$ copies and leaves $E$, the current integer and the vector of $n$ later integers fixed.

To use the named structure at bootstrap, repack the resulting tuple $(e,v,r,z)$ as $(\langle e,v,r\rangle,z)$ with the first component an `EntropyAuxiliarySample E (EntropySlot W T i n) T`. Its inverse reads the three fields and appends $z$. At $M=\mathbb R$, $T\ge1$, $u=(T:\mathbb R)^{-1}$ the mass is the pinned `entropyAuxiliaryWeight` with `entropySlotMass T i n w`, times $u^n$. This follows by rewriting division as multiplication by the inverse and the finite constant product. This last comparison uses the source definitions at lines 12–18 and 81–86. The new module imports the flattening proof and targeted Mathlib modules directly. It does not import the absent-on-iPad sample module or claim a compiled theorem about its named structure.

## Theorems and scope

The slot product equals the recursively ordered factor product by first converting the path list to a duplicate-free finite set, then reindexing by position. The two sum theorems use the proved equivalences with Fintype.sum_equiv. Finiteness of the nested assignments follows from the tail equivalence. There is no assumed equality of sums or normalization hypothesis. The observable takes values in the same carrier as the weights. A commutative multiplicative monoid suffices for products and a commutative additive monoid on the same carrier supplies sums. Nonnegative real weights, zero factors and signed observables are allowed. Each integer contributes a common parameter $u$, including every later integer exactly once.

The concrete example has one copy and two destinations. The direct first value is 1 and both last-stage values are 2 in Fin 3. Weighting a value by its successor gives $2\cdot3\cdot3=18$ after reindexing. Removing one repeated outcome would give 6.

The arithmetic identification of records, conditional frequencies after the swap, averaged excess increment and grid bound remain separate. No change-of-variables hypothesis is used.

## Proposed bootstrap wiring

Import `Manin.EntropyAuxiliaryLawTransport` after `Manin.EntropyAuxiliaryFlattening`. Suggested lemma rows use namespace Manin and source §30. Add audit names at integration.

| Suggested ID | Declaration | Dependencies |
|---|---|---|
| entropy-tail-read | entropy_tail_read | entropy-auxiliary-leaf-once, entropy-auxiliary-pack-flatten, entropy-auxiliary-flatten-pack |
| entropy-tail-product | entropy_tail_product | entropy-tail-read, entropy-auxiliary-flatten-factors |
| entropy-tail-sum | entropy_tail_sum | entropy-tail-product |
| entropy-law-integers | entropy_law_integers | entropy-tail-read |
| entropy-law-product | entropy_law_product | entropy-tail-product, entropy-law-integers |
| entropy-law-sum | entropy_law_sum | entropy-law-product |

## Direct checks

Used Lean 4.19.0 (6caaee842e94) in a temporary project with the lakefile, manifest and toolchain from d6289bec and the unchanged flattening module from a922662. Mathlib was at c44e0c8ee63ca166450922a373c7409c5d26b00b. The binary cache returned HTTP 403. The targeted source build succeeded.

~~~sh
LEAN_NUM_THREADS=4 lake build Mathlib.Data.Fintype.BigOperators Mathlib.Data.Fintype.Pi Mathlib.Data.Fintype.EquivFin
lake env lean -o Manin/EntropyAuxiliaryFlattening.olean Manin/EntropyAuxiliaryFlattening.lean
LEAN_PATH=. lake env lean -o Manin/EntropyAuxiliaryLawTransport.olean Manin/EntropyAuxiliaryLawTransport.lean
LEAN_PATH=. lake env lean Check37.lean
~~~

The direct check accepted the collision example and all six public theorems. Each printed exactly propext, Classical.choice and Quot.sound. Two independent readers checked the representation and argument. One independently reran the direct check on the byte-identical file. No full project build or register gate ran.

The temporary Check37.lean imported the checked module, copied lines 12–18 of the pinned EntropyAuxiliarySample.lean into namespace Manin, and verified the tail type equality by reflexivity and the structure repacking above by two reflexive inverse proofs. This checks those declarations in isolation. The full sample module imports all Mathlib and is absent from the iPad checkout. Its real-valued division identity and the shared import closure still need the bootstrap integration check.

## Elaborated types from the direct check

~~~text
Manin.entropyTailEquiv (W : ℕ → Type) (T i n : ℕ) : Manin.EntropyNested W T i n ≃ Manin.EntropyIndexedTail W T i n
Manin.entropyLawEquiv (E : Type) (W : ℕ → Type) (T i n : ℕ) :
  Manin.EntropyLawSpace E (Manin.EntropyNested W T i n) T n ≃
    Manin.EntropyLawSpace E (Manin.EntropyIndexedTail W T i n) T n
Manin.entropy_tail_read {T i n : ℕ} {W : ℕ → Type} (x : Manin.EntropyNested W T i n)
  (k : Fin (Manin.entropyLeaves T n).length) :
  (Manin.entropyTailEquiv W T i n) x k = Manin.entropyFlatten x ((Manin.entropyLeaves T n).get k)
Manin.entropy_tail_product {T i n : ℕ} {W : ℕ → Type} {M : Type} [CommMonoid M] (w : (d : ℕ) → W d → M)
  (x : Manin.EntropyNested W T i n) :
  Manin.entropyTreeMass w x = ∏ k, Manin.entropySlotMass T i n w k ((Manin.entropyTailEquiv W T i n) x k)
Manin.entropy_tail_sum {T i n : ℕ} {W : ℕ → Type} {M : Type} [CommMonoid M] [(d : ℕ) → Fintype (W d)] [AddCommMonoid M]
  (w : (d : ℕ) → W d → M) (f : Manin.EntropyNested W T i n → M) :
  ∑ x, Manin.entropyTreeMass w x * f x =
    ∑ y, (∏ k, Manin.entropySlotMass T i n w k (y k)) * f ((Manin.entropyTailEquiv W T i n).symm y)
Manin.entropy_law_integers {T i n : ℕ} {W : ℕ → Type} {E : Type}
  (s : Manin.EntropyLawSpace E (Manin.EntropyNested W T i n) T n) : ((Manin.entropyLawEquiv E W T i n) s).2.2 = s.2.2
Manin.entropy_law_product {T i n : ℕ} {W : ℕ → Type} {M : Type} [CommMonoid M] {E : Type} (early : E → M)
  (w : (d : ℕ) → W d → M) (u : M) (s : Manin.EntropyLawSpace E (Manin.EntropyNested W T i n) T n) :
  Manin.entropyLawMass early (Manin.entropyTreeMass w) u s =
    Manin.entropyLawMass early (fun y => ∏ k, Manin.entropySlotMass T i n w k (y k)) u
      ((Manin.entropyLawEquiv E W T i n) s)
Manin.entropy_law_sum {T i n : ℕ} {W : ℕ → Type} {M : Type} [CommMonoid M] {E : Type} [Fintype E]
  [(d : ℕ) → Fintype (W d)] [AddCommMonoid M] (early : E → M) (w : (d : ℕ) → W d → M) (u : M)
  (f : Manin.EntropyLawSpace E (Manin.EntropyNested W T i n) T n → M) :
  ∑ s, Manin.entropyLawMass early (Manin.entropyTreeMass w) u s * f s =
    ∑ z,
      Manin.entropyLawMass early (fun y => ∏ k, Manin.entropySlotMass T i n w k (y k)) u z *
        f ((Manin.entropyLawEquiv E W T i n).symm z)
~~~
