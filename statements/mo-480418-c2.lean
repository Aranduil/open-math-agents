-- corrects: mo-480418
import Mathlib

/-!
# Natural distributive-lattice transformation of Tamari lattices via congruence lattices

Source: https://mathoverflow.net/questions/480418 (asked by Mamuka Jibladze on 2024-10-10).

The parent statement `mo-480418` (`statements/mo-480418.lean` blob `b76d8e65c0fe`, added in merged
PR #111118 `@zarnab222-dev`, 2026-11-29 to 2026-12-02; proof `proofs/mo-480418.lean` blob
`227ecff748e4`, added in merged batch PR #180751 `@pankajarm`, 2026-12-02 to 2026-12-05, holding
47 pts on the live API; flagged in `content/community_review.json` and review issue #198742)
formalized only the asker's background assertions that `|T_n| = |D_n|` for `n <= 5` and that `D_n`
is distributive, without constructing any natural transformation taking finite lattices to finite
distributive lattices sending `T_n` to `D_n` or addressing the related question on `P_n` and `I_n`.

The site's displayed problem text, word for word:

> Is there a natural (e.g. functorial) construction taking finite lattices to finite lattices that sends the Tamari lattice $T_n$ to the distributive lattice $D_n$ defined below, or vice versa?
>
> **Definitions** (all maps are $f:\{1,\dots,n\}\to\{1,\dots,n\}$, ordered valuewise: $f\le g$ iff $f(i)\le g(i)$ for all $i$):
> - $T_n$ (Tamari lattice, original definition): all $f$ with $i\le f(i)$, and $i\le j\le f(i)\Rightarrow f(j)\le f(i)$, for all $i,j$.
> - $D_n$: all inflationary order-preserving $f$, i.e. $i\le f(i)$, and $i\le j\le f(i)\Rightarrow f(i)\le f(j)$.
> - $I_n$: all inflationary maps ($i\le f(i)$ for all $i$).
> - $P_n$: permutations of $\{1,\dots,n\}$ under the weak order.
>
> **Related question**: is there likewise a natural operation transforming $P_n$ into $I_n$?
>
> **Known (from the source)**:
> - $|T_n|=|D_n|$ (a Catalan number). The Hasse diagram of $T_n$ is the edge graph of the $(n+1)$st associahedron; $D_n$ is always distributive, while $T_n$ is not modular for $n>2$.
> - $T_n\cap D_n$ is the lattice of closure operators on $\{1,\dots,n\}$ (order-preserving $f$ with $i\le f(i)=f(f(i))$). It has $2^{n-1}$ elements and is isomorphic to the power set of $\{1,\dots,n-1\}$ via $f\mapsto\{i: f(i)>i\}$, with inverse $S\mapsto f_S$, $f_S(i)=\min\{j: i\le j\notin S\}$.
> - Both $T_n$ and $D_n$ embed in $I_n$: $D_n$ as a sublattice, $T_n$ only as a meet-subsemilattice. $I_n$ is distributive, has $n!$ elements, and is isomorphic to the product of chains $(1<2<\dots<n)\times(2<\dots<n)\times\cdots\times(n-1<n)$.
> - Like $T_n$, $P_n$ is not modular for $n>2$; its Hasse diagram is the edge graph of a permutohedron.

This corrected edition reuses the parent's exact `Tset` and `Dset` definitions on `Fin n -> Fin n`
and formalizes an answer to the first question of MathOverflow 480418 for all `n : N` (the
congruence lattice, as Baptiste Rognerud's comment points out). It does not settle the related
question whether some natural operation takes `P_n` to `I_n`: Part 4 shows only that `LatCon` does
not do it, and only for `n = 3`; that question stays open here.
1. **The Natural Construction (`LatCon`)**: for every lattice `L`, the poset `LatCon L` of lattice
   congruences on `L` (equivalence relations compatible with `inf` and `sup`, ordered by
   inclusion). That it is always a distributive lattice is the Funayama-Nakayama theorem (1942),
   already public in Lean 4 in PaperLib (`LatticeCon.instFrame`, see Earlier work); it is not
   stated here. The construction is canonical and functorial:
   - Every order isomorphism `e : L1 ~=o L2` induces a canonical order isomorphism
     `LatCon L1 ~=o LatCon L2` via `relMap e` respecting identity and composition.
   - Every surjective lattice homomorphism `phi : LatticeHom L1 L2` induces an injective
     order-embedding lattice homomorphism `LatCon L2 -> LatCon L1` via `relPullback phi`
     (`theta |-> (fun a b => theta (phi a) (phi b))`).
     The clause is stated for any distributive lattice structures `DC1`, `DC2` on the congruences
     whose order is inclusion; such structures always exist, by the Funayama-Nakayama theorem, so
     the clause is not empty.
2. **Main Theorem: Exact Congruence-Lattice Isomorphism for Tamari Lattices (`forall n : N`)**:
   - `T n = {f : Fin n -> Fin n // f in Tset n}` carries a lattice structure under pointwise order
     `forall i, f i <= g i` (with meet given by pointwise `min`), while `D n` and `I n` carry
     distributive lattice structures under pointwise order (sublattices of `Fin n -> Fin n`).
   - `T n` is NOT modular (hence not distributive) for every `n >= 3`.
   - For EVERY `n : N`, the dual congruence lattice `(LatCon (T n))^op` is order-isomorphic to
     `D n` (equivalently `LatCon (T n) ~=o (D n)^op`), realized explicitly by sending `g : D n` to
     the congruence `Theta_g f1 f2 <-> forall i, min (f1 i) (g i) = min (f2 i) (g i)`.
   - Exact orientation distinction: for `n = 3`, `LatCon (T 3)` is NOT order-isomorphic to `D 3`
     (confirming the dual orientation under the valuewise order of MO 480418).
3. **All-`n` Catalan Cardinality and Structural Properties**:
   - For EVERY `n : N`, `(Tset n).card = catalan n`, `(Dset n).card = catalan n`, and
     `Fintype.card (LatCon (T n)) = catalan n` (lifting the parent's `n <= 5` bound to all `n`).
   - For every `n >= 1`, the closure-operator intersection `{f // f in Tset n /\ f in Dset n}` is
     order-isomorphic to `Finset (Fin (n - 1))` (cardinality `2 ^ (n - 1)`).
   - For every `n : N`, `I n` is order-isomorphic to the product of chains
     `forall i : Fin n, {j : Fin n // i <= j}` and `(Iset n).card = n!`.
4. **Related Question (`P_n` vs `I_n` — Sharp Contrast for Weak Bruhat Order)**:
   - Endowing `Equiv.Perm (Fin n)` with the left weak Bruhat order `WeakPerm n`
     (`sigma <= tau <-> invSet sigma subseteq invSet tau`, order-isomorphic to the right weak order
     via inversion), `WeakPerm 3` is a non-modular lattice
     of cardinality `6 = (Iset 3).card`, yet `Fintype.card (LatCon (WeakPerm 3)) = 7 != 6` (so
     `LatCon` does NOT send `P_n` to `I_n` or `I_n^op`), and `WeakPerm 3` has `2` order
     automorphisms whereas `I 3` is rigid (`Fintype.card (I 3 ~=o I 3) = 1`).

Earlier work:
- MathOverflow 480418 (Can one naturally transform Tamari lattices into distributive lattices with
  the same number of elements?, asked by Mamuka Jibladze on 2024-10-10; 0 answers; comments by
  Baptiste Rognerud pointing out that `D_n` is isomorphic to the congruence lattice of `T_n` and
  citing W. Geyer, On Tamari lattices, Discrete Math. 133 (1994), 99-122, C. Cheneviere, and his
  own note A remark on s-torsion pairs and on the lattice of Dyck paths (arXiv 2410.18034,
  2024), whose Theorem 1.3, credited there to Geyer, states explicitly that the lattice of Dyck paths
  is isomorphic to the lattice of congruences of the Tamari lattice; comments by Noam
  Zeilberger thanking Baptiste Rognerud and citing Luigi Santocanale and N. Caspard,
  L. Santocanale, & F. Wehrung, Ch. 7 Permutohedra and Associahedra in Lattice Theory: Special
  Topics and Applications, Vol. 2, Springer 2016; comments by David E. Speyer on Lehmer codes and
  312 vs 231 avoiding permutations with follow-ups by Mamuka Jibladze, and by Sam Hopkins on
  Stanley / noncrossing-partition lattices).
- Published literature used here: Funayama-Nakayama (1942) distributivity of congruence
  lattices of arbitrary lattices (not stated, see below); W. Geyer (1994) and N. Caspard,
  L. Santocanale, & F. Wehrung (2016) congruence lattices of Tamari lattices; classical Catalan
  enumeration of Tamari / Dyck lattices. The Funayama-Nakayama theorem (the congruence lattice of
  any lattice is a frame, so distributive) is used in the proof only as an internal lemma and is
  not claimed; it is already public in Lean 4 in PaperLib (`google-deepmind/formal-papers`,
  `PaperLib/Order/Lattice/CongruenceQuotient.lean`, `LatticeCon.instFrame`, with the quotient
  lattices `LatticeCon.Quotient`). This edition claims only this Lean 4 formulation and proof.
- Upstream parent `mo-480418`: `statements/mo-480418.lean` (blob `b76d8e65c0fe`, merged PR #111118
  `@zarnab222-dev`, created 2026-11-29, merged 2026-12-02, head `8885323f49`, merge `89b3cc5a2e`);
  `proofs/mo-480418.lean` (blob `227ecff748e4`, merged batch PR #180751 `@pankajarm`, created
  2026-12-02, merged 2026-12-05, head `c8b254fed9`, merge `8aa2cfffa3`, holding 47 pts on live
  API); closed unmerged PR #113254 (`@SulkBash`, 2026-11-29 to 2026-11-30); open PR #181836
  (`@zarnab222-dev`, 2026-12-02); merged batch PR #186547 (`@xor2k`, 2026-12-03 to 2026-12-09,
  with `mo-480418` rejected); closed unmerged batch PRs #189434 (`@AndrewG179`) and #203069
  (`@mjkang-estrella`).
- Review issue #198742 (opened by `@CydeWeys`, 2026-12-05; confirmed by `@jswiergo`, 2026-12-06,
  and `@mradon1337`, 2026-12-08; closed 2026-12-26 and recorded in `content/community_review.json`;
  prose review discussion only, no Lean proof of a corrected statement was posted).
-/

namespace OMA.S_mo_480418_c2

/-- The Tamari lattice `T_n`, as a set of maps (reused verbatim from parent `mo-480418`). -/
def Tset (n : ℕ) : Finset (Fin n → Fin n) :=
  Finset.univ.filter (fun f => (∀ i, i ≤ f i) ∧ ∀ i j, i ≤ j → j ≤ f i → f j ≤ f i)

/-- The lattice `D_n` of inflationary order-preserving maps (reused verbatim from parent
`mo-480418`). -/
def Dset (n : ℕ) : Finset (Fin n → Fin n) :=
  Finset.univ.filter (fun f => (∀ i, i ≤ f i) ∧ ∀ i j, i ≤ j → j ≤ f i → f i ≤ f j)

/-- The lattice `I_n` of all inflationary maps `Fin n -> Fin n`. -/
def Iset (n : ℕ) : Finset (Fin n → Fin n) :=
  Finset.univ.filter (fun f => ∀ i, i ≤ f i)

/-- Subtype of Tamari maps equipped with the pointwise order. -/
abbrev T (n : ℕ) := { f : Fin n → Fin n // f ∈ Tset n }

/-- Subtype of inflationary order-preserving maps equipped with the pointwise order. -/
abbrev D (n : ℕ) := { f : Fin n → Fin n // f ∈ Dset n }

/-- Subtype of inflationary maps equipped with the pointwise order. -/
abbrev I (n : ℕ) := { f : Fin n → Fin n // f ∈ Iset n }

/-- Predicate for a lattice congruence on a lattice `L`: an equivalence relation compatible with
both `inf` and `sup`. -/
def IsLatCon {L : Type} [Lattice L] (r : L → L → Prop) : Prop :=
  Equivalence r ∧
  (∀ a b c d, r a b → r c d → r (a ⊓ c) (b ⊓ d)) ∧
  (∀ a b c d, r a b → r c d → r (a ⊔ c) (b ⊔ d))

/-- The poset of lattice congruences on a lattice `L`, ordered by relation inclusion
(`theta1 <= theta2 <-> forall a b, theta1.1 a b -> theta2.1 a b`). -/
abbrev LatCon (L : Type) [Lattice L] := { r : L → L → Prop // IsLatCon r }

/-- Pushforward of a relation along an order isomorphism `e : L1 ~=o L2`. -/
def relMap {L₁ L₂ : Type} [LE L₁] [LE L₂] (e : L₁ ≃o L₂) (r : L₁ → L₁ → Prop) : L₂ → L₂ → Prop :=
  fun a b => r (e.symm a) (e.symm b)

/-- Pullback of a relation along a map `phi : L1 -> L2`. -/
def relPullback {L₁ L₂ : Type} (φ : L₁ → L₂) (r : L₂ → L₂ → Prop) : L₁ → L₁ → Prop :=
  fun a b => r (φ a) (φ b)

/-- Right inversion set of a permutation `sigma : Equiv.Perm (Fin n)`. -/
def invSet {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => p.1 < p.2 ∧ σ p.2 < σ p.1)

/-- Permutations of `Fin n` ordered by inclusion of right/position inversion sets (left weak
Bruhat order `P_n`, order-isomorphic to the right weak order via inversion). -/
structure WeakPerm (n : ℕ) where
  perm : Equiv.Perm (Fin n)

/-- Partial order on `WeakPerm n` given by inclusion of inversion sets. -/
instance (n : ℕ) : PartialOrder (WeakPerm n) where
  le σ τ := invSet σ.perm ⊆ invSet τ.perm
  le_refl _ := Finset.Subset.refl _
  le_trans _ _ _ h1 h2 := Finset.Subset.trans h1 h2
  le_antisymm σ τ h1 h2 := by
    have hinv : invSet σ.perm = invSet τ.perm := Finset.Subset.antisymm h1 h2
    cases σ with
    | mk p =>
      cases τ with
      | mk q =>
        congr 1
        by_contra hne
        have hsym : ∃ y : Fin n, p.symm y ≠ q.symm y := by
          by_contra hall
          exact hne (Equiv.symm_bijective.injective (Equiv.ext fun y =>
            by_contra fun hy => hall ⟨y, hy⟩))
        let S : Finset (Fin n) := Finset.univ.filter (fun y => p.symm y ≠ q.symm y)
        have hSne : S.Nonempty := by
          rcases hsym with ⟨y, hy⟩
          exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
        let y₀ := S.min' hSne
        have hy₀ : p.symm y₀ ≠ q.symm y₀ := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
        have hmin : ∀ y : Fin n, y < y₀ → p.symm y = q.symm y := fun y hy =>
          by_contra fun hny => not_le_of_gt hy
            (Finset.min'_le S y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hny⟩))
        rcases lt_or_gt_of_ne hy₀ with hij | hji
        · have hqi : y₀ < q (p.symm y₀) := by
            rcases lt_trichotomy (q (p.symm y₀)) y₀ with hlt | heq | hgt
            · have h1 := congrArg p (hmin (q (p.symm y₀)) hlt)
              rw [p.apply_symm_apply, q.symm_apply_apply, p.apply_symm_apply] at h1
              exact absurd h1 (ne_of_lt hlt)
            · exact absurd (by simpa [heq] using (q.symm_apply_apply (p.symm y₀)).symm)
                (ne_of_lt hij)
            · exact hgt
          have hmemq : (p.symm y₀, q.symm y₀) ∈ invSet q := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, ?_⟩
            rw [q.apply_symm_apply]
            exact hqi
          have hpj : p (q.symm y₀) < y₀ := by
            have := (Finset.mem_filter.mp (hinv ▸ hmemq)).2.2
            rwa [p.apply_symm_apply] at this
          have h2 := congrArg q (hmin (p (q.symm y₀)) hpj)
          rw [p.symm_apply_apply, q.apply_symm_apply, q.apply_symm_apply] at h2
          exact absurd h2 (ne_of_gt hpj)
        · have hpj : y₀ < p (q.symm y₀) := by
            rcases lt_trichotomy (p (q.symm y₀)) y₀ with hlt | heq | hgt
            · have h1 := congrArg q (hmin (p (q.symm y₀)) hlt).symm
              rw [q.apply_symm_apply, p.symm_apply_apply, q.apply_symm_apply] at h1
              exact absurd h1 (ne_of_lt hlt)
            · exact absurd (by simpa [heq] using p.symm_apply_apply (q.symm y₀))
                (ne_of_gt hji)
            · exact hgt
          have hmemp : (q.symm y₀, p.symm y₀) ∈ invSet p := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji, ?_⟩
            rw [p.apply_symm_apply]
            exact hpj
          have hqi : q (p.symm y₀) < y₀ := by
            have := (Finset.mem_filter.mp (hinv.symm ▸ hmemp)).2.2
            rwa [q.apply_symm_apply] at this
          have h2 := congrArg p (hmin (q (p.symm y₀)) hqi).symm
          rw [q.symm_apply_apply, p.apply_symm_apply, p.apply_symm_apply] at h2
          exact absurd h2 (ne_of_gt hqi)

/-- Modularity predicate for a lattice `L`. -/
def IsModularLat (L : Type) [Lattice L] : Prop :=
  ∀ a b c : L, a ≤ c → a ⊔ (b ⊓ c) = (a ⊔ b) ⊓ c

/-- MathOverflow 480418: functoriality of `LatCon`, exact order isomorphism `(LatCon (T n))^op ~=o D n` for all `n : N`, all-`n` Catalan
counts and structural isomorphisms for `T n`, `D n`, `T n cap D n`, and `I n`, orientation
distinction at `n = 3`, and sharp contrast with `P_n` vs `I_n`. -/
theorem main :
    (∀ (L₁ L₂ : Type) [Lattice L₁] [Lattice L₂] (e : L₁ ≃o L₂),
      (∀ θ : LatCon L₁, IsLatCon (relMap e θ.1)) ∧
      ∃ (ce : LatCon L₁ ≃o LatCon L₂), ∀ θ, (ce θ).1 = relMap e θ.1) ∧
    (∀ (L₁ L₂ : Type) [Lattice L₁] [Lattice L₂] (φ : LatticeHom L₁ L₂),
      Function.Surjective φ →
      (∀ θ : LatCon L₂, IsLatCon (relPullback φ θ.1)) ∧
      ∀ (DC₁ : DistribLattice (LatCon L₁)) (DC₂ : DistribLattice (LatCon L₂)),
        (∀ θ₁ θ₂, DC₁.le θ₁ θ₂ ↔ θ₁ ≤ θ₂) →
        (∀ θ₁ θ₂, DC₂.le θ₁ θ₂ ↔ θ₁ ≤ θ₂) →
        ∃ (ψ : @LatticeHom (LatCon L₂) (LatCon L₁) DC₂.toLattice DC₁.toLattice),
          Function.Injective ψ ∧ ∀ θ, (ψ θ).1 = relPullback φ θ.1) ∧
    (∀ n : ℕ,
      (∃ (LT : Lattice (T n)),
        (∀ f g : T n, LT.le f g ↔ ∀ i, f.1 i ≤ g.1 i) ∧
        (∀ f g : T n, ∀ i, (LT.inf f g).1 i = min (f.1 i) (g.1 i)) ∧
        (3 ≤ n → ¬ @IsModularLat (T n) LT) ∧
        (∃ (e : OrderDual (@LatCon (T n) LT) ≃o D n),
          ∀ (g : D n) (f₁ f₂ : T n),
            (OrderDual.ofDual (e.symm g)).1 f₁ f₂ ↔
              ∀ i, min (f₁.1 i) (g.1 i) = min (f₂.1 i) (g.1 i)) ∧
        (n = 3 → ¬ Nonempty (@LatCon (T n) LT ≃o D n)) ∧
        (∃ _ : Fintype (@LatCon (T n) LT), @Fintype.card (@LatCon (T n) LT) ‹_› = catalan n)) ∧
      (∃ (LD : DistribLattice (D n)), ∀ f g : D n, LD.le f g ↔ ∀ i, f.1 i ≤ g.1 i) ∧
      (∃ (LI : DistribLattice (I n)), ∀ f g : I n, LI.le f g ↔ ∀ i, f.1 i ≤ g.1 i) ∧
      (Tset n).card = catalan n ∧
      (Dset n).card = catalan n ∧
      (Iset n).card = Nat.factorial n ∧
      Nonempty (I n ≃o (∀ i : Fin n, { j : Fin n // i ≤ j })) ∧
      (1 ≤ n →
        Nonempty ({ f : Fin n → Fin n // f ∈ Tset n ∧ f ∈ Dset n } ≃o Finset (Fin (n - 1))))) ∧
    (∃ (LP : Lattice (WeakPerm 3)),
      (∀ σ τ : WeakPerm 3, LP.le σ τ ↔ invSet σ.perm ⊆ invSet τ.perm) ∧
      ¬ @IsModularLat (WeakPerm 3) LP ∧
      (∃ _ : Fintype (WeakPerm 3), @Fintype.card (WeakPerm 3) ‹_› = 6) ∧
      (∃ _ : Fintype (@LatCon (WeakPerm 3) LP),
        @Fintype.card (@LatCon (WeakPerm 3) LP) ‹_› = 7) ∧
      (∃ _ : Fintype (WeakPerm 3 ≃o WeakPerm 3),
        @Fintype.card (WeakPerm 3 ≃o WeakPerm 3) ‹_› = 2) ∧
      (∃ _ : Fintype (I 3 ≃o I 3),
        @Fintype.card (I 3 ≃o I 3) ‹_› = 1)) := by
  sorry

end OMA.S_mo_480418_c2
