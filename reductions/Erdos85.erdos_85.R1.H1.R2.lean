import OMAReductions.R_Erdos85_erdos_85_R1
import Mathlib

-- Reduction Erdos85.erdos_85.R1.H1.R2 of step Erdos85.erdos_85.R1.H1
-- Credit: @MonMothma1ABY

/-!
# Neighborhood coverage and field intervals in Erdős 85

At the last attained order i before a gap, one can work with graphs
on i vertices. Call vertices of degree below d low. If at most k vertices
are low and their open neighborhoods cover at least k(d-1) points, then
there are exactly k such vertices, all have degree d-1 and the neighborhoods
are disjoint. Joining them to a new vertex works for k at least d.
Deleting a vertex of a regular graph gives the reverse count. Parity turns
the odd case below the square into a strict bound on coverage.

For a field of even order q, take d-1 nonzero columns, a new vertex per
full column, pairs in another column and optionally one point in column zero.
Starting at c = (d-1)(q+1), this reaches c and every order from c+2 to dq-1
when 2 ≤ d ≤ q. At c+1 there is no pair for the extra point to meet.
The bound on the next degree excludes c+1 if q ≤ d+2. Above q² the
column vertices give minimum degree q through q²+q. For odd q the same
construction supplies the right endpoint.

The parent supplies lt_threshold_iff. The Moore bound and affine equation
come from the first reduction of this step. The regularity and odd-degree
bounds and the dense field columns come from the second reduction of
the root. Source links accompany those lemmas.
-/

namespace OMA.R_Erdos85_erdos_85_R1_H1_R2

open SimpleGraph Finset OMA.R_Erdos85_erdos_85_R1
open scoped Classical

/-- Strict loss of coverage in the odd case. The graph has just two possible
degrees and exactly d vertices of lower degree. This asks only for overlap. -/
def H1 : Prop :=
  ∃ D : ℕ, ∀ d ≥ D, Odd d → ∀ m : ℕ, Odd m →
    d*(d-1)+3 ≤ m → m+4 ≤ d^2 →
    ∀ H : SimpleGraph (Fin m), ¬ cycleGraph 4 ⊑ H →
      (∀ x, H.degree x = d-1 ∨ H.degree x = d) →
      let S := univ.filter fun x => H.degree x < d
      S.card = d → (S.biUnion fun x => H.neighborFinset x).card < d*(d-1)

/-- On the regular band for even d, compare two graphs on the same vertex
set. For the second one we need only upper and lower bounds on two counts. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ d ≥ D, Even d → ∀ i : ℕ, d*(d-1)+1 ≤ i → i < d^2 →
    (∃ G : SimpleGraph (Fin i), ¬ cycleGraph 4 ⊑ G ∧ G.IsRegularOfDegree d) →
    ∃ H : SimpleGraph (Fin i), ¬ cycleGraph 4 ⊑ H ∧
      let S := univ.filter fun x => H.degree x < d
      S.card ≤ d ∧ d*(d-1) ≤ (S.biUnion fun x => H.neighborFinset x).card

/-- Outside the regular band, allow a variable number of low vertices.
Use the same order for the two graphs. Only gaps outside the explicit
field intervals need attention, including the possible skip at c+1. -/
def H3 : Prop :=
  ∃ D : ℕ, ∀ d ≥ D, ∀ i : ℕ,
    (d^2 < i+1 ∨ d^2 = i+1 ∧ Odd d) →
    (∃ G : SimpleGraph (Fin i), ¬ cycleGraph 4 ⊑ G ∧ d ≤ G.minDegree) →
    (∀ j ≤ i+d+3, Erdos85.f j ≤ d+1) →
    (∀ q, IsPrimePow q → d < q →
      if q%2 = 0 then
        i+1 < (d-1)*(q+1) ∨ (i+1 = (d-1)*(q+1)+1 ∧ d+2 < q)
      else i+1 < d*q+(d+1)/2) →
    (IsPrimePow d → i+1 ≠ d^2+d ∧ (Even d → d^2+d < i+1)) →
    ∃ H : SimpleGraph (Fin i), ¬ cycleGraph 4 ⊑ H ∧
      let S := univ.filter fun x => H.degree x < d
      max d S.card * (d-1) ≤ (S.biUnion fun x => H.neighborFinset x).card

lemma drop_witness {d n : ℕ} (he : ∃ j < n, d < Erdos85.f j)
    (hm : Erdos85.f n ≤ d) :
    ∃ i < n, (∃ G : SimpleGraph (Fin i), ¬ cycleGraph 4 ⊑ G ∧ d ≤ G.minDegree) ∧
      Erdos85.f (i+1) ≤ d := by
  classical
  let S := (range n).filter fun j => d < Erdos85.f j
  obtain ⟨j, hj, hjd⟩ := he
  have hS : S.Nonempty := ⟨j, mem_filter.mpr ⟨mem_range.mpr hj, hjd⟩⟩
  let i := S.max' hS
  obtain ⟨hi, hd⟩ := mem_filter.mp (S.max'_mem hS)
  have hlt : i < n := mem_range.mp hi
  refine ⟨i, hlt, lt_threshold_iff.mp hd, ?_⟩
  by_contra! h
  have hne : i + 1 ≠ n := fun e => hm.not_gt (e ▸ h)
  have hle : i + 1 ≤ i := S.le_max' _ (mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩)
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0c91e7185931c16e49abacae3dcb5d9a59479efd/reductions/Erdos85.erdos_85.R1.H1.R1.lean#L95-L103 (via LTS Wiki)
lemma avoid_of_common {V : Type*} (G : SimpleGraph V)
    (hu : ∀ {x y a b}, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b) :
    ¬ cycleGraph 4 ⊑ G := by
  rintro ⟨c⟩
  have edge (i j : Fin 4) (h : (cycleGraph 4).Adj i j) := c.toHom.map_rel' h
  have h := hu (x := c.toHom 0) (y := c.toHom 2) (a := c.toHom 1) (b := c.toHom 3)
    (fun h => (by decide : (0 : Fin 4) ≠ 2) (c.injective h))
    (edge 0 1 (by decide)) (edge 2 1 (by decide)) (edge 0 3 (by decide)) (edge 2 3 (by decide))
  exact (by decide : (1 : Fin 4) ≠ 3) (c.injective h)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0c91e7185931c16e49abacae3dcb5d9a59479efd/reductions/Erdos85.erdos_85.R1.H1.R1.lean#L143-L156 (via LTS Wiki)
lemma affine_common {K : Type*} [Field K] {x y a b : K × K} (hxy : x ≠ y)
    (g1 : x.2+a.2=x.1*a.1) (g2 : y.2+a.2=y.1*a.1)
    (g3 : x.2+b.2=x.1*b.1) (g4 : y.2+b.2=y.1*b.1) : a = b := by
  have h : (x.1-y.1)*(a.1-b.1) = 0 := by linear_combination -g1+g2+g3-g4
  rcases mul_eq_zero.mp h with hx|ha
  · have he := sub_eq_zero.mp hx
    exfalso
    apply hxy (Prod.ext he ?_)
    rw [he] at g1
    linear_combination g1-g2
  · have he := sub_eq_zero.mp ha
    apply Prod.ext he
    rw [he] at g1
    linear_combination g1-g3

/-- It suffices to specify, at each vertex, neighbors indexed injectively by a field. -/
lemma via_neighbors {K V : Type} [Fintype K] [Fintype V] {n q : ℕ}
    (cardK : Fintype.card K = q) (cardV : Fintype.card V = n) (hn : 0 < n)
    (G : SimpleGraph V) (hf : ¬ cycleGraph 4 ⊑ G)
    (hg : ∀ x : V, ∃ u : K → V, Function.Injective u ∧ ∀ t, G.Adj x (u t)) :
    q < Erdos85.f n := by
  let e := (Fintype.equivFinOfCardEq cardV).symm
  let H := G.comap e
  let iso : H ≃g G := SimpleGraph.Iso.comap e G
  apply lt_threshold_iff.mpr
  refine ⟨H, fun h => hf (h.trans ⟨iso.toCopy⟩), ?_⟩
  let _ : NeZero n := ⟨hn.ne'⟩
  apply H.le_minDegree_of_forall_le_degree
  intro x
  obtain ⟨u, hu, ha⟩ := hg (e x)
  let v (t : K) : H.neighborSet x := ⟨e.symm (u t), by
    change G.Adj (e x) (e (e.symm (u t)))
    rw [e.apply_symm_apply]
    exact ha t⟩
  have hi : Function.Injective v := by
    intro a b h
    exact hu (e.symm.injective (congrArg Subtype.val h))
  rw [← H.card_neighborSet_eq_degree, ← cardK]
  exact Fintype.card_le_of_injective v hi

/-- Use any subset of affine points and column vertices, retaining the
same rule for both full and incomplete columns. -/
lemma column_graph {K A : Type} [Field K] (C : Finset K)
    (j : A → K × K) (hj : Function.Injective j) :
    ∃ G : SimpleGraph (A ⊕ ↥C), ¬ cycleGraph 4 ⊑ G ∧
      (∀ x y, G.Adj (.inl x) (.inl y) ↔
        j x ≠ j y ∧ (j x).2+(j y).2 = (j x).1*(j y).1) ∧
      ∀ x a, G.Adj (.inl x) (.inr a) ↔ (j x).1 = a.val := by
  let V := A ⊕ ↥C
  let R : V → V → Prop
    | .inl x, .inl y => j x ≠ j y ∧ (j x).2+(j y).2 = (j x).1*(j y).1
    | .inl x, .inr a => (j x).1 = a.val
    | .inr a, .inl x => (j x).1 = a.val
    | .inr _, .inr _ => False
  let G : SimpleGraph V := {
    Adj := R
    symm := by
      constructor
      rintro (x|x) (y|y) h
      · exact ⟨h.1.symm, by simpa [add_comm, mul_comm] using h.2⟩
      · exact h
      · exact h
      · exact h
    loopless := by
      constructor
      rintro (x|x) h
      · exact h.1 rfl
      · exact h }
  have free : ¬ cycleGraph 4 ⊑ G := by
    apply avoid_of_common
    rintro (x|x) (y|y) (a|a) (b|b) hxy ha hb hc' hd <;>
      simp [G, R, V, ne_eq] at hxy ha hb hc' hd ⊢
    · exact hj (affine_common (hj.ne hxy) ha.2 hb.2 hc'.2 hd.2)
    all_goals grind [Prod.ext, Function.Injective]
  exact ⟨G, free, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

/-- Add one new vertex for each chosen column. The only columns that must
be chosen are those containing a point at which the affine equation loops. -/
lemma attach_columns {K : Type} [Field K] [Fintype K] {q n : ℕ}
    (hc : Fintype.card K = q) (C : Finset K) (hsize : q^2 + C.card = n)
    (cover : ∀ a b : K, b+b = a*a → a ∈ C) : q < Erdos85.f n := by
  classical
  let V := (K × K) ⊕ ↥C
  obtain ⟨G, free, aff, col⟩ := column_graph C id Function.injective_id
  have hV : Fintype.card V = n := by simp [V, hc, ← sq, hsize]
  have hn : 0 < n := by rw [← hV]; exact Fintype.card_pos
  apply via_neighbors hc hV hn G free
  rintro (x|a)
  · have ex (t : K) : ∃ y : V, G.Adj (.inl x) y ∧
        Sum.elim Prod.fst Subtype.val y = t := by
      let z : K × K := (t, x.1 * t - x.2)
      by_cases he : x = z
      · have h₁ : x.1 = t := congrArg Prod.fst he
        have h₂ : x.2 = x.1*t-x.2 := congrArg Prod.snd he
        have hC := cover x.1 x.2 (by rw [← h₁] at h₂; linear_combination h₂)
        exact ⟨.inr ⟨x.1, hC⟩, (col ..).mpr rfl, h₁⟩
      · exact ⟨.inl z, (aff ..).mpr ⟨he, by dsimp [z]; ring⟩, rfl⟩
    choose u ha hu using ex
    exact ⟨u, Function.LeftInverse.injective (g := Sum.elim Prod.fst Subtype.val) hu, ha⟩
  · refine ⟨fun t => .inl (a.val, t), ?_, fun t => ((col ..).mpr rfl).symm⟩
    intro s t h
    exact congrArg Prod.snd (Sum.inl.inj h)

/-- Each full nonzero column supplies a neighbor to every point. One
additional neighbor comes from its own column vertex or a remaining point. -/
lemma lower_columns {K : Type} [Field K] [Fintype K] {d n : ℕ}
    (ht : (2 : K) = 0) (hd : d ≤ Fintype.card K)
    (C : Finset K) (hc : C.card+1 = d) (hz : 0 ∉ C)
    (A : Finset (K × K)) (hn : 0 < n) (hn' : A.card+C.card = n)
    (full : ∀ a ∈ C, ∀ b, (a,b) ∈ A)
    (extra : ∀ x ∈ A, x.1 ∉ C → ∃ y ∈ A, y.1 ∉ C ∧
      x ≠ y ∧ x.2+y.2 = x.1*y.1) : d < Erdos85.f n := by
  classical
  let V := ↥A ⊕ ↥C
  obtain ⟨G, free, aff, col⟩ := column_graph C (fun x : A => x.val) Subtype.val_injective
  have hV : Fintype.card V = n := by simpa [V] using hn'
  have hB : Fintype.card (Option ↥C) = d := by simpa using hc
  apply via_neighbors hB hV hn G free
  rintro (x|a)
  · let y (t : C) : A := ⟨(t.val, x.val.1*t.val-x.val.2), full t t.property _⟩
    have hy (t : C) : G.Adj (.inl x) (.inl (y t)) := by
      apply (aff ..).mpr
      have eq : x.val.2+(y t).val.2 = x.val.1*(y t).val.1 := by dsimp [y]; ring
      refine ⟨fun h => ?_, eq⟩
      rw [h, ← two_mul, ht, zero_mul] at eq
      have h0 : t.val ≠ 0 := fun e => hz (e ▸ t.property)
      exact mul_ne_zero h0 h0 eq.symm
    obtain ⟨z, hz', he⟩ : ∃ z : V, G.Adj (.inl x) z ∧ ∀ t, z ≠ .inl (y t) := by
      by_cases hx : x.val.1 ∈ C
      · exact ⟨.inr ⟨x.val.1, hx⟩, (col ..).mpr rfl, fun t => by simp⟩
      · obtain ⟨b, hb, hb', hxy⟩ := extra x x.property hx
        refine ⟨.inl ⟨b, hb⟩, (aff ..).mpr hxy, fun t h => hb' ?_⟩
        have eq : b = (y t).val := congrArg Subtype.val (Sum.inl.inj h)
        rw [eq]
        exact t.property
    let u : Option ↥C → V
      | none => z
      | some t => .inl (y t)
    refine ⟨u, ?_, ?_⟩
    · rintro (_|t) (_|s) h
      · rfl
      · exact (he s h).elim
      · exact (he t h.symm).elim
      · exact congrArg some (Subtype.ext (congrArg (fun a : A => a.val.1) (Sum.inl.inj h)))
    · rintro (_|t)
      · exact hz'
      · exact hy t
  · obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (hB.le.trans hd)
    refine ⟨fun t => .inl ⟨(a.val, e t), full a a.property _⟩, ?_,
      fun t => ((col ..).mpr rfl).symm⟩
    intro s t h
    exact e.injective (congrArg (fun y : A => y.val.2) (Sum.inl.inj h))

/-- For every finite field we get the upper endpoint. When the field has
characteristic two, the column through zero alone already covers all loops. -/
lemma upper_strip {q n : ℕ} (hp : IsPrimePow q)
    (hlo : q^2 < n) (hhi : n ≤ q^2+q) (he : q % 2 = 0 ∨ n = q^2+q) :
    q < Erdos85.f n := by
  classical
  obtain ⟨p, k, hp', hk, hpk⟩ := (isPrimePow_nat_iff q).mp hp
  let _ : Fact p.Prime := ⟨hp'⟩
  let K := GaloisField p k
  let _ : Fintype K := Fintype.ofFinite K
  have hc : Fintype.card K = q := by
    rw [← Nat.card_eq_fintype_card]
    exact (GaloisField.card p k hk.ne').trans hpk
  rcases he with he | he
  · obtain ⟨C, h0, _, hC⟩ := exists_subsuperset_card_eq (subset_univ ({0} : Finset K))
      (n := n-q^2) (by simp; omega) (by rw [card_univ, hc]; omega)
    apply attach_columns hc C (by omega)
    intro a b hab
    have he' := (FiniteField.even_card_iff_char_two (F := K)).mpr (hc.symm ▸ he)
    have ht := @CharP.cast_eq_zero K _ (ringChar K) (ringChar.charP K)
    rw [he', Nat.cast_ofNat] at ht
    rw [← two_mul, ht, zero_mul] at hab
    have ha : a = 0 := by simpa using hab.symm
    exact h0 (by simp [ha])
  · exact attach_columns hc univ (by rw [card_univ, hc, he]) (fun a _ _ => mem_univ a)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0c91e7185931c16e49abacae3dcb5d9a59479efd/reductions/Erdos85.erdos_85.R2.lean#L596-L625 (via LTS Wiki)
lemma pairs (K : Type) [Field K] [Fintype K] (ht : (2 : K) ≠ 0)
    (k : ℕ) (hk : 2 * k < Fintype.card K) :
    ∃ C : Finset K, C.card = 2 * k ∧ 0 ∉ C ∧ (∀ x ∈ C, -x ∈ C) ∧
      (C.image fun x => x * x).card ≤ k := by
  induction k with
  | zero => exact ⟨∅, by simp⟩
  | succ k ih =>
    obtain ⟨C, hc, h0, hneg, hi⟩ := ih (by omega)
    have hs : C.card < (univ.erase (0 : K)).card := by
      rw [card_erase_of_mem (mem_univ _), card_univ]
      omega
    obtain ⟨x, hx, hxc⟩ := exists_mem_notMem_of_card_lt_card hs
    have hx0 := ne_of_mem_erase hx
    have hnx : -x ≠ x := by
      intro heq
      apply mul_ne_zero ht hx0
      rw [two_mul, ← neg_add_cancel x]
      exact congrArg (fun t => t + x) heq.symm
    have hnc : -x ∉ C := fun h => hxc (by simpa using hneg _ h)
    refine ⟨insert x (insert (-x) C), ?_, ?_, ?_, ?_⟩
    · simp [hxc, hnc, hnx.symm, hc, Nat.mul_succ]
    · simp [h0, hx0, Ne.symm hx0]
    · intro y hy
      simp only [mem_insert] at hy ⊢
      rcases hy with rfl | rfl | h
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (neg_neg _)
      · exact Or.inr (Or.inr (hneg _ h))
    · rw [image_insert, image_insert, neg_mul_neg, insert_idem]
      exact (card_insert_le ..).trans (by omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0c91e7185931c16e49abacae3dcb5d9a59479efd/reductions/Erdos85.erdos_85.R2.lean#L629-L656 (via LTS Wiki)
lemma columns (K : Type) [Field K] [Fintype K] {d q : ℕ}
    (hq : Fintype.card K = q) (hd : d < q) :
    ∃ (C : Finset K) (E : Finset (K × K)),
      C.card = d ∧ 0 ∉ C ∧ E.card ≤ (if q % 2 = 0 then 0 else (d+1)/2) ∧
      ∀ x ∈ C, ∀ y, y + y = x * x → ((0 : K), -y) ∈ E := by
  by_cases ht : (2 : K) = 0
  · obtain ⟨C, hs, hc⟩ := exists_subset_card_eq (s := univ.erase (0 : K))
      (n := d) (by rw [card_erase_of_mem (mem_univ _), card_univ, hq]; omega)
    refine ⟨C, ∅, hc, fun h => (ne_of_mem_erase (hs h)) rfl, by simp, ?_⟩
    intro x hx y hy
    have hn := ne_of_mem_erase (hs hx)
    rw [← two_mul, ht, zero_mul] at hy
    exact (mul_ne_zero hn hn hy.symm).elim
  · have hn : q % 2 ≠ 0 := by
      intro h
      have he := FiniteField.even_card_iff_char_two (F := K) |>.mpr (hq.symm ▸ h)
      have h2 := CharP.cast_eq_zero K (ringChar K)
      rw [he, Nat.cast_ofNat] at h2
      exact ht h2
    obtain ⟨S, hs, h0, _, him⟩ := pairs K ht ((d+1)/2) (by omega)
    obtain ⟨C, hc, hc'⟩ := exists_subset_card_eq (s := S) (n := d) (by omega)
    let E := (S.image fun x => x * x).image (fun z => ((0 : K), -(z / 2)))
    refine ⟨C, E, hc', fun h => h0 (hc h), ?_, ?_⟩
    · rw [if_neg hn]
      exact card_image_le.trans him
    intro x hx y hy
    have hdiv : x * x / 2 = y := (div_eq_iff ht).mpr (by rw [mul_two, hy])
    exact mem_image.mpr ⟨x * x, mem_image_of_mem _ (hc hx), by simp [hdiv]⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0c91e7185931c16e49abacae3dcb5d9a59479efd/reductions/Erdos85.erdos_85.R2.lean#L660-L727 (via LTS Wiki)
lemma dense_columns {q n d : ℕ} (hp : IsPrimePow q) (hd : d < q) (hn : 0 < n)
    (hlo : d * q + (if q % 2 = 0 then 0 else (d+1)/2) ≤ n) (hhi : n ≤ q ^ 2) :
    d < Erdos85.f n := by
  classical
  obtain ⟨p, k, hp', hk, hpk⟩ := (isPrimePow_nat_iff q).mp hp
  let _ : Fact p.Prime := ⟨hp'⟩
  let K := GaloisField p k
  let _ : Fintype K := Fintype.ofFinite K
  have hc : Fintype.card K = q := by
    rw [← Nat.card_eq_fintype_card]
    exact (GaloisField.card p k hk.ne').trans hpk
  let G : SimpleGraph (K × K) := {
    Adj := fun x y => x ≠ y ∧ x.2 + y.2 = x.1 * y.1
    symm := ⟨fun {x y} h => ⟨h.1.symm, by simpa [add_comm, mul_comm] using h.2⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  have free : ¬ cycleGraph 4 ⊑ G := avoid_of_common G
    (fun h h1 h2 h3 h4 => affine_common h h1.2 h2.2 h3.2 h4.2)
  obtain ⟨C, E, hC, h0, hE, hr⟩ := columns K hc hd
  let B := (C ×ˢ (univ : Finset K)) ∪ E
  have hB : B.card ≤ n := calc
    _ ≤ (C ×ˢ (univ : Finset K)).card + E.card := card_union_le _ _
    _ ≤ n := by rw [card_product, card_univ, hC, hc]; omega
  have hu : n ≤ (univ : Finset (K × K)).card := by
    rw [card_univ, Fintype.card_prod, hc, ← sq]
    exact hhi
  obtain ⟨S, hBS, _, hS⟩ := exists_subsuperset_card_eq (subset_univ B) hB hu
  let e : Fin n ≃ S := (Fintype.equivFinOfCardEq (by simpa using hS)).symm
  let emb := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ S))
  let H := G.comap emb
  let _ : DecidableRel H.Adj := fun _ _ => Classical.propDecidable _
  let hom : H ↪g G := SimpleGraph.Embedding.comap emb _
  apply lt_threshold_iff.mpr
  refine ⟨H, fun h => free (h.trans ⟨hom.toCopy⟩), ?_⟩
  let _ : NeZero n := ⟨hn.ne'⟩
  apply H.le_minDegree_of_forall_le_degree
  intro v
  let x := emb v
  have exists_adj (t : C) :
      ∃ y : S, G.Adj x y.val ∧ (y.val.1 = t.val ∨ (y.val.1 = 0 ∧ t.val = x.1)) := by
    let z : K × K := (t.val, x.1 * t.val - x.2)
    by_cases he : x = z
    · have hx : x.1 = t.val := congrArg Prod.fst he
      have hy : x.2 = x.1 * t.val - x.2 := congrArg Prod.snd he
      have hx0 : x.1 ≠ 0 := fun h => h0 ((hx.symm.trans h) ▸ t.property)
      have hc' : (0, -x.2) ∈ S := hBS (mem_union_right _ (hr t t.property x.2
        (by rw [hx] at hy; linear_combination hy)))
      exact ⟨⟨_, hc'⟩, ⟨fun h => hx0 (congrArg Prod.fst h), by simp⟩, Or.inr ⟨rfl, hx.symm⟩⟩
    · have hz : z ∈ S := hBS (mem_union_left _ (mem_product.mpr ⟨t.property, mem_univ _⟩))
      exact ⟨⟨_, hz⟩, ⟨he, by dsimp [z]; ring⟩, Or.inl rfl⟩
  choose y hadj hcol using exists_adj
  let nb (t : C) : H.neighborSet v := ⟨e.symm (y t), by
    change G.Adj x (e (e.symm (y t))).val
    rw [e.apply_symm_apply]
    exact hadj t⟩
  have hi : Function.Injective nb := by
    intro a b hab
    have hh : (y a).val.1 = (y b).val.1 := by
      simpa [nb] using congrArg (fun u : H.neighborSet v => (e u.val).val.1) hab
    apply Subtype.ext
    rcases hcol a with ha | ⟨ha, he⟩ <;> rcases hcol b with hb | ⟨hb, hf⟩
    · exact ha.symm.trans (hh.trans hb)
    · exact (h0 ((ha.symm.trans (hh.trans hb)) ▸ a.property)).elim
    · exact (h0 ((hb.symm.trans (hh.symm.trans ha)) ▸ b.property)).elim
    · exact he.trans hf.symm
  calc
    d = Fintype.card C := by simp [hC]
    _ ≤ Fintype.card (H.neighborSet v) := Fintype.card_le_of_injective nb hi
    _ = H.degree v := H.card_neighborSet_eq_degree v

/-- A missing order is strictly below the start of every applicable strip.
The endpoint supplied by the new vertices also rules out overshooting the
square in the case q = d+1. -/
lemma field_ceiling {n d : ℕ} (hn : 0 < n) (hmiss : Erdos85.f n ≤ d)
    (hflat : ∀ j ≤ n + d + 2, Erdos85.f j ≤ d + 1)
    (q : ℕ) (hp : IsPrimePow q) (h : d < q) :
    n < d*q + (if q%2 = 0 then 0 else (d+1)/2) := by
  by_contra! low
  by_cases hi : n ≤ q^2
  · exact hmiss.not_gt (dense_columns hp h hn low hi)
  by_cases he : q = d + 1
  · have u := upper_strip (n := q^2+q) hp (by omega) le_rfl (Or.inr rfl)
    have := hflat (q^2+q) (by omega)
    omega
  · have hq : 0 < q^2 := pow_pos (by omega) _
    have l : (d+1)*q + (if q%2 = 0 then 0 else (d+2)/2) ≤ q^2 := by
      have hmul := Nat.mul_le_mul_right q (show d+1+1 ≤ q by omega)
      rw [Nat.succ_mul, ← sq] at hmul
      split <;> omega
    exact (hflat _ (by omega : q^2 ≤ n+d+2)).not_gt
      (dense_columns hp (show d+1 < q by omega) hq l le_rfl)

/-- Once the order is large, any missed degree must also be large. -/
lemma grows (D : ℕ) : ∃ N : ℕ, ∀ n ≥ N, ∀ d : ℕ,
    Erdos85.f n ≤ d → (∀ j ≤ n+d+2, Erdos85.f j ≤ d+1) → D ≤ d := by
  obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes (D+2)
  refine ⟨q^2, fun n hn d hm hf => ?_⟩
  have hq0 : 0 < q := by omega
  by_contra! h
  have hhi := field_ceiling ((pow_pos hq0 2).trans_le hn) hm hf q hp.isPrimePow (by omega)
  have hmul := Nat.mul_le_mul_right q (show d+1 ≤ q by omega)
  rw [Nat.succ_mul, ← sq] at hmul
  split at hhi <;> omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0c91e7185931c16e49abacae3dcb5d9a59479efd/reductions/Erdos85.erdos_85.R2.lean#L834-L839 (via LTS Wiki)
lemma positive_order {d i : ℕ} (hd : 0 < d) (h : d < Erdos85.f i) : 0 < i := by
  by_contra! hi
  obtain ⟨G, _, hg⟩ := lt_threshold_iff.mp h
  obtain rfl : i = 0 := by omega
  simp at hg
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0c91e7185931c16e49abacae3dcb5d9a59479efd/reductions/Erdos85.erdos_85.R1.H1.R1.lean#L41-L56 (via LTS Wiki)
lemma unique_common {V : Type*} (G : SimpleGraph V) (hG : ¬ cycleGraph 4 ⊑ G)
    {v x a b : V} (hvx : v ≠ x) (hva : G.Adj v a) (hxa : G.Adj x a)
    (hvb : G.Adj v b) (hxb : G.Adj x b) : a = b := by
  by_contra hab
  let p : Fin 4 → V := ![v, a, x, b]
  have hpair : ∀ i j : Fin 4, p i = p j → i = j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [p, hvx, hvx.symm, hab, Ne.symm hab,
      hva.ne, hva.ne.symm, hxa.ne, hxa.ne.symm, hvb.ne, hvb.ne.symm, hxb.ne, hxb.ne.symm]
  apply hG
  refine ⟨⟨⟨p, ?_⟩, fun {i j} => hpair i j⟩⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact hva | exact hva.symm | exact hxa | exact hxa.symm
    | exact hvb | exact hvb.symm | exact hxb | exact hxb.symm
    | exact False.elim ((by decide : ¬ _) hij)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0c91e7185931c16e49abacae3dcb5d9a59479efd/reductions/Erdos85.erdos_85.R1.H1.R1.lean#L58-L88 (via LTS Wiki)
lemma moore {j d : ℕ} (hj : 0 < j) (hd : d < Erdos85.f j) : d*(d-1)+1 ≤ j := by
  classical
  obtain ⟨G,hG,hmin⟩ := lt_threshold_iff.mp hd
  let v : Fin j := ⟨0,hj⟩
  let T := G.neighborFinset v
  let U (a : Fin j) := (G.neighborFinset a).erase v
  have du : (T : Set (Fin j)).PairwiseDisjoint U := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro x hxa hxb
    exact hab (unique_common G hG (ne_of_mem_erase hxa).symm
      ((G.mem_neighborFinset ..).mp ha) ((G.mem_neighborFinset ..).mp (mem_of_mem_erase hxa)).symm
      ((G.mem_neighborFinset ..).mp hb) ((G.mem_neighborFinset ..).mp (mem_of_mem_erase hxb)).symm)
  have hu : T.biUnion U ⊆ univ.erase v := by
    intro x hx
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp hx
    exact mem_erase.mpr ⟨ne_of_mem_erase ha,mem_univ _⟩
  have cardU (a) (ha : a ∈ T) : d-1 ≤ (U a).card := by
    have hv : v ∈ G.neighborFinset a := (G.mem_neighborFinset ..).mpr ((G.mem_neighborFinset ..).mp ha).symm
    have h := hmin.trans (G.minDegree_le_degree a)
    simpa only [U,card_erase_of_mem hv, G.card_neighborFinset_eq_degree] using Nat.sub_le_sub_right h 1
  have hv := hmin.trans (G.minDegree_le_degree v)
  have hv' : d ≤ T.card := by simpa [T] using hv
  have sum : d*(d-1) ≤ (univ.erase v).card := calc
    _ ≤ T.card*(d-1) := Nat.mul_le_mul_right _ hv'
    _ = ∑ _a ∈ T, (d-1) := by simp
    _ ≤ ∑ a ∈ T, (U a).card := sum_le_sum cardU
    _ = (T.biUnion U).card := (card_biUnion du).symm
    _ ≤ _ := card_le_card hu
  simp only [card_erase_of_mem (mem_univ v),card_univ,Fintype.card_fin] at sum
  omega

/-- Saturation of a union bound determines every size, and also rules out
overlap. Only the aggregate coverage and the number of sets are needed. -/
lemma saturate {X Y : Type} [DecidableEq Y] (s : Finset X) (B : X → Finset Y)
    {k r : ℕ} (hr : 0 < r) (hs : s.card ≤ k) (hb : ∀ x ∈ s, (B x).card ≤ r)
    (hu : k*r ≤ (s.biUnion B).card) :
    s.card = k ∧ (∀ a ∈ s, (B a).card = r) ∧ (s : Set X).PairwiseDisjoint B := by
  classical
  have hle := card_biUnion_le_card_mul s B r hb
  have hc := le_antisymm hs (Nat.le_of_mul_le_mul_right (hu.trans hle) hr)
  have one (a : X) (ha : a ∈ s) :
      (B a).card = r ∧ Disjoint (B a) ((s.erase a).biUnion B) := by
    have rest := card_biUnion_le_card_mul (s.erase a) B r
      (fun x hx => hb x (mem_of_mem_erase hx))
    have hsplit : s.biUnion B = B a ∪ (s.erase a).biUnion B := by
      exact (congrArg (fun t => t.biUnion B) (insert_erase ha)).symm.trans biUnion_insert
    have hsum := card_union_add_card_inter (B a) ((s.erase a).biUnion B)
    rw [← hsplit] at hsum
    have eq : k*r = (s.erase a).card*r + r := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, card_erase_add_one ha, hc]
    have := hb a ha
    exact ⟨by omega, disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))⟩
  refine ⟨hc, fun x hx => (one x hx).1, ?_⟩
  intro x hx y hy hxy
  exact Finset.disjoint_left.mpr fun z hz hz' =>
    Finset.disjoint_left.mp (one x hx).2 hz
      (mem_biUnion.mpr ⟨y, mem_erase.mpr ⟨hxy.symm, hy⟩, hz'⟩)

/-- Adjoin a new point to all low-degree vertices. Tightness of a scalar
coverage bound ensures just enough degree, with no four-cycle through it. -/
lemma from_coverage {i d k : ℕ} (hd : 2 ≤ d) (hk : d ≤ k)
    (G : SimpleGraph (Fin i)) (hf : ¬ cycleGraph 4 ⊑ G)
    (score : let S := univ.filter (fun x => G.degree x < d)
             S.card ≤ k ∧ k*(d-1) ≤ (S.biUnion (fun x => G.neighborFinset x)).card) :
    d < Erdos85.f (i+1) := by
  classical
  let S := univ.filter fun x => G.degree x < d
  have hb (x) (hx : x ∈ S) : (G.neighborFinset x).card ≤ d-1 := by
    have := (mem_filter.mp hx).2
    rw [card_neighborFinset_eq_degree]
    omega
  obtain ⟨hc, hh, sep⟩ := saturate S (fun x => G.neighborFinset x) (r := d-1) (by omega) score.1 hb score.2
  have uniq {x y z : Fin i} (hx : x ∈ S) (hy : y ∈ S)
      (hxz : G.Adj x z) (hyz : G.Adj y z) : x = y := by
    by_contra h
    exact Finset.disjoint_left.mp (sep hx hy h)
      ((G.mem_neighborFinset ..).mpr hxz) ((G.mem_neighborFinset ..).mpr hyz)
  let R : Option (Fin i) → Option (Fin i) → Prop
    | some x, some y => G.Adj x y
    | some x, none => x ∈ S
    | none, some y => y ∈ S
    | none, none => False
  let H : SimpleGraph (Option (Fin i)) := {
    Adj := R
    symm := by
      constructor
      rintro (_|x) (_|y) h
      · exact h
      · exact h
      · exact h
      · exact (show G.Adj x y from h).symm
    loopless := by
      constructor
      rintro (_|x) h
      · exact h
      · exact G.irrefl h }
  have free : ¬ cycleGraph 4 ⊑ H := by
    apply avoid_of_common
    rintro (_|x) (_|y) (_|a) (_|b) hxy ha hb' ha' hb'' <;>
      simp [H, R, ne_eq] at hxy ha hb' ha' hb'' ⊢
    · exact uniq ha ha' hb'.symm hb''.symm
    · exact uniq hb' hb'' ha.symm ha'.symm
    · exact hxy (uniq ha hb' ha' hb'')
    · exact hxy (uniq ha' hb'' ha hb')
    · exact unique_common G hf hxy ha hb' ha' hb''
  let e := (Fintype.equivFinOfCardEq (show Fintype.card (Option (Fin i)) = i+1 by simp)).symm
  let J := H.comap e
  let iso : J ≃g H := SimpleGraph.Iso.comap e H
  apply lt_threshold_iff.mpr
  refine ⟨J, fun h => free (h.trans ⟨iso.toCopy⟩), ?_⟩
  apply J.le_minDegree_of_forall_le_degree
  intro v
  have aux (T : Finset (Option (Fin i))) (hT : d ≤ T.card)
      (hA : ∀ y ∈ T, H.Adj (e v) y) : d ≤ J.degree v := by
    let u (t : T) : J.neighborSet v := ⟨e.symm t.val, by
      change H.Adj (e v) (e (e.symm t.val))
      rw [e.apply_symm_apply]
      exact hA t t.property⟩
    have hi : Function.Injective u := by
      intro a b h
      exact Subtype.ext (e.symm.injective (congrArg Subtype.val h))
    rw [← J.card_neighborSet_eq_degree]
    exact hT.trans ((Fintype.card_coe T).symm.trans_le (Fintype.card_le_of_injective u hi))
  cases he : e v with
  | none =>
    apply aux (S.image some)
    · rw [card_image_of_injective _ (Option.some_injective _), hc]
      exact hk
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      rw [he]
      exact hx
  | some x =>
    let T := (G.neighborFinset x).image some
    have hT : T.card = G.degree x := by
      dsimp [T]
      rw [ card_image_of_injective _ (Option.some_injective _),
        card_neighborFinset_eq_degree]
    have hA : ∀ y ∈ T, H.Adj (e v) y := by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
      rw [he]
      exact (G.mem_neighborFinset ..).mp hz
    by_cases hx : x ∈ S
    · apply aux (insert none T)
      · have hh' := hh x hx
        rw [card_neighborFinset_eq_degree] at hh'
        rw [card_insert_of_notMem (by simp [T]), hT, hh']
        omega
      · intro y hy
        rcases mem_insert.mp hy with rfl | hy
        · rw [he]; exact hx
        · exact hA y hy
    · have hdeg : d ≤ G.degree x := le_of_not_gt (fun h => hx (mem_filter.mpr ⟨mem_univ _, h⟩))
      exact aux T (hT.symm ▸ hdeg) hA

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0c91e7185931c16e49abacae3dcb5d9a59479efd/reductions/Erdos85.erdos_85.R2.lean#L327-L340 (via LTS Wiki)
lemma link_even {M : ℕ} (G : SimpleGraph (Fin M))
    (hG : ¬ cycleGraph 4 ⊑ G) (v : Fin M) (triangles : ∀ a, G.Adj v a → ∃ x, G.Adj v x ∧ G.Adj x a)
    : Even (G.degree v) := by
  classical
  let L := G.induce (G.neighborSet v)
  have unit (a : G.neighborSet v) : L.degree a = 1 := by
    apply degree_eq_one_iff_existsUnique_adj.mpr
    obtain ⟨x, hvx, hxa⟩ := triangles a a.property
    refine ⟨⟨x, hvx⟩, hxa.symm, ?_⟩
    intro y hy
    exact Subtype.ext (unique_common G hG (G.ne_of_adj a.property) y.property hy hvx hxa.symm)
  have hsum := L.sum_degrees_eq_twice_card_edges
  rw [← G.card_neighborSet_eq_degree v]
  exact ⟨L.edgeFinset.card, by simpa [unit, two_mul] using hsum⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0c91e7185931c16e49abacae3dcb5d9a59479efd/reductions/Erdos85.erdos_85.R2.lean#L412-L474 (via LTS Wiki)
lemma regular_below {j d : ℕ}
    (G : SimpleGraph (Fin j)) (hG : ¬ cycleGraph 4 ⊑ G) (hmin : d ≤ G.minDegree)
    (hs : j < d ^ 2 ∨ j = d ^ 2 ∧ Even d) :
    G.IsRegularOfDegree d := by
  intro v
  have hj : 0 < j := Nat.zero_lt_of_lt v.isLt
  have hd : 2 ≤ d := by
    by_contra! hb
    interval_cases d <;> norm_num at hs <;> omega
  have hv : d ≤ G.degree v := hmin.trans (G.minDegree_le_degree v)
  by_contra hn
  let T := G.neighborFinset v
  let U (a : Fin j) := (G.neighborFinset a).erase v
  have du : (T : Set (Fin j)).PairwiseDisjoint U := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro x hxa hxb
    exact hab (unique_common G hG (ne_of_mem_erase hxa).symm
      ((G.mem_neighborFinset ..).mp ha) ((G.mem_neighborFinset ..).mp (mem_of_mem_erase hxa)).symm
      ((G.mem_neighborFinset ..).mp hb) ((G.mem_neighborFinset ..).mp (mem_of_mem_erase hxb)).symm)
  have hu : T.biUnion U ⊆ univ.erase v := by
    intro x hx
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp hx
    exact mem_erase.mpr ⟨ne_of_mem_erase ha,mem_univ _⟩
  have cardU (a) (ha : a ∈ T) : d-1 ≤ (U a).card := by
    have hv : v ∈ G.neighborFinset a := (G.mem_neighborFinset ..).mpr ((G.mem_neighborFinset ..).mp ha).symm
    have h := hmin.trans (G.minDegree_le_degree a)
    simpa only [U,card_erase_of_mem hv, G.card_neighborFinset_eq_degree] using Nat.sub_le_sub_right h 1
  have hv' : d + 1 ≤ T.card := by
    rw [show T = G.neighborFinset v from rfl, card_neighborFinset_eq_degree]
    omega
  have hmul : (d+1) * (d-1) + 1 = d ^ 2 := by
    rw [Nat.mul_sub_left_distrib, mul_one, add_mul, one_mul, sq]
    have : 1 ≤ d * d := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  have hsize : (d+1) * (d-1) ≤ (T.biUnion U).card := calc
    _ ≤ T.card * (d-1) := Nat.mul_le_mul_right _ hv'
    _ = ∑ _a ∈ T, (d-1) := by simp
    _ ≤ ∑ a ∈ T, (U a).card := sum_le_sum cardU
    _ = (T.biUnion U).card := (card_biUnion du).symm
  have hcard : (univ.erase v).card = j - 1 := by simp
  have hbound := card_le_card hu
  have hj' : j = d ^ 2 := by omega
  have hpar := (hs.resolve_left (by omega)).2
  have heq : T.biUnion U = univ.erase v := eq_of_subset_of_card_le hu (by omega)
  have hdeg : G.degree v = d + 1 := by
    by_contra hb
    have he : d + 1 < T.card := by simpa [T] using (show d + 1 < G.degree v by omega)
    have ht := Nat.mul_lt_mul_of_pos_right he (show 0 < d - 1 by omega)
    have hl : T.card * (d-1) ≤ (T.biUnion U).card := by
      rw [card_biUnion du]
      simpa using sum_le_sum cardU
    omega
  have ht : Even (G.degree v) := by
    apply link_even G hG v
    intro u hu'
    have hm : u ∈ T.biUnion U := by rw [heq]; simp [hu'.ne.symm]
    obtain ⟨x, hx, hm⟩ := mem_biUnion.mp hm
    exact ⟨x, (G.mem_neighborFinset ..).mp hx,
      (G.mem_neighborFinset ..).mp (mem_of_mem_erase hm)⟩
  rw [hdeg, Nat.even_iff] at ht
  rw [Nat.even_iff] at hpar
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0c91e7185931c16e49abacae3dcb5d9a59479efd/reductions/Erdos85.erdos_85.R2.lean#L476-L486 (via LTS Wiki)
lemma unmatched {n d : ℕ} (G : SimpleGraph (Fin n)) (hf : ¬ cycleGraph 4 ⊑ G)
    (h : G.IsRegularOfDegree d) (hod : Odd d) (u : Fin n) :
    ∃ x, G.Adj u x ∧ ∀ y, G.Adj x y → ¬ G.Adj u y := by
  by_contra! hh
  have he : Even (G.degree u) := by
    apply link_even G hf u
    intro x hx
    obtain ⟨y, hxy, huy⟩ := hh x hx
    exact ⟨y, huy, hxy.symm⟩
  rw [h u] at he
  exact Nat.not_even_iff_odd.mpr hod he

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0c91e7185931c16e49abacae3dcb5d9a59479efd/reductions/Erdos85.erdos_85.R2.lean#L491-L523 (via LTS Wiki)
lemma far_vertex {n d : ℕ} (G : SimpleGraph (Fin n)) (hf : ¬ cycleGraph 4 ⊑ G)
    (h : G.IsRegularOfDegree d) (hod : Odd d)
    (v u w : Fin n) (hvu : G.Adj v u) (hvw : G.Adj v w) (huw : G.Adj u w) :
    ∃ y, y ≠ v ∧ ¬ G.Adj v y ∧ ∀ z, G.Adj v z → ¬ G.Adj y z := by
  by_contra! hnear
  obtain ⟨x, hux, hnone⟩ := unmatched G hf h hod u
  have hxv : x ≠ v := fun he => hnone w (by rw [he]; exact hvw) huw
  have hnv : ¬ G.Adj x v := fun e => hnone v e hvu.symm
  have witness (y : G.neighborSet x) :
      ∃ z : (G.neighborFinset v).erase u, G.Adj y.val z.val := by
    have hy : G.Adj x y.val := y.property
    have hyne : y.val ≠ v := fun he => hnv (he ▸ hy)
    have hw' : ∃ z, G.Adj v z ∧ G.Adj y.val z := by
      by_cases e : G.Adj v y.val
      · have he : y.val = u := unique_common G hf hxv hy e hux.symm hvu
        exact ⟨w, hvw, he.symm ▸ huw⟩
      · exact hnear y.val hyne e
    obtain ⟨z, hvz, hyz⟩ := hw'
    have hzu : z ≠ u := fun hz => hnone y.val hy (hz ▸ hyz.symm)
    exact ⟨⟨z, mem_erase.mpr ⟨hzu, (G.mem_neighborFinset ..).mpr hvz⟩⟩, hyz⟩
  choose f hfa using witness
  have hinj : Function.Injective f := by
    intro y z hyz
    have hvf := (G.mem_neighborFinset ..).mp (mem_of_mem_erase (f z).property)
    have hxy : G.Adj y.val (f z).val := hyz ▸ hfa y
    exact Subtype.ext (unique_common G hf
      (show x ≠ (f z).val from fun he => hnv (he.symm ▸ hvf.symm))
      y.property hxy.symm z.property (hfa z).symm)
  have hcard := Fintype.card_le_of_injective f hinj
  rw [G.card_neighborSet_eq_degree, Fintype.card_coe, card_erase_of_mem
    ((G.mem_neighborFinset ..).mpr hvu), G.card_neighborFinset_eq_degree, h x, h v] at hcard
  rw [Nat.odd_iff] at hod
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0c91e7185931c16e49abacae3dcb5d9a59479efd/reductions/Erdos85.erdos_85.R2.lean#L525-L594 (via LTS Wiki)
lemma odd_range {n d : ℕ} (G : SimpleGraph (Fin n)) (hf : ¬ cycleGraph 4 ⊑ G)
    (h : G.IsRegularOfDegree d) (hod : Odd d) (hs : n < d ^ 2) (v : Fin n) :
    d * (d - 1) + 4 ≤ n ∧ Even n ∧
    ∃ y, y ≠ v ∧ ¬ G.Adj v y ∧ ∀ z, G.Adj v z → ¬ G.Adj y z := by
  have hp : 0 < d := hod.pos
  let T := G.neighborFinset v
  let U (a : Fin n) := (G.neighborFinset a).erase v
  let B := T.biUnion U
  have du : (T : Set (Fin n)).PairwiseDisjoint U := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro x hxa hxb
    exact hab (unique_common G hf (ne_of_mem_erase hxa).symm
      ((G.mem_neighborFinset ..).mp ha) ((G.mem_neighborFinset ..).mp (mem_of_mem_erase hxa)).symm
      ((G.mem_neighborFinset ..).mp hb) ((G.mem_neighborFinset ..).mp (mem_of_mem_erase hxb)).symm)
  have hT : T.card = d := (G.card_neighborFinset_eq_degree v).trans (h v)
  have hB : B.card = d * (d - 1) := by
    rw [show B = T.biUnion U from rfl, card_biUnion du]
    have hu (a : Fin n) (ha : a ∈ T) : (U a).card = d - 1 := by
      have hv : v ∈ G.neighborFinset a :=
        (G.mem_neighborFinset ..).mpr ((G.mem_neighborFinset ..).mp ha).symm
      simp [U, card_erase_of_mem hv, h a]
    rw [sum_congr (s₂ := T) (g := fun _ => d - 1) rfl hu]
    simp [hT]
  have htri : (T ∩ B).Nonempty := by
    by_contra hno
    have hh := card_le_univ (T ∪ B)
    rw [card_union_of_disjoint (disjoint_iff_inter_eq_empty.mpr
        (not_nonempty_iff_eq_empty.mp hno)), hT, hB, Fintype.card_fin] at hh
    have hsq : d ^ 2 = d * (d - 1) + d := by
      nth_rw 1 [sq]
      calc
        d * d = d * (d - 1 + 1) := by rw [Nat.sub_add_cancel hp]
        _ = _ := by ring
    omega
  obtain ⟨u, hu⟩ := htri
  obtain ⟨hvu, hub⟩ := mem_inter.mp hu
  obtain ⟨w, hvw, hw⟩ := mem_biUnion.mp hub
  obtain ⟨y, hyv, hvy, hy⟩ := far_vertex G hf h hod v u w
    ((G.mem_neighborFinset ..).mp hvu) ((G.mem_neighborFinset ..).mp hvw)
    ((G.mem_neighborFinset ..).mp (mem_of_mem_erase hw)).symm
  have he : Even n := by
    have he' : Even (n * d) := by
      refine ⟨G.edgeFinset.card, ?_⟩
      simpa [show ∀ a, G.degree a = d from h, two_mul] using G.sum_degrees_eq_twice_card_edges
    exact (Nat.even_mul.mp he').resolve_right (Nat.not_even_iff_odd.mpr hod)
  refine ⟨?_, he, y, hyv, hvy, hy⟩
  obtain ⟨x, hvx, hx⟩ := unmatched G hf h hod v
  have hxy : x ≠ y := fun heq => hvy (heq ▸ hvx)
  have hxB : x ∉ B := by
    intro e
    obtain ⟨a, ha, hax⟩ := mem_biUnion.mp e
    exact hx a ((G.mem_neighborFinset ..).mp (mem_of_mem_erase hax)).symm
      ((G.mem_neighborFinset ..).mp ha)
  have hyB : y ∉ B := by
    intro e
    obtain ⟨a, ha, hay⟩ := mem_biUnion.mp e
    exact hy a ((G.mem_neighborFinset ..).mp ha)
      ((G.mem_neighborFinset ..).mp (mem_of_mem_erase hay)).symm
  have hvB : v ∉ B := by simp [B, U]
  have hc := card_le_univ (insert x (insert y (insert v B)))
  rw [card_insert_of_notMem (by simp [hxy, hvx.ne.symm, hxB]),
    card_insert_of_notMem (by simp [hyv, hyB]), card_insert_of_notMem hvB, hB,
    Fintype.card_fin] at hc
  have hev : Even (d * (d - 1)) := Nat.even_mul.mpr (Or.inr (by
    rw [Nat.even_iff]
    rw [Nat.odd_iff] at hod
    omega))
  rw [Nat.even_iff] at he hev
  omega

/-- Deleting one vertex of a regular witness gives exactly d exceptional
rows. Their open neighborhoods occupy d(d-1) distinct vertices. -/
lemma puncture {m d : ℕ} (hd : 0 < d) (G : SimpleGraph (Fin (m+1)))
    (hf : ¬ cycleGraph 4 ⊑ G) (hr : G.IsRegularOfDegree d) :
    ∃ H : SimpleGraph (Fin m), ¬ cycleGraph 4 ⊑ H ∧
      (∀ x, H.degree x = d-1 ∨ H.degree x = d) ∧
      let S := univ.filter fun x => H.degree x < d
      S.card = d ∧ (S.biUnion fun x => H.neighborFinset x).card = d*(d-1) := by
  classical
  let H := G.comap (Fin.succEmb m)
  let em : H ↪g G := SimpleGraph.Embedding.comap (Fin.succEmb m) G
  let S := univ.filter fun x => H.degree x < d
  have nb (a : Fin m) : (H.neighborFinset a).map (Fin.succEmb m) =
      (G.neighborFinset a.succ).erase 0 := by
    ext x
    rw [mem_map, mem_erase, mem_neighborFinset]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨Fin.succ_ne_zero _, (H.mem_neighborFinset ..).mp hy⟩
    · rintro ⟨hne, hx⟩
      obtain ⟨y, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hne
      exact ⟨y, (H.mem_neighborFinset ..).mpr hx, rfl⟩
  have row (x : Fin m) : H.degree x = if G.Adj 0 x.succ then d-1 else d := by
    rw [← card_neighborFinset_eq_degree, ← card_map (Fin.succEmb m), nb]
    split
    next h =>
      rw [card_erase_of_mem ((G.mem_neighborFinset ..).mpr h.symm),
        card_neighborFinset_eq_degree, hr]
    next h =>
      rw [erase_eq_of_notMem (fun e => h ((G.mem_neighborFinset ..).mp e).symm),
        card_neighborFinset_eq_degree, hr]
  have low (x : Fin m) : x ∈ S ↔ G.Adj 0 x.succ := by
    simp only [S, mem_filter, mem_univ, true_and, row]
    by_cases h : G.Adj 0 x.succ <;> simp [h]
    omega
  have mapS : S.map (Fin.succEmb m) = G.neighborFinset 0 := by
    ext x
    rw [mem_map, mem_neighborFinset]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (low y).mp hy
    · intro hx
      obtain ⟨y, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hx.ne.symm
      exact ⟨y, (low y).mpr hx, rfl⟩
  have hs : S.card = d := by
    rw [← card_map (Fin.succEmb m), mapS, card_neighborFinset_eq_degree, hr]
  have sep : (S : Set (Fin m)).PairwiseDisjoint (fun a => H.neighborFinset a) := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hax : G.Adj a.succ x.succ := (H.mem_neighborFinset ..).mp hx
    have hbx : G.Adj b.succ x.succ := (H.mem_neighborFinset ..).mp hy
    exact hab ((Fin.succEmb m).injective (unique_common G hf (Fin.succ_ne_zero x).symm
      ((low a).mp ha) hax.symm ((low b).mp hb) hbx.symm))
  refine ⟨H, fun h => hf (h.trans ⟨em.toCopy⟩), ?_, hs, ?_⟩
  · intro x
    by_cases hx : G.Adj 0 x.succ
    · exact Or.inl ((row x).trans (if_pos hx))
    · exact Or.inr ((row x).trans (if_neg hx))
  · change (S.biUnion fun a => H.neighborFinset a).card = _
    rw [card_biUnion sep]
    have hrow (x : Fin m) (hx : x ∈ S) : (H.neighborFinset x).card = d-1 := by
      rw [card_neighborFinset_eq_degree, row, if_pos ((low x).mp hx)]
    rw [sum_congr (s₂ := S) (g := fun _ => d-1) rfl hrow]
    simp [hs]

/-- Choose r complete pairs in one nonzero column in characteristic two. -/
lemma paired_points {K : Type} [Field K] [Fintype K] (ht : (2 : K) = 0)
    {t : K} (ht0 : t ≠ 0) (r : ℕ) (hr : 2*r ≤ Fintype.card K) :
    ∃ P : Finset K, P.card = 2*r ∧ ∀ b ∈ P, t*t-b ∈ P := by
  induction r with
  | zero => exact ⟨∅, by simp⟩
  | succ r ih =>
    obtain ⟨P, hp, closed⟩ := ih (by omega)
    obtain ⟨b, _, hb⟩ := exists_mem_notMem_of_card_lt_card
      (show P.card < (univ : Finset K).card by rw [card_univ]; omega)
    have hne : t*t-b ≠ b := by
      intro h
      have hx : t*t = b+b := sub_eq_iff_eq_add.mp h
      rw [← two_mul, ht, zero_mul] at hx
      exact mul_ne_zero ht0 ht0 hx
    have hnb : t*t-b ∉ P := fun h => hb (by simpa using closed _ h)
    refine ⟨insert b (insert (t*t-b) P), ?_, ?_⟩
    · simp [hne.symm, hb, hnb, hp, Nat.mul_succ]
    · intro x hx
      simp only [mem_insert] at hx ⊢
      rcases hx with rfl | rfl | h
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (sub_sub_cancel _ _)
      · exact Or.inr (Or.inr (closed _ h))

/-- Add m points outside the full columns. If m is odd, use one point
in column zero incident to a point in the partial column. The construction
requires a nonempty pair for this last operation and skips m = 1. -/
lemma extra_points {K : Type} [Field K] [Fintype K] (ht : (2 : K) = 0)
    (C : Finset K) (hz : 0 ∉ C) (m : ℕ)
    (hm : m+C.card < Fintype.card K) (hne : m ≠ 1) :
    ∃ E : Finset (K × K), E.card = m ∧ (∀ x ∈ E, x.1 ∉ C) ∧
      ∀ x ∈ E, ∃ y ∈ E, x ≠ y ∧ x.2+y.2 = x.1*y.1 := by
  classical
  by_cases hm0 : m = 0
  · exact ⟨∅, by simp [hm0]⟩
  obtain ⟨t, htu, htc⟩ := exists_mem_notMem_of_card_lt_card
    (show C.card < (univ.erase (0 : K)).card by
      rw [card_erase_of_mem (mem_univ _), card_univ]; omega)
  have ht0 := ne_of_mem_erase htu
  obtain ⟨P, hP, pair⟩ := paired_points ht ht0 (m/2) (by omega)
  let A := P.image (fun b => (t,b))
  have hA : A.card = 2*(m/2) := by
    exact (card_image_of_injective P (show Function.Injective (fun b : K => (t,b)) from
      fun _ _ h => congrArg Prod.snd h)).trans hP
  have col (x) (hx : x ∈ A) : x.1 = t := by
    obtain ⟨b, _, rfl⟩ := mem_image.mp hx
    rfl
  have avoid (x) (hx : x ∈ A) : x.1 ∉ C := by rw [col x hx]; exact htc
  have mate (x) (hx : x ∈ A) : ∃ y ∈ A, x ≠ y ∧ x.2+y.2=x.1*y.1 := by
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
    refine ⟨(t,t*t-b), mem_image_of_mem (fun b => (t,b)) (pair _ hb), ?_, by dsimp; ring⟩
    intro e
    have eq : t*t = b+b := sub_eq_iff_eq_add.mp (congrArg Prod.snd e.symm)
    rw [← two_mul, ht, zero_mul] at eq
    exact mul_ne_zero ht0 ht0 eq
  by_cases he : m%2 = 0
  · exact ⟨A, by omega, avoid, mate⟩
  obtain ⟨b, hb⟩ := card_pos.mp (show 0 < P.card by omega)
  have h0 : (0,b) ∉ A := fun h => ht0 (col (0,b) h).symm
  refine ⟨insert (0,b) A, by rw [card_insert_of_notMem h0]; omega, ?_, ?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl | h
    · exact hz
    · exact avoid _ h
  · intro x hx
    rcases mem_insert.mp hx with rfl | h
    · refine ⟨(t,b), mem_insert_of_mem (mem_image_of_mem (fun b => (t,b)) hb),
        fun e => ht0 (congrArg Prod.fst e.symm), ?_⟩
      change b+b = 0*t
      rw [← two_mul, ht, zero_mul, zero_mul]
    · obtain ⟨y, hy, had⟩ := mate _ h
      exact ⟨y, mem_insert_of_mem hy, had⟩

/-- The shorter even-field strip. Its first order is (d-1)(q+1). -/
lemma binary_strip {q d m : ℕ} (hp : IsPrimePow q) (he : q%2 = 0)
    (hd : 2 ≤ d) (hm : m+d ≤ q) (hne : m ≠ 1) :
    d < Erdos85.f ((d-1)*(q+1)+m) := by
  classical
  obtain ⟨p, k, hp', hk, hpk⟩ := (isPrimePow_nat_iff q).mp hp
  let _ : Fact p.Prime := ⟨hp'⟩
  let K := GaloisField p k
  let _ : Fintype K := Fintype.ofFinite K
  have hc : Fintype.card K = q := by
    rw [← Nat.card_eq_fintype_card]
    exact (GaloisField.card p k hk.ne').trans hpk
  have hch := (FiniteField.even_card_iff_char_two (F := K)).mpr (hc.symm ▸ he)
  have ht := @CharP.cast_eq_zero K _ (ringChar K) (ringChar.charP K)
  rw [hch, Nat.cast_ofNat] at ht
  obtain ⟨C, hsub, hC⟩ := exists_subset_card_eq (s := univ.erase (0 : K))
    (n := d-1) (by rw [card_erase_of_mem (mem_univ _), card_univ, hc]; omega)
  have hz : 0 ∉ C := fun h => ne_of_mem_erase (hsub h) rfl
  obtain ⟨E, hE, out, pair⟩ := extra_points ht C hz m (by omega) hne
  let B := C ×ˢ (univ : Finset K)
  have sep : Disjoint B E := Finset.disjoint_left.mpr fun x hb hx =>
    out x hx (mem_product.mp hb).1
  have hh : 0 < d-1 := by omega
  apply lower_columns ht (by omega : d ≤ Fintype.card K) C (by omega) hz (B ∪ E) (by positivity)
  · rw [card_union_of_disjoint sep, show B = C ×ˢ (univ : Finset K) by rfl,
      card_product, hC, card_univ, hc, hE]
    ring
  · exact fun _ h _ => mem_union_left _ (mem_product.mpr ⟨h, mem_univ _⟩)
  · intro x hx hxc
    have hxe := (mem_union.mp hx).resolve_left (fun h => hxc (mem_product.mp h).1)
    obtain ⟨y, hy, adj⟩ := pair x hxe
    exact ⟨y, mem_union_right _ hy, out _ hy, adj⟩

/-- For q even the previous field bound covers n ≥ d*q. Below it,
only the first skipped order can survive at or above the new threshold.
Using the same construction at degree d+1 eliminates that exception
whenever q ≤ d+2. -/
lemma sharpen {n d : ℕ} (hn : 0 < n) (hd : 2 ≤ d) (hm : Erdos85.f n ≤ d)
    (hf : ∀ j ≤ n+d+2, Erdos85.f j ≤ d+1)
    (q : ℕ) (hp : IsPrimePow q) (h : d < q) :
    if q%2 = 0 then
      n < (d-1)*(q+1) ∨ (n = (d-1)*(q+1)+1 ∧ d+2 < q)
    else n < d*q+(d+1)/2 := by
  have hu := field_ceiling hn hm hf q hp h
  split
  next he =>
    rw [if_pos he, add_zero] at hu
    have hq : (d-1)*(q+1)+(q+1) = d*(q+1) := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    have lower := binary_strip (d := d+1) (m := 0) hp he (by omega) (by omega) (by decide)
    rw [Nat.add_sub_cancel, add_zero] at lower
    have small : n+d+2 < d*(q+1) := by
      by_contra! hle
      exact (hf _ hle).not_gt lower
    by_cases lo : n < (d-1)*(q+1)
    · exact Or.inl lo
    right
    have h1 : n = (d-1)*(q+1)+1 := by
      by_contra hne
      let m := n-(d-1)*(q+1)
      have hsum : (d-1)*(q+1)+m = n := by dsimp [m]; omega
      have hl := binary_strip (d := d) (m := m) hp he hd (by omega) (by omega)
      rw [hsum] at hl
      exact hm.not_gt hl
    exact ⟨h1, by omega⟩
  next he => simpa [he] using hu

lemma forced_gap {d i : ℕ} (hd : 2 ≤ d) (hm : Erdos85.f (i+1) ≤ d)
    (band : d^2 < i+1 ∨ d^2 = i+1 ∧ Odd d) (hp : IsPrimePow d) :
    i+1 ≠ d^2+d ∧ (Even d → d^2+d < i+1) := by
  constructor
  · intro h
    exact hm.not_gt (upper_strip hp (by omega) h.le (Or.inr h))
  · intro he
    have hlt := band.resolve_right (fun h => (Nat.not_even_iff_odd.mpr h.2) he)
    by_contra! hu
    exact hm.not_gt (upper_strip hp hlt hu (Or.inl (Nat.even_iff.mp he)))

theorem main : H1 → H2 → H3 → OMA.R_Erdos85_erdos_85_R1.H1 := by
  rintro ⟨D₁, oddloss⟩ ⟨D₂, regular⟩ ⟨D₃, outside⟩
  obtain ⟨N, hN⟩ := grows (max 2 (max D₁ (max D₂ D₃)))
  refine ⟨N, fun n hn d hearlier flat => lt_threshold_iff.mp ?_⟩
  by_contra! hm
  have hD := hN n hn d hm flat
  have hd : 2 ≤ d := by omega
  obtain ⟨i, hi, ⟨G, hf, hg⟩, miss⟩ := drop_witness hearlier hm
  have att : d < Erdos85.f i := lt_threshold_iff.mpr ⟨G, hf, hg⟩
  have pos := positive_order (by omega : 0 < d) att
  have low := moore pos att
  by_cases band : d^2 < i+1 ∨ d^2 = i+1 ∧ Odd d
  · have flat' (j) (hj : j ≤ i+d+3) := flat j (by omega)
    obtain ⟨H, free, hs⟩ := outside d (by omega) i band ⟨G, hf, hg⟩ flat'
      (sharpen (Nat.succ_pos i) hd miss (fun j hj => flat j (by omega)))
      (forced_gap hd miss band)
    let S := univ.filter fun x => H.degree x < d
    exact miss.not_gt (from_coverage hd (le_max_left d S.card) H free
      ⟨le_max_right .., hs⟩)
  have hs : i < d^2 := by omega
  have reg := regular_below G hf hg (Or.inl hs)
  by_cases ev : Even d
  · obtain ⟨H, free, score⟩ := regular d (by omega) ev i low hs ⟨G, hf, reg⟩
    exact miss.not_gt (from_coverage hd le_rfl H free score)
  have od := Nat.not_even_iff_odd.mp ev
  obtain ⟨bound, parity, _⟩ := odd_range G hf reg od hs ⟨0, pos⟩
  have oddSq : Odd (d^2) := od.pow
  have hne : d^2 ≠ i+1 := fun e => band (Or.inr ⟨e, od⟩)
  rw [Nat.even_iff] at parity
  rw [Nat.odd_iff] at oddSq
  cases i with
  | zero => omega
  | succ m =>
    obtain ⟨H, free, rows, hc, hu⟩ := puncture (by omega : 0 < d) G hf reg
    exact (oddloss d (by omega) od m (by rw [Nat.odd_iff]; omega)
      (by omega) (by omega) H free rows hc).ne hu

end OMA.R_Erdos85_erdos_85_R1_H1_R2
