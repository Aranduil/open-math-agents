import OMAReductions.R_arxiv_2509_02841_c2_R2

-- Credit: @Aranduil
-- Source: https://arxiv.org/abs/2509.02841v3
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/420554
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/420586

/-!
A first obstruction in the triangular system for strong tableaux.

The parent reduction supplies the rectangle and colour-mixing lemmas.

H1 asks for simultaneous integral coordinates on each fixed-exterior
slice, including their compatibility with saturated cuts. The expansion
is a statement of equality. No sign requirement on its coefficients is
part of H1.

H2 concerns only a graph with a palette and a fixed inversion number.
All its counts are natural numbers. Order the profiles by their sum of
prefix sums. At a hypothetical first failure, every profile of larger
score has already paid for its matched colourings. Can the non-initial
row choices coming from those larger profiles fit inside the unmatched
colourings of the current profile?

The reduction first removes the exterior, preserving inversions up to
a constant. It uses induction on palette size, then descending induction
on the score. The former handles saturated cuts by the rectangle lemma
of the parent. The latter is what permits nonnegative inputs in H2,
even though at the start all elementary coordinates may be signed.
-/

namespace OMA.R_arxiv_2509_02841_c2_R2_H2_R1

open OMA.S_arxiv_2509_02841_c2 OMA.R_arxiv_2509_02841_c2_R2
open Finset
open scoped Classical

def H1 : Prop :=
  ∀ n : ℕ,
  let P := Fin n →₀ ℕ
  let J := Finset (Fin n)
  let N := fun (d : P) (I : J) (T : P → ℤ) =>
    ∀ (m : ℕ) (b : Fin m → ℕ), (∀ r, b r ≤ I.card) →
    (∑ f : Fin m → J with ∀ r, f r ⊆ I ∧ (f r).card = b r,
      T (∑ r, ∑ i ∈ f r, Finsupp.single i 1)) =
    if ∀ i ∈ I, (univ.filter fun r => (I.filter (· < i)).card < b r).card = d i then 1 else 0
  ∃ u : P → J → P → ℤ,
  (∀ d I, N d I (u d I)) ∧
  ∀ (V : Type) [PartialOrder V] [Fintype V] (e : V ≃ Fin n),
  IsNaturalUnitIntervalOrder e → ∀ k : ℕ,
  let X := {c : V → Fin n // (∀ x y, Incomparable x y → c x ≠ c y) ∧ coloringInv e c = k}
  let C := fun (c : X) => ∑ x, Finsupp.single (c.val x) (1 : ℕ)
  let W := fun (K : J) (c : X) =>
    ∑ x with c.val x ∈ K, Finsupp.single (c.val x) (1 : ℕ)
  ∀ I : J, Set.OrdConnected (I : Set (Fin n)) →
  ∀ a : X, let S := univ.filter fun c : X =>
    ∀ x, a.val x = c.val x ∨ (a.val x ∈ I ∧ c.val x ∈ I)
  let Rows := fun z : P => univ.filter fun f : Fin n → J =>
    ∀ r, f r ⊆ I ∧ (f r).card = (I.filter fun i => r.val < z i).card
  let total := fun f : Fin n → J => ∑ r, ∑ i ∈ f r, Finsupp.single i (1 : ℕ)
  let score := fun z : P => ∑ j ∈ I, ∑ i ∈ I.filter (· ≤ j), z i
  let B := fun y z => ((Rows z).filter fun f => total f = y).card
  (∃ D : Finset P, (∀ z, z ∈ D ↔ (∀ i ∉ I, z i = 0) ∧ AntitoneOn z (I : Set (Fin n)) ∧
    (∑ i ∈ I, z i) = (univ.filter fun x => a.val x ∈ I).card) ∧
    (∀ y ∈ D, ∀ z ∈ D, score z ≤ score y → B y z = if z = y then 1 else 0) ∧
    (∀ y ∈ D, ((S.filter fun c => W I c = y).card : ℤ) =
      ∑ z ∈ D, (B y z : ℤ) * ∑ c ∈ S, u z I (W I c)) ∧
    ∀ d T, N d I T →
    (∑ c ∈ S, T (W I c)) =
      ∑ z ∈ D, if ∀ i ∈ I, z i = d i then ∑ c ∈ S, u z I (W I c) else 0) ∧
  ∀ d : P,
  ∀ j ∈ I, (∃ i ∈ I, j < i) →
  let L := I.filter (· ≤ j)
  let R := I.filter (j < ·)
  (∀ c ∈ S, (∑ i ∈ L, C c i) ≤ ∑ i ∈ L, d i) →
  (∑ c ∈ S, u d I (W I c)) = ∑ c ∈ S, u d L (W L c) * u d R (W R c)

def H2 : Prop :=
  ∀ (n : ℕ) (I : Finset (Fin n)), Set.OrdConnected (I : Set (Fin n)) →
  ∀ (V : Type) [PartialOrder V] [Fintype V] (e : V ↪ Fin n),
  (∃ a : Fin n → ℝ, Monotone a ∧ ∀ x y : V, x < y ↔ a (e x) + 1 < a (e y)) →
  ∀ k : ℕ,
  let X := {c : V → Fin n // (∀ x, c x ∈ I) ∧
    (∀ x y, Incomparable x y → c x ≠ c y) ∧
    (∑ x, ∑ y, if e x < e y ∧ Incomparable x y ∧ c y < c x then 1 else 0) = k}
  let C := fun c : X => ∑ x, Finsupp.single (c.val x) (1 : ℕ)
  let M := fun c : X => ∀ i ∈ I, ∀ j ∈ I, i.val + 1 = j.val →
    ∃ f : {x // c.val x = j} ↪ {x // c.val x = i}, ∀ x, Incomparable x.val (f x).val
  let profiles := fun z : Fin n →₀ ℕ =>
    (∀ i ∉ I, z i = 0) ∧ AntitoneOn z (I : Set (Fin n)) ∧ (∑ i ∈ I, z i) = Fintype.card V
  let Rows := fun z : Fin n →₀ ℕ => univ.filter fun f : Fin n → Finset (Fin n) =>
    ∀ r, f r ⊆ I ∧ (f r).card = (I.filter fun i => r.val < z i).card
  let total := fun f : Fin n → Finset (Fin n) => ∑ r, ∑ i ∈ f r, Finsupp.single i (1 : ℕ)
  let score := fun z : Fin n →₀ ℕ => ∑ j ∈ I, ∑ i ∈ I.filter (· ≤ j), z i
  let B := fun y z => ((Rows z).filter fun f => total f = y).card
  ∀ d : Fin n →₀ ℕ, profiles d →
  (∀ j ∈ I, (∃ i ∈ I, j < i) →
    ∃ c : X, (∑ i ∈ I.filter (· ≤ j), d i) < ∑ i ∈ I.filter (· ≤ j), C c i) →
  ∀ D : Finset (Fin n →₀ ℕ), (∀ z, z ∈ D ↔ profiles z ∧ score d < score z) →
  D.Nonempty →
  ∀ f : (Fin n →₀ ℕ) → ℕ,
  (∀ z ∈ D,
    (univ.filter fun c : X => C c = z).card = (∑ y ∈ D, B z y * f y) ∧
    (univ.filter fun c : X => C c = z ∧ M c).card ≤ f z) →
  (∑ y ∈ D, B d y * f y) ≤ (univ.filter fun c : X => C c = d ∧ ¬ M c).card

variable {n : ℕ} {V : Type} [PartialOrder V] [Fintype V]

-- Triangular elimination. The induction hypothesis supplies BOTH the
-- nonnegativity and the matched lower bounds required in the next test.
lemma descend {P : Type} [DecidableEq P] (D : Finset P) (A : P → ℤ) (B : P → P → ℕ)
    (score good bad : P → ℕ)
    (htri : ∀ d ∈ D, ∀ z ∈ D, score z ≤ score d → B d z = if z = d then 1 else 0)
    (hist : ∀ d ∈ D, (good d : ℤ) + bad d = ∑ z ∈ D, (B d z : ℤ) * A z)
    (step : ∀ d ∈ D, (good d : ℤ) ≤ A d ∨
      let E := D.filter (fun z => score d < score z)
      ∀ f : P → ℕ, (∀ z ∈ E, good z + bad z = (∑ y ∈ E, B z y * f y) ∧ good z ≤ f z) →
        (∑ y ∈ E, B d y * f y) ≤ bad d) :
    ∀ d ∈ D, (good d : ℤ) ≤ A d := by
  intro d hd
  suffices ∀ m : ℕ, ∀ x ∈ D, D.sup score - score x = m → (good x : ℤ) ≤ A x from
    this _ d hd rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro x hx hm
    rcases step x hx with done | nextStep
    · exact done
    let E := D.filter (fun z => score x < score z)
    let f := fun y => (A y).toNat
    have earlier (z) (hz : z ∈ E) : (good z : ℤ) ≤ A z := by
      obtain ⟨hz',lt⟩ := mem_filter.mp hz
      have := Finset.le_sup (f := score) hz'
      exact ih _ (by show D.sup score - score z < m; omega) z hz' rfl
    have asInt (y) (hy : y ∈ E) : (f y : ℤ) = A y :=
      Int.toNat_of_nonneg (le_trans (Int.natCast_nonneg _) (earlier y hy))
    have conv (z) : ((∑ y ∈ E, B z y * f y : ℕ) : ℤ) =
        ∑ y ∈ E, (B z y : ℤ) * A y := by
      rw [Nat.cast_sum]
      exact sum_congr rfl fun y hy => by rw [Nat.cast_mul, asInt y hy]
    have eq (z) (hz : z ∈ E) : good z + bad z = ∑ y ∈ E, B z y * f y := by
      obtain ⟨hz',lt⟩ := mem_filter.mp hz
      apply Nat.cast_injective (R := ℤ)
      rw [Nat.cast_add, hist z hz', conv]
      symm
      refine sum_subset (filter_subset _ _) ?_
      intro y hy out
      have hle : score y ≤ score x :=
        le_of_not_gt fun h => out (mem_filter.mpr ⟨hy,h⟩)
      have ne : y ≠ z := fun e => lt.not_ge (e ▸ hle)
      rw [htri z hz' y hy (le_trans hle lt.le), if_neg ne]
      simp
    have le := nextStep f fun z hz => ⟨eq z hz,by
      have lower := earlier z hz
      have eqInt := asInt z hz
      omega⟩
    change (∑ y ∈ E, B x y * f y) ≤ bad x at le
    have ht : (good x : ℤ) + bad x = A x + ((∑ y ∈ E, B x y * f y : ℕ) : ℤ) := by
      rw [hist x hx,conv]
      have hsub : insert x E ⊆ D := insert_subset hx (filter_subset _ _)
      rw [← sum_subset hsub, sum_insert (by simp [E]), htri x hx x hx le_rfl]
      · simp
      intro y hy out
      have ne : y ≠ x := fun e => out (mem_insert.mpr (.inl e))
      have hle : score y ≤ score x :=
        le_of_not_gt fun h => out (mem_insert.mpr (.inr (mem_filter.mpr ⟨hy,h⟩)))
      rw [htri x hx y hy hle, if_neg ne]
      simp
    omega

lemma census {X P : Type} [DecidableEq P] (S : Finset X) (W : X → P) (M : X → Prop) [DecidablePred M] (z : P) :
    (S.filter fun c => W c = z ∧ M c).card +
      (S.filter fun c => W c = z ∧ ¬ M c).card =
      (S.filter fun c => W c = z).card := by
  simpa only [filter_filter] using card_filter_add_card_filter_not
    (s := S.filter fun c => W c = z) M

-- Outside the palette the relative order of colours cannot change.
lemma exterior_lt (I : Finset (Fin n)) (hI : Set.OrdConnected (I : Set (Fin n)))
    {i j t : Fin n} (hi : i ∈ I) (hj : j ∈ I) (ht : t ∉ I) : i < t ↔ j < t := by
  constructor
  · intro h
    exact lt_of_not_ge fun h' => ht (hI.out hi hj ⟨h.le,h'⟩)
  intro h
  exact lt_of_not_ge fun h' => ht (hI.out hj hi ⟨h.le,h'⟩)

lemma inside_inv (e : V ≃ Fin n) (I : Finset (Fin n))
    (hI : Set.OrdConnected (I : Set (Fin n))) (a c : V → Fin n)
    (rel : ∀ x, a x = c x ∨ (a x ∈ I ∧ c x ∈ I)) :
    let T := {x // a x ∈ I}
    let inner := fun b : V → Fin n => ∑ x : T, ∑ y : T,
      if e x.val < e y.val ∧ Incomparable x y ∧ b y.val < b x.val then 1 else 0
    coloringInv e c = coloringInv e a ↔ inner c = inner a := by
  intro T inner
  let A := univ.filter fun x => a x ∈ I
  have ha (x) : x ∈ A ↔ a x ∈ I := by simp [A]
  let w := fun (b : V → Fin n) x y =>
    if e x < e y ∧ Incomparable x y ∧ b y < b x then 1 else 0
  have ins (b) : inner b = ∑ x, ∑ y, if a x ∈ I ∧ a y ∈ I then w b x y else 0 := by
    have eq : inner b = ∑ x ∈ A, ∑ y ∈ A, w b x y := by
      rw [sum_subtype A ha (fun x => ∑ y ∈ A, w b x y)]
      exact sum_congr rfl fun x _ => (sum_subtype A ha (w b x.val)).symm
    rw [eq]
    simp only [A, sum_filter, ← ite_and, Finset.ite_sum_zero]
  have same (x) (hx : a x ∉ I) : a x = c x :=
    (rel x).resolve_right (fun h => hx h.1)
  have both (x) (hx : a x ∈ I) : c x ∈ I :=
    (rel x).elim (fun h => h ▸ hx) And.right
  have outside (x y) (h : ¬ (a x ∈ I ∧ a y ∈ I)) : w c x y = w a x y := by
    have cmp : c y < c x ↔ a y < a x := by
      by_cases hx : a x ∈ I
      · have hy : a y ∉ I := fun hy => h ⟨hx,hy⟩
        rw [← same y hy,← not_le,← not_le (a := a x)]
        have hn : c x ≠ a y := fun he => hy (he ▸ both x hx)
        have hn' : a x ≠ a y := fun he => hy (he ▸ hx)
        rw [le_iff_lt_or_eq,le_iff_lt_or_eq,or_iff_left hn,or_iff_left hn']
        exact not_congr (exterior_lt I hI (both x hx) hx hy)
      rw [← same x hx]
      by_cases hy : a y ∈ I
      · exact exterior_lt I hI (both y hy) hy hx
      rw [same y hy]
    simp only [w,cmp]
  have eq : coloringInv e c + inner a = coloringInv e a + inner c := by
    rw [ins,ins,inv_sum,inv_sum,Fintype.sum_prod_type,Fintype.sum_prod_type,← sum_add_distrib,
      ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    by_cases h : a x ∈ I ∧ a y ∈ I
    · rw [if_pos h,if_pos h]
      exact Nat.add_comm (w c x y) (w a x y)
    simp only [if_neg h,Nat.add_zero]
    exact outside x y h
  omega

omit [Fintype V] in
lemma induced_match (p : V → Prop) (I : Finset (Fin n)) (c : V → Fin n)
    (dom : ∀ x, c x ∈ I → p x) :
    let T := Subtype p
    (∀ i ∈ I, ∀ j ∈ I, i.val + 1 = j.val →
      ∃ f : {x : T // c x.val = j} ↪ {x : T // c x.val = i},
        ∀ x, Incomparable x.val (f x).val) ↔
    (∀ i ∈ I, ∀ j ∈ I, i.val + 1 = j.val →
      ∃ f : {x // c x = j} ↪ {x // c x = i},
        ∀ x, Incomparable x.val (f x).val) := by
  intro T
  let E := fun i (hi : i ∈ I) =>
    (show {x : T // c x.val = i} ≃ {x // c x = i} from
      { toFun := fun x => ⟨x.val.val,x.property⟩
        invFun := fun x => ⟨⟨x.val,dom x.val (x.property.symm ▸ hi)⟩,x.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })
  constructor
  · intro h i hi j hj hlt
    obtain ⟨f,hf⟩ := h i hi j hj hlt
    exact ⟨((E j hj).symm.toEmbedding.trans f).trans (E i hi).toEmbedding,
      fun x => hf ((E j hj).symm x)⟩
  intro h i hi j hj hlt
  obtain ⟨f,hf⟩ := h i hi j hj hlt
  exact ⟨((E j hj).toEmbedding.trans f).trans (E i hi).symm.toEmbedding,
    fun x => hf (E j hj x)⟩

omit [PartialOrder V] in
lemma through_palette (I : Finset (Fin n)) (c : V → Fin n) (i : Fin n) :
    (∑ x with c x ∈ I, Finsupp.single (c x) (1 : ℕ)) i =
      if i ∈ I then (∑ x, Finsupp.single (c x) (1 : ℕ)) i else 0 := by
  simp only [Finsupp.finsetSum_apply,sum_filter,Finsupp.single_apply,ite_sum_zero]
  refine sum_congr rfl fun x _ => ?_
  by_cases hc : c x ∈ I <;> by_cases h : c x = i <;> simp_all

omit [PartialOrder V] in
lemma palette_mass (I : Finset (Fin n)) (a c : V → Fin n)
    (rel : ∀ x, a x = c x ∨ (a x ∈ I ∧ c x ∈ I)) :
    (∑ i ∈ I, (∑ x with c x ∈ I, Finsupp.single (c x) (1 : ℕ)) i) =
      (univ.filter fun x => a x ∈ I).card := by
  simp only [Finsupp.finsetSum_apply,Finsupp.single_apply]
  rw [sum_comm]
  have dom : (univ.filter fun x => c x ∈ I) = (univ.filter fun x => a x ∈ I) := by
    refine filter_congr fun x _ => ?_
    exact (rel x).elim (fun h => by rw [h]) (fun h => iff_of_true h.2 h.1)
  rw [← dom]
  exact (sum_congr rfl fun x hx => show (∑ i ∈ I, if c x = i then 1 else 0) = (1 : ℕ) by
    simp [(mem_filter.mp hx).2]).trans (by simp)

-- Deleting the exterior is exact even at a prescribed inversion degree.
set_option maxHeartbeats 800000 in
lemma remove_exterior (prim : H2) (e : V ≃ Fin n) (he : IsNaturalUnitIntervalOrder e)
    (k : ℕ) :
  let X := {c : V → Fin n // (∀ x y, Incomparable x y → c x ≠ c y) ∧ coloringInv e c = k}
  let C := fun (c : X) => ∑ x, Finsupp.single (c.val x) (1 : ℕ)
  let W := fun (J : Finset (Fin n)) (c : X) =>
    ∑ x with c.val x ∈ J, Finsupp.single (c.val x) (1 : ℕ)
  ∀ I : Finset (Fin n), Set.OrdConnected (I : Set (Fin n)) →
  ∀ a : X, let S := univ.filter fun c : X =>
    ∀ x, a.val x = c.val x ∨ (a.val x ∈ I ∧ c.val x ∈ I)
  let M := fun c : X => ∀ i ∈ I, ∀ j ∈ I, i.val + 1 = j.val →
    ∃ f : {x // c.val x = j} ↪ {x // c.val x = i}, ∀ x, Incomparable x.val (f x).val
  let profiles := fun z : Fin n →₀ ℕ =>
    (∀ i ∉ I, z i = 0) ∧ AntitoneOn z (I : Set (Fin n)) ∧ (∑ i ∈ I, z i) = (univ.filter fun x => a.val x ∈ I).card
  let Rows := fun z : Fin n →₀ ℕ => univ.filter fun f : Fin n → Finset (Fin n) =>
    ∀ r, f r ⊆ I ∧ (f r).card = (I.filter fun i => r.val < z i).card
  let total := fun f : Fin n → Finset (Fin n) => ∑ r, ∑ i ∈ f r, Finsupp.single i (1 : ℕ)
  let score := fun z : Fin n →₀ ℕ => ∑ j ∈ I, ∑ i ∈ I.filter (· ≤ j), z i
  let B := fun y z => ((Rows z).filter fun f => total f = y).card
  ∀ d : Fin n →₀ ℕ, profiles d →
  (∀ j ∈ I, (∃ i ∈ I, j < i) →
    ∃ c ∈ S, (∑ i ∈ I.filter (· ≤ j), d i) < ∑ i ∈ I.filter (· ≤ j), C c i) →
  ∀ D : Finset (Fin n →₀ ℕ), (∀ z, z ∈ D ↔ profiles z ∧ score d < score z) →
  D.Nonempty →
  ∀ f : (Fin n →₀ ℕ) → ℕ,
  (∀ z ∈ D,
    (S.filter fun c => W I c = z).card = (∑ y ∈ D, B z y * f y) ∧
    (S.filter fun c => W I c = z ∧ M c).card ≤ f z) →
  (∑ y ∈ D, B d y * f y) ≤ (S.filter fun c => W I c = d ∧ ¬ M c).card := by

  intro X C W I hI a S M profiles Rows total score B d hd act D hD ne f hf
  let T := {x // a.val x ∈ I}
  let _ : DecidableEq T := fun x y => Classical.propDecidable (x = y)
  let l : T ↪ Fin n := ⟨fun x => e x.val,fun _ _ h => Subtype.ext (e.injective h)⟩
  let deg := fun b : T → Fin n => ∑ x, ∑ y,
    if l x < l y ∧ Incomparable x y ∧ b y < b x then 1 else 0
  let r := fun (c : V → Fin n) (x : T) => c x.val
  let K := deg (r a.val)
  let Y := {b : T → Fin n // (∀ x, b x ∈ I) ∧
    (∀ x y, Incomparable x y → b x ≠ b y) ∧ deg b = K}
  let cnt := fun b : Y => ∑ x, Finsupp.single (b.val x) (1 : ℕ)
  let ok := fun b : Y => ∀ i ∈ I, ∀ j ∈ I, i.val + 1 = j.val →
    ∃ g : {x // b.val x = j} ↪ {x // b.val x = i}, ∀ x, Incomparable x.val (g x).val
  have inv (c : V → Fin n) (h : ∀ x, a.val x = c x ∨ (a.val x ∈ I ∧ c x ∈ I)) :
      coloringInv e c = k ↔ deg (r c) = K :=
    (iff_of_eq (congrArg (coloringInv e c = ·) a.property.2.symm)).trans
      (inside_inv e I hI a.val c h)
  have both (c : X) (hc : c ∈ S) (x) : c.val x ∈ I ↔ a.val x ∈ I :=
    ((mem_filter.mp hc).2 x).elim (fun h => by rw [h]) (fun h => iff_of_true h.2 h.1)
  let res := fun (c : X) (hc : c ∈ S) => (show Y from ⟨r c.val,
    fun x => (both c hc x.val).mpr x.property,
    fun x y h => c.property.1 x.val y.val h,
    (inv c.val (mem_filter.mp hc).2).mp c.property.2⟩)
  have inj (c) (hc : c ∈ S) (u) (hu : u ∈ S) (eq : res c hc = res u hu) : c = u := by
    apply Subtype.ext
    funext x
    by_cases h : a.val x ∈ I
    · exact congrArg (fun b : Y => b.val ⟨x,h⟩) eq
    exact (((mem_filter.mp hc).2 x).resolve_right (fun g => h g.1)).symm.trans
      (((mem_filter.mp hu).2 x).resolve_right (fun g => h g.1))
  have onto (b : Y) : ∃ c, ∃ hc : c ∈ S, res c hc = b := by
    let u : V → Fin n := fun x => if h : a.val x ∈ I then b.val ⟨x,h⟩ else a.val x
    have hu (x) : a.val x = u x ∨ (a.val x ∈ I ∧ u x ∈ I) := by
      by_cases h : a.val x ∈ I
      · exact .inr ⟨h,by rw [show u x = _ from dif_pos h]; exact b.property.1 _⟩
      exact .inl (by simp [u,h])
    have eq : r u = b.val := funext fun x => dif_pos x.property
    have proper (x y) (h : Incomparable x y) : u x ≠ u y := by
      by_cases hx : a.val x ∈ I <;> by_cases hy : a.val y ∈ I
      · simp only [u,dif_pos hx,dif_pos hy]
        exact b.property.2.1 ⟨x,hx⟩ ⟨y,hy⟩ h
      · rw [show u x = _ from dif_pos hx,show u y = _ from dif_neg hy]
        exact fun e => hy (e ▸ b.property.1 ⟨x,hx⟩)
      · rw [show u x = _ from dif_neg hx,show u y = _ from dif_pos hy]
        exact fun e => hx (e.symm ▸ b.property.1 ⟨y,hy⟩)
      · rw [show u x = _ from dif_neg hx,show u y = _ from dif_neg hy]
        exact a.property.1 x y h
    exact ⟨⟨u,proper,(inv u hu).mpr (by rw [eq]; exact b.property.2.2)⟩,
      mem_filter.mpr ⟨mem_univ _,hu⟩,Subtype.ext eq⟩
  have contents (c) (hc : c ∈ S) : W I c = cnt (res c hc) :=
    sum_subtype (p := fun x => a.val x ∈ I) _ (fun x => by
      simpa only [mem_filter,mem_univ,true_and] using both c hc x)
      (fun x => Finsupp.single (c.val x) 1)
  have matched (c) (hc : c ∈ S) : ok (res c hc) ↔ M c :=
    induced_match _ I c.val (fun x => (both c hc x).mp)
  have sizes (P : X → Prop) (Q : Y → Prop) [DecidablePred P] [DecidablePred Q]
      (h : ∀ c, ∀ hc : c ∈ S, P c ↔ Q (res c hc)) :
      (S.filter P).card = (univ.filter Q).card := by
    refine card_bij (fun c hc => res c (mem_filter.mp hc).1) (fun c hc =>
      mem_filter.mpr ⟨mem_univ _,(h c (mem_filter.mp hc).1).mp (mem_filter.mp hc).2⟩)
      (fun c hc u hu eq => inj c (mem_filter.mp hc).1 u (mem_filter.mp hu).1 eq) ?_
    intro b hb
    obtain ⟨c,hc,eq⟩ := onto b
    exact ⟨c,mem_filter.mpr ⟨hc,(h c hc).mpr (eq.symm ▸ (mem_filter.mp hb).2)⟩,eq⟩
  have hprof (z) : profiles z ↔ (∀ i ∉ I, z i = 0) ∧
      AntitoneOn z (I : Set (Fin n)) ∧ (∑ i ∈ I, z i) = Fintype.card T := by
    unfold T
    rw [Fintype.card_subtype]
  have hnat : ∃ t : Fin n → ℝ, Monotone t ∧ ∀ x y, x < y ↔ t (l x) + 1 < t (l y) := by
    obtain ⟨t,mt,ht⟩ := he
    exact ⟨t,mt,fun x y => ht x.val y.val⟩
  rw [sizes (fun c => W I c = d ∧ ¬M c) (fun b => cnt b = d ∧ ¬ok b) (fun c hc => by rw [contents c hc,matched c hc])]
  refine prim n I hI T l hnat K d ((hprof d).mp hd) ?_ D
    (fun z => (hD z).trans (and_congr_left' (hprof z))) ne f ?_
  · intro j hj more
    obtain ⟨c,hc,lt⟩ := act j hj more
    refine ⟨res c hc,?_⟩
    change _ < ∑ i ∈ I.filter (· ≤ j), cnt (res c hc) i
    rw [← contents c hc]
    refine lt_of_lt_of_eq lt (sum_congr rfl fun i hi => ?_)
    exact ((through_palette I c.val i).trans (if_pos (mem_filter.mp hi).1)).symm
  intro z hz
  obtain ⟨eq,le⟩ := hf z hz
  rw [sizes (fun c => W I c = z) (fun b => cnt b = z) (fun c hc => by rw [contents c hc])] at eq
  rw [sizes (fun c => W I c = z ∧ M c) (fun b => cnt b = z ∧ ok b) (fun c hc => by rw [contents c hc,matched c hc])] at le
  exact ⟨eq,le⟩

-- Apply the rectangle argument to the two smaller palettes. The
-- target profile may now change during the inner induction.
lemma saturated (d : Fin n →₀ ℕ) (u : Finset (Fin n) → (Fin n →₀ ℕ) → ℤ)
    (e : V ≃ Fin n) (k : ℕ) (I : Finset (Fin n))
    (hI : Set.OrdConnected (I : Set (Fin n))) :
  let X := {c : V → Fin n // (∀ x y, Incomparable x y → c x ≠ c y) ∧ coloringInv e c = k}
  let C := fun (c : X) => ∑ x, Finsupp.single (c.val x) (1 : ℕ)
  let W := fun (J : Finset (Fin n)) (c : X) =>
    ∑ x with c.val x ∈ J, Finsupp.single (c.val x) (1 : ℕ)
  let Good := fun (I : Finset (Fin n)) (c : X) => (∀ i ∈ I, C c i = d i) ∧
    ∀ i ∈ I, ∀ j ∈ I, i.val + 1 = j.val →
      ∃ f : {x // c.val x = j} ↪ {x // c.val x = i}, ∀ x, Incomparable x.val (f x).val
  (∀ J : Finset (Fin n), J ⊂ I → Set.OrdConnected (J : Set (Fin n)) →
    ∀ a : X, let S := univ.filter fun c : X =>
      ∀ x, a.val x = c.val x ∨ (a.val x ∈ J ∧ c.val x ∈ J)
    (∑ c ∈ S, if Good J c then (1 : ℤ) else 0) ≤ ∑ c ∈ S, u J (W J c)) →
  ∀ a : X, let S := univ.filter fun c : X =>
    ∀ x, a.val x = c.val x ∨ (a.val x ∈ I ∧ c.val x ∈ I)
  (∀ j ∈ I, (∃ i ∈ I, j < i) →
  let L := I.filter (· ≤ j)
  let R := I.filter (j < ·)
  (∀ c ∈ S, (∑ i ∈ L, C c i) ≤ ∑ i ∈ L, d i) →
  (∑ c ∈ S, u I (W I c)) = ∑ c ∈ S, u L (W L c) * u R (W R c)) →
  (¬ ∀ j ∈ I, (∃ i ∈ I, j < i) →
    ∃ c ∈ S, (∑ i ∈ I.filter (· ≤ j), d i) < ∑ i ∈ I.filter (· ≤ j), C c i) →
    (∑ c ∈ S, if Good I c then (1 : ℤ) else 0) ≤ ∑ c ∈ S, u I (W I c) := by
  intro X C W Good ih a S split active
  let rel := fun J : Finset (Fin n) => fun a c : X =>
    ∀ x, a.val x = c.val x ∨ (a.val x ∈ J ∧ c.val x ∈ J)
  let G := fun J c => if Good J c then (1 : ℤ) else 0
  let F := fun J c => u J (W J c)
  have eqv (J) : Equivalence (rel J) := same_equiv (fun c : X => c.val) J
  have inv (J K) (hj : Disjoint J K) (x y : X) (h : rel K x y) :
      G J x = G J y ∧ F J x = F J y := by
    obtain ⟨hg,hw⟩ := ignore_other d J K hj x.val y.val h
    change Good J x ↔ Good J y at hg
    exact ⟨by simp only [G,hg],congrArg (u J) hw⟩
  have restrict {J I} (h : J ⊆ I) (x : X) (hs : Good I x) : Good J x :=
    ⟨fun i hi => hs.1 i (h hi),fun i hi j hj => hs.2 i (h hi) j (h hj)⟩
  push Not at active
  obtain ⟨j,hj,more,cut⟩ := active
  let L := I.filter (· ≤ j)
  let R := I.filter (j < ·)
  have lsub : L ⊆ I := filter_subset _ _
  have rsub : R ⊆ I := filter_subset _ _
  have sl : L ⊂ I := by
    obtain ⟨i,hi,hlt⟩ := more
    exact ssubset_iff_of_subset lsub |>.mpr ⟨i,hi,fun h => hlt.not_ge (mem_filter.mp h).2⟩
  have sr : R ⊂ I := ssubset_iff_of_subset rsub |>.mpr
    ⟨j,hj,fun h => (lt_irrefl _) (mem_filter.mp h).2⟩
  have lr (i) (hi : i ∈ L) (v) (hv : v ∈ R) : i < v :=
    lt_of_le_of_lt (mem_filter.mp hi).2 (mem_filter.mp hv).2
  have dj : Disjoint L R := disjoint_left.mpr fun i hi hi' => (lt_irrefl _) (lr i hi i hi')
  have separate (x y : X) (h : rel L x y) (h' : rel R x y) : x = y := by
    apply Subtype.ext
    funext v
    exact (h v).elim id (fun hl => (h' v).resolve_right
      (fun hr => disjoint_left.mp dj hl.1 hr.1))
  have closed (x) (hx : x ∈ S) (y) (hy : rel L x y ∨ rel R x y) : y ∈ S := by
    refine mem_filter.mpr ⟨mem_univ _,(eqv I).trans (mem_filter.mp hx).2 ?_⟩
    intro v
    rcases hy with hl|hr
    · exact (hl v).imp_right fun h => ⟨lsub h.1,lsub h.2⟩
    exact (hr v).imp_right fun h => ⟨rsub h.1,rsub h.2⟩
  have nonneg (J) (x) : 0 ≤ G J x := by unfold G; split <;> simp
  rw [split j hj more cut]
  obtain ⟨hL,hR⟩ := halves_connected I hI j
  refine le_trans ?_ (rectangle_le (rel L) (rel R) (eqv L) (eqv R) separate
    (mix_colours e k L R lr) (G L) (G R) (F L) (F R)
    (inv L R dj) (inv R L dj.symm) (nonneg L) (nonneg R)
    (ih L sl hL) (ih R sr hR) S closed)
  refine sum_le_sum fun x _ => ?_
  by_cases hx : Good I x
  · simp [G,hx,restrict lsub x hx,restrict rsub x hx]
  rw [if_neg hx]
  exact mul_nonneg (nonneg _ _) (nonneg _ _)

-- An unrestricted target may have the wrong mass or arbitrary values
-- outside I. Count a matching colouring at its actual truncated content.
lemma pick_profile {X : Type} (S : Finset X) (I : Finset (Fin n))
    (W C : X → (Fin n →₀ ℕ)) (M : X → Prop) [DecidablePred M]
    (D : Finset (Fin n →₀ ℕ)) (A : (Fin n →₀ ℕ) → ℤ)
    (onI : ∀ c ∈ S, ∀ i ∈ I, W c i = C c i)
    (mem : ∀ c ∈ S, AntitoneOn (W c) (I : Set (Fin n)) → W c ∈ D)
    (lower : ∀ z ∈ D, ((S.filter fun c => W c = z ∧ M c).card : ℤ) ≤ A z)
    (d : Fin n →₀ ℕ) (hd : AntitoneOn d (I : Set (Fin n))) :
    (∑ c ∈ S, if (∀ i ∈ I, C c i = d i) ∧ M c then (1 : ℤ) else 0) ≤
      ∑ z ∈ D, if ∀ i ∈ I, z i = d i then A z else 0 := by
  let g := fun (z : Fin n →₀ ℕ) (c : X) =>
    if (∀ i ∈ I, z i = d i) then (if W c = z ∧ M c then (1 : ℤ) else 0) else 0
  calc
    _ ≤ ∑ c ∈ S, ∑ z ∈ D, g z c := by
      refine sum_le_sum fun c hc => ?_
      have nn (z) (_ : z ∈ D) : 0 ≤ g z c := by unfold g; split_ifs <;> simp
      split
      next h =>
        have eq (i) (hi : i ∈ I) : W c i = d i := (onI c hc i hi).trans (h.1 i hi)
        have hw : W c ∈ D := mem c hc fun i hi j hj hij => by
          rw [eq i hi,eq j hj]
          exact hd hi hj hij
        exact le_trans (show 1 ≤ g (W c) c by simp [g,if_pos eq,h.2]) (single_le_sum nn hw)
      exact sum_nonneg nn
    _ = ∑ z ∈ D, ∑ c ∈ S, g z c := sum_comm
    _ ≤ _ := by
      refine sum_le_sum fun z hz => ?_
      by_cases h : ∀ i ∈ I, z i = d i
      · simp only [g,if_pos h,sum_boole]
        exact lower z hz
      simp [g,h]

set_option maxHeartbeats 1300000 in
theorem main : H1 → H2 → OMA.R_arxiv_2509_02841_c2_R2.H2 := by
  intro alg prim n d0 hd0 J hJ U0 hU0 V _ _ e he k X C W a0 S0 _active
  obtain ⟨u,norm,rule⟩ := alg n
  suffices
    ∀ (I : Finset (Fin n)), Set.OrdConnected (I : Set (Fin n)) →
    ∀ a : X, let S := univ.filter fun c : X =>
      ∀ x, a.val x = c.val x ∨ (a.val x ∈ I ∧ c.val x ∈ I)
    ∀ (d : Fin n →₀ ℕ), AntitoneOn d (I : Set (Fin n)) →
    ∀ U : (Fin n →₀ ℕ) → ℤ,
    (∀ (m : ℕ) (b : Fin m → ℕ), (∀ r, b r ≤ I.card) →
      (∑ f : Fin m → Finset (Fin n) with ∀ r, f r ⊆ I ∧ (f r).card = b r,
        U (∑ r, ∑ i ∈ f r, Finsupp.single i 1)) =
      if ∀ i ∈ I, (univ.filter fun r => (I.filter (· < i)).card < b r).card = d i then 1 else 0) →
    let Good := fun c : X => (∀ i ∈ I, C c i = d i) ∧
      ∀ i ∈ I, ∀ j ∈ I, i.val + 1 = j.val →
        ∃ f : {x // c.val x = j} ↪ {x // c.val x = i}, ∀ x, Incomparable x.val (f x).val
    (∑ c ∈ S, if Good c then (1 : ℤ) else 0) ≤ ∑ c ∈ S, U (W I c) by
    exact this J hJ a0 d0 (hd0.antitoneOn _) U0 hU0
  intro I
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    intro hI a S d hd U hU Good
    obtain ⟨⟨D,hD,tri,hist,extract⟩,split⟩ := rule V e he k I hI a
    let profiles := fun z : Fin n →₀ ℕ =>
      (∀ i ∉ I, z i = 0) ∧ AntitoneOn z (I : Set (Fin n)) ∧ (∑ i ∈ I, z i) = (univ.filter fun x => a.val x ∈ I).card
    let Rows := fun z : Fin n →₀ ℕ => univ.filter fun f : Fin n → Finset (Fin n) =>
      ∀ r, f r ⊆ I ∧ (f r).card = (I.filter fun i => r.val < z i).card
    let total := fun f : Fin n → Finset (Fin n) => ∑ r, ∑ i ∈ f r, Finsupp.single i (1 : ℕ)
    let score := fun z : Fin n →₀ ℕ => ∑ j ∈ I, ∑ i ∈ I.filter (· ≤ j), z i
    let B := fun y z => ((Rows z).filter fun f => total f = y).card
    let M := fun c : X => ∀ i ∈ I, ∀ j ∈ I, i.val + 1 = j.val →
      ∃ f : {x // c.val x = j} ↪ {x // c.val x = i}, ∀ x, Incomparable x.val (f x).val
    let A := fun z => ∑ c ∈ S, u z I (W I c)
    let good := fun z => (S.filter fun c => W I c = z ∧ M c).card
    let bad := fun z => (S.filter fun c => W I c = z ∧ ¬M c).card
    have onI (c) (_ : c ∈ S) (i) (hi : i ∈ I) : W I c i = C c i :=
      (through_palette I c.val i).trans (if_pos hi)
    have mem (c) (hc : c ∈ S) (h : AntitoneOn (W I c) (I : Set (Fin n))) : W I c ∈ D := by
      exact (hD _).mpr ⟨fun i hi => (through_palette I c.val i).trans (if_neg hi),h,
        palette_mass I a.val c.val (mem_filter.mp hc).2⟩
    rw [extract d U hU]
    refine pick_profile S I (W I) C M D A onI mem ?_ d hd
    refine descend D A B score good bad tri ?_ ?_
    · intro z hz
      have hh := census S (W I) M z
      rw [← Nat.cast_add,show good z + bad z = _ from hh]
      exact hist z hz
    intro z hz
    have prof : profiles z := (hD _).mp hz
    by_cases active : ∀ j ∈ I, (∃ i ∈ I, j < i) →
        ∃ c ∈ S, (∑ i ∈ I.filter (· ≤ j), z i) < ∑ i ∈ I.filter (· ≤ j), C c i
    · right
      intro E f hf
      by_cases ne : E.Nonempty
      · have ht (y) : y ∈ E ↔ profiles y ∧ score z < score y :=
          (mem_filter).trans (and_congr_left' (hD y))
        refine remove_exterior prim e he k I hI a z prof active E ht ne f ?_
        intro y hy
        obtain ⟨eq,le⟩ := hf y hy
        exact ⟨(census S (W I) M y).symm.trans eq,le⟩
      simp [not_nonempty_iff_eq_empty.mp ne]
    left
    have sat := saturated z (u z) e k I hI (fun L sl hL b =>
      ih L sl hL b z (prof.2.1.mono (show (L : Set (Fin n)) ⊆ I from sl.1))
        (u z L) (norm z L)) a (split z) active
    refine le_trans ?_ sat
    rw [sum_boole]
    apply Nat.cast_le.mpr
    refine card_le_card fun c hc => ?_
    obtain ⟨hc,eq,hmc⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨hc,fun i hi => (onI c hc i hi).symm.trans
      (congrArg (fun w : Fin n →₀ ℕ => w i) eq),hmc⟩

end OMA.R_arxiv_2509_02841_c2_R2_H2_R1
