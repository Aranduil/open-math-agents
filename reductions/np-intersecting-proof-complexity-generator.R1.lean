import OMAStatements.S_np_intersecting_proof_complexity_generator

-- Reduction np-intersecting-proof-complexity-generator.R1 of Existence of a polynomial-time stretch-by-one generator meeting every infinite NP set
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_np_intersecting_proof_complexity_generator_R1

open OMA.S_np_intersecting_proof_complexity_generator

/-- A single map for languages with at most one word at each length. -/
def H1 : Prop :=
  ∃ h : List Bool → List Bool, PolyTime h ∧ (∀ x, (h x).length = x.length + 1) ∧
    ∀ B : Lang, InNP B → {y | B y}.Infinite →
      (∀ y z, B y → B z → y.length = z.length → y = z) → ∃ x, B (h x)

/-- Within the complement of a second range, an infinite NP language
admits an infinite NP selection of at most one word per length. -/
def H2 : Prop :=
  ∃ f : List Bool → List Bool, PolyTime f ∧ (∀ x, (f x).length = x.length + 1) ∧
    ∀ A : Lang, InNP A → {y | A y}.Infinite → (∀ x, ¬ A (f x)) →
      ∃ B : Lang, InNP B ∧ {y | B y}.Infinite ∧ (∀ y, B y → A y) ∧
        ∀ y z, B y → B z → y.length = z.length → y = z

/-- The elementary string operations used to build and check certificates. -/
def H3 : Prop :=
  (∃ l r : List Bool → List Bool, PolyTime l ∧ PolyTime r ∧
    ∀ u v, l (pair u v) = u ∧ r (pair u v) = v) ∧
  (∃ e : List Bool → List Bool, PolyTime e ∧
    ∀ u v, e (pair u v) = [true] ↔ u = v) ∧
  ∀ p : Polynomial ℕ, ∃ b : List Bool → List Bool, PolyTime b ∧
    ∀ u v, b (pair u v) = if v.length ≤ p.eval u.length then [true] else []

/-- Formation of expressions by composition, pairing and a bit case. -/
def H4 : Prop :=
  ∀ p q : List Bool → List Bool, PolyTime p → PolyTime q →
    PolyTime (p ∘ q) ∧ PolyTime (fun x => pair (p x) (q x)) ∧
    ∀ e : List Bool, PolyTime (fun
      | [] => e
      | b :: x => if b then p x else q x)

lemma identity_time : PolyTime (id : List Bool → List Bool) := by
  refine ⟨Turing.idComputableInPolyTime id, fun k => ?_⟩
  change Finite Bool
  infer_instance

lemma pair_size (u v : List Bool) : (pair u v).length = 2 * u.length + 2 + v.length := by
  have hd : (u.flatMap fun b => [b, b]).length = 2 * u.length := by
    induction u with
    | nil => rfl
    | cons b u ih => simp only [List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil, ih]; omega
  simp only [pair, List.length_append, hd, List.length_cons, List.length_nil]

lemma eval_le (p : Polynomial ℕ) {m n : ℕ} (h : m ≤ n) : p.eval m ≤ p.eval n := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

lemma test_eq (hs : H3) (hc : H4) {a b : List Bool → List Bool}
    (ha : PolyTime a) (hb : PolyTime b) :
    ∃ d : List Bool → List Bool, PolyTime d ∧ ∀ x, d x = [true] ↔ a x = b x := by
  obtain ⟨e, he, ee⟩ := hs.2.1
  exact ⟨_, (hc _ _ he (hc _ _ ha hb).2.1).1, fun x => ee _ _⟩

lemma test_and (hs : H3) (hc : H4) {a b : List Bool → List Bool}
    (ha : PolyTime a) (hb : PolyTime b) :
    ∃ d : List Bool → List Bool, PolyTime d ∧ ∀ x,
      d x = [true] ↔ a x = [true] ∧ b x = [true] := by
  obtain ⟨l, r, _, _, hlr⟩ := hs.1
  obtain ⟨yes, hy, ey⟩ := test_eq hs hc identity_time identity_time
  obtain ⟨d, hd, ed⟩ := test_eq hs hc (hc _ _ ha hb).2.1 (hc _ _ hy hy).2.1
  refine ⟨d, hd, fun x => ?_⟩
  rw [ed, (ey x).mpr rfl]
  constructor
  · intro he
    exact ⟨by simpa only [(hlr _ _).1] using congrArg l he,
      by simpa only [(hlr _ _).2] using congrArg r he⟩
  · rintro ⟨ha', hb'⟩
    rw [ha', hb']

lemma test_len (hs : H3) (hc : H4) {a b : List Bool → List Bool}
    (ha : PolyTime a) (hb : PolyTime b) (p : Polynomial ℕ) :
    ∃ d : List Bool → List Bool, PolyTime d ∧ ∀ x,
      d x = if (b x).length ≤ p.eval (a x).length then [true] else [] := by
  obtain ⟨d, hd, ed⟩ := hs.2.2 p
  exact ⟨_, (hc _ _ hd (hc _ _ ha hb).2.1).1, fun x => ed _ _⟩

/-- Two length tests implement a strict lower cutoff. The second test
accepts exactly the empty result of the first one. -/
lemma np_cut (hs : H3) (hc : H4) {A : Lang} (ha : InNP A) (n : ℕ) :
    InNP (fun y => n < y.length ∧ A y) := by
  obtain ⟨v, p, hv, ev⟩ := ha
  obtain ⟨l, r, hl, _, hlr⟩ := hs.1
  obtain ⟨short, ht, et⟩ := test_len hs hc hl hl (Polynomial.C n)
  obtain ⟨long, hg, eg⟩ := test_len hs hc hl ht 0
  obtain ⟨d, hd, ed⟩ := test_and hs hc hg hv
  refine ⟨d, p, hd, fun y => ?_⟩
  have hlong (w : List Bool) : long (pair y w) = [true] ↔ n < y.length := by
    rw [eg, et, (hlr y w).1, Polynomial.eval_C, Polynomial.eval_zero]
    by_cases h : y.length ≤ n <;> simp [h]
    omega
  dsimp only
  rw [ev]
  constructor
  · rintro ⟨hy, w, hw, h⟩
    exact ⟨w, hw, (ed _).mpr ⟨(hlong w).mpr hy, h⟩⟩
  · rintro ⟨w, hw, h⟩
    obtain ⟨hy, ht'⟩ := (ed _).mp h
    exact ⟨(hlong w).mp hy, w, hw, ht'⟩

/-- Pull a verifier back by substituting the new input length into its bound. -/
lemma np_back (hs : H3) (hc : H4) {A : Lang} (ha : InNP A)
    {t : List Bool → List Bool} (ht : PolyTime t) (lt : ∀ x, (t x).length = x.length + 1) :
    InNP (fun x => A (t x)) := by
  obtain ⟨v, p, hv, ev⟩ := ha
  obtain ⟨l, r, hl, hr, hlr⟩ := hs.1
  have h := (hc _ _ hv (hc _ _ (hc _ _ ht hl).1 hr).2.1).1
  refine ⟨_, p.comp (Polynomial.X + 1), h, fun y => ?_⟩
  simp only [ev, Function.comp_apply, (hlr _ _).1, (hlr _ _).2, lt,
    Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]

/-- The witness contains both a preimage and its certificate. The outer
size bound is generous, so the inner size test is essential for soundness. -/
lemma np_forward (hs : H3) (hc : H4) {A : Lang} (ha : InNP A)
    {t : List Bool → List Bool} (ht : PolyTime t) (lt : ∀ x, (t x).length = x.length + 1) :
    InNP (fun y => ∃ x, A x ∧ t x = y) := by
  obtain ⟨v, p, hv, ev⟩ := ha
  obtain ⟨l, r, hl, hr, hlr⟩ := hs.1
  have hx := (hc _ _ hl hr).1
  have hw := (hc _ _ hr hr).1
  obtain ⟨e, he, ee⟩ := test_eq hs hc (hc _ _ ht hx).1 hl
  obtain ⟨b, hb, eb⟩ := test_len hs hc hx hw p
  have hv' := (hc _ _ hv (hc _ _ hx hw).2.1).1
  obtain ⟨c, hcv, ec⟩ := test_and hs hc hb hv'
  obtain ⟨d, hd, ed⟩ := test_and hs hc he hcv
  refine ⟨d, Polynomial.C 2 * Polynomial.X + Polynomial.C 2 + p, hd, fun y => ?_⟩
  have spec (z : List Bool) : d (pair y z) = [true] ↔
      t (l z) = y ∧ (r z).length ≤ p.eval (l z).length ∧ v (pair (l z) (r z)) = [true] := by
    simp only [ed, ee, ec, eb, Function.comp_apply, (hlr _ _).1, (hlr _ _).2]
    split <;> simp [*]
  constructor
  · rintro ⟨x, hax, rfl⟩
    obtain ⟨w, hw', hacc⟩ := (ev x).mp hax
    refine ⟨pair x w, ?_, (spec _).mpr ?_⟩
    · simp only [pair_size, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, lt]
      have hm : p.eval x.length ≤ p.eval (x.length + 1) := eval_le p (by omega)
      omega
    · rw [(hlr _ _).1, (hlr _ _).2]
      exact ⟨rfl, hw', hacc⟩
  · rintro ⟨z, _, hz⟩
    obtain ⟨heq, hbound, hacc⟩ := (spec _).mp hz
    exact ⟨l z, (ev _).mpr ⟨r z, hbound, hacc⟩, heq⟩

lemma long_words {A : Lang} (ha : {y | A y}.Infinite) (n : ℕ) :
    {y | n < y.length ∧ A y}.Infinite := by
  let s := (Finset.range (n + 1)).biUnion fun i =>
    (Finset.univ : Finset (Fin i → Bool)).image List.ofFn
  intro hf
  apply ha
  refine (hf.union s.finite_toSet).subset ?_
  intro y hy
  by_cases h : n < y.length
  · exact Or.inl ⟨h, hy⟩
  · exact Or.inr (Finset.mem_biUnion.mpr ⟨y.length, Finset.mem_range.mpr (by omega),
      Finset.mem_image.mpr ⟨y.get, Finset.mem_univ _, List.ofFn_get _⟩⟩)

/-- When the preimage is finite, cut above its longest possible output. -/
lemma escape_tail {t : List Bool → List Bool} (ht : ∀ x, (t x).length = x.length + 1)
    {A : Lang} (hs : {x | A (t x)}.Finite) :
    ∃ n : ℕ, ∀ x, ¬ (n < (t x).length ∧ A (t x)) := by
  obtain ⟨k, hk⟩ := (hs.image List.length).bddAbove
  refine ⟨k+1, fun x hx => ?_⟩
  have hle : x.length ≤ k := hk ⟨x, hx.2, rfl⟩
  have := hx.1
  rw [ht] at this
  omega

lemma image_infinite {t : List Bool → List Bool} (ht : ∀ x, (t x).length = x.length + 1)
    {B : Lang} (hB : {x | B x}.Infinite) :
    {y | ∃ x, B x ∧ t x = y}.Infinite := by
  intro hf
  obtain ⟨n, hn⟩ := (hf.image List.length).bddAbove
  obtain ⟨x, hx, hb⟩ := (long_words hB n).nonempty
  have : (t x).length ≤ n := hn ⟨t x, ⟨x, hb, rfl⟩, rfl⟩
  rw [ht] at this
  omega

/-- The test is existence of an infinite thin NP subset. The positive
case passes to a direct image, even if the map has large fibers. -/
lemma push_selection (hs₀ : H3) (hc : H4) {t : List Bool → List Bool}
    (hp : PolyTime t) (ht : ∀ x, (t x).length = x.length + 1) {A : Lang}
    (hs : ∃ B : Lang, InNP B ∧ {y | B y}.Infinite ∧ (∀ y, B y → A (t y)) ∧
      ∀ y z, B y → B z → y.length = z.length → y = z) :
    ∃ B : Lang, InNP B ∧ {y | B y}.Infinite ∧ (∀ y, B y → A y) ∧
      ∀ y z, B y → B z → y.length = z.length → y = z := by
  obtain ⟨B, hB, hi, hsub, hu⟩ := hs
  refine ⟨fun y => ∃ x, B x ∧ t x = y, np_forward hs₀ hc hB hp ht,
    image_infinite ht hi, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hsub x hx
  · rintro _ _ ⟨x, hx, rfl⟩ ⟨w, hw, rfl⟩ he
    rw [ht, ht] at he
    exact congrArg t (hu x w hx hw (Nat.add_right_cancel he))

/-- Take preimages under h while a thin NP subset exists. Once no such
subset exists, every further preimage under f still has none, since
its image would provide one. A finite preimage would contradict the
respective hitting or selection hypothesis above a length cutoff.
Thus only four of the eight possible threefold compositions are needed. -/
lemma ordered_paths (hh : H1) (hf : H2) (hs₀ : H3) (hc : H4) :
    ∃ h f : List Bool → List Bool, PolyTime h ∧ PolyTime f ∧
      (∀ x, (h x).length = x.length + 1) ∧ (∀ x, (f x).length = x.length + 1) ∧
      ∀ A : Lang, InNP A → {y | A y}.Infinite →
        ∃ x, A (h (h (h x))) ∨ A (h (h (f x))) ∨ A (h (f (f x))) ∨ A (f (f (f x))) := by
  classical
  obtain ⟨h, ph, lh, thin⟩ := hh
  obtain ⟨f, pf, lf, select⟩ := hf
  let S : Lang → Prop := fun A => ∃ B : Lang, InNP B ∧ {y | B y}.Infinite ∧
    (∀ y, B y → A y) ∧ ∀ y z, B y → B z → y.length = z.length → y = z
  have via_h (A : Lang) (hs : S A) : {x | A (h x)}.Infinite := by
    intro hfin
    obtain ⟨n, hn⟩ := escape_tail lh hfin
    obtain ⟨B, hb, hi, hsub, hu⟩ := hs
    obtain ⟨x, hx, hy⟩ := thin _ (np_cut hs₀ hc hb n) (long_words hi n)
      (fun y z hy hz => hu y z hy.2 hz.2)
    exact hn x ⟨hx, hsub _ hy⟩
  have via_f (A : Lang) (ha : InNP A) (hi : {y | A y}.Infinite) (hs : ¬ S A) :
      {x | A (f x)}.Infinite ∧ ¬ S (fun x => A (f x)) := by
    refine ⟨?_, fun hb => hs (push_selection hs₀ hc pf lf hb)⟩
    intro hfin
    obtain ⟨n, hn⟩ := escape_tail lf hfin
    obtain ⟨B, hb, hbi, hsub, hu⟩ := select _ (np_cut hs₀ hc ha n) (long_words hi n) hn
    exact hs ⟨B, hb, hbi, fun y hy => (hsub y hy).2, hu⟩
  have back_h (A : Lang) (ha : InNP A) := np_back hs₀ hc ha ph lh
  have back_f (A : Lang) (ha : InNP A) := np_back hs₀ hc ha pf lf
  refine ⟨h, f, ph, pf, lh, lf, ?_⟩
  intro A ha hi
  by_cases s₁ : S A
  · have i₁ := via_h A s₁
    have a₁ := back_h A ha
    by_cases s₂ : S (fun x => A (h x))
    · have i₂ := via_h _ s₂
      have a₂ := back_h _ a₁
      by_cases s₃ : S (fun x => A (h (h x)))
      · obtain ⟨x, hx⟩ := (via_h _ s₃).nonempty
        exact ⟨x, .inl hx⟩
      · obtain ⟨x, hx⟩ := (via_f _ a₂ i₂ s₃).1.nonempty
        exact ⟨x, .inr (.inl hx)⟩
    · obtain ⟨i₂, ns⟩ := via_f _ a₁ i₁ s₂
      obtain ⟨x, hx⟩ := (via_f _ (back_f _ a₁) i₂ ns).1.nonempty
      exact ⟨x, .inr (.inr (.inl hx))⟩
  · obtain ⟨i₁, ns₁⟩ := via_f A ha hi s₁
    have a₁ := back_f _ ha
    obtain ⟨i₂, ns₂⟩ := via_f _ a₁ i₁ ns₁
    obtain ⟨x, hx⟩ := (via_f _ (back_f _ a₁) i₂ ns₂).1.nonempty
    exact ⟨x, .inr (.inr (.inr hx))⟩

/-- Three successive length increases pay for two choice bits and
one bit of net growth. Short inputs need separate default outputs. -/
lemma pack (hc : H4) (h f : List Bool → List Bool) (ph : PolyTime h) (pf : PolyTime f)
    (lh : ∀ x, (h x).length = x.length + 1) (lf : ∀ x, (f x).length = x.length + 1) :
    ∃ g : List Bool → List Bool, PolyTime g ∧ (∀ x, (g x).length = x.length + 1) ∧
      ∀ x, h (h (h x)) ∈ Set.range g ∧ h (h (f x)) ∈ Set.range g ∧
        h (f (f x)) ∈ Set.range g ∧ f (f (f x)) ∈ Set.range g := by
  let join := fun (p q : List Bool → List Bool) (e : List Bool) (w : List Bool) =>
    match w with
    | [] => e
    | b :: x => if b then p x else q x
  let left := join (h ∘ (h ∘ h)) (h ∘ (h ∘ f)) [false, false]
  let right := join (h ∘ (f ∘ f)) (f ∘ (f ∘ f)) [false, false]
  have phh := (hc _ _ ph ph).1
  have phf := (hc _ _ ph pf).1
  have pff := (hc _ _ pf pf).1
  have pl : PolyTime left :=
    (hc _ _ (hc _ _ ph phh).1 (hc _ _ ph phf).1).2.2 _
  have pr : PolyTime right :=
    (hc _ _ (hc _ _ ph pff).1 (hc _ _ pf pff).1).2.2 _
  refine ⟨join left right [false], (hc _ _ pl pr).2.2 _, ?_, ?_⟩
  · rintro (_ | ⟨a, _ | ⟨b, x⟩⟩)
    · rfl
    · cases a <;> rfl
    · cases a <;> cases b <;> simp [join, left, right, lh, lf]
  · intro x
    exact ⟨⟨true :: true :: x, rfl⟩, ⟨true :: false :: x, rfl⟩,
      ⟨false :: true :: x, rfl⟩, ⟨false :: false :: x, rfl⟩⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_np_intersecting_proof_complexity_generator.main := by
  intro hh hf hc hp
  obtain ⟨h, f, ph, pf, lh, lf, paths⟩ := ordered_paths hh hf hc hp
  obtain ⟨g, pg, lg, incl⟩ := pack hp h f ph pf lh lf
  refine ⟨g, pg, lg, ?_⟩
  intro A ha hi
  obtain ⟨x, hx⟩ := paths A ha hi
  obtain ⟨p, q, r, s⟩ := incl x
  have take (y : List Bool) (hy : y ∈ Set.range g) (hay : A y) : ∃ w, A (g w) := by
    obtain ⟨w, rfl⟩ := hy
    exact ⟨w, hay⟩
  rcases hx with hx | hx | hx | hx
  · exact take _ p hx
  · exact take _ q hx
  · exact take _ r hx
  · exact take _ s hx

end OMA.R_np_intersecting_proof_complexity_generator_R1
