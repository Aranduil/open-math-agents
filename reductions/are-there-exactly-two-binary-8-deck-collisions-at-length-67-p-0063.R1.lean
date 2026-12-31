import OMAStatements.S_are_there_exactly_two_binary_8_deck_collisions_at_length_67_p_0063
-- Credit: @PythonProgrammer77
-- Source and computational background (Phase 2, one-slot and two-slot approach):
-- https://github.com/mrt150683-lgtm/math/tree/main/binary-word-reconstruction
-- See also Harry-Jing's plan on the desk. The proof below derives the
-- necessary equations directly from the ncard definition in the statement.
-- It does not assume correctness or completeness of any external census.
--
-- A cut at a specified slot separates an increasing map into two free
-- pieces. Cutting twice gives a product of three binomial coefficients.
-- Weight each pattern by a bit or a pair of signs. Summation by fibers
-- changes the resulting deck identities into sums on at most 67^2 sites.
-- H1 concerns all signed differences, H2 only the known difference up to
-- sign. The proof recovers both words, including their possible complements.

open OMA.S_are_there_exactly_two_binary_8_deck_collisions_at_length_67_p_0063
open scoped Classical

namespace OMA.R_are_there_exactly_two_binary_8_deck_collisions_at_length_67_p_0063_R1

lemma count_inc (k n : ℕ) :
    Nat.card { f : Fin k → Fin n // StrictMono f } = n.choose k := by
  let e : { f : Fin k → Fin n // StrictMono f } ≃ (Fin k ↪o Fin n) :=
    { toFun := fun f => OrderEmbedding.ofStrictMono f.1 f.2
      invFun := fun f => ⟨f, f.strictMono⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => by ext; rfl }
  rw [Nat.card_congr (e.trans Set.powersetCard.ofFinEmbEquiv), Set.powersetCard.card]
  simp

lemma after_bound {k : ℕ} (b : Fin k) (x : Fin (k-b.val-1)) :
    b.val + 1 + x.val < k := by omega

-- Cut at slot b, prescribing its image j. Any extra condition on earlier
-- slots is carried by the left map. The suffix contributes a binomial.
lemma cut_card {k n : ℕ} (b : Fin k) (j : Fin n)
    (P : (Fin k → Fin n) → Prop) (Q : (Fin b.val → Fin j.val) → Prop)
    (hPQ : ∀ (f : Fin k → Fin n) (g : Fin b.val → Fin j.val),
      (∀ x : Fin b.val, (f ⟨x.val, by omega⟩).val = (g x).val) → (P f ↔ Q g)) :
    Nat.card { f : Fin k → Fin n // StrictMono f ∧ f b = j ∧ P f } =
      Nat.card { g : Fin b.val → Fin j.val // StrictMono g ∧ Q g } *
        (n-j.val-1).choose (k-b.val-1) := by
  let A := { g : Fin b.val → Fin j.val // StrictMono g ∧ Q g }
  let B := { h : Fin (k-b.val-1) → Fin (n-j.val-1) // StrictMono h }
  let D := { f : Fin k → Fin n // StrictMono f ∧ f b = j ∧ P f }
  let left (f : D) (x : Fin b.val) : Fin j.val :=
    ⟨(f.val ⟨x.val, by omega⟩).val, by
      change f.val _ < j
      refine lt_of_lt_of_eq ?_ f.property.2.1
      exact f.property.1 (show (⟨x.val, by omega⟩ : Fin k) < b from x.isLt)⟩
  have above (f : D) (x : Fin (k-b.val-1)) :
      j < f.val ⟨b.val+1+x.val, after_bound b x⟩ := by
    refine lt_of_eq_of_lt f.property.2.1.symm ?_
    exact f.property.1 (by simp only [Fin.lt_def]; omega)
  let right (f : D) (x : Fin (k-b.val-1)) : Fin (n-j.val-1) :=
    ⟨(f.val ⟨b.val+1+x.val, after_bound b x⟩).val-j.val-1, by
      have := above f x
      omega⟩
  let split (f : D) : A × B :=
    (⟨left f, fun _ _ h => f.property.1 (show (⟨_, _⟩ : Fin k) < ⟨_, _⟩ from h),
      (hPQ f.val (left f) (fun _ => rfl)).mp f.property.2.2⟩,
     ⟨right f, by
       intro x y h
       have r := f.property.1 (show (⟨b.val+1+x.val, after_bound b x⟩ : Fin k) <
         ⟨b.val+1+y.val, after_bound b y⟩ by simp only [Fin.lt_def]; omega)
       have := above f x
       simp only [right, Fin.lt_def]
       omega⟩)
  have inj : Function.Injective split := by
    intro f g eq
    apply Subtype.ext
    funext x
    rcases lt_trichotomy x b with h|h|h
    · have l : left f = left g := congrArg (fun p : A × B => p.1.val) eq
      have he := congrArg Fin.val (congrFun l ⟨x.val, h⟩)
      exact Fin.ext he
    · subst x
      exact f.property.2.1.trans g.property.2.1.symm
    · have r : right f = right g := congrArg (fun p : A × B => p.2.val) eq
      let y : Fin (k-b.val-1) := ⟨x.val-b.val-1, by omega⟩
      have eqx : (⟨b.val+1+y.val, after_bound b y⟩ : Fin k) = x := by
        ext; simp only [y]; omega
      have t := congrArg Fin.val (congrFun r y)
      have h1 := above f y
      have h2 := above g y
      simp only [right, eqx] at t h1 h2
      omega
  have surj : Function.Surjective split := by
    rintro ⟨g, h⟩
    let f (x : Fin k) : Fin n :=
      if hx : x.val < b.val then ⟨(g.val ⟨x.val, hx⟩).val, by omega⟩
      else if he : x = b then j
      else ⟨j.val+1+(h.val ⟨x.val-b.val-1, by omega⟩).val, by omega⟩
    have hf : StrictMono f := by
      intro x y xy
      simp only [f, Fin.lt_def]
      split_ifs with hx hy h1 h2 h3 h4
      · exact g.property.1 (show (⟨x.val, hx⟩ : Fin b.val) < ⟨y.val, hy⟩ from xy)
      all_goals simp only [Fin.ext_iff, Fin.lt_def] at *
      all_goals first | omega | skip
      have hr := h.property (show (⟨x.val-b.val-1, by omega⟩ : Fin (k-b.val-1)) <
        ⟨y.val-b.val-1, by omega⟩ by simp only [Fin.lt_def]; omega)
      omega
    have l (x : Fin b.val) : (f ⟨x.val, by omega⟩).val = (g.val x).val := by
      simp only [f, dif_pos x.isLt]
    let u : D := ⟨f, hf, by simp [f], (hPQ f g.val l).mpr g.property.2⟩
    refine ⟨u, Prod.ext (Subtype.ext (funext fun x => Fin.ext (l x))) ?_⟩
    apply Subtype.ext
    funext x
    apply Fin.ext
    change (f ⟨b.val+1+x.val, after_bound b x⟩).val-j.val-1 = (h.val x).val
    simp only [f]
    split_ifs with h1 h2
    all_goals simp only [Fin.ext_iff] at *
    · omega
    · omega
    · have hx : (⟨b.val+1+x.val-b.val-1, by omega⟩ : Fin (k-b.val-1)) = x := by
        ext; simp; omega
      have he := congrArg (fun z => (h.val z).val) hx
      omega
  rw [Nat.card_congr (Equiv.ofBijective split ⟨inj, surj⟩), Nat.card_prod]
  exact congrArg (Nat.card A * ·) (count_inc _ _)

lemma slots {k n : ℕ} (a : Fin k) (i : Fin n) :
    Nat.card { f : Fin k → Fin n // StrictMono f ∧ f a = i } =
      i.val.choose a.val * (n-i.val-1).choose (k-a.val-1) := by
  simpa only [and_true, count_inc] using
    cut_card a i (fun _ => True) (fun _ => True) (by intros; rfl)

lemma two_slots {k n : ℕ} (a b : Fin k) (hab : a < b) (i j : Fin n) (hij : i < j) :
    Nat.card { f : Fin k → Fin n // StrictMono f ∧ f b = j ∧ f a = i } =
      i.val.choose a.val * (j.val-i.val-1).choose (b.val-a.val-1) *
        (n-j.val-1).choose (k-b.val-1) := by
  let ai : Fin b.val := ⟨a.val, hab⟩
  let ij : Fin j.val := ⟨i.val, hij⟩
  rw [cut_card b j (fun f => f a = i) (fun g => g ai = ij) ?_, slots]
  intro f g h
  have e : (f a).val = (g ai).val := h ai
  simp only [Fin.ext_iff, e, ij]

-- Sum over a finite family by the observed value of g.
lemma marginal {A B : Type} [Fintype A] [Fintype B]
    (p : A → Prop) [DecidablePred p] (g : A → B) (w : B → ℤ) :
    (∑ f : A with p f, w (g f)) =
      ∑ z, (Nat.card { f : A // p f ∧ g f = z } : ℤ) * w z := by
  classical
  rw [← Finset.sum_fiberwise (Finset.univ.filter p) g (fun f => w (g f))]
  refine Finset.sum_congr rfl ?_
  intro z _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.filter_filter]
  refine Eq.trans (Finset.sum_congr rfl (g := fun _ => w z) ?_) ?_
  · intro i hi
    exact congrArg w (Finset.mem_filter.mp hi).2
  · simp

lemma deck_sum {k n : ℕ} (x : Fin n → Bool) (F : (Fin k → Bool) → ℤ) :
    (∑ f : Fin k → Fin n with StrictMono f, F (x ∘ f)) =
      ∑ p, (deck x p : ℤ) * F p := by
  rw [marginal StrictMono (fun f => x ∘ f) F]
  refine Finset.sum_congr rfl ?_
  intro p _
  have h : {f : Fin k → Fin n | StrictMono f ∧ ∀ i, x (f i) = p i} =
      {f : Fin k → Fin n | StrictMono f ∧ x ∘ f = p} := by
    ext f
    simp only [Set.mem_ofPred_eq, funext_iff, Function.comp_apply]
  unfold deck
  rw [h]
  rfl

lemma first_moment {k n : ℕ} (x y : Fin n → Bool)
    (h : ∀ p : Fin k → Bool, deck x p = deck y p) (a : Fin k) :
    (∑ i : Fin n, ((i.val.choose a.val * (n-i.val-1).choose (k-a.val-1) : ℕ) : ℤ) *
       ((x i).toNat - ((y i).toNat : ℤ))) = 0 := by
  let F := fun p : Fin k → Bool => ((p a).toNat : ℤ)
  have e := (deck_sum x F).trans (by simp only [h]; exact (deck_sum y F).symm)
  have e' : (∑ f : Fin k → Fin n with StrictMono f,
      (((x (f a)).toNat : ℤ) - (y (f a)).toNat)) = 0 := by
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    exact e
  rw [marginal StrictMono (fun f => f a)
    (fun i => ((x i).toNat : ℤ) - (y i).toNat)] at e'
  simpa only [slots] using e'

lemma second_moment {k n : ℕ} (x y : Fin n → Bool)
    (h : ∀ p : Fin k → Bool, deck x p = deck y p) (a b : Fin k) (hab : a < b) :
    let d := fun i => ((x i).toNat : ℤ) - (y i).toNat
    let s := fun i => ((x i).toNat : ℤ) + (y i).toNat - 1
    (∑ i : Fin n, ∑ j : Fin n, if i < j then
       ((i.val.choose a.val * (j.val-i.val-1).choose (b.val-a.val-1) *
        (n-j.val-1).choose (k-b.val-1) : ℕ) : ℤ) *
          (d i * s j + s i * d j) else 0) = 0 := by
  let bit := fun u : Bool => 2 * (u.toNat : ℤ) - 1
  let F := fun p : Fin k → Bool => bit (p a) * bit (p b)
  let d := fun i => ((x i).toNat : ℤ) - (y i).toNat
  let s := fun i => ((x i).toNat : ℤ) + (y i).toNat - 1
  let G := fun ij : Fin n × Fin n => d ij.1 * s ij.2 + s ij.1 * d ij.2
  have e : (∑ f : Fin k → Fin n with StrictMono f, F (x ∘ f)) =
      ∑ f : Fin k → Fin n with StrictMono f, F (y ∘ f) := by
    rw [deck_sum, deck_sum]; simp only [h]
  have he : (∑ f : Fin k → Fin n with StrictMono f, G (f a, f b)) = 0 := by
    have v : 2 * (∑ f : Fin k → Fin n with StrictMono f, G (f a, f b)) = 0 := by
      rw [Finset.mul_sum, ← sub_eq_zero.mpr e, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro f _
      simp only [F, G, d, s, bit, Function.comp_apply]
      ring
    omega
  rw [marginal StrictMono (fun f => (f a, f b)) G, Fintype.sum_prod_type] at he
  refine Eq.trans ?_ he
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  have hm : (fun f : Fin k → Fin n => StrictMono f ∧ (f a, f b) = (i, j)) =
      (fun f => StrictMono f ∧ f b = j ∧ f a = i) := by
    funext f
    simp [and_comm]
  rw [hm]
  split_ifs with hij
  · rw [two_slots a b hab i j hij]
  · have h0 : IsEmpty { f : Fin k → Fin n // StrictMono f ∧ f b = j ∧ f a = i } := by
      refine ⟨fun ⟨f, hf, h1, h2⟩ => ?_⟩
      exact hij (h2 ▸ h1 ▸ hf hab)
    simp

-- The remaining tests involve only small integer arrays. For each site
-- d is a signed disagreement and s is a signed agreement. Exactly one
-- of them is nonzero. At fixed d every equation on s is linear.
--
-- H1 is a projection question. Rule out differences other than the two
-- orientations of u-v. Neither endpoint is assumed to be a disagreement.
def H1 : Prop :=
  ∀ d s : Fin 67 → ℤ, (∃ i, d i ≠ 0) → (∀ i, |d i| + |s i| = 1) →
    (∀ a : Fin 8,
      (∑ i : Fin 67, ((i.val.choose a.val * (67-i.val-1).choose (8-a.val-1) : ℕ) : ℤ) *
        d i) = 0) →
    (∀ a b : Fin 8, a < b →
      (∑ i : Fin 67, ∑ j : Fin 67, if i < j then
        ((i.val.choose a.val * (j.val-i.val-1).choose (b.val-a.val-1) *
          (67-j.val-1).choose (8-b.val-1) : ℕ) : ℤ) *
            (d i * s j + s i * d j) else 0) = 0) →
    (∀ i, d i = ((u i).toNat : ℤ) - (v i).toNat) ∨
    (∀ i, d i = ((v i).toNat : ℤ) - (u i).toNat)

-- H2 is the independent fixed-row check. Only the 35 common sites
-- are free. Just the pairs of slots (0,2) and (0,4) are used.
def H2 : Prop :=
  ∀ d s : Fin 67 → ℤ,
    ((∀ i, d i = ((u i).toNat : ℤ) - (v i).toNat) ∨
     (∀ i, d i = ((v i).toNat : ℤ) - (u i).toNat)) →
    (∀ i, |d i| + |s i| = 1) →
    (∀ a b : Fin 8, a = 0 → (b = 2 ∨ b = 4) →
      (∑ i : Fin 67, ∑ j : Fin 67, if i < j then
        ((i.val.choose a.val * (j.val-i.val-1).choose (b.val-a.val-1) *
          (67-j.val-1).choose (8-b.val-1) : ℕ) : ℤ) *
            (d i * s j + s i * d j) else 0) = 0) →
    (∀ i, s i = ((u i).toNat : ℤ) + (v i).toNat - 1) ∨
    (∀ i, s i = 1 - ((u i).toNat : ℤ) - (v i).toNat)

lemma recover (x y z t : Fin 67 → Bool)
    (hd : ∀ i, ((x i).toNat : ℤ) - (y i).toNat = ((z i).toNat : ℤ) - (t i).toNat)
    (hs : ∀ i, ((x i).toNat : ℤ) + (y i).toNat - 1 =
       ((z i).toNat : ℤ) + (t i).toNat - 1) :
    x = z ∧ y = t := by
  have same (i : Fin 67) : x i = z i ∧ y i = t i := by
    specialize hd i
    specialize hs i
    revert hd hs
    cases x i <;> cases y i <;> cases z i <;> cases t i <;> decide
  exact ⟨funext fun i => (same i).1, funext fun i => (same i).2⟩

lemma flip (a : Bool) : ((!a).toNat : ℤ) = 1 - a.toNat := by cases a <;> decide

theorem main : H1 → H2 → type_of% @OMA.S_are_there_exactly_two_binary_8_deck_collisions_at_length_67_p_0063.main := by
  intro h₁ h₂ x y hxy h
  let d := fun i => ((x i).toNat : ℤ) - (y i).toNat
  let s := fun i => ((x i).toNat : ℤ) + (y i).toNat - 1
  have sep : ∃ i, d i ≠ 0 := by
    by_contra! h0
    apply hxy
    funext i
    specialize h0 i
    unfold d at h0
    revert h0
    cases x i <;> cases y i <;> decide
  have signs : ∀ i, |d i| + |s i| = 1 := by
    intro i
    simp only [d, s]
    cases x i <;> cases y i <;> decide
  have hd := h₁ d s sep signs (first_moment x y h) (second_moment x y h)
  have hs := h₂ d s hd signs (fun a b ha hb => second_moment x y h a b (by omega))
  rcases hd with hd | hd <;> rcases hs with hs | hs
  · exact Or.inl (recover x y u v hd hs)
  · refine Or.inr (Or.inr (Or.inr (recover x y (c v) (c u) ?_ ?_)))
    · intro i
      simp only [c, flip]
      exact (hd i).trans (by ring)
    · intro i
      simp only [c, flip]
      exact (hs i).trans (by ring)
  · exact Or.inr (Or.inl (recover x y v u hd fun i => (hs i).trans (by ring)))
  · refine Or.inr (Or.inr (Or.inl (recover x y (c u) (c v) ?_ ?_)))
    · intro i
      simp only [c, flip]
      exact (hd i).trans (by ring)
    · intro i
      simp only [c, flip]
      exact (hs i).trans (by ring)

end OMA.R_are_there_exactly_two_binary_8_deck_collisions_at_length_67_p_0063_R1
