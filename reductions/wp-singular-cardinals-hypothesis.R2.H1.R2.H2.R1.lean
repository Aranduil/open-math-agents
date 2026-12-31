import OMAReductions.R_wp_singular_cardinals_hypothesis_R2_H1_R2

/-!
Credit: @qixingyiguan
Reduce simultaneous thinning to eventual domination of many rows
in one canonical product. H1 removes row-dependent finite exceptions.
-/
open Cardinal Ordinal Set Order
open OMA.R_wp_singular_cardinals_hypothesis_R2 (union_bound)

namespace OMA.R_wp_singular_cardinals_hypothesis_R2_H1_R2_H2_R1

def H1 : Prop :=
  ∀ (I : Type) (c : Cardinal.{0}), ℵ₀ ≤ c →
  ∀ (Y : ℕ → Type), (∀ n, #(Y n) ≤ c) →
  ∀ (f : I → ∀ n, Y n) (P : ∀ n, Y n → Prop) (S : Set I), c < #S →
    (∀ i ∈ S, ∃ N : ℕ, ∀ n ≥ N, P n (f i n)) →
    ∃ T : Set I, T ⊆ S ∧ c < #T ∧ ∀ n,
      (∃ y : Y n, ∀ i ∈ T, f i n = y) ∨ (∀ i ∈ T, P n (f i n))

def H2 : Prop :=
  (aleph.{0} ω).IsStrongLimit →
  ∃ (m : ℕ) (c : Cardinal.{0}), (2 : Cardinal.{0}) ^ ℵ₀ < aleph m ∧
    aleph ω ≤ c ∧ c < aleph (aleph 1).ord ∧
    let X (n : ℕ) := (succ (aleph.{0} ((m+n : ℕ) : Ordinal))).ord.ToType
    ∀ g : (succ c).ord.ToType → ∀ n, X n,
      ∃ b : ∀ n, X n, c < #({i | ∃ N : ℕ, ∀ n ≥ N, g i n ≤ b n} : Set (succ c).ord.ToType)

lemma pick_large {I J : Type} {c : Cardinal.{0}} (hc : ℵ₀ ≤ c) (hj : #J ≤ c)
    {S : Set I} (hs : c < #S) (A : J → Set I) (cover : S ⊆ ⋃ j, A j) :
    ∃ j, c < #(A j) := by
  by_contra! small
  exact hs.not_ge ((Cardinal.mk_le_mk_of_subset cover).trans (union_bound c hc hj A small))

theorem remove_exceptions : H1 := by
  intro I c hc Y hy f P S hs h
  let A (N : ℕ) := {i ∈ S | ∀ n ≥ N, P n (f i n)}
  have cover : S ⊆ ⋃ N, A N := by
    intro i hi
    obtain ⟨N, hn⟩ := h i hi
    exact Set.mem_iUnion.mpr ⟨N, hi, hn⟩
  obtain ⟨N, big⟩ := pick_large hc (Cardinal.mk_nat.le.trans hc) hs A cover
  have fixInitial (k : ℕ) : ∃ T : Set I, T ⊆ A N ∧ c < #T ∧
      ∀ n < k, ∃ y : Y n, ∀ i ∈ T, f i n = y := by
    induction k with
    | zero => exact ⟨A N, Subset.rfl, big, fun n hn => (Nat.not_lt_zero n hn).elim⟩
    | succ k ih =>
      obtain ⟨U, sub, large, fixed⟩ := ih
      let B (y : Y k) := {i ∈ U | f i k = y}
      have all : U ⊆ ⋃ y, B y := fun i hi => Set.mem_iUnion.mpr ⟨f i k, hi, rfl⟩
      obtain ⟨y, hy'⟩ := pick_large hc (hy k) large B all
      refine ⟨B y, fun _ hi => sub hi.1, hy', ?_⟩
      intro n hn
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with lt | rfl
      · obtain ⟨z, hz⟩ := fixed n lt
        exact ⟨z, fun i hi => hz i hi.1⟩
      · exact ⟨y, fun _ hi => hi.2⟩
  obtain ⟨T, sub, large, fixed⟩ := fixInitial N
  refine ⟨T, fun _ hi => (sub hi).1, large, ?_⟩
  intro n
  rcases lt_or_ge n N with hn | hn
  · exact Or.inl (fixed n hn)
  · exact Or.inr (fun i hi => (sub hi).2 n hn)

theorem main : H1 → H2 → OMA.R_wp_singular_cardinals_hypothesis_R2_H1_R2.H2 := by
  classical
  intro repair dominate sl
  obtain ⟨m,c,hm,hc,hi,dom⟩ := dominate sl
  refine ⟨m,c,hm,hc,hi,?_⟩
  intro Y sz f
  let X (n : ℕ) := (succ (aleph.{0} ((m+n : ℕ) : Ordinal))).ord.ToType
  have xs (n : ℕ) : #(X n) = succ (aleph ((m+n : ℕ) : Ordinal)) :=
    Cardinal.mk_ord_toType _
  have emb (n : ℕ) : Nonempty (Y n ↪ X n) :=
    (Cardinal.le_def _ _).mp ((sz n).trans_eq (xs n).symm)
  let e (n : ℕ) := Classical.choice (emb n)
  let g (i : (succ c).ord.ToType) (n : ℕ) := e n (f i n)
  obtain ⟨b, hb⟩ := dom g
  have low (n : ℕ) : #(Y n) ≤ c :=
    (sz n).trans ((Order.succ_le_iff.mpr
      (aleph_lt_aleph.mpr (Ordinal.natCast_lt_omega0 _))).trans hc)
  obtain ⟨T, _, big, th⟩ := repair _ c ((aleph0_le_aleph _).trans hc) Y low f
    (fun n y => e n y ≤ b n) _ hb (fun _ hi => hi)
  refine ⟨T, big, ?_⟩
  intro n
  rcases th n with ⟨y, hy⟩ | h
  · have sub : (fun i => f i n) '' T ⊆ {y} := by
      rintro _ ⟨i, hi, rfl⟩
      exact hy i hi
    apply (Cardinal.mk_le_mk_of_subset sub).trans
    rw [Cardinal.mk_singleton]
    exact Cardinal.one_le_iff_ne_zero.mpr (aleph_pos _).ne'
  · have cap : #(Set.Iic (b n)) ≤ aleph ((m+n : ℕ) : Ordinal) := by
      have lt := Cardinal.mk_Iic_lt (b n) (by rw [xs]; exact (Ordinal.type_toType _).symm)
        (by rw [xs]; exact (aleph0_le_aleph _).trans (le_succ _))
      exact Order.lt_succ_iff.mp (lt.trans_eq (xs n))
    rw [← Cardinal.mk_image_eq (e n).injective]
    refine le_trans (Cardinal.mk_le_mk_of_subset ?_) cap
    rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact h i hi

end OMA.R_wp_singular_cardinals_hypothesis_R2_H1_R2_H2_R1
