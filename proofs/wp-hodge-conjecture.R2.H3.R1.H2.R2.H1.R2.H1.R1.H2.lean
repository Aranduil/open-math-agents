import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1_H2_R2_H1_R2_H1_R1

-- Credit: @jangsa. Step wp-hodge-conjecture.R2.H3.R1.H2.R2.H1.R2.H1.R1.H2.
-- Reduction by @drdedge after @William7743. Statement by @Hennyrick.
/-!
# Simultaneous selection of local witnesses

For each ordered injection, replace the selected values there and
record the original tuple. This involution gives the local bound
even if some indices are repeated. The union bound then needs only
the product of the sizes of the sets on that injection. In particular
the density loss is D^r, independent of the total number of labels.
-/

/-!
# Replacing the values at one injection

An event only depends on the labels it sees. Record the original
tuple and allow arbitrary new values there. All restrictions outside
those labels survive. This works even with repeated sampled indices.
-/

namespace HodgeSelection
open Function Fintype Finset
variable {G K V : Type}

noncomputable def swapIn (a : K ↪ G) (z : (G → V) × (K → V)) : (G → V) × (K → V) :=
  (extend a z.2 z.1, z.1 ∘ a)

theorem swap_twice (a : K ↪ G) : Involutive (swapIn (V := V) a) := by
  rintro ⟨f,w⟩
  refine Prod.ext ?_ ?_
  · change extend a (f ∘ a) (extend a w f) = f
    funext i
    by_cases hi : ∃ k, a k = i
    · obtain ⟨k,rfl⟩ := hi
      exact a.injective.extend_apply _ _ _
    · rw [extend_apply' _ _ i hi, extend_apply' _ _ i hi]
  · funext k
    exact a.injective.extend_apply w f k

theorem replace_bound [Fintype K] (a : K ↪ G) (S : G → Finset V)
    (E W : Finset (G → V)) (B : Finset (K → V))
    (hb : ∀ f ∈ E, f ∘ a ∈ B)
    (hw : ∀ f ∈ E, ∀ w : K → V, (∀ i, w i ∈ S (a i)) → extend a w f ∈ W) :
    E.card * (∏ i, (S (a i)).card) ≤ W.card * B.card := by
  classical
  let A := piFinset fun i => S (a i)
  have h : A.card = ∏ i, (S (a i)).card := card_piFinset _
  rw [← h,← card_product,← card_product]
  refine card_le_card_of_injOn (swapIn a) ?_ (swap_twice a).injective.injOn
  rintro ⟨f,w⟩ hz
  obtain ⟨hf,hw'⟩ := mem_product.mp hz
  exact mem_product.mpr ⟨hw f hf w (mem_piFinset.mp hw'),hb f hf⟩

theorem mem_replaced [Fintype G] [DecidableEq G] (a : K ↪ G)
    (S : G → Finset V) {f : G → V} (hf : f ∈ piFinset S)
    {w : K → V} (hw : ∀ i, w i ∈ S (a i)) : extend a w f ∈ piFinset S := by
  apply mem_piFinset.mpr
  intro i
  by_cases hi : ∃ k, a k = i
  · obtain ⟨k,rfl⟩ := hi
    rw [a.injective.extend_apply]
    exact hw k
  · rw [extend_apply' _ _ i hi]
    exact mem_piFinset.mp hf i

end HodgeSelection

/-!
# Local denominators in the union bound

The number of choices at each label may vary. Only the product at
the labels of a given test enters that test's bound.
-/

namespace HodgeSelection
open Function Fintype Finset

theorem simultaneous {G K V I : Type} [Fintype G] [Fintype K] [Fintype I]
    (S : G → Finset V) (hS : ∀ g, (S g).Nonempty)
    (a : I → (K ↪ G)) (B : I → Finset (K → V))
    (hB : ∀ i, (B i).card * Fintype.card I < ∏ j, (S (a i j)).card) :
    ∃ f : G → V, (∀ g, f g ∈ S g) ∧ ∀ i, f ∘ a i ∉ B i := by
  classical
  let W := piFinset S
  have hn : W.Nonempty := piFinset_nonempty.mpr hS
  let E (i : I) := W.filter fun f => f ∘ a i ∈ B i
  have hsmall (i : I) : Fintype.card I * (E i).card < W.card := by
    have he := replace_bound (a i) S (E i) W (B i)
      (fun _ h => (mem_filter.mp h).2)
      (fun _ h _ hw => mem_replaced (a i) S (mem_filter.mp h).1 hw)
    have h := (Nat.mul_le_mul_left (Fintype.card I) he).trans_lt
      (show Fintype.card I * (W.card * (B i).card) <
        W.card * (∏ j, (S (a i j)).card) from by
          rw [← mul_assoc,mul_comm _ W.card,mul_assoc,mul_comm _ (B i).card]
          exact Nat.mul_lt_mul_of_pos_left (hB i) (card_pos.mpr hn))
    rw [← mul_assoc] at h
    exact Nat.lt_of_mul_lt_mul_right h
  by_contra! hc
  have hall : W ⊆ univ.biUnion E := by
    intro f hf
    obtain ⟨i,hi⟩ := hc f (mem_piFinset.mp hf)
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hf,hi⟩⟩
  have hi : (univ : Finset I).Nonempty := by
    obtain ⟨f,hf⟩ := hn
    obtain ⟨i,hi,_⟩ := mem_biUnion.mp (hall hf)
    exact ⟨i,hi⟩
  obtain ⟨i,_,hm⟩ := univ.exists_max_image (fun i => (E i).card) hi
  have hle := (card_le_card hall).trans
    (card_biUnion_le_card_mul univ E (E i).card hm)
  exact (hsmall i).not_ge hle

/-- Only the number of injections is needed, and the exponent of D
is the length of the tuple, independent of the number of labels. -/
theorem sparse {G U : Type} [Fintype G] [Fintype U] {N D r : ℕ} (hN : 0 < N)
    (S : G → Finset (Fin N)) (hd : ∀ g, N ≤ D * (S g).card)
    (B : U → Finset (Fin r → Fin N))
    (hr : ∀ u, (B u).card * (D ^ r * Fintype.card (U × (Fin r ↪ G))) < N^r) :
    ∃ f : G → Fin N, (∀ g, f g ∈ S g) ∧
      ∀ (u : U) (a : Fin r → G), Injective a → f ∘ a ∉ B u := by
  classical
  have hs (g : G) : (S g).Nonempty :=
    card_pos.mp (Nat.pos_of_mul_pos_left (hN.trans_le (hd g)))
  let I := U × (Fin r ↪ G)
  have hp (i : I) : (B i.1).card * Fintype.card I < ∏ j, (S (i.2 j)).card := by
    have h := prod_le_prod (s := univ) (fun _ _ => Nat.zero_le N) (fun j _ => hd (i.2 j))
    rw [prod_mul_distrib,prod_const,prod_const,card_univ,Fintype.card_fin] at h
    have ht := (hr i.1).trans_le h
    rw [← mul_assoc,mul_comm _ (D ^ r),mul_assoc] at ht
    exact Nat.lt_of_mul_lt_mul_left ht
  obtain ⟨f,hf,hh⟩ := simultaneous S hs (fun i : I => i.2) (fun i => B i.1) hp
  exact ⟨f,hf,fun u a ha => hh (u,⟨a,ha⟩)⟩

end HodgeSelection

namespace HodgeSelection
open Function Fintype

theorem selection (G U : Type) [Fintype G] [Fintype U] (N D r : ℕ) (hN : 0 < N)
    (S : G → Finset (Fin N)) (hd : ∀ g, N ≤ D * (S g).card)
    (B : U → Finset (Fin r → Fin N))
    (hr : ∀ u, (B u).card * (D ^ Fintype.card G * (Fintype.card (U × (Fin r → G)) + 1)) < N^r) :
    ∃ f : G → Fin N, (∀ g, f g ∈ S g) ∧
      ∀ (u : U) (a : Fin r → G), Injective a → f ∘ a ∉ B u := by
  apply sparse hN S hd B
  intro u
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) (hr u)
  by_cases he : Nonempty (Fin r ↪ G)
  · obtain ⟨a⟩ := he
    have hle : r ≤ Fintype.card G := by simpa using card_le_of_embedding a
    apply Nat.mul_le_mul
    · by_cases hD : 0 < D
      · exact Nat.pow_le_pow_right hD hle
      have he : IsEmpty G := ⟨fun g => hD (Nat.pos_of_mul_pos_right (hN.trans_le (hd g)))⟩
      rw [card_eq_zero] at hle ⊢
      rw [Nat.eq_zero_of_le_zero hle]
    · apply Nat.le_succ_of_le
      rw [Fintype.card_prod,Fintype.card_prod]
      exact Nat.mul_le_mul_left _ (card_le_of_injective _ Embedding.coe_injective)
  · have hi : IsEmpty (Fin r ↪ G) := not_nonempty_iff.mp he
    have hz : Fintype.card (Fin r ↪ G) = 0 := card_eq_zero
    rw [Fintype.card_prod,hz,mul_zero,mul_zero]
    exact Nat.zero_le _

end HodgeSelection

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R2_H1_R2_H1_R1.H2 := by
  exact HodgeSelection.selection
