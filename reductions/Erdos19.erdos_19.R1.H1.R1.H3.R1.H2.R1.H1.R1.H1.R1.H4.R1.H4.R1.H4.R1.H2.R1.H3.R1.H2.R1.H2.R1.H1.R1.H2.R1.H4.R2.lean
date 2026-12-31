import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-!
# Two blocks with four points and a point of degree five

Number the points so that `0` lies in five of the big blocks. It is enough to show that the big
blocks have a colouring with six colours, or a labeling, or that seven of them meet pairwise. A
labeling is a bijection `q` of the points with `Fin 13` and a colour `c b` for every big block, so
that intersecting blocks have different colours and, at each point `i` of `b`, the pair `{i, j}`
with `q i + q j = c b` lies in a big block (or `i = j`). Then every other pair gets the colour
`q i + q j`, and the whole hypergraph has a colouring with 13 colours. The four steps are the
positions of the two blocks with four points.
-/

open Finset

namespace E19TwoFours

open scoped Classical in
/-- Give the pair `{x, y}` the colour `q x + q y`; no pair is left over. -/
theorem no_labeling (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1) (M : Finset (Finset (Fin 13))) (hML : M ⊆ L)
    (hM : ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ #b) → Fin k)
        (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) ≤ 13) ∧
      ∀ B ⊆ univ.filter (fun v =>
          k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) = 13),
        B.Nonempty →
        ∃ x ∈ B, #(((M.filter fun e => #e = 2) \ univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B) ≤ 1)
    (q : Equiv.Perm (Fin 13)) (c : Finset (Fin 13) → Fin 13)
    (h1 : ∀ b ∈ L.filter (fun b => 3 ≤ #b), ∀ i ∈ b, ∃ j : Fin 13, q i + q j = c b ∧
      ∃ a ∈ L.filter (fun b => 3 ≤ #b), i ∈ a ∧ j ∈ a)
    (h2 : ∀ a ∈ L.filter (fun b => 3 ≤ #b), ∀ b ∈ L.filter (fun b => 3 ≤ #b), a ≠ b →
      (a ∩ b).Nonempty → c a ≠ c b) : False := by
  let N : Fin 13 → Finset (Finset (Fin 13)) := fun k =>
    (M.filter fun d => #d = 2).filter fun d => ∃ x y, x ≠ y ∧ d = {x,y} ∧ q x + q y = k
  have hR : ∀ k, ∀ d ∈ N k, ∀ x ∈ d, ∃ y, x ≠ y ∧ d = {x,y} ∧ q x + q y = k := by
    intro k d hd x hx
    obtain ⟨a, b, hab, rfl, hc⟩ := (mem_filter.mp hd).2
    rcases mem_insert.mp hx with rfl | hx
    · exact ⟨b, hab, rfl, hc⟩
    · rw [mem_singleton] at hx
      subst hx
      exact ⟨a, hab.symm, pair_comm _ _, by rw [add_comm]; exact hc⟩
  have hempty : ∀ d ∈ M.filter (fun d => #d = 2), d ∈ univ.biUnion N := by
    intro d hd
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp (mem_filter.mp hd).2
    exact mem_biUnion.mpr ⟨q x + q y, mem_univ _, mem_filter.mpr ⟨hd, x, y, hxy, rfl, rfl⟩⟩
  apply hM
  refine ⟨13, fun A => c A.1, N, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B hne hm
    exact h2 _ A.2 _ B.2 (fun h => hne (Subtype.ext h)) hm
  · intro k d hd d' hd' hne
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨y, -, rfl, hy⟩ := hR k d hd x hx
    obtain ⟨z, -, rfl, hz⟩ := hR k d' hd' x hx'
    have : y = z := q.injective (add_left_cancel (hy.trans hz.symm))
    exact hne (by rw [this])
  · intro A d hd
    rw [disjoint_left]
    intro x hxA hx
    obtain ⟨y, hxy, rfl, hy⟩ := hR _ d hd x hx
    obtain ⟨j, hj, B, hB, b1, b2⟩ := h1 _ A.2 x hxA
    have hjy : j = y := q.injective (add_left_cancel (hj.trans hy.symm))
    rw [hjy] at b2
    have hB := mem_filter.mp hB
    have hdM := mem_filter.mp (mem_filter.mp hd).1
    have hle := hlin B hB.1 {x,y} (hML hdM.1) (by
      rintro rfl; have := hB.2; rw [hdM.2] at this; omega)
    have hsub : ({x,y} : Finset (Fin 13)) ⊆ B ∩ {x,y} := subset_inter
      (insert_subset b1 (singleton_subset_iff.mpr b2)) (Subset.refl _)
    have := card_le_card hsub
    rw [hdM.2] at this
    omega
  · intro v
    rw [sdiff_eq_empty_iff_subset.mpr, card_empty]
    intro d hd
    have hd := mem_filter.mp hd
    exact hempty d (mem_filter.mpr ⟨hd.1, hd.2.1⟩)
  · intro B _ ⟨x, hx⟩
    refine ⟨x, hx, ?_⟩
    rw [sdiff_eq_empty_iff_subset.mpr hempty, filter_empty, card_empty]
    exact Nat.zero_le 1

end E19TwoFours

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R2

/-- The two blocks with four points: they are disjoint. -/
def H1 : Prop := ∀ F : Finset (Finset (Fin 13)), (∀ b ∈ F, #b = 3 ∨ #b = 4) →
  (∀ a ∈ F, ∀ b ∈ F, a ≠ b → #(a ∩ b) ≤ 1) → (∀ v : Fin 13, #(F.filter fun b => v ∈ b) ≤ 5) →
  #(F.filter fun b => (0 : Fin 13) ∈ b) = 5 → #(F.filter fun b => #b = 4) = 2 → 9 ≤ #F → #F ≤ 13 →
  (∀ a ∈ F, ∀ b ∈ F, a ≠ b → #a = 4 → #b = 4 → Disjoint a b) →
  (∃ c : Finset (Fin 13) → Fin 6, ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) ∨
  (∃ (q : Equiv.Perm (Fin 13)) (c : Finset (Fin 13) → Fin 13),
    (∀ b ∈ F, ∀ i ∈ b, ∃ j : Fin 13, q i + q j = c b ∧ ∃ a ∈ F, i ∈ a ∧ j ∈ a) ∧
    ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) ∨
  ∃ K ⊆ F, #K = 7 ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).Nonempty

/-- The two blocks with four points: both contain `0`. -/
def H2 : Prop := ∀ F : Finset (Finset (Fin 13)), (∀ b ∈ F, #b = 3 ∨ #b = 4) →
  (∀ a ∈ F, ∀ b ∈ F, a ≠ b → #(a ∩ b) ≤ 1) → (∀ v : Fin 13, #(F.filter fun b => v ∈ b) ≤ 5) →
  #(F.filter fun b => (0 : Fin 13) ∈ b) = 5 → #(F.filter fun b => #b = 4) = 2 → 9 ≤ #F → #F ≤ 13 →
  (∀ a ∈ F, ∀ b ∈ F, a ≠ b → #a = 4 → #b = 4 → 0 ∈ a ∧ 0 ∈ b) →
  (∃ c : Finset (Fin 13) → Fin 6, ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) ∨
  (∃ (q : Equiv.Perm (Fin 13)) (c : Finset (Fin 13) → Fin 13),
    (∀ b ∈ F, ∀ i ∈ b, ∃ j : Fin 13, q i + q j = c b ∧ ∃ a ∈ F, i ∈ a ∧ j ∈ a) ∧
    ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) ∨
  ∃ K ⊆ F, #K = 7 ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).Nonempty

/-- The two blocks with four points: they meet and exactly one contains `0`. -/
def H3 : Prop := ∀ F : Finset (Finset (Fin 13)), (∀ b ∈ F, #b = 3 ∨ #b = 4) →
  (∀ a ∈ F, ∀ b ∈ F, a ≠ b → #(a ∩ b) ≤ 1) → (∀ v : Fin 13, #(F.filter fun b => v ∈ b) ≤ 5) →
  #(F.filter fun b => (0 : Fin 13) ∈ b) = 5 → #(F.filter fun b => #b = 4) = 2 → 9 ≤ #F → #F ≤ 13 →
  (∀ a ∈ F, ∀ b ∈ F, a ≠ b → #a = 4 → #b = 4 → (a ∩ b).Nonempty ∧ (0 ∈ a ↔ 0 ∉ b)) →
  (∃ c : Finset (Fin 13) → Fin 6, ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) ∨
  (∃ (q : Equiv.Perm (Fin 13)) (c : Finset (Fin 13) → Fin 13),
    (∀ b ∈ F, ∀ i ∈ b, ∃ j : Fin 13, q i + q j = c b ∧ ∃ a ∈ F, i ∈ a ∧ j ∈ a) ∧
    ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) ∨
  ∃ K ⊆ F, #K = 7 ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).Nonempty

/-- The two blocks with four points: they meet and none contains `0`. -/
def H4 : Prop := ∀ F : Finset (Finset (Fin 13)), (∀ b ∈ F, #b = 3 ∨ #b = 4) →
  (∀ a ∈ F, ∀ b ∈ F, a ≠ b → #(a ∩ b) ≤ 1) → (∀ v : Fin 13, #(F.filter fun b => v ∈ b) ≤ 5) →
  #(F.filter fun b => (0 : Fin 13) ∈ b) = 5 → #(F.filter fun b => #b = 4) = 2 → 9 ≤ #F → #F ≤ 13 →
  (∀ a ∈ F, ∀ b ∈ F, a ≠ b → #a = 4 → #b = 4 → (a ∩ b).Nonempty ∧ 0 ∉ a ∧ 0 ∉ b) →
  (∃ c : Finset (Fin 13) → Fin 6, ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) ∨
  (∃ (q : Equiv.Perm (Fin 13)) (c : Finset (Fin 13) → Fin 13),
    (∀ b ∈ F, ∀ i ∈ b, ∃ j : Fin 13, q i + q j = c b ∧ ∃ a ∈ F, i ∈ a ∧ j ∈ a) ∧
    ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) ∨
  ∃ K ⊆ F, #K = 7 ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).Nonempty

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4 := by
  classical
  intro h1 h2 h3 h4 L L3 _ hlin _ hMcore h9 h13 _ _ _ hex4 hexD hleD hno6 _ hnoK7 _
  exfalso
  obtain ⟨M, hML, -, -, hM⟩ := hMcore
  obtain ⟨v, hv⟩ := hexD
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin 13), σ v = 0 := ⟨Equiv.swap v 0, Equiv.swap_apply_left _ _⟩
  obtain ⟨f, hf⟩ : ∃ f : Finset (Fin 13) → Finset (Fin 13), f = fun b => b.map σ.toEmbedding :=
    ⟨_, rfl⟩
  have hmem : ∀ b x, σ x ∈ f b ↔ x ∈ b := by intro b x; rw [hf]; simp
  have hmem' : ∀ b x, x ∈ f b ↔ σ.symm x ∈ b := by
    intro b x; rw [hf]; exact mem_map_equiv
  have hinj : Function.Injective f := by rw [hf]; exact map_injective _
  have hcard : ∀ b, #(f b) = #b := by intro b; rw [hf]; exact card_map _
  have hinter : ∀ a b, f a ∩ f b = f (a ∩ b) := by intro a b; rw [hf]; exact (map_inter _ _).symm
  have hne : ∀ a b, (f a ∩ f b).Nonempty ↔ (a ∩ b).Nonempty := by
    intro a b; rw [hinter, ← card_pos, hcard, card_pos]
  have hL3 : ∀ a ∈ L3, a ∈ L ∧ 3 ≤ #a := fun a ha => mem_filter.mp ha
  obtain ⟨b₁, hb1, b₂, hb2, hb12, hc1, hc2, hrest⟩ := hex4
  have hsz : ∀ a ∈ L3, #a = 3 ∨ #a = 4 := by
    intro a ha
    obtain ⟨g1, g2⟩ := hL3 a ha
    by_cases e1 : a = b₁
    · subst e1; exact Or.inr hc1
    by_cases e2 : a = b₂
    · subst e2; exact Or.inr hc2
    have := hrest a g1 e1 e2
    omega
  have hfour : L3.filter (fun b => #b = 4) = {b₁, b₂} := by
    ext a
    rw [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨g1, g2⟩
      by_contra hn
      rw [not_or] at hn
      have := hrest a (hL3 a g1).1 hn.1 hn.2
      omega
    · rintro (rfl | rfl)
      · exact ⟨mem_filter.mpr ⟨hb1, by omega⟩, hc1⟩
      · exact ⟨mem_filter.mpr ⟨hb2, by omega⟩, hc2⟩
  have hfilt : ∀ (P Q : Finset (Fin 13) → Prop) [DecidablePred P] [DecidablePred Q],
      (∀ b, P (f b) ↔ Q b) → #((L3.image f).filter P) = #(L3.filter Q) := by
    intro P Q _ _ h
    rw [filter_image, card_image_of_injective _ hinj]
    exact congrArg card (filter_congr fun b _ => h b)
  have s1 : ∀ b ∈ L3.image f, #b = 3 ∨ #b = 4 := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    rw [hcard]; exact hsz a ha
  have s2 : ∀ a ∈ L3.image f, ∀ b ∈ L3.image f, a ≠ b → #(a ∩ b) ≤ 1 := by
    intro a ha b hb hab
    obtain ⟨a', ha', rfl⟩ := mem_image.mp ha
    obtain ⟨b', hb', rfl⟩ := mem_image.mp hb
    rw [hinter, hcard]
    exact hlin a' (hL3 a' ha').1 b' (hL3 b' hb').1 fun h => hab (congrArg f h)
  have s3 : ∀ w : Fin 13, #((L3.image f).filter fun b => w ∈ b) ≤ 5 := by
    intro w
    rw [hfilt _ (fun b => σ.symm w ∈ b) fun b => hmem' b w]
    convert hleD (σ.symm w)
  have s4 : #((L3.image f).filter fun b => (0 : Fin 13) ∈ b) = 5 := by
    rw [hfilt _ (fun b => v ∈ b) fun b => by rw [← hσ]; exact hmem b v]
    convert hv
  have s5 : #((L3.image f).filter fun b => #b = 4) = 2 := by
    rw [hfilt _ (fun b => #b = 4) fun b => by rw [hcard], hfour, card_pair hb12]
  have hc : #(L3.image f) = #L3 := card_image_of_injective _ hinj
  have hpair : ∀ C : Finset (Fin 13) → Finset (Fin 13) → Prop, (∀ a b, C a b → C b a) →
      C (f b₁) (f b₂) →
      ∀ a ∈ L3.image f, ∀ b ∈ L3.image f, a ≠ b → #a = 4 → #b = 4 → C a b := by
    intro C hsymm hC a ha b hb hab g1 g2
    obtain ⟨a', ha', rfl⟩ := mem_image.mp ha
    obtain ⟨b', hb', rfl⟩ := mem_image.mp hb
    rw [hcard] at g1 g2
    have k1 : a' ∈ L3.filter (fun b => #b = 4) := mem_filter.mpr ⟨ha', g1⟩
    have k2 : b' ∈ L3.filter (fun b => #b = 4) := mem_filter.mpr ⟨hb', g2⟩
    rw [hfour, mem_insert, mem_singleton] at k1 k2
    rcases k1 with rfl | rfl <;> rcases k2 with rfl | rfl
    · exact absurd rfl hab
    · exact hC
    · exact hsymm _ _ hC
    · exact absurd rfl hab
  have hall : (∃ c : Finset (Fin 13) → Fin 6, ∀ a ∈ L3.image f, ∀ b ∈ L3.image f, a ≠ b →
      (a ∩ b).Nonempty → c a ≠ c b) ∨
      (∃ (q : Equiv.Perm (Fin 13)) (c : Finset (Fin 13) → Fin 13),
        (∀ b ∈ L3.image f, ∀ i ∈ b, ∃ j : Fin 13, q i + q j = c b ∧
          ∃ a ∈ L3.image f, i ∈ a ∧ j ∈ a) ∧
        ∀ a ∈ L3.image f, ∀ b ∈ L3.image f, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) ∨
      ∃ K ⊆ L3.image f, #K = 7 ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).Nonempty := by
    by_cases hd : Disjoint (f b₁) (f b₂)
    · exact h1 _ s1 s2 s3 s4 s5 (by rw [hc]; exact h9) (by rw [hc]; exact h13)
        (hpair _ (fun _ _ h => h.symm) hd)
    have hm : (f b₁ ∩ f b₂).Nonempty := by
      rwa [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty, not_not] at hd
    by_cases e1 : (0 : Fin 13) ∈ f b₁ <;> by_cases e2 : (0 : Fin 13) ∈ f b₂
    · exact h2 _ s1 s2 s3 s4 s5 (by rw [hc]; exact h9) (by rw [hc]; exact h13)
        (hpair (fun a b => 0 ∈ a ∧ 0 ∈ b) (fun _ _ h => ⟨h.2, h.1⟩) ⟨e1, e2⟩)
    · exact h3 _ s1 s2 s3 s4 s5 (by rw [hc]; exact h9) (by rw [hc]; exact h13)
        (hpair (fun a b => (a ∩ b).Nonempty ∧ (0 ∈ a ↔ 0 ∉ b))
          (fun a b h => ⟨by rw [inter_comm]; exact h.1, by have := h.2; tauto⟩)
          ⟨hm, by tauto⟩)
    · exact h3 _ s1 s2 s3 s4 s5 (by rw [hc]; exact h9) (by rw [hc]; exact h13)
        (hpair (fun a b => (a ∩ b).Nonempty ∧ (0 ∈ a ↔ 0 ∉ b))
          (fun a b h => ⟨by rw [inter_comm]; exact h.1, by have := h.2; tauto⟩)
          ⟨hm, by tauto⟩)
    · exact h4 _ s1 s2 s3 s4 s5 (by rw [hc]; exact h9) (by rw [hc]; exact h13)
        (hpair (fun a b => (a ∩ b).Nonempty ∧ 0 ∉ a ∧ 0 ∉ b)
          (fun a b h => ⟨by rw [inter_comm]; exact h.1, h.2.2, h.2.1⟩) ⟨hm, e1, e2⟩)
  have him : ∀ a ∈ L3, f a ∈ L3.image f := fun a ha => mem_image_of_mem f ha
  rcases hall with ⟨c, g⟩ | ⟨q, c, g1, g2⟩ | ⟨K, g1, g2, g3⟩
  · refine hno6 ⟨fun A => c (f A.1), fun A B hAB hm => ?_⟩
    exact g _ (him _ A.2) _ (him _ B.2) (fun h => hAB (Subtype.ext (hinj h))) ((hne _ _).mpr hm)
  · refine E19TwoFours.no_labeling L hlin M hML ?_ (σ.trans q) (fun b => c (f b)) ?_ ?_
    · convert hM
    · intro b hb i hi
      obtain ⟨j, k1, a, ha, k2, k3⟩ := g1 _ (him b hb) (σ i) ((hmem _ _).mpr hi)
      obtain ⟨a', ha', rfl⟩ := mem_image.mp ha
      refine ⟨σ.symm j, ?_, a', ha', (hmem _ _).mp k2, (hmem' _ _).mp k3⟩
      rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]; exact k1
    · intro a ha b hb hab hm
      exact g2 _ (him a ha) _ (him b hb) (fun h => hab (hinj h)) ((hne _ _).mpr hm)
  · obtain ⟨K', hK', rfl⟩ := subset_image_iff.mp g1
    refine hnoK7 ⟨K', hK', by rwa [card_image_of_injective _ hinj] at g2, ?_⟩
    intro a ha b hb hab
    exact (hne _ _).mp (g3 _ (mem_image_of_mem f ha) _ (mem_image_of_mem f hb) fun h => hab (hinj h))

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R2
