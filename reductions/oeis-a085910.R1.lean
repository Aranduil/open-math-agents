import OMAStatements.S_oeis_a085910

/-!
The greedy rule exchanges successive occurrences of the same forward gap, in
pairs. If a gap occurs a finite odd number of times its last occurrence returns
zero. Consequently the conjecture is equivalent to even cardinality of every
finite gap class. Singleton gaps and gaps occurring at least twice are separated
as the two arithmetic questions.
-/
namespace OMA.R_oeis_a085910_R1

open OMA.S_oeis_a085910
noncomputable section
/-- Positive prime indices whose forward prime gap equals the specified size. -/
private def fiber (g k : ℕ) : Prop := 1 ≤ k ∧ primeGap k = g

private def flipRank (i : ℕ) := if i % 2 = 0 then i + 1 else i - 1

private theorem flip_flip (i : ℕ) : flipRank (flipRank i) = i := by
  unfold flipRank
  split_ifs <;> omega

private theorem flip_ne (i : ℕ) : flipRank i ≠ i := by
  unfold flipRank
  split_ifs <;> omega

private theorem earlier_partner {u v : ℕ} (hv : v ≠ u) (hlt : v < flipRank u) :
    flipRank v < u := by
  unfold flipRank at *
  split_ifs at * <;> omega

private noncomputable def rankAt (g n : ℕ) := @Nat.count (fiber g) (Classical.decPred _) n
private noncomputable def partner (n : ℕ) :=
  Nat.nth (fiber (primeGap n)) (flipRank (rankAt (primeGap n) n))

private abbrev valid (g r : ℕ) := ∀ h : (Set.ofPred (fiber g)).Finite, r < h.toFinset.card

private theorem own_valid {g n : ℕ} (hn : fiber g n) : valid g (rankAt g n) := by
  classical
  intro h
  exact Nat.count_lt_card h hn

private theorem at_rank {g n : ℕ} (hn : fiber g n) : Nat.nth (fiber g) (rankAt g n) = n := by
  classical
  exact Nat.nth_count hn

private theorem rank_at {g i : ℕ} (h : valid g i) : rankAt g (Nat.nth (fiber g) i) = i := by
  classical
  exact Nat.count_nth h

private theorem valid_iff_pos {g i : ℕ} : valid g i ↔ 0 < Nat.nth (fiber g) i := by
  constructor
  · intro h
    exact (Nat.nth_mem i h).1
  · intro hpos h
    exact Nat.lt_card_toFinset_of_nth_ne_zero hpos.ne' h

private theorem partner_props {n : ℕ} (hn : 0 < n) (hp : 0 < partner n) :
    primeGap (partner n) = primeGap n ∧ partner (partner n) = n ∧ partner n ≠ n := by
  have hv := valid_iff_pos.mpr hp
  have hf := (Nat.nth_mem _ hv).2
  have hr : rankAt (primeGap n) (partner n) = flipRank (rankAt (primeGap n) n) := rank_at hv
  have he : partner (partner n) = n := by
    change Nat.nth (fiber (primeGap (partner n))) (flipRank (rankAt (primeGap (partner n)) (partner n))) = n
    change primeGap (partner n) = primeGap n at hf
    rw [hf, hr, flip_flip]
    exact at_rank ⟨hn,rfl⟩
  refine ⟨hf, he, ?_⟩
  intro h
  rw [h] at hr
  exact flip_ne _ hr.symm

private def value (k : ℕ) := if k = 0 then 0 else Nat.nth Nat.Prime k

private theorem pmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime

private theorem value_pos {k : ℕ} (hk : 0 < k) : 0 < value k := by
  rw [value, if_neg hk.ne']
  exact (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k).pos

private theorem value_inj : Function.Injective value := by
  intro i j h
  by_cases hi : i = 0
  · subst i
    by_contra hj
    exact (value_pos (Nat.pos_of_ne_zero (Ne.symm hj))).ne' h.symm
  by_cases hj : j = 0
  · subst j
    exact False.elim ((value_pos (Nat.pos_of_ne_zero hi)).ne' h)
  exact pmono.injective (by simpa [value,hi,hj] using h)

-- Every smaller eligible index would have been used by its partner already.
private theorem used_earlier {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hg : primeGap k = primeGap n) (hne : k ≠ n)
    (hlt : rankAt (primeGap n) k < flipRank (rankAt (primeGap n) n)) :
    0 < partner k ∧ partner k < n := by
  classical
  have fnn : fiber (primeGap n) n := ⟨hn,rfl⟩
  have fkn : fiber (primeGap n) k := ⟨hk,hg⟩
  have hne' : rankAt (primeGap n) k ≠ rankAt (primeGap n) n := by
    intro h
    exact hne (by rw [← at_rank fkn, h, at_rank fnn])
  have he := earlier_partner hne' hlt
  unfold partner
  rw [hg]
  exact ⟨valid_iff_pos.mp (fun h => he.trans (own_valid fnn h)), Nat.nth_lt_of_lt_count he⟩

private theorem greedy (n : ℕ) (hn : 0 < n) : a n = value (partner n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    let n := m + 1
    let candidates := {q : ℕ | ∃ k : ℕ, 1 ≤ k ∧ k ≠ n ∧ q = Nat.nth Nat.Prime k ∧
        primeGap k = primeGap n ∧ ∀ i : Fin m, a (i.val + 1) ≠ q}
    rw [a]
    change sInf candidates = value (partner n)
    have forbidden (k : ℕ) (hk : 0 < k) (hg : primeGap k = primeGap n) (hne : k ≠ n)
        (avail : ∀ i : Fin m, a (i.val + 1) ≠ Nat.nth Nat.Prime k) :
        flipRank (rankAt (primeGap n) n) ≤ rankAt (primeGap n) k := by
      by_contra! hlt
      obtain ⟨hj,hj'⟩ := used_earlier hn hk hg hne hlt
      have hback := (partner_props hk hj).2.1
      let i : Fin m := ⟨partner k - 1, by dsimp [n] at hj'; omega⟩
      have hi : i.val + 1 = partner k := by dsimp [i]; omega
      apply avail i
      rw [hi,ih (partner k) hj' hj,hback,value,if_neg hk.ne']
    by_cases hp : 0 < partner n
    · obtain ⟨hg, hback, hne⟩ := partner_props hn hp
      have mem : value (partner n) ∈ candidates := by
        refine ⟨partner n,hp,hne,by simp [value,hp.ne'],hg,?_⟩
        intro i hi
        have hi' : i.val + 1 < n := by dsimp [n]; omega
        rw [ih _ hi' (by omega)] at hi
        have he : partner (i.val+1) = partner n := value_inj (by simpa [value,hp.ne'] using hi)
        have hp' : 0 < partner (i.val+1) := he ▸ hp
        have hb := (partner_props (by omega : 0 < i.val+1) hp').2.1
        rw [he,hback] at hb
        omega
      refine le_antisymm (Nat.sInf_le mem) (le_csInf ⟨_,mem⟩ ?_)
      rintro q ⟨k,hk,hne,rfl,hg',havail⟩
      have hfk : fiber (primeGap n) k := ⟨hk,hg'⟩
      have hle := Nat.nth_le_nth' (forbidden k hk hg' hne havail) (own_valid hfk)
      rw [at_rank hfk] at hle
      change partner n ≤ k at hle
      rw [value,if_neg hp.ne']
      exact pmono.monotone hle
    · have he : candidates = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro q ⟨k,hk,hne,rfl,hg,havail⟩
        have hle := forbidden k hk hg hne havail
        exact hp (valid_iff_pos.mp (fun h => hle.trans_lt (own_valid ⟨hk,hg⟩ h)))
      simp [he,value,Nat.eq_zero_of_not_pos hp]

/-- Finite odd size is an exact obstruction, including when the cardinality is one. -/
theorem parity_criterion : (type_of% @OMA.S_oeis_a085910.main) ↔
    ∀ g (h : (Set.ofPred (fiber g)).Finite), Even h.toFinset.card := by
  classical
  constructor
  · intro hb g hf
    by_contra! ho
    have hm : hf.toFinset.card % 2 = 1 := by
      rw [Nat.even_iff] at ho
      omega
    let i := hf.toFinset.card - 1
    have hi : i < hf.toFinset.card := by dsimp [i]; omega
    let n := Nat.nth (fiber g) i
    have fnn : fiber g n := Nat.nth_mem_of_lt_card hf hi
    have hr : rankAt g n = i := rank_at (fun _ => hi)
    have hs : flipRank i = hf.toFinset.card := by
      simp only [flipRank,i]; split <;> omega
    have hp : partner n = 0 := by
      unfold partner
      rw [fnn.2,hr,hs]
      exact Nat.nth_of_card_le hf (le_refl _)
    have hz := (hb.1 fnn.1).1
    rw [greedy n fnn.1,hp] at hz
    exact Nat.not_prime_zero hz
  · intro he
    have hp {n : ℕ} (hn : 1 ≤ n) : 0 < partner n := by
      apply valid_iff_pos.mp
      intro hf
      obtain ⟨k,hk⟩ := he (primeGap n) hf
      have hr := own_valid (show fiber (primeGap n) n from ⟨hn,rfl⟩) hf
      dsimp [flipRank]
      split <;> omega
    have ha {n : ℕ} (hn : 1 ≤ n) : a n = Nat.nth Nat.Prime (partner n) := by
      rw [greedy n hn,value,if_neg (hp hn).ne']
    refine ⟨?_,?_,?_⟩
    · intro n hn
      change 1 ≤ n at hn
      rw [ha hn]
      refine ⟨Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _,?_⟩
      have hh := pmono (hp hn)
      simpa using hh.ne'
    · intro n hn k hk h
      rw [ha hn,ha hk] at h
      have h' := congrArg partner (pmono.injective h)
      simpa only [(partner_props hn (hp hn)).2.1,(partner_props hk (hp hk)).2.1] using h'
    · rintro q ⟨hq,hq2⟩
      obtain ⟨k,_,heq⟩ := Nat.exists_lt_card_nth_eq hq
      have hk : 1 ≤ k := by
        by_contra! hh
        have : k = 0 := by omega
        simp [this] at heq
        exact hq2 heq.symm
      refine ⟨partner k,hp hk,?_⟩
      rw [ha (hp hk),(partner_props hk (hp hk)).2.1,heq]

/-- No gap occurs just once among the odd primes. -/
def H1 : Prop := ∀ g (h : (Set.ofPred (fun k => 1 ≤ k ∧ primeGap k = g)).Finite), h.toFinset.card ≠ 1

/-- A repeated gap with finitely many occurrences has even multiplicity. -/
def H2 : Prop := ∀ g (h : (Set.ofPred (fun k => 1 ≤ k ∧ primeGap k = g)).Finite),
  2 ≤ h.toFinset.card → Even h.toFinset.card

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a085910.main := by
  intro single repeated
  apply parity_criterion.mpr
  intro g hf
  have hs : hf.toFinset.card ≠ 1 := single g hf
  by_cases hc : hf.toFinset.card = 0
  · simp [hc]
  · have htwo : 2 ≤ hf.toFinset.card := by omega
    exact repeated g hf htwo

end
end OMA.R_oeis_a085910_R1
