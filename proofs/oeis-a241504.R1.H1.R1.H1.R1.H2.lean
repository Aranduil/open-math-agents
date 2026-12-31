import OMAReductions.R_oeis_a241504_R1_H1_R1_H1_R1

open OMA.S_oeis_a241504

private def genParts : ℕ → ℕ → ℕ → List (List ℕ)
  | _, _, 0 => [[]]
  | _, 0, _ + 1 => []
  | 0, _ + 1, _ + 1 => []
  | fuel + 1, k + 1, n + 1 =>
    (if k + 1 ≤ n + 1 then (genParts fuel (k + 1) (n + 1 - (k + 1))).map ((k + 1) :: ·) else []) ++
    genParts fuel k (n + 1)

private lemma mem_genParts_iff :
    ∀ fuel k n : ℕ, k + n ≤ fuel → ∀ l : List ℕ,
      l ∈ genParts fuel k n ↔
        l.Pairwise (· ≥ ·) ∧ (∀ x ∈ l, 0 < x ∧ x ≤ k) ∧ l.sum = n := by
  intro fuel
  induction fuel with
  | zero =>
    intro k n hle l
    have hk0 : k = 0 := by omega
    have hn0 : n = 0 := by omega
    subst hk0; subst hn0
    simp only [genParts, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨_, hpos, hsum⟩
      cases l with
      | nil => rfl
      | cons a t =>
        have ha := (hpos a (by simp)).1
        simp only [List.sum_cons] at hsum
        omega
  | succ fuel ih =>
    intro k n hle l
    cases n with
    | zero =>
      simp only [genParts, List.mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨_, hpos, hsum⟩
        cases l with
        | nil => rfl
        | cons a t =>
          have ha := (hpos a (by simp)).1
          simp only [List.sum_cons] at hsum
          omega
    | succ m =>
      cases k with
      | zero =>
        simp only [genParts, List.not_mem_nil, false_iff, not_and]
        intro _ hpos hsum
        cases l with
        | nil => simp at hsum
        | cons a t =>
          have ha := hpos a (by simp)
          omega
      | succ k =>
        rw [genParts, List.mem_append]
        constructor
        · intro h
          rcases h with hl | hr
          · split_ifs at hl with hkm
            · rcases List.mem_map.mp hl with ⟨t, ht, rfl⟩
              have hle1 : (k + 1) + (m + 1 - (k + 1)) ≤ fuel := by omega
              obtain ⟨hpw, hbd, hsum⟩ := (ih (k + 1) (m + 1 - (k + 1)) hle1 t).mp ht
              refine ⟨List.pairwise_cons.mpr ⟨fun x hx => (hbd x hx).2, hpw⟩, ?_, ?_⟩
              · intro x hx
                rcases List.mem_cons.mp hx with rfl | hxt
                · exact ⟨by omega, le_rfl⟩
                · exact hbd x hxt
              · simp only [List.sum_cons, hsum]
                omega
            · simp at hl
          · have hle2 : k + (m + 1) ≤ fuel := by omega
            obtain ⟨hpw, hbd, hsum⟩ := (ih k (m + 1) hle2 l).mp hr
            refine ⟨hpw, fun x hx => ⟨(hbd x hx).1, le_trans (hbd x hx).2 (Nat.le_succ k)⟩, hsum⟩
        · rintro ⟨hpw, hbd, hsum⟩
          cases l with
          | nil => simp at hsum
          | cons a t =>
            have ha := hbd a (by simp)
            by_cases hak : a = k + 1
            · subst hak
              left
              have hkm : k + 1 ≤ m + 1 := by
                simp only [List.sum_cons] at hsum
                omega
              rw [if_pos hkm]
              refine List.mem_map.mpr ⟨t, ?_, rfl⟩
              have hle1 : (k + 1) + (m + 1 - (k + 1)) ≤ fuel := by omega
              refine (ih (k + 1) (m + 1 - (k + 1)) hle1 t).mpr ⟨(List.pairwise_cons.mp hpw).2, ?_, ?_⟩
              · intro x hx
                exact hbd x (List.mem_cons_of_mem _ hx)
              · simp only [List.sum_cons] at hsum
                omega
            · right
              have hale : a ≤ k := by omega
              have hle2 : k + (m + 1) ≤ fuel := by omega
              refine (ih k (m + 1) hle2 (a :: t)).mpr ⟨hpw, ?_, hsum⟩
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hxt
              · exact ⟨ha.1, hale⟩
              · have hxa : x ≤ a := (List.pairwise_cons.mp hpw).1 x hxt
                exact ⟨(hbd x (List.mem_cons_of_mem _ hxt)).1, le_trans hxa hale⟩

private lemma nodup_genParts : ∀ fuel k n : ℕ, k + n ≤ fuel → (genParts fuel k n).Nodup := by
  intro fuel
  induction fuel with
  | zero =>
    intro k n hle
    have hk0 : k = 0 := by omega
    have hn0 : n = 0 := by omega
    subst hk0; subst hn0
    simp [genParts]
  | succ fuel ih =>
    intro k n hle
    cases n with
    | zero => simp [genParts]
    | succ m =>
      cases k with
      | zero => simp [genParts]
      | succ k =>
        rw [genParts, List.nodup_append]
        refine ⟨?_, ih k (m + 1) (by omega), ?_⟩
        · split_ifs with hkm
          · exact (ih (k + 1) (m + 1 - (k + 1)) (by omega)).map (fun _ _ h => (List.cons.inj h).2)
          · exact List.nodup_nil
        · intro l1 hl1 l2 hl2 heq
          subst heq
          split_ifs at hl1 with hkm
          · rcases List.mem_map.mp hl1 with ⟨t, _, rfl⟩
            have hbd := ((mem_genParts_iff fuel k (m + 1) (by omega) ((k + 1) :: t)).mp hl2).2.1 (k + 1) (by simp)
            omega
          · simp at hl1

private lemma eq_of_pairwise_ge_of_coe_eq {a b : List ℕ}
    (ha : a.Pairwise (· ≥ ·)) (hb : b.Pairwise (· ≥ ·))
    (hcoe : (a : Multiset ℕ) = (b : Multiset ℕ)) : a = b := by
  have hperm : a.reverse.Perm b.reverse :=
    (List.reverse_perm a).trans ((Multiset.coe_eq_coe.mp hcoe).trans (List.reverse_perm b).symm)
  have har : a.reverse.Pairwise (· ≤ ·) := List.pairwise_reverse.mpr ha
  have hbr : b.reverse.Pairwise (· ≤ ·) := List.pairwise_reverse.mpr hb
  have hrev : a.reverse = b.reverse :=
    hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) har hbr
  simpa using congrArg List.reverse hrev

private lemma card_partition_eq_genParts (n : ℕ) :
    Fintype.card (Nat.Partition n) = (genParts (2 * n) n n).length := by
  have hfuel : n + n ≤ 2 * n := by omega
  have e1 : Nat.Partition n ≃ { l : List ℕ // l ∈ genParts (2 * n) n n } :=
    { toFun := fun p =>
        ⟨(p.parts.sort (· ≤ ·)).reverse, by
          rw [mem_genParts_iff (2 * n) n n hfuel]
          refine ⟨List.pairwise_reverse.mpr (Multiset.pairwise_sort p.parts (· ≤ ·)), ?_, ?_⟩
          · intro x hx
            have hxm : x ∈ p.parts := by
              rw [List.mem_reverse, Multiset.mem_sort] at hx
              exact hx
            exact ⟨p.parts_pos hxm, Nat.Partition.le_of_mem_parts hxm⟩
          · rw [List.sum_reverse, ← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]⟩
      invFun := fun l =>
        ⟨(l.1 : Multiset ℕ),
          fun hi => (((mem_genParts_iff (2 * n) n n hfuel l.1).mp l.2).2.1 _ hi).1,
          by rw [Multiset.sum_coe]; exact ((mem_genParts_iff (2 * n) n n hfuel l.1).mp l.2).2.2⟩
      left_inv := fun p => by
        ext1
        dsimp only
        rw [Multiset.coe_reverse]
        exact Multiset.sort_eq p.parts (· ≤ ·)
      right_inv := fun l => by
        ext1
        dsimp only
        have h1 : (((l.1 : Multiset ℕ).sort (· ≤ ·)).reverse).Pairwise (· ≥ ·) :=
          List.pairwise_reverse.mpr (Multiset.pairwise_sort _ (· ≤ ·))
        have h2 : l.1.Pairwise (· ≥ ·) := ((mem_genParts_iff (2 * n) n n hfuel l.1).mp l.2).1
        have hcoe : ((((l.1 : Multiset ℕ).sort (· ≤ ·)).reverse : List ℕ) : Multiset ℕ) =
            (l.1 : Multiset ℕ) := by
          rw [Multiset.coe_reverse]
          exact Multiset.sort_eq (l.1 : Multiset ℕ) (· ≤ ·)
        exact eq_of_pairwise_ge_of_coe_eq h1 h2 hcoe }
  have e2 : { l : List ℕ // l ∈ genParts (2 * n) n n } ≃
      { l : List ℕ // l ∈ (genParts (2 * n) n n).toFinset } :=
    Equiv.subtypeEquivRight (fun _ => List.mem_toFinset.symm)
  rw [Fintype.card_congr (e1.trans e2), Fintype.card_coe,
    List.toFinset_card_of_nodup (nodup_genParts (2 * n) n n hfuel)]

private lemma isPart_2 : IsPartitionNumber 2 := ⟨2, by rw [card_partition_eq_genParts]; decide⟩
private lemma isPart_3 : IsPartitionNumber 3 := ⟨3, by rw [card_partition_eq_genParts]; decide⟩
private lemma isPart_5 : IsPartitionNumber 5 := ⟨4, by rw [card_partition_eq_genParts]; decide⟩
private lemma isPart_7 : IsPartitionNumber 7 := ⟨5, by rw [card_partition_eq_genParts]; decide⟩

private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | f + 1, b, e, m =>
    if e == 0 then 1
    else
      let half := powModAux f ((b * b) % m) (e / 2) m
      if e % 2 == 1 then (b * half) % m else half

private lemma powModAux_spec (m : ℕ) :
    ∀ f b e : ℕ, e < 2 ^ f → ((powModAux f b e m : ℕ) : ZMod m) = (b : ZMod m) ^ e := by
  intro f
  induction f with
  | zero =>
    intro b e he
    have he0 : e = 0 := by omega
    subst he0
    simp [powModAux]
  | succ f ih =>
    intro b e he
    simp only [powModAux]
    by_cases he0 : e = 0
    · subst he0; simp
    · have hbeq : (e == 0) = false := beq_false_of_ne he0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hdiv_lt : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
      have hih := ih ((b * b) % m) (e / 2) hdiv_lt
      have hmod : (((b * b) % m : ℕ) : ZMod m) = (b : ZMod m) * (b : ZMod m) := by
        rw [ZMod.natCast_mod]; push_cast; rfl
      rw [hmod] at hih
      by_cases hodd : e % 2 = 1
      · simp only [hodd, beq_self_eq_true, ↓reduceIte, ZMod.natCast_mod, Nat.cast_mul, hih]
        rw [← sq, ← pow_mul, ← pow_succ']
        congr 1; omega
      · have hbe : (e % 2 == 1) = false := beq_false_of_ne hodd
        simp only [hbe, Bool.false_eq_true, ↓reduceIte, hih]
        rw [← sq, ← pow_mul]
        congr 1; omega

private lemma mem_of_prime_dvd_prod {ps : List ℕ} (hprimes : ∀ a ∈ ps, a.Prime)
    {q : ℕ} (hq : q.Prime) (hdvd : q ∣ ps.prod) : q ∈ ps := by
  induction ps with
  | nil =>
    simp only [List.prod_nil] at hdvd
    exact absurd (Nat.le_of_dvd (by decide) hdvd) (by have := hq.two_le; omega)
  | cons a t ih =>
    simp only [List.prod_cons] at hdvd
    rcases hq.dvd_mul.mp hdvd with hqa | hqt
    · have hap : a.Prime := hprimes a (by simp)
      have heq : q = a := (hap.eq_one_or_self_of_dvd q hqa).resolve_left hq.ne_one
      simp [heq]
    · exact List.mem_cons_of_mem a (ih (fun x hx => hprimes x (List.mem_cons_of_mem a hx)) hqt)

private lemma isPrimRoot_by_factors (p g : ℕ) (ps : List ℕ)
    (hp1 : 1 < p) (hlt : p - 1 < 2 ^ 10)
    (hprod : ps.prod = p - 1)
    (hprimes : ∀ a ∈ ps, a.Prime)
    (hpow1 : powModAux 10 g (p - 1) p % p = 1)
    (hpow_ne : ∀ q ∈ ps, powModAux 10 g ((p - 1) / q) p % p ≠ 1) :
    IsPrimitiveRoot (g : ZMod p) (p - 1) := by
  have hk : 0 < p - 1 := by omega
  have h1mod : 1 % p = 1 := Nat.mod_eq_of_lt hp1
  have h1cast : (1 : ZMod p) = ((1 : ℕ) : ZMod p) := by simp
  have h1 : (g : ZMod p) ^ (p - 1) = 1 := by
    rw [← powModAux_spec p 10 g (p - 1) hlt, h1cast, ZMod.natCast_eq_natCast_iff', h1mod]
    exact hpow1
  refine ⟨h1, fun l hl => ?_⟩
  set d := orderOf (g : ZMod p)
  have hdk : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one h1
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdk hk
  have hdeq : d = p - 1 := by
    by_contra hne
    obtain ⟨c, hc⟩ := hdk
    have hc1 : c ≠ 1 := by
      intro h
      rw [h, mul_one] at hc
      exact hne hc.symm
    obtain ⟨q, hqp, hqc⟩ := Nat.exists_prime_and_dvd hc1
    have hqk : q ∣ p - 1 := by rw [hc]; exact dvd_mul_of_dvd_right hqc d
    have hqmem : q ∈ ps := mem_of_prime_dvd_prod hprimes hqp (by rw [hprod]; exact hqk)
    have hdq : d ∣ (p - 1) / q := by
      obtain ⟨r, hr⟩ := hqc
      refine ⟨r, ?_⟩
      have hmul : (p - 1) / q * q = p - 1 := Nat.div_mul_cancel hqk
      have hprod_eq : d * r * q = p - 1 := by rw [hc, hr]; ring
      exact Nat.eq_of_mul_eq_mul_right hqp.pos (by linarith)
    have hpow_eq : (g : ZMod p) ^ ((p - 1) / q) = 1 := by
      obtain ⟨r, hr⟩ := hdq
      rw [hr, pow_mul, pow_orderOf_eq_one, one_pow]
    have hdiv_lt : (p - 1) / q < 2 ^ 10 := lt_of_le_of_lt (Nat.div_le_self _ _) hlt
    rw [← powModAux_spec p 10 g ((p - 1) / q) hdiv_lt, h1cast,
      ZMod.natCast_eq_natCast_iff', h1mod] at hpow_eq
    exact hpow_ne q hqmem hpow_eq
  rw [← hdeq]
  exact orderOf_dvd_of_pow_eq_one hl

private def hasSmallFactor (n : ℕ) : Bool :=
  [3, 5, 7, 11, 13, 17].any (fun d => decide (1 < d ∧ d < n ∧ d ∣ n))

private lemma hasSmallFactor_not_prime {n : ℕ} (h : hasSmallFactor n = true) : ¬ n.Prime := by
  simp only [hasSmallFactor, List.any_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨d, _, hd1, hdn, hdvd⟩
  intro hp
  rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h2
  · omega
  · omega

private lemma cand_primes_153_297 :
    ∀ k : Fin 37,
      let p := 153 + 4 * k.1
      hasSmallFactor p = true ∨
        p ∈ ([157, 173, 181, 193, 197, 229, 233, 241, 257, 269, 277, 281, 293] : List ℕ) := by
  decide

theorem OMA.solution : OMA.R_oeis_a241504_R1_H1_R1_H1_R1.H2 := by
  intro p hlo hhi hp _ hmod hnf
  have hmem := cand_primes_153_297 ⟨(p - 153) / 4, by omega⟩
  dsimp only at hmem
  have hpeq : 153 + 4 * ((p - 153) / 4) = p := by omega
  rw [hpeq] at hmem
  have hlist := hmem.resolve_left (fun hc => hasSmallFactor_not_prime hc hp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlist
  rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨5, by decide, by decide,
      isPrimRoot_by_factors 157 5 [2, 2, 3, 13] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      isPart_5⟩
  · exact ⟨2, by decide, by decide,
      isPrimRoot_by_factors 173 2 [2, 2, 43] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      isPart_2⟩
  · exact ⟨2, by decide, by decide,
      isPrimRoot_by_factors 181 2 [2, 2, 3, 3, 5] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      isPart_2⟩
  · exact ⟨5, by decide, by decide,
      isPrimRoot_by_factors 193 5 [2, 2, 2, 2, 2, 2, 3] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      isPart_5⟩
  · exact ⟨2, by decide, by decide,
      isPrimRoot_by_factors 197 2 [2, 2, 7, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      isPart_2⟩
  · exact ⟨7, by decide, by decide,
      isPrimRoot_by_factors 229 7 [2, 2, 3, 19] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      isPart_7⟩
  · exact ⟨3, by decide, by decide,
      isPrimRoot_by_factors 233 3 [2, 2, 2, 29] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      isPart_3⟩
  · exact ⟨7, by decide, by decide,
      isPrimRoot_by_factors 241 7 [2, 2, 2, 2, 3, 5] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      isPart_7⟩
  · exact absurd ⟨8, by decide⟩ hnf
  · exact ⟨2, by decide, by decide,
      isPrimRoot_by_factors 269 2 [2, 2, 67] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      isPart_2⟩
  · exact ⟨5, by decide, by decide,
      isPrimRoot_by_factors 277 5 [2, 2, 3, 23] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      isPart_5⟩
  · exact ⟨3, by decide, by decide,
      isPrimRoot_by_factors 281 3 [2, 2, 2, 5, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      isPart_3⟩
  · exact ⟨2, by decide, by decide,
      isPrimRoot_by_factors 293 2 [2, 2, 73] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      isPart_2⟩
