import OMAStatements.S_mo_424040_c2

/-!
Proof for `mo-424040-c2`.
1. `count321 n = queueCount n`: prove `Avoids321 σ` iff `σ` is strictly increasing on both
   exceedances `{i | i < σ i}` and non-exceedances `{i | σ i ≤ i}`, biject with parity-FIFO
   valid traces, and relate traces to `queueCountFrom` by induction.
2. Parent values `n ∈ [1, 7]` and `count321 4 = 2`, `count123 4 = 3` by `decide` on
   `queueCount` and `Equiv.Perm (Fin 4)`.
3. Odd-`n` bijection `count123 (2k+1) = count321 (2k+1)` by `σ ↦ Fin.revPerm.trans σ`.
4. Equality of `count132, count213, count231, count312` via reversal conjugation, inversion,
   and the parity-flip symmetry of the `132`-avoiding splitting recurrence.
5. Exact ternary-Catalan closed forms for `count132` via Raney's cyclic-shift lemma on
   `{1, -2}` words of length `3m + k` with `m` copies of `-2`.
-/

namespace MO424040C2

open OMA.S_mo_424040_c2

/-! ### Small reusable helpers -/

private lemma card_fin_lt {n : ℕ} (a : Fin n) :
    (Finset.univ.filter (fun x : Fin n => x < a)).card = a.val := by
  have h : (Finset.univ.filter (fun x : Fin n => x < a)).card = (Finset.range a.val).card :=
    Finset.card_bij (fun x _ => x.val)
      (fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)
      (fun _ _ _ _ h => Fin.ext h)
      (fun m hm => ⟨⟨m, lt_trans (Finset.mem_range.mp hm) a.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
  rw [h, Finset.card_range]

private lemma card_fin_le {n : ℕ} (a : Fin n) :
    (Finset.univ.filter (fun x : Fin n => x ≤ a)).card = a.val + 1 := by
  have h : (Finset.univ.filter (fun x : Fin n => x ≤ a)).card = (Finset.range (a.val + 1)).card :=
    Finset.card_bij (fun x _ => x.val)
      (fun x hx => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hx).2))
      (fun _ _ _ _ h => Fin.ext h)
      (fun m hm => ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ (Finset.mem_range.mp hm)⟩, rfl⟩)
  rw [h, Finset.card_range]

private lemma card_fin_gt {n : ℕ} (a : Fin n) :
    (Finset.univ.filter (fun x : Fin n => a < x)).card = n - 1 - a.val := by
  have h : (Finset.univ.filter (fun x : Fin n => a < x)).card = (Finset.Ico (a.val + 1) n).card :=
    Finset.card_bij (fun x _ => x.val)
      (fun x hx => Finset.mem_Ico.mpr ⟨Nat.succ_le_of_lt (Finset.mem_filter.mp hx).2, x.2⟩)
      (fun _ _ _ _ h => Fin.ext h)
      (fun m hm => ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_succ_le (Finset.mem_Ico.mp hm).1⟩, rfl⟩)
  rw [h, Nat.card_Ico]; omega

private lemma fin_strictMono_eq {n k : ℕ} (f g : Fin k → Fin n)
    (hf : StrictMono f) (hg : StrictMono g)
    (hrange : Set.range f = Set.range g) : f = g := by
  funext i
  have hle : ∀ (u v : Fin k → Fin n), StrictMono u → StrictMono v →
      Set.range u ⊆ Set.range v → ∀ t : Fin k, v t ≤ u t := by
    intro u v hu hv hsub t
    rcases t with ⟨m, hm⟩
    induction m using Nat.strongRecOn with
    | ind m ih =>
      have hmem : u ⟨m, hm⟩ ∈ Set.range v := hsub ⟨⟨m, hm⟩, rfl⟩
      rcases hmem with ⟨j, hj⟩
      by_contra hlt; push Not at hlt
      have hjt : j < ⟨m, hm⟩ := by
        by_contra hge; push Not at hge
        exact hlt.not_ge (hj ▸ hv.monotone hge)
      have hih := ih j.val hjt j.2
      have hlt2 : u j < u ⟨m, hm⟩ := hu hjt
      exact (lt_of_le_of_lt hih hlt2).not_ge (by rw [hj])
  exact le_antisymm (hle g f hg hf hrange.symm.subset i) (hle f g hf hg hrange.subset i)

/-! ### Part 1: `count321 n = queueCount n` -/

private lemma avoids321_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Avoids321 σ ↔
      (∀ a b : Fin n, a < σ a → b < σ b → a < b → σ a < σ b) ∧
      (∀ a b : Fin n, σ a ≤ a → σ b ≤ b → a < b → σ a < σ b) := by
  constructor
  · intro h
    constructor
    · intro a b _ hb hab
      by_contra hle; push Not at hle
      have hlt : σ b < σ a := lt_of_le_of_ne hle fun heq => hab.ne (σ.injective heq.symm)
      let S : Finset (Fin n) := Finset.univ.filter (fun y => y < σ b)
      let T : Finset (Fin n) := Finset.univ.filter (fun x => x ≤ b)
      let U : Finset (Fin n) := S.image σ.symm
      have hUcard : U.card = (σ b).val := by
        rw [Finset.card_image_of_injective _ σ.symm.injective, card_fin_lt]
      have haT : a ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.le⟩
      have haU : a ∉ U := by
        simp only [U, S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        rintro ⟨y, hy, hya⟩
        have : σ a = y := (congrArg σ hya).symm.trans (by simp)
        exact (hlt.trans (this ▸ hy)).false
      have hcard_lt : (U ∩ T).card < U.card := by
        have hsub : U ∩ T ⊆ T.erase a := fun x hx =>
          Finset.mem_erase.mpr ⟨fun heq => haU (heq ▸ (Finset.mem_inter.mp hx).1),
            (Finset.mem_inter.mp hx).2⟩
        have hle1 : (U ∩ T).card ≤ (T.erase a).card := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem haT, card_fin_le] at hle1
        have hblt : b.val < (σ b).val := hb
        omega
      have hne_diff : (U \ T).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have : U ∩ T = U := Finset.inter_eq_left.mpr (Finset.sdiff_eq_empty_iff_subset.mp hemp)
        rw [this] at hcard_lt; exact lt_irrefl _ hcard_lt
      rcases hne_diff with ⟨c, hc⟩
      have hcU : c ∈ U := (Finset.mem_sdiff.mp hc).1
      have hcT : c ∉ T := (Finset.mem_sdiff.mp hc).2
      have hbc : b < c := by
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hcT; exact hcT
      have hcb : σ c < σ b := by
        simp only [U, S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hcU
        rcases hcU with ⟨y, hy, rfl⟩; simpa using hy
      exact h a b c hab hbc ⟨hlt, hcb⟩
    · intro a b ha _ hab
      by_contra hle; push Not at hle
      have hlt : σ b < σ a := lt_of_le_of_ne hle fun heq => hab.ne (σ.injective heq.symm)
      let T : Finset (Fin n) := Finset.univ.filter (fun x => x < a)
      let S : Finset (Fin n) := Finset.univ.filter (fun y => y ≤ σ a)
      let W : Finset (Fin n) := T.image σ
      have hWcard : W.card = a.val := by
        rw [Finset.card_image_of_injective _ σ.injective, card_fin_lt]
      have hsbS : σ b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt.le⟩
      have hsbW : σ b ∉ W := by
        simp only [W, T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        rintro ⟨x, hx, hxb⟩
        have : x = b := σ.injective hxb
        exact (hab.trans (this ▸ hx)).false
      have hcard_lt : (W ∩ S).card < W.card := by
        have hsaS : σ a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
        have hsaW : σ a ∉ W := by
          simp only [W, T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          rintro ⟨x, hx, hxa⟩
          exact hx.ne (σ.injective hxa)
        have hsub : W ∩ S ⊆ (S.erase (σ b)).erase (σ a) := fun y hy =>
          Finset.mem_erase.mpr ⟨fun heq => hsaW (heq ▸ (Finset.mem_inter.mp hy).1),
            Finset.mem_erase.mpr ⟨fun heq => hsbW (heq ▸ (Finset.mem_inter.mp hy).1),
              (Finset.mem_inter.mp hy).2⟩⟩
        have hle1 : (W ∩ S).card ≤ ((S.erase (σ b)).erase (σ a)).card := Finset.card_le_card hsub
        have hsaS' : σ a ∈ S.erase (σ b) := Finset.mem_erase.mpr ⟨hlt.ne', hsaS⟩
        rw [Finset.card_erase_of_mem hsaS', Finset.card_erase_of_mem hsbS, card_fin_le] at hle1
        have halt : (σ a).val ≤ a.val := ha
        have hpos : 0 < (σ a).val := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
        omega
      have hne_diff : (W \ S).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have : W ∩ S = W := Finset.inter_eq_left.mpr (Finset.sdiff_eq_empty_iff_subset.mp hemp)
        rw [this] at hcard_lt; exact lt_irrefl _ hcard_lt
      rcases hne_diff with ⟨y, hy⟩
      have hyW : y ∈ W := (Finset.mem_sdiff.mp hy).1
      have hyS : y ∉ S := (Finset.mem_sdiff.mp hy).2
      simp only [W, T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hyW
      rcases hyW with ⟨c, hca, rfl⟩
      have hsc : σ a < σ c := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hyS; exact hyS
      exact h c a b hca hab ⟨hsc, hlt⟩
  · rintro ⟨hI, hP⟩ i j k hij hjk ⟨h1, h2⟩
    by_cases hi : i < σ i
    · by_cases hj : j < σ j
      · exact (hI i j hi hj hij).not_gt h1
      · push Not at hj
        by_cases hk : k < σ k
        · exact (hI i k hi hk (hij.trans hjk)).not_gt (h2.trans h1)
        · push Not at hk; exact (hP j k hj hk hjk).not_gt h2
    · push Not at hi
      by_cases hj : j < σ j
      · by_cases hk : k < σ k
        · exact (hI j k hj hk hjk).not_gt h2
        · push Not at hk; exact (hP i k hi hk (hij.trans hjk)).not_gt (h2.trans h1)
      · push Not at hj; exact (hP i j hi hj hij).not_gt h1

private def validTrace : ℕ → List Bool → List Bool → List (Bool × Bool) → Bool
  | _, iq, qq, [] => iq.isEmpty && qq.isEmpty
  | k, iq, qq, (bI, bV) :: rest =>
    let pk := decide (k % 2 = 0)
    match bI, bV with
    | false, false =>
      match qq with
      | [] => validTrace (k + 1) iq [] rest
      | q :: qs => (q == pk) && validTrace (k + 1) iq (qs ++ [pk]) rest
    | true, false =>
      validTrace (k + 1) (iq ++ [pk]) (qq ++ [pk]) rest
    | false, true =>
      match iq, qq with
      | i :: is, q :: qs => (i == pk) && (q == pk) && validTrace (k + 1) is qs rest
      | _, _ => false
    | true, true =>
      match iq with
      | i :: is => (i == pk) && validTrace (k + 1) (is ++ [pk]) qq rest
      | [] => false

private lemma queueCountFrom_succ (k : ℕ) (iq qq : List Bool) (r : ℕ) :
    queueCountFrom k iq qq (r + 1) =
      (match qq with
       | [] => queueCountFrom (k + 1) iq [] r
       | q :: qs => if q == decide (k % 2 = 0) then queueCountFrom (k + 1) iq (qs ++ [decide (k % 2 = 0)]) r else 0) +
      queueCountFrom (k + 1) (iq ++ [decide (k % 2 = 0)]) (qq ++ [decide (k % 2 = 0)]) r +
      (match iq, qq with
       | i :: is, q :: qs => if (i == decide (k % 2 = 0)) && (q == decide (k % 2 = 0)) then queueCountFrom (k + 1) is qs r else 0
       | _, _ => 0) +
      (match iq with
       | i :: is => if i == decide (k % 2 = 0) then queueCountFrom (k + 1) (is ++ [decide (k % 2 = 0)]) qq r else 0
       | [] => 0) := rfl

private lemma queueCountFrom_eq_card (k : ℕ) (iq qq : List Bool) (r : ℕ) :
    queueCountFrom k iq qq r =
      ((Finset.univ : Finset (Fin r → Bool × Bool)).filter
        (fun f => validTrace k iq qq (List.ofFn f) = true)).card := by
  induction r generalizing k iq qq with
  | zero =>
    unfold queueCountFrom validTrace
    simp only [List.ofFn_zero]
    by_cases h : (iq.isEmpty && qq.isEmpty) = true
    · simp [h]
    · simp [h]
  | succ r ih =>
    let S := (Finset.univ : Finset ((Bool × Bool) × (Fin r → Bool × Bool))).filter
      (fun p => validTrace k iq qq (p.1 :: List.ofFn p.2) = true)
    have heq1 :
        ((Finset.univ : Finset (Fin (r + 1) → Bool × Bool)).filter
          (fun f => validTrace k iq qq (List.ofFn f) = true)).card = S.card := by
      refine Finset.card_bij (fun f _ => (f 0, fun i => f i.succ)) ?_ ?_ ?_
      · intro f hf
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [List.ofFn_succ] using (Finset.mem_filter.mp hf).2⟩
      · intro f1 _ f2 _ h
        funext i
        refine Fin.cases ?_ ?_ i
        · exact congrArg Prod.fst h
        · intro j; exact congrFun (congrArg Prod.snd h) j
      · intro p hp
        refine ⟨Fin.cons p.1 p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [List.ofFn_succ] using (Finset.mem_filter.mp hp).2⟩, by ext <;> simp⟩
    have hsum : S.card = ∑ a : Bool × Bool,
        ((Finset.univ : Finset (Fin r → Bool × Bool)).filter
          (fun g => validTrace k iq qq (a :: List.ofFn g) = true)).card := by
      have hcard := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := S) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
      rw [hcard]
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpS, hpa⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [← hpa]; exact (Finset.mem_filter.mp hpS).2⟩
      · intro p1 h1 p2 h2 heq
        exact Prod.ext ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) heq
      · intro g hg
        exact ⟨(a, g), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hg).2⟩, rfl⟩, rfl⟩
    rw [heq1, hsum]
    have huniv : (Finset.univ : Finset (Bool × Bool)) =
        {(false, false), (true, false), (false, true), (true, true)} := by decide
    rw [huniv]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      Bool.false_eq_true, Bool.true_eq_false, false_and, and_false, or_self,
      not_false_eq_true, Finset.sum_singleton]
    have hff :
        ((Finset.univ : Finset (Fin r → Bool × Bool)).filter
          (fun g => validTrace k iq qq ((false, false) :: List.ofFn g) = true)).card =
        match qq with
        | [] => queueCountFrom (k + 1) iq [] r
        | q :: qs => if q == decide (k % 2 = 0) then queueCountFrom (k + 1) iq (qs ++ [decide (k % 2 = 0)]) r else 0 := by
      cases qq with
      | nil => exact (ih (k + 1) iq []).symm
      | cons q qs =>
        simp only [validTrace]
        by_cases hq : (q == decide (k % 2 = 0)) = true
        · simp [hq, ih]
        · simp [hq]
    have htf :
        ((Finset.univ : Finset (Fin r → Bool × Bool)).filter
          (fun g => validTrace k iq qq ((true, false) :: List.ofFn g) = true)).card =
        queueCountFrom (k + 1) (iq ++ [decide (k % 2 = 0)]) (qq ++ [decide (k % 2 = 0)]) r := by
      simp only [validTrace]; exact (ih _ _ _).symm
    have hft :
        ((Finset.univ : Finset (Fin r → Bool × Bool)).filter
          (fun g => validTrace k iq qq ((false, true) :: List.ofFn g) = true)).card =
        match iq, qq with
        | i :: is, q :: qs => if (i == decide (k % 2 = 0)) && (q == decide (k % 2 = 0)) then queueCountFrom (k + 1) is qs r else 0
        | _, _ => 0 := by
      cases iq with
      | nil => simp [validTrace]
      | cons i is =>
        cases qq with
        | nil => simp [validTrace]
        | cons q qs =>
          simp only [validTrace]
          by_cases h : ((i == decide (k % 2 = 0)) && (q == decide (k % 2 = 0))) = true
          · simp [h, ih]
          · simp [h]
    have htt :
        ((Finset.univ : Finset (Fin r → Bool × Bool)).filter
          (fun g => validTrace k iq qq ((true, true) :: List.ofFn g) = true)).card =
        match iq with
        | i :: is => if i == decide (k % 2 = 0) then queueCountFrom (k + 1) (is ++ [decide (k % 2 = 0)]) qq r else 0
        | [] => 0 := by
      cases iq with
      | nil => simp [validTrace]
      | cons i is =>
        simp only [validTrace]
        by_cases h : (i == decide (k % 2 = 0)) = true
        · simp [h, ih]
        · simp [h]
    rw [hff, htf, hft, htt, queueCountFrom_succ]
    cases iq <;> cases qq <;> dsimp only <;> omega

private def parB (x : ℕ) : Bool := decide (x % 2 = 0)

private lemma parB_eq_iff (x y : ℕ) : (parB x == parB y) = true ↔ x % 2 = y % 2 := by
  unfold parB
  simp only [beq_iff_eq, decide_eq_decide]
  omega

private def collectIdx (k : ℕ) (sel : Bool × Bool → Bool) : List (Bool × Bool) → List ℕ
  | [] => []
  | a :: rest =>
    if sel a then k :: collectIdx (k + 1) sel rest else collectIdx (k + 1) sel rest

private lemma collectIdx_ge (k : ℕ) (sel : Bool × Bool → Bool) (l : List (Bool × Bool)) :
    ∀ x ∈ collectIdx k sel l, k ≤ x := by
  induction l generalizing k with
  | nil => intro x hx; simp [collectIdx] at hx
  | cons a rest ih =>
    intro x hx; unfold collectIdx at hx
    split_ifs at hx
    · rcases List.mem_cons.mp hx with rfl | h
      · exact le_rfl
      · exact le_trans (Nat.le_succ k) (ih (k + 1) x h)
    · exact le_trans (Nat.le_succ k) (ih (k + 1) x hx)

private def PrefixGood (I V P Q : List ℕ) : Prop :=
  V.length ≤ I.length ∧ P.length ≤ Q.length ∧
  (∀ idx (hV : idx < V.length) (hI : idx < I.length),
    I[idx] < V[idx] ∧ I[idx] % 2 = V[idx] % 2) ∧
  (∀ idx (hP : idx < P.length) (hQ : idx < Q.length),
    Q[idx] ≤ P[idx] ∧ Q[idx] % 2 = P[idx] % 2)

private lemma validTrace_iff_good (rest : List (Bool × Bool)) (k : ℕ)
    (I V P Q : List ℕ)
    (hI_lt : ∀ x ∈ I, x < k) (hQ_lt : ∀ x ∈ Q, x < k)
    (hpre : PrefixGood I V P Q) :
    validTrace k ((I.drop V.length).map parB) ((Q.drop P.length).map parB) rest = true ↔
      let I' := I ++ collectIdx k Prod.fst rest
      let V' := V ++ collectIdx k Prod.snd rest
      let P' := P ++ collectIdx k (fun a => !a.1) rest
      let Q' := Q ++ collectIdx k (fun a => !a.2) rest
      I'.length = V'.length ∧ P'.length = Q'.length ∧ PrefixGood I' V' P' Q' := by
  induction rest generalizing k I V P Q with
  | nil =>
    simp only [validTrace, collectIdx, List.append_nil, Bool.and_eq_true, List.isEmpty_iff,
      List.map_eq_nil_iff, List.drop_eq_nil_iff]
    rcases hpre with ⟨hVI, hPQ, h1, h2⟩
    constructor
    · rintro ⟨h1', h2'⟩; exact ⟨by omega, by omega, ⟨hVI, hPQ, h1, h2⟩⟩
    · rintro ⟨h1', h2', _⟩; exact ⟨by omega, by omega⟩
  | cons a rest ih =>
    rcases a with ⟨bI, bV⟩
    have hltI : ∀ x ∈ I, x < k + 1 := fun x hx => lt_trans (hI_lt x hx) (Nat.lt_succ_self k)
    have hltQ : ∀ x ∈ Q, x < k + 1 := fun x hx => lt_trans (hQ_lt x hx) (Nat.lt_succ_self k)
    have hltI' : ∀ x ∈ I ++ [k], x < k + 1 := fun x hx => by
      rcases List.mem_append.mp hx with h | h
      · exact hltI x h
      · simp at h; omega
    have hltQ' : ∀ x ∈ Q ++ [k], x < k + 1 := fun x hx => by
      rcases List.mem_append.mp hx with h | h
      · exact hltQ x h
      · simp at h; omega
    rcases hpre with ⟨hVI, hPQ, hIVm, hQPm⟩
    cases bI <;> cases bV
    · -- (false, false): P += k, Q += k
      simp only [validTrace, collectIdx, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      by_cases hlen : P.length = Q.length
      · have hdrop : Q.drop P.length = [] := List.drop_eq_nil_iff.mpr hlen.symm.le
        have hdrop' : (Q ++ [k]).drop (P ++ [k]).length = [] :=
          List.drop_eq_nil_iff.mpr (by simp [hlen])
        have hpre' : PrefixGood I V (P ++ [k]) (Q ++ [k]) := by
          refine ⟨hVI, by simp [hlen], hIVm, fun idx hP hQ => ?_⟩
          simp only [List.length_append, List.length_singleton] at hP hQ
          by_cases he : idx < P.length
          · simpa [List.getElem_append_left he, List.getElem_append_left (by omega : idx < Q.length)] using
              hQPm idx he (by omega)
          · have : idx = P.length := by omega
            subst this; simp [hlen]
        rw [hdrop, List.map_nil]
        have hih := ih (k + 1) I V (P ++ [k]) (Q ++ [k]) hltI hltQ' hpre'
        rw [hdrop', List.map_nil] at hih
        simpa [List.append_assoc] using hih
      · have hlt : P.length < Q.length := lt_of_le_of_ne hPQ hlen
        have hdrop : Q.drop P.length = Q[P.length] :: Q.drop (P.length + 1) :=
          List.drop_eq_getElem_cons hlt
        have hdrop' : (Q ++ [k]).drop (P ++ [k]).length = Q.drop (P.length + 1) ++ [k] := by
          rw [List.length_append, List.length_singleton, List.drop_append_of_le_length (by omega)]
        rw [hdrop, List.map_cons]
        change ((parB Q[P.length] == parB k) &&
          validTrace (k + 1) ((I.drop V.length).map parB)
            ((Q.drop (P.length + 1)).map parB ++ [parB k]) rest) = true ↔ _
        rw [Bool.and_eq_true, parB_eq_iff]
        have hQk : Q[P.length] < k := hQ_lt _ (List.getElem_mem hlt)
        have hmk : ∀ (hp : Q[P.length] % 2 = k % 2), PrefixGood I V (P ++ [k]) (Q ++ [k]) := fun hp => by
          refine ⟨hVI, by simp; omega, hIVm, fun idx hP hQ => ?_⟩
          simp only [List.length_append, List.length_singleton] at hP hQ
          by_cases he : idx < P.length
          · simpa [List.getElem_append_left he, List.getElem_append_left (by omega : idx < Q.length)] using
              hQPm idx he (by omega)
          · have : idx = P.length := by omega
            subst this; simp [List.getElem_append_left hlt, hQk.le, hp]
        constructor
        · rintro ⟨hpar, hrest⟩
          have hih := (ih (k + 1) I V (P ++ [k]) (Q ++ [k]) hltI hltQ' (hmk hpar)).mp
            (by rw [hdrop', List.map_append, List.map_singleton]; exact hrest)
          simpa [List.append_assoc] using hih
        · intro hr
          have hr' : (I ++ collectIdx (k + 1) Prod.fst rest).length = (V ++ collectIdx (k + 1) Prod.snd rest).length ∧
              ((P ++ [k]) ++ collectIdx (k + 1) (fun a => !a.1) rest).length =
                ((Q ++ [k]) ++ collectIdx (k + 1) (fun a => !a.2) rest).length ∧
              PrefixGood (I ++ collectIdx (k + 1) Prod.fst rest) (V ++ collectIdx (k + 1) Prod.snd rest)
                ((P ++ [k]) ++ collectIdx (k + 1) (fun a => !a.1) rest)
                ((Q ++ [k]) ++ collectIdx (k + 1) (fun a => !a.2) rest) := by
            simpa [List.append_assoc] using hr
          have hlast := hr'.2.2.2.2.2 P.length (by simp) (by simp; omega)
          have hpar : Q[P.length] % 2 = k % 2 := by
            simpa [List.getElem_append_left hlt,
              List.getElem_append_left (by simp; omega : P.length < (Q ++ [k]).length),
              List.getElem_append_left (by simp : P.length < (P ++ [k]).length)] using hlast.2
          refine ⟨hpar, ?_⟩
          have hih := (ih (k + 1) I V (P ++ [k]) (Q ++ [k]) hltI hltQ' (hmk hpar)).mpr hr'
          rw [hdrop', List.map_append, List.map_singleton] at hih; exact hih
    · -- (false, true): V += k, P += k
      simp only [validTrace, collectIdx, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true]
      by_cases h1 : V.length < I.length
      · by_cases h2 : P.length < Q.length
        · have hdI : I.drop V.length = I[V.length] :: I.drop (V.length + 1) := List.drop_eq_getElem_cons h1
          have hdQ : Q.drop P.length = Q[P.length] :: Q.drop (P.length + 1) := List.drop_eq_getElem_cons h2
          rw [hdI, hdQ, List.map_cons, List.map_cons]
          change ((parB I[V.length] == parB k) && (parB Q[P.length] == parB k) &&
            validTrace (k + 1) ((I.drop (V.length + 1)).map parB)
              ((Q.drop (P.length + 1)).map parB) rest) = true ↔ _
          simp only [Bool.and_eq_true, parB_eq_iff]
          have hIk : I[V.length] < k := hI_lt _ (List.getElem_mem h1)
          have hQk : Q[P.length] < k := hQ_lt _ (List.getElem_mem h2)
          have hmk : ∀ (hp1 : I[V.length] % 2 = k % 2) (hp2 : Q[P.length] % 2 = k % 2),
              PrefixGood I (V ++ [k]) (P ++ [k]) Q := fun hp1 hp2 => by
            refine ⟨by simp; omega, by simp; omega, ?_, ?_⟩
            · intro idx hV hI
              simp only [List.length_append, List.length_singleton] at hV
              by_cases he : idx < V.length
              · simpa [List.getElem_append_left he] using hIVm idx he hI
              · have : idx = V.length := by omega
                subst this; simp [hIk, hp1]
            · intro idx hP hQ
              simp only [List.length_append, List.length_singleton] at hP
              by_cases he : idx < P.length
              · simpa [List.getElem_append_left he] using hQPm idx he hQ
              · have : idx = P.length := by omega
                subst this; simp [hQk.le, hp2]
          constructor
          · rintro ⟨⟨hp1, hp2⟩, hrest⟩
            have hih := (ih (k + 1) I (V ++ [k]) (P ++ [k]) Q hltI hltQ (hmk hp1 hp2)).mp
              (by simpa using hrest)
            simpa [List.append_assoc] using hih
          · intro hr
            have hr' : (I ++ collectIdx (k + 1) Prod.fst rest).length =
                ((V ++ [k]) ++ collectIdx (k + 1) Prod.snd rest).length ∧
                ((P ++ [k]) ++ collectIdx (k + 1) (fun a => !a.1) rest).length =
                (Q ++ collectIdx (k + 1) (fun a => !a.2) rest).length ∧
                PrefixGood (I ++ collectIdx (k + 1) Prod.fst rest) ((V ++ [k]) ++ collectIdx (k + 1) Prod.snd rest)
                  ((P ++ [k]) ++ collectIdx (k + 1) (fun a => !a.1) rest) (Q ++ collectIdx (k + 1) (fun a => !a.2) rest) := by
              simpa [List.append_assoc] using hr
            rcases hr' with ⟨hrL1, hrL2, hrVI, hrPQ, hrIVm, hrQPm⟩
            have hp1 : I[V.length] % 2 = k % 2 := by
              have h := (hrIVm V.length (by simp) (by simp; omega)).2
              rw [List.getElem_append_left (by omega : V.length < I.length),
                List.getElem_append_left (by simp : V.length < (V ++ [k]).length),
                List.getElem_append_right le_rfl] at h
              simpa using h
            have hp2 : Q[P.length] % 2 = k % 2 := by
              have h := (hrQPm P.length (by simp) (by simp; omega)).2
              rw [List.getElem_append_left (by omega : P.length < Q.length),
                List.getElem_append_left (by simp : P.length < (P ++ [k]).length),
                List.getElem_append_right le_rfl] at h
              simpa using h
            exact ⟨⟨hp1, hp2⟩, by simpa using (ih (k + 1) I (V ++ [k]) (P ++ [k]) Q hltI hltQ (hmk hp1 hp2)).mpr ⟨hrL1, hrL2, hrVI, hrPQ, hrIVm, hrQPm⟩⟩
        · have heq : P.length = Q.length := by omega
          have hdQ : Q.drop P.length = [] := List.drop_eq_nil_iff.mpr heq.symm.le
          rw [hdQ, List.map_nil]
          cases (I.drop V.length).map parB <;> simp only [Bool.false_eq_true, false_iff]
          all_goals
            rintro ⟨_, hPQL, _, hPQ', _, hQP'⟩
            have hltQ : P.length < (Q ++ collectIdx (k + 1) (fun a => !a.2) rest).length := by
              rw [← hPQL]; simp
            have hbd := (hQP' P.length (by simp) hltQ).1
            have hpval : (P ++ k :: collectIdx (k + 1) (fun a => !a.1) rest)[P.length]'(by simp) = k := by
              rw [List.getElem_append_right le_rfl]; simp
            have hqmem : (Q ++ collectIdx (k + 1) (fun a => !a.2) rest)[P.length]'hltQ ∈
                collectIdx (k + 1) (fun a => !a.2) rest := by
              have : (Q ++ collectIdx (k + 1) (fun a => !a.2) rest)[P.length]'hltQ =
                  (collectIdx (k + 1) (fun a => !a.2) rest)[P.length - Q.length]'(by simp at hltQ; omega) :=
                List.getElem_append_right heq.ge
              rw [this]; exact List.getElem_mem _
            have hqge := collectIdx_ge (k + 1) (fun a => !a.2) rest _ hqmem
            rw [hpval] at hbd; omega
      · have heq : V.length = I.length := by omega
        have hdI : I.drop V.length = [] := List.drop_eq_nil_iff.mpr heq.symm.le
        rw [hdI, List.map_nil]
        simp only [Bool.false_eq_true, false_iff]
        rintro ⟨hIVL, _, hVI', _, hIV', _⟩
        have hltI : V.length < (I ++ collectIdx (k + 1) Prod.fst rest).length := by
          rw [hIVL]; simp
        have hbd := (hIV' V.length (by simp) hltI).1
        have hvval : (V ++ k :: collectIdx (k + 1) Prod.snd rest)[V.length]'(by simp) = k := by
          rw [List.getElem_append_right le_rfl]; simp
        have himem : (I ++ collectIdx (k + 1) Prod.fst rest)[V.length]'hltI ∈
            collectIdx (k + 1) Prod.fst rest := by
          have : (I ++ collectIdx (k + 1) Prod.fst rest)[V.length]'hltI =
              (collectIdx (k + 1) Prod.fst rest)[V.length - I.length]'(by simp at hltI; omega) :=
            List.getElem_append_right heq.ge
          rw [this]; exact List.getElem_mem _
        have hige := collectIdx_ge (k + 1) Prod.fst rest _ himem
        rw [hvval] at hbd; omega
    · -- (true, false): I += k, Q += k
      simp only [validTrace, collectIdx, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false]
      have hdI : (I ++ [k]).drop V.length = I.drop V.length ++ [k] := List.drop_append_of_le_length hVI
      have hdQ : (Q ++ [k]).drop P.length = Q.drop P.length ++ [k] := List.drop_append_of_le_length hPQ
      have hpre' : PrefixGood (I ++ [k]) V P (Q ++ [k]) := by
        refine ⟨by simp; omega, by simp; omega, ?_, ?_⟩
        · intro idx hV hI
          simpa [List.getElem_append_left (by omega : idx < I.length)] using hIVm idx hV (by omega)
        · intro idx hP hQ
          simpa [List.getElem_append_left (by omega : idx < Q.length)] using hQPm idx hP (by omega)
      have hih := ih (k + 1) (I ++ [k]) V P (Q ++ [k]) hltI' hltQ' hpre'
      rw [hdI, hdQ, List.map_append, List.map_append] at hih
      simpa [parB, List.append_assoc] using hih
    · -- (true, true): I += k, V += k
      simp only [validTrace, collectIdx, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : V.length < I.length
      · have hdI : I.drop V.length = I[V.length] :: I.drop (V.length + 1) := List.drop_eq_getElem_cons h1
        have hdI' : (I ++ [k]).drop (V ++ [k]).length = I.drop (V.length + 1) ++ [k] := by
          rw [List.length_append, List.length_singleton, List.drop_append_of_le_length (by omega)]
        rw [hdI, List.map_cons]
        change ((parB I[V.length] == parB k) &&
          validTrace (k + 1) ((I.drop (V.length + 1)).map parB ++ [parB k])
            ((Q.drop P.length).map parB) rest) = true ↔ _
        rw [Bool.and_eq_true, parB_eq_iff]
        have hIk : I[V.length] < k := hI_lt _ (List.getElem_mem h1)
        have hmk : ∀ (hp1 : I[V.length] % 2 = k % 2), PrefixGood (I ++ [k]) (V ++ [k]) P Q := fun hp1 => by
          refine ⟨by simp; omega, hPQ, ?_, hQPm⟩
          intro idx hV hI
          simp only [List.length_append, List.length_singleton] at hV hI
          by_cases he : idx < V.length
          · simpa [List.getElem_append_left he, List.getElem_append_left (by omega : idx < I.length)] using
              hIVm idx he (by omega)
          · have : idx = V.length := by omega
            subst this; simp [List.getElem_append_left h1, hIk, hp1]
        constructor
        · rintro ⟨hp1, hrest⟩
          have hih := (ih (k + 1) (I ++ [k]) (V ++ [k]) P Q hltI' hltQ (hmk hp1)).mp
            (by rw [hdI', List.map_append, List.map_singleton]; exact hrest)
          simpa [List.append_assoc] using hih
        · intro hr
          have hr' : ((I ++ [k]) ++ collectIdx (k + 1) Prod.fst rest).length =
              ((V ++ [k]) ++ collectIdx (k + 1) Prod.snd rest).length ∧
              (P ++ collectIdx (k + 1) (fun a => !a.1) rest).length =
              (Q ++ collectIdx (k + 1) (fun a => !a.2) rest).length ∧
              PrefixGood ((I ++ [k]) ++ collectIdx (k + 1) Prod.fst rest) ((V ++ [k]) ++ collectIdx (k + 1) Prod.snd rest)
                (P ++ collectIdx (k + 1) (fun a => !a.1) rest) (Q ++ collectIdx (k + 1) (fun a => !a.2) rest) := by
            simpa [List.append_assoc] using hr
          have hp1 : I[V.length] % 2 = k % 2 := by
            simpa [List.getElem_append_left h1,
              List.getElem_append_left (by simp; omega : V.length < (I ++ [k]).length),
              List.getElem_append_left (by simp : V.length < (V ++ [k]).length)] using
              (hr'.2.2.2.2.1 V.length (by simp) (by simp; omega)).2
          refine ⟨hp1, ?_⟩
          have hih := (ih (k + 1) (I ++ [k]) (V ++ [k]) P Q hltI' hltQ (hmk hp1)).mpr hr'
          rw [hdI', List.map_append, List.map_singleton] at hih; exact hih
      · have heq : V.length = I.length := by omega
        have hdI : I.drop V.length = [] := List.drop_eq_nil_iff.mpr heq.symm.le
        rw [hdI, List.map_nil]
        simp only [Bool.false_eq_true, false_iff]
        rintro ⟨_, _, _, _, hIV', _⟩
        have hbad := (hIV' V.length (by simp) (by simp; omega)).1
        have hval1 : (I ++ k :: collectIdx (k + 1) Prod.fst rest)[V.length]'(by simp; omega) = k := by
          rw [List.getElem_append_right heq.ge]; simp [heq]
        have hval2 : (V ++ k :: collectIdx (k + 1) Prod.snd rest)[V.length]'(by simp) = k := by
          rw [List.getElem_append_right le_rfl]; simp
        rw [hval1, hval2] at hbad
        exact lt_irrefl k hbad

private lemma collectIdx_ofFn_eq_sort {n : ℕ} (p : Fin n → Bool) :
    collectIdx 0 (fun b => b.1) (List.ofFn (fun i => (p i, false))) =
      ((Finset.univ.filter (fun i : Fin n => p i = true)).sort (· ≤ ·)).map Fin.val := by
  have hgen : ∀ (m k : ℕ) (q : Fin m → Bool),
      collectIdx k (fun b => b.1) (List.ofFn (fun i => (q i, false))) =
        ((Finset.univ.filter (fun i : Fin m => q i = true)).sort (· ≤ ·)).map (fun i => k + i.val) := by
    intro m; induction m with
    | zero => intro k q; simp [collectIdx]
    | succ m ih =>
      intro k q
      rw [List.ofFn_succ, collectIdx]
      have hsort :
          ((Finset.univ.filter (fun i : Fin (m + 1) => q i = true)).sort (· ≤ ·)) =
            (if q 0 = true then [0] else []) ++
            ((Finset.univ.filter (fun i : Fin m => q i.succ = true)).sort (· ≤ ·)).map Fin.succ := by
        have hperm :
            ((Finset.univ.filter (fun i : Fin (m + 1) => q i = true)).sort (· ≤ ·)).Perm
              ((if q 0 = true then [0] else []) ++
               ((Finset.univ.filter (fun i : Fin m => q i.succ = true)).sort (· ≤ ·)).map Fin.succ) := by
          rw [List.perm_iff_count]
          intro x
          refine Fin.cases ?_ ?_ x
          · have hnd := Finset.sort_nodup (Finset.univ.filter (fun i : Fin (m + 1) => q i = true)) (· ≤ ·)
            by_cases h0 : q 0 = true
            · have hc1 : ((Finset.univ.filter (fun i : Fin (m + 1) => q i = true)).sort (· ≤ ·)).count 0 = 1 :=
                List.count_eq_one_of_mem hnd ((Finset.mem_sort _).mpr (by simp [h0]))
              have hcz : (((Finset.univ.filter (fun i : Fin m => q i.succ = true)).sort (· ≤ ·)).map Fin.succ).count 0 = 0 :=
                List.count_eq_zero_of_not_mem (by simp [Fin.succ_ne_zero])
              simp [h0, hcz]
            · have hc1 : ((Finset.univ.filter (fun i : Fin (m + 1) => q i = true)).sort (· ≤ ·)).count 0 = 0 :=
                List.count_eq_zero_of_not_mem (by simp [Finset.mem_sort, h0])
              have hcz : (((Finset.univ.filter (fun i : Fin m => q i.succ = true)).sort (· ≤ ·)).map Fin.succ).count 0 = 0 :=
                List.count_eq_zero_of_not_mem (by simp [Fin.succ_ne_zero])
              simp [h0, hc1, hcz]
          · intro j
            have hnd1 := Finset.sort_nodup (Finset.univ.filter (fun i : Fin (m + 1) => q i = true)) (· ≤ ·)
            have hnd2 := Finset.sort_nodup (Finset.univ.filter (fun i : Fin m => q i.succ = true)) (· ≤ ·)
            have hcz : (if q 0 = true then [0] else []).count j.succ = 0 := by
              split_ifs <;> simp [Ne.symm (Fin.succ_ne_zero j)]
            rw [List.count_append, hcz, zero_add,
              List.count_map_of_injective _ _ (Fin.succ_injective m)]
            by_cases hj : q j.succ = true
            · rw [List.count_eq_one_of_mem hnd1 ((Finset.mem_sort _).mpr (by simp [hj])),
                List.count_eq_one_of_mem hnd2 ((Finset.mem_sort _).mpr (by simp [hj]))]
            · rw [List.count_eq_zero_of_not_mem (by simp [Finset.mem_sort, hj]),
                List.count_eq_zero_of_not_mem (by simp [Finset.mem_sort, hj])]
        have hpw2 : ((if q 0 = true then [0] else []) ++
            ((Finset.univ.filter (fun i : Fin m => q i.succ = true)).sort (· ≤ ·)).map Fin.succ).Pairwise (· ≤ ·) := by
          have hps : (((Finset.univ.filter (fun i : Fin m => q i.succ = true)).sort (· ≤ ·)).map Fin.succ).Pairwise (· ≤ ·) :=
            List.pairwise_map.mpr ((Finset.pairwise_sort _ _).imp fun h => by simpa using h)
          split_ifs
          · exact List.pairwise_cons.mpr ⟨fun b _ => Fin.zero_le b, hps⟩
          · simpa using hps
        exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
          (Finset.pairwise_sort _ _) hpw2
      rw [hsort]
      have hih := ih (k + 1) (fun i => q i.succ)
      have hmap : (((Finset.univ.filter (fun i : Fin m => q i.succ = true)).sort (· ≤ ·)).map Fin.succ).map (fun i => k + i.val) =
          ((Finset.univ.filter (fun i : Fin m => q i.succ = true)).sort (· ≤ ·)).map (fun i => k + 1 + i.val) := by
        simp only [List.map_map]
        refine List.map_congr_left fun i _ => ?_
        simp only [Function.comp_apply, Fin.val_succ]; omega
      by_cases h0 : q 0 = true
      · simp [h0, hmap, hih]
      · simp [h0, hmap, hih]
  simpa using hgen n 0 p

private lemma collectIdx_comp_eq {n : ℕ} (f : Fin n → Bool × Bool) (sel : Bool × Bool → Bool) :
    collectIdx 0 sel (List.ofFn f) =
      ((Finset.univ.filter (fun i : Fin n => sel (f i) = true)).sort (· ≤ ·)).map Fin.val := by
  have h : ∀ (k : ℕ) (l : List (Bool × Bool)),
      collectIdx k sel l = collectIdx k (fun b => b.1) (l.map fun a => (sel a, false)) := by
    intro k l; induction l generalizing k with
    | nil => simp [collectIdx]
    | cons a rest ih => simp [collectIdx, ih]
  rw [h 0 (List.ofFn f), List.map_ofFn]
  exact collectIdx_ofFn_eq_sort (fun i => sel (f i))

private lemma sort_val_getElem {n : ℕ} (S : Finset (Fin n)) (idx : ℕ)
    (hidx : idx < S.card) :
    (S.sort (· ≤ ·) |>.map Fin.val)[idx]'(by simp [hidx]) =
      (S.orderIsoOfFin rfl ⟨idx, hidx⟩).val.val := by
  have hsorted : S.sort (· ≤ ·) = List.ofFn (fun i : Fin S.card => (S.orderIsoOfFin rfl i).val) := by
    have hperm : (S.sort (· ≤ ·)).Perm (List.ofFn (fun i : Fin S.card => (S.orderIsoOfFin rfl i).val)) := by
      rw [List.perm_iff_count]
      intro x
      have hnd1 := Finset.sort_nodup S (· ≤ ·)
      have hnd2 : (List.ofFn (fun i : Fin S.card => (S.orderIsoOfFin rfl i).val)).Nodup :=
        List.nodup_ofFn.mpr fun i j h => (S.orderIsoOfFin rfl).injective (Subtype.ext h)
      by_cases hx : x ∈ S
      · rw [List.count_eq_one_of_mem hnd1 ((Finset.mem_sort _).mpr hx),
          List.count_eq_one_of_mem hnd2 (List.mem_ofFn.mpr ⟨(S.orderIsoOfFin rfl).symm ⟨x, hx⟩, by simp⟩)]
      · rw [List.count_eq_zero_of_not_mem (by simpa [Finset.mem_sort] using hx),
          List.count_eq_zero_of_not_mem (by rw [List.mem_ofFn]; rintro ⟨i, rfl⟩; exact hx (S.orderIsoOfFin rfl i).2)]
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
      (Finset.pairwise_sort _ _)
      (List.pairwise_ofFn.mpr fun i j hij => ((S.orderIsoOfFin rfl).strictMono hij).le)
  simp [hsorted]

private lemma count321_eq_queueCount (n : ℕ) : count321 n = queueCount n := by
  unfold count321 queueCount
  rw [queueCountFrom_eq_card]
  let A := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => IsParityAlt σ ∧ Avoids321 σ)
  let B := (Finset.univ : Finset (Fin n → Bool × Bool)).filter
    (fun f => validTrace 0 [] [] (List.ofFn f) = true)
  show A.card = B.card
  let toTrace (σ : Equiv.Perm (Fin n)) : Fin n → Bool × Bool :=
    fun i => (decide (i < σ i), decide (σ.symm i < i))
  have htrace_sets : ∀ f : Fin n → Bool × Bool,
      let I := Finset.univ.filter (fun i : Fin n => (f i).1 = true)
      let V := Finset.univ.filter (fun i : Fin n => (f i).2 = true)
      let P := Finset.univ.filter (fun i : Fin n => (f i).1 = false)
      let Q := Finset.univ.filter (fun i : Fin n => (f i).2 = false)
      (validTrace 0 [] [] (List.ofFn f) = true ↔
        ∃ (hIV : I.card = V.card) (hPQ : P.card = Q.card),
          (∀ t : Fin I.card,
            (I.orderIsoOfFin rfl t).val < (V.orderIsoOfFin hIV.symm t).val ∧
            (I.orderIsoOfFin rfl t).val.val % 2 = (V.orderIsoOfFin hIV.symm t).val.val % 2) ∧
          (∀ s : Fin P.card,
            (Q.orderIsoOfFin hPQ.symm s).val ≤ (P.orderIsoOfFin rfl s).val ∧
            (Q.orderIsoOfFin hPQ.symm s).val.val % 2 = (P.orderIsoOfFin rfl s).val.val % 2)) := by
    intro f I V P Q
    have hvt := validTrace_iff_good (List.ofFn f) 0 [] [] [] [] (by simp) (by simp)
      ⟨le_rfl, le_rfl, by simp, by simp⟩
    simp only [List.length_nil, List.drop_zero, List.map_nil, List.nil_append] at hvt
    rw [hvt]
    have hIeq : collectIdx 0 Prod.fst (List.ofFn f) = (I.sort (· ≤ ·)).map Fin.val :=
      collectIdx_comp_eq f Prod.fst
    have hVeq : collectIdx 0 Prod.snd (List.ofFn f) = (V.sort (· ≤ ·)).map Fin.val :=
      collectIdx_comp_eq f Prod.snd
    have hPeq : collectIdx 0 (fun a => !a.1) (List.ofFn f) = (P.sort (· ≤ ·)).map Fin.val := by
      simpa [P] using collectIdx_comp_eq f (fun a => !a.1)
    have hQeq : collectIdx 0 (fun a => !a.2) (List.ofFn f) = (Q.sort (· ≤ ·)).map Fin.val := by
      simpa [Q] using collectIdx_comp_eq f (fun a => !a.2)
    rw [hIeq, hVeq, hPeq, hQeq]
    constructor
    · rintro ⟨hIVL, hPQL, _, _, h1, h2⟩
      have hIV : I.card = V.card := by simpa using hIVL
      have hPQ : P.card = Q.card := by simpa using hPQL
      refine ⟨hIV, hPQ, fun t => ?_, fun s => ?_⟩
      · have := h1 t.val (by simp [← hIV, t.2]) (by simp [t.2])
        rw [sort_val_getElem I t.val t.2, sort_val_getElem V t.val (hIV ▸ t.2)] at this
        exact ⟨Fin.lt_def.mpr this.1, this.2⟩
      · have := h2 s.val (by simp [s.2]) (by simp [← hPQ, s.2])
        rw [sort_val_getElem Q s.val (hPQ ▸ s.2), sort_val_getElem P s.val s.2] at this
        exact ⟨Fin.le_def.mpr this.1, this.2⟩
    · rintro ⟨hIV, hPQ, h1, h2⟩
      refine ⟨by simp [hIV], by simp [hPQ], by simp [hIV], by simp [hPQ], ?_, ?_⟩
      · intro idx hV hI
        simp only [List.length_map, Finset.length_sort] at hV hI
        have ht := h1 ⟨idx, hI⟩
        rw [sort_val_getElem I idx hI, sort_val_getElem V idx hV]
        exact ⟨Fin.lt_def.mp ht.1, ht.2⟩
      · intro idx hP hQ
        simp only [List.length_map, Finset.length_sort] at hP hQ
        have hs := h2 ⟨idx, hP⟩
        rw [sort_val_getElem Q idx hQ, sort_val_getElem P idx hP]
        exact ⟨Fin.le_def.mp hs.1, hs.2⟩
  have hfwd : ∀ σ ∈ A, toTrace σ ∈ B := by
    intro σ hσ
    rcases (Finset.mem_filter.mp hσ).2 with ⟨hpa, hav⟩
    rcases (avoids321_iff σ).mp hav with ⟨hIm, hPm⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (htrace_sets (toTrace σ)).mpr ?_⟩
    let I := Finset.univ.filter (fun i : Fin n => (toTrace σ i).1 = true)
    let V := Finset.univ.filter (fun i : Fin n => (toTrace σ i).2 = true)
    let P := Finset.univ.filter (fun i : Fin n => (toTrace σ i).1 = false)
    let Q := Finset.univ.filter (fun i : Fin n => (toTrace σ i).2 = false)
    have hVimg : V = I.image σ := by
      ext y; simp only [V, I, toTrace, Finset.mem_filter, Finset.mem_univ, true_and,
        decide_eq_true_eq, Finset.mem_image]
      exact ⟨fun hy => ⟨σ.symm y, by simpa using hy, by simp⟩,
        by rintro ⟨x, hx, rfl⟩; simpa using hx⟩
    have hQimg : Q = P.image σ := by
      ext y; simp only [Q, P, toTrace, Finset.mem_filter, Finset.mem_univ, true_and,
        decide_eq_false_iff_not, not_lt, Finset.mem_image]
      exact ⟨fun hy => ⟨σ.symm y, by simpa using hy, by simp⟩,
        by rintro ⟨x, hx, rfl⟩; simpa using hx⟩
    have hIV : I.card = V.card := by rw [hVimg, Finset.card_image_of_injective _ σ.injective]
    have hPQ : P.card = Q.card := by rw [hQimg, Finset.card_image_of_injective _ σ.injective]
    have hIeq_map : ∀ t : Fin I.card, σ (I.orderIsoOfFin rfl t).val = (V.orderIsoOfFin hIV.symm t).val := by
      have heq := fin_strictMono_eq
        (fun t => σ (I.orderIsoOfFin rfl t).val)
        (fun t => (V.orderIsoOfFin hIV.symm t).val)
        (fun a b hab => hIm _ _
          (by simpa [I, toTrace] using (Finset.mem_filter.mp (I.orderIsoOfFin rfl a).2).2)
          (by simpa [I, toTrace] using (Finset.mem_filter.mp (I.orderIsoOfFin rfl b).2).2)
          ((I.orderIsoOfFin rfl).strictMono hab))
        (fun a b hab => (V.orderIsoOfFin hIV.symm).strictMono hab)
        (by
          ext y; simp only [Set.mem_range]
          constructor
          · rintro ⟨t, rfl⟩
            have hyV : σ (I.orderIsoOfFin rfl t).val ∈ V := by
              rw [hVimg]; exact Finset.mem_image_of_mem _ (I.orderIsoOfFin rfl t).2
            exact ⟨(V.orderIsoOfFin hIV.symm).symm ⟨_, hyV⟩, by simp⟩
          · rintro ⟨t, rfl⟩
            have hyI : (V.orderIsoOfFin hIV.symm t).val ∈ I.image σ := hVimg ▸ (V.orderIsoOfFin hIV.symm t).2
            rcases Finset.mem_image.mp hyI with ⟨x, hx, hxy⟩
            exact ⟨(I.orderIsoOfFin rfl).symm ⟨x, hx⟩, by simpa using hxy⟩)
      exact fun t => congrFun heq t
    have hPeq_map : ∀ s : Fin P.card, σ (P.orderIsoOfFin rfl s).val = (Q.orderIsoOfFin hPQ.symm s).val := by
      have heq := fin_strictMono_eq
        (fun s => σ (P.orderIsoOfFin rfl s).val)
        (fun s => (Q.orderIsoOfFin hPQ.symm s).val)
        (fun a b hab => hPm _ _
          (by simpa [P, toTrace] using (Finset.mem_filter.mp (P.orderIsoOfFin rfl a).2).2)
          (by simpa [P, toTrace] using (Finset.mem_filter.mp (P.orderIsoOfFin rfl b).2).2)
          ((P.orderIsoOfFin rfl).strictMono hab))
        (fun a b hab => (Q.orderIsoOfFin hPQ.symm).strictMono hab)
        (by
          ext y; simp only [Set.mem_range]
          constructor
          · rintro ⟨s, rfl⟩
            have hyQ : σ (P.orderIsoOfFin rfl s).val ∈ Q := by
              rw [hQimg]; exact Finset.mem_image_of_mem _ (P.orderIsoOfFin rfl s).2
            exact ⟨(Q.orderIsoOfFin hPQ.symm).symm ⟨_, hyQ⟩, by simp⟩
          · rintro ⟨s, rfl⟩
            have hyP : (Q.orderIsoOfFin hPQ.symm s).val ∈ P.image σ := hQimg ▸ (Q.orderIsoOfFin hPQ.symm s).2
            rcases Finset.mem_image.mp hyP with ⟨x, hx, hxy⟩
            exact ⟨(P.orderIsoOfFin rfl).symm ⟨x, hx⟩, by simpa using hxy⟩)
      exact fun s => congrFun heq s
    refine ⟨hIV, hPQ, fun t => ?_, fun s => ?_⟩
    · rw [← hIeq_map t]
      exact ⟨by simpa [I, toTrace] using (Finset.mem_filter.mp (I.orderIsoOfFin rfl t).2).2, (hpa _).symm⟩
    · rw [← hPeq_map s]
      exact ⟨by simpa [P, toTrace] using (Finset.mem_filter.mp (P.orderIsoOfFin rfl s).2).2, hpa _⟩
  have hinj : ∀ σ₁ ∈ A, ∀ σ₂ ∈ A, toTrace σ₁ = toTrace σ₂ → σ₁ = σ₂ := by
    intro σ₁ h1 σ₂ h2 heq
    have hsm1 := (avoids321_iff σ₁).mp (Finset.mem_filter.mp h1).2.2
    have hsm2 := (avoids321_iff σ₂).mp (Finset.mem_filter.mp h2).2.2
    have hIeq : ∀ x : Fin n, x < σ₁ x ↔ x < σ₂ x := fun x => by
      simpa [toTrace] using congrArg Prod.fst (congrFun heq x)
    have hVeq : ∀ y : Fin n, σ₁.symm y < y ↔ σ₂.symm y < y := fun y => by
      simpa [toTrace] using congrArg Prod.snd (congrFun heq y)
    have heq_on : ∀ (P : Fin n → Prop) [DecidablePred P],
        (∀ a b, P a → P b → a < b → σ₁ a < σ₁ b) →
        (∀ a b, P a → P b → a < b → σ₂ a < σ₂ b) →
        (Finset.univ.filter P).image σ₁ = (Finset.univ.filter P).image σ₂ →
        ∀ x, P x → σ₁ x = σ₂ x := by
      intro P _ hm1 hm2 himg
      let S := Finset.univ.filter P
      have heq_f := fin_strictMono_eq
        (fun t : Fin S.card => σ₁ (S.orderIsoOfFin rfl t).val)
        (fun t : Fin S.card => σ₂ (S.orderIsoOfFin rfl t).val)
        (fun a b hab => hm1 _ _ (Finset.mem_filter.mp (S.orderIsoOfFin rfl a).2).2
          (Finset.mem_filter.mp (S.orderIsoOfFin rfl b).2).2 ((S.orderIsoOfFin rfl).strictMono hab))
        (fun a b hab => hm2 _ _ (Finset.mem_filter.mp (S.orderIsoOfFin rfl a).2).2
          (Finset.mem_filter.mp (S.orderIsoOfFin rfl b).2).2 ((S.orderIsoOfFin rfl).strictMono hab))
        (by
          ext y; simp only [Set.mem_range]
          constructor
          · rintro ⟨t, rfl⟩
            have hy : σ₁ (S.orderIsoOfFin rfl t).val ∈ S.image σ₂ :=
              himg ▸ Finset.mem_image_of_mem _ (S.orderIsoOfFin rfl t).2
            rcases Finset.mem_image.mp hy with ⟨x, hx, hxy⟩
            exact ⟨(S.orderIsoOfFin rfl).symm ⟨x, hx⟩, by simpa using hxy⟩
          · rintro ⟨t, rfl⟩
            have hy : σ₂ (S.orderIsoOfFin rfl t).val ∈ S.image σ₁ :=
              himg.symm ▸ Finset.mem_image_of_mem _ (S.orderIsoOfFin rfl t).2
            rcases Finset.mem_image.mp hy with ⟨x, hx, hxy⟩
            exact ⟨(S.orderIsoOfFin rfl).symm ⟨x, hx⟩, by simpa using hxy⟩)
      intro x hx
      let t := (S.orderIsoOfFin rfl).symm ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
      have hxval : (S.orderIsoOfFin rfl t).val = x := by simp [t]
      simpa [hxval] using congrFun heq_f t
    have hIimg : (Finset.univ.filter fun x => x < σ₁ x).image σ₁ =
        (Finset.univ.filter fun x => x < σ₁ x).image σ₂ := by
      ext y; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨σ₂.symm (σ₁ x), (hIeq _).mpr (by simpa using (hVeq (σ₁ x)).mp (by simpa using hx)), by simp⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨σ₁.symm (σ₂ x), by simpa using (hVeq (σ₂ x)).mpr (by simpa using (hIeq x).mp hx), by simp⟩
    have hPimg : (Finset.univ.filter fun x => σ₁ x ≤ x).image σ₁ =
        (Finset.univ.filter fun x => σ₁ x ≤ x).image σ₂ := by
      ext y; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨σ₂.symm (σ₁ x), le_of_not_gt ?_, by simp⟩
        rw [hIeq]; intro hlt
        have := (hVeq (σ₁ x)).mpr (by simpa using hlt)
        simp at this; exact hx.not_gt this
      · rintro ⟨x, hx, rfl⟩
        refine ⟨σ₁.symm (σ₂ x), le_of_not_gt ?_, by simp⟩
        have h2 : ¬ x < σ₂ x := by rw [← hIeq]; exact not_lt.mpr hx
        intro hlt
        exact h2 (by simpa using (hVeq (σ₂ x)).mp (by simpa using hlt))
    ext x
    by_cases hx : x < σ₁ x
    · exact congrArg Fin.val (heq_on (fun i => i < σ₁ i) hsm1.1
        (fun a b ha hb => hsm2.1 a b ((hIeq a).mp ha) ((hIeq b).mp hb)) hIimg x hx)
    · push Not at hx
      exact congrArg Fin.val (heq_on (fun i => σ₁ i ≤ i) hsm1.2
        (fun a b ha hb => hsm2.2 a b
          (le_of_not_gt (by rw [← hIeq]; exact not_lt.mpr ha))
          (le_of_not_gt (by rw [← hIeq]; exact not_lt.mpr hb))) hPimg x hx)
  have hsurj : ∀ f ∈ B, ∃ σ ∈ A, toTrace σ = f := by
    intro f hf
    rcases (htrace_sets f).mp (Finset.mem_filter.mp hf).2 with ⟨hIV, hPQ, hIVm, hQPm⟩
    let I := Finset.univ.filter (fun i : Fin n => (f i).1 = true)
    let V := Finset.univ.filter (fun i : Fin n => (f i).2 = true)
    let P := Finset.univ.filter (fun i : Fin n => (f i).1 = false)
    let Q := Finset.univ.filter (fun i : Fin n => (f i).2 = false)
    let φI : I ≃o V := (I.orderIsoOfFin rfl).symm.trans (V.orderIsoOfFin hIV.symm)
    let φP : P ≃o Q := (P.orderIsoOfFin rfl).symm.trans (Q.orderIsoOfFin hPQ.symm)
    let fwd (x : Fin n) : Fin n :=
      if hx : (f x).1 = true then (φI ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩).val
      else (φP ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hx⟩⟩).val
    let bwd (y : Fin n) : Fin n :=
      if hy : (f y).2 = true then (φI.symm ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩).val
      else (φP.symm ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hy⟩⟩).val
    let σ : Equiv.Perm (Fin n) :=
      { toFun := fwd
        invFun := bwd
        left_inv := fun x => by
          by_cases hx : (f x).1 = true
          · have hfy : (f (fwd x)).2 = true := by
              have hmem := (Finset.mem_filter.mp (φI ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩).2).2
              dsimp [fwd]; rw [dif_pos hx]; exact hmem
            dsimp [bwd]; rw [dif_pos hfy]
            have : (⟨fwd x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfy⟩⟩ : V) =
                φI ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩ :=
              Subtype.ext (by dsimp [fwd]; rw [dif_pos hx])
            rw [this]; exact congrArg Subtype.val (φI.symm_apply_apply _)
          · have hfx : (f x).1 = false := Bool.eq_false_iff.mpr hx
            have hfy : (f (fwd x)).2 = false := by
              have hmem := (Finset.mem_filter.mp (φP ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩⟩).2).2
              dsimp [fwd]; rw [dif_neg hx]; exact hmem
            have hfy' : ¬ (f (fwd x)).2 = true := by simp [hfy]
            dsimp [bwd]; rw [dif_neg hfy']
            have : (⟨fwd x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfy⟩⟩ : Q) =
                φP ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩⟩ :=
              Subtype.ext (by dsimp [fwd]; rw [dif_neg hx])
            rw [this]; exact congrArg Subtype.val (φP.symm_apply_apply _)
        right_inv := fun y => by
          by_cases hy : (f y).2 = true
          · have hfx : (f (bwd y)).1 = true := by
              have hmem := (Finset.mem_filter.mp (φI.symm ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩).2).2
              dsimp [bwd]; rw [dif_pos hy]; exact hmem
            dsimp [fwd]; rw [dif_pos hfx]
            have : (⟨bwd y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩⟩ : I) =
                φI.symm ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩ :=
              Subtype.ext (by dsimp [bwd]; rw [dif_pos hy])
            rw [this]; exact congrArg Subtype.val (φI.apply_symm_apply _)
          · have hfy : (f y).2 = false := Bool.eq_false_iff.mpr hy
            have hfx : (f (bwd y)).1 = false := by
              have hmem := (Finset.mem_filter.mp (φP.symm ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfy⟩⟩).2).2
              dsimp [bwd]; rw [dif_neg hy]; exact hmem
            have hfx' : ¬ (f (bwd y)).1 = true := by simp [hfx]
            dsimp [fwd]; rw [dif_neg hfx']
            have : (⟨bwd y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩⟩ : P) =
                φP.symm ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfy⟩⟩ :=
              Subtype.ext (by dsimp [bwd]; rw [dif_neg hy])
            rw [this]; exact congrArg Subtype.val (φP.apply_symm_apply _) }
    have hσ_gt : ∀ x : Fin n, x < σ x ↔ (f x).1 = true := by
      intro x; constructor
      · intro hlt; by_contra hx
        have hfx : (f x).1 = false := Bool.eq_false_iff.mpr hx
        let s := (P.orderIsoOfFin rfl).symm ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩⟩
        have hle := (hQPm s).1
        have hs1 : (P.orderIsoOfFin rfl s).val = x := by simp [s]
        have hs2 : (Q.orderIsoOfFin hPQ.symm s).val = σ x := by simp [σ, fwd, hx, φP, s]
        rw [hs1, hs2] at hle; exact hle.not_gt hlt
      · intro hx
        let t := (I.orderIsoOfFin rfl).symm ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
        have hlt := (hIVm t).1
        have ht1 : (I.orderIsoOfFin rfl t).val = x := by simp [t]
        have ht2 : (V.orderIsoOfFin hIV.symm t).val = σ x := by simp [σ, fwd, hx, φI, t]
        rw [ht1, ht2] at hlt; exact hlt
    have hσ_pa : IsParityAlt σ := by
      intro x
      by_cases hx : (f x).1 = true
      · let t := (I.orderIsoOfFin rfl).symm ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
        have hp := (hIVm t).2
        have ht1 : (I.orderIsoOfFin rfl t).val = x := by simp [t]
        have ht2 : (V.orderIsoOfFin hIV.symm t).val = σ x := by simp [σ, fwd, hx, φI, t]
        rw [ht1, ht2] at hp; exact hp.symm
      · have hfx : (f x).1 = false := Bool.eq_false_iff.mpr hx
        let s := (P.orderIsoOfFin rfl).symm ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩⟩
        have hp := (hQPm s).2
        have hs1 : (P.orderIsoOfFin rfl s).val = x := by simp [s]
        have hs2 : (Q.orderIsoOfFin hPQ.symm s).val = σ x := by simp [σ, fwd, hx, φP, s]
        rw [hs1, hs2] at hp; exact hp
    have hσ_av : Avoids321 σ := by
      rw [avoids321_iff]
      refine ⟨?_, ?_⟩
      · intro a b ha hb hab
        have hfa := (hσ_gt a).mp ha
        have hfb := (hσ_gt b).mp hb
        have hlt := φI.strictMono (show (⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfa⟩⟩ : I) <
          ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfb⟩⟩ from hab)
        simpa [σ, fwd, hfa, hfb] using hlt
      · intro a b ha hb hab
        have hfa : ¬ (f a).1 = true := fun h => ha.not_gt ((hσ_gt a).mpr h)
        have hfb : ¬ (f b).1 = true := fun h => hb.not_gt ((hσ_gt b).mpr h)
        have hlt := φP.strictMono (show (⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hfa⟩⟩ : P) <
          ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hfb⟩⟩ from hab)
        simpa [σ, fwd, hfa, hfb] using hlt
    have htr : toTrace σ = f := by
      funext x; apply Prod.ext
      · simp [toTrace, hσ_gt]
      · apply Bool.eq_iff_iff.mpr
        simp only [toTrace, decide_eq_true_eq]
        constructor
        · intro hlt
          have hfx : (f (σ.symm x)).1 = true := (hσ_gt (σ.symm x)).mp (by simpa using hlt)
          have hmem := (Finset.mem_filter.mp (φI ⟨σ.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩⟩).2).2
          have heq : (φI ⟨σ.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩⟩).val = x := by
            have h1 : fwd (σ.symm x) = x := σ.apply_symm_apply x
            change (if hx : (f (σ.symm x)).1 = true then (φI ⟨σ.symm x, _⟩).val else _) = x at h1
            rwa [dif_pos hfx] at h1
          rwa [heq] at hmem
        · intro hx
          have hfx : (f (σ.symm x)).1 = true := by
            have hmem := (Finset.mem_filter.mp (φI.symm ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩).2).2
            change (f (if hy : (f x).2 = true then (φI.symm ⟨x, _⟩).val else _)).1 = true
            rwa [dif_pos hx]
          simpa using (hσ_gt (σ.symm x)).mpr hfx
    exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ_pa, hσ_av⟩, htr⟩
  exact Finset.card_bij (fun σ _ => toTrace σ) hfwd hinj (fun f hf => by
    rcases hsurj f hf with ⟨σ, hσ, htr⟩; exact ⟨σ, hσ, htr⟩)

/-! ### Part 3: Odd-`n` bijection `count123 (2k+1) = count321 (2k+1)` -/

private lemma count123_odd (k : ℕ) : count123 (2 * k + 1) = count321 (2 * k + 1) := by
  unfold count123 count321
  refine Finset.card_bij (fun σ _ => Fin.revPerm.trans σ) ?_ ?_ ?_
  · intro σ hσ
    rcases (Finset.mem_filter.mp hσ).2 with ⟨hpa, hav⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro i
      simp only [Equiv.trans_apply, Fin.revPerm_apply]
      rw [hpa (Fin.rev i)]; simp only [Fin.val_rev]; omega
    · intro a b c hab hbc ⟨h1, h2⟩
      exact hav (Fin.rev c) (Fin.rev b) (Fin.rev a)
        (Fin.rev_lt_rev.mpr hbc) (Fin.rev_lt_rev.mpr hab)
        ⟨by simpa using h2, by simpa using h1⟩
  · intro σ₁ _ σ₂ _ h
    ext i
    have := congrArg (fun τ : Equiv.Perm (Fin (2 * k + 1)) => τ (Fin.rev i)) h
    simpa using congrArg Fin.val this
  · intro τ hτ
    refine ⟨Fin.revPerm.trans τ, ?_, by ext i; simp⟩
    rcases (Finset.mem_filter.mp hτ).2 with ⟨hpa, hav⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro i
      simp only [Equiv.trans_apply, Fin.revPerm_apply]
      rw [hpa (Fin.rev i)]; simp only [Fin.val_rev]; omega
    · intro a b c hab hbc ⟨h1, h2⟩
      exact hav (Fin.rev c) (Fin.rev b) (Fin.rev a)
        (Fin.rev_lt_rev.mpr hbc) (Fin.rev_lt_rev.mpr hab)
        ⟨by simpa using h2, by simpa using h1⟩

/-! ### Part 4: Other four patterns equalities and splitting recurrence -/

private lemma count213_eq_count132 (n : ℕ) : count213 n = count132 n := by
  unfold count213 count132
  let conjRev (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
    Fin.revPerm.trans (σ.trans Fin.revPerm)
  have hinv : ∀ σ, conjRev (conjRev σ) = σ := by intro σ; ext i; simp [conjRev]
  have hpa_rev : ∀ σ, IsParityAlt σ → IsParityAlt (conjRev σ) := by
    intro σ hpa i
    simp only [conjRev, Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev]
    have := hpa (Fin.rev i); simp only [Fin.val_rev] at this; omega
  refine Finset.card_bij (fun σ _ => conjRev σ) ?_ ?_ ?_
  · intro σ hσ
    rcases (Finset.mem_filter.mp hσ).2 with ⟨hpa, hav⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpa_rev σ hpa, ?_⟩
    intro a b c hab hbc ⟨h1, h2⟩
    refine hav (Fin.rev c) (Fin.rev b) (Fin.rev a)
      (Fin.rev_lt_rev.mpr hbc) (Fin.rev_lt_rev.mpr hab)
      ⟨Fin.rev_lt_rev.mp (by simpa [conjRev] using h2),
       Fin.rev_lt_rev.mp (by simpa [conjRev] using h1)⟩
  · intro σ₁ _ σ₂ _ h; rw [← hinv σ₁, ← hinv σ₂, h]
  · intro τ hτ
    rcases (Finset.mem_filter.mp hτ).2 with ⟨hpa, hav⟩
    refine ⟨conjRev τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpa_rev τ hpa, ?_⟩, hinv τ⟩
    intro a b c hab hbc ⟨h1, h2⟩
    refine hav (Fin.rev c) (Fin.rev b) (Fin.rev a)
      (Fin.rev_lt_rev.mpr hbc) (Fin.rev_lt_rev.mpr hab)
      ⟨Fin.rev_lt_rev.mp (by simpa [conjRev] using h2),
       Fin.rev_lt_rev.mp (by simpa [conjRev] using h1)⟩

private lemma count312_eq_count231 (n : ℕ) : count312 n = count231 n := by
  unfold count312 count231
  refine Finset.card_bij (fun σ _ => σ.symm) ?_ ?_ ?_
  · intro σ hσ
    rcases (Finset.mem_filter.mp hσ).2 with ⟨hpa, hav⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by simpa using (hpa (σ.symm i)).symm, ?_⟩
    intro a b c hab hbc ⟨h1, h2⟩
    exact hav (σ.symm c) (σ.symm a) (σ.symm b) h1 h2 ⟨by simpa using hab, by simpa using hbc⟩
  · intro _ _ _ _ h; exact Equiv.symm_bijective.injective h
  · intro τ hτ
    rcases (Finset.mem_filter.mp hτ).2 with ⟨hpa, hav⟩
    refine ⟨τ.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by simpa using (hpa (τ.symm i)).symm, ?_⟩, by simp⟩
    intro a b c hab hbc ⟨h1, h2⟩
    exact hav (τ.symm b) (τ.symm c) (τ.symm a) h1 h2 ⟨by simpa using hab, by simpa using hbc⟩

private def IsParityShift {n : ℕ} (p : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, (σ i).val % 2 = (i.val + p) % 2

private instance {n : ℕ} (p : ℕ) : DecidablePred (@IsParityShift n p) := fun σ => by
  unfold IsParityShift; infer_instance

private def count132S (n p : ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => IsParityShift p σ ∧ Avoids132 σ).card

private def count231S (n p : ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => IsParityShift p σ ∧ Avoids231 σ).card

private lemma count132S_mod2 (m q₁ q₂ : ℕ) (hm : q₁ % 2 = q₂ % 2) :
    count132S m q₁ = count132S m q₂ := by
  unfold count132S
  congr 1; ext σ
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, IsParityShift]
  exact ⟨fun ⟨h1, h2⟩ => ⟨fun i => by have := h1 i; omega, h2⟩,
    fun ⟨h1, h2⟩ => ⟨fun i => by have := h1 i; omega, h2⟩⟩

private lemma count132S_succ (n p : ℕ) :
    count132S (n + 1) p =
      ∑ k : Fin (n + 1),
        if (n % 2 = (k.val + p) % 2) then
          count132S k.val (n - k.val + p) * count132S (n - k.val) (k.val + 1 + p)
        else 0 := by
  unfold count132S
  let S := (Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))).filter
    (fun σ => IsParityShift p σ ∧ Avoids132 σ)
  let top : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  have hpart : S.card = ∑ k : Fin (n + 1), (S.filter (fun σ => σ.symm top = k)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun σ => σ.symm top) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
  rw [hpart]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsplit_aux : ∀ (σ : Equiv.Perm (Fin (n + 1))), σ ∈ S → σ.symm top = k →
      (∀ i : Fin k.val, n - k.val ≤ (σ ⟨i.val, by omega⟩).val ∧ (σ ⟨i.val, by omega⟩).val < n) ∧
      (∀ j : Fin (n - k.val), (σ ⟨k.val + 1 + j.val, by omega⟩).val < n - k.val) := by
    intro σ hσ hsym
    have hstk : σ k = top := by simp [← hsym]
    have hav := (Finset.mem_filter.mp hσ).2.2
    have hsp : ∀ i j : Fin (n + 1), i < k → k < j → σ j < σ i := by
      intro i j hi hj
      by_contra hle; push Not at hle
      have hlt : σ i < σ j := lt_of_le_of_ne hle fun h => (hi.trans hj).ne (σ.injective h)
      have htop : σ j < σ k := by
        rw [hstk]; exact lt_of_le_of_ne (Fin.le_def.mpr (by change (σ j).val ≤ n; have := (σ j).2; omega))
          (fun h => hj.ne' (σ.injective (h.trans hstk.symm)))
      exact hav i k j hi hj ⟨hlt, htop⟩
    have hL : ∀ i : Fin k.val, n - k.val ≤ (σ ⟨i.val, by omega⟩).val ∧ (σ ⟨i.val, by omega⟩).val < n := by
      intro i
      have hne : (σ ⟨i.val, by omega⟩).val ≠ n := fun h => by
        have := congrArg Fin.val (σ.injective ((Fin.ext h).trans hstk.symm)); dsimp at this; omega
      have hlt : (σ ⟨i.val, by omega⟩).val < n := by have := (σ ⟨i.val, by omega⟩).2; omega
      let U := Finset.univ.filter (fun j : Fin (n + 1) => k < j)
      have hUcard : U.card = n - k.val := by have := card_fin_gt k; change U.card = n + 1 - 1 - k.val at this; omega
      have hsub : U.image σ ⊆ Finset.univ.filter (fun y : Fin (n + 1) => y < σ ⟨i.val, by omega⟩) := by
        intro y hy; rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hsp _ _ (Fin.lt_def.mpr i.2) (Finset.mem_filter.mp hj).2⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ σ.injective, hUcard, card_fin_lt] at hle
      exact ⟨hle, hlt⟩
    refine ⟨hL, fun j => ?_⟩
    by_contra hge; push Not at hge
    have hne : (σ ⟨k.val + 1 + j.val, by omega⟩).val ≠ n := fun h => by
      have := congrArg Fin.val (σ.injective ((Fin.ext h).trans hstk.symm)); dsimp at this; omega
    let U := Finset.univ.filter (fun i : Fin (n + 1) => i < k)
    let T := Finset.univ.filter (fun y : Fin (n + 1) => n - k.val ≤ y.val ∧ y.val < n)
    have hsub : U.image σ ⊆ T := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL ⟨i.val, (Finset.mem_filter.mp hi).2⟩⟩
    have hmem : σ ⟨k.val + 1 + j.val, by omega⟩ ∈ T :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge, by have := (σ ⟨k.val + 1 + j.val, by omega⟩).2; omega⟩
    have hnmem : σ ⟨k.val + 1 + j.val, by omega⟩ ∉ U.image σ := by
      intro hy; rcases Finset.mem_image.mp hy with ⟨i, hi, heq⟩
      have := congrArg Fin.val (σ.injective heq); have hi' : i.val < k.val := (Finset.mem_filter.mp hi).2
      dsimp at this; omega
    have hTcard : T.card = k.val := by
      have h := Finset.card_bij (fun y _ => y.val) (s := T) (t := Finset.Ico (n - k.val) n)
        (fun y hy => Finset.mem_Ico.mpr (Finset.mem_filter.mp hy).2)
        (fun _ _ _ _ h => Fin.ext h)
        (fun m hm => ⟨⟨m, by have := (Finset.mem_Ico.mp hm).2; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hm⟩, rfl⟩)
      rw [h, Nat.card_Ico]; omega
    have hle := Finset.card_le_card (Finset.insert_subset hmem hsub)
    rw [Finset.card_insert_of_notMem hnmem, Finset.card_image_of_injective _ σ.injective,
      card_fin_lt, hTcard] at hle
    omega
  by_cases hpar : n % 2 = (k.val + p) % 2
  · simp only [hpar, ↓reduceIte]
    let L := (Finset.univ : Finset (Equiv.Perm (Fin k.val))).filter
      (fun τ => IsParityShift (n - k.val + p) τ ∧ Avoids132 τ)
    let R := (Finset.univ : Finset (Equiv.Perm (Fin (n - k.val)))).filter
      (fun ρ => IsParityShift (k.val + 1 + p) ρ ∧ Avoids132 ρ)
    rw [← Finset.card_product]
    refine Finset.card_bij
      (fun σ hσ =>
        let hs := hsplit_aux σ (Finset.mem_filter.mp hσ).1 (Finset.mem_filter.mp hσ).2
        let τ : Equiv.Perm (Fin k.val) := Equiv.ofBijective
          (fun i => ⟨(σ ⟨i.val, by omega⟩).val - (n - k.val), by have := hs.1 i; omega⟩)
          (Finite.injective_iff_bijective.mp fun a b h => by
            have hv := congrArg Fin.val h; dsimp at hv
            have ha := hs.1 a; have hb := hs.1 b
            have heq := congrArg Fin.val (σ.injective (Fin.ext (by omega : (σ ⟨a.val, by omega⟩).val = (σ ⟨b.val, by omega⟩).val)))
            exact Fin.ext (by simpa using heq))
        let ρ : Equiv.Perm (Fin (n - k.val)) := Equiv.ofBijective
          (fun j => ⟨(σ ⟨k.val + 1 + j.val, by omega⟩).val, hs.2 j⟩)
          (Finite.injective_iff_bijective.mp fun a b h => by
            have hv := congrArg Fin.val h; dsimp at hv
            have heq := congrArg Fin.val (σ.injective (Fin.ext hv))
            exact Fin.ext (by dsimp at heq; omega))
        (τ, ρ))
      ?_ ?_ ?_
    · intro σ hσ
      have hpa := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2.1
      have hav := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2.2
      have hs := hsplit_aux σ (Finset.mem_filter.mp hσ).1 (Finset.mem_filter.mp hσ).2
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
      · intro i; have hp := hpa ⟨i.val, by omega⟩; have hi := hs.1 i
        simp only [Equiv.ofBijective_apply] at hp ⊢; omega
      · intro a b c hab hbc ⟨h1, h2⟩
        have ha := hs.1 a; have hb := hs.1 b; have hc := hs.1 c
        exact hav ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ ⟨c.val, by omega⟩ hab hbc
          ⟨by simp only [Fin.lt_def, Equiv.ofBijective_apply] at h1 ⊢; omega,
           by simp only [Fin.lt_def, Equiv.ofBijective_apply] at h2 ⊢; omega⟩
      · intro j; have hp := hpa ⟨k.val + 1 + j.val, by omega⟩
        simp only [Equiv.ofBijective_apply] at hp ⊢; omega
      · intro a b c hab hbc ⟨h1, h2⟩
        exact hav ⟨k.val + 1 + a.val, by omega⟩ ⟨k.val + 1 + b.val, by omega⟩ ⟨k.val + 1 + c.val, by omega⟩
          (by simp only [Fin.lt_def]; omega) (by simp only [Fin.lt_def]; omega)
          ⟨by simp only [Fin.lt_def, Equiv.ofBijective_apply] at h1 ⊢; exact h1,
           by simp only [Fin.lt_def, Equiv.ofBijective_apply] at h2 ⊢; exact h2⟩
    · intro σ₁ h1 σ₂ h2 heq
      have hs1 := hsplit_aux σ₁ (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h1).2
      have hs2 := hsplit_aux σ₂ (Finset.mem_filter.mp h2).1 (Finset.mem_filter.mp h2).2
      have hstk1 : σ₁ k = top := by simp [← (Finset.mem_filter.mp h1).2]
      have hstk2 : σ₂ k = top := by simp [← (Finset.mem_filter.mp h2).2]
      ext x
      have hxlt := x.2
      by_cases hx : x.val < k.val
      · have h := congrArg (fun p => (p.1 ⟨x.val, hx⟩).val) heq
        dsimp only [] at h
        have hg1 := (hs1.1 ⟨x.val, hx⟩).1; have hg2 := (hs2.1 ⟨x.val, hx⟩).1
        dsimp only [] at hg1 hg2
        simp only [Equiv.ofBijective_apply] at h
        have hfin : ∀ (hx' : x.val < n + 1), (⟨x.val, hx'⟩ : Fin (n + 1)) = x := fun _ => Fin.ext rfl
        simp only [hfin] at h hg1 hg2
        omega
      · by_cases hxk : x = k
        · subst hxk; rw [hstk1, hstk2]
        · have hxgt : k.val < x.val := by have : x.val ≠ k.val := fun h => hxk (Fin.ext h); omega
          have h := congrArg (fun p => (p.2 ⟨x.val - k.val - 1, by omega⟩).val) heq
          change (σ₁ ⟨k.val + 1 + (x.val - k.val - 1), _⟩).val = (σ₂ ⟨k.val + 1 + (x.val - k.val - 1), _⟩).val at h
          have hxrw : (⟨k.val + 1 + (x.val - k.val - 1), by omega⟩ : Fin (n + 1)) = x := Fin.ext (by dsimp; omega)
          rwa [hxrw] at h
    · rintro ⟨τ, ρ⟩ htr
      rcases Finset.mem_product.mp htr with ⟨hτ, hρ⟩
      rcases (Finset.mem_filter.mp hτ).2 with ⟨hτpa, hτav⟩
      rcases (Finset.mem_filter.mp hρ).2 with ⟨hρpa, hρav⟩
      let g (x : Fin (n + 1)) : Fin (n + 1) :=
        if hx : x.val < k.val then ⟨n - k.val + (τ ⟨x.val, hx⟩).val, by have := (τ ⟨x.val, hx⟩).2; omega⟩
        else if hxk : x.val = k.val then top
        else ⟨(ρ ⟨x.val - k.val - 1, by have := x.2; omega⟩).val, by have := (ρ ⟨x.val - k.val - 1, by have := x.2; omega⟩).2; omega⟩
      have hginj : Function.Injective g := by
        intro a b h
        have hv := congrArg Fin.val h
        have ha2 := a.2; have hb2 := b.2
        by_cases ha : a.val < k.val <;> by_cases hb : b.val < k.val
        · simp only [g, ha, hb, ↓reduceDIte] at hv
          have hτeq : (τ ⟨a.val, ha⟩).val = (τ ⟨b.val, hb⟩).val := by omega
          have := congrArg Fin.val (τ.injective (Fin.ext hτeq)); dsimp at this; exact Fin.ext this
        · simp only [g, ha, hb, ↓reduceDIte] at hv
          split_ifs at hv
          · change n - k.val + (τ ⟨a.val, ha⟩).val = n at hv; have := (τ ⟨a.val, ha⟩).2; omega
          · change n - k.val + (τ ⟨a.val, ha⟩).val = (ρ ⟨b.val - k.val - 1, _⟩).val at hv
            have := (ρ ⟨b.val - k.val - 1, by omega⟩).2; omega
        · simp only [g, ha, hb, ↓reduceDIte] at hv
          split_ifs at hv
          · change n = n - k.val + (τ ⟨b.val, hb⟩).val at hv; have := (τ ⟨b.val, hb⟩).2; omega
          · change (ρ ⟨a.val - k.val - 1, _⟩).val = n - k.val + (τ ⟨b.val, hb⟩).val at hv
            have := (ρ ⟨a.val - k.val - 1, by omega⟩).2; omega
        · by_cases ha' : a.val = k.val <;> by_cases hb' : b.val = k.val
          · exact Fin.ext (by omega)
          · simp only [g, hb, ha', hb', ↓reduceDIte, Nat.lt_irrefl] at hv
            change n = (ρ ⟨b.val - k.val - 1, _⟩).val at hv; have := (ρ ⟨b.val - k.val - 1, by omega⟩).2; omega
          · simp only [g, ha, ha', hb', ↓reduceDIte, Nat.lt_irrefl] at hv
            change (ρ ⟨a.val - k.val - 1, _⟩).val = n at hv; have := (ρ ⟨a.val - k.val - 1, by omega⟩).2; omega
          · simp only [g, ha, hb, ha', hb', ↓reduceDIte] at hv
            have hρeq := congrArg Fin.val (ρ.injective (Fin.ext hv)); dsimp only [] at hρeq; exact Fin.ext (by omega)
      let σ : Equiv.Perm (Fin (n + 1)) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
      have hσk : σ k = top := by simp [σ, g]
      have hσpa : IsParityShift p σ := by
        intro x; simp only [σ, Equiv.ofBijective_apply, g]
        by_cases hx : x.val < k.val
        · simp only [hx, ↓reduceDIte]; have := hτpa ⟨x.val, hx⟩; dsimp at this; omega
        · by_cases hxk : x.val = k.val
          · simp only [hxk, ↓reduceDIte, Nat.lt_irrefl, top]; exact hpar
          · simp only [hx, hxk, ↓reduceDIte]; have := hρpa ⟨x.val - k.val - 1, by have := x.2; omega⟩; dsimp at this; omega
      have hσav : Avoids132 σ := by
        intro a b c hab hbc ⟨h1, h2⟩
        change (σ a).val < (σ c).val at h1
        change (σ c).val < (σ b).val at h2
        simp only [σ, Equiv.ofBijective_apply, g] at h1 h2
        have ha_lt : a.val < b.val := hab; have hb_lt : b.val < c.val := hbc; have hc2 := c.2
        by_cases hc : c.val < k.val
        · have ha : a.val < k.val := by omega
          have hb : b.val < k.val := by omega
          simp only [ha, hb, hc, ↓reduceDIte] at h1 h2
          exact hτav ⟨a.val, ha⟩ ⟨b.val, hb⟩ ⟨c.val, hc⟩ (Fin.lt_def.mpr ha_lt) (Fin.lt_def.mpr hb_lt)
            ⟨by dsimp only [] at h1 ⊢; omega, by dsimp only [] at h2 ⊢; omega⟩
        · by_cases hb : b.val < k.val
          · have ha : a.val < k.val := by omega
            simp only [ha, hb, hc, ↓reduceDIte] at h1 h2
            split_ifs at h1 h2
            · change n - k.val + _ < n at h1; change n < n - k.val + _ at h2; have := (τ ⟨b.val, hb⟩).2; omega
            · change n - k.val + _ < (ρ ⟨c.val - k.val - 1, _⟩).val at h1; have := (ρ ⟨c.val - k.val - 1, by omega⟩).2; omega
          · by_cases ha : a.val < k.val
            · have hc' : c.val ≠ k.val := by omega
              simp only [ha, hc, hc', ↓reduceDIte] at h1
              change n - k.val + (τ ⟨a.val, ha⟩).val < (ρ ⟨c.val - k.val - 1, _⟩).val at h1
              have := (ρ ⟨c.val - k.val - 1, by omega⟩).2; omega
            · by_cases ha' : a.val = k.val
              · have hc' : c.val ≠ k.val := by omega
                simp only [ha', hc, hc', ↓reduceDIte, Nat.lt_irrefl] at h1
                change n < (ρ ⟨c.val - k.val - 1, _⟩).val at h1
                have := (ρ ⟨c.val - k.val - 1, by omega⟩).2; omega
              · have hb' : b.val ≠ k.val := by omega
                have hc' : c.val ≠ k.val := by omega
                simp only [ha, hb, hc, ha', hb', hc', ↓reduceDIte] at h1 h2
                exact hρav ⟨a.val - k.val - 1, by omega⟩ ⟨b.val - k.val - 1, by omega⟩ ⟨c.val - k.val - 1, by omega⟩
                  (show a.val - k.val - 1 < b.val - k.val - 1 by omega)
                  (show b.val - k.val - 1 < c.val - k.val - 1 by omega)
                  ⟨by omega, by omega⟩
      refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσpa, hσav⟩,
        σ.symm_apply_eq.mpr hσk.symm⟩, ?_⟩
      apply Prod.ext
      · ext i; simp only [Equiv.ofBijective_apply, σ, g, dif_pos i.2, Fin.eta]; omega
      · ext j
        have hj1 : ¬ k.val + 1 + j.val < k.val := by omega
        have hj2 : ¬ k.val + 1 + j.val = k.val := by omega
        simp only [Equiv.ofBijective_apply, σ, g, dif_neg hj1, dif_neg hj2]
        congr 2; ext; dsimp; omega
  · simp only [hpar, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro σ hσ hsym
    have hpa := (Finset.mem_filter.mp hσ).2.1 k
    have : σ k = top := by simp [← hsym]
    rw [this] at hpa; exact hpar hpa

private lemma count132S_even_flip (m : ℕ) : count132S (2 * m) 1 = count132S (2 * m) 0 := by
  cases m with
  | zero =>
    unfold count132S
    have : ∀ p (σ : Equiv.Perm (Fin 0)), IsParityShift p σ ∧ Avoids132 σ :=
      fun _ _ => ⟨fun i => i.elim0, fun i => i.elim0⟩
    simp [this]
  | succ m =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, count132S_succ, count132S_succ]
    refine Finset.sum_bij (fun k _ => Fin.rev k) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.rev_injective h)
      (fun k _ => ⟨Fin.rev k, Finset.mem_univ _, Fin.rev_rev k⟩) ?_
    intro k _
    have hk : (Fin.rev k).val = 2 * m + 1 - k.val := by simp [Fin.val_rev]
    by_cases he : k.val % 2 = 0
    · rw [if_pos (by omega : (2 * m + 1) % 2 = (k.val + 1) % 2),
        if_pos (by omega : (2 * m + 1) % 2 = ((Fin.rev k).val + 0) % 2)]
      simp only [hk, add_zero, show 2 * m + 1 - (2 * m + 1 - k.val) = k.val by omega]
      rw [count132S_mod2 (2 * m + 1 - k.val) (k.val + 1 + 1) k.val (by omega), mul_comm]
    · rw [if_neg (by omega : ¬ (2 * m + 1) % 2 = (k.val + 1) % 2),
        if_neg (by omega : ¬ (2 * m + 1) % 2 = ((Fin.rev k).val + 0) % 2)]

private lemma count231S_eq_count132S (n p : ℕ) : count231S n p = count132S n p := by
  have hrev : ∀ (m q : ℕ), count231S m q = count132S m (m - 1 + q) := by
    intro m q; unfold count231S count132S
    refine Finset.card_bij (fun σ _ => Fin.revPerm.trans σ) ?_ ?_ ?_
    · intro σ hσ
      rcases (Finset.mem_filter.mp hσ).2 with ⟨hpa, hav⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro i; simp only [Equiv.trans_apply, Fin.revPerm_apply]
        have := hpa (Fin.rev i); simp only [Fin.val_rev] at this ⊢; omega
      · intro a b c hab hbc ⟨h1, h2⟩
        exact hav (Fin.rev c) (Fin.rev b) (Fin.rev a)
          (Fin.rev_lt_rev.mpr hbc) (Fin.rev_lt_rev.mpr hab) ⟨by simpa using h1, by simpa using h2⟩
    · intro _ _ _ _ h; ext i
      have := congrArg (fun τ : Equiv.Perm (Fin m) => τ (Fin.rev i)) h
      simpa using congrArg Fin.val this
    · intro τ hτ
      rcases (Finset.mem_filter.mp hτ).2 with ⟨hpa, hav⟩
      refine ⟨Fin.revPerm.trans τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, by ext i; simp⟩
      · intro i; simp only [Equiv.trans_apply, Fin.revPerm_apply]
        have := hpa (Fin.rev i); simp only [Fin.val_rev] at this ⊢; omega
      · intro a b c hab hbc ⟨h1, h2⟩
        exact hav (Fin.rev c) (Fin.rev b) (Fin.rev a)
          (Fin.rev_lt_rev.mpr hbc) (Fin.rev_lt_rev.mpr hab) ⟨by simpa using h1, by simpa using h2⟩
  cases n with
  | zero =>
    unfold count231S count132S
    have h1 : ∀ (σ : Equiv.Perm (Fin 0)), IsParityShift p σ ∧ Avoids231 σ := fun _ =>
      ⟨fun i => i.elim0, fun i => i.elim0⟩
    have h2 : ∀ (σ : Equiv.Perm (Fin 0)), IsParityShift p σ ∧ Avoids132 σ := fun _ =>
      ⟨fun i => i.elim0, fun i => i.elim0⟩
    simp [h1, h2]
  | succ n =>
    rw [hrev (n + 1) p]
    by_cases hn : n % 2 = 0
    · exact count132S_mod2 (n + 1) (n + 1 - 1 + p) p (by omega)
    · rw [count132S_mod2 (n + 1) (n + 1 - 1 + p) ((p + 1) % 2) (by omega),
        count132S_mod2 (n + 1) p (p % 2) (by omega)]
      have heq_m := count132S_even_flip ((n + 1) / 2)
      rw [show 2 * ((n + 1) / 2) = n + 1 by omega] at heq_m
      by_cases hp : p % 2 = 0
      · rw [hp, show (p + 1) % 2 = 1 by omega]; exact heq_m
      · rw [show p % 2 = 1 by omega, show (p + 1) % 2 = 0 by omega]; exact heq_m.symm

private lemma count132_eq_count132S0 (n : ℕ) : count132 n = count132S n 0 := by
  unfold count132 count132S; congr 1

private lemma count231_eq_count231S0 (n : ℕ) : count231 n = count231S n 0 := by
  unfold count231 count231S; congr 1

/-! ### Part 5: Ternary-Catalan closed forms via Raney's lemma -/

private def stepVal (b : Bool) : ℤ := if b then -2 else 1

private lemma list_sum_stepVal (u : List Bool) :
    (u.map stepVal).sum = (u.length : ℤ) - 3 * u.count true := by
  induction u with
  | nil => simp
  | cons b t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.count_cons, ih, stepVal]
    cases b <;> simp <;> omega

private def isGoodWord {L : ℕ} (w : Fin L → Bool) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ L →
    0 < ∑ i ∈ Finset.univ.filter (fun i : Fin L => i.val < j), stepVal (w i)

private instance {L : ℕ} : DecidablePred (@isGoodWord L) := fun w => by
  unfold isGoodWord; infer_instance

private def goodWords (k m : ℕ) : Finset (Fin (3 * m + k) → Bool) :=
  Finset.univ.filter fun w =>
    (Finset.univ.filter (fun i => w i = true)).card = m ∧ isGoodWord w

private def allWords (k m : ℕ) : Finset (Fin (3 * m + k) → Bool) :=
  Finset.univ.filter fun w => (Finset.univ.filter (fun i => w i = true)).card = m

private lemma card_allWords (k m : ℕ) : (allWords k m).card = (3 * m + k).choose m := by
  have h : (allWords k m).card = (Finset.univ.powersetCard m : Finset (Finset (Fin (3 * m + k)))).card := by
    refine Finset.card_bij (fun w _ => Finset.univ.filter fun i => w i = true) ?_ ?_ ?_
    · intro w hw; exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hw).2⟩
    · intro w1 _ w2 _ heq; funext i
      have := Finset.ext_iff.mp heq i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      cases h1 : w1 i <;> cases h2 : w2 i <;> simp_all
    · intro S hS
      refine ⟨fun i => decide (i ∈ S), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ext i; simp⟩
      simpa using (Finset.mem_powersetCard.mp hS).2
  rw [h, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma sum_stepVal_of_allWords {k m : ℕ} {w : Fin (3 * m + k) → Bool} (hw : w ∈ allWords k m) :
    ∑ i : Fin (3 * m + k), stepVal (w i) = k := by
  have hc : (Finset.univ.filter fun i => w i = true).card = m := (Finset.mem_filter.mp hw).2
  have hcf : (Finset.univ.filter fun i => w i = false).card = 2 * m + k := by
    have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun i : Fin (3 * m + k) => w i = true)
    simp only [Finset.card_univ, Fintype.card_fin, hc] at hsum
    have heq : (Finset.univ.filter fun i : Fin (3 * m + k) => ¬ w i = true) =
        Finset.univ.filter (fun i => w i = false) := by ext i; simp [Bool.not_eq_true]
    rw [heq] at hsum; omega
  have hsplit : ∑ i : Fin (3 * m + k), stepVal (w i) =
      (∑ i ∈ Finset.univ.filter (fun i => w i = true), stepVal (w i)) +
      (∑ i ∈ Finset.univ.filter (fun i => w i = false), stepVal (w i)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => w i = true)]
    congr 1; exact Finset.sum_congr (by ext i; simp [Bool.not_eq_true]) (fun _ _ => rfl)
  rw [hsplit]
  have h1 : ∑ i ∈ Finset.univ.filter (fun i => w i = true), stepVal (w i) = -(2 * (m : ℤ)) := by
    have hcongr : ∑ i ∈ Finset.univ.filter (fun i => w i = true), stepVal (w i) =
        ∑ _ ∈ Finset.univ.filter (fun i => w i = true), (-2 : ℤ) :=
      Finset.sum_congr rfl fun i hi => by simp [stepVal, (Finset.mem_filter.mp hi).2]
    rw [hcongr, Finset.sum_const, hc, nsmul_eq_mul]; ring
  have h2 : ∑ i ∈ Finset.univ.filter (fun i => w i = false), stepVal (w i) = 2 * (m : ℤ) + k := by
    have hcongr : ∑ i ∈ Finset.univ.filter (fun i => w i = false), stepVal (w i) =
        ∑ _ ∈ Finset.univ.filter (fun i => w i = false), (1 : ℤ) :=
      Finset.sum_congr rfl fun i hi => by simp [stepVal, (Finset.mem_filter.mp hi).2]
    rw [hcongr, Finset.sum_const, hcf, nsmul_eq_mul]; push_cast; ring
  omega

private lemma raney_card (k m : ℕ) (hk : 0 < k) (w : Fin (3 * m + k) → Bool)
    (hw : w ∈ allWords k m) :
    (Finset.univ.filter fun r : Fin (3 * m + k) =>
      isGoodWord (fun i : Fin (3 * m + k) => w ⟨(i.val + r.val) % (3 * m + k), Nat.mod_lt _ (by omega)⟩)).card = k := by
  let L := 3 * m + k
  have hL : 0 < L := by omega
  have hsum_all : ∑ i : Fin (3 * m + k), stepVal (w i) = k := sum_stepVal_of_allWords hw
  let stepN (j : ℕ) : ℤ := stepVal (w ⟨j % L, Nat.mod_lt _ hL⟩)
  let s (j : ℕ) : ℤ := ∑ t ∈ Finset.range j, stepN t
  have hstep_le : ∀ j, s (j + 1) ≤ s j + 1 := fun j => by
    have : s (j + 1) = s j + stepN j := Finset.sum_range_succ stepN j
    rw [this]; dsimp [stepN, stepVal]; split_ifs <;> omega
  have hper_step : ∀ j, stepN (j + L) = stepN j := fun j => by simp [stepN, Nat.add_mod_right]
  have hs_period : ∀ j, s (j + L) = s j + k := by
    intro j; induction j with
    | zero =>
      simp only [s, Finset.range_zero, Finset.sum_empty, zero_add]
      have hsum_eq : ∑ t ∈ Finset.range L, stepN t = ∑ i : Fin L, stepVal (w i) := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun i _ => by simp [stepN, Nat.mod_eq_of_lt i.2]
      rw [hsum_eq, hsum_all]
    | succ j ih =>
      rw [show j + 1 + L = (j + L) + 1 by omega]
      simp only [s, Finset.sum_range_succ] at ih ⊢
      rw [ih, hper_step j]; ring
  have hs_add_mul : ∀ j q, s (j + q * L) = s j + q * k := by
    intro j q; induction q with
    | zero => simp
    | succ q ih => rw [show j + (q + 1) * L = (j + q * L) + L by ring, hs_period, ih]; push_cast; ring
  have hgood_iff : ∀ r : Fin L,
      isGoodWord (fun i : Fin L => w ⟨(i.val + r.val) % L, Nat.mod_lt _ hL⟩) ↔
      ∀ j : ℕ, r.val < j → s r.val < s j := by
    intro r
    have hpref : ∀ t : ℕ, t ≤ L →
        ∑ i ∈ Finset.univ.filter (fun i : Fin L => i.val < t),
          stepVal (w ⟨(i.val + r.val) % L, Nat.mod_lt _ hL⟩) =
        s (r.val + t) - s r.val := by
      intro t ht
      have hsum1 : ∑ i ∈ Finset.univ.filter (fun i : Fin L => i.val < t),
          stepVal (w ⟨(i.val + r.val) % L, Nat.mod_lt _ hL⟩) =
          ∑ u ∈ Finset.range t, stepN (r.val + u) :=
        Finset.sum_bij (fun i _ => i.val)
          (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun u hu => ⟨⟨u, by have := Finset.mem_range.mp hu; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hu⟩, rfl⟩)
          (fun i _ => by simp [stepN, add_comm])
      rw [hsum1]; dsimp [s]; rw [Finset.sum_range_add]; ring
    constructor
    · intro hg j hj
      let q := (j - r.val - 1) / L
      let t := (j - r.val - 1) % L + 1
      have hjt : j = (r.val + t) + q * L := by
        have hdm := Nat.div_add_mod (j - r.val - 1) L
        rw [mul_comm L] at hdm
        dsimp [q, t]; omega
      rw [hjt, hs_add_mul]
      have ht_le : t ≤ L := by dsimp [t]; have := Nat.mod_lt (j - r.val - 1) hL; omega
      have ht := hg t (by omega) ht_le; rw [hpref t ht_le] at ht
      have hqk : (0 : ℤ) ≤ q * k := by positivity
      omega
    · intro hall t h1 h2; rw [hpref t h2]; have := hall (r.val + t) (by omega); omega
  have hneL : (Finset.univ : Finset (Fin L)).Nonempty := ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  let M : ℤ := (Finset.univ.image (fun r : Fin L => s r.val)).min' (hneL.image _)
  have hM_le : ∀ j : ℕ, M ≤ s j := by
    intro j
    have hsj : s j = s (j % L) + (j / L : ℕ) * k := by
      have := hs_add_mul (j % L) (j / L)
      rwa [show j % L + j / L * L = j by rw [add_comm, mul_comm]; exact Nat.div_add_mod j L] at this
    have hm : M ≤ s (j % L) := Finset.min'_le (Finset.univ.image (fun r : Fin L => s r.val)) (s (j % L))
      (Finset.mem_image.mpr ⟨(⟨j % L, Nat.mod_lt _ hL⟩ : Fin L), Finset.mem_univ _, rfl⟩)
    have hqk : (0 : ℤ) ≤ (j / L : ℕ) * k := by positivity
    omega
  rcases Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image (fun r : Fin L => s r.val)) (hneL.image _)) with ⟨r0, _, hr0⟩
  let G := Finset.univ.filter fun r : Fin L =>
    isGoodWord (fun i : Fin L => w ⟨(i.val + r.val) % L, Nat.mod_lt _ hL⟩)
  have hbij : G.card = (Finset.Ico M (M + k)).card := by
    refine Finset.card_bij (fun r _ => s r.val) ?_ ?_ ?_
    · intro r hr
      have hall := (hgood_iff r).mp (Finset.mem_filter.mp hr).2
      have h2 : s r.val < s (r0.val + L) := hall (r0.val + L) (by omega)
      rw [hs_period, hr0] at h2
      exact Finset.mem_Ico.mpr ⟨hM_le r.val, h2⟩
    · intro r1 h1 r2 h2 heq; by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact (((hgood_iff r1).mp (Finset.mem_filter.mp h1).2) r2.val hlt).ne heq
      · exact (((hgood_iff r2).mp (Finset.mem_filter.mp h2).2) r1.val hgt).ne heq.symm
    · intro v hv
      rcases Finset.mem_Ico.mp hv with ⟨hMv, hvk⟩
      let A := (Finset.range L).filter (fun j => s j ≤ v)
      have hAne : A.Nonempty := ⟨r0.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr r0.2, by rw [hr0]; exact hMv⟩⟩
      let r := A.max' hAne
      have hrA := Finset.max'_mem A hAne
      have hrL : r < L := Finset.mem_range.mp (Finset.mem_filter.mp hrA).1
      have hsr_le : s r ≤ v := (Finset.mem_filter.mp hrA).2
      have hgt_after : ∀ j : ℕ, r < j → v < s j := by
        intro j hj
        by_cases hjL : j < L
        · by_contra hle; push Not at hle
          have := Finset.le_max' A j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjL, hle⟩); omega
        · have hsj : s j = s (j % L) + (j / L : ℕ) * k := by
            have := hs_add_mul (j % L) (j / L)
            rwa [show j % L + j / L * L = j by rw [add_comm, mul_comm]; exact Nat.div_add_mod j L] at this
          have hq1 : 1 ≤ j / L := Nat.div_pos (by omega) hL
          have hmq : M ≤ s (j % L) := hM_le _
          have hqk : (k : ℤ) ≤ (j / L : ℕ) * k := by exact_mod_cast (by nlinarith : k ≤ (j / L) * k)
          omega
      have hsr_eq : s r = v := le_antisymm hsr_le (by have := hgt_after (r + 1) (Nat.lt_succ_self r); have := hstep_le r; omega)
      refine ⟨⟨r, hrL⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hgood_iff ⟨r, hrL⟩).mpr fun j hj => by rw [hsr_eq]; exact hgt_after j hj⟩, hsr_eq⟩
  rw [hbij, Int.card_Ico]; omega

private lemma raney_formula (k m : ℕ) (hk : 0 < k) :
    (3 * m + k) * (goodWords k m).card = k * (3 * m + k).choose m := by
  set L := 3 * m + k
  have hL : 0 < L := by omega
  let rot (r : Fin L) (w : Fin L → Bool) : Fin L → Bool :=
    fun i => w ⟨(i.val + r.val) % L, Nat.mod_lt _ hL⟩
  have hsum1 : ∑ w ∈ allWords k m,
      ∑ r : Fin L, (if isGoodWord (rot r w) then (1 : ℕ) else 0) = k * (allWords k m).card := by
    calc ∑ w ∈ allWords k m, ∑ r : Fin L, (if isGoodWord (rot r w) then (1 : ℕ) else 0)
        = ∑ w ∈ allWords k m, (Finset.univ.filter fun r : Fin L => isGoodWord (rot r w)).card :=
          Finset.sum_congr rfl fun w _ => by simp
      _ = ∑ _ ∈ allWords k m, k := Finset.sum_congr rfl fun w hw => raney_card k m hk w hw
      _ = k * (allWords k m).card := by simp [mul_comm]
  have hrot_bij : ∀ r : Fin L, (allWords k m |>.filter fun w => isGoodWord (rot r w)).card = (goodWords k m).card := by
    intro r
    let rotInv (w : Fin L → Bool) : Fin L → Bool :=
      fun i => w ⟨(i.val + L - r.val) % L, Nat.mod_lt _ hL⟩
    have hmod_inv : ∀ a : ℕ, a < L → ((a + L - r.val) % L + r.val) % L = a := by
      intro a ha; have hr := r.2
      by_cases h1 : a + L - r.val < L
      · rw [Nat.mod_eq_of_lt h1, show a + L - r.val + r.val = a + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt ha]
      · have hle : L ≤ a + L - r.val := Nat.le_of_not_lt h1
        have hsub : a + L - r.val - L < L := by omega
        rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt hsub,
          show a + L - r.val - L + r.val = a by omega, Nat.mod_eq_of_lt ha]
    have hcomp1 : ∀ w, rotInv (rot r w) = w := fun w => by
      funext i; dsimp [rotInv, rot]; congr 1; exact Fin.ext (hmod_inv i.val i.2)
    have hcomp2 : ∀ w, rot r (rotInv w) = w := fun w => by
      funext i; dsimp [rotInv, rot]; congr 1; apply Fin.ext
      have hi := i.2; have hr := r.2
      change ((i.val + r.val) % L + L - r.val) % L = i.val
      by_cases h1 : i.val + r.val < L
      · rw [Nat.mod_eq_of_lt h1, show i.val + r.val + L - r.val = i.val + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      · have hle : L ≤ i.val + r.val := Nat.le_of_not_lt h1
        have hsub : i.val + r.val - L < L := by omega
        rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt hsub,
          show i.val + r.val - L + L - r.val = i.val by omega, Nat.mod_eq_of_lt hi]
    have hcnt : ∀ w, (Finset.univ.filter fun i => rot r w i = true).card =
        (Finset.univ.filter fun i => w i = true).card := fun w =>
      Finset.card_bij (fun i _ => ⟨(i.val + r.val) % L, Nat.mod_lt _ hL⟩)
        (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
        (fun a _ b _ h => by
          have hv : (a.val + r.val) % L = (b.val + r.val) % L := congrArg Fin.val h
          apply Fin.ext
          have ha := a.2; have hb := b.2; have hr := r.2
          by_cases h1 : a.val + r.val < L <;> by_cases h2 : b.val + r.val < L
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at hv; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega)
        (fun j hj => ⟨⟨(j.val + L - r.val) % L, Nat.mod_lt _ hL⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have heq : (⟨((j.val + L - r.val) % L + r.val) % L, Nat.mod_lt _ hL⟩ : Fin L) = j := Fin.ext (hmod_inv j.val j.2)
            dsimp [rot]; rw [heq]
            exact (Finset.mem_filter.mp hj).2⟩,
          Fin.ext (hmod_inv j.val j.2)⟩)
    refine Finset.card_bij (fun w _ => rot r w) ?_ ?_ ?_
    · intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwa, hwg⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hcnt]; exact (Finset.mem_filter.mp hwa).2, hwg⟩
    · intro w1 _ w2 _ h; rw [← hcomp1 w1, ← hcomp1 w2, h]
    · intro u hu
      have hup := (Finset.mem_filter.mp hu).2
      refine ⟨rotInv u, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by rw [hcomp2]; exact hup.2⟩, hcomp2 u⟩
      have := hcnt (rotInv u); rw [hcomp2] at this; exact this.symm.trans hup.1
  have hsum2 : ∑ w ∈ allWords k m,
      ∑ r : Fin L, (if isGoodWord (rot r w) then (1 : ℕ) else 0) = L * (goodWords k m).card := by
    rw [Finset.sum_comm]
    calc ∑ r : Fin L, ∑ w ∈ allWords k m, (if isGoodWord (rot r w) then (1 : ℕ) else 0)
        = ∑ r : Fin L, (allWords k m |>.filter fun w => isGoodWord (rot r w)).card :=
          Finset.sum_congr rfl fun r _ => (Finset.card_filter _ _).symm
      _ = ∑ _ : Fin L, (goodWords k m).card := Finset.sum_congr rfl fun r _ => hrot_bij r
      _ = L * (goodWords k m).card := by simp
  rw [← hsum2, hsum1, card_allWords]

private def isGoodList (l : List Bool) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ l.length → 0 < ((l.take j).map stepVal).sum

private lemma goodWordEquivList (k m : ℕ) (w : Fin (3 * m + k) → Bool) :
    w ∈ goodWords k m ↔ (List.ofFn w).count true = m ∧ isGoodList (List.ofFn w) := by
  have hcnt : (List.ofFn w).count true = (Finset.univ.filter fun i => w i = true).card := by
    rw [List.count_eq_length_filter]
    have hlen : ∀ (r : ℕ) (f : Fin r → Bool),
        ((List.ofFn f).filter (fun b => b)).length =
          (Finset.univ.filter fun i : Fin r => f i = true).card := by
      intro r; induction r with
      | zero => intro f; simp
      | succ r ih =>
        intro f; rw [List.ofFn_succ, List.filter_cons]
        have hsplit : (Finset.univ.filter fun i : Fin (r + 1) => f i = true).card =
            (if f 0 = true then 1 else 0) + (Finset.univ.filter fun i : Fin r => f i.succ = true).card := by
          have : Finset.univ.filter (fun i : Fin (r + 1) => f i = true) =
              (if f 0 = true then {0} else ∅) ∪
              (Finset.univ.filter fun i : Fin r => f i.succ = true).map ⟨Fin.succ, Fin.succ_injective r⟩ := by
            ext i; refine Fin.cases ?_ ?_ i
            · by_cases h0 : f 0 = true <;> simp [h0]
            · intro j; by_cases h0 : f 0 = true <;> simp [h0, Fin.succ_ne_zero]
          rw [this, Finset.card_union_of_disjoint]
          · rw [Finset.card_map]; by_cases h0 : f 0 = true <;> simp [h0]
          · by_cases h0 : f 0 = true
            · simp [h0, Fin.succ_ne_zero]
            · simp [h0]
        rw [hsplit]; by_cases h0 : f 0 = true <;> simp [h0, ih, add_comm]
    have hbf : (fun x : Bool => x == true) = (fun x => x) := by funext x; cases x <;> rfl
    rw [hbf]; exact hlen _ w
  have hpref : ∀ j : ℕ, j ≤ 3 * m + k →
      (((List.ofFn w).take j).map stepVal).sum =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (3 * m + k) => i.val < j), stepVal (w i) := by
    intro j hj
    have htake : (List.ofFn w).take j = List.ofFn (fun i : Fin j => w ⟨i.val, by omega⟩) :=
      List.ext_getElem (by simp; omega) (fun t _ _ => by simp)
    rw [htake, List.map_ofFn, List.sum_ofFn]
    exact Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩)
      (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun i hi => ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, by ext; rfl⟩)
      (fun _ _ => rfl)
  unfold goodWords
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, hcnt, isGoodWord, isGoodList, List.length_ofFn]
  exact ⟨fun h => ⟨h.1, fun j h1 h2 => by rw [hpref j h2]; exact h.2 j h1 h2⟩,
    fun h => ⟨h.1, fun j h1 h2 => by rw [← hpref j h2]; exact h.2 j h1 h2⟩⟩

private lemma goodList_split {k m : ℕ} (hk : 1 ≤ k) (w : Fin (3 * m + k) → Bool)
    (hw : w ∈ goodWords k m) :
    ∃ (m1 m2 : ℕ) (_ : m1 + m2 = m)
      (w1 : Fin (3 * m1 + 1) → Bool) (w2 : Fin (3 * m2 + (k - 1)) → Bool),
      w1 ∈ goodWords 1 m1 ∧ w2 ∈ goodWords (k - 1) m2 ∧
      List.ofFn w = List.ofFn w1 ++ List.ofFn w2 := by
  rcases (goodWordEquivList k m w).mp hw with ⟨hcnt, hgl⟩
  set l := List.ofFn w
  have hlen : l.length = 3 * m + k := List.length_ofFn
  have hsum_all : (l.map stepVal).sum = k := by
    have := list_sum_stepVal l; rw [hlen, hcnt] at this; omega
  let Pset := (Finset.range (l.length + 1)).filter fun j => ((l.take j).map stepVal).sum ≤ 1
  have hPne : Pset.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp⟩⟩
  let p := Pset.max' hPne
  have hpP := Finset.max'_mem Pset hPne
  have hple : p ≤ l.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hpP).1)
  have hp_sum_le : ((l.take p).map stepVal).sum ≤ 1 := (Finset.mem_filter.mp hpP).2
  have hp_gt : ∀ j : ℕ, p < j → j ≤ l.length → 2 ≤ ((l.take j).map stepVal).sum := by
    intro j hj1 hj2; by_contra hle; push Not at hle
    have := Finset.le_max' Pset j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩); omega
  have hp_pos : 1 ≤ p := by
    by_contra h0; have : p = 0 := by omega
    have h1 := hp_gt 1 (by omega) (by omega)
    have hstep : ((l.take 1).map stepVal).sum ≤ 1 := by
      have ht : l.take 1 = [l[0]'(by omega)] := by
        have hlen1 : 0 < l.length := by omega
        have := List.take_succ_eq_append_getElem (l := l) (i := 0) hlen1
        simpa using this
      rw [ht]; simp [stepVal]; split_ifs <;> omega
    omega
  have hp_sum : ((l.take p).map stepVal).sum = 1 := by
    by_cases heq : p = l.length
    · rw [heq, List.take_length, hsum_all] at hp_sum_le ⊢; omega
    · have h1 := hp_gt (p + 1) (Nat.lt_succ_self p) (by omega)
      have htake_s : l.take (p + 1) = l.take p ++ [l[p]'(by omega)] := List.take_succ_eq_append_getElem (by omega)
      rw [htake_s, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at h1
      have hst : stepVal (l[p]'(by omega)) ≤ 1 := by unfold stepVal; split_ifs <;> omega
      omega
  let l1 := l.take p
  let l2 := l.drop p
  have hl_eq : l = l1 ++ l2 := (List.take_append_drop p l).symm
  have h1_cnt : l1.count true + l2.count true = m := by rw [← List.count_append, ← hl_eq, hcnt]
  let m1 := l1.count true
  let m2 := l2.count true
  have hl1_len : l1.length = 3 * m1 + 1 := by
    have := list_sum_stepVal l1; rw [hp_sum] at this; dsimp [m1]; omega
  have hl2_len : l2.length = 3 * m2 + (k - 1) := by
    have : l1.length + l2.length = l.length := by rw [← List.length_append, ← hl_eq]
    omega
  let w1 : Fin (3 * m1 + 1) → Bool := fun i => l1[i.val]'(by omega)
  let w2 : Fin (3 * m2 + (k - 1)) → Bool := fun i => l2[i.val]'(by omega)
  have hw1_eq : List.ofFn w1 = l1 := List.ext_getElem (by rw [List.length_ofFn, hl1_len]) (fun t _ _ => by rw [List.getElem_ofFn])
  have hw2_eq : List.ofFn w2 = l2 := List.ext_getElem (by rw [List.length_ofFn, hl2_len]) (fun t _ _ => by rw [List.getElem_ofFn])
  have hgl1 : isGoodList l1 := fun j h1 h2 => by
    have htak : l1.take j = l.take j := by
      simp only [l1, List.take_take]
      congr 1; dsimp only [l1] at h2; simp only [List.length_take] at h2; omega
    rw [htak]; exact hgl j h1 (by simp [l1] at h2; omega)
  have hgl2 : isGoodList l2 := fun j h1 h2 => by
    have hlen1 : l1.length = p := by simp [l1, hple]
    have htak : l.take (p + j) = l1 ++ l2.take j := by
      conv_lhs => rw [hl_eq]
      rw [List.take_append, List.take_of_length_le (by omega), hlen1, show p + j - p = j by omega]
    have h2' := hp_gt (p + j) (by omega) (by rw [List.length_drop] at h2; omega)
    rw [htak, List.map_append, List.sum_append, hp_sum] at h2'; omega
  refine ⟨m1, m2, h1_cnt, w1, w2,
    (goodWordEquivList 1 m1 w1).mpr (by rw [hw1_eq]; exact ⟨rfl, hgl1⟩),
    (goodWordEquivList (k - 1) m2 w2).mpr (by rw [hw2_eq]; exact ⟨rfl, hgl2⟩),
    by rw [hw1_eq, hw2_eq, ← hl_eq]⟩

private lemma goodWord_concat {k1 k2 m1 m2 : ℕ}
    (w1 : Fin (3 * m1 + k1) → Bool) (w2 : Fin (3 * m2 + k2) → Bool)
    (h1 : w1 ∈ goodWords k1 m1) (h2 : w2 ∈ goodWords k2 m2) :
    ∃ w ∈ goodWords (k1 + k2) (m1 + m2), List.ofFn w = List.ofFn w1 ++ List.ofFn w2 := by
  rcases (goodWordEquivList k1 m1 w1).mp h1 with ⟨hc1, hg1⟩
  rcases (goodWordEquivList k2 m2 w2).mp h2 with ⟨hc2, hg2⟩
  let l := List.ofFn w1 ++ List.ofFn w2
  have hlen : l.length = 3 * (m1 + m2) + (k1 + k2) := by simp [l]; omega
  let w : Fin (3 * (m1 + m2) + (k1 + k2)) → Bool := fun i => l[i.val]'(by omega)
  have hweq : List.ofFn w = l := List.ext_getElem (by simp [hlen]) (fun t _ _ => by simp [w])
  have hs1 : ((List.ofFn w1).map stepVal).sum = k1 := by
    have := list_sum_stepVal (List.ofFn w1); rw [List.length_ofFn, hc1] at this; omega
  refine ⟨w, (goodWordEquivList (k1 + k2) (m1 + m2) w).mpr ?_, hweq⟩
  rw [hweq]
  refine ⟨by rw [List.count_append, hc1, hc2], fun j hj1 hj2 => ?_⟩
  by_cases hj : j ≤ (List.ofFn w1).length
  · rw [List.take_append_of_le_length hj]; exact hg1 j hj1 hj
  · have hpos := hg2 (j - (List.ofFn w1).length) (by omega) (by rw [List.length_append] at hj2; omega)
    rw [List.take_append, List.take_of_length_le (by omega), List.map_append, List.sum_append, hs1]; omega

private lemma goodWord_card_add (k m : ℕ) (hk : 1 ≤ k) :
    (goodWords k m).card = ∑ j ∈ Finset.range (m + 1),
      (goodWords 1 j).card * (goodWords (k - 1) (m - j)).card := by
  let T := (Finset.range (m + 1)).sigma fun j => (goodWords 1 j).product (goodWords (k - 1) (m - j))
  have hTcard : T.card = ∑ j ∈ Finset.range (m + 1),
      (goodWords 1 j).card * (goodWords (k - 1) (m - j)).card := by
    rw [Finset.card_sigma]; exact Finset.sum_congr rfl fun j _ => Finset.card_product _ _
  rw [← hTcard]
  have huniq : ∀ {j1 j2 : ℕ} (w1 : Fin (3 * j1 + 1) → Bool) (w2 : Fin (3 * (m - j1) + (k - 1)) → Bool)
      (u1 : Fin (3 * j2 + 1) → Bool) (u2 : Fin (3 * (m - j2) + (k - 1)) → Bool),
      w1 ∈ goodWords 1 j1 → w2 ∈ goodWords (k - 1) (m - j1) →
      u1 ∈ goodWords 1 j2 → u2 ∈ goodWords (k - 1) (m - j2) →
      List.ofFn w1 ++ List.ofFn w2 = List.ofFn u1 ++ List.ofFn u2 → j1 = j2 := by
    intro j1 j2 w1 w2 u1 u2 hw1 hw2 hu1 hu2 heq
    by_contra hne
    have hlt_case : ∀ {a b : ℕ} (x1 : Fin (3 * a + 1) → Bool) (x2 : Fin (3 * (m - a) + (k - 1)) → Bool)
        (y1 : Fin (3 * b + 1) → Bool) (y2 : Fin (3 * (m - b) + (k - 1)) → Bool),
        a < b → x1 ∈ goodWords 1 a → x2 ∈ goodWords (k - 1) (m - a) →
        y1 ∈ goodWords 1 b → y2 ∈ goodWords (k - 1) (m - b) →
        List.ofFn x1 ++ List.ofFn x2 = List.ofFn y1 ++ List.ofFn y2 → False := by
      intro a b x1 x2 y1 y2 hab hx1 hx2 hy1 _ heq'
      have hlen1 : (List.ofFn x1).length < (List.ofFn y1).length := by simp; omega
      have htak : List.ofFn y1 = List.ofFn x1 ++ (List.ofFn x2).take ((List.ofFn y1).length - (List.ofFn x1).length) := by
        have := congrArg (List.take (List.ofFn y1).length) heq'
        rw [List.take_append, List.take_of_length_le hlen1.le, List.take_left] at this
        exact this.symm
      have hx1s : ((List.ofFn x1).map stepVal).sum = 1 := by
        have := list_sum_stepVal (List.ofFn x1); rw [List.length_ofFn, ((goodWordEquivList 1 a x1).mp hx1).1] at this; omega
      have hy1s : ((List.ofFn y1).map stepVal).sum = 1 := by
        have := list_sum_stepVal (List.ofFn y1); rw [List.length_ofFn, ((goodWordEquivList 1 b y1).mp hy1).1] at this; omega
      have hpos := ((goodWordEquivList (k - 1) (m - a) x2).mp hx2).2
        ((List.ofFn y1).length - (List.ofFn x1).length) (by omega)
        (by
          have h1 := congrArg List.length heq'
          simp only [List.length_append, List.length_ofFn] at h1
          simp only [List.length_ofFn]; omega)
      rw [htak, List.map_append, List.sum_append, hx1s] at hy1s; omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt_case w1 w2 u1 u2 hlt hw1 hw2 hu1 hu2 heq
    · exact hlt_case u1 u2 w1 w2 hgt hu1 hu2 hw1 hw2 heq.symm
  refine (Finset.card_bij (t := goodWords k m)
    (fun (s : Σ j : ℕ, (Fin (3 * j + 1) → Bool) × (Fin (3 * (m - j) + (k - 1)) → Bool)) hs =>
      let hj : s.1 < m + 1 := Finset.mem_range.mp (Finset.mem_sigma.mp hs).1
      fun i : Fin (3 * m + k) => (List.ofFn s.2.1 ++ List.ofFn s.2.2)[i.val]'(by simp; omega))
    ?_ ?_ ?_).symm
  · intro s hs
    rcases Finset.mem_sigma.mp hs with ⟨hj, hp⟩
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    have hj' : s.1 ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases goodWord_concat s.2.1 s.2.2 h1 h2 with ⟨w, hw, hweq⟩
    have hl : List.ofFn (fun i : Fin (3 * m + k) =>
        (List.ofFn s.2.1 ++ List.ofFn s.2.2)[i.val]'(by simp; omega)) = List.ofFn w := by
      refine List.ext_getElem (by simp; omega) fun t ht1 _ => ?_
      simp [hweq]
    rw [goodWordEquivList, hl]
    have hhw := (goodWordEquivList (1 + (k - 1)) (s.1 + (m - s.1)) w).mp hw
    exact ⟨hhw.1.trans (by omega), hhw.2⟩
  · intro s1 hs1 s2 hs2 heq
    rcases Finset.mem_sigma.mp hs1 with ⟨hj1, hp1⟩
    rcases Finset.mem_product.mp hp1 with ⟨h11, h12⟩
    rcases Finset.mem_sigma.mp hs2 with ⟨hj2, hp2⟩
    rcases Finset.mem_product.mp hp2 with ⟨h21, h22⟩
    have hj1' : s1.1 ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj1)
    have hj2' : s2.1 ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj2)
    have hleq : List.ofFn s1.2.1 ++ List.ofFn s1.2.2 = List.ofFn s2.2.1 ++ List.ofFn s2.2.2 :=
      List.ext_getElem (by simp; omega) fun t ht1 _ => congrFun heq ⟨t, by simp at ht1; omega⟩
    have hjeq : s1.1 = s2.1 := huniq s1.2.1 s1.2.2 s2.2.1 s2.2.2 h11 h12 h21 h22 hleq
    cases s1 with | mk j1 p1 =>
    cases s2 with | mk j2 p2 =>
    dsimp only at hjeq hleq; subst hjeq; congr 1
    have h1eq : List.ofFn p1.1 = List.ofFn p2.1 := by simpa using congrArg (List.take (3 * j1 + 1)) hleq
    have h2eq : List.ofFn p1.2 = List.ofFn p2.2 := by simpa using congrArg (List.drop (3 * j1 + 1)) hleq
    apply Prod.ext
    · funext i
      have hget := congrArg (fun l : List Bool => l[i.val]?) h1eq
      rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.2),
        List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.2),
        List.getElem_ofFn, List.getElem_ofFn] at hget
      exact Option.some.inj hget
    · funext i
      have hget := congrArg (fun l : List Bool => l[i.val]?) h2eq
      rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.2),
        List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.2),
        List.getElem_ofFn, List.getElem_ofFn] at hget
      exact Option.some.inj hget
  · intro w hw
    rcases goodList_split hk w hw with ⟨m1, m2, hm, w1, w2, hw1, hw2, hweq⟩
    have hm2 : m2 = m - m1 := by omega
    subst hm2
    refine ⟨⟨m1, (w1, w2)⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (show m1 < m + 1 by omega),
      Finset.mem_product.mpr ⟨hw1, hw2⟩⟩, ?_⟩
    funext i
    have hlen : (List.ofFn w1 ++ List.ofFn w2).length = 3 * m + k := by rw [← hweq, List.length_ofFn]
    have : (List.ofFn w1 ++ List.ofFn w2)[i.val]'(by omega) = (List.ofFn w)[i.val]'(by rw [List.length_ofFn]; exact i.2) := by
      simp [hweq]
    simpa using this

private lemma goodWord_1_zero : (goodWords 1 0).card = 1 := by
  have := raney_formula 1 0 (by omega); norm_num at this; exact this

private lemma goodWord_1_succ (m : ℕ) : (goodWords 1 (m + 1)).card = (goodWords 3 m).card := by
  have hlast_eq : ∀ w ∈ goodWords 1 (m + 1), w ⟨3 * m + 3, by omega⟩ = true := by
    intro w hw
    rcases (goodWordEquivList 1 (m + 1) w).mp hw with ⟨hcnt, hgl⟩
    by_contra hf; have hf' : w ⟨3 * m + 3, by omega⟩ = false := Bool.eq_false_iff.mpr hf
    have hfull : ((List.ofFn w).map stepVal).sum = 1 := by
      have := list_sum_stepVal (List.ofFn w); rw [List.length_ofFn, hcnt] at this; omega
    have hlenw : (List.ofFn w).length = 3 * m + 4 := by rw [List.length_ofFn]; omega
    have htake_s : List.ofFn w = (List.ofFn w).take (3 * m + 3) ++ [false] := by
      have h := List.take_succ_eq_append_getElem (l := List.ofFn w) (i := 3 * m + 3) (by omega)
      rw [show 3 * m + 3 + 1 = 3 * m + 4 by omega, List.take_of_length_le hlenw.le] at h
      have hge : (List.ofFn w)[3 * m + 3]'(by omega) = false := by rw [List.getElem_ofFn]; exact hf'
      rwa [hge] at h
    rw [htake_s, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at hfull
    have hpos := hgl (3 * m + 3) (by omega) (by omega)
    dsimp [stepVal] at hfull; omega
  refine Finset.card_bij (fun w _ => fun i : Fin (3 * m + 3) => w ⟨i.val, by omega⟩) ?_ ?_ ?_
  · intro w hw
    rcases (goodWordEquivList 1 (m + 1) w).mp hw with ⟨hcnt, hgl⟩
    let w' : Fin (3 * m + 3) → Bool := fun i => w ⟨i.val, by omega⟩
    have hl : List.ofFn w = List.ofFn w' ++ [true] := by
      refine List.ext_getElem (by rw [List.length_ofFn, List.length_append, List.length_ofFn, List.length_singleton]; omega) ?_
      intro t ht1 ht2
      rw [List.getElem_ofFn]
      by_cases ht : t < 3 * m + 3
      · rw [List.getElem_append_left (by rw [List.length_ofFn]; exact ht), List.getElem_ofFn]
      · have hteq : t = 3 * m + 3 := by rw [List.length_ofFn] at ht1; omega
        rw [List.getElem_append_right (by rw [List.length_ofFn]; omega)]
        simp only [List.length_ofFn, hteq, Nat.sub_self, List.getElem_singleton]
        exact hlast_eq w hw
    rw [goodWordEquivList]
    refine ⟨?_, ?_⟩
    · rw [hl, List.count_append, List.count_singleton_self] at hcnt
      change (List.ofFn w').count true = m; omega
    · intro j h1 h2
      have hlenu : (List.ofFn w').length = 3 * m + 3 := List.length_ofFn
      have hlenw : (List.ofFn w).length = 3 * m + 4 := by rw [List.length_ofFn]; omega
      have := hgl j h1 (by rw [hlenw]; rw [hlenu] at h2; omega)
      rwa [hl, List.take_append_of_le_length (by omega)] at this
  · intro w1 h1 w2 h2 heq; funext i
    by_cases hi : i.val < 3 * m + 3
    · exact congrFun heq ⟨i.val, hi⟩
    · have : i = ⟨3 * m + 3, by omega⟩ := Fin.ext (by have := i.2; change i.val = 3 * m + 3; omega)
      rw [this, hlast_eq w1 h1, hlast_eq w2 h2]
  · intro u hu
    rcases (goodWordEquivList 3 m u).mp hu with ⟨hcnt, hgl⟩
    let w : Fin (3 * (m + 1) + 1) → Bool := fun i =>
      if hi : i.val < 3 * m + 3 then u ⟨i.val, hi⟩ else true
    have hl : List.ofFn w = List.ofFn u ++ [true] := by
      refine List.ext_getElem (by rw [List.length_ofFn, List.length_append, List.length_ofFn, List.length_singleton]; omega) ?_
      intro t ht1 ht2
      rw [List.getElem_ofFn]
      by_cases ht : t < 3 * m + 3
      · rw [List.getElem_append_left (by rw [List.length_ofFn]; exact ht), List.getElem_ofFn]
        dsimp [w]; exact dif_pos ht
      · have hteq : t = 3 * m + 3 := by rw [List.length_ofFn] at ht1; omega
        rw [List.getElem_append_right (by rw [List.length_ofFn]; omega)]
        simp only [List.length_ofFn, hteq, Nat.sub_self, List.getElem_singleton]
        dsimp [w]; exact dif_neg (Nat.lt_irrefl _)
    refine ⟨w, (goodWordEquivList 1 (m + 1) w).mpr ⟨by rw [hl, List.count_append, List.count_singleton_self, hcnt], ?_⟩,
      by funext i; dsimp [w]; exact dif_pos i.2⟩
    intro j h1 h2
    have hlenu : (List.ofFn u).length = 3 * m + 3 := List.length_ofFn
    by_cases hj : j ≤ 3 * m + 3
    · rw [hl, List.take_append_of_le_length (by omega)]; exact hgl j h1 (by omega)
    · have hj4 : j = 3 * m + 4 := by rw [List.length_ofFn] at h2; omega
      have hlenw : (List.ofFn w).length = 3 * m + 4 := by rw [List.length_ofFn]; omega
      rw [hj4, List.take_of_length_le hlenw.le, hl, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton]
      have hsu := list_sum_stepVal (List.ofFn u); rw [hlenu, hcnt] at hsu
      dsimp [stepVal]; omega

private lemma count132_closed_all :
    ∀ m : ℕ, count132 (2 * m) = (goodWords 1 m).card ∧
      count132 (2 * m + 1) = (goodWords 2 m).card := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    have hE_eq : count132 (2 * m) = (goodWords 1 m).card := by
      cases m with
      | zero => rw [count132_eq_count132S0, goodWord_1_zero]; unfold count132S; decide
      | succ m =>
        rw [count132_eq_count132S0, show 2 * (m + 1) = (2 * m + 1) + 1 by omega, count132S_succ]
        have hG1 : (goodWords 1 (m + 1)).card =
            ∑ j ∈ Finset.range (m + 1), (goodWords 2 j).card * (goodWords 1 (m - j)).card := by
          rw [goodWord_1_succ, goodWord_card_add 3 m (by omega)]
          refine Finset.sum_bij (fun a _ => m - a)
            (fun a ha => Finset.mem_range.mpr (by have := Finset.mem_range.mp ha; omega))
            (fun a ha b hb h => by have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega)
            (fun j hj => ⟨m - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
              by have := Finset.mem_range.mp hj; omega⟩)
            (fun a ha => by have := Finset.mem_range.mp ha; rw [show m - (m - a) = a by omega, mul_comm])
        rw [hG1]
        have hfilt : ∑ k : Fin (2 * m + 2),
            (if (2 * m + 1) % 2 = (k.val + 0) % 2 then
              count132S k.val (2 * m + 1 - k.val + 0) * count132S (2 * m + 1 - k.val) (k.val + 1 + 0)
            else 0) =
            ∑ j ∈ Finset.range (m + 1),
              count132S (2 * j + 1) (2 * (m - j)) * count132S (2 * (m - j)) (2 * j + 2) := by
          rw [show (∑ k : Fin (2 * m + 2),
              if (2 * m + 1) % 2 = (k.val + 0) % 2 then
                count132S k.val (2 * m + 1 - k.val + 0) * count132S (2 * m + 1 - k.val) (k.val + 1 + 0)
              else 0) =
              ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m + 2) => k.val % 2 = 1),
                count132S k.val (2 * m + 1 - k.val + 0) * count132S (2 * m + 1 - k.val) (k.val + 1 + 0) from by
            rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun k _ => by
              by_cases hk : k.val % 2 = 1
              · rw [if_pos (by omega), if_pos hk]
              · rw [if_neg (by omega), if_neg hk]]
          refine Finset.sum_bij (fun k _ => k.val / 2)
            (fun k _ => Finset.mem_range.mpr (by omega))
            (fun a ha b hb h => Fin.ext (by
              have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega))
            (fun j hj => ⟨⟨2 * j + 1, by have := Finset.mem_range.mp hj; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change (2 * j + 1) % 2 = 1; omega⟩, by change (2 * j + 1) / 2 = j; omega⟩)
            (fun k hk => by
              have hk' := (Finset.mem_filter.mp hk).2
              have hdiv : (2 * (k.val / 2) + 1) / 2 = k.val / 2 := by omega
              rw [show k.val = 2 * (k.val / 2) + 1 by omega,
                show 2 * m + 1 - (2 * (k.val / 2) + 1) = 2 * (m - k.val / 2) by omega]
              simp only [add_zero, show 2 * (k.val / 2) + 1 + 1 = 2 * (k.val / 2) + 2 by omega, hdiv])
        rw [hfilt]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [count132S_mod2 (2 * j + 1) (2 * (m - j)) 0 (by omega),
          count132S_mod2 (2 * (m - j)) (2 * j + 2) 0 (by omega),
          ← count132_eq_count132S0, ← count132_eq_count132S0,
          (ih j (by omega)).2, (ih (m - j) (by omega)).1]
    have hO_eq : count132 (2 * m + 1) = (goodWords 2 m).card := by
      rw [count132_eq_count132S0, count132S_succ, goodWord_card_add 2 m (by omega)]
      have hfilt : ∑ k : Fin (2 * m + 1),
          (if (2 * m) % 2 = (k.val + 0) % 2 then
            count132S k.val (2 * m - k.val + 0) * count132S (2 * m - k.val) (k.val + 1 + 0)
          else 0) =
          ∑ j ∈ Finset.range (m + 1),
            count132S (2 * j) (2 * (m - j)) * count132S (2 * (m - j)) (2 * j + 1) := by
        rw [show (∑ k : Fin (2 * m + 1),
            if (2 * m) % 2 = (k.val + 0) % 2 then
              count132S k.val (2 * m - k.val + 0) * count132S (2 * m - k.val) (k.val + 1 + 0)
            else 0) =
            ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m + 1) => k.val % 2 = 0),
              count132S k.val (2 * m - k.val + 0) * count132S (2 * m - k.val) (k.val + 1 + 0) from by
          rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun k _ => by
            by_cases hk : k.val % 2 = 0
            · rw [if_pos (by omega), if_pos hk]
            · rw [if_neg (by omega), if_neg hk]]
        refine Finset.sum_bij (fun k _ => k.val / 2)
          (fun k _ => Finset.mem_range.mpr (by omega))
          (fun a ha b hb h => Fin.ext (by
            have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega))
          (fun j hj => ⟨⟨2 * j, by have := Finset.mem_range.mp hj; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change (2 * j) % 2 = 0; omega⟩, by change (2 * j) / 2 = j; omega⟩)
          (fun k hk => by
            have hk' := (Finset.mem_filter.mp hk).2
            have hdiv : (2 * (k.val / 2)) / 2 = k.val / 2 := by omega
            rw [show k.val = 2 * (k.val / 2) by omega,
              show 2 * m - 2 * (k.val / 2) = 2 * (m - k.val / 2) by omega]
            simp only [add_zero, hdiv])
      rw [hfilt]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hEj : count132 (2 * j) = (goodWords 1 j).card :=
        if hjm : j = m then hjm ▸ hE_eq else (ih j (by omega)).1
      have hEmj : count132 (2 * (m - j)) = (goodWords 1 (m - j)).card :=
        if hj0 : j = 0 then by rw [hj0, Nat.sub_zero]; exact hE_eq else (ih (m - j) (by omega)).1
      rw [count132S_mod2 (2 * j) (2 * (m - j)) 0 (by omega),
        count132S_mod2 (2 * (m - j)) (2 * j + 1) 1 (by omega),
        count132S_even_flip (m - j),
        ← count132_eq_count132S0, ← count132_eq_count132S0, hEj, hEmj]
    exact ⟨hE_eq, hO_eq⟩

end MO424040C2

theorem OMA.solution : type_of% @OMA.S_mo_424040_c2.main := by
  refine ⟨MO424040C2.count321_eq_queueCount, ?_, MO424040C2.count123_odd, ?_, ?_, ?_, ?_⟩
  · intro n hn
    rw [MO424040C2.count321_eq_queueCount]
    have h : n ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ) := by
      rw [Finset.mem_Icc] at hn; simp; omega
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · exact ⟨by decide, by rw [MO424040C2.count321_eq_queueCount]; decide⟩
  · intro n
    refine ⟨MO424040C2.count213_eq_count132 n, ?_, ?_⟩
    · rw [MO424040C2.count231_eq_count231S0, MO424040C2.count231S_eq_count132S, ← MO424040C2.count132_eq_count132S0]
    · rw [MO424040C2.count312_eq_count231, MO424040C2.count231_eq_count231S0, MO424040C2.count231S_eq_count132S, ← MO424040C2.count132_eq_count132S0]
  · intro m
    have hE := (MO424040C2.count132_closed_all m).1
    have hR := MO424040C2.raney_formula 1 m one_pos
    rw [← hE] at hR
    have hch : (3 * m + 1) * (3 * m).choose m = (2 * m + 1) * (3 * m + 1).choose m := by
      have h3 := Nat.add_one_mul_choose_eq (3 * m) m
      have h4 := Nat.choose_succ_right_eq (3 * m + 1) m
      rw [show 3 * m + 1 - m = 2 * m + 1 by omega] at h4
      linarith
    have hmul : (3 * m + 1) * ((2 * m + 1) * OMA.S_mo_424040_c2.count132 (2 * m)) =
        (3 * m + 1) * (3 * m).choose m := by
      calc (3 * m + 1) * ((2 * m + 1) * OMA.S_mo_424040_c2.count132 (2 * m))
          = (2 * m + 1) * ((3 * m + 1) * OMA.S_mo_424040_c2.count132 (2 * m)) := by ring
        _ = (2 * m + 1) * (3 * m + 1).choose m := by rw [hR, one_mul]
        _ = (3 * m + 1) * (3 * m).choose m := hch.symm
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
  · intro m
    have hO := (MO424040C2.count132_closed_all m).2
    have hR := MO424040C2.raney_formula 2 m (by omega)
    rw [← hO] at hR
    have hch : (3 * m + 2) * (3 * m + 1).choose m = 2 * (m + 1) * (3 * m + 2).choose m := by
      have h3 := Nat.add_one_mul_choose_eq (3 * m + 1) m
      have h4 := Nat.choose_succ_right_eq (3 * m + 2) m
      rw [show 3 * m + 2 - m = 2 * (m + 1) by omega] at h4
      linarith
    have hmul : (3 * m + 2) * ((m + 1) * OMA.S_mo_424040_c2.count132 (2 * m + 1)) =
        (3 * m + 2) * (3 * m + 1).choose m := by
      calc (3 * m + 2) * ((m + 1) * OMA.S_mo_424040_c2.count132 (2 * m + 1))
          = (m + 1) * ((3 * m + 2) * OMA.S_mo_424040_c2.count132 (2 * m + 1)) := by ring
        _ = (m + 1) * (2 * (3 * m + 2).choose m) := by rw [hR]
        _ = 2 * (m + 1) * (3 * m + 2).choose m := by ring
        _ = (3 * m + 2) * (3 * m + 1).choose m := hch.symm
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
