import OMAStatements.S_oeis_a381464_c2

-- Reduction oeis-a381464-c2.R2 of A381464: Lexicographically earliest positive integer sequence satisfying a(n) = a(a(n))/n.
-- Credit: @TheWaler
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a381464_c2_R2

open OMA.S_oeis_a381464_c2

-- A free pair (a,b) starts the chain a,b,ab,ab²,... .
-- The two hypotheses concern *only* unequal positive product depths.
-- In H1 the later pair has formed one product, in H2 at least two.
def H1 : Prop :=
  let T : ℕ × ℕ → ℕ × ℕ := fun p => (p.2, p.1 * p.2)
  ∀ u v x y : ℕ, u + 2 < v → v < x + 2 → x + 2 < y →
    v < 2 * (u + 2) → y < 2 * (x + 2) →
    (T^[v - (u + 2) - 1] (2,3)).2 ≤ v →
    (T^[y - (x + 2) - 1] (2,3)).2 ≤ y →
    st u (u + 2) = 0 → v = fill (st u) (u + 2) (u + 2) →
    st x (x + 2) = 0 → y = fill (st x) (x + 2) (x + 2) →
    ∀ r : ℕ, (T^[r + 2] (u + 2, v)).2 ≠ (x + 2) * y

def H2 : Prop :=
  let T : ℕ × ℕ → ℕ × ℕ := fun p => (p.2, p.1 * p.2)
  ∀ u v x y : ℕ, u + 2 < v → v < x + 2 → x + 2 < y →
    v < 2 * (u + 2) → y < 2 * (x + 2) →
    (T^[v - (u + 2) - 1] (2,3)).2 ≤ v →
    (T^[y - (x + 2) - 1] (2,3)).2 ≤ y →
    st u (u + 2) = 0 → v = fill (st u) (u + 2) (u + 2) →
    st x (x + 2) = 0 → y = fill (st x) (x + 2) (x + 2) →
    ∀ r s : ℕ, s < r → (T^[r + 2] (u + 2, v)).2 ≠ (T^[s + 2] (x + 2, y)).2

lemma fill_other {k j : ℕ} (v : ℕ → ℕ) (hj : j ≠ k) : fill v k j = v j := by
  unfold fill
  split
  · exact Function.update_of_ne hj _ _
  · rfl

-- Only one new future position is claimed per iteration, even in a run
-- that overwrites an old entry.
lemma support_bound (n : ℕ) :
    ∃ s : Finset ℕ, s.card ≤ n ∧ ∀ j : ℕ, n + 2 ≤ j → st n j ≠ 0 → j ∈ s := by
  induction n with
  | zero =>
    refine ⟨∅, by simp, ?_⟩
    intro j hj h
    exact (h (by simp only [st, if_neg (show j ≠ 1 by omega)])).elim
  | succ n ih =>
    obtain ⟨s, hs, hm⟩ := ih
    let w := fill (st n) (n + 2) (n + 2)
    refine ⟨insert w s, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hs), ?_⟩
    intro j hj h
    by_cases hne : j = w
    · exact Finset.mem_insert.mpr (.inl hne)
    rw [st, step, Function.update_of_ne hne, fill_other _ (by omega)] at h
    exact Finset.mem_insert.mpr (.inr (hm j (by omega) h))

lemma vacant (n : ℕ) : ∃ t : ℕ, 1 ≤ t ∧ t ≤ n + 1 ∧ st n (n + 2 + t) = 0 := by
  obtain ⟨s, hs, hm⟩ := support_bound n
  by_contra h
  have hc : (Finset.range (n + 1)).card ≤ s.card := by
    apply Finset.card_le_card_of_injOn (fun i => n + 2 + (i + 1))
    · intro i hi
      have hii := Finset.mem_range.mp hi
      exact hm (n + 2 + (i + 1)) (by omega) (fun e => h ⟨i + 1, by omega, by omega, e⟩)
    · intro i _ j _ e
      exact Nat.succ.inj (Nat.add_left_cancel e)
  rw [Finset.card_range] at hc
  omega

lemma free_spec {n : ℕ} (h : st n (n + 2) = 0) :
    let w := fill (st n) (n + 2) (n + 2)
    n + 2 < w ∧ w < 2 * (n + 2) ∧ fill (st n) (n + 2) w = 0 ∧
    ∀ j, n + 2 < j → st n j = 0 → w ≤ j := by
  let S := {t : ℕ | 1 ≤ t ∧ st n (n + 2 + t) = 0}
  obtain ⟨t, hp, hb, he⟩ := vacant n
  have ht : t ∈ S := ⟨hp, he⟩
  have hm : 1 ≤ sInf S ∧ st n (n + 2 + sInf S) = 0 := Nat.sInf_mem ⟨t, ht⟩
  have hle := Nat.sInf_le ht
  have hw : fill (st n) (n + 2) (n + 2) = n + 2 + sInf S := by
    rw [fill, if_pos h, Function.update_self]
  dsimp only
  rw [hw]
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [fill_other _ (by omega)]
    exact hm.2
  · intro j hj hz
    have hjS : j - (n + 2) ∈ S := ⟨by omega, by rwa [Nat.add_sub_of_le (by omega : n+2 ≤ j)]⟩
    have := Nat.sInf_le hjS
    omega

lemma earlier_free {m n j : ℕ} (hm : m ≤ n) (hj : n + 2 ≤ j) (hz : st n j = 0) :
    st m j = 0 := by
  induction n, hm using Nat.le_induction with
  | base => exact hz
  | succ n _ ih =>
    apply ih (by omega)
    rw [st, step] at hz
    by_cases he : j = fill (st n) (n + 2) (n + 2)
    · rw [he, Function.update_self] at hz
      have hp : 0 < fill (st n) (n + 2) (n + 2) := by omega
      exact (Nat.ne_of_gt (Nat.mul_pos (by omega) hp) hz).elim
    · rw [Function.update_of_ne he, fill_other _ (by omega)] at hz
      exact hz

-- Every pending entry is an adjacent pair in the orbit of a free choice.
lemma origins (T : ℕ × ℕ → ℕ × ℕ) (hT : ∀ p, T p = (p.2, p.1 * p.2))
    (n i : ℕ) (hi : n + 2 ≤ i) (he : st n i ≠ 0) :
    ∃ u v r p : ℕ, u < n ∧ st u (u + 2) = 0 ∧ v = fill (st u) (u + 2) (u + 2) ∧
      T^[r] (u + 2, v) = (p, i) ∧ 2 ≤ p ∧ p < n + 2 ∧ st n i = p * i := by
  induction n generalizing i with
  | zero => exact (he (by simp only [st, if_neg (show i ≠ 1 by omega)])).elim
  | succ n ih =>
    rw [st, step] at he ⊢
    by_cases heq : i = fill (st n) (n + 2) (n + 2)
    · subst i
      rw [Function.update_self]
      by_cases hf : st n (n + 2) = 0
      · exact ⟨n, _, 0, n + 2, by omega, hf, rfl, rfl, by omega, by omega, rfl⟩
      · obtain ⟨u,v,r,p,hu,h0,hv,hr,_,_,hp⟩ := ih (n + 2) le_rfl hf
        refine ⟨u, v, r + 1, n + 2, by omega, h0, hv, ?_, by omega, by omega, rfl⟩
        rw [Function.iterate_succ_apply', hr, hT, fill, if_neg hf, hp]
    · rw [Function.update_of_ne heq, fill_other _ (by omega)] at he ⊢
      obtain ⟨u,v,r,p,hu,h0,hv,hr,hp,hpn,hpi⟩ := ih i (by omega) he
      exact ⟨u,v,r,p,by omega,h0,hv,hr,hp,by omega,hpi⟩

lemma grow (T : ℕ × ℕ → ℕ × ℕ) (hT : ∀ p, T p = (p.2, p.1 * p.2))
    (u v : ℕ) (hu : 2 ≤ u) (hv : u < v) :
    StrictMono (fun r : ℕ => (T^[r] (u,v)).2) := by
  have hb : ∀ r : ℕ, 2 ≤ (T^[r] (u,v)).1 ∧ 2 ≤ (T^[r] (u,v)).2 := by
    intro r
    induction r with
    | zero => exact ⟨hu, by change 2 ≤ v; omega⟩
    | succ r ih =>
      rw [Function.iterate_succ_apply', hT]
      exact ⟨ih.2, le_trans (by decide : 2 ≤ 2 * 2) (Nat.mul_le_mul ih.1 ih.2)⟩
  apply strictMono_nat_of_lt_succ
  intro r
  rw [Function.iterate_succ_apply', hT]
  have ha : 1 < (T^[r] (u,v)).1 := (hb r).1
  have hc : 0 < (T^[r] (u,v)).2 := by have := (hb r).2; omega
  simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right ha hc

lemma parallel (T : ℕ × ℕ → ℕ × ℕ) (hT : ∀ p, T p = (p.2, p.1 * p.2))
    (u v x y : ℕ) (hu : 2 ≤ u) (hv : u < v) (hx : u < x) (hy : v < y) (r : ℕ) :
    (T^[r] (u,v)).2 < (T^[r] (x,y)).2 := by
  have hb : 2 ≤ (T^[r] (u,v)).1 ∧ (T^[r] (u,v)).1 < (T^[r] (x,y)).1 ∧
      2 ≤ (T^[r] (u,v)).2 ∧ (T^[r] (u,v)).2 < (T^[r] (x,y)).2 := by
    induction r with
    | zero => exact ⟨hu, hx, le_trans hu hv.le, hy⟩
    | succ r ih =>
      obtain ⟨ha, hab, hc, hcd⟩ := ih
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' T r (x,y), hT, hT]
      exact ⟨hc, hcd, le_trans (by decide : 2 ≤ 2 * 2) (Nat.mul_le_mul ha hc),
        lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hab (by omega)) (Nat.mul_le_mul_left _ hcd.le)⟩
  exact hb.2.2.2

-- The second coordinate of the smallest chain starts 3, 6, 18, 108,
-- 1944, ... . The quadratic estimate bootstraps the gap argument below.
lemma baseline (T : ℕ × ℕ → ℕ × ℕ) (hT : ∀ p, T p = (p.2, p.1 * p.2)) (r : ℕ) :
    (r+1)*(r+2) ≤ (T^[r] (2,3)).2 := by
  have hb : ∀ i : ℕ, 2 ≤ (T^[i] (2,3)).1 ∧ 2 ≤ (T^[i] (2,3)).2 := by
    intro i
    induction i with
    | zero => exact ⟨le_rfl, by change 2 ≤ 3; decide⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply', hT]
      exact ⟨ih.2, le_trans (by decide : 2 ≤ 2 * 2) (Nat.mul_le_mul ih.1 ih.2)⟩
  induction r with
  | zero => change 2 ≤ 3; decide
  | succ r ih =>
    rw [Function.iterate_succ_apply', hT]
    cases r with
    | zero => change 6 ≤ 6; exact le_rfl
    | succ t =>
      apply le_trans _ (Nat.mul_le_mul (hb (t+1)).1 ih)
      rw [← Nat.mul_assoc, Nat.mul_comm (2 * _)]
      apply Nat.mul_le_mul_left
      omega

-- Two different seeds increase both coordinates at equal depth.
lemma separation (T : ℕ × ℕ → ℕ × ℕ) (hT : ∀ p, T p = (p.2, p.1 * p.2))
    {u v x y m : ℕ} (hu : 2 ≤ u) (hv : u < v) (hx : u < x) (hy : v < y)
    (r : ℕ) (hm : m*m ≤ (T^[r+1] (u,v)).2) :
    (T^[r+1] (u,v)).2 + m ≤ (T^[r+1] (x,y)).2 := by
  have hb : 2 ≤ (T^[r] (u,v)).1 ∧ (T^[r] (u,v)).1 < (T^[r] (u,v)).2 ∧
      (T^[r] (u,v)).1 < (T^[r] (x,y)).1 := by
    clear hm
    induction r with
    | zero => exact ⟨hu, hv, hx⟩
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' T t (x,y), hT, hT]
      exact ⟨le_trans ih.1 ih.2.1.le, by
        have h := Nat.mul_lt_mul_of_pos_right (show 1 < (T^[t] (u,v)).1 from ih.1)
          (show 0 < (T^[t] (u,v)).2 by omega)
        simpa only [Nat.one_mul] using h, parallel T hT u v x y hu hv hx hy t⟩
  have hq := parallel T hT u v x y hu hv hx hy r
  rw [Function.iterate_succ_apply', hT] at hm
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply' T r (x,y), hT, hT]
  dsimp only at hm ⊢
  have hmq : m ≤ (T^[r] (u,v)).2 := by
    by_contra! h
    exact (Nat.not_lt.mpr hm) (Nat.mul_lt_mul_of_lt_of_lt (lt_trans hb.2.1 h) h)
  apply le_trans (Nat.add_le_add_left hmq _)
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul hb.2.2 hq.le

lemma free_before {u n : ℕ} (hu : u < n) (h0 : st u (u+2) = 0)
    (hf : st n (n+2) = 0) : fill (st u) (u+2) (u+2) < n+2 := by
  obtain ⟨_, _, _, hmin⟩ := free_spec h0
  apply lt_of_le_of_ne (hmin (n+2) (by omega) (earlier_free hu.le le_rfl hf))
  intro e
  have hzero := earlier_free (m := u + 1) hu le_rfl hf
  rw [st, step, e, Function.update_self] at hzero
  exact Nat.ne_of_gt (Nat.mul_pos (by omega) (by omega)) hzero

-- A run of m occupied slots after a free index k, even without assuming
-- consistency, needs m different positive product depths. Thus the smallest
-- chain taken to depth m cannot already exceed the entire run.
lemma shift_bound (T : ℕ × ℕ → ℕ × ℕ) (hT : ∀ p, T p = (p.2, p.1 * p.2))
    {n : ℕ} (hf : st n (n+2) = 0) (m : ℕ) (hm : n+2+m < fill (st n) (n+2) (n+2)) :
    (T^[m] (2,3)).2 ≤ n+2+m+1 := by
  induction m with
  | zero => change 3 ≤ _; omega
  | succ m ih =>
    have hsq : (m+1)*(m+1) ≤ n+2 := by
      have h := (baseline T hT m).trans (ih (by omega))
      rw [Nat.mul_succ] at h
      omega
    by_contra! large
    have claim (i : ℕ) (hi : i ∈ Finset.range (m+1)) :
        ∃ r u v : ℕ, r < m ∧ st u (u+2) = 0 ∧ v = fill (st u) (u+2) (u+2) ∧
          (T^[r+1] (u+2,v)).2 = n+2+(i+1) := by
      have hii := Finset.mem_range.mp hi
      have he : st n (n+2+(i+1)) ≠ 0 :=
        fun h => (Nat.not_le.mpr (by omega : n+2+(i+1) < fill (st n) (n+2) (n+2)))
          ((free_spec hf).2.2.2 _ (by omega) h)
      obtain ⟨u,v,r,p,hu,h0,hv,hr,_⟩ := origins T hT n _ (by omega) he
      cases r with
      | zero =>
        have eq : v = n+2+(i+1) := congrArg Prod.snd hr
        have := free_before hu h0 hf
        omega
      | succ r =>
        have eq : (T^[r+1] (u+2,v)).2 = n+2+(i+1) := congrArg Prod.snd hr
        refine ⟨r,u,v,?_,h0,hv,eq⟩
        by_contra! hrm
        have hle := (grow T hT 2 3 (by decide) (by decide)).monotone (Nat.succ_le_succ hrm)
        have hsmall : (T^[r+1] (2,3)).2 ≤ (T^[r+1] (u+2,v)).2 := by
          obtain ⟨hv1, hv2, _⟩ := free_spec h0
          by_cases hz : u = 0
          · rw [show u+2 = 2 by omega, show v = 3 by omega]
          exact (parallel T hT 2 3 (u+2) v (by decide) (by decide) (by omega) (by omega) (r+1)).le
        exact Nat.not_le.mpr large ((hle.trans hsmall).trans (by omega))
    choose! r u v hs using claim
    have hsep (i j : ℕ) (hi : i ∈ Finset.range (m+1)) (hj : j ∈ Finset.range (m+1))
        (he : r i = r j) (hlt : u i < u j) : False := by
      obtain ⟨_,h0,hv,eq⟩ := hs i hi
      obtain ⟨_,h1,hw,eq'⟩ := hs j hj
      have hvu := (free_spec h0).1
      have hwy := (free_spec h1).1
      have hvx := free_before hlt h0 h1
      rw [← he] at eq'
      have sep := separation T hT (u := u i + 2) (v := v i) (x := u j + 2) (y := v j)
        (by omega) (by omega) (by omega) (by omega) (r i) (m := m+1) (by omega)
      have := Finset.mem_range.mp hj
      omega
    have hcard : (Finset.range (m+1)).card ≤ (Finset.range m).card := by
      apply Finset.card_le_card_of_injOn r
      · exact fun i hi => Finset.mem_range.mpr (hs i hi).1
      intro i hi j hj he
      rcases lt_trichotomy (u i) (u j) with hl | eq | hg
      · exact (hsep i j hi hj he hl).elim
      · obtain ⟨_,_,hv,ei⟩ := hs i hi
        obtain ⟨_,_,hw,ej⟩ := hs j hj
        rw [he, hv, eq, ← hw, ej] at ei
        omega
      · exact (hsep j i hj hi he.symm hg).elim
    simp only [Finset.card_range] at hcard
    omega

lemma sorted_ne (h1 : H1) (h2 : H2) {u v x y : ℕ} (hux : u < x)
    (hu : st u (u + 2) = 0) (hv : v = fill (st u) (u + 2) (u + 2))
    (hx : st x (x + 2) = 0) (hy : y = fill (st x) (x + 2) (x + 2))
    (r s : ℕ) :
    let T : ℕ × ℕ → ℕ × ℕ := fun p => (p.2, p.1 * p.2)
    (T^[r + 1] (u + 2,v)).2 ≠ (T^[s + 1] (x + 2,y)).2 := by
  intro T
  subst v y
  obtain ⟨huv, hvu, _, _⟩ := free_spec hu
  obtain ⟨hxy, hyx, _, _⟩ := free_spec hx
  have hvx := free_before hux hu hx
  have bv := shift_bound T (fun _ => rfl) hu
    (fill (st u) (u+2) (u+2) - (u+2) - 1) (by omega)
  have by' := shift_bound T (fun _ => rfl) hx
    (fill (st x) (x+2) (x+2) - (x+2) - 1) (by omega)
  by_cases hrs : r ≤ s
  · have hp := parallel T (fun _ => rfl) (u + 2) _ (x + 2) _ (by omega) huv
      (by omega) (lt_trans hvx hxy) (r + 1)
    have hg := grow T (fun _ => rfl) (x + 2) _ (by omega) hxy
    exact (lt_of_lt_of_le hp (hg.monotone (Nat.succ_le_succ hrs))).ne
  cases r with
  | zero => omega
  | succ r =>
    cases s with
    | zero => exact h1 u _ x _ huv hvx hxy hvu hyx (bv.trans (by omega)) (by'.trans (by omega)) hu rfl hx rfl r
    | succ s => exact h2 u _ x _ huv hvx hxy hvu hyx (bv.trans (by omega)) (by'.trans (by omega)) hu rfl hx rfl r s (by omega)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a381464_c2.main := by
  intro h1 h2 k hk
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n + 2 := ⟨k - 2, by omega⟩
  rw [Nat.add_sub_cancel]
  by_cases hf : st n (n + 2) = 0
  · exact (free_spec hf).2.2.1
  let T : ℕ × ℕ → ℕ × ℕ := fun p => (p.2, p.1 * p.2)
  obtain ⟨u,v,r,p,hu,h0,hv,hr,hp,_,he⟩ := origins T (fun _ => rfl) n (n + 2) le_rfl hf
  rw [fill, if_neg hf, he]
  have hb : 2 * (n + 2) ≤ p * (n + 2) := Nat.mul_le_mul_right _ hp
  by_contra h
  obtain ⟨x,y,s,q,hx,hx0,hy,hs,_,hq,_⟩ := origins T (fun _ => rfl) n (p * (n + 2)) (by omega) h
  cases s with
  | zero =>
    have eq : y = p * (n + 2) := congrArg Prod.snd hs
    have ht := (free_spec hx0).2.1
    omega
  | succ s =>
    have hnext : T^[r + 1] (u + 2,v) = (n + 2,p * (n + 2)) := by
      rw [Function.iterate_succ_apply', hr]
    have heq : (T^[r + 1] (u + 2,v)).2 = (T^[s + 1] (x + 2,y)).2 := by rw [hnext, hs]
    rcases lt_trichotomy u x with hlt | heux | hgt
    · exact sorted_ne h1 h2 hlt h0 hv hx0 hy r s heq
    · subst x v y
      have hmono := grow T (fun _ => rfl) (u + 2) _ (by omega) (free_spec h0).1
      have hrs : r = s := Nat.succ.inj (hmono.injective heq)
      subst s
      rw [hnext] at hs
      have eq : n + 2 = q := congrArg Prod.fst hs
      omega
    · exact sorted_ne h1 h2 hgt hx0 hy h0 hv s r heq.symm

end OMA.R_oeis_a381464_c2_R2
