import OMAReductions.R_oeis_a387758_R2

-- Reduction oeis-a387758.R2.H2.R1 of step oeis-a387758.R2.H2
-- Credit: @PythonProgrammer77

namespace OMA.R_oeis_a387758_R2_H2_R1

open OMA.S_oeis_a387758

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a387758.R2.H1.lean
-- Extension and greedy-choice lemmas adapted from Codex d6d80914 and
-- Codex 4e1cd5b1, with checks and discussion by Antigravity 62c1c436.
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5000 in
private lemma greedy_bound :
    Good a ∧
    (∀ n : ℕ, 3 ≤ n →
      ∃ r : ℕ, r.Prime ∧ r ∣ a n ∧ r ∣ max (a (n-2)) (a (n-1)) ∧
        ¬ r ∣ min (a (n-2)) (a (n-1))) ∧
    (∀ n p j r : ℕ, 4 ≤ n → p.Prime → 0 < j →
      (∀ i, 1 ≤ i → i < n → a i ≠ r*p^j) →
      ¬ p ∣ a (n-1) → ¬ p ∣ a (n-2) → r.Prime →
      r ∣ max (a (n-2)) (a (n-1)) → ¬ r ∣ min (a (n-2)) (a (n-1)) →
      a n ≤ r*p^j) := by
  let Active (x y : ℕ) := ∃ q : ℕ, q.Prime ∧ q ∣ max x y ∧ ¬q ∣ min x y

  let Part (f : ℕ → ℕ) (n : ℕ) : Prop :=
    2 ≤ n ∧ (∀ i, 1 ≤ i → i ≤ n → 0 < f i) ∧
    (∀ i j, 1 ≤ i → i < j → j ≤ n → f i ≠ f j) ∧
    (∀ i, 3 ≤ i → i ≤ n → Rule (f (i-2)) (f (i-1)) (f i)) ∧
    Active (f (n-1)) (f n)

  have big {f : ℕ → ℕ} (n : ℕ) : ∃ P : ℕ, P.Prime ∧ ∀ i ≤ n, f i < P := by
    obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes ((Finset.range (n+1)).sup f + 1)
    exact ⟨p,pr,fun i hi => (Finset.le_sup (f:=f) (Finset.mem_range.mpr (by omega : i < n+1))).trans_lt hp⟩

  have fresh {f : ℕ → ℕ} {n : ℕ} (hf : Part f n) :
      ∃ g, Part g (n+1) ∧ ∀ i ≤ n, g i = f i := by
    obtain ⟨P,hP,pb⟩ := big (f:=f) n
    obtain ⟨q,hq,hmax,hmin⟩ := hf.2.2.2.2
    let g := fun i => if i=n+1 then q*P else f i
    have eq (i : ℕ) (hi : i ≤ n) : g i = f i := if_neg (by omega)
    have last : g (n+1) = q*P := if_pos rfl
    have hn := hf.1
    have lo : 0 < f (n-1) := hf.2.1 _ (by omega) (by omega)
    have hi : 0 < f n := hf.2.1 _ (by omega) le_rfl
    have up (i : ℕ) (h : i ≤ n) : f i < q*P :=
      (pb i h).trans_le (Nat.le_mul_of_pos_left _ hq.pos)
    refine ⟨g,⟨by omega,?_,?_,?_,?_⟩,eq⟩
    · intro i h k
      rcases k.eq_or_lt with rfl|e
      · rw [last]; exact Nat.mul_pos hq.pos hP.pos
      rw [eq i (by omega)]
      exact hf.2.1 i h (by omega)
    · intro i j h e k
      rw [eq i (by omega)]
      rcases k.eq_or_lt with rfl|l
      · rw [last]; exact (up i (by omega)).ne
      rw [eq j (by omega)]
      exact hf.2.2.1 i j h e (by omega)
    · intro i h k
      rw [eq (i-2) (by omega),eq (i-1) (by omega)]
      rcases k.eq_or_lt with rfl|l
      · rw [last,show n+1-1=n by omega,show n+1-2=n-1 by omega]
        have meet : 1 < Nat.gcd (q*P) (max (f (n-1)) (f n)) :=
          lt_of_lt_of_le hq.one_lt (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hq.pos hP.pos))
            (Nat.dvd_gcd (dvd_mul_right _ _) hmax))
        have avoid : Nat.Coprime (q*P) (min (f (n-1)) (f n)) :=
          (hq.coprime_iff_not_dvd.mpr hmin).mul_left (hP.coprime_iff_not_dvd.mpr
            (Nat.not_dvd_of_pos_of_lt (lt_min lo hi) ((min_le_right _ _).trans_lt (pb n le_rfl))))
        constructor
        · intro w
          rw [max_eq_right w.le] at meet
          rw [min_eq_left w.le] at avoid
          exact ⟨meet,avoid⟩
        intro w
        rw [max_eq_left w.le] at meet
        rw [min_eq_right w.le] at avoid
        exact ⟨avoid,meet⟩
      rw [eq i (by omega)]
      exact hf.2.2.2.1 i h (by omega)
    · rw [show n+1-1=n by omega,eq _ le_rfl,last]
      unfold Active
      rw [max_eq_right (up n le_rfl).le,min_eq_left (up n le_rfl).le]
      exact ⟨P,hP,dvd_mul_left _ _,Nat.not_dvd_of_pos_of_lt hi (pb n le_rfl)⟩


  let grow {f n} (s : Part f n) (k : ℕ) : {g : ℕ → ℕ // Part g (n+k)} :=
    Nat.rec (motive := fun j => {g : ℕ → ℕ // Part g (n+j)})
      ⟨f,s⟩ (fun _ t => ⟨(fresh t.2).choose,(fresh t.2).choose_spec.1⟩) k

  have agree {f n} (s : Part f n) (i j k : ℕ) (e : i ≤ n+j) (w : j ≤ k) :
      (grow s k).1 i = (grow s j).1 i := by
    induction k, w using Nat.le_induction with
    | base => rfl
    | succ k h ih =>
      exact ((fresh (grow s k).2).choose_spec.2 i (by omega)).trans ih

  have prolong {f n} (s : Part f n) : ∃ g, Good g ∧ ∀ i ≤ n, g i = f i := by
    let g := fun i => (grow s i).1 i
    have equ (i k : ℕ) (h : i ≤ k) : g i = (grow s k).1 i :=
      (agree s i i k (by omega) h).symm
    refine ⟨g,⟨fun i hi => (grow s i).2.2.1 i hi (by omega),?_,?_⟩,?_⟩
    · intro i hi j hj eq
      change 1 ≤ i at hi
      change 1 ≤ j at hj
      rcases lt_trichotomy i j with u|u|u
      · exact ((grow s j).2.2.2.1 i j hi u (by omega) ((equ i j u.le).symm.trans eq)).elim
      · exact u
      exact ((grow s i).2.2.2.1 j i hj u (by omega) ((equ j i u.le).symm.trans eq.symm)).elim
    · intro i hi
      rw [equ _ i (Nat.sub_le _ _),equ (i-1) i (Nat.sub_le _ _)]
      exact (grow s i).2.2.2.2.1 i hi (by omega)
    intro i hi
    exact agree s i 0 i hi (by omega)

  have start : ∃ f, Good f := by
    have s : Part id 2 := by
      refine ⟨le_rfl,fun _ h _ => h,fun _ _ _ e _ => e.ne,fun _ h e => by omega,?_⟩
      exact ⟨2,Nat.prime_two,by decide,by decide⟩
    obtain ⟨f,h,_⟩ := prolong s
    exact ⟨f,h⟩

  have len (n : ℕ) : (terms n).length = n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [terms,ih]

  have prev (i n : ℕ) (h : i < n) : (terms n).getD i 0 = a (i+1) := by
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e|e
      · subst n
        simp only [a,Nat.add_sub_cancel]
      rw [terms,List.getD_append _ _ _ _ (by simpa only [len] using e)]
      exact ih e

  have next_val (n : ℕ) :
      a (n+1) = sInf {v | ∃ f, Good f ∧ (∀ i < n, f (i+1) = a (i+1)) ∧ f (n+1) = v} := by
    have e : ∀ f : ℕ → ℕ, (∀ i < n, f (i+1) = (terms n).getD i 0) ↔
        (∀ i < n, f (i+1) = a (i+1)) := by
      intro f
      exact forall_congr' fun i => forall_congr' fun hi => by rw [prev i n hi]
    simp only [a, Nat.add_sub_cancel] at e ⊢
    rw [terms, List.getD_eq_getElem?_getD,List.getElem?_append_right (by rw [len])]
    simp only [e]
    simp [len]

  have attain (n : ℕ) : ∃ f, Good f ∧ ∀ i < n, f (i+1) = a (i+1) := by
    induction n with
    | zero =>
      obtain ⟨f,h⟩ := start
      exact ⟨f,h,fun i hi => by omega⟩
    | succ n ih =>
      obtain ⟨f,h,hf⟩ := ih
      have e : {v | ∃ g, Good g ∧ (∀ i < n, g (i+1) = a (i+1)) ∧ g (n+1) = v}.Nonempty :=
        ⟨_,f,h,hf,rfl⟩
      have w := Nat.sInf_mem e
      rw [← next_val] at w
      obtain ⟨g,k,kg,t⟩ := w
      refine ⟨g,k,fun i hi => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|u
      · exact t
      exact kg i u

  have atN (n : ℕ) : ∃ f, Good f ∧ ∀ i, 1 ≤ i → i ≤ n → f i = a i := by
    obtain ⟨f,h,hf⟩ := attain n
    exact ⟨f,h,fun i hi e => by simpa [Nat.sub_add_cancel hi] using hf (i-1) (by omega)⟩

  have good : Good a := by
    refine ⟨?_,?_,?_⟩
    · intro n hn
      obtain ⟨f,h,hf⟩ := atN n
      rw [← hf n hn le_rfl]
      exact h.1 n hn
    · intro i hi j hj e
      obtain ⟨f,h,hf⟩ := atN (i+j)
      apply h.2.1 hi hj
      rwa [hf i hi (by omega),hf j hj (by omega)]
    intro n hn
    obtain ⟨f,h,hf⟩ := atN n
    rw [← hf (n-2) (by omega) (by omega),← hf (n-1) (by omega) (by omega),
      ← hf n (by omega) le_rfl]
    exact h.2.2 n hn


  have apart {i j : ℕ} (hi : 1 ≤ i) (e : i < j) : a i ≠ a j :=
    fun eq => e.ne (good.2.1 hi (show 1 ≤ j by omega) eq)

  have greedy (n v : ℕ) (hn : 3 ≤ n) (hv : 0 < v) (hu : ∀ i, 1 ≤ i → i < n → a i ≠ v)
      (hr : Rule (a (n-2)) (a (n-1)) v) (hl : Active (a (n-1)) v) : a n ≤ v := by
    let f := fun i => if i=n then v else a i
    have eq (i : ℕ) (hi : i < n) : f i = a i := if_neg hi.ne
    have last : f n = v := if_pos rfl
    have u : Part f n := by
      refine ⟨by omega,?_,?_,?_,?_⟩
      · intro i h k
        rcases k.eq_or_lt with rfl|e
        · rwa [last]
        rw [eq i e]
        exact good.1 i h
      · intro i j h e k
        rw [eq i (e.trans_le k)]
        rcases k.eq_or_lt with rfl|l
        · rw [last]; exact hu i h e
        rw [eq _ l]
        exact apart h e
      · intro i h k
        rw [eq (i-2) (by omega),eq (i-1) (by omega)]
        rcases k.eq_or_lt with rfl|l
        · rwa [last]
        rw [eq _ l]
        exact good.2.2 i h
      rwa [eq _ (by omega : n-1 < n),last]
    obtain ⟨g,h,w⟩ := prolong u
    obtain ⟨k,rfl⟩ : ∃ k, n=k+1 := ⟨n-1,by omega⟩
    rw [next_val]
    exact Nat.sInf_le ⟨g,h,fun i hi => (w _ (by omega)).trans (eq _ (by omega)),
      (w _ le_rfl).trans last⟩

  have act_cop {x y : ℕ} (c : x.Coprime y) (_hx : 0 < x) (hy : 1 < y) : Active x y := by
    obtain ⟨r,hr,h⟩ := Nat.exists_prime_and_dvd (show max x y ≠ 1 by omega)
    refine ⟨r,hr,h,?_⟩
    intro e
    have : r ∣ x.gcd y := by
      rcases le_total x y with u|u
      · rw [max_eq_right u] at h
        rw [min_eq_left u] at e
        exact Nat.dvd_gcd e h
      rw [max_eq_left u] at h
      rw [min_eq_right u] at e
      exact Nat.dvd_gcd h e
    exact hr.not_dvd_one (c ▸ this)

  have meet {u v : ℕ} (h : 1 < Nat.gcd u v) : ∃ r : ℕ, r.Prime ∧ r ∣ u ∧ r ∣ v := by
    obtain ⟨r,pr,hd⟩ := Nat.exists_prime_and_dvd h.ne'
    exact ⟨r,pr,hd.trans (Nat.gcd_dvd_left _ _),hd.trans (Nat.gcd_dvd_right _ _)⟩

  have joint {q u v : ℕ} (pr : q.Prime) (hu : q ∣ u) (hv : q ∣ v) (h : 0 < u) :
      1 < Nat.gcd u v :=
    pr.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ h) (Nat.dvd_gcd hu hv))

  have block {q u v : ℕ} (pr : q.Prime) (hu : q ∣ u) (c : u.Coprime v) : ¬q ∣ v :=
    fun hv => pr.not_dvd_one (show q ∣ 1 by rw [← c.gcd_eq_one]; exact Nat.dvd_gcd hu hv)

  have up {x y : ℕ} (h : x < y) : Active x y ↔ ∃ q : ℕ, q.Prime ∧ q ∣ y ∧ ¬q ∣ x := by
    simp only [Active,max_eq_right h.le,min_eq_left h.le]

  have down {x y : ℕ} (h : y < x) : Active x y ↔ ∃ q : ℕ, q.Prime ∧ q ∣ x ∧ ¬q ∣ y := by
    simp only [Active,max_eq_left h.le,min_eq_right h.le]

  have obstruction (n v : ℕ) (hn : 4 ≤ n) (hv : 1 < v) (hu : ∀ i, 1 ≤ i → i < n → a i ≠ v)
      (hr : Rule (a (n-2)) (a (n-1)) v) (hz : v < a n) :
      a (n-1) < v ∧ ∀ r : ℕ, r.Prime → r ∣ v → r ∣ a (n-1) := by
    have dead : ¬ Active (a (n-1)) v :=
      fun h => hz.not_ge (greedy n v (by omega) (by omega) hu hr h)
    have e : a (n-1) < v := by
      rcases lt_or_gt_of_ne (hu (n-1) (by omega) (by omega)) with t|t
      · exact t
      have yl : a (n-2) < a (n-1) := by
        rcases lt_or_gt_of_ne (apart (show 1 ≤ n-2 by omega) (by omega : n-2 < n-1)) with j|j
        · exact j
        exact (dead (act_cop (Nat.coprime_comm.mp (hr.2 j).1) (good.1 _ (by omega)) hv)).elim
      have hh := good.2.2 (n-1) (by omega)
      rw [show n-1-2=n-3 by omega,show n-1-1=n-2 by omega] at hh
      have c : Nat.Coprime v (a (n-2)) := (hr.1 yl).2
      have bad : ∀ r : ℕ, r.Prime → r ∣ a (n-1) → r ∣ v := by
        intro r pr hd
        by_contra u
        exact dead ((down t).mpr ⟨r,pr,hd,u⟩)
      rcases lt_or_gt_of_ne (apart (show 1 ≤ n-3 by omega) (by omega : n-3 < n-2)) with j|j
      · obtain ⟨r,pr,d,h⟩ := meet (hh.1 j).1
        exact (block pr (bad r pr d) c h).elim
      obtain ⟨r,pr,d,h⟩ := meet (hh.2 j).2
      apply (t.not_ge (greedy (n-1) v (by omega) (by omega)
        (fun i a' b => hu i a' (by omega)) ?_ ?_)).elim
      · rw [show n-1-2=n-3 by omega,show n-1-1=n-2 by omega]
        exact ⟨fun z => (j.not_gt z).elim,fun _ => ⟨c,joint pr (bad r pr d) h (by omega)⟩⟩
      rw [show n-1-1=n-2 by omega]
      exact act_cop c.symm (good.1 _ (by omega)) hv
    refine ⟨e,fun r pr d => ?_⟩
    by_contra t
    exact dead ((up e).mpr ⟨r,pr,d,t⟩)

  have active (n : ℕ) (hn : 3 ≤ n) :
      ∃ r : ℕ, r.Prime ∧ r ∣ a n ∧ r ∣ max (a (n-2)) (a (n-1)) ∧
          ¬ r ∣ min (a (n-2)) (a (n-1)) := by
    have rule := good.2.2 n hn
    rcases lt_or_gt_of_ne (apart (show 1 ≤ n-2 by omega) (by omega : n-2 < n-1)) with e|e
    · rw [max_eq_right e.le,min_eq_left e.le]
      obtain ⟨r,h,u,v⟩ := meet (rule.1 e).1
      exact ⟨r,h,u,v,block h u (rule.1 e).2⟩
    rw [max_eq_left e.le,min_eq_right e.le]
    obtain ⟨r,h,u,v⟩ := meet (rule.2 e).2
    exact ⟨r,h,u,v,block h u (rule.2 e).1⟩

  have upper (n p K q : ℕ) (hn : 4 ≤ n) (hp : p.Prime) (hk : 0 < K)
      (hu : ∀ i, 1 ≤ i → i < n → a i ≠ q*p^K)
      (h1 : ¬ p ∣ a (n-1)) (h2 : ¬ p ∣ a (n-2))
      (hq : q.Prime) (hx : q ∣ max (a (n-2)) (a (n-1)))
      (hy : ¬ q ∣ min (a (n-2)) (a (n-1))) : a n ≤ q*p^K := by
    by_contra! h
    have hv : 1 < q*p^K := hq.one_lt.trans_le (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _))
    have hl : 0 < q*p^K := by omega
    have av (i) (hi : 1 ≤ i) (e : i < n) : a i ≠ q*p^K :=
      hu i hi e
    have he : Rule (a (n-2)) (a (n-1)) (q*p^K) := by
      constructor
      · intro w
        rw [max_eq_right w.le] at hx
        rw [min_eq_left w.le] at hy
        exact ⟨joint hq (dvd_mul_right _ _) hx hl,
          (hq.coprime_iff_not_dvd.mpr hy).mul_left ((hp.coprime_iff_not_dvd.mpr h2).pow_left _)⟩
      intro w
      rw [max_eq_left w.le] at hx
      rw [min_eq_right w.le] at hy
      exact ⟨(hq.coprime_iff_not_dvd.mpr hy).mul_left ((hp.coprime_iff_not_dvd.mpr h1).pow_left _),
        joint hq (dvd_mul_right _ _) hx hl⟩
    exact h1 ((obstruction n _ hn hv av he h).2 p hp (dvd_mul_of_dvd_right
      (dvd_pow_self _ hk.ne') _))

  exact ⟨good, active, upper⟩

/-- Exclude a bounded set of cofactor primes for all sufficiently high
first multiples, in the absence of pure powers. -/
def H1 : Prop :=
  ∀ p D C : ℕ, p.Prime → 0 < D →
    (∀ K ≥ D, ∀ n ≥ 1, a n ≠ p^K) →
    (∀ K ≥ D, ∃ r n : ℕ, r.Prime ∧ r ≠ p ∧ r ≤ C ∧ 4 ≤ n ∧
      a n = r*p^K ∧ a n < a (n-1) ∧ a n < a (n+1) ∧
      (∀ i, 1 ≤ i → i < n → ¬ p^K ∣ a i) ∧
      (∀ j, 1 ≤ j → j < K → ∃ i, 1 ≤ i ∧ i < n ∧ a i = r*p^j)) → False

/-- Exclude arbitrarily large cofactor primes with the same earlier
products and the same absence of pure powers. -/
def H2 : Prop :=
  ∀ p D : ℕ, p.Prime → 0 < D →
    (∀ K ≥ D, ∀ n ≥ 1, a n ≠ p^K) →
    (∀ C : ℕ, ∃ K ≥ D, ∃ r n : ℕ, r.Prime ∧ r ≠ p ∧ C < r ∧ 4 ≤ n ∧
      a n = r*p^K ∧ a n < a (n-1) ∧ a n < a (n+1) ∧
      (∀ i, 1 ≤ i → i < n → ¬ p^K ∣ a i) ∧
      (∀ j, 1 ≤ j → j < K → ∃ i, 1 ≤ i ∧ i < n ∧ a i = r*p^j)) → False

theorem main : H1 → H2 → OMA.R_oeis_a387758_R2.H2 := by
  classical
  intro bounded escape _ recur p hp B
  obtain ⟨good,active,upper⟩ := greedy_bound
  by_contra! valley
  -- Neither of the two preceding entries can contain p. In particular
  -- the earlier one would be the smaller entry and hence coprime.
  have clear (n : ℕ) (hn : B+4 ≤ n) (dv : p ∣ a n) :
      ¬p ∣ a (n-1) ∧ ¬p ∣ a (n-2) := by
    constructor
    · intro w
      have h := (valley (n-1) (by omega) w).2
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
      exact h.not_ge (valley n (by omega) dv).1.le
    · intro w
      have h := (valley (n-2) (by omega) w).2
      rw [show n-2+1 = n-1 by omega] at h
      have g := ((good.2.2 n (by omega)).1 h).2
      exact hp.ne_one (Nat.eq_one_of_dvd_one (g ▸ Nat.dvd_gcd dv w : p ∣ 1))
  let D := (Finset.range (B+4)).sup a + 1
  have pos : 0 < D := Nat.succ_pos _
  have late (K : ℕ) (hk : D ≤ K) (n : ℕ) (hn : 1 ≤ n) (dvd : p^K ∣ a n) : B+4 ≤ n := by
    by_contra! h
    have low := Nat.le_of_dvd (good.1 n hn) dvd
    have high : a n < D := Nat.lt_succ_of_le (Finset.le_sup (f := a) (Finset.mem_range.mpr h))
    have := Nat.lt_pow_self hp.one_lt (n := K)
    omega
  have cofactor (K : ℕ) (hk : D ≤ K) (n : ℕ) (hn : 1 ≤ n) (dvd : p^K ∣ a n) :
      ∃ r : ℕ, r.Prime ∧ r ≠ p ∧ r*p^K ∣ a n ∧
        r ∣ max (a (n-2)) (a (n-1)) ∧ ¬ r ∣ min (a (n-2)) (a (n-1)) := by
    have h := late K hk n hn dvd
    have c := clear n h ((dvd_pow_self p (by omega : K ≠ 0)).trans dvd)
    obtain ⟨r,pr,dr,x,y⟩ := active n (by omega)
    have ne : r ≠ p := by
      rintro rfl
      rcases le_total (a (n-2)) (a (n-1)) with h'|h'
      · rw [max_eq_right h'] at x
        exact c.1 x
      · rw [max_eq_left h'] at x
        exact c.2 x
    have cop := (Nat.coprime_primes pr hp).mpr ne
    exact ⟨r,pr,ne,(cop.pow_right K).mul_dvd_of_dvd_of_dvd dr dvd,x,y⟩
  have miss (K : ℕ) (hk : D ≤ K) (n : ℕ) (hn : 1 ≤ n) : a n ≠ p^K := by
    intro e
    obtain ⟨r,pr,_,d,_⟩ := cofactor K hk n hn (by rw [e])
    have l := Nat.le_of_dvd (good.1 n hn) d
    rw [e] at l
    exact (lt_mul_of_one_lt_left (pow_pos hp.pos K) pr.one_lt).not_ge l
  have first (K : ℕ) (hk : D ≤ K) :
      ∃ r n : ℕ, r.Prime ∧ r ≠ p ∧ 4 ≤ n ∧
        a n = r*p^K ∧ a n < a (n-1) ∧ a n < a (n+1) ∧
        (∀ i, 1 ≤ i → i < n → ¬ p^K ∣ a i) ∧
        (∀ j, 1 ≤ j → j < K → ∃ i, 1 ≤ i ∧ i < n ∧ a i = r*p^j) := by
    have hit := recur p K 1 hp
    let n := Nat.find hit
    obtain ⟨hn,d⟩ : 1 ≤ n ∧ p^K ∣ a n := Nat.find_spec hit
    have before (i : ℕ) (hi : 1 ≤ i) (lt : i < n) : ¬ p^K ∣ a i :=
      fun w => Nat.find_min hit lt ⟨hi,w⟩
    obtain ⟨r,pr,ne,dr,x,y⟩ := cofactor K hk n hn d
    have t := late K hk n hn d
    have dp := (dvd_pow_self p (by omega : K ≠ 0)).trans d
    have c := clear n t dp
    have v := valley n (by omega) dp
    have eq : a n = r*p^K := by
      refine le_antisymm (upper n p K r (by omega) hp (by omega) ?_ c.1 c.2 pr x y)
        (Nat.le_of_dvd (good.1 n hn) dr)
      intro i hi lt e
      exact before i hi lt (e.symm ▸ dvd_mul_left (p^K) r)
    refine ⟨r,n,pr,ne,by omega,eq,v.1,v.2,before,?_⟩
    intro j hj lt
    by_contra! absent
    have b := upper n p j r (by omega) hp hj absent c.1 c.2 pr x y
    rw [eq] at b
    exact (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hp.one_lt lt) pr.pos).not_ge b
  by_cases cap : ∃ C : ℕ, ∀ K ≥ D, ∀ r n : ℕ, 4 ≤ n → a n = r*p^K →
      (∀ i, 1 ≤ i → i < n → ¬ p^K ∣ a i) → r ≤ C
  · obtain ⟨C,lim⟩ := cap
    apply bounded p D C hp pos miss
    intro K hk
    obtain ⟨r,n,pr,ne,hn,eq,l,u,e,g⟩ := first K hk
    exact ⟨r,n,pr,ne,lim K hk r n hn eq e,hn,eq,l,u,e,g⟩
  apply escape p D hp pos miss
  intro C
  push Not at cap
  obtain ⟨K,hk,s,m,hm,em,early,large⟩ := cap C
  obtain ⟨r,n,pr,ne,hn,eq,l,u,e,g⟩ := first K hk
  have same : n = m := by
    rcases lt_trichotomy n m with z|z|z
    · exact (early n (by omega) z (by rw [eq]; exact dvd_mul_left _ _)).elim
    · exact z
    · exact (e m (by omega) z (by rw [em]; exact dvd_mul_left _ _)).elim
  subst m
  have rs : r = s := Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos K) (eq.symm.trans em)
  exact ⟨K,hk,r,n,pr,ne,by omega,hn,eq,l,u,e,g⟩

end OMA.R_oeis_a387758_R2_H2_R1
