import OMAReductions.R_oeis_a387758_R2

-- Reduction oeis-a387758.R2.H3.R1 of step oeis-a387758.R2.H3
-- Credit: @PythonProgrammer77

/-!
# A387758, the mixed case

Use the greedy comparison of the accepted H1 proof in the parent
reduction. Write S and L for the smaller and larger of two consecutive
terms. Suppose there is a bound C such that, as S avoids longer and
longer initial intervals of primes, L can still have a prime factor
at most C. A single prime d then works on a subsequence. Every d*k
must occur, because eventually S avoids d*k and both the last input
and the new output exceed d*k.

If the desired conclusion fails, take the least m > 1 such that
at every sufficiently late pair, S coprime to m implies L coprime
to m. All sufficiently large d*m*k then occur at isolated strict
minima. At a term d^u*m^k with u,k positive, the proof gives two
lists of compulsory earlier entries. The bound for the next term
is uniform in the exponents. H1 asks for the bounded factor and H2 asks to rule out
this configuration.
-/
namespace OMA.R_oeis_a387758_R2_H3_R1

open OMA.S_oeis_a387758

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a387758.R2.H1.lean (via LTS Wiki)
-- Extension and greedy-choice lemmas adapted from Codex d6d80914 and
-- Codex 4e1cd5b1, with checks and discussion by Antigravity 62c1c436.
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5000 in
private lemma priority :
    Good a ∧
    (∀ i v : ℕ, 2 ≤ i → 1 < v →
      (min (a i) (a (i+1))).Coprime v → ¬ (max (a i) (a (i+1))).Coprime v →
      (v < a (i+1) ∨ (a (i+1)).Coprime v) → v < a (i+2) → ∃ j, 1 ≤ j ∧ j < i+2 ∧ a j = v) := by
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

  refine ⟨good, ?_⟩
  intro i v hi hv hc bad hy hz
  by_contra! miss
  have w : 1 < Nat.gcd v (max (a i) (a (i+1))) := by
    have := Nat.gcd_pos_of_pos_left (max (a i) (a (i+1))) (by omega : 0 < v)
    have ne : Nat.gcd v (max (a i) (a (i+1))) ≠ 1 :=
      fun u => bad (Nat.coprime_comm.mp u)
    omega
  have rule : Rule (a (i+2-2)) (a (i+2-1)) v := by
    rw [show i+2-2=i by omega,show i+2-1=i+1 by omega]
    constructor
    · intro e
      rw [min_eq_left e.le] at hc
      rw [max_eq_right e.le] at w
      exact ⟨w,hc.symm⟩
    intro e
    rw [min_eq_right e.le] at hc
    rw [max_eq_left e.le] at w
    exact ⟨hc.symm,w⟩
  obtain ⟨lo,sub⟩ := obstruction (i+2) v (by omega) hv miss rule hz
  rw [show i+2-1=i+1 by omega] at lo sub
  rcases hy with h|h
  · exact h.not_ge lo.le
  obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd hv.ne'
  exact (hp.coprime_iff_not_dvd.mp (h.of_dvd_left (sub p hp dv))) dv

-- From Valley.late in the same source.
private lemma late (C : ℕ) : ∃ N, ∀ n ≥ N, C < a n := by
  have good := priority.1
  have h : Function.Injective (fun i : ℕ => a (i+1)) :=
    fun i j eq => Nat.add_right_cancel (good.2.1 (show 1 ≤ i+1 by omega)
      (show 1 ≤ j+1 by omega) eq)
  have f := h.tendsto_cofinite
  rw [Nat.cofinite_eq_atTop] at f
  obtain ⟨N,e⟩ := Filter.eventually_atTop.1 ((Filter.tendsto_atTop.1 f) (C+1))
  refine ⟨N+1, fun n hn => ?_⟩
  have l := e (n-1) (by omega)
  simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n),Nat.succ_le_iff] using l

/-- The two inputs in increasing numerical order. -/
private lemma inputs (i : ℕ) (hi : 1 ≤ i) :
    (min (a i) (a (i+1))).Coprime (a (i+2)) ∧
    ¬ (max (a i) (a (i+1))).Coprime (a (i+2)) := by
  have g := priority.1
  have r := g.2.2 (i+2) (by omega)
  rw [show i+2-2=i by omega,show i+2-1=i+1 by omega] at r
  have ne : a i ≠ a (i+1) := fun e =>
    (show i ≠ i+1 by omega) (g.2.1 hi (show 1 ≤ i+1 by omega) e)
  rcases lt_or_gt_of_ne ne with h|h
  · rw [min_eq_left h.le,max_eq_right h.le]
    exact ⟨Nat.coprime_comm.mp (r.1 h).2,fun c => (r.1 h).1.ne c.symm.gcd_eq_one.symm⟩
  rw [min_eq_right h.le,max_eq_left h.le]
  exact ⟨Nat.coprime_comm.mp (r.2 h).1,fun c => (r.2 h).2.ne c.symm.gcd_eq_one.symm⟩

/-- When d recurs opposite smaller inputs avoiding arbitrarily long
initial intervals of primes, every positive multiple of d occurs. -/
private lemma complete_multiples (d : ℕ) (hd : d.Prime)
    (often : ∀ B : ℕ, ∃ i ≥ B,
      (∀ t : ℕ, 0 < t → t ≤ B → (min (a i) (a (i+1))).Coprime t) ∧ d ∣ max (a i) (a (i+1))) :
    ∀ k : ℕ, 0 < k → ∃ j ≥ 1, a j = d*k := by
  intro k hk
  have hdv : 1 < d*k := hd.one_lt.trans_le (Nat.le_mul_of_pos_right _ hk)
  obtain ⟨N,hn⟩ := late (d*k)
  obtain ⟨i,hi,hp,hq⟩ := often (N+2+d*k)
  have c := hp (d*k) (by omega) (by omega)
  have w : ¬ (max (a i) (a (i+1))).Coprime (d*k) :=
    fun u => hd.coprime_iff_not_dvd.mp (u.of_dvd_left hq) (dvd_mul_right _ _)
  obtain ⟨j,hj,_,e⟩ := priority.2 i _ (by omega) hdv c w
    (Or.inl (hn _ (by omega))) (hn _ (by omega))
  exact ⟨j,hj,e⟩

private lemma recurring (C : ℕ)
    (h : ∀ B : ℕ, ∃ i ≥ B,
      (∀ t : ℕ, 0 < t → t ≤ B → (min (a i) (a (i+1))).Coprime t) ∧
      ∃ d ≤ C, Nat.Prime d ∧ d ∣ max (a i) (a (i+1))) :
    ∃ d : ℕ, d.Prime ∧ ∀ B : ℕ, ∃ i ≥ B,
      (∀ t : ℕ, 0 < t → t ≤ B → (min (a i) (a (i+1))).Coprime t) ∧
      d ∣ max (a i) (a (i+1)) := by
  induction C with
  | zero =>
    obtain ⟨_,_,_,d,hd,hp,_⟩ := h 0
    have := hp.one_lt
    omega
  | succ C ih =>
    by_cases u : (C+1).Prime ∧ ∀ B : ℕ, ∃ i ≥ B,
        (∀ t : ℕ, 0 < t → t ≤ B → (min (a i) (a (i+1))).Coprime t) ∧
        C+1 ∣ max (a i) (a (i+1))
    · exact ⟨_,u⟩
    apply ih
    by_contra! e
    obtain ⟨B,hB⟩ := e
    apply u
    have spec (K : ℕ) : (C+1).Prime ∧ ∃ i ≥ K,
        (∀ t : ℕ, 0 < t → t ≤ K → (min (a i) (a (i+1))).Coprime t) ∧
        C+1 ∣ max (a i) (a (i+1)) := by
      obtain ⟨i,hi,hp,d,hd,p,dv⟩ := h (K+B)
      have w : d = C+1 := by
        by_contra he
        exact hB i (by omega) (fun t ht _ => hp t ht (by omega)) d (by omega) p dv
      subst d
      exact ⟨p,i,by omega,fun t ht _ => hp t ht (by omega),dv⟩
    exact ⟨(spec 0).1,fun K => (spec K).2⟩

/-- Every value with a given prime support occurs if the support is
exposed arbitrarily late. This includes all positive powers at once. -/
private lemma cover (u v : ℕ) (hv : 1 < v)
    (same : ∀ x : ℕ, x.Coprime v ↔ x.Coprime u)
    (freq : ∀ B : ℕ, ∃ i ≥ B, (min (a i) (a (i+1))).Coprime u ∧
      ¬ (max (a i) (a (i+1))).Coprime u) :
    ∃ j ≥ 1, a j = v := by
  obtain ⟨N,hN⟩ := late v
  obtain ⟨i,hi,h,w⟩ := freq (N+2)
  obtain ⟨j,hj,_,e⟩ := priority.2 i v (by omega) hv ((same _).mpr h)
    (fun c => w ((same _).mp c)) (Or.inl (hN _ (by omega))) (hN _ (by omega))
  exact ⟨j,hj,e⟩

/-- A term supported on all the primes of m, and no others, would
itself certify exposure two steps earlier. -/
private lemma absent (m B : ℕ)
    (closed : ∀ i ≥ B, (min (a i) (a (i+1))).Coprime m →
      (max (a i) (a (i+1))).Coprime m) (i : ℕ) (hi : B+3 ≤ i) :
    ¬ (∀ x : ℕ, x.Coprime (a i) ↔ x.Coprime m) := by
  intro same
  obtain ⟨j,rfl⟩ : ∃ j, i = j+2 := ⟨i-2,by omega⟩
  obtain ⟨c,w⟩ := inputs j (by omega)
  exact w ((same _).mpr (closed j (by omega) ((same _).mp c)))

/-- Simultaneous restrictions on the four neighbors of a late multiple.
Both inputs avoid m. The right-hand two entries are coprime even to
the entire middle value, which may have many additional factors. -/
private lemma isolated (m B : ℕ) (hm : 1 < m)
    (closed : ∀ i ≥ B, (min (a i) (a (i+1))).Coprime m →
      (max (a i) (a (i+1))).Coprime m) (i : ℕ) (hi : B+3 ≤ i) (dv : m ∣ a i) :
    a i < a (i-1) ∧ a i < a (i+1) ∧
    (a (i-2)).Coprime m ∧ (a (i-1)).Coprime m ∧
    (a (i+1)).Coprime (a i) ∧ (a (i+2)).Coprime (a i) := by
  have bad : ¬ (a i).Coprime m := by
    intro c
    have e := (c.of_dvd_left dv).gcd_eq_one
    rw [Nat.gcd_self] at e
    omega
  have left : (a (i-2)).Coprime m ∧ (a (i-1)).Coprime m := by
    have s := (inputs (i-2) (by omega)).1
    rw [show i-2+2=i by omega,show i-2+1=i-1 by omega] at s
    have c := s.of_dvd_right dv
    have t := closed (i-2) (by omega)
    rw [show i-2+1=i-1 by omega] at t
    have l := t c
    rcases le_total (a (i-2)) (a (i-1)) with h|h
    · rw [min_eq_left h] at c
      rw [max_eq_right h] at l
      exact ⟨c,l⟩
    rw [min_eq_right h] at c
    rw [max_eq_left h] at l
    exact ⟨l,c⟩
  have down : a i < a (i-1) := by
    by_contra! h
    have t := closed (i-1) (by omega)
    rw [show i-1+1=i by omega,min_eq_left h,max_eq_right h] at t
    exact bad (t left.2)
  have r := (inputs (i-1) (by omega)).1
  rw [show i-1+1=i by omega,show i-1+2=i+1 by omega,min_eq_right down.le] at r
  have up : a i < a (i+1) := by
    by_contra! h
    have t := closed i (by omega)
    rw [min_eq_right h,max_eq_left h] at t
    exact bad (t (r.symm.of_dvd_right dv))
  have s := (inputs i (by omega)).1
  rw [min_eq_left up.le] at s
  exact ⟨down,up,left.1,left.2,r.symm,s.symm⟩

/-- At a descent from Y to Z, each prime r dividing Y forces every
positive multiple of r below the next term and coprime to Z to occur
before Z. Even candidates above Z are extendible by coprimality. -/
private lemma right_history (n r : ℕ) (hn : 4 ≤ n) (down : a n < a (n-1))
    (hr : r.Prime) (hy : r ∣ a (n-1)) :
    ∀ v : ℕ, 0 < v → v < a (n+1) → r ∣ v → (a n).Coprime v →
      ∃ j, 1 ≤ j ∧ j < n ∧ a j = v := by
  intro v hv lt dv cop
  have h : ¬ (a (n-1)).Coprime v :=
    fun c => hr.coprime_iff_not_dvd.mp (c.of_dvd_left hy) dv
  have key := priority.2 (n-1) v (by omega) (hr.one_lt.trans_le (Nat.le_of_dvd hv dv))
  rw [show n-1+1=n by omega,show n-1+2=n+1 by omega,min_eq_right down.le,
    max_eq_left down.le] at key
  obtain ⟨j,hj,lo,e⟩ := key cop h (Or.inr cop) lt
  refine ⟨j,hj,?_,e⟩
  by_contra! z
  rw [show j=n by omega] at e
  apply hr.not_dvd_one
  have t := cop.gcd_eq_one
  rw [e,Nat.gcd_self] at t
  rwa [← t]

/-- The t = 1 + D*j progression avoids every prime of the minimum.
The n candidates r*t cannot all occur in the n-1 earlier positions. -/
private lemma right_bound (n r D : ℕ) (hn : 4 ≤ n) (hr : r.Prime) (hD : 0 < D)
    (same : ∀ x : ℕ, (a n).Coprime x ↔ D.Coprime x)
    (c : (a n).Coprime r)
    (past : ∀ v : ℕ, 0 < v → v < a (n+1) → r ∣ v → (a n).Coprime v →
      ∃ i, 1 ≤ i ∧ i < n ∧ a i = v) :
    a (n+1) ≤ r*(1 + D*(n-1)) := by
  classical
  by_contra! big
  have avail (j : ℕ) (hj : j < n) : ∃ i, 1 ≤ i ∧ i < n ∧ a i = r*(1+D*j) := by
    refine past _ (Nat.mul_pos hr.pos (by omega)) ?_ (dvd_mul_right _ _) ?_
    · exact lt_of_le_of_lt (Nat.mul_le_mul_left r (Nat.add_le_add_left
        (Nat.mul_le_mul_left D (by omega : j ≤ n-1)) 1)) big
    exact c.mul_right ((same _).mpr ((Nat.coprime_add_mul_left_right D 1 j).mpr
      (Nat.coprime_one_right D)))
  let f := fun j : ℕ => if h : j < n then (avail j h).choose else 0
  have spec (j : ℕ) (hj : j ∈ Finset.range n) :
      f j ∈ Finset.Ico 1 n ∧ a (f j) = r*(1+D*j) := by
    have lt := Finset.mem_range.mp hj
    simp only [f,dif_pos lt,Finset.mem_Ico]
    obtain ⟨h,l,e⟩ := (avail j lt).choose_spec
    exact ⟨⟨h,l⟩,e⟩
  have count : (Finset.range n).card ≤ (Finset.Ico 1 n).card := by
    refine Finset.card_le_card_of_injOn f (fun j hj => (spec j hj).1) ?_
    intro i hi j hj e
    have eq := (spec i hi).2.symm.trans ((congrArg a e).trans (spec j hj).2)
    exact Nat.mul_left_cancel hD (Nat.add_left_cancel (Nat.mul_left_cancel hr.pos eq))
  rw [Finset.card_range,Nat.card_Ico] at count
  omega

/-- Suppose the term at n is a multiple of m with precisely the prime
factors of d*m, for instance d^u*m^k with positive u,k. The only prime
it can inherit is d. Thus every smaller d-multiple coprime to the
smaller input has already appeared. On the other side, the right
neighbor consumes a different prime of the left neighbor. -/
private lemma histories (m d B : ℕ) (hm : 1 < m) (hd : d.Prime)
    (closed : ∀ i ≥ B, (min (a i) (a (i+1))).Coprime m →
      (max (a i) (a (i+1))).Coprime m)
    (n : ℕ) (hn : B+4 ≤ n) (dv : m ∣ a n)
    (same : ∀ x : ℕ, (a n).Coprime x ↔ (d*m).Coprime x) :
    d ∣ max (a (n-2)) (a (n-1)) ∧
    (∀ v : ℕ, 0 < v → v < a n → d ∣ v → (min (a (n-2)) (a (n-1))).Coprime v →
      ∃ j, 1 ≤ j ∧ j < n ∧ a j = v) ∧
    (∃ r : ℕ, r.Prime ∧ r ∣ a (n-1) ∧ r ∣ a (n+1) ∧ ¬ r ∣ a n) ∧
    (∀ r : ℕ, r.Prime → r ∣ a (n-1) → ¬ r ∣ a n →
      a (n+1) ≤ r*(1+d*m*(n-1)) ∧
      ∀ v : ℕ, 0 < v → v < a (n+1) → r ∣ v → (a n).Coprime v →
        ∃ j, 1 ≤ j ∧ j < n ∧ a j = v) := by
  have down := (isolated m B hm closed n (by omega) dv).1
  have left : d ∣ max (a (n-2)) (a (n-1)) := by
    have h := inputs (n-2) (by omega)
    have t := closed (n-2) (by omega)
    rw [show n-2+1=n-1 by omega,show n-2+2=n by omega] at h
    rw [show n-2+1=n-1 by omega] at t
    have c := t (h.1.of_dvd_right dv)
    by_contra miss
    exact h.2 ((same _).mpr ((hd.coprime_iff_not_dvd.mpr miss).mul_left c.symm)).symm
  refine ⟨left,?_,?_,?_⟩
  · intro v hv lt vd cop
    have bad : ¬ (max (a (n-2)) (a (n-1))).Coprime v :=
      fun h => hd.coprime_iff_not_dvd.mp (h.of_dvd_left left) vd
    have p := priority.2 (n-2) v (by omega) (hd.one_lt.trans_le (Nat.le_of_dvd hv vd))
    rw [show n-2+1=n-1 by omega,show n-2+2=n by omega] at p
    exact p cop bad (Or.inl (lt.trans down)) lt
  · have h := inputs (n-1) (by omega)
    rw [show n-1+1=n by omega,show n-1+2=n+1 by omega,
      max_eq_left down.le,min_eq_right down.le] at h
    obtain ⟨r,hr,dr⟩ := Nat.exists_prime_and_dvd
      (show (a (n-1)).gcd (a (n+1)) ≠ 1 from h.2)
    have hw := dr.trans (Nat.gcd_dvd_right _ _)
    exact ⟨r,hr,dr.trans (Nat.gcd_dvd_left _ _),hw,
      hr.coprime_iff_not_dvd.mp (h.1.symm.of_dvd_left hw)⟩
  intro r hr hy off
  have past := right_history n r (by omega) down hr hy
  exact ⟨right_bound n r (d*m) (by omega) hr (Nat.mul_pos hd.pos (by omega))
    same (hr.coprime_iff_not_dvd.mpr off).symm past,past⟩

/-- A least obstruction has squarefree modulus. Removing a repeated
prime would leave every coprimality test unchanged. -/
private lemma minimal_sqfree (m : ℕ) (hm : 1 < m)
    (minimal : ∀ t : ℕ, 1 < t → t < m → ¬ (∀ x : ℕ, x.Coprime t ↔ x.Coprime m)) :
    Squarefree m := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  rintro p hp ⟨u,hu⟩
  rw [mul_assoc] at hu
  have pos : 0 < u := by
    by_contra! h
    rw [show u = 0 by omega,mul_zero,mul_zero] at hu
    omega
  have gt := hp.one_lt.trans_le (Nat.le_mul_of_pos_right p pos)
  apply minimal (p*u) gt
  · rw [hu]
    exact lt_mul_of_one_lt_left (by omega) hp.one_lt
  intro x
  rw [hu,@Nat.coprime_mul_iff_right x p (p*u)]
  exact ⟨fun h => ⟨h.of_dvd_right (dvd_mul_right _ _),h⟩,And.right⟩

/-- A single bounded prime factor suffices. No fixed choice of the
factor or orientation of the adjacent pair has to be made in advance.
For example, arbitrarily late pairs with a prime as the smaller term
and an even number as the larger term would suffice, since a tends to infinity. -/
def H1 : Prop :=
  (∀ p k : ℕ, p.Prime → 0 < k → ∃ i ≥ 1, a i = p^k) →
  ∃ C : ℕ, ∀ B : ℕ, ∃ i ≥ B,
    (∀ t : ℕ, 0 < t → t ≤ B → (min (a i) (a (i+1))).Coprime t) ∧
    ∃ d ≤ C, Nat.Prime d ∧ d ∣ max (a i) (a (i+1))

/-- Exclude a full arithmetic progression of isolated strict minima.
The least exceptional support is squarefree and composite. Its proper
supports are completely represented. There are no late terms on the
support itself, but all multiples of d occur, with a forced ordering
on both sides of every late d^u*m^k with positive u,k. -/
def H2 : Prop :=
  (∀ p k : ℕ, p.Prime → 0 < k → ∃ i ≥ 1, a i = p^k) →
  ∀ m d N : ℕ, 1 < m → Squarefree m → ¬ m.Prime → d.Prime → ¬ d ∣ m →
  (∀ t v : ℕ, 1 < t → t < m → 1 < v → (∀ x : ℕ, x.Coprime v ↔ x.Coprime t) →
    ∃ j ≥ 1, a j = v) →
  (∀ n ≥ N, ¬ (∀ x : ℕ, x.Coprime (a n) ↔ x.Coprime m)) →
  (∀ B : ℕ, ∃ i ≥ B,
    (∀ t : ℕ, 0 < t → t ≤ B → (min (a i) (a (i+1))).Coprime t) ∧ d ∣ max (a i) (a (i+1))) →
  (∀ k : ℕ, 0 < k → ∃ j ≥ 1, a j = d*k) →
  (∀ n ≥ N, m ∣ a n →
    a n < a (n-1) ∧ a n < a (n+1) ∧
    (a (n-2)).Coprime m ∧ (a (n-1)).Coprime m ∧
    (a (n+1)).Coprime (a n) ∧ (a (n+2)).Coprime (a n)) →
  (∀ n ≥ N, m ∣ a n → (∀ x : ℕ, (a n).Coprime x ↔ (d*m).Coprime x) →
    d ∣ max (a (n-2)) (a (n-1)) ∧
    (∀ v : ℕ, 0 < v → v < a n → d ∣ v → (min (a (n-2)) (a (n-1))).Coprime v →
      ∃ j, 1 ≤ j ∧ j < n ∧ a j = v) ∧
    (∃ r : ℕ, r.Prime ∧ r ∣ a (n-1) ∧ r ∣ a (n+1) ∧ ¬ r ∣ a n) ∧
    (∀ r : ℕ, r.Prime → r ∣ a (n-1) → ¬ r ∣ a n →
      a (n+1) ≤ r*(1+d*m*(n-1)) ∧
      ∀ v : ℕ, 0 < v → v < a (n+1) → r ∣ v → (a n).Coprime v →
        ∃ j, 1 ≤ j ∧ j < n ∧ a j = v)) → False

theorem main : H1 → H2 → OMA.R_oeis_a387758_R2.H3 := by
  classical
  intro small exclude hit m₀ hm₀ _ B₀
  by_contra! fail
  let Bad := fun t : ℕ => 1 < t ∧ ∃ B : ℕ, ∀ i ≥ B,
    (min (a i) (a (i+1))).Coprime t → (max (a i) (a (i+1))).Coprime t
  have ex : ∃ t, Bad t := ⟨m₀,hm₀,B₀,fail⟩
  let m := Nat.find ex
  obtain ⟨hm,B,closed⟩ : Bad m := Nat.find_spec ex
  have freq (t : ℕ) (ht : 1 < t) (lt : t < m) (b : ℕ) :
      ∃ i ≥ b, (min (a i) (a (i+1))).Coprime t ∧
        ¬ (max (a i) (a (i+1))).Coprime t := by
    by_contra! h
    exact Nat.find_min ex lt ⟨ht,b,h⟩
  have sf : Squarefree m := by
    apply minimal_sqfree m hm
    intro t ht lt same
    obtain ⟨i,hi,s,l⟩ := freq t ht lt B
    exact l ((same _).mpr (closed i hi ((same _).mp s)))
  have comp : ¬m.Prime := by
    intro mp
    let K := (Finset.range (B+3)).sup a + 1
    have hk : 0 < K := Nat.succ_pos _
    obtain ⟨n,_,e⟩ := hit m K mp hk
    have hn : B+3 ≤ n := by
      by_contra! f
      have h : a n < K := Nat.lt_succ_of_le (Finset.le_sup (f := a) (Finset.mem_range.mpr f))
      exact (Nat.lt_pow_self hm (n:=K)).not_ge (e ▸ h.le : m^K ≤ K)
    apply absent m B closed n hn
    intro x
    rw [e,Nat.coprime_pow_right_iff hk]
  obtain ⟨C,hC⟩ := small hit
  obtain ⟨d,hd,often⟩ := recurring C hC
  have off : ¬ d ∣ m := by
    intro dv
    obtain ⟨i,hi,pr,di⟩ := often (B+m)
    have c := pr m (by omega) (by omega)
    exact hd.coprime_iff_not_dvd.mp ((closed i (by omega) c).of_dvd_left di) dv
  apply exclude hit m d (B+4) hm sf comp hd off
  · exact fun t v ht lt hv same => cover t v hv same (freq t ht lt)
  · exact fun n hn => absent m B closed n (by omega)
  · exact often
  · exact complete_multiples d hd often
  · exact fun n hn => isolated m B hm closed n (by omega)
  exact fun n hn => histories m d B hm hd closed n hn

end OMA.R_oeis_a387758_R2_H3_R1
